using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using AsmResolver;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Collections;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Api;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// (BDSP fork) The method bodies a run has finished, kept in a file: a phone ends an app that is not in front, and the method stage is most of
/// the generation. The next run with the same inputs takes them from there instead of analysing the methods again.
/// <list type="bullet">
/// <item>The file begins with what the bodies depend on (<see cref="Open"/>'s identity and the shape of the built assemblies). Any difference: it starts empty.</item>
/// <item>One record per method, with its length and checksum. The first one that is not whole ends the file: the run was stopped while writing it.</item>
/// <item>Definitions are named by their place in the assemblies, which are built before this stage and the same in every run. An operand of a kind
/// this class does not know means that the method is not kept, and analysed again.</item>
/// <item>The result is what the analysis itself gives: whoever runs the generation holds the DLLs against their known hashes, and generates again without the file if they differ.</item>
/// </list>
/// </summary>
internal sealed class KeptBodies : IDisposable
{
    private const uint Magic = 0x3142_4B4C;     // "LKB1": a new number when the format changes
    private const int BatchBytes = 256 * 1024, BatchMs = 1500;

    private readonly object _gate = new();
    private readonly List<TypeDefinition> _types = new();
    private readonly Dictionary<TypeDefinition, int> _typeIndex = new(ReferenceEqualityComparer.Instance);
    private readonly List<ModuleDefinition> _modules = new();
    private readonly Dictionary<long, (long At, int Length)> _records = new();
    private readonly MemoryStream _batch = new();
    private FileStream? _file;
    private long _end;
    private long _lastWrite = Environment.TickCount64;
    private int _taken, _added, _unknown;

    public int Taken => _taken;

    /// <summary>null: the file cannot be used (the generation goes on without it).</summary>
    public static KeptBodies? Open(string path, string identity, ApplicationAnalysisContext context)
    {
        KeptBodies? kept = null;
        try
        {
            kept = new KeptBodies();
            kept.Index(context);
            kept.Load(path, identity + "|" + Settings());
            Logger.InfoNewline($"Kept method bodies: {kept._records.Count} from a run that was stopped", "KeptBodies");
            return kept;
        }
        catch (Exception e) when (e is IOException or UnauthorizedAccessException)
        {
            Logger.WarnNewline("Method bodies are not kept: " + e.Message, "KeptBodies");
            kept?.Dispose();
            return null;
        }
    }

    // Everything this run was told that can change a body: the generator's variables and lists, a list by its content (its place may change).
    private static string Settings()
    {
        static string Value(string? v) => v != null && File.Exists(v) ? Convert.ToHexString(System.Security.Cryptography.SHA256.HashData(File.ReadAllBytes(v))) : v ?? "";
        var told = new SortedDictionary<string, string>(StringComparer.Ordinal);
        foreach (System.Collections.DictionaryEntry e in Environment.GetEnvironmentVariables())
            if (e.Key is string name && name.StartsWith("CPP2IL_", StringComparison.Ordinal)) told[name] = Value(e.Value as string);
        told["key functions"] = Value(GeneratorProfile.KeyFunctions);
        told["native imports"] = Value(GeneratorProfile.NativeImports);
        told["exception helpers"] = Value(GeneratorProfile.EhHelpers);
        told["budget"] = MethodBudget.BudgetMb + "/" + MethodBudget.AloneBytes;
        return string.Join(";", told.Select(t => t.Key + "=" + t.Value));
    }

    private ulong _shape = Offset;

    private void Index(ApplicationAnalysisContext context)
    {
        foreach (var assembly in context.Assemblies)
        foreach (var type in assembly.Types)
        {
            if (type.GetExtraData<TypeDefinition>("AsmResolverType") is not { } definition || !_typeIndex.TryAdd(definition, _types.Count)) continue;
            _types.Add(definition);
            if (definition.DeclaringModule is { } module && !_modules.Contains(module)) _modules.Add(module);
            _shape = Sum(Encoding.UTF8.GetBytes($"{type.FullName}\t{definition.Methods.Count}\t{definition.Fields.Count}\n"), _shape);
        }
    }

    // ---- the file ----------------------------------------------------------------------------------------------------------

    private const ulong Offset = 14695981039346656037;

    private static ulong Sum(ReadOnlySpan<byte> data, ulong sum = Offset)
    {
        foreach (var b in data) sum = (sum ^ b) * 1099511628211;
        return sum;
    }

    private void Load(string path, string identity)
    {
        var head = new MemoryStream();
        using (var w = new BinaryWriter(head, Encoding.UTF8, true)) { w.Write(Magic); w.Write(identity); w.Write(_shape); }
        var expected = head.ToArray();
        _file = new FileStream(path, FileMode.OpenOrCreate, FileAccess.ReadWrite, FileShare.Read, 1 << 16);
        var there = new byte[expected.Length];
        if (Fill(there, there.Length) && there.AsSpan().SequenceEqual(expected))
        {
            // a record: length of the content, checksum, content (which begins with the method's type and number)
            var prefix = new byte[12];
            var content = new byte[1 << 16];
            _end = expected.Length;
            while (Fill(prefix, 12))
            {
                var length = BitConverter.ToInt32(prefix, 0);
                if (length < 8 || length > _file.Length - _end - 12) break;
                if (content.Length < length) content = new byte[length];
                if (!Fill(content, length) || Sum(content.AsSpan(0, length)) != BitConverter.ToUInt64(prefix, 4)) break;
                _records[BitConverter.ToInt64(content, 0)] = (_end + 12, length);
                _end += 12 + length;
            }
        }
        else
        {
            _file.Position = 0;
            _file.Write(expected, 0, expected.Length);
            _end = expected.Length;
        }
        _file.SetLength(_end);
        _file.Position = _end;
        _file.Flush();
    }

    private bool Fill(byte[] to, int count)
    {
        for (int n = 0, got; n < count; n += got)
            if ((got = _file!.Read(to, n, count - n)) <= 0) return false;
        return true;
    }

    private void Write()
    {
        if (_batch.Length == 0 || _file == null) return;
        try
        {
            _file.Position = _end;
            _file.Write(_batch.GetBuffer(), 0, (int)_batch.Length);
            _file.Flush();          // (to the system: it outlives the process; after a power cut the checksums tell)
            _end += _batch.Length;
        }
        catch (Exception e) when (e is IOException or UnauthorizedAccessException)
        {
            Logger.WarnNewline("Method bodies are not kept any more: " + e.Message, "KeptBodies");
            try { _file.Dispose(); } catch (IOException) { }
            _file = null;
        }
        _batch.SetLength(0);
        _lastWrite = Environment.TickCount64;
    }

    public void Dispose()
    {
        lock (_gate)
        {
            Write();
            _file?.Dispose();
            _file = null;
            if (_types.Count > 0)
                Logger.InfoNewline($"Kept method bodies: {_taken} taken, {_added} added, {_unknown} not kept, {_end / 1048576.0:F1} MB", "KeptBodies");
            _types.Clear(); _typeIndex.Clear(); _modules.Clear(); _records.Clear();
        }
    }

    private long Key(MethodDefinition method)
        => method.DeclaringType is { } type && _typeIndex.TryGetValue(type, out var t) && type.Methods.IndexOf(method) is >= 0 and var m ? (long)t << 32 | (uint)m : -1;

    // ---- a body ------------------------------------------------------------------------------------------------------------

    /// <summary>Gives the method its kept body. recovered: false for a marker body (the analysis refused the method).</summary>
    public bool Take(MethodDefinition method, out bool recovered)
    {
        recovered = false;
        if (_records.Count == 0) return false;
        var key = Key(method);
        if (!_records.TryGetValue(key, out var record)) return false;
        var data = new byte[record.Length];
        lock (_gate)
        {
            if (_file == null) return false;
            _file.Position = record.At;
            if (!Fill(data, data.Length)) return false;
        }
        try
        {
            using var r = new BinaryReader(new MemoryStream(data, 8, data.Length - 8), Encoding.UTF8);
            recovered = r.ReadBoolean();
            new Reader(this, r, method).Body();
        }
        catch (Exception e) when (e is not OutOfMemoryException)
        {
            Logger.WarnNewline($"The kept body of {method.FullName} cannot be read: {e.Message}", "KeptBodies");
            return false;
        }
        System.Threading.Interlocked.Increment(ref _taken);
        return true;
    }

    /// <summary>Keeps the method's finished body.</summary>
    public void Add(MethodDefinition method, bool recovered)
    {
        if (_file == null) return;
        var key = Key(method);
        var content = new MemoryStream();
        using (var w = new BinaryWriter(content, Encoding.UTF8, true))
        {
            w.Write(0); w.Write(0L);            // (length and checksum)
            w.Write(key);
            w.Write(recovered);
            if (key < 0 || !new Writer(this, w, method).Body())
            {
                System.Threading.Interlocked.Increment(ref _unknown);
                return;
            }
        }
        var data = content.GetBuffer().AsSpan(0, (int)content.Length);
        BitConverter.TryWriteBytes(data, data.Length - 12);
        BitConverter.TryWriteBytes(data[4..], Sum(data[12..]));
        lock (_gate)
        {
            if (_file == null) return;
            _batch.Write(content.GetBuffer(), 0, data.Length);
            _added++;
            if (_batch.Length >= BatchBytes || Environment.TickCount64 - _lastWrite >= BatchMs) Write();
        }
    }

    private enum Op : byte { None, Int, SByte, Byte, Long, Float, Double, String, Method, Field, Type, Local, Parameter, Label, Labels }
    private enum Sig : byte { CorLib, Type, Generic, TypeParameter, MethodParameter, SzArray, Pointer, ByRef, Array, Pinned, Boxed, Modifier, Sentinel }
    private enum Ref : byte { Null, Definition, Reference, Specification, Member }
    private enum Scope : byte { CorLib, Module, Assembly, Type }

    /// <summary>An operand this class does not know: the method is not kept.</summary>
    private sealed class UnknownException : Exception { }

    private sealed class Writer(KeptBodies kept, BinaryWriter w, MethodDefinition method)
    {
        private readonly CilMethodBody _body = method.CilMethodBody!;
        private Dictionary<CilInstruction, int>? _places;

        public bool Body()
        {
            try
            {
                w.Write((int)_body.BuildFlags);
                w.Write(_body.InitializeLocals);
                w.Write((int)_body.MaxStack);
                w.Write7BitEncodedInt(_body.LocalVariables.Count);
                foreach (var local in _body.LocalVariables) Type(local.VariableType);
                w.Write7BitEncodedInt(_body.Instructions.Count);
                foreach (var i in _body.Instructions)
                {
                    w.Write((ushort)i.OpCode.Code);
                    w.Write7BitEncodedInt(i.Offset);
                    Operand(i.Operand);
                }
                w.Write7BitEncodedInt(_body.ExceptionHandlers.Count);
                foreach (var h in _body.ExceptionHandlers)
                {
                    w.Write((int)h.HandlerType);
                    Label(h.TryStart); Label(h.TryEnd); Label(h.HandlerStart); Label(h.HandlerEnd); Label(h.FilterStart);
                    TypeRef(h.ExceptionType);
                }
                return true;
            }
            catch (UnknownException) { return false; }
        }

        private void Operand(object? operand)
        {
            switch (operand)
            {
                case null: w.Write((byte)Op.None); break;
                case int v: w.Write((byte)Op.Int); w.Write(v); break;
                case sbyte v: w.Write((byte)Op.SByte); w.Write(v); break;
                case byte v: w.Write((byte)Op.Byte); w.Write(v); break;
                case long v: w.Write((byte)Op.Long); w.Write(v); break;
                case float v: w.Write((byte)Op.Float); w.Write(BitConverter.SingleToInt32Bits(v)); break;
                case double v: w.Write((byte)Op.Double); w.Write(BitConverter.DoubleToInt64Bits(v)); break;
                case string v: w.Write((byte)Op.String); Text(v); break;
                case CilLocalVariable v: w.Write((byte)Op.Local); w.Write7BitEncodedInt(v.Index); break;
                case Parameter v: w.Write((byte)Op.Parameter); w.Write7BitEncodedInt(v.MethodSignatureIndex); break;
                case ICilLabel v: w.Write((byte)Op.Label); Label(v); break;
                case IList<ICilLabel> v: w.Write((byte)Op.Labels); w.Write7BitEncodedInt(v.Count); foreach (var l in v) Label(l); break;
                case FieldDefinition v: w.Write((byte)Op.Field); w.Write((byte)Ref.Definition); Member(v.DeclaringType, v.DeclaringType!.Fields.IndexOf(v)); break;
                case MemberReference { Signature: FieldSignature } v: w.Write((byte)Op.Field); w.Write((byte)Ref.Member); Member(v); break;
                case IMethodDescriptor v: w.Write((byte)Op.Method); Method(v); break;
                case ITypeDefOrRef v: w.Write((byte)Op.Type); TypeRef(v); break;
                default: throw new UnknownException();
            }
        }

        // (UTF-16 units: a string of the game need not be valid text)
        private void Text(string? text)
        {
            w.Write7BitEncodedInt(text == null ? 0 : text.Length + 1);
            if (text != null) foreach (var c in text) w.Write7BitEncodedInt(c);
        }

        private void Label(ICilLabel? label)
        {
            switch (label)
            {
                case null: w.Write7BitEncodedInt(0); break;
                case CilInstructionLabel { Instruction: { } to }:
                    if (_places == null)
                    {
                        _places = new Dictionary<CilInstruction, int>(ReferenceEqualityComparer.Instance);
                        for (var i = 0; i < _body.Instructions.Count; i++) _places.TryAdd(_body.Instructions[i], i);
                    }
                    w.Write7BitEncodedInt(_places.TryGetValue(to, out var place) ? place + 2 : throw new UnknownException());
                    break;
                default:
                    if (!ReferenceEquals(label, _body.Instructions.EndLabel)) throw new UnknownException();
                    w.Write7BitEncodedInt(1);
                    break;
            }
        }

        private void Member(TypeDefinition? type, int index)
        {
            if (type == null || index < 0 || !kept._typeIndex.TryGetValue(type, out var t)) throw new UnknownException();
            w.Write7BitEncodedInt(t); w.Write7BitEncodedInt(index);
        }

        private void Member(MemberReference member)
        {
            if (member.Parent is not ITypeDefOrRef parent) throw new UnknownException();
            TypeRef(parent);
            Text(member.Name?.Value);
            switch (member.Signature)
            {
                case FieldSignature field: w.Write((byte)field.Attributes); Type(field.FieldType); break;
                case MethodSignature { SentinelParameterTypes.Count: 0 } m:
                    w.Write((byte)m.Attributes);
                    w.Write7BitEncodedInt(m.GenericParameterCount);
                    Type(m.ReturnType);
                    w.Write7BitEncodedInt(m.ParameterTypes.Count);
                    foreach (var p in m.ParameterTypes) Type(p);
                    break;
                default: throw new UnknownException();
            }
        }

        private void Method(IMethodDescriptor? target)
        {
            switch (target)
            {
                case MethodDefinition d: w.Write((byte)Ref.Definition); Member(d.DeclaringType, d.DeclaringType!.Methods.IndexOf(d)); break;
                case MemberReference { Signature: MethodSignature } m: w.Write((byte)Ref.Member); Member(m); break;
                case MethodSpecification { Signature: { } arguments } s:
                    w.Write((byte)Ref.Specification);
                    Method(s.Method);
                    w.Write((byte)arguments.Attributes);
                    w.Write7BitEncodedInt(arguments.TypeArguments.Count);
                    foreach (var a in arguments.TypeArguments) Type(a);
                    break;
                default: throw new UnknownException();
            }
        }

        private void TypeRef(ITypeDefOrRef? type)
        {
            switch (type)
            {
                case null: w.Write((byte)Ref.Null); break;
                case TypeDefinition d:
                    w.Write((byte)Ref.Definition);
                    w.Write7BitEncodedInt(kept._typeIndex.TryGetValue(d, out var t) ? t : throw new UnknownException());
                    break;
                case TypeReference r:
                    w.Write((byte)Ref.Reference);
                    w.Write7BitEncodedInt(r.ContextModule is { } module ? Module(module) + 1 : 0);
                    ResolutionScope(r.Scope);
                    Text(r.Namespace?.Value); Text(r.Name?.Value);
                    break;
                case TypeSpecification s: w.Write((byte)Ref.Specification); Type(s.Signature); break;
                default: throw new UnknownException();
            }
        }

        private int Module(ModuleDefinition module) => kept._modules.IndexOf(module) is >= 0 and var i ? i : throw new UnknownException();

        private void ResolutionScope(IResolutionScope? scope)
        {
            if (CorLibOf(scope) is >= 0 and var c) { w.Write((byte)Scope.CorLib); w.Write7BitEncodedInt(c); return; }
            switch (scope)
            {
                case ModuleDefinition m: w.Write((byte)Scope.Module); w.Write7BitEncodedInt(Module(m)); break;
                case AssemblyReference a when method.DeclaringModule is { } module && module.AssemblyReferences.IndexOf(a) is >= 0 and var i && ReferenceEquals(module.AssemblyReferences[i], a):
                    w.Write((byte)Scope.Assembly); w.Write7BitEncodedInt(Module(module)); w.Write7BitEncodedInt(i); break;
                case TypeReference t: w.Write((byte)Scope.Type); TypeRef(t); break;
                default: throw new UnknownException();
            }
        }

        // the module whose references to the core library have this scope: the method's own first
        private int CorLibOf(IResolutionScope? scope)
        {
            if (scope == null) return -1;
            if (method.DeclaringModule is { } own && ReferenceEquals(own.CorLibTypeFactory.CorLibScope, scope)) return Module(own);
            for (var i = 0; i < kept._modules.Count; i++)
                if (ReferenceEquals(kept._modules[i].CorLibTypeFactory.CorLibScope, scope)) return i;
            return -1;
        }

        private void Type(TypeSignature? type)
        {
            switch (type)
            {
                case CorLibTypeSignature c:
                    w.Write((byte)Sig.CorLib); w.Write((byte)c.ElementType);
                    w.Write7BitEncodedInt(CorLibOf(c.Type.Scope) is >= 0 and var i ? i : throw new UnknownException());
                    break;
                case TypeDefOrRefSignature t: w.Write((byte)Sig.Type); w.Write(t.IsValueType); TypeRef(t.Type); break;
                case GenericInstanceTypeSignature g:
                    w.Write((byte)Sig.Generic); w.Write(g.IsValueType); TypeRef(g.GenericType);
                    w.Write7BitEncodedInt(g.TypeArguments.Count);
                    foreach (var a in g.TypeArguments) Type(a);
                    break;
                case GenericParameterSignature p: w.Write((byte)(p.ParameterType == GenericParameterType.Type ? Sig.TypeParameter : Sig.MethodParameter)); w.Write7BitEncodedInt(p.Index); break;
                case SzArrayTypeSignature s: w.Write((byte)Sig.SzArray); Type(s.BaseType); break;
                case PointerTypeSignature s: w.Write((byte)Sig.Pointer); Type(s.BaseType); break;
                case ByReferenceTypeSignature s: w.Write((byte)Sig.ByRef); Type(s.BaseType); break;
                case PinnedTypeSignature s: w.Write((byte)Sig.Pinned); Type(s.BaseType); break;
                case BoxedTypeSignature s: w.Write((byte)Sig.Boxed); Type(s.BaseType); break;
                case CustomModifierTypeSignature s: w.Write((byte)Sig.Modifier); w.Write(s.IsRequired); TypeRef(s.ModifierType); Type(s.BaseType); break;
                case ArrayTypeSignature s:
                    w.Write((byte)Sig.Array); Type(s.BaseType); w.Write7BitEncodedInt(s.Dimensions.Count);
                    foreach (var d in s.Dimensions) { w.Write(d.Size ?? int.MinValue); w.Write(d.LowerBound ?? int.MinValue); }
                    break;
                case SentinelTypeSignature: w.Write((byte)Sig.Sentinel); break;
                default: throw new UnknownException();
            }
        }
    }

    private sealed class Reader(KeptBodies kept, BinaryReader r, MethodDefinition method)
    {
        public void Body()
        {
            var flags = (CilMethodBodyBuildFlags)r.ReadInt32();
            var body = new CilMethodBody { BuildFlags = flags, InitializeLocals = r.ReadBoolean(), MaxStack = r.ReadInt32() };
            for (var n = r.Read7BitEncodedInt(); n > 0; n--) body.LocalVariables.Add(new CilLocalVariable(Type()));
            var count = r.Read7BitEncodedInt();
            var instructions = new CilInstruction[count];
            var branches = new List<(int At, int[] To, bool Many)>();
            for (var i = 0; i < count; i++)
            {
                var code = (CilCode)r.ReadUInt16();
                var offset = r.Read7BitEncodedInt();
                var kind = (Op)r.ReadByte();
                object? operand = null;
                switch (kind)
                {
                    case Op.None: break;
                    case Op.Int: operand = r.ReadInt32(); break;
                    case Op.SByte: operand = r.ReadSByte(); break;
                    case Op.Byte: operand = r.ReadByte(); break;
                    case Op.Long: operand = r.ReadInt64(); break;
                    case Op.Float: operand = BitConverter.Int32BitsToSingle(r.ReadInt32()); break;
                    case Op.Double: operand = BitConverter.Int64BitsToDouble(r.ReadInt64()); break;
                    case Op.String: operand = Text(); break;
                    case Op.Local: operand = body.LocalVariables[r.Read7BitEncodedInt()]; break;
                    case Op.Parameter: operand = method.Parameters.GetBySignatureIndex(r.Read7BitEncodedInt()); break;
                    case Op.Method: operand = Method(); break;
                    case Op.Field:
                        if ((Ref)r.ReadByte() == Ref.Definition) { var type = kept._types[r.Read7BitEncodedInt()]; operand = type.Fields[r.Read7BitEncodedInt()]; }
                        else operand = Member(false);
                        break;
                    case Op.Type: operand = TypeRef(); break;
                    case Op.Label: branches.Add((i, [r.Read7BitEncodedInt()], false)); break;
                    case Op.Labels:
                        var to = new int[r.Read7BitEncodedInt()];
                        for (var n = 0; n < to.Length; n++) to[n] = r.Read7BitEncodedInt();
                        branches.Add((i, to, true));
                        break;
                    default: throw new InvalidDataException("operand " + kind);
                }
                instructions[i] = new CilInstruction(offset, code.ToOpCode(), operand);
            }
            foreach (var i in instructions) body.Instructions.Add(i);
            ICilLabel? Label(int place) => place switch { 0 => null, 1 => body.Instructions.EndLabel, _ => new CilInstructionLabel(instructions[place - 2]) };
            foreach (var (at, to, many) in branches)
                instructions[at].Operand = many ? to.Select(p => Label(p)!).ToList() : Label(to[0]);
            for (var n = r.Read7BitEncodedInt(); n > 0; n--)
                body.ExceptionHandlers.Add(new CilExceptionHandler
                {
                    HandlerType = (CilExceptionHandlerType)r.ReadInt32(),
                    TryStart = Label(r.Read7BitEncodedInt()), TryEnd = Label(r.Read7BitEncodedInt()),
                    HandlerStart = Label(r.Read7BitEncodedInt()), HandlerEnd = Label(r.Read7BitEncodedInt()),
                    FilterStart = Label(r.Read7BitEncodedInt()), ExceptionType = TypeRef(),
                });
            method.CilMethodBody = body;
        }

        private string? Text()
        {
            var length = r.Read7BitEncodedInt() - 1;
            if (length < 0) return null;
            var text = new char[length];
            for (var i = 0; i < length; i++) text[i] = (char)r.Read7BitEncodedInt();
            return new string(text);
        }

        private MemberReference Member(bool isMethod)
        {
            var parent = TypeRef();
            var name = Text();
            var attributes = (CallingConventionAttributes)r.ReadByte();
            if (!isMethod) return new MemberReference(parent, name, new FieldSignature(attributes, Type()));
            var generic = r.Read7BitEncodedInt();
            var returned = Type();
            var parameters = new TypeSignature[r.Read7BitEncodedInt()];
            for (var i = 0; i < parameters.Length; i++) parameters[i] = Type();
            return new MemberReference(parent, name, new MethodSignature(attributes, returned, parameters) { GenericParameterCount = generic });
        }

        private IMethodDescriptor Method()
        {
            switch ((Ref)r.ReadByte())
            {
                case Ref.Definition: var type = kept._types[r.Read7BitEncodedInt()]; return type.Methods[r.Read7BitEncodedInt()];
                case Ref.Member: return Member(true);
                case Ref.Specification:
                    var target = (IMethodDefOrRef)Method();
                    var attributes = (CallingConventionAttributes)r.ReadByte();
                    var arguments = new TypeSignature[r.Read7BitEncodedInt()];
                    for (var i = 0; i < arguments.Length; i++) arguments[i] = Type();
                    return new MethodSpecification(target, new GenericInstanceMethodSignature(attributes, arguments));
                default: throw new InvalidDataException("method");
            }
        }

        private ITypeDefOrRef? TypeRef()
        {
            switch ((Ref)r.ReadByte())
            {
                case Ref.Null: return null;
                case Ref.Definition: return kept._types[r.Read7BitEncodedInt()];
                case Ref.Reference:
                    var module = r.Read7BitEncodedInt() is > 0 and var m ? kept._modules[m - 1] : null;
                    var scope = ResolutionScope();
                    var ns = Text();
                    return new TypeReference(module, scope, ns, Text());
                case Ref.Specification: return new TypeSpecification(Type());
                default: throw new InvalidDataException("type");
            }
        }

        private IResolutionScope ResolutionScope()
        {
            switch ((Scope)r.ReadByte())
            {
                case Scope.CorLib: return kept._modules[r.Read7BitEncodedInt()].CorLibTypeFactory.CorLibScope;
                case Scope.Module: return kept._modules[r.Read7BitEncodedInt()];
                case Scope.Assembly: var module = kept._modules[r.Read7BitEncodedInt()]; return module.AssemblyReferences[r.Read7BitEncodedInt()];
                case Scope.Type: return (TypeReference)TypeRef()!;
                default: throw new InvalidDataException("scope");
            }
        }

        private TypeSignature Type()
        {
            var kind = (Sig)r.ReadByte();
            switch (kind)
            {
                case Sig.CorLib: var element = (ElementType)r.ReadByte(); return kept._modules[r.Read7BitEncodedInt()].CorLibTypeFactory.FromElementType(element)!;
                case Sig.Type: var isValueType = r.ReadBoolean(); return new TypeDefOrRefSignature(TypeRef()!, isValueType);
                case Sig.Generic:
                    var genericValue = r.ReadBoolean();
                    var generic = TypeRef()!;
                    var arguments = new TypeSignature[r.Read7BitEncodedInt()];
                    for (var i = 0; i < arguments.Length; i++) arguments[i] = Type();
                    return new GenericInstanceTypeSignature(generic, genericValue, arguments);
                case Sig.TypeParameter: return new GenericParameterSignature(GenericParameterType.Type, r.Read7BitEncodedInt());
                case Sig.MethodParameter: return new GenericParameterSignature(GenericParameterType.Method, r.Read7BitEncodedInt());
                case Sig.SzArray: return new SzArrayTypeSignature(Type());
                case Sig.Pointer: return new PointerTypeSignature(Type());
                case Sig.ByRef: return new ByReferenceTypeSignature(Type());
                case Sig.Pinned: return new PinnedTypeSignature(Type());
                case Sig.Boxed: return new BoxedTypeSignature(Type());
                case Sig.Modifier: var required = r.ReadBoolean(); var modifier = TypeRef()!; return new CustomModifierTypeSignature(modifier, required, Type());
                case Sig.Array:
                    var array = new ArrayTypeSignature(Type());
                    for (var n = r.Read7BitEncodedInt(); n > 0; n--)
                    {
                        int size = r.ReadInt32(), lower = r.ReadInt32();
                        array.Dimensions.Add(new ArrayDimension(size == int.MinValue ? null : size, lower == int.MinValue ? null : lower));
                    }
                    return array;
                case Sig.Sentinel: return SentinelTypeSignature.Instance;
                default: throw new InvalidDataException("signature " + kind);
            }
        }
    }
}
