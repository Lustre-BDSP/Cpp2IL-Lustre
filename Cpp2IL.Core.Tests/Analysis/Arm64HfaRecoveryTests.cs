using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class Arm64HfaRecoveryTests
{
    [Test]
    public void IncomingProjectionIsOutsideNativeLoopBackedges()
    {
        var app=TestGameLoader.LoadSimple2019Game();app.InstructionSet=new NewArmV8InstructionSet();
        var vector=app.Assemblies.SelectMany(a=>a.Types).Single(t=>t.FullName=="UnityEngine.Vector3");
        var method=new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType,"Loop",app.SystemTypes.SystemVoidType,
            MethodAttributes.Public|MethodAttributes.Static,[vector]);
        var graph=new ISILControlFlowGraph([]);var loop=new Block{ID=2,BlockType=BlockType.OneWay};
        loop.Instructions=[new Instruction(0,OpCode.Jump,loop)];
        graph.EntryBlock.Successors=[loop];loop.Predecessors=[graph.EntryBlock,loop];loop.Successors=[loop];
        graph.Blocks.Add(loop);method.ControlFlowGraph=graph;
        Assert.That(Arm64HfaRecovery.Run(method),Is.True);
        var prologue=graph.EntryBlock.Successors.Single();
        Assert.That(prologue,Is.Not.SameAs(loop));Assert.That(prologue.Successors.Single(),Is.SameAs(loop));
        Assert.That(prologue.Predecessors,Is.EqualTo(new[]{graph.EntryBlock}));
        Assert.That(loop.Successors.Single(),Is.SameAs(loop));
        Assert.That(loop.Predecessors,Is.EqualTo(new[]{prologue,loop}));
        Assert.That(graph.EntryBlock.Instructions,Is.Empty);
    }
    [TestCase(false)]
    [TestCase(true)]
    public void ScalarFloatIsNotAnAggregate(bool useDouble)
    {
        var app=TestGameLoader.LoadSimple2019Game();
        Assert.That(Arm64HfaLayout.Fields(useDouble?app.SystemTypes.SystemDoubleType:app.SystemTypes.SystemSingleType),Is.Null);
    }

    [Test]
    public void RealVector3MetadataUsesThreeFloatingLanes()
    {
        var app=TestGameLoader.LoadSimple2019Game();
        var vector=app.Assemblies.SelectMany(a=>a.Types).Single(t=>t.FullName=="UnityEngine.Vector3");
        var fields=Arm64HfaLayout.Fields(vector);
        Assert.That(fields,Is.Not.Null);
        Assert.That(fields!.Select(f=>f.Offset),Is.EqualTo(new[]{0,4,8}));
        var owner=new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly,"Test","HfaCalls",app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var target=owner.InjectMethodContext("Subtract",vector,MethodAttributes.Public|MethodAttributes.Static,[vector,vector,app.SystemTypes.SystemSingleType]);
        var resolver=new Arm64CallingConventionResolver();
        Assert.That(resolver.ReturnRegister(target).Name,Is.EqualTo("V0"));
        Assert.That(resolver.ReturnsViaHiddenBuffer(target),Is.False);
        var operands=resolver.ResolveForManaged(target);
        Assert.That(((Register)operands[0]).Name,Is.EqualTo("hfa_arg_0"));
        Assert.That(((Register)operands[1]).Name,Is.EqualTo("hfa_arg_1"));
        Assert.That(((Register)operands[2]).Name,Is.EqualTo("V6"));
        Assert.That(((Register)operands[3]).Name,Is.EqualTo("X0"));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void CallerPacksArgumentsAndProjectsEveryReturnLane(bool ambiguous)
    {
        var app=TestGameLoader.LoadSimple2019Game();app.InstructionSet=new NewArmV8InstructionSet();
        var vector=app.Assemblies.SelectMany(a=>a.Types).Single(t=>t.FullName=="UnityEngine.Vector3");
        var owner=new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly,"Test","HfaCalls",app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var target=owner.InjectMethodContext("Subtract",vector,MethodAttributes.Public|MethodAttributes.Static,[vector,vector]);
        const ulong address=0xDEADBEEF;app.MethodsByAddress[address]=ambiguous?[target,target]:[target];
        var caller=owner.InjectMethodContext("Caller",app.SystemTypes.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static);
        var call=new Instruction(0,OpCode.Call,new Immediate((long)address),new Register(null,"V0"));
        call.AddOperands(new Arm64CallingConventionResolver().ResolveForManaged(target));
        caller.ControlFlowGraph=new([call,new(1,OpCode.Return)]);
        Assert.That(Arm64HfaRecovery.Run(caller),Is.EqualTo(!ambiguous));
        if(ambiguous) return;
        var instructions=caller.ControlFlowGraph.Instructions;
        Assert.That(caller.ControlFlowGraph.Blocks.Where(b=>b.BlockType is BlockType.Call or BlockType.TailCall).All(b=>b.Instructions.Last().IsCall),Is.True);
        Assert.That(instructions.Count(i=>i is {OpCode:OpCode.Move,Operands:[_,DefaultStructValue]}),Is.EqualTo(2));
        Assert.That(instructions.Count(i=>i is {OpCode:OpCode.Move,Operands:[MemoryOperand,_]}),Is.EqualTo(6));
        Assert.That(instructions.Where(i=>i is {OpCode:OpCode.Move,Operands:[Register,MemoryOperand]}).Select(i=>((Register)i.Destination!).Name),Is.EqualTo(new[]{"V0","V1","V2"}));
        Assert.That(((Register)call.Destination!).Name,Does.StartWith("hfa_result_"));
    }

    // Nullable<12-byte struct>: {value, bool has_value at 12} comes back in X0:X1, the value lying across both. `tst x1, #0xff00000000`
    // (HoneyWork.GetHoneyData(zone).HasValue) read the X1 of before the call, the zeroed MethodInfo, and was always false.
    [TestCase("UnityEngine.Vector3Int",new long[]{8,12})]     // value.z | has_value << 32
    [TestCase("System.Int64",new long[]{8})]                  // the layout known before: has_value alone
    [TestCase("UnityEngine.Vector3",new long[0])]             // a float struct inside is not laid out here: X1 is left as it was
    [TestCase("System.Decimal",new long[0])]                  // 24 bytes: not returned in registers
    [TestCase("System.Int32",new long[0])]                    // 8 bytes: X0 alone
    public void ReturnedNullableKeepsItsUpperHalf(string value,long[] offsets)
    {
        var app=TestGameLoader.LoadSimple2019Game();app.InstructionSet=new NewArmV8InstructionSet();
        TypeAnalysisContext Named(string name)=>app.Assemblies.SelectMany(a=>a.Types).First(t=>t.FullName==name);
        var nullable=Named("System.Nullable`1").MakeGenericInstanceType([Named(value)]);
        var owner=new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly,"Test","PairCalls",app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var target=owner.InjectMethodContext("Get",nullable,MethodAttributes.Public|MethodAttributes.Static);
        const ulong address=0xDEADBEE0;app.MethodsByAddress[address]=[target];
        var caller=owner.InjectMethodContext("Caller",app.SystemTypes.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static);
        var x0=new Register(null,"X0");
        var test=new Instruction(2,OpCode.And,new Register(null,"TEMP"),new Register(null,"X1"),new Immediate(0xFF00000000));
        caller.ControlFlowGraph=new([new(0,OpCode.Move,new Register(null,"X1"),new Immediate(0)),
            new(1,OpCode.Call,new Immediate((long)address),x0),test,new(3,OpCode.Return)]);
        Arm64HfaRecovery.Run(caller);
        var graph=caller.ControlFlowGraph;
        var call=graph.Blocks.Single(b=>b.Instructions.Any(i=>i.OpCode==OpCode.Call));
        var after=call.Successors.Single();
        if(offsets.Length==0)
        {
            Assert.That(after.Instructions,Does.Contain(test));
            Assert.That(graph.Instructions.Count(i=>i.Destination is Register {Name:"X1"}),Is.EqualTo(1));
            return;
        }
        // the projection stands between the call and the reader, and reads the result only
        Assert.That(after.Successors.Single().Instructions,Does.Contain(test));
        Assert.That(((Register)after.Instructions.Last().Destination!).Name,Is.EqualTo("X1"));
        var reads=after.Instructions.SelectMany(i=>i.Operands.OfType<MemoryOperand>()).ToList();
        Assert.That(reads.Select(m=>m.Addend),Is.EqualTo(offsets));
        Assert.That(reads.All(m=>m.Base is Register {Name:"X0"}),Is.True);
        Assert.That(after.Instructions.Where(i=>i.OpCode==OpCode.ShiftLeft).Select(i=>((Immediate)i.Operands[2]).Value),
            Is.EqualTo(offsets.Length==2?new long[]{32}:new long[0]));
    }

    [Test]
    public void CalleeProjectsIncomingVectorAndPacksReturn()
    {
        var app=TestGameLoader.LoadSimple2019Game();app.InstructionSet=new NewArmV8InstructionSet();
        var vector=app.Assemblies.SelectMany(a=>a.Types).Single(t=>t.FullName=="UnityEngine.Vector3");
        var owner=new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly,"Test","HfaCalls",app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Identity",vector,MethodAttributes.Public|MethodAttributes.Static,[vector]);
        var ret=new Instruction(0,OpCode.Return,new Register(null,"V0"));method.ControlFlowGraph=new([ret]);
        Assert.That(Arm64HfaRecovery.Run(method),Is.True);
        Assert.That(method.ControlFlowGraph.EntryBlock.Instructions,Is.Empty,"synthetic Entry is not emitted to CIL");
        var prologue=method.ControlFlowGraph.EntryBlock.Successors.Single();
        Assert.That(prologue.BlockType,Is.EqualTo(BlockType.Fall));
        Assert.That(prologue.Instructions.Count,Is.EqualTo(3));
        Assert.That(prologue.Predecessors,Is.EqualTo(new[]{method.ControlFlowGraph.EntryBlock}));
        Assert.That(prologue.Successors.Single().Predecessors,Does.Contain(prologue));
        var instructions=method.ControlFlowGraph.Instructions;
        Assert.That(instructions.Count(i=>i is {OpCode:OpCode.Move,Operands:[Register,MemoryOperand]}),Is.EqualTo(3));
        Assert.That(instructions.Count(i=>i is {OpCode:OpCode.Move,Operands:[MemoryOperand,Register]}),Is.EqualTo(3));
        Assert.That(((Register)ret.Operands[0]).Name,Does.StartWith("hfa_return_"));
    }
}
