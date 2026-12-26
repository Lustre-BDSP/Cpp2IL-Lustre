using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// (gap-verify r7) A frame slot that is only handed to calls as `ref`/`out` T and otherwise only written with zero (the prologue's
// `stp xzr, xzr` over an `out float duration` slot: FieldObjectEntity.GetIdleAnimation's GetIdleAnimationIndex(out int, out
// float)) kept no type, so its CIL local was object and the zero an int ("stores I4 into a O local"). When EVERY mention of an
// untyped local is either a definition from the constant 0 or its address as a call argument whose parameter is T& (one T
// for all), the local is T (the zero then loads as T's zero).
public static class ByRefOnlyLocalTyping
{
    public static int Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return 0;
        // Only a local whose address is a call's argument can become T: found in one walk, so that a method with thousands of untyped
        // locals is not walked once for each. Nothing below changes an instruction.
        var instructions = graph.Instructions;
        var passed = new HashSet<LocalVariable>(ReferenceEqualityComparer.Instance);
        foreach (var instruction in instructions)
            if (instruction.OpCode is OpCode.Call or OpCode.CallVoid)
                foreach (var operand in instruction.Operands)
                    if (operand is AddressOf { Target: LocalVariable taken }) passed.Add(taken);
        if (passed.Count == 0) return 0;
        var count = 0;
        foreach (var local in method.Locals.Where(l => passed.Contains(l) && l.Type == null && !l.IsThis && l.ParameterIndex < 0 && !l.IsReturnBuffer).ToList())
        {
            TypeAnalysisContext? element = null;
            var ok = true;
            var addressed = false;
            foreach (var instruction in instructions)
            {
                for (var o = 0; o < instruction.Operands.Count && ok; o++)
                {
                    var operand = instruction.Operands[o];
                    if (operand is LocalVariable direct && ReferenceEquals(direct, local))
                    {
                        // only `local = 0`
                        ok = o == 0 && instruction is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] };
                        continue;
                    }
                    if (!Mentions(operand, local)) continue;
                    if (operand is not AddressOf { Target: LocalVariable taken } || !ReferenceEquals(taken, local)
                        || instruction is not { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [MethodAnalysisContext callee, ..] })
                    { ok = false; continue; }
                    var first = (instruction.OpCode == OpCode.Call ? 2 : 1) + (callee.IsStatic ? 0 : 1);
                    var p = o - first;
                    if (p < 0 || p >= callee.Parameters.Count || callee.Parameters[p].ParameterType is not ByRefTypeAnalysisContext { ElementType: { } wanted }
                        || wanted is GenericParameterTypeAnalysisContext || wanted.HasAnyGenericParameters()
                        || !Cpp2IL.Core.Utils.TypeSizes.IsScalarValueType(wanted)
                        || element != null && !TrivialConstructorRecovery.SameType(element, wanted)) { ok = false; continue; }
                    element = wanted;
                    addressed = true;
                }
                if (!ok) break;
            }
            if (!ok || !addressed || element == null) continue;
            local.Type = element;
            count++;
        }
        return count;
    }

    private static bool Mentions(IOperand operand, LocalVariable local) => operand switch
    {
        LocalVariable l => ReferenceEquals(l, local),
        AddressOf a => Mentions(a.Target, local),
        MemoryOperand m => m.Base is { } b && Mentions(b, local) || m.Index is { } x && Mentions(x, local),
        FieldReference f => ReferenceEquals(f.Local, local) || f.Parent != null && Mentions(f.Parent, local),
        ArrayAccess a => ReferenceEquals(a.Array, local) || Mentions(a.Index, local),
        _ => false,
    };
}
