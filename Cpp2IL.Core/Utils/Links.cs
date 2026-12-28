using System;
using System.Collections.Generic;
using System.Reflection;
using AsmResolver.DotNet;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// (BDSP fork) Takes object graphs apart that are not needed any more. A phone's runtime (IL2CPP) looks for references conservatively: one stale address on a
/// thread's stack keeps the object it points at, and through the links between them everything a run made. So the large parts forget each other.
/// </summary>
internal static class Links
{
    /// <summary>Sets every reference these objects hold to null. They must not be used afterwards.</summary>
    public static void Cut(IEnumerable<object> parts)
    {
        const BindingFlags own = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;
        var links = new Dictionary<Type, List<FieldInfo>>();
        foreach (var part in parts)
        {
            var type = part.GetType();
            if (!links.TryGetValue(type, out var fields))
            {
                links[type] = fields = [];
                for (var t = type; t != null && t != typeof(object); t = t.BaseType)
                    foreach (var field in t.GetFields(own))
                        if (!field.FieldType.IsValueType && !field.FieldType.IsPointer) fields.Add(field);
            }
            foreach (var field in fields) field.SetValue(part, null);
        }
    }

    /// <summary>The same for finished assemblies: their modules, types, methods, fields and method bodies.</summary>
    public static void Cut(List<AssemblyDefinition> assemblies)
    {
        var parts = new List<object>();
        foreach (var assembly in assemblies)
        {
            foreach (var module in assembly.Modules)
            {
                foreach (var type in module.GetAllTypes())
                {
                    foreach (var method in type.Methods)
                    {
                        if (method.CilMethodBody is { } body)
                        {
                            parts.Add(body.Instructions);
                            parts.Add(body.LocalVariables);
                            parts.Add(body);
                        }
                        parts.Add(method);
                    }
                    parts.AddRange(type.Fields);
                    parts.Add(type);
                }
                parts.Add(module);
            }
            parts.Add(assembly);
        }
        Cut(parts);
        assemblies.Clear();
    }
}
