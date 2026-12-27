using System;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.IO;
using System.Runtime.CompilerServices;
using AssetRipper.Primitives;
using Cpp2IL.Core.Exceptions;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL;
using LibCpp2IL.Logging;

[assembly: InternalsVisibleTo("Cpp2IL.Core.Tests")]

namespace Cpp2IL.Core;

public static class Cpp2IlApi
{
    public static ApplicationAnalysisContext? CurrentAppContext;

    public static Cpp2IlRuntimeArgs? RuntimeOptions;

    internal static bool LowMemoryMode => RuntimeOptions?.LowMemoryMode ?? false;

    [RequiresUnreferencedCode("Plugins are loaded dynamically.")]
    public static void Init(string pluginsDir = "Plugins")
    {
        Cpp2IlPluginManager.LoadFromDirectory(Path.Combine(Environment.CurrentDirectory, pluginsDir));
        Cpp2IlPluginManager.InitAll();
    }

    public static UnityVersion DetermineUnityVersion(string? unityPlayerPath, string? gameDataPath)
        => LibCpp2IlMain.DetermineUnityVersion(unityPlayerPath, gameDataPath);

    public static UnityVersion GetVersionFromGlobalGameManagers(byte[] ggmBytes)
        => LibCpp2IlMain.GetVersionFromGlobalGameManagers(ggmBytes);

    public static UnityVersion GetVersionFromDataUnity3D(Stream fileStream)
        => LibCpp2IlMain.GetVersionFromDataUnity3D(fileStream);

    public static void ConfigureLib(bool allowUserToInputAddresses)
    {
        //Set this flag from the options
        LibCpp2IlMain.Settings.AllowManualMetadataAndCodeRegInput = allowUserToInputAddresses;

        //We have to have this on, despite the cost, because we need them for attribute restoration
        LibCpp2IlMain.Settings.DisableMethodPointerMapping = false;

        LibCpp2IlMain.Settings.MetadataFixupFunc = Cpp2IlPluginManager.MetadataFixupFuncs is { } funcs ? (originalBytes, version) =>
        {
            Logger.InfoNewline("Received request for metadata fixup from LibCpp2Il. Calling registered plugin fixup functions...");

            foreach (var func in funcs)
            {
                try
                {
                    var result = func(originalBytes, version);
                    if (result != null)
                    {
                        Logger.InfoNewline("Metadata fixup function returned non-null result, using this as fixed metadata.");
                        return result;
                    }
                }
                catch (Exception e)
                {
                    Logger.ErrorNewline($"Metadata fixup function threw an exception: {e}. Ignoring and trying next fixup function, if any...");
                }
            }

            //only get here if every fixup function returns null or throws.
            return null;
        } : null;

        LibLogger.Writer = new LibLogWriter();
    }

    [MemberNotNull(nameof(CurrentAppContext))]
    public static void InitializeLibCpp2Il(string assemblyPath, string metadataPath, UnityVersion unityVersion,
        bool allowUserToInputAddresses = false)
    {
        if (IsLibInitialized())
            ResetInternalState();

        ConfigureLib(allowUserToInputAddresses);

#if !DEBUG
        try
#endif
        {
            var context = LibCpp2IlMain.LoadFromFileAsContext(assemblyPath, metadataPath, unityVersion);
            OnLibInitialized(context);
        }
#if !DEBUG
        catch (Exception e)
        {
            throw new LibCpp2ILInitializationException("Fatal Exception initializing LibCpp2IL!", e);
        }
#endif

    }

    [MemberNotNull(nameof(CurrentAppContext))]
    public static void InitializeLibCpp2Il(byte[] assemblyData, byte[] metadataData, UnityVersion unityVersion,
        bool allowUserToInputAddresses = false)
    {
        if (IsLibInitialized())
            ResetInternalState();

        ConfigureLib(allowUserToInputAddresses);

        try
        {
            var context = LibCpp2IlMain.InitializeAsContext(assemblyData, metadataData, unityVersion);
            OnLibInitialized(context);
        }
        catch (Exception e)
        {
            throw new LibCpp2ILInitializationException("Fatal Exception initializing LibCpp2IL!", e);
        }
    }

    [MemberNotNull(nameof(CurrentAppContext))]
    private static void OnLibInitialized(LibCpp2IlContext libContext)
    {
        var start = DateTime.Now;
        Logger.InfoNewline("Creating application model...");
        CurrentAppContext = new(libContext);
        Logger.InfoNewline($"Application model created in {(DateTime.Now - start).TotalMilliseconds}ms");
    }

    public static void ResetInternalState()
    {
        // (gen-mem 2026-12-12) the readers' per-thread views root the binary and the metadata from the pool threads
        if (CurrentAppContext?.LibCpp2IlContext is { } lib)
        {
            lib.Binary?.ReleaseViews();
            lib.Metadata?.ReleaseViews();
        }
        if (Analysis.MethodBudget.Phone && CurrentAppContext is { } model)
        {
            try { TakeApart(model); }
            catch (Exception e) { Logger.InfoNewline("The model was not taken apart: " + e.Message); }     // (it only costs memory)
        }
        CurrentAppContext = null;
        // (gen-mem 2026-12-12) the static state one run leaves behind: per-binary tables keyed by address or read from the
        // profile, which the next run (possibly another game) must not see and the host must not keep. Caches keyed by the
        // analysis objects are ConditionalWeakTables and go with the model.
        Analysis.DeadArgumentDefaulting.ResetRunState();
        Analysis.NativeImportRecovery.ResetRunState();
        Analysis.NativeStructCopyRecovery.ResetRunState();
        Utils.WasmUtils.ResetRunState();
        StableNameDotNet.StableNameGenerator.RenamedTypes.Clear();
    }

    // A phone's runtime (IL2CPP) looks for references conservatively: one stale address on a worker thread's stack keeps the object it points at, and
    // through the links between them the whole model, 800 MB. So its large parts forget each other, and the caches that hang on them are emptied.
    private static void TakeApart(ApplicationAnalysisContext model)
    {
        var lib = model.LibCpp2IlContext;
        var parts = new List<object>();
        foreach (var assembly in model.Assemblies)
        {
            parts.AddRange(assembly.Types);
            parts.Add(assembly);
        }
        parts.Add(model);
        if (lib?.Binary is { } binary) parts.Add(binary);
        if (lib?.Metadata is { } metadata) parts.Add(metadata);
        if (lib != null) parts.Add(lib);

        const System.Reflection.BindingFlags own = System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.Public
                                                   | System.Reflection.BindingFlags.NonPublic | System.Reflection.BindingFlags.DeclaredOnly;
        var links = new Dictionary<Type, List<System.Reflection.FieldInfo>>();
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

        foreach (var type in typeof(Cpp2IlApi).Assembly.GetTypes())
        {
            if (type.ContainsGenericParameters) continue;
            foreach (var field in type.GetFields(System.Reflection.BindingFlags.Static | System.Reflection.BindingFlags.Public
                                                 | System.Reflection.BindingFlags.NonPublic | System.Reflection.BindingFlags.DeclaredOnly))
                if (field.FieldType.IsGenericType && field.FieldType.GetGenericTypeDefinition() == typeof(System.Runtime.CompilerServices.ConditionalWeakTable<,>))
                    field.FieldType.GetMethod("Clear")?.Invoke(field.GetValue(null), null);
        }
    }

    private static bool IsLibInitialized()
    {
        return CurrentAppContext != null;
    }
}
