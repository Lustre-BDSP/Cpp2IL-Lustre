using System;
using System.Threading;

namespace Cpp2IL.Core.Utils;

/// <summary>(BDSP fork) No thread with a stack deep enough could be started on this device.</summary>
public sealed class DeepThreadException(string message, Exception inner) : Exception(message, inner);

/// <summary>(BDSP fork) Starts a thread with a large stack. The size is address space, memory is only taken for what is used; but a device that limits an app's address
/// space can refuse it. Then half of it is tried, down to <see cref="LeastBytes"/>.</summary>
public static class DeepThread
{
    /// <summary>The largest methods used 2.5 MB of stack at most (measured 2026-12-28, IL2CPP on x86-64; on arm64 2.1 MB): at least twice that, the next power of two.</summary>
    public const int LeastBytes = 8 << 20;

    public static Thread Start(ThreadStart work, string name, int bytes, Action<string>? log = null)
    {
        for (var size = bytes; ; size /= 2)
        {
            // (a thread whose start failed cannot be started again)
            var thread = new Thread(work, size) { Name = name, IsBackground = true };
            try { thread.Start(); }
            // IL2CPP throws the first, CoreCLR the second
            catch (Exception e) when (e is ThreadStateException or OutOfMemoryException)
            {
                log?.Invoke($"{name}: a thread with a stack of {size >> 20} MB was refused ({e.GetType().Name}: {e.Message})");
                if (size / 2 < LeastBytes) throw new DeepThreadException($"{name}: no thread with a stack of {size >> 20} MB or more could be started", e);
                continue;
            }
            if (size < bytes) log?.Invoke($"{name}: runs with a stack of {size >> 20} MB instead of {bytes >> 20} MB");
            return thread;
        }
    }
}
