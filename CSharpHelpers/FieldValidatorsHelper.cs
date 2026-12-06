using System.Collections.Frozen;
using System.Diagnostics;
using System.Runtime.CompilerServices;
using System.Text.RegularExpressions;
using Cysharp.Text;
using Microsoft.FSharp.Core;
using Shared;

namespace CSharpHelpers;

public static partial class FieldValidatorsHelper
{
    [GeneratedRegex("<([^>]*)>")]
    public static partial Regex StlNameFormatRegex();

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static char NormalizePathChar(char c)
    {
        if (c == '\\')
        {
            return '/';
        }

        if ((uint)(c - 'A') <= ('Z' - 'A'))
        {
            return (char)(c + 32);
        }

        return c < '\u0080' ? c : char.ToLowerInvariant(c);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool PathEqualsIgnoreCase(ReadOnlySpan<char> a, ReadOnlySpan<char> b)
    {
        if (a.Length != b.Length)
        {
            return false;
        }

        for (int i = 0; i < a.Length; i++)
        {
            char ca = a[i];
            char cb = b[i];
            if (ca != cb && NormalizePathChar(ca) != NormalizePathChar(cb))
            {
                return false;
            }
        }

        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool PathStartsWithIgnoreCase(ReadOnlySpan<char> value, ReadOnlySpan<char> prefix)
    {
        if (value.Length < prefix.Length)
        {
            return false;
        }

        for (int i = 0; i < prefix.Length; i++)
        {
            char cv = value[i];
            char cp = prefix[i];
            if (cv != cp && NormalizePathChar(cv) != NormalizePathChar(cp))
            {
                return false;
            }
        }

        return true;
    }

    public static bool CheckPathDir(PathOptions pathOptions, string fullPath)
    {
        var span = fullPath.AsSpan();
        int lastSep = span.LastIndexOfAny('/', '\\');
        if (lastSep < 0)
        {
            return CheckPathDir(pathOptions, ReadOnlySpan<char>.Empty, span);
        }

        if (lastSep == 0 || (lastSep == 2 && span[1] == ':'))
        {
            return CheckPathDir(pathOptions, Path.GetDirectoryName(span), Path.GetFileName(span));
        }

        return CheckPathDir(pathOptions, span[..lastSep], span[(lastSep + 1)..]);
    }

    public static bool CheckPathDir(
        PathOptions pathOptions,
        ReadOnlySpan<char> directory,
        ReadOnlySpan<char> fileName
    )
    {
        if (
            pathOptions.pathFile is not null
            && !fileName.Equals(pathOptions.pathFile.Value.AsSpan(), StringComparison.OrdinalIgnoreCase)
        )
        {
            return false;
        }

        if (
            pathOptions.pathExtension is not null
            && !Path.GetExtension(fileName)
                .Equals(pathOptions.pathExtension.Value.AsSpan(), StringComparison.OrdinalIgnoreCase)
        )
        {
            return false;
        }

        var paths = pathOptions.paths;
        if (pathOptions.pathStrict)
        {
            for (int i = 0; i < paths.Length; i++)
            {
                if (PathEqualsIgnoreCase(paths[i].AsSpan(), directory))
                {
                    return true;
                }
            }
        }
        else
        {
            for (int i = 0; i < paths.Length; i++)
            {
                if (PathStartsWithIgnoreCase(directory, paths[i].AsSpan()))
                {
                    return true;
                }
            }
        }

        return false;
    }

    public static bool IsValidDate(string date)
    {
        var span = date.AsSpan();
        Span<Range> ranges = stackalloc Range[8];
        var parts = Split(span, ranges, '.');

        if (parts.Length != 3)
        {
            return false;
        }

        return IsValidDate(span, parts);
    }

    public static bool IsValidDateTime(string dateTime)
    {
        var span = dateTime.AsSpan();
        Span<Range> ranges = stackalloc Range[8];
        var parts = Split(span, ranges, '.');
        if (parts.Length == 3)
        {
            return IsValidDate(span, parts);
        }

        if (parts.Length == 4)
        {
            if (
                !int.TryParse(span[parts[0]], out int year)
                || !byte.TryParse(span[parts[1]], out byte month)
                || !byte.TryParse(span[parts[2]], out byte day)
                || !byte.TryParse(span[parts[3]], out byte hour)
            )
            {
                return false;
            }

            return year is >= 0 and <= 9999
                && month is >= 1 and <= 12
                && day is >= 1 and <= 31
                && hour <= 24;
        }

        return false;
    }

    private static bool IsValidDate(ReadOnlySpan<char> date, ReadOnlySpan<Range> parts)
    {
        Debug.Assert(parts.Length == 3);

        if (
            !int.TryParse(date[parts[0]], out int year)
            || !byte.TryParse(date[parts[1]], out byte month)
            || !byte.TryParse(date[parts[2]], out byte day)
        )
        {
            return false;
        }

        return year is >= 0 and <= 9999 && month is >= 1 and <= 12 && day is >= 1 and <= 31;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ReadOnlySpan<Range> Split(
        ReadOnlySpan<char> str,
        Span<Range> destination,
        char separator
    )
    {
        int length = str.Split(destination, separator);
        return destination[..length];
    }

    public static bool CheckFilePathField(
        string key,
        FrozenSet<string> files,
        FSharpOption<string>? prefix,
        FSharpOption<string>? extension,
        bool generateErrorMessage,
        out string file
    )
    {
        file = string.Empty;
        var lookup = files.GetAlternateLookup<ReadOnlySpan<char>>();
        var trimmed = key.AsSpan().Trim('\"');

        // Zero-allocation fast path when no prefix rewrite is needed and path uses single '/'.
        if (
            prefix is null
            && !trimmed.Contains('\\')
            && trimmed.IndexOf("//".AsSpan(), StringComparison.Ordinal) < 0
            && (extension is null || trimmed.EndsWith(extension.Value.AsSpan(), StringComparison.OrdinalIgnoreCase))
            && lookup.Contains(trimmed)
        )
        {
            return true;
        }

        using var sb = ZString.CreateStringBuilder();
        sb.Append(trimmed);
        if (trimmed.Contains('\\'))
        {
            sb.Replace('\\', '/');
        }
        if (sb.AsSpan().IndexOf("//".AsSpan(), StringComparison.Ordinal) >= 0)
        {
            sb.Replace("//", "/");
        }

        var hasAltExt =
            sb.AsSpan().IndexOf(".lua".AsSpan(), StringComparison.Ordinal) >= 0
            || sb.AsSpan().IndexOf(".tga".AsSpan(), StringComparison.Ordinal) >= 0;

        using var sb2 = ZString.CreateStringBuilder();
        if (hasAltExt)
        {
            sb2.Append(sb.AsSpan());
            sb2.Replace(".lua", ".shader");
            sb2.Replace(".tga", ".dds");
        }

        if (extension is not null)
        {
            var extensionSpan = extension.Value.AsSpan();
            if (!sb.AsSpan().EndsWith(extensionSpan, StringComparison.OrdinalIgnoreCase))
            {
                sb.Append(extensionSpan);
            }
            if (hasAltExt && !sb2.AsSpan().EndsWith(extensionSpan, StringComparison.OrdinalIgnoreCase))
            {
                sb2.Append(extensionSpan);
            }
        }

        bool isValid = lookup.Contains(sb.AsSpan()) || (hasAltExt && lookup.Contains(sb2.AsSpan()));
        if (prefix is null)
        {
            if (!isValid && generateErrorMessage)
            {
                file = sb.ToString();
            }
            return isValid;
        }

        var normalizedPrefix = prefix.Value.Contains('\\') ? prefix.Value.Replace('\\', '/') : prefix.Value;
        bool insertedPrefix = false;
        if (!sb.AsSpan().StartsWith(normalizedPrefix, StringComparison.OrdinalIgnoreCase))
        {
            sb.Insert(0, normalizedPrefix);
            insertedPrefix = true;
        }
        if (hasAltExt && !sb2.AsSpan().StartsWith(normalizedPrefix, StringComparison.OrdinalIgnoreCase))
        {
            sb2.Insert(0, normalizedPrefix);
        }
        isValid = lookup.Contains(sb.AsSpan()) || (hasAltExt && lookup.Contains(sb2.AsSpan()));

        if (
            !isValid
            && extension is not null
            && extension.Value.Equals(".txt", StringComparison.OrdinalIgnoreCase)
            && normalizedPrefix.Equals(
                "common/inline_scripts/",
                StringComparison.OrdinalIgnoreCase
            )
        )
        {
            using var noExtension = ZString.CreateStringBuilder();
            noExtension.Append(key.AsSpan().Trim('\"'));
            noExtension.Replace('\\', '/');
            noExtension.Replace("//", "/");
            if (!noExtension.AsSpan().StartsWith(normalizedPrefix, StringComparison.OrdinalIgnoreCase))
            {
                noExtension.Insert(0, normalizedPrefix);
            }
            isValid = lookup.Contains(noExtension.AsSpan());
        }

        if (!isValid && generateErrorMessage)
        {
            // Remove only a prefix added by this method. A complete path written by the
            // user must remain complete in the diagnostic.
            if (insertedPrefix)
            {
                sb.Remove(0, normalizedPrefix.Length);
            }
            file = sb.ToString();
        }

        return isValid;
    }
}
