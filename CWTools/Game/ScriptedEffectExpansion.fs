namespace CWTools.Games

open System
open System.Collections.Generic
open CWTools.Common
open CWTools.Utilities.Position

/// One scripted effect expanded for a concrete parameter set and caller scope.
/// Results describe this effect only; nested effects are reached through `callees`.
type internal ScriptedEffectExpansion =
    { key: string
      /// Shared by every caller scope, because variable names do not depend on it.
      variables: Map<string, ResizeArray<string * range>>
      eventTargets: (string * range * Scope) list
      callees: Lazy<ScriptedEffectExpansion list> }

module internal ScriptedEffectExpansion =
    /// Maximum number of nested scripted-effect calls followed from a call site.
    [<Literal>]
    let MaxDepth = 12

    /// Nodes reachable from `root` through at most `maxDepth` call edges, each listed once in
    /// the order in which a depth-first walk over every call path would first reach it.
    /// Walking the paths themselves is exponential for shared or mutually recursive effects,
    /// so a node is re-entered only when it is reached with more depth left than before.
    let collectReachable (maxDepth: int) (keyOf: 'Node -> string) (calleesOf: 'Node -> 'Node list) (root: 'Node) =
        let bestRemaining = Dictionary<string, int>(StringComparer.Ordinal)
        let reached = ResizeArray<'Node>()

        let rec visit remaining node =
            let key = keyOf node
            let known, previous = bestRemaining.TryGetValue key

            if not known || previous < remaining then
                bestRemaining.[key] <- remaining

                if not known then
                    reached.Add node

                if remaining > 0 then
                    for callee in calleesOf node do
                        visit (remaining - 1) callee

        visit maxDepth root
        reached.ToArray()
