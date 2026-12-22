import NixLean.Runtime.Regex

open NixLean.Regex

#print axioms compileCached_eq

/-! A hit returns the program without a new cache. Errors are not stored. -/
#guard match compileCached {} "a(b|c)*" with
  | (.ok _, some cache) => cache.size == 1 && (compileCached cache "a(b|c)*").2.isNone
      && (compileCached cache "x").2.any (·.size == 2)
  | _ => false
#guard match compileCached {} "a(" with
  | (.error _, none) => true
  | _ => false

/-! A full cache starts again. -/
#guard
  let fill := (List.range 257).foldl (init := (({} : Cache), 0)) fun (cache, most) n =>
    let next := (compileCached cache s!"p{n}").2.getD cache
    (next, max most next.size)
  fill.1.size == 1 && fill.2 == 256
