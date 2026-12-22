import NixLean.Proofs.Interpreter

/-!
Top-level action including the actual global heap and JSON serialization.
The heap, evaluator and bytecode guards are stated separately.
-/
namespace NixLean.Interpreter
open NixLean.Runtime

def initial (config : Config) : Machine :=
  let image := profileGlobals config
  {config, heap := image.heap, globals := image.frame}

theorem init_globals (config : Config) (capacity : (initial config).heap.size ≤ config.maxCells) :
    installGlobals.run.run {config} = pure (.ok (initial config).globals, initial config) := by
  have g : (get : EvalM Machine).run.run {config} = pure (.ok {config}, {config}) := rfl
  have fresh : ({config} : Machine).heap.isEmpty = true := rfl
  rw [installGlobals, bind_ok g, ite_eq_left fresh, bind_ok g, bind_ok g,
      ite_eq_right (show ¬ (profileGlobals config).heap.size > config.maxCells from
        Nat.not_lt.mpr capacity)]
  rfl

private theorem json (prim : Primitives) (config : Config) (dir : String)
    {e : Expr} {depth spent : Nat} {k : Kind} {out : Core.Outcome}
    (capacity : (initial config).heap.size ≤ config.maxCells)
    (fuel : 0 < depth) (ty : Typed k out)
    (run : ((operations prim depth).eval
      {frames := .table (initial config).globals .empty .full, dir} e).run.run (initial config) =
        pure (observe out, advance (initial config) spent)) :
    Runtime.run prim config dir e .json depth =
      pure (out.map Pipeline.scalarJSON, {expressions := spent}, (initial config).heap.size) := by
  obtain ⟨depth, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show depth ≠ 0 by omega)
  have updates : ({expressions := spent} : Stats) = (advance (initial config) spent).stats := by
    simp [initial, advance]
  rw [updates, Runtime.run, Runtime.runWith, bind_ok (init_globals config capacity)]
  cases ty with
  | error d =>
    rw [observe] at run
    rw [bind_error run]
    rfl
  | int i =>
    rw [observe, value] at run
    rw [bind_ok run]
    rfl
  | bool b =>
    rw [observe, value] at run
    rw [bind_ok run]
    rfl

/-- The JSON entry point, including installation of the global frame, the
    value renderer, and the complete statistics and final heap size. -/
theorem run_json {e : Expr} {k : Kind} {budget : Nat} (h : Fragment e k budget)
    (prim : Primitives) (config : Config) (dir : String) (depth : Nat)
    (hc : (initial config).heap.size ≤ config.maxCells)
    (hd : budget ≤ depth) (hs : budget ≤ config.maxSteps) :
    ∃ t, Pipeline.lower e = .ok t ∧ ∃ spent, 0 < spent ∧ spent ≤ budget ∧
      Runtime.run prim config dir e .json depth =
        pure ((Core.eval t []).map Pipeline.scalarJSON,
          {expressions := spent}, (initial config).heap.size) := by
  obtain ⟨t, lower, ty, run, _, _⟩ := fragment_correct h
  obtain ⟨spent, pos, bound, finished⟩ := run prim _ (initial config) depth
    (globals_frame _ dir) hd (by simpa [initial] using hs)
  exact ⟨t, lower, spent, pos, bound, json prim config dir hc (by omega) ty finished⟩

/-- Under the actual step, heap, depth and bytecode guards both engines
    return the same JSON scalar or the same full source diagnostic. -/
theorem run_checked {e : Expr} {k : Kind} {budget : Nat} {t : Core.Term}
    (h : Fragment e k budget) (lower : Pipeline.lower e = .ok t)
    (opts : Core.Optimizations) (prim : Primitives) (config : Config) (dir : String) (depth : Nat)
    (hc : (initial config).heap.size ≤ config.maxCells)
    (hd : budget ≤ depth) (hs : budget ≤ config.maxSteps)
    (count : (Pipeline.compileWith t opts).count ≤ 2000000)
    (nesting : (Pipeline.compileWith t opts).depth ≤ 1024) :
    ∃ spent, 0 < spent ∧ spent ≤ budget ∧
      Runtime.run prim config dir e .json depth =
        pure (Pipeline.execute (Pipeline.compileWith t opts),
          {expressions := spent}, (initial config).heap.size) := by
  obtain ⟨t', ht, rest⟩ := run_json h prim config dir depth hc hd hs
  rw [lower] at ht
  cases ht
  rw [Pipeline.compileWith, Compiler.checked_compile_correct _ _ count nesting]
  exact rest

/-- The actual builtin catalogue fits the default heap even when freshly built. -/
theorem default_capacity (files : Files) (cache : Bool) :
    (initial {files, cacheGlobals := cache}).heap.size ≤
      ({files, cacheGlobals := cache} : Config).maxCells := by
  change (globalsFor cache).heap.size ≤ 1000000
  rw [globalsFor_eq]
  decide +kernel

theorem depth_exhausted (prim : Primitives) (env : Env) (s : Machine) (e : Expr) :
    ((operations prim 0).eval env e).run.run s =
      pure (.error ⟨"resource", "evaluation depth exceeded", e.pos⟩, s) := rfl

theorem globals_exhausted (config : Config) (capacity : config.maxCells < (initial config).heap.size) :
    installGlobals.run.run {config} =
      pure (.error ⟨"resource", "heap cell limit exceeded", {}⟩, {config}) := by
  have g : (get : EvalM Machine).run.run {config} = pure (.ok {config}, {config}) := rfl
  have fresh : ({config} : Machine).heap.isEmpty = true := rfl
  rw [installGlobals, bind_ok g, ite_eq_left fresh, bind_ok g, bind_ok g,
      ite_eq_left (show (profileGlobals config).heap.size > config.maxCells from capacity)]
  rfl

end NixLean.Interpreter
