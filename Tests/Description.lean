import NixLean.Eval.Builtins.ReadOnly

open NixLean NixLean.Store

/-- All store names below were observed with Nix 2.35.6 against a dummy
    store in read-only mode. Their existence on disk is never assumed.
    Tests/Description.py repeats the matching oracle queries. -/
private def basic : Description := {
  name := "demo"
  system := "x86_64-linux"
  builder := "/bin/sh"
  args := #[]
  outputs := ({} : Names).insert "out"
  env := .ofList [("builder", "/bin/sh"), ("name", "demo"), ("system", "x86_64-linux")]
  inputs := {}
  structured := false
}

private def drv := "/nix/store/7v2xbyjqwcffczb520wm89imfxx048cs-demo.drv"
private def output := "/nix/store/a4pm3q0zpnid3ifbx9hymhgb9k2j88wy-demo"

private def expected (path : String) : String :=
  "Derive([(\"out\",\"" ++ path ++ "\",\"\",\"\")],[],[],\"x86_64-linux\",\"/bin/sh\",[]," ++
  "[(\"builder\",\"/bin/sh\"),(\"name\",\"demo\"),(\"out\",\"" ++ path ++ "\"),(\"system\",\"x86_64-linux\")])"

private def ensure (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw <| IO.userError message

private def checkFixed (sha : SHA256) : IO Unit := do
  let sri := "sha256-AE6ck/uonbL4TvPTw9lPUDHb6t/9ZmXCqT03R7BfMxE="
  let hex := "004e9c93fba89db2f84ef3d3c3d94f5031dbeadffd6665c2a93d3747b05f3311"
  let nix32 := "049kbyq4fdrxm716arpxvzmdncah9zcw7lzk9vwb57d8zf9rqkh0"
  ensure (encode32 (sha "nixlean fixed-output fixture\n".toUTF8) == nix32) "incorrect digest encoding"
  for (bytes, result) in [(#[], ""), (#[255], "7z"), (#[8, 15], "03q8"),
      (#[0, 1, 2], "04080"), (#[0, 1, 2, 3], "01h4080"), (#[0, 1, 2, 3, 4], "0h1h4080")] do
    ensure (encode32 ⟨bytes⟩ == result) "incorrect short Nix32 vector"
  let .ok recursive := FixedOutput.parse sri "" .nar
    | throw <| IO.userError "valid SRI rejected"
  let .ok encoded := FixedOutput.parse nix32 "sha256" .nar
    | throw <| IO.userError "valid Nix32 rejected"
  ensure (recursive == encoded && recursive.hash == hex) "hash encodings disagree"
  let .error (.invalid _) := FixedOutput.parse ("2" ++ (nix32.drop 1).toString) "sha256" .nar
    | throw <| IO.userError "invalid Nix32 padding accepted"
  let .error (.invalid _) := FixedOutput.parse sri "sha1" .flat
    | throw <| IO.userError "conflicting hash types accepted"
  let desc := fun (mode : String) (f : FixedOutput) =>
    { basic with
      fixed := some f
      env := (basic.env.insert "outputHash" sri).insert "outputHashMode" mode }
  let r ← IO.ofExcept ((desc "recursive" recursive).plan sha)
  let n ← IO.ofExcept ((desc "nar" recursive).plan sha)
  ensure (r.drvPath == "/nix/store/w7gsywgdjf8mfz3zjpd19kvh7304awfx-demo.drv" &&
          r.outputPaths.get? "out" == some "/nix/store/yvg8ipjjby0yhk9k2a92gjrjhz7whsdz-demo")
    "incorrect recursive fixed paths"
  ensure (r.outputPaths == n.outputPaths && r.moduloHash == n.moduloHash && r.drvPath != n.drvPath)
    "mode spelling must affect only the derivation identity"
  let flat ← IO.ofExcept ((desc "flat" { recursive with method := .flat }).plan sha)
  ensure (flat.drvPath == "/nix/store/kgnphxyk352f31rglpp9fyr2xngl3dwq-demo.drv" &&
          flat.outputPaths.get? "out" == some "/nix/store/dwiwvw8s5iwwl4g7ph1h4flmhxp6gsr2-demo")
    "incorrect flat fixed paths"
  let .error _ := (desc "flat" { method := .flat, hash := "bad" }).plan sha
    | throw <| IO.userError "invalid fixed digest accepted"
  let d := { basic with inputs := basic.inputs.addOutput flat.drvPath "lib" }
  let .error _ := d.planUsing sha (.ofList [(flat.drvPath, flat.producer)])
    | throw <| IO.userError "invented fixed output accepted"

private def checkDeclared (sha : SHA256) : IO Unit := do
  for (algorithm, body, flat, nar) in [
      (DeclaredHash.md5, "zqUFNrTw/Jgh48WtIs749g==",
       "s5n0cq4vplxf6gyqbj3whl364zsph38z", "hlvys10g2rlbn0cspyjp3awcbk776rcv"),
      (.sha1, "FNyS1PA0iQQ+jIrUMucwF2ey6so=",
       "b27f7qa1789gkcs8vv78sv0idw7mlx85", "rn15rcjbv55q10s82w4yhks491b9z7hw"),
      (.sha512, "0qpA92/5VvKRLqQPpjjhfe0FEEpkaa+wLcWyEIn93oDaAqgFGcwaq0jjK5gjujOghTMBBNt5Qq3TbhTEqTkBVw==",
       "rpdlkgy4ain05f4fv41bxggzjv6sci83", "jkbkwg4mxyrlm877givizzhl2xbq0mnj")] do
    let sri := algorithm.label ++ "-" ++ body
    for (mode, prefixHash) in [(Ingestion.flat, flat), (.nar, nar)] do
      let .ok f := FixedOutput.parse sri "" mode | throw <| IO.userError "SRI declaration rejected"
      ensure (f.algorithm == algorithm && f.hash.length == 2 * algorithm.bytes)
        "declaration lost the algorithm or digest width"
      let path ← IO.ofExcept (fixedPath sha f "demo")
      ensure (path == "/nix/store/" ++ prefixHash ++ "-demo") "incorrect non-SHA256 output name"
      let .error _ := fixedPath sha { method := mode, hash := f.hash } "demo"
        | throw <| IO.userError "non-SHA256 digest accepted by the SHA256 source interface"
    let .ok zero := FixedOutput.parse algorithm.zeroSRI "" .flat
      | throw <| IO.userError "empty-hash warning produced an invalid SRI"
    let .ok declared := FixedOutput.parse "" algorithm.label .flat
      | throw <| IO.userError "empty declaration with an explicit hint rejected"
    ensure (zero == declared && zero.hash.all (· == '0')) "incorrect zero digest"
    let .error (.invalid _) := FixedOutput.parse sri "sha256" .nar
      | throw <| IO.userError "wrong algorithm accepted for a source"
  let .error (.unsupported _) := FixedOutput.parse "blake3-abc" "" .nar
    | throw <| IO.userError "experimental hash algorithm unexpectedly available"

def main : IO Unit := do
  let sha := Hash.Sha256.Fast.sha256
  checkFixed sha
  checkDeclared sha
  let plan ← IO.ofExcept (basic.plan sha)
  let nodes : Graph := .ofList [(drv, GraphNode.mk plan.aterm {} plan.outputPaths),
    ("unreachable", GraphNode.mk "ignored" {} {})]
  let serialized ← IO.ofExcept (graphJSON nodes drv)
  ensure (!serialized.contains "unreachable") "unrelated nodes emitted"
  let exact ← IO.ofExcept (graphJSON nodes drv serialized.utf8ByteSize)
  ensure (exact == serialized) "exact byte limit changed graph JSON"
  for limit in [0, serialized.utf8ByteSize - 1] do
    let .error _ := graphJSON nodes drv limit | throw <| IO.userError "graph exceeded its limit"
  ensure (basic.maskedATerm == expected "") "incorrect masked bytes"
  ensure (plan.aterm == expected output) "incorrect unmasked bytes"
  ensure (plan.drvPath == drv && plan.outputPaths.toList == [("out", output)]) "incorrect paths"
  ensure (({ basic with env := basic.env.insert "out" "overridden" }).maskedATerm == expected "")
    "masked ATerm depends on an overwritten variable"
  ensure (literal "\"\\\n\r\t$雪" == "\"\\\"\\\\\\n\\r\\t$雪\"") "incorrect ATerm escapes"
  for paths in [({} : Environment), .ofList [("out", "")], .ofList [("wrong", output)]] do
    let .error _ := basic.unmaskedATerm paths | throw <| IO.userError "incomplete output map accepted"
  for size in [0, 31, 33] do
    let .error _ := basic.plan (fun _ => ⟨Array.replicate size 0⟩)
      | throw <| IO.userError "invalid digest size accepted"
  let inputs : Inputs := {}
  let some projected := inputs.record [.output drv "out", .path drv, .output drv "out"]
    | throw <| IO.userError "direct inputs rejected"
  ensure (projected.references.toList == [drv] && projected.sources.toList == [drv] &&
          (projected.producers.getD drv {}).toList == ["out"]) "lost direct dependencies"
  ensure ((projected.record [.allOutputs drv]).isNone) "deep dependency silently dropped"
  let dependent := { basic with inputs := projected }
  let .error _ := dependent.plan sha | throw <| IO.userError "unknown producer accepted"
  let .error _ := dependent.planUsing sha (.ofList [(drv, ("malformed", false))])
    | throw <| IO.userError "malformed producer digest accepted"
  IO.println "derivation bytes, paths, references and rejection checks passed"
