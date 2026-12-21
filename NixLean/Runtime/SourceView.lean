import NixLean.Runtime.CorePackage

namespace NixLean.Runtime

/-- File operations use physical names only inside the original capability.
    Imported source positions and relative paths retain the logical name. -/
structure ProjectedPath where
  logical : String
  physical : String
  viewed : Bool := false

private def sourceRoot (path : String) : Option String := do
  let baseName := storeDir ++ "/"
  guard (path.startsWith baseName)
  let some name := (path.drop baseName.length).toString.splitOn "/" |>.head? | none
  return baseName ++ name

/-- The caller normalizes the entire absolute path before lookup. Only opaque
    context for the exact root may be consumed. A matching prefix alone
    conveys no authority. The map contains only complete unfiltered archives
    obtained through the current file provider. -/
def projectSource (p : Pos) (path : String) (ctx : List Dependency) (core : Bool)
    (followFinal := true) : EvalM ProjectedPath := do
  let plain := ProjectedPath.mk path path false
  let missing := "realizing a string context requires a Nix store"
  if core || !(← get).config.sourceView then
    unless ctx.isEmpty do failAt p "unsupported" missing
    return plain
  let some key := sourceRoot path
    | if ctx.isEmpty then return plain else failAt p "unsupported" missing
  let some origin := (← get).sourceRoots[key]?
    | if ctx.isEmpty then return plain else failAt p "unsupported" missing
  unless ctx.isEmpty || ctx == [.path key] do failAt p "unsupported" missing
  let base := (← get).config.files
  let components := ((path.drop key.length).toString.splitOn "/").tail
  let mut physical := origin
  -- A copied absolute link or an ancestor link could designate a different
  -- object in a store. Fail closed rather than follow it on the host.
  for part in components ++ [""] do
    if !part.isEmpty || followFinal then
      let kind ← ofExcept ((← base.fileType physical).mapError fun msg => Diagnostic.mk "io" msg p)
      if kind == some "symlink" then
        failAt p "unsupported" "following symlinks in a projected source requires a store"
    if !part.isEmpty then
      if part == "." || part == ".." || part.contains '\x00' then
        failAt p "io" "invalid source component"
      physical := physical ++ "/" ++ part
  return ⟨path, physical, true⟩

/-- Keep the implicit default.nix component in the logical import name
    and validate that final hop independently before reading the file. -/
def ProjectedPath.importName (path : ProjectedPath) (files : Files) (p : Pos)
    (resolved : String) : EvalM String := do
  if !path.viewed then return resolved
  if resolved == path.physical then return path.logical
  let child := path.physical ++ "/default.nix"
  if resolved != child then failAt p "unsupported" "projected import changed its source"
  let kind ← ofExcept ((← files.fileType child).mapError fun msg => Diagnostic.mk "io" msg p)
  unless kind == some "regular" do failAt p "unsupported" "projected default.nix must be a regular file"
  return path.logical ++ "/default.nix"

end NixLean.Runtime
