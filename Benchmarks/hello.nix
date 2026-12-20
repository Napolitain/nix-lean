system:
let
  pkgs = import ./pkgs/top-level/impure.nix {
    inherit system;
    overlays = [ ];
    config = { };
  };
  hello = pkgs.hello;
in
builtins.toJSON {
  inherit (hello)
    pname
    version
    name
    system
    outputs
    outputName
    type
    ;
  inherit (hello.meta) description homepage;
}
