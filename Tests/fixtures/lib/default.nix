{ n ? 40 }:
let
  add = import ./add.nix;
in
add n 2
