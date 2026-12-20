{
  description = "NixLean, an experimental Nix language evaluator in Lean 4";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/1e69be93f90631933f1b6cb823bc985c152d2575";

  outputs =
    { nixpkgs, ... }:
    let
      eachSystem = nixpkgs.lib.genAttrs [
        "aarch64-darwin"
        "x86_64-darwin"
        "x86_64-linux"
        "aarch64-linux"
      ];
    in
    {
      devShells = eachSystem (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
        in
        {
          default = pkgs.mkShell {
            packages = [
              pkgs.lean4
              pkgs.nix
              pkgs.python3
              pkgs.nixfmt
            ]
            ++ pkgs.lib.optional pkgs.stdenv.isLinux pkgs.bubblewrap;
            LIX = "${pkgs.lix}/bin/nix";
            NIXLEAN_NIXPKGS = "${nixpkgs}";
          };
        }
      );
    };
}
