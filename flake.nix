{
  description = "NixLean, an experimental Nix language evaluator in Lean 4";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/1e69be93f90631933f1b6cb823bc985c152d2575";

  outputs =
    { self, nixpkgs, ... }:
    let
      eachSystem = nixpkgs.lib.genAttrs [
        "aarch64-darwin"
        "x86_64-linux"
        "aarch64-linux"
      ];
    in
    {
      packages = eachSystem (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          src = pkgs.lib.fileset.toSource {
            root = ./.;
            fileset = pkgs.lib.fileset.unions [
              ./lean-toolchain
              ./builtins.json
              ./lake-manifest.json
              ./lakefile.toml
              ./NixLean
              ./vendor/lean4-hash
              ./vendor/nix
              ./NixLean.lean
              ./Main.lean
              ./Benchmarks/Checkpoint.lean
              ./Benchmarks/Incremental.lean
              ./Benchmarks/ReadCache.lean
              ./Benchmarks/Retention.lean
              ./Benchmarks/modules.nix
              ./Benchmarks/hello.nix
              ./Benchmarks/nixos-ids.nix
              ./examples
              ./Tests
              ./scripts
            ];
          };
        in
        {
          default = pkgs.stdenv.mkDerivation {
            pname = "nixlean";
            version = "0.1.0";
            inherit src;
            nativeBuildInputs = [
              pkgs.lean4
              pkgs.python3
            ];
            postPatch = pkgs.lib.optionalString pkgs.stdenv.hostPlatform.isLinux ''
              substituteInPlace NixLean/CLI/Metadata.lean \
                --replace-fail '["/run/current-system/sw/bin", "/usr/bin", "/bin"]' '["${pkgs.coreutils}/bin"]'
            '';
            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR/home"
              mkdir -p "$HOME"
              export LEAN_NUM_THREADS="$NIX_BUILD_CORES"
              lake build nixlean
              runHook postBuild
            '';
            doCheck = true;
            checkPhase = ''
              runHook preCheck
              bash scripts/check.sh
              runHook postCheck
            '';
            installPhase = ''
              runHook preInstall
              install -Dm755 .lake/build/bin/nixlean "$out/bin/nixlean"
              install -Dm644 vendor/nix/COPYING "$out/share/licenses/nixlean/nix/COPYING"
              install -Dm644 vendor/nix/fetchurl.nix "$out/share/nixlean/corepkgs/fetchurl.nix"
              install -Dm644 vendor/lean4-hash/LICENSE "$out/share/licenses/nixlean/lean4-hash/LICENSE"
              runHook postInstall
            '';
            meta.mainProgram = "nixlean";
          };
          nix-source = pkgs.nix.src;
          lix-source = pkgs.lix.src;
        }
      );
      checks = eachSystem (system: {
        inherit (self.packages.${system}) default;
      });
      formatter = eachSystem (system: nixpkgs.legacyPackages.${system}.nixfmt);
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
            ++ pkgs.lib.optional pkgs.stdenv.hostPlatform.isLinux pkgs.bubblewrap;
            LIX = "${pkgs.lix}/bin/nix";
            NIXLEAN_NIXPKGS = "${nixpkgs}";
          };
        }
      );
    };
}
