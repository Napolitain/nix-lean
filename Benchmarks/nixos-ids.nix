let
  lib = import ./lib;
  result = lib.evalModules { modules = [ ./nixos/modules/misc/ids.nix ]; };
in
builtins.toJSON result.config.ids
