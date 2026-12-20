let
  lib = import ./lib;
  types = lib.types;
  declaration.options = {
    limit = lib.mkOption {
      type = types.int;
      default = 64;
    };
    values = lib.mkOption { type = types.listOf types.int; };
  };
  parts = builtins.genList (n: { config, ... }: {
    config.values = lib.mkIf (n < config.limit) (lib.mkOrder (1000 - n) [ n ]);
  }) 256;
  result = lib.evalModules {
    modules = [
      declaration
      { config.limit = 128; }
    ]
    ++ parts;
  };
in
builtins.toJSON result.config.values
