# Parsing files ahead of their import

Reading, parsing and checking files takes about a quarter of the instructions
of a NixOS system evaluation. Other cores can do this work while the evaluator
runs. The [loader](../NixLean/CLI/ParseAhead.lean) looks through each parsed
file for literal paths and starts a task for every file that they name. When
the evaluator imports such a file, it takes the finished tree.

## Which files

* Paths in lists and after `import` are always followed. Other literal paths,
  such as the argument of `callPackage`, count when the file has at most 64.
* Only files below `/nix/store` are read ahead, since they cannot change.
* The path must lie in the read root and be canonical. Anything else, and any
  error, is left to the evaluator, which then reports it as before.

A file may be read although the evaluation never imports it. It has no effect on
the result. A file whose task has not started is parsed by the evaluator itself,
and one that is being parsed is waited for.

## Order of names

The parser sorts the names of `let` groups, recursive sets and patterns by their
position in a symbol table that grows with every import. A task cannot know that
table. It parses with an empty one, keeps source order and returns its names in
grammar order. At the import, the evaluator adds these names to its table and
[settles](../NixLean/Syntax/Settle.lean) the order, rebuilding only what
changes. Merged definitions of a recursive set depend on the order in a way that
cannot be repaired later, so such files are parsed by the evaluator.

[The test](../Tests/ParseAhead.lean) compares the settled tree, its positions and
its names with an ordinary import for five symbol tables per file. It accepts
directories, and CI runs it over the pinned nixpkgs.

```sh
lake build parse-ahead
.lake/build/bin/parse-ahead "$NIXLEAN_NIXPKGS"
```

## Sharing between threads

Lean counts references to values that several threads can reach with atomic
instructions, which would slow down every use of a tree. A finished tree is
therefore marked as permanent. It is never freed, and its references are not
counted. The [trusted base](../TRUSTED_COMPUTING_BASE.md) lists the assumption.

## Cost

Total processor time and memory increase, because some files are parsed for
nothing. On one core this would only delay the evaluator, so the loader stays off
when the process may use a single core. It reads that from `/proc/self/status`
and does not notice time quotas of containers. `nixlean session` does not parse
ahead. `--no-parse-ahead` turns it off everywhere.
