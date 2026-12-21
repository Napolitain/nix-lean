# SHA-256 dependency

These six files come from [The Fold Lab's lean4-hash](https://github.com/pure-algebra/lean4-hash/tree/ab7eda433f0390fde7aa240189761540c9744c79/Hash/Sha256)
at commit `ab7eda433f0390fde7aa240189761540c9744c79` under the [MIT license](LICENSE).

The Nix path format needs SHA-256. Lean 4.35's standard library has no
such primitive. We use `Hash.Sha256.Fast.sha256`, its transitive dependencies
and the library's bridge to its byte-level specification. Keeping these
files in the source tree allows offline Lake and Nix builds. No network
fetch, foreign code or hash subprocess is needed at evaluation time.

For Lean 4.35, ten applications of deprecated Lean lemmas in `Spec`, `Impl`
and `Fast` use the new names `ite_eq_left`, `ite_eq_right`, `dite_eq_left`
and `dite_eq_right`. We also reword one comment heading in `Vec` so
the project-wide proof integrity scan can run on all six sources. No
algorithm or theorem statement was changed.
