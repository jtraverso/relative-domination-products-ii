# Formal companion · version 1.0

The [Lean archive](relative-domination-lean-v1.0.zip) is the frozen project for Paper II. Its SHA-256 is

~~~text
993236e7ae730ef1d90d8876f0b2baffb85f3dc8c004474e20b2c31fe44efac6
~~~

The [project manifest](lean/SHA256SUMS) covers the 280 project modules, input, build configuration, and saved proof audit. Editorial rebuilds verify and reuse the archive. Changes to the paper, metadata, or guides do not regenerate it.

The [English guide](companion_en.pdf) and [Spanish guide](companion_es.pdf) give the reading order. For Theorem 2(2) start in [PaperII.lean](lean/PaperII.lean). The symbol OneColumn is a lower bound on all covers. Theorem sixExterior proves its equivalence with the product bound using six exterior representatives. Theorem indexedFive also supplies a cover of size five. No exterior copies of the real profiles are assumed.

The [statement inventory](../02_validation/lean/signatures.lean) and [Corollary 11 check](../02_validation/lean/Corollary11.lean) are external clients of this project. The latter checks the printed profiles, symmetry, and exactly which row is missed. These client checks do not add declarations to the frozen project. Run from the lean directory after lake build.

~~~sh
lake env lean -s96000 ../../02_validation/lean/signatures.lean
lake env lean -s96000 ../../02_validation/lean/Corollary11.lean
~~~
