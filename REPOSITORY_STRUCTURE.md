# Repository structure

The canonical source is the [English manuscript](preprints/RELATIVE_DOMINATION/01_manuscript/relative_domination_en.tex). All five directories are under [RELATIVE_DOMINATION](preprints/RELATIVE_DOMINATION).

| Directory | Contents |
|---|---|
| 01_manuscript | English TeX, PDF, GitHub reading copy, and figure |
| 02_validation | Statement and literature reviews, signature inventory, checks of axioms and typesetting |
| 03_reproducibility | Python checks, rendering, optional Certo replay |
| 04_integrity | SHA-256 manifest of the other edition files |
| 05_formalization | English and Spanish companions, complete Lean project, and its separate archive |

The root manifest covers all tracked files except itself. The distribution omits the root manifest and the archives directory to prevent self-inclusion. Its detached digest is stored alongside the ZIP. Each archive extracts directly into a fresh directory.
