# Lean verification for Paper II

Start here with Lean 4.26.0, Mathlib v4.26.0, Git, and Python 3.10 or newer. Run the following from this directory on a machine with access to the dependencies.

```sh
lake exe cache get
lake env python3 -B audit.py --all
```

The second command creates a temporary directory, checks the 244 rows of input against certificates.json, compiles all modules in dependency order, and runs the axiom checks. The default target of audit.py without --all is a subset. Allow time for the kernel reductions. No external optimizer supplies an axiom. A conventional Lake build is also possible with lake build. In the full repository, after that build, run the following from this directory to inspect the recorded signatures.

```sh
lake env lean -s96000 ../../02_validation/lean/signatures.lean
```

[PaperII.lean](PaperII.lean) assembles the paper results. The last two theorems distinguish the eleven real providers from the six required exterior ones. [AUDIT.txt](AUDIT.txt) records the latest axiom pass. The certificate search also generated supporting modules for applications beyond this manuscript. Inclusion in the module audit does not add those applications to the paper.
