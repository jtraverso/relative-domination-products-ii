# Reproduce the checks

Run `python3 -B verify_package.py` with Python 3.10 or later. The paper check compares the reading copy, result order, mapped declarations, signature inventory, axiom log, masks, figure edges, leaf counts, and both ordered lists of the fractional proof. The witness check independently tests the finite eleven-row inequalities and both sharp examples. These checks need only the standard library.

For a clean kernel build follow [the Lean instructions](../05_formalization/lean/README.md). The optional [Certo Math replay](certo/README.md) covers the optimization supports only.

In a separate working copy, run `sh typeset.sh` to rebuild the reading copies and PDFs. This requires XeLaTeX with Latin Modern, TikZ, and the packages in the source, Poppler, and ImageMagick. PDF timestamps and other toolchain details can change binary hashes. Preserve the original reviewed files when comparing the integrity manifests.

The test for Corollary 11 reads the real and exterior masks from the manuscript and compares them with FourWords.lean and Separation.lean. It also rejects a deliberately altered copy. Run the following with Poppler installed to check the PDF text as well.

~~~sh
python3 -B masks.py --pdf
~~~
