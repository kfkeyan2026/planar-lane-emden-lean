# Concentration of positive solutions to the planar Lane–Emden system with two large exponents

This repository accompanies Qing Guo's manuscript. The [theorem index](THEOREMS.md) covers 69 numbered results. Lean verifies 68 under the conventions recorded below. The [declaration ledger](coverage.csv) links each result to its source files and describes the scope of the verification.

Appendix A.2 requires revision if A.1 allows signed scales. Its squared prefactors do not imply positivity. For a negative scale, the annulus used in the tail hypothesis is empty and the ordinary real logarithm of its inverse is undefined. The source includes the positive-scale result and a [signed-scale audit](SignedScaleAudit.lean). Lemma 5.12 and Proposition 5.13 use the positive blow-up scale of the main text. A disk example in the formalization treats a signed-scale extension of Lemma 5.12.

## Verification

From a Git checkout, restore the selected R56 dependency files with `python restore_r56.py /path/to/PDELibNext-R56-source.zip`. The R56 archive was supplied privately. The repository records its SHA-256 digest and the compatibility changes for the selected modules. The source ZIP supplied to the author already contains the restored files.

With elan, Lake and Python 3.9 or later on PATH, run these commands at the repository root.

```sh
lake exe cache get
lake build ArxivVerification VerificationUpdates
python verify.py
```

The main project uses Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The native R56 subproject has its own toolchain, Lean 4.36.0-rc2, and mathlib `1d2d28f3e26701df896ceae6d5f96e5fb8be4519`. For that subproject, run `lake exe cache get` inside `native-R56` to populate its mathlib cache.

The verification script checks source hashes, builds both projects and runs their Lean audits. The declaration audits allow `propext`, `Classical.choice` and `Quot.sound`. The supplemental audits replay declarations in Lean's kernel. The [verification summary](verification/summary.json) records the toolchains and manuscript hash. The [replay index](verification/kernel-replay.tsv) lists module-level audit results.

## Mathematical libraries

R56 supplies the Green kernel, finite-exponent radial profiles, translation-mode estimates, augmented inverses and energy-space results. The project also uses elliptic and distributional regularity tools from [openai/math](https://github.com/openai/math) and [qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry). The [notices directory](notices/) contains upstream notices, licenses and compatibility patches.
