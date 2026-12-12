# Verification

The [36-page Version 7 PDF](../papers/paper_v7.pdf) was compiled from the [corrected source](../papers/src/main.tex) with the title-page date set to 4 December 2026. The [release manifest](build_manifest.json) records the SHA-256 hashes and byte counts of the published files and the original submission.

## Check the release

Run these commands from the repository root with Python 3 and a TeX distribution installed.

```sh
python verification/scripts/verify.py
python verification/scripts/build.py
python verification/scripts/build.py --engine pdflatex
```

The first command checks the source and PDF hashes, source references and citations, table of contents, local links and archived files. The other two commands each compile the source three times. XeLaTeX writes to `build/xelatex/main.pdf` and pdfLaTeX to `build/main.pdf`. The build script sets the manuscript date for `\today` to match the title page. To select a particular compiler, pass `--executable PATH` with the corresponding engine.

## Lean 4 proofs

The [Lean project](lean/) follows [arXiv:2612.09791v1](https://arxiv.org/abs/2612.09791v1). The [status report](lean/STATUS.md) gives the mathematical assumptions of the formalized results. The four main theorems still require proofs of substantial analytic and geometric inputs.

The following commands run the separate Lean checks with Lean 4.24.0 and Python 3.10 or later.

```sh
cd verification/lean
python verify.py --standalone ChenXiao261209791.lean
```

This builds the modules, checks the theorem signatures and standalone source, audits foundational axioms, and regenerates the [theorem index](lean/Theorems.csv). The [project README](lean/README.md) also gives commands that require only Lean and Lake.

## Version 7 typesetting

Three XeLaTeX passes with TeX Live 2026 produced the release PDF. The introduction gives the affirmative answer to Nakano's question in dimensions $n\leq 2$ and the counterexamples in dimensions $n\geq 3$. The backreferences for bibliography item [24] on page 36 include page 4.

All 210 internal links resolve to named destinations, and the six section start pages agree with the printed table of contents. A separate three-pass pdfLaTeX build also produced 36 pages. Both final logs show resolved references, with no missing characters or overfull or underfull boxes. With shell escape disabled, pdfLaTeX reported a warning from `epstopdf`.

The [Version 6 archive](../archive/version-6-2026-11-21/) contains the preceding source and release manifest. See the [archive index](../archive/README.md) for earlier releases.
