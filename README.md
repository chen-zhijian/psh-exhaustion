# Regularity of plurisubharmonic exhaustions and related problems

**Zhijian Chen and Bo Xiao** · Version 7 · 36 pages · Published 5 December 2026

[Read the paper](papers/paper_v7.pdf) · [arXiv:2612.09791](https://arxiv.org/abs/2612.09791) · [Lean 4 (partial)](verification/lean/) · [LaTeX source](papers/src/main.tex) · [Changes in Version 7](CHANGES_V7.md) · [Personal website](https://chen-zhijian.github.io/)

Nakano asked whether a complex manifold admitting a continuous plurisubharmonic (psh) exhaustion also admits a smooth one. In dimension two, Theorem 1.3 treats every connected normal complex surface. An arbitrary psh exhaustion on the surface, or on one proper resolution, suffices. The smooth exhaustion can be chosen to equal the real part of a holomorphic function near each singular point. Section 5 incorporates the main result of the former companion paper *Regularization of plurisubharmonic exhaustions on complex surfaces*.

In dimension three, Theorems 1.1 and 1.2 give quasi-projective and non-Kähler examples admitting locally Lipschitz psh exhaustions for which every $C^1$ psh function fails to be an exhaustion.

The paper also relates psh exhaustions on dual bundles to Hermitian metrics with plurisubharmonic weights. Theorem 1.4 gives a holomorphic convexity criterion for reduced complex spaces with a psh exhaustion and a holomorphic map to a Stein space whose reduced fibers have only compact or Stein irreducible components.

## Partial Lean 4 formalization

The [Lean project](verification/lean/) follows the numbering of [arXiv:2612.09791v1](https://arxiv.org/abs/2612.09791v1). The repository PDF above is Version 7 of the manuscript.

The project includes proofs of the logarithmic radius construction, the first-order splitting obstruction and descent of plurisubharmonic exhaustions under explicit hypotheses on a resolution. The four main theorems remain conditional on analytic and geometric inputs. The [theorem-by-theorem report](verification/lean/STATUS.md) lists these assumptions and the arguments already checked in Lean.

[Single-file source](verification/lean/ChenXiao261209791.lean) · [Theorem index](verification/lean/Theorems.csv) · [Build instructions](verification/lean/README.md#reproduce-the-checks)

## Versions and supporting material

- Earlier PDFs are available for [Version 6](papers/paper_v6.pdf), [Version 5](papers/paper_v5.pdf), [Version 4](papers/paper_v4.pdf), [Version 3](papers/paper_v3.pdf), [Version 2](papers/paper_v2.pdf), and [Version 1](papers/paper_v1.pdf). The [archive](archive/README.md) identifies their sources.
- The [supporting notes](supporting_notes/) contain the Grauert regularity and radius-criterion documents integrated into Version 3.
- The [review records](prompts_and_logs/review_notes/README.md) document earlier mathematical and editorial work.
- The [verification notes](verification/README.md) describe the build and the [release manifest](verification/build_manifest.json) records the source and PDF checksums.

## Build and verify

Run these commands from the repository root with Python 3 and a TeX distribution installed.

```sh
python verification/scripts/verify.py
python verification/scripts/build.py
python verification/scripts/build.py --engine pdflatex
```

The default XeLaTeX build writes to `build/xelatex/`. The pdfLaTeX build writes to `build/`. See the [licensing notice](LICENSE-NOTICE.md) for reuse information.
