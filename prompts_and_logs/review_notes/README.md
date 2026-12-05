# Mathematical and editorial reviews

## 21 November 2026 — version 6 publication

The [release notes](../../CHANGES_V6.md) compare the manuscript with Version 5. The [Version 6 verification record](https://github.com/chen-zhijian/psh-exhaustion/blob/1b5f01d58e0b29629c64803f38d3d03eea40d6ad/verification/README.md) documents the restored quotation marks around “continuous semipositive Hermitian metric” and the checks on the corrected Version 6 PDF.

## 8 November 2026 — version 5 publication

The [initial publication record](publication-2026-11-08.txt) documents the unchanged supplied source and 40-page PDF, technical checks, visual inspection, and existing minor formatting warnings at the first upload. Its warning allowance and preservation of the supplied PDF describe that initial upload only. The subsequent [formatting record](formatting-2026-11-08.txt) describes the quotation-mark and line-wrapping corrections and the replacement PDF built from the corrected source, retaining Version 5 and the mathematical content.

The later [XeLaTeX record](xelatex-2026-11-08.txt) describes three additional typesetting adjustments and build support for both pdfLaTeX and XeLaTeX, using separate auxiliary files and strict overfull/underfull checks. pdfLaTeX remained the canonical publication engine at that stage. The historical publication and formatting records are unchanged.

The subsequent [XeLaTeX publication record](xelatex-publication-2026-11-08.txt) documents XeLaTeX becoming the default build and canonical publication engine at the author's request. This changes the publication output without changing the manuscript source from commit `82b06d2` or the Version 5 designation. The earlier XeLaTeX record is preserved unchanged.

[Changes in Version 5](../../CHANGES_V5.md) summarizes the expanded convexity theorem and other manuscript revisions. These publication and formatting tasks did not perform a new mathematical audit. The [archived Version 5 manifest](../../archive/version-5-2026-11-08/build_manifest.json) records this release. The Version 4 source and manifest are preserved in its [dated archive](../../archive/version-4-2026-11-05/).

## 5 November 2026 — version 4

The [dated revision record](revision-2026-11-05.txt) describes the reorganized introduction, terminology and reference updates, and the editorial review throughout Sections 2–6. Theorem 3.4 and Proposition 5.3 now use numbered equivalence statements, and Theorem 6.1 is explicitly identified with Theorem 1.4. The title is **Regularity of plurisubharmonic exhaustions and related problems**. See [Changes in Version 4](../../CHANGES_V4.md) for the revision summary and the [current build manifest](../../verification/build_manifest.json) for the published source, PDF, and release checks. The Version 3 source and build manifest are preserved in the [dated archive](../../archive/version-3-2026-11-03/).

## 3 November 2026 — version 3

The [dated revision audit](revision-2026-11-03.txt) records integration of the Grauert regularity and radius-criterion notes, the strengthened $C^1$ obstruction, the regularity criterion for differentiable, local Hölder, and real analytic classes, and the direct check of Enoki's 1981 article. A final editorial review unified notation and removed repetition while retaining the detailed deductions. All 32 numbered statements and 99 labels were preserved during that final pass; version 3 changes the mathematical content of version 2.

That initial 30-page editorial revision passed compilation, cross-reference, and visual checks. The subsequent [introduction revision](introduction-2026-11-03.txt) records the new abstract, applications to earlier problems, attribution qualifications, and removal of the forced page break after the table of contents. The [current build manifest](../../verification/build_manifest.json) records the latest source/PDF hashes and release checks. The bibliography retains alphabetic labels matching the Grauert note. Earlier version PDFs and dated review records remain unchanged; the version 2 source and build manifest are also archived. The [supporting notes](../../supporting_notes/) preserve the supplied revision inputs, while the integrated manuscript states the current results.

## 30 October 2026 — version 2

The [dated revision audit](revision-2026-10-30.txt) records the four-line abstract, expanded proof details, and removal of redundant qualifications. All 29 formal statements are unchanged after whitespace normalization. The 24-page PDF passed compilation and visual checks, and the published source/PDF hashes are recorded in the build manifest. The previous release's metadata and PDF are preserved.

## 29 October 2026 — version 1

The supplied 43-page revision was reviewed section by section and condensed into six sections with eight subsections and a table of contents. The audit found no substantive mathematical flaw requiring a principal theorem to be withdrawn or weakened. This records the reviewers' findings, not a proof certificate or external journal review.

- [Threefold audit](threefold-audit.txt): first-order metric obstruction, the Lipschitz endpoint of the cusp estimate, global metric gluing, radius criterion, and compactly supported Hironaka modification.
- [Surface audit](surface-audit.txt): the continuous minimal kernel, level-current averaging and its Lelong-number estimate, the exact scope of the Dinh–Nguyễn–Sibony theorem, Hodge index, full boundary support, and the separate existence criteria.
- [Curve-fibering audit](curve-audit.txt): geometric fiber cycles for singular sources, uniform area and compactness, noncompact-component stability, and the cited convexity criteria.

The revision makes the extension of the local flat boundary metric to a global smooth metric explicit and defines the current-energy notation. It retains the necessary exhaustion correction in the cited boundary-collar argument. An independent second reading of the central surface proof found no additional gap.

Repeated theorem summaries, the redundant product/fivefold example, projective cases implied by the stronger surface theorem, the compactifier status table, and a long parameter-family discussion were removed. Their historical statements remain in the archived intake source. The title, authors, principal conclusions, and explicit unresolved questions are preserved.

The cited primary inputs were checked as described in the section reports. Where direct access was unavailable, the reports identify the supporting source used. The 2026 elliptic-neighborhood preprint remains an explicit dependency of a separate existence criterion, not of the principal regularization theorem.

See [the build manifest](../../verification/build_manifest.json) for current source/PDF checksums and the intake-source checksum. Compilation, reference checks, archive-integrity checks, and PDF inspection establish technical consistency only.
