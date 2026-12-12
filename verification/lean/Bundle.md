# Squared norms, averaging and the incidence map

[Chen and Xiao, arXiv:2612.09791v1, §3](https://arxiv.org/pdf/2612.09791v1#page=10) · [Lean source](ChenXiao/Bundle.lean)

The declarations in `ChenXiao.Bundle` give **conditional reductions**. A concrete holomorphic line bundle, an integration theory and the regularity classes in (3.1) still have to be supplied. The source separates the hypotheses about these objects from the arguments that use them.

## Definitions

For a function $f$ on $X$, `Exhausts` asks that each strict sublevel $\{f<c\}$ lie in a compact subset of $X$. This is equivalent to relative compactness on a Hausdorff space. It does not require a discontinuous function to have closed sublevels.

`Space` specifies compactness, open sets, regularity, upper semicontinuity, admissible disc traces and a circle mean. A disc trace consists of a centre and a boundary parametrization. In an analytic model these must come from a single holomorphic disc defined past the closed unit disc. `PshOn` requires upper semicontinuity and the disc submean inequality. `Good` requires these and the selected regularity on a neighbourhood of each point. `Has` quantifies over functions satisfying both `Good` and `Exhausts`.

For the arbitrary-exhaustion criterion one can choose real-valued functions and trivial extra regularity after replacing the initial exhaustion by $\max(\rho,0)$. The closure of psh functions under this truncation and the link with extended values remain to be supplied in that model.

## What the proofs establish

| Paper | Lean declarations | Argument |
|---|---|---|
| Lemma 3.1 and the norm direction of Proposition 3.5 | `chart_agreement`, `glue_norm`, `lowerOfContinuous`, `finiteBound`, `comparison_exhausts`, `norm_good`, `squaredNorm`, `line` | The transition factors cancel, so the local expressions glue uniquely. A finite subcover converts local positive bounds for the ratio of squared norms into a global sublevel bound. Off the zero section the logarithmic formula gives the psh property by addition and exponentiation. The extension rule then applies. |
| Lemma 3.2 | `below_somewhere`, `orbit_exhausts`, `orbit_invariant`, `orbit_submean` | A normalized monotone mean below $c$ forces one orbit value below $c$. Inversion puts the original point in the saturation of a compact set. Right invariance gives orbit invariance. Fubini and monotonicity transfer the disc inequality. |
| Regularity in Lemma 3.2 | `uniform_bound`, `orbit_continuous`, `derivative_estimate`, `taylor_limit` | A uniform bound for a difference passes to the means. Apply it to an equicontinuous family, rotated derivatives, or remainders of Taylor polynomials. |
| Input to Propositions 3.3 and 3.5 | `orbit_upper`, `averagedFamily` | A local majorant in the group variable yields upper semicontinuity, also for the discontinuous case. The mean is passed to the chart construction together with the submean inequality, exhaustivity, regularity and rotation invariance. |
| Remark 3.1 | `graphs_connect`, `constant_along_chain`, `sweep_obstruction`, `restriction_obstruction` | A graph through a point meeting the zero section gives a chain of at most two compact curves. Constancy propagates along the chain. A constant exhaustion contradicts noncompactness. Proper restriction transfers the obstruction. |
| Corollaries 3.6 and 3.7 | `pull_exhausts`, `choose_level`, `flatten`, `flatten_on_neighborhood`, `flatten_identity`, `flatten_good`, `sublevel_image`, `flatten_exhausts`, `vector_reduction`, `vector` | Pull back through the proper projection. In the converse choose a bound over the compact neighbourhood, flatten, prove the identity on every fibre and descend compact containment. |
| Remark 3.2 | `vectorForward`, `cutoff_not_analytic` | The forward direction uses no cutoff. The real analytic identity principle contradicts simultaneous flatness and growth at infinity. This argument concerns the construction alone. |

For the incidence projection $b$ let $Z$ denote the zero section downstairs, and choose an open neighbourhood $U$ of $Z$ contained in a compact set. An upper bound on the pullback of that compact set gives a threshold $c$. For the inverse $j$ away from $Z$, the construction is

$$
\rho(y)=
\begin{cases}
0 & y\in Z,\\
\chi_c(Q(j(y))) & y\notin Z.
\end{cases}
$$

It vanishes on all of $U$ and satisfies $\rho\circ b=\chi_c\circ Q$. Given $a$, choose $A$ so that $\chi_c(t)<a$ implies $t<A$. Surjectivity then gives

$$
\{\rho<a\}= b\bigl(\{\chi_c(Q)<a\}\bigr)
\subseteq b\bigl(\{Q<A\}\bigr).
$$

The proof uses the compact image of a compact set containing $\{Q<A\}$. Thus the same argument covers both degrees of regularity in the two corollaries.

## Remaining mathematical inputs

* `NormCharts` takes the frame formula, the pullbacks of the psh weights, the psh logarithm of the squared fibre coordinate off zero, restriction, regularity of products and removability across the zero section as inputs. `add_psh` and `exp_psh` use scalar monotonicity, upper semicontinuity rules, linearity of the mean and Jensen's inequality from `DiscCalculus`. `Comparison` needs an auxiliary norm with relatively compact disc bundles and the scalar comparison rule. In the singular case the local lower bounds must come from local boundedness of the weights.
* `Average` and `MeanDistance` require a normalized integral, order preservation and the integral triangle inequality. Separate hypotheses supply compactness of orbit saturations, right invariance, admissibility of rotated discs, Fubini, a uniform modulus, differentiation under the integral, and a uniform Taylor remainder with termwise integration. The Cauchy estimates in (3.4) and real analytic reconstruction still require proof.
* `Sweep` requires the compact-curve maximum principle and graph coverage. The identification of the restricted bundle with $\mathcal O_{\mathbf P^1}(1)$, the global sections and their zeros have yet to be constructed.
* `ProperMap` and `Incidence` require the geometric properties of the projection, the inverse off zero, compact image and pullback rules, a relatively compact neighbourhood and the upper bound for upper semicontinuous functions on compact sets. `Cutoff` requires the existence of flattening functions and the composition rule. `VectorData.lineCriterion` is the upstream line-bundle equivalence from Theorem 3.4 or Proposition 3.5. The abstract reduction `vector_reduction` itself uses no metric criterion.

For the interface with [the radius argument](Radius.md), `Bundle.averagedFamily d charts` has the type expected by `Radius.toWeights` when the target of `charts` is `Nonempty (Radius.Family A)`. The chart data still include the convexity and limiting properties of the logarithmic fibre profiles. For upper semicontinuity the field `Averaging.majorant` requires an integrable majorant on one common neighbourhood whose integral lies below the prescribed bound. In the bounded upper semicontinuous case this can be obtained by continuous approximation from above on the compact orbit, followed by a small upward shift and compactness. The approximation argument is an input. `Averaging.regularity` records the remaining analytic regularity obligation separately. It is trivial for unrestricted exhaustions.

The wrappers `LineData.meaning` and `VectorData.meaning` identify the external existence proposition with `Has`. In a concrete model that defines exhaustibility by `Has`, this field is `Iff.rfl`.
