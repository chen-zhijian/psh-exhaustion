# The ruled surface and the first-order obstruction

The source is [Chen and Xiao, §2, pp. 4–9](https://arxiv.org/pdf/2612.09791v1#page=4). Lean declarations below belong to `ChenXiao.Grauert` in [Grauert.lean](ChenXiao/Grauert.lean). Constructing their inputs from an actual complex surface remains open in this project.

## Numerical and affine parts of Proposition 2.1

Write $P$ for a fibre and put $d=\deg F>0$. The pairing of $Y+nP$ with $Y+mP$ is $-d+n+m$. The curve type models $Y$, a fibre, and a horizontal curve with nonnegative $y=Y\cdot C$ and positive $r=P\cdot C$.

| Lean declaration | Mathematical content | Needed from geometry |
|---|---|---|
| `intersections` | Six intersection identities for $L=Y+dP$ and $A=Y+2dP$ | Intersection table and numerical equivalences |
| `positiveAway`, `nefAndPositiveSquare`, `ampleTest` | Positivity off $Y$, nonnegativity and positive square for $L$, and the numerical Nakai test for $A$ | Curve classification, bigness criterion and Nakai–Moishezon |
| `traceSplits` | The average of the affine fibre coordinates gives a splitting | Finite normalized multisection, averaging law and holomorphic extension of the trace |
| `sectionsVanish` | A nonzero restriction to $Y$ contradicts nonsplitting if the zero divisor supplies that trace | Compactness, fibrewise zero count and normalization |

The projective bundle and the correspondence with sheaf cohomology are external. Nonsplitting has the following precise coordinate meaning.
$$
\neg\exists (a_j)_j,\quad a_j\in\mathcal O(U_j),\qquad
a_j=g_{jk}a_k+c_{jk}\quad\text{on }U_j\cap U_k .
$$

## Normal derivatives in Lemma 2.2

`Jet` contains a weight normalized to zero along the curve, a continuous first normal coefficient $b$, and estimates on each holomorphic graph. The function `graph` uses the same weight and positive sequence $t_n\to0$ for all holomorphic $f$. Put
$$
v_n(z)=\frac{\varphi(z,t_nf(z))}{2t_n},
\qquad u(z)=\operatorname{Re}(f(z)b(z)).
$$
The weight may be extended arbitrarily outside its domain since the estimates hold eventually on each closed subdisc. The inputs are the eventual submean inequality and the two one-sided estimates from the locally uniform Taylor expansion. The averaging rules are restricted to integrable functions.

Writing $A$ for the boundary average on a disc with centre $p$, `limitSubmean` chooses a common index and obtains
$$
u(p)\le v_n(p)+\varepsilon\le Av_n+\varepsilon\le Au+2\varepsilon.
$$
If $Au<u(p)$, choose $\varepsilon>0$ with $Au+2\varepsilon<u(p)$ to obtain a contradiction. Applying the result to $-f$ as well gives the mean-value identity in `bothSigns`.

`holomorphicJet` specializes to $f=1,-i,z,-iz$. Both real components of $b$ and $zb$ have the mean-value property. The inputs in `Calculus` include the mean-value characterization of smooth harmonic functions, the product rule
$$
\Delta(zb)=z\Delta b+4\partial_{\bar z}b
$$
and the Cauchy–Riemann criterion. The proof deduces $\partial_{\bar z}b=0$ and holomorphicity. The scalar structures specify the operations and laws used. The classical fields, differentiation, integration and topology still need concrete realizations.

## Tensor powers in Proposition 2.3

`BoundaryJets A m` records equality of germs for the two weight expressions in (2.8), using the map $w\mapsto gw/(1-cw)$ and correction $-m\log|1-cw|^2$. `differentiate` applies the local derivative, chain, sum and logarithm rules from `FirstOrder` and obtains
$$
g_{jk}b_k=b_j+m c_{jk}.
$$
For $m>0$, `jetSplits` proves that $a_j=-b_j/m$ are holomorphic and satisfy the affine transition rule. Thus `noPower` excludes every positive tensor power under the nonsplitting and jet-extraction hypotheses. Missing steps include constancy on the compact curve, the graph estimates, the coordinate and frame identities, and verification of the elementary Wirtinger rules for these functions.

## Curvature and gluing in Lemma 2.4 and Propositions 2.5–2.6

`RawLevi.normalized` starts from the six separate estimates (2.11) for $\theta$ and $dd^cs$, the choices (2.12), the triangle inequality and the two smallness conditions. With $a'=\Lambda a-C>0$, $b'=\Lambda b/2>0$, $M=C+1$, it derives $T_{11}\ge a's$, $T_{22}\ge b'/s$, $|T_{12}|\le M$. The proof `positiveLevi` uses $M^2<a'b'$ to compare the diagonal product with the square of the off-diagonal modulus. `strictMixture` proves positivity in each nonzero direction from the chain-rule lower bound and the sign conditions on the two partial derivatives.

`Collar.cover`, `Collar.separate` and `Collar.paste` use the regions
$$
q<2a,\qquad a<q<b,\qquad b/2<q,\qquad a<2a<b/2<b.
$$
On the overlaps the margin estimates select the inner or outer formula in the regularized maximum. `glueMetric` constructs a function agreeing with all three formulas on their open regions, then applies the local tests.

The geometric inputs include the flat extension, the negative metric on the normal bundle, the adapted frame computation and estimates (2.9)–(2.12), removability, Poincaré–Lelong, the regularized maximum and its differential inequalities, and the choice of collars and constants. Interpret `good U f` as the conjunction of openness of $U$ and the required regularity and curvature on $U$. This ensures invariance under equality on $U$. The interpretation of a global weight as a metric is a parameter.

For the last assertion of Proposition 2.6, `minimalSingularities` compares potentials with respect to a common smooth reference metric. The inputs are a finite cover, two-sided bounds for the candidate $u$ on each chart, and local upper bounds for each competitor $v$, which may take the value $-\infty$. The proof obtains $v\le u+C_i$ on each chart and uses `finiteBound` to produce one constant for the whole surface. Deriving these bounds and the finite cover from compactness, local Lipschitz regularity and upper semicontinuity remains external.

## Use in the threefold argument

`gap d` gives a locally Lipschitz semipositive metric and excludes a global $C^1$ semipositive metric **conditional** on a value of `Construction LipMetric C1Metric`. The fields `nakai` and `build` connect the numerical test to ampleness and the local gluing data. The fields `restrict` and `normalize` supply the local metric and jet data. No value of this structure for the Grauert surface is constructed here.

