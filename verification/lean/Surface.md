# Surface regularization

The module **ChenXiao.Surface** follows [Chen and Xiao, §5, pp. 17–23](https://arxiv.org/pdf/2612.09791v1#page=17). It gives conditional reductions for Theorems 5.1 and 1.3. It leaves the construction of the analytic data open.

## Conventions

Use the ordered set $R=\mathbb R\cup\{-\infty\}$ for values. The extra threshold $c=-\infty$ contributes an empty sublevel. Smooth functions should be finite. The analytic constructions with a locally bounded exhaustion take place after truncating by $\max(\rho,0)$. The truncation and its analytic properties belong to the inputs.

The predicates for compactness, plurisubharmonicity and smoothness are supplied by **Space**. Its exhaustion predicate means that for every $c$ the strict sublevel is contained in a compact set. On a Hausdorff space this agrees with relative compactness. A **Projection** records only the properties of a proper surjective holomorphic map used here. A family of proper resolutions must be supplied, with a designated good resolution. **Descent** adds constancy on fibers and descent of plurisubharmonicity. Neither follows from the bare map interface.

## What the proofs establish

| Paper | Declarations | Argument in Lean |
|---|---|---|
| Equation (5.1) | **primitiveCoefficient** | For a trace-free Hermitian matrix with diagonal $a,d$ and off-diagonal $b+ic$, prove $2(ad-b^2-c^2)=-(a^2+d^2+2b^2+2c^2)$ over a commutative ring. |
| Lemma 5.2 | **stokesCancellation**, **annulusVanishing** | Expand the coefficient of $b\alpha\wedge db\wedge\alpha$ on the boundary and cancel it. Combine the trace equation, Stokes' formula and definiteness of the integral to obtain pointwise vanishing of the Levi form. |
| Lemma 5.2 | **Patches.growth**, **Patches.exhausts**, **Patches.adapted** | Induct on the collar index to bound the exterior height. A point of a given strict sublevel must lie in a specified compact set. Off the collars the local pluriharmonicity assumption applies at every point of $E$. |
| Theorem 5.1, Case 1 | **boundaryEstimate**, **primitiveError**, **CoareaData.small**, **Energy.small** | From $h_j I_j\le D$ and $\epsilon_j=h_j^2$ derive the boundary lower bound $-CDh_j$. Discard the nonpositive contribution of $-\int A_j^2$ and combine the two remaining errors with a common tail index. |
| Theorem 5.1, Case 1 | **meanGap**, **avoidFinite**, **Levels.avoid** | Bound the mean of $(c-\rho)_+$ by $\sup_B\rho-\rho(x)$ using submean and linearity. Discard finitely many forbidden values from an injective sequence of regular values to avoid exceptional fibers. |
| Theorem 5.1, Case 2 | **SumOf**, **Cone.solve** | Induction on a finite nonempty sum of positive multiples of curve currents proves positivity against the test current. Invoke the supplied separation principle. |
| Theorem 5.1 | **Separation.alternative**, **smoothSurface** | Split according to the existence of a domain whose normalized cone has zero in its closure. Deduce respectively an adapted exhaustion or holomorphic convexity. Treat the compact case separately. |
| Lemma 5.3 | **safeCore**, **shrink**, **Primitives.descend** | Remove the closed disagreement sets. Choose a primitive chartwise, prove independence on overlaps, shrink the base by properness, and use holomorphic descent. Verify the resulting real part at every point using surjectivity. |
| Theorem 1.3 | **factor**, **descent_iff**, **hull_preimage**, **convexDescent**, **Flattening.result**, **regularize**, **normalSurface** | Descend a fiberwise constant function and transfer exhaustiveness in both directions. Prove the holomorphic hull identity and descend compactness of hulls. Combine the two branches to produce the equivalences and pull back the same smooth exhaustion along every resolution in the family. |
| Proposition 5.4 | **nodalOrbit**, **singularLine** | Iterate the nodal identification along an escaping orbit to contradict exhaustion. In the other example, use a minimum of the restriction and harmonicity to give a separate obstruction. |
| Remark 5.1 | **compactSingular** | A cutoff constant on the inverse image of a neighborhood of the singular set is fiberwise constant. Descend it and control every sublevel using divergence of the cutoff. |

## Analytic inputs still required

1. **Collars.** Construct the nested domains and solve the Dirichlet problems. Identify the coefficient of the wedge square with twice the determinant in a unitary frame. Supply the boundary jet formula, Stokes' theorem, and definiteness for the squared integral. Choose the coefficients and implement regularized maxima. The height estimate can then use $\lfloor\max(v+2,0)\rfloor$ and base heights $\lfloor b_n+2\rfloor$ for $n\ge1$, with height zero for the initial lower bound.
2. **Negative potential.** Produce the current by weak compactness. Prove regularization, Green kernel and barrier bounds, the coarea selection and the Stokes identities. **CoareaData** takes the resulting scalar inequalities, together with smallness of $2C\lVert dd^c A_j/dV\rVert_\infty$ and $C'h_j$. Distributional convergence, uniform boundary decay, the maximum principle and Sard's theorem are needed to supply **Separation.potential**. The finite list consists of the values on exceptional fibers meeting the relatively compact domain. The mean-gap calculation is a separate lemma available for the boundary-decay argument.
3. **Strictly positive correction.** Establish separation, analytic singularities, local finiteness of compact curves, Siu decomposition, positive curve masses (5.4), and the support theorem for currents. The construction of strongly pseudoconvex domains and the passage to holomorphic convexity are inputs to **Separation**.
4. **Normal surfaces.** Supply resolutions, fiberwise constancy, psh descent and the identification of holomorphic functions. For **Primitives**, construct normalized primitives, justify the closed disagreement sets, and give the open-set and holomorphic pushforward rules. For **Flattening**, construct the Remmert reduction and locally modify a strictly psh exhaustion by subtracting a pluriharmonic Taylor polynomial and applying a convex cutoff. Local smoothness on descending an adapted function is a further input.
5. **Singular examples.** Construct the nodal cubic, its bundles and their normalizations, verify weak normality and the escape of the chosen sequences. The analytic maximum and minimum principles are hypotheses. For compact singular locus, one still needs the normalization argument, a smooth exhaustion upstairs and the flat cutoff.

In particular, the theorem names refer to the mathematical arguments encoded in the module. A theorem about concrete complex surfaces requires instances of the displayed interfaces and proofs of the listed inputs.
