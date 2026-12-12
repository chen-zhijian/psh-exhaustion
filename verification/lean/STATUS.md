# What Lean proves for the Chen–Xiao paper

Zhijian Chen and Bo Xiao, [*Regularity of plurisubharmonic exhaustions and related problems*](https://arxiv.org/abs/2612.09791v1), [arXiv:2612.09791v1, PDF](https://arxiv.org/pdf/2612.09791v1). Numbering follows that version.

**The formalization is partial.** Lean verifies 327 explicitly named theorem declarations in 18 modules. These include intermediate results, algebraic identities and conditional versions of the four main arguments. A formal proof of the paper still requires constructing the analytic and geometric objects and proving the hypotheses listed below. There is no unconditional existence proof of either threefold in this project.

## The four main results

All names below are relative to the namespace `ChenXiao`. The files `Inspect.lean` and `Theorems.csv` in the project expose the input structures and locate the individual declarations.

| Paper | Main declaration | What is checked | What remains |
|---|---|---|---|
| 1.1 | `Results.Canonical.theorem11` | For the specified total space, derive connectedness, smoothness, dimension three and quasi-projectivity, then construct a locally Lipschitz exhaustion and exclude every class requiring one continuous derivative. | Construct an instance of `Results.Canonical` from a compact curve of genus at least two. Prove the ruled-surface, analytic chart and curvature hypotheses. |
| 1.2 | `Results.Canonical.theorem12` | For each supplied point model, derive the modification properties, the Kähler obstruction and preservation of the gap. | Build and glue the actual blowups at every point. Prove the exceptional-cycle formulae, positivity of Kähler pairings and cutoff laws for the two classes. |
| 1.3 | `theorem13` | For an indexed family with a designated good resolution, prove the equivalence of the three conditions, including the local real-part property. Pull a smooth exhaustion back along every member of the family. | Construct the resolution family, the disc and smooth structures, and `Surface.NormalData`. The latter includes the two analytic branches of the smoothing argument. |
| 1.4 = 6.1 | `theorem14` | Use an extended-valued exhaustion to construct stages, control chains of compact components and deduce holomorphic convexity from the compact-or-Stein alternative and supplied analytic rules. | Prove the required properties of the actual components, Stein neighborhoods, holomorphically convex sublevels, relative Remmert reductions and analytic gluing. |

In particular, a declaration which takes `c : Results.Canonical D A o` has the logical form “given such data, the conclusion holds.” Lean does not infer that an instance exists. Some inputs include substantial parts of the paper's proofs. They need independent verification even after the standard background theorems on complex spaces have been formalized.

## The underlying definitions

The development uses Lean 4.24.0 and `Std`. A domain is a type equipped with predicates for open and compact subsets, a family of test discs encoded by their centers and boundary traces, and a boundary mean. The intended scalar line is $\mathbb R$. The ordered scalar laws are arguments. There is no concrete construction of $\mathbb R$, $\mathbb C$, a holomorphic atlas or a space of currents here.

* `Analysis.Value` adjoins a bottom element to the scalar type. The strict sublevels in `Analysis.Exhausts` must each be contained in a compact set. `Analysis.Psh` imposes upper semicontinuity and the submean inequality on every supplied disc.
* `Analysis.truncate` proves that $\max(u,b)$ is finite and psh, remains exhaustive, and has the same strict sublevels above $b$. `Analysis.closed_iff` justifies using compact weak sublevels when the finite function is lower semicontinuous and the scalar line has no upper endpoint.
* `Regularity.Class` distinguishes finite differentiability, smoothness, real analyticity and local Hölder regularity of order $(k,\alpha)$ with $0<\alpha\leq1$. The exponent zero is represented by $C^k$. Continuous derivatives, coordinate distances, powers and distances between jets belong to the supplied calculus.
* `Analysis.compactMax` proves attainment by a finite-subcover argument, even for a function identically $-\infty$. `Analysis.Support.propagate` carries an attained maximum through a chain of discs by strictness of the mean on an open arc of strict decrease. `Analysis.constant_compact` then uses connectedness.

### A separate result on resolution descent

For one supplied resolution $p:X\to Y$, `Analysis.DiscResolution.equivalence` proves

$$
\operatorname{Has}(Y)\ \longleftrightarrow\ \operatorname{Has}(X).
$$

This part uses no current estimates. To see how it works, suppose $u$ is a psh exhaustion on $X$. The maximum argument makes $u$ constant on every compact connected fiber, so $u=v\circ p$. To prove that $U=\{v<c\}$ is open, take $y\in U$ and a neighborhood $V$ of $y$ contained in a compact set $K$. The image of $p^{-1}(K)\setminus p^{-1}(U)$ is compact. Its complement meets $V$ in a neighborhood of $y$ contained in $U$. This is `Analysis.quotientOpen`. Lifting a test disc transfers the submean inequality to $v$ in `Analysis.descendPsh`. Properness and compact images give the two exhaustion implications.

The remaining hypotheses include existence and connectedness of the resolution fibers, local accessibility by chains of discs in each fiber, the full-support inequality for the circle mean, and lifting of the test discs with compatible traces. These are obligations on the chosen geometric model. For the full Theorem 1.3 one must also justify that the indexing family ranges over all the required resolutions.

## Section 2. The ruled surface

| Paper | Checked argument | Outstanding inputs |
|---|---|---|
| 2.1 | `Grauert.intersections`, `nefAndPositiveSquare` and `ampleTest` give numerical tests. `traceSplits` and `sectionsVanish` use the trace obstruction. | Realize the intersection pairing and curve classes. Prove the ampleness and bigness criteria and extract the trace from a section. |
| 2.2 | `Grauert.limitSubmean`, `bothSigns` and `holomorphicJet` pass to limiting inequalities with opposite signs and use the coordinate test to isolate the normal derivative. | Uniform first-order expansion on compact discs, harmonicity from mean values and the derivative rules. |
| 2.3 | `Grauert.differentiate` and `jetSplits` convert the first jet into a splitting. `noPower` handles positive tensor powers. | Normalize actual metric weights and prove their transformation and boundary-jet conditions. |
| 2.4 | `Grauert.RawLevi.normalized` and `positiveLevi` use the two-by-two estimates to obtain positivity. | Tubular coordinates, derivative bounds for the local metric, uniform constants and extension across the curve. |
| 2.5 | `Grauert.Collar.paste` and `glueMetric` verify agreement and glue the local functions. | Construct inner and outer weights and prove both collar margins, regularized maximum and curvature laws. |
| 2.6 | `Grauert.gap` combines the two directions. `minimalSingularities` proves a uniform comparison from local potential bounds and a finite cover. | Realize the positive current, its class and its bounded local potentials. |

The additional specialization `Residue.nonsplit` treats $F=K_B$. Place the principal part $dz/z$ in one chart at $q$ and zero in the others. The code checks the cocycle and affine coordinate changes. A splitting would produce compatible coefficients of a differential with a single possible pole of residue one. The global residue theorem, supplied in `Residue.ResidueTheory`, forces residue zero. Thus this specialization discharges nonsplitting conditional on the curve and residue data.

## Section 3. Dual bundles

| Paper | Checked argument | Outstanding inputs |
|---|---|---|
| 3.1 | `Bundle.glue_norm` and `NormData.formula` construct the global function from the local formula $\lvert\lambda\rvert^2 e^\psi$. `Bundle.squaredNorm` gives the psh and exhaustion tests. | The actual line bundle, psh calculus, removal at the zero section, reference norm and compact comparison. |
| 3.2 | `Bundle.orbit_invariant`, `orbit_exhausts`, `orbit_submean` and `orbit_upper` handle the orbit mean. Bounds for derivatives and Taylor limits are also checked. | Haar integration, Fubini, uniform majorants, analytic estimates and preservation of the chosen regularity under integration. |
| 3.3 | `Annulus.convex` proves monotonicity of secant slopes by subtracting an affine function. `Radius.LevelData.existsRoot` and `unique` construct the level radius. `Radius.Family.discComparison` leads to the submean inequality for the negative radius. | The annulus maximum principle, behavior at the zero section, harmonic extensions, boundary limits and the hypotheses for the implicit function and Hölder estimates. |
| 3.4 | `Regularity.theorem34` combines the metric and exhaustion directions for the same index. `Levi.completeSquare` and `implicitIdentity` verify the two second-jet computations around (3.11). | Instantiate both chart systems and the analytic input for each regularity class. For (3.11) prove the actual differentiation identities. |
| 3.5 | `finiteReduction` and `boundedLine` reduce an arbitrary exhaustion to the bounded-weight argument by truncation. | Identify the weight and local regularity predicates for the bounded case, including the discontinuous averaging argument. |
| 3.6 | `Bundle.vector_reduction` and `Regularity.corollary36` use the incidence map, flattening and sublevel images. `Regularity.analyticVector` gives only the forward real analytic implication of Remark 3.2. | Construct the projectivized bundle, proper incidence projection and inverse off zero. Prove the smooth cutoff and composition results. |
| 3.7 | `boundedVector` combines truncation, the line criterion and the incidence argument. | Realize local boundedness, compact neighborhoods and the same incidence geometry for singular weights. |

The projective completion in `Projective.Bundle.affine_bijection` uses homogeneous-coordinate equivalence classes. Its interpretation as an algebraic open immersion and projectivity of the ambient bundle are additional geometric requirements. `Results.productGap` handles the pullback and restriction argument for a compact factor with the supplied product properties.

## Section 4. Modification over a point

| Paper | Checked argument | Outstanding inputs |
|---|---|---|
| 4.1 | `Modification.invariance` proves both directions by pullback and descent of a flattened exhaustion. | Local biholomorphic inverse, analytic cutoff and composition properties for the regularity class. |
| 4.2 | `Modification.crossing_points`, `Charts.proper`, `cycle_relation`, `no_pairing` and `hironaka` treat the chart cover, properness and exceptional classes. | Actual opposite-order blowups, local smooth geometry, homology relations and integration of a Kähler form over exceptional curves. |

## Section 5. Smooth and normal surfaces

| Paper | Checked argument | Outstanding inputs |
|---|---|---|
| 5.1 | `Surface.CoareaData.small` and `Cone.solve` handle scalar errors and positivity on finite sums. `Separation.alternative` and `smoothSurface` combine the branches. `Boundary.uniformBoundary` is a separate estimate under its own hypotheses. | Construct and regularize the currents. Prove weak compactness, the PDE and coarea estimates, separation, the analytic potential and strongly pseudoconvex domain constructions. Connect the separate boundary estimate to the potential. |
| 5.2 | `Surface.primitiveCoefficient` and `stokesCancellation` verify coefficient identities. `annulusVanishing` and `Patches.adapted` use vanishing and growth to control the glued exhaustion. | Solve the boundary value problem, identify the differential forms, justify integration and construct the smooth psh collar patches. |
| 5.3 | `Surface.Primitives.descend` removes disagreement sets, glues local primitives and descends them on a smaller neighborhood. | Produce normalized holomorphic primitives, justify agreement near the fiber and supply holomorphic descent on normal surfaces. |
| 5.4 | `Surface.nodalOrbit` and `singularLine` give distinct obstructions. `Boundary.weakNormalCrossing` combines extensions from two branches. | Construct the nodal examples and verify the normalization, weak normality, escaping sequences and the analytic extension and minimum principles. |

For Remark 5.1, `Surface.compactSingular` treats descent after flattening near a compact singular set. Constructing the normalization and the flat cutoff remains open in the formalization.

## Section 6. Holomorphic convexity

| Paper | Checked argument | Outstanding inputs |
|---|---|---|
| 6.1 | `Stein.compactBlocks`, `relativeStages` and `theorem61` combine the chain and stage arguments. `theorem14` supplies the stages from the common disc model. | Local finiteness, the geometry of components and the sublevel theorem in [24, Proposition 4.4] of the paper. |
| 6.2 | `Stein.Tower.compatibility`, `properLimit`, `exhaustsLimit` and `lemma62` construct a quotient of the increasing family, prove saturation and transfer hull bounds. | Actual relative reductions, their analytic gluing, descent and the Steinness theorems. |
| 6.3 | `Stein.chooseWall`, `continuousBarrier` and `lemma63` patch the barrier and give compact sublevel enclosures. | Existence of Stein neighborhoods, local psh calculus and the boundary criterion in [25, Corollary 2.5] of the paper. |
| 6.4 | `Stein.dimensionDichotomy` and `corollary64` reduce to the compact-or-Stein alternative. | The fiber dimension statements, exceptional loci and Steinness of the noncompact curves. |
| 6.5 | `Stein.corollary65` lifts a tuple of global functions and applies the dimension criterion. | The rank selection theorem, equality of germs and the local dimension formula. |
| 6.6 | `Stein.factorization`, `finiteUnion`, `maximalIff` and `corollary66` give factorization and the description of positive-dimensional fibers. | The Remmert reduction, separation, holomorphic descent and the component geometry of the actual spaces. |

## Meaning of the verification

The modular build, the standalone file and the signature checks passed on Lean 4.24.0. The namespace audit detected only `propext`, `Classical.choice` and `Quot.sound` as foundational axioms. There are no project axioms or proof placeholders. Hypotheses, including fields such as `Surface.Separation.potential` and `Residue.Geometry.build`, are parameters of theorems and therefore do not appear in an axiom audit. Establishing those hypotheses for the intended spaces is the central remaining task.
