# Holomorphic convexity over Stein spaces

The source is [Chen and Xiao, arXiv 2612.09791v1, §6, pp. 23–27](https://arxiv.org/pdf/2612.09791v1#page=23). The code is in [ChenXiao/Stein.lean](ChenXiao/Stein.lean), under `ChenXiao.Stein`. Citation numbers below follow the paper.

## Scope

`theorem61` takes `Inputs D` and `Dichotomy D` to `D.hc (Full X)`. It proves the implication relative to the inputs in the first argument. An application to actual complex spaces still requires a mathematical interpretation of `Setting` and proofs of the input fields. In particular `compact`, `stein`, `hc`, `comp` and `cpsh` stand for the corresponding geometric predicates. The file uses point sets represented by predicates and works with ordinary functions restricted to the domains indicated in each predicate.

In the intended interpretation, the source is reduced and the map $F:X\to S$ is holomorphic with Stein target. Start with $\rho=\max(0,\rho_0)$ and a positive cofinal sequence $c_n$. The entry point `theorem61Raw` represents the value $-\infty$ by `none`. The proof `truncationStages` identifies the **strict** sublevels $X_n=\{\rho<c_n\}=\{\rho_0<c_n\}$. It requires neither continuity of $\rho$ nor compactness of $\{\rho\le c_n\}$. The psh nature of the functions and the analytic consequences of truncation used by `Reductions` remain inputs. The local continuous functions used in Lemma 6.3 have separate hypotheses.

| Result | Argument in Lean | Geometric input still required |
| --- | --- | --- |
| Lemma 6.2 | `Tower.collapse`, `compatibility`, `equiv`, `sameStage`, `patchEq`, `sliceUnion`, `Gluing.bounded`, `steinSlice`, `properLimit`, `exhaustsLimit`, `hullMap`, `lemma62` | Relative Remmert reduction, the maximum principle and separation by holomorphic functions on fibers, analytic gluing, descent and both Steinness statements in [24, Prop. 4.2] |
| Lemma 6.3 | `LocalRules.finiteMeeting`, `chooseWall`, `shrink`, `patchRule`, `subDescription`, `barrierRule`, `continuousBarrier`, `lemma63` | Local finiteness and compact separation, a Stein neighborhood of the noncompact components, a Stein neighborhood basis in the target, elementary psh closure properties and [25, Cor. 2.5] |
| Theorems 6.1 and 1.4 | `constantOnChain`, `compactBlocks`, `relativeStages`, `theorem61` | The maximum principle on compact irreducible components, closedness of chain classes, compact enclosures and [24, Prop. 4.4] |
| Corollary 6.4 | `dimensionDichotomy`, `corollary64` | Dimension bounds, closedness, density outside a proper analytic subset, compact exceptional components and Steinness of noncompact irreducible curves |
| Corollary 6.5 | `corollary65` | The restriction quotient, equality of common level germs, [25, Thm. 3.1], identification of local dimensions after lifting and the compact case |
| Corollary 6.6 | `factorization`, `Reduction.linked`, `unionInFiber`, `finiteUnion`, `fiberUnion`, `maximalIff`, `corollary66` | Separation on the Stein target, descent through the Remmert map, compact connected fibers, component geometry, local finiteness and the absence of compact positive-dimensional analytic sets in Stein spaces |

## What the reductions do

For Lemma 6.2 the relation $R_n(x,y)$ means that $x,y$ belong to the same relative reduction fiber on $X_n$. Constancy of $\rho$ gives saturation. For $n\le m$, an $R_n$-class is compact, connected and analytic in a single fiber of $F|_{X_m}$. Every holomorphic scalar function on that fiber is constant on the class. Pullbacks of functions on the Stein fiber of the relative reduction distinguish different reduction points. Thus the class lies in one $R_m$-class. The same argument gives the reverse implication on $X_n$ by saturation. This proves set-theoretic compatibility directly. The analytic gluing in the paper still requires the identification of these reductions by open embeddings. For transitivity of $\exists n, R_n(x,y)$ one takes the larger of two witnessing indices. The quotient of $X$ by this relation is the point set of the limit. The maps $F$ and $\rho$ descend by quotient elimination. The proof identifies the image of each stage with the corresponding sublevel on the quotient. The quotient topology gives openness of the stage images. A finite subcover puts a compact set into one stage, where properness is available. Each stage is Stein over a neighborhood of the chosen target point, so its slice over the point is a closed analytic level in a Stein space. The analytic structure realizing these inputs and the descent of plurisubharmonicity still have to be constructed.

The last step of Lemma 6.2 uses holomorphic hulls. For a compact $K$, any upper bound on a modulus on $q(K)$ bounds the pulled-back modulus on $K$. This gives $q(\widehat K)\subseteq\widehat{q(K)}$. Properness makes $q^{-1}(\widehat{q(K)})$ compact once the quotient is Stein.

For Lemma 6.3, finitely many representatives of irreducible compact components meeting $K$ suffice to describe the entire union of blocks meeting $K$. The proof separates this compact union and $K$ from the remaining blocks to produce $W$. It then chooses $B$ with $\overline B$ disjoint from the compact image $F(\partial W\setminus N)$, so the auxiliary weight $\psi$ is bounded on the part of $\partial W$ lying over $\overline B$. The same argument also works with an empty Stein neighborhood when there are no noncompact components, provided the empty space is admitted in the geometric interpretation. With $a<b$, let $h=a$ on $W$ and $h=\max(a,\psi)$ off $W$ in the auxiliary open set $V$. The proof checks local formulas on $W$, on $N\setminus\overline W$ and on $N\cap\{\psi<a\}$ across the boundary. The code constructs $\Omega=\{h<b\}\cap V$ and uses the compact set

$$
Q=\overline W\cup\{x\in N:\psi(x)\le b\}.
$$

It derives the boundary inclusion $\partial_{F^{-1}(B)}\Omega\subseteq N\cap\{\psi=b\}$ and the following equality for the continuous exhaustion $\eta=\max((b-h)^{-1},\sigma\circ F)$ at $r=c_n>0$.

$$
\{x\in\Omega:\eta(x)\le r\}=
\{x\in Q\cap F^{-1}(\{s\in B:\sigma(s)\le r\}):h(x)\le b-1/r\}.
$$

The scalar identity for the reciprocal cutoff is the field `Arithmetic.cut`. The proof uses the reciprocal only on the new continuous function $h$. In `relativeStages`, the compact set fed to the local lemma is an enclosure of $X_n$. Intersecting $\Omega$ with $X_n$ gives exactly $X_n\cap F^{-1}(B)$.

For Corollary 6.6 the proof constructs a factor map by choosing a point in each fiber and using scalar tests for independence. Inside a connected union, points reachable by finite chains and their complement are both unions of closed, locally finite component families. Connectedness forces the complement to be empty. The proof then filters a finite list of ambient components meeting a compact fiber to give an actual finite list representing each connected union. For the converse it covers every point of a positive-dimensional reduction fiber by a compact ambient component contained in that fiber. This pointwise argument suffices for maximality.

The examples in Remark 6.2, the nonreduced target in Remark 6.1 and the final smooth exhaustion obtained via Narasimhan's embedding are outside the present module.
