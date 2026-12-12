# A modification over one point

This chapter follows [Chen and Xiao, §4, pp. 15–17](https://arxiv.org/pdf/2612.09791v1#page=15).
The declarations in `ChenXiao/Modification.lean` belong to the namespace
`ChenXiao.Modification`. They give a conditional formalization. The construction
of analytic blowups and a geometric interpretation of the predicates remain open.

## Proposition 4.1

For a class of real-valued functions $P$ on $X$, the predicate `Admits s P`
requires a function in $P$ with compact closed sublevels. For the continuous
classes of Proposition 4.1 this agrees with the paper's definition. Indeed,
$\{u\le a\}$ is a closed subset of $\overline{\{u<a+1\}}$, while
$\overline{\{u<a\}}\subseteq\{u\le a\}$. This choice of sublevels is local
to §4. An arbitrary discontinuous psh exhaustion can fail to have closed
sublevels.

Let $f:Y\to X$ be proper and surjective, with a holomorphic inverse away
from a compact set $K$. Choose a section $i$ by taking an arbitrary lift
on each fiber over $K$. The Lean proof of `invariance` uses the following steps.

1. Enclose $K$ in an open set $U$ contained in a compact set $C$. For an
   upstairs exhaustion $F$, take $c$ bounding $F$ on $f^{-1}(C)$.
2. Choose a smooth convex nondecreasing $\chi$ vanishing on $(-\infty,c]$
   and tending to infinity. Define $G=\chi\circ F\circ i$. The function
   vanishes on $U$, independently of the section there. The two open
   sets $U$ and $X\setminus K$ suffice to check regularity and psh.
3. On a fiber over $K$ both sides of $G\circ f=\chi\circ F$ vanish. On
   every other fiber the identity follows from the inverse property.
4. A nonempty closed sublevel of $\chi$ is bounded above and therefore
   has a maximum. Monotonicity identifies the sublevel with the closed
   lower ray ending there. The lemma `CutoffControl.rays` derives this
   from the order and maximum properties in `ValueLine`. The lemma
   `cutoff_exhausts` then gives compact sublevels of
   $\chi\circ F$. Surjectivity gives the exact equality
   $\{G\le a\}=f(\{\chi\circ F\le a\})$ in `sublevel_image`.
5. The reverse implication pulls back the function and its compact
   sublevels. Applying the equivalence to two classes gives `transferGap`.

The fields of `Descent` must still be supplied for each regularity class.
They include boundedness on compact sets, availability of nondecreasing
cutoffs with closed sublevels and growth at infinity, closure under
pullback and composition, and locality.
In the intended real model, a cutoff can be obtained by integrating twice
the function $t\mapsto e^{-1/(t-c)}$ for $t>c$, extended by zero for $t\le c$,
with both integration constants chosen at $c$. The existence and regularity
of this cutoff are not proved in the module. The argument covers the classes
in the paper when these rules are supplied. It gives no real analytic cutoff.

## Proposition 4.2

The first blowup has exceptional plane $E$. The two centers in $E$ have
equations $w=0$ and $uv=w^2$. `crossing_points` proves the two possible
coordinate directions for their common points, using the absence of zero
divisors. `split_support` checks the set-theoretic fiber of the local map
$(r,z_2,t)\mapsto(rt,z_2,z_2t)$ over zero. Neither calculation establishes
the existence of the relevant analytic charts.

The object `Charts` starts after gluing the two iterated blowups. The proof
uses the intersection to transfer connectedness and uses separation in
the base for points in different fibers. For properness, take disjoint
open neighborhoods $D$ of $p$ and $E'$ of $q$ in the intermediate space.
For compact $L$, the two compact sets $L\setminus E'$ and $L\setminus D$
cover $L$ and lie in the respective charts. This special case avoids a
general refinement theorem. See `Charts.connected`, `Charts.hausdorff`,
`Charts.refineCompact` and `Charts.proper`.

For the homology calculation, `LocalFactors` records the equations for
the two special fibers and the additivity of orders under multiplication.
`OppositeFibers` identifies the homologous fibers of the two maps to
rational curves. `OppositeFibers.toClasses` then gives

$$
\alpha=[R_p]+[T_p]=[T_q],\qquad
\beta=[T_p]=[R_q]+[T_q].
$$

By associativity,
$([R_p]+[R_q])+[T_q]=[R_p]+[T_p]=[T_q]$.
Right cancellation proves (4.1) in `cycle_relation`. Additivity and strict
positivity of a putative integration pairing on the two strict transforms
give a contradiction in `no_pairing`.

The remaining input `BlowupAt` includes the actual spaces and maps, local
properness, connectedness and separation of the charts, smoothness of
the result, holomorphicity of the maps and their inverses away from the
centers, the cycle data and the implication from a Kähler metric to the
pairing. The formal result `hironaka` combines these inputs. In particular
the cycle data have to be obtained from the actual divisors, including
their multiplicities and the equivalence of fibers over the rational curves.
The support computation alone does not supply them.

## Theorem 1.2

`theorem12` takes pointwise data for every $x\in X$, the two instances
of the analytic rules and the exhaustion gap on $X$. It concludes the
modification properties, failure of Kählerness and the same exhaustion gap
on the specified space over each point. The type `PointData` contains the
candidate spaces. Constructing a family of such data for a connected smooth
complex threefold is a remaining obligation.
