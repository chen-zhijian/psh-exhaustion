# A nonsplit extension for the canonical bundle

[Residue.lean](ChenXiao/Residue.lean) supplies a specific Čech representative for the choice $F=K_B$ in [Chen–Xiao, §2.1](https://arxiv.org/pdf/2612.09791v1#page=4). This is an alternative argument for existence of the nonzero class. It uses the global residue theorem on a compact Riemann surface in place of the dimension computation by Serre duality. Declarations are in `ChenXiao.Residue`.

## The cocycle

Take a holomorphic coordinate cover $U_i$ of $B$ with just one chart $U_*$ containing a chosen point $q$. On this chart use a coordinate $z$ centred at $q$. The canonical frames satisfy $\omega_j=g_{ij}\omega_i$ with $\omega_*=dz$. Write
$$
p_* = 1/z,\qquad p_i=0\ (i\ne *),\qquad c_{ij}=p_i-g_{ij}p_j.
$$
Here $p_i$ denotes a local coefficient in the frame $\omega_i$. The coefficient at the pole can be assigned any value because calculations with germs there use meromorphic representatives on punctured neighborhoods.

* `principal` and `shift` define these functions. `diagonal` proves $c_{ii}=0$. If $i\ne j$, the overlap omits $q$. `holomorphicShift` uses this to prove holomorphicity of every $c_{ij}$ on its overlap.
* `cocycle` proves $c_{ij}+g_{ij}c_{jk}=c_{ik}$ by cancellation and the frame identity. `affineIdentity`, `compose` and `inverse` check the coordinate changes $t_i=g_{ij}t_j+c_{ij}$, including both directions of inversion.
* `extension` packages these data for the coordinate definition of `Grauert.Splits`.

## The residue contradiction

A splitting would give holomorphic functions $a_i$ with $a_i=g_{ij}a_j+c_{ij}$. Subtracting shows that
$$
p_i-a_i=g_{ij}(p_j-a_j).
$$
Thus the expressions $(p_i-a_i)\omega_i$ define a differential on $B\setminus\{q\}$. Near $q$ its expression is $dz/z-a_*\,dz$. The theorem `differential` constructs the compatible family, proves holomorphicity off $q$, and computes its residue $1-0=1$. The theorem `nonsplit` applies the one-pole case of the global residue theorem and contradicts $1\ne0$.

## Scope and use

The fields of `Atlas` provide the chart cover, canonical frame changes, elementary scalar laws, holomorphic operations and holomorphicity of $1/z$ on the punctured coordinate chart. Interpret the holomorphicity predicate on arbitrary subsets by local extendibility. The fields of `ResidueTheory` provide meromorphicity and residue of $dz/z$, the zero residue of regular germs, linearity under differences, and the compact-curve global residue theorem in compatible local coordinates. These analytic facts and a concrete compact Riemann surface realizing the atlas remain external.

For a genus $g\ge2$, `Geometry` specializes the remaining [ruled-surface hypotheses](Grauert.md) to $d=2g-2$. The canonical degree formula and construction of the ruled surface from the cocycle still require geometric realization. `construction` proves $d>0$, supplies the nonsplitting proof above, and builds a `Grauert.Construction`. Its conclusion `gap` is the conditional locally Lipschitz versus $C^1$ metric obstruction.

