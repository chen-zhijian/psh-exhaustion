# Projective completion of the dual line bundle

The geometric part of the proof of Theorem 1.1 uses
[equation (3.12), p. 12](https://arxiv.org/pdf/2612.09791v1#page=12).
Write $E=L^{-1}$, $X=\operatorname{Tot}(E)$ and use the convention that
projective bundles parametrize lines. The Lean namespace is
`ChenXiao.Projective`.

## Homogeneous coordinates

The quotient calculation works in arbitrary rank. Its inputs consist of
the projection $\pi:X\to S$, the zero section and the fiberwise action of
the group of nonzero scalars. In a pair $(a,v)$ the base point is $\pi(v)$.
The first coordinate is an optional group element, with the missing value
representing $0$. When $a=0$ the second coordinate must be nonzero.

`Bundle.orbits` identifies pairs by simultaneous multiplication by $g$.
`Bundle.scale` checks that rescaling preserves admissibility.
The quotient is the type `Bundle.Ambient`. On this quotient consider

$$
[a:v]\longmapsto
\begin{cases}
 a^{-1}v & a\ne 0,\\
 \text{no affine value} & a=0 .
\end{cases}
$$

The equality $(ga)^{-1}g=a^{-1}$ proves independence of the representative
in `Bundle.normalize_same`. The missing affine values are precisely
the image of the separately constructed quotient of nonzero vectors by
scalars. The map $[v]\mapsto[0:v]$ is injective by
`Bundle.infinity_injective`, and `Bundle.infinity_iff` identifies its image.

`Bundle.left_inverse` and `Bundle.right_inverse` prove both inverse identities
for $v\mapsto[1:v]$ and the ratio on the complement. Hence

$$
X\simeq\mathbf P(\mathcal O_S\oplus E)\setminus\mathbf P(E)
$$

as sets over $S$. See `Bundle.affine_bijection`, `Bundle.projection_embed`
and `Bundle.projection_extract`. These declarations require no geometric
recognition assumptions.

## Connectedness and algebraic geometry

`Bundle.connected` uses the definition of connectedness from §4.
Suppose two disjoint open sets cover $X$. The fiber through each point is
connected and contains the zero vector over its base point. Thus the point
and that zero vector lie in the same member of the cover. If both opens
were nonempty, the continuous zero section would pull them back to a
separation of the connected base.

`Data` supplies the base surface, connected fibers and continuity of the
zero section. It also supplies the following algebraic geometry facts.

- The surface is smooth and projective. The vector bundle is algebraic.
- The total space is smooth over a smooth base and its dimension is
  the dimension of the base plus the rank. The two integers are $2$ and $1$.
- The ambient projective bundle over a projective base is projective.
- The vanishing of the first coordinate defines a Zariski closed locus,
  and complements of closed sets are open.
- The unit-coordinate map and the ratio on the affine open are regular.

The theorem `quasi_projective` constructs a witness consisting of this
open subset and the mutually inverse regular maps. The theorem `geometry`
assembles connectedness, smoothness, dimension three and this witness.
The algebraic facts above remain inputs. No scheme structure on the
quotient, ruled surface or instance of these data for the Grauert example
is constructed here.
