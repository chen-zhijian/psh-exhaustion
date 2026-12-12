# Logarithmic radii and the line-bundle criterion

This module follows [Chen–Xiao, arXiv:2612.09791v1, pp. 11–14](https://arxiv.org/pdf/2612.09791v1#page=11). All declarations are in `ChenXiao.Radius`. The main theorem is conditional. Its inputs include the analytic construction of the averaged radial profiles and the interpretation of compatible local weights.

## Mathematical interpretation

For a holomorphic line bundle $L$ over a compact complex manifold $X$, take $Z$ to be the disjoint union of trivializing base charts. A point of $Z$ remembers its frame. The scalar line $R$ is intended to be $\mathbb R$. In a frame $e_j$, set

$$
  u(z,t)=F\big(e^{t/2}e_j^*(z)\big), \qquad
  c>\sup_{z\in X} F(0_z).
$$

Here $F$ is the circular average. In the arbitrary-exhaustion case first replace $\rho$ by $\max(\rho,0)$. The parameter $t$ is the logarithm of the squared fiber modulus. The local frame change $e_k=g_{jk}e_j$ has shift $a=\log|g_{jk}|^2$, so $u_k(z,t+a)=u_j(z,t)$.

## Arguments represented in Lean

| Paper | Declaration | Argument |
|---|---|---|
| (3.5)–(3.7) | `LevelData.existsRoot`, `rise`, `unique`, `belowIff`, `closedIff` | Increasing secant slopes imply that a point above $c$ bounds the strict sublevel. Its supremum has value $c$ by one-sided openness. The root is unique, and both strict and weak sublevel tests follow. |
| (3.8) | `LevelData.frame`, `Family.change`, `Family.weights` | Uniqueness gives $\sigma_k=\sigma_j+a$, hence $\psi_k=\psi_j-a$ for $\psi=-\sigma$. |
| Proposition 3.3 | `Family.lower`, `Family.upper` | Transport the open sublevel and superlevel tests to the radius. Only the first is needed for Proposition 3.5. |
| (3.9) | `LevelData.transverse` | A supporting derivative dominates a strictly positive secant at the root. |
| (3.10) | `Patch.estimate` | Two secant comparisons propagate the lower bound from $[a,b]$ to $[\sigma(w),\sigma(z)]$ when $\sigma(w)<\sigma(z)$. The level equations and the given horizontal oscillation bound imply $m(\sigma(z)-\sigma(w))\le C\,g(z,w)$. Take $g(z,w)=\lvert z-w\rvert^\alpha$. The oriented estimate applies to both orderings of the pair. |
| Higher Hölder classes | `Polynomial.holder`, `JetData.control`, `Family.regular` | Induct on the polynomial in lower derivatives and derivatives restricted to the graph. Apply the local Hölder quotient law to $-P_\beta/U_t$. |
| Proposition 3.5 | `Family.barriers`, `Family.bounded` | A finite open subcover gives an inner barrier on a compact set. For the outer barrier, use relative compactness of a larger sublevel. Together these give two-sided bounds for the radius. |
| Boundary approximation on p. 14 | `Circle.envelope`, `minorant`, `increasing`, `continuousEnvelope`, `approaches`, `boundMean` | Infimal convolution gives increasing continuous minorants. Near $x$, lower semicontinuity provides a lower bound. Off the chosen neighborhood the distance penalty dominates the missing amount uniformly. Apply the given monotone convergence principle. |
| Disc test in Propositions 3.3 and 3.5 | `Family.discComparison`, `Family.radiusMean`, `Family.weights` | Compare each continuous boundary minorant with the radius by the maximum principle. Evaluation at the center and passage to the limit give the submean inequality for $-\sigma$. |
| Theorem 3.4 and Proposition 3.5 | `toWeights`, `criterion` | Assemble the compatible weights and combine with the dual-norm direction. |

The disc argument uses the bounded lower semicontinuous case throughout. This also proves the continuous case under the same boundary inputs. No harmonic conjugate is required to extend to the boundary.

## Remaining obligations

* **Scalars and charts.** Instantiate `Scalar` on the real numbers and `Atlas` on the chart union. Supply the genuine topology, compact sets, log transition functions and all holomorphic test discs. The disc characterization of plurisubharmonicity and the construction of a Hermitian metric from compatible weights are needed to interpret `Weights` geometrically.
* **Circular average.** Construct `Family` from the exhaustion. This includes averaging, the truncation and upper semicontinuity argument in the discontinuous case, the real-line convexity theorem for imaginary-translation-invariant subharmonic functions, the end behavior, and an upper bound on the logarithmic moduli of a larger sublevel over compact chart sets. Some general averaging and norm arguments are in `Bundle.lean`. The two interfaces still need a common geometric model.
* **Analysis on the disc.** Supply the boundary metric and its penalty laws, the real infimum, the implication from a Lipschitz bound to continuity, integration and monotone convergence. The harmonic extension, center formula, subharmonicity of the lifted profile, boundary limsup comparison and maximum principle are explicit inputs.
* **Regularity.** Use the bounded alternative with the unrestricted regularity predicate in Proposition 3.5. For Proposition 3.3 choose the predicate for the prescribed class. The implicit function theorem is an input in the differentiable and analytic cases. Hölder estimates require the existence of the coordinate patches with the stated bounds. In the higher-order route one must also supply the differentiated identity, the Hölder estimates for its generators and the local closure properties.

The final equivalence has witness types $E,M$ for exhaustions and metrics. Its three maps provide an averaged family for each $e\in E$, realize each compatible weight system by some $m\in M$, and produce an exhaustion from the existence of a metric. These maps are hypotheses. The construction of the weights from the family is the content of the forward direction.
