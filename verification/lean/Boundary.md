# Boundary decay and ordinary double crossings

[Section 5 of Chen and Xiao](https://arxiv.org/pdf/2612.09791v1#page=19) uses two local arguments formalized in **ChenXiao.Boundary**. This module imports **ChenXiao.Surface**. Both arguments are conditional on the analytic data described below.

## Uniform boundary decay on pages 19–20

Write $E=\partial U$, let $A$ be an open collar inside $U$ disjoint from $K_0$, and put $v=-u$ on $A$. The finite scalars used on the collar are independent of the value type of $u$ on the entire domain. This allows $u=-\infty$ at interior points. Let $w_j$ be $-u_j$ extended by zero, along the chosen subsequence.

1. **Barrier.control** treats the exterior of $U_j$, the inner region $r_j\le c-d$, and the outer collar separately. On the inner region $d\le c-\rho$ absorbs the Green bound. In the collar $c_j-r_j\le c-\rho$. Together these give $w_j\le C(c-\rho)_+$.
2. **Mean.gap** compares $(c-\rho)_+$ with $M_n-\rho$ on the averaging ball, where $M_n$ is an upper bound there. Since $c\le\rho(x)$ and $\rho(x)$ is bounded above by the mean of $\rho$, the mean of the positive part is at most $M_n-\rho(x)$. The comparison requires integrability only for the functions actually used.
3. **WeakLimit.pass** transfers a common upper bound to the continuous limit on an open patch. If the limit exceeded the bound at a point, continuity would give a smaller ball where it exceeded the bound by a fixed positive amount. Integrating against a nonnegative normalized test function there contradicts convergence of the tested sequence.
4. **Chart.control** combines the preceding estimates and the supplied interior estimate. On the inner ball it gives

   $$v(y)\le C_1 C_2\bigl(M_n-\rho(x)\bigr).$$

   **Chart.decay** uses upper semicontinuity at $x$ and continuity of scalar multiplication at zero to obtain a suitable ball for each tolerance.
5. **CompactBoundary.uniform** chooses a finite subcover by balls of half the radii just obtained. **finiteIndex** finds a common smaller dyadic radius. The triangle inequality places the whole tube inside the union of the original balls. Thus **uniformBoundary** gives a single $N$ for which $v(y)<\epsilon$ whenever $x\in E$, $y\in A$ and $y\in B_N(x)$.
6. **compactAway** removes a uniform tube from $\overline U$ and proves that every set separated from zero by a positive lower bound on $v$ in the collar lies in a compact subset of $U$. In particular use $\epsilon=-s$ for a level $s<0$. **Candidates.levels** uses this compact containment to supply the relative compactness needed for the component argument. **admissibleBoundary** then invokes **Surface.Levels.avoid** to choose a boundary avoiding the exceptional set.

The dyadic balls in these statements are from a compatible metric. Their initial scale must be small enough for the chosen coordinate estimates near the compact boundary. The proof needs only the stated nesting, half-radius triangle and finite subcover properties. It does not assume continuity of the original psh exhaustion.

The remaining inputs include the Green and barrier bounds on the two regions, submean and upper semicontinuity, an interior estimate for subsolutions, distributional convergence against normalized test functions, and the existence of those tests. The topology of the compact closure, Sard selection and the regular-level component theorem are also inputs. **Candidates.levels** supplies a construction for a step inside the negative-potential argument. Constructing the potential itself and instantiating these data on a complex surface remain open.

## Local extension on page 23

For a function $h$ on the crossing $\{x=a\}\cup\{y=b\}$, assume the two branch restrictions extend separately to holomorphic functions $f,g$ on a product neighborhood. **crossingExtension** constructs

$$F(x,y,w)=f(x,b,w)+g(a,y,w)-f(a,b,w).$$

It proves ambient holomorphicity from closure under coordinate restrictions, sums and differences, and checks both restrictions by ring arithmetic. **weakNormalCrossing** applies this formula to continuous functions holomorphic on the regular locus, given the two branchwise extension theorems. The analytic removability theorem and the geometric realization of the nodal bundles in Proposition 5.4 still need independent proofs.
