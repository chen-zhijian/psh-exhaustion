import ChenXiao.Surface

/-!
# Two coefficient computations in (3.11)

All input data are real and imaginary parts of directional derivatives.
These calculations concern the second jets. The rules identifying these
coefficients with derivatives of the actual compositions require calculus.
-/

namespace ChenXiao.Levi

variable {K : Type} [Lean.Grind.CommRing K]

def sq (x y : K) := x * x + y * y

/-- The value of the exponential is an arbitrary positive scalar. The
coordinates (x,y), (a,b) and (u,v) represent λ, ∂ϕ(ξ) and η. -/
def expanded (e x y a b u v H : K) : K :=
  e * (sq u v + 2 * (u * (x * a - y * b) + v * (x * b + y * a)) +
    sq x y * (sq a b + H))

theorem completeSquare (e x y a b u v H : K) :
    expanded e x y a b u v H =
      e * (sq (u + (x * a - y * b)) (v + (x * b + y * a)) + sq x y * H) := by
  unfold expanded sq
  grind

/-- Take η = -λ ∂ϕ(ξ) to kill the square in the converse test. -/
theorem horizontal (e x y a b H : K) :
    expanded e x y a b (-(x * a - y * b)) (-(x * b + y * a)) H =
      e * (sq x y * H) := by
  rw [completeSquare]
  unfold sq
  grind

/-- With V(z,ζ) = U(z,Re ζ), let V₂ be its Levi form in the direction
(ξ,2∂σ(ξ)). The four coefficients are those of U in that direction.
Here a+ib is ∂σ(ξ), p+iq is U_zt(ξ), and K is the real scalar ring. -/
def tangent (H p q tt a b : K) : K :=
  H + 2 * (p * a + q * b) + tt * sq a b

theorem implicitIdentity (H p q tt a b ut sigmaLevi : K)
    (twiceDifferentiated :
      H + p*a + q*b + (p*a + q*b) + tt*a*a + tt*b*b + ut*sigmaLevi = 0) :
    ut * (-sigmaLevi) = tangent H p q tt a b := by
  unfold tangent sq
  grind

variable [LE K]

structure Signs (K : Type) [Lean.Grind.CommRing K] [LE K] : Prop where
  square : ∀ x : K, 0 ≤ x*x
  sum : ∀ x y : K, 0 ≤ x → 0 ≤ y → 0 ≤ x+y
  product : ∀ x y : K, 0 ≤ x → 0 ≤ y → 0 ≤ x*y
  cancel : ∀ x y : K, 0 ≤ x → x ≠ 0 → 0 ≤ x*y → 0 ≤ y

theorem sq_nonneg (s : Signs K) (x y : K) : 0 ≤ sq x y :=
  s.sum _ _ (s.square x) (s.square y)

theorem normTest (s : Signs K) (e x y a b H : K)
    (he : 0 ≤ e) (hh : 0 ≤ H) (u v : K) :
    0 ≤ expanded e x y a b u v H := by
  rw [completeSquare]
  exact s.product _ _ he (s.sum _ _ (sq_nonneg s _ _) (s.product _ _ (sq_nonneg s x y) hh))

theorem normTestIff (s : Signs K) (e x y a b H : K)
    (he : 0 ≤ e) (he' : e ≠ 0) (off : sq x y ≠ 0) :
    (∀ u v, 0 ≤ expanded e x y a b u v H) ↔ 0 ≤ H := by
  refine ⟨?_, normTest s e x y a b H he⟩
  intro h
  have low := h (-(x * a - y * b)) (-(x * b + y * a))
  rw [horizontal] at low
  exact s.cancel _ _ (sq_nonneg s x y) off (s.cancel _ _ he he' low)

theorem implicitTest (s : Signs K) (H p q tt a b ut sigmaLevi : K)
    (twiceDifferentiated :
      H + p*a + q*b + (p*a + q*b) + tt*a*a + tt*b*b + ut*sigmaLevi = 0)
    (semipositive : 0 ≤ tangent H p q tt a b) (up : 0 ≤ ut) (nz : ut ≠ 0) :
    0 ≤ -sigmaLevi := by
  apply s.cancel _ _ up nz
  rw [implicitIdentity H p q tt a b ut sigmaLevi twiceDifferentiated]
  exact semipositive

end ChenXiao.Levi
