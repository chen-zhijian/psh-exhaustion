import ChenXiao.Radius
import ChenXiao.Bundle

/-!
# Geometric construction of the radial profiles in Sections 3.1 and 3.2

On an annulus subtract m log |λ|² from a radial subharmonic function.
The maximum principle bounds any middle circle by one of the two boundary
values. All arguments here work without lower semicontinuity in the base.
-/

namespace ChenXiao.Annulus

open Radius

variable {R X G Z D I S : Type} [Scalar R]

/-- Two elementary rearrangements and the one-sided continuity of an
affine function. The order is dense and unbounded above. -/
structure Affine (R : Type) [Scalar R] : Prop where
  dense : ∀ a b : R, a < b → ∃ t, a < t ∧ t < b
  large : ∀ a b : R, ∃ t, a < t ∧ b < t
  rearrange : ∀ a b u v m : R, u - m * a ≤ v - m * b ↔ m * (b - a) ≤ v - u
  upper : ∀ a b u v m : R, a < b →
    (v - m * b ≤ u - m * a ↔ (v - u) / (b - a) ≤ m)
  left : ∀ u c t m : R, c < u → ∃ x, x < t ∧ c - m * x < u - m * t
  mono : ∀ u v s : R, u ≤ v → u - s ≤ v - s

def BoundaryMax (u : R → R) : Prop :=
  ∀ a b d m, a < b → b < d →
    u b - m * b ≤ u a - m * a ∨ u b - m * b ≤ u d - m * d

theorem convex (l : Affine R) {u : R → R} (h : BoundaryMax u)
    (a b d : R) (ab : a < b) (bd : b < d) :
    secant u a b ≤ secant u b d := by
  apply Scalar.leNotLt.mpr
  intro ht
  obtain ⟨m, lo, hi⟩ := l.dense _ _ ht
  rcases h a b d m ab bd with left | right
  · exact Scalar.ltNotLe.mp hi ((l.upper a b _ _ m ab).mp left)
  · exact Scalar.ltNotLe.mp lo
      ((Scalar.slopeBound bd).mpr ((l.rearrange b d _ _ m).mp right))

/-- On the left of t use any secant starting at t as an upper bound
on the slope. This prevents a jump up to u(t) across the chosen level. -/
theorem persists (l : Affine R) {u : R → R} (h : BoundaryMax u)
    (c t : R) (hc : c < u t) : ∃ x, x < t ∧ c < u x := by
  obtain ⟨b, hb, _⟩ := l.large t t
  let m := secant u t b
  obtain ⟨x, hx, ht⟩ := l.left (u t) c t m hc
  have bound := (l.upper x t (u x) (u t) m hx).mpr (convex l h x t b hx hb)
  refine ⟨x, hx, Scalar.ltNotLe.mpr ?_⟩
  intro hxc
  exact Scalar.ltNotLe.mp ht (Scalar.trans bound (l.mono _ _ _ hxc))

/-- The geometric data refer to the mean q, before selecting a level root.
escapeCompact bounds the logarithmic parameter over a compact base patch
when the corresponding point of the total space lies in a compact set. -/
structure Charts (s : Bundle.Scale R) (B : Bundle.Space X R)
    (A : Atlas R Z D I S) (action : Bundle.Action G X)
    (ray : Z → R → X) (q : X → R) where
  order : ∀ x y, s.lt x y ↔ x < y
  line : Affine R
  c : R
  singleton : ∀ z, A.compact (fun w => w = z)
  escapeCompact : ∀ K, A.compact K → ∀ L, B.compact L →
    ∃ r : R, ∀ z, K z → ∀ t, L (ray z t) → t < r
  atZero : ∀ z t, ∃ a, a < t ∧ q (ray z a) < c
  uscRay : ∀ z t, q (ray z t) < c → ∃ d, t < d ∧ q (ray z d) < c
  annulus : ∀ z, BoundaryMax (fun t => q (ray z t))
  rotate : ∀ z w a, A.overlap z w a → ∀ t,
    ∃ k, ray w (t + a) = action.act k (ray z t)
  opened : ∀ t, A.isOpen (fun z => q (ray z t) < c)
  pullback : ∀ d b, A.circle.continuous b →
    A.subharmonic (liftDisc A (fun z t => q (ray z t)) d b)
  upperLimit : ∀ d b, A.circle.continuous b → ∀ x r, q (ray (A.boundary d x) (b x)) ≤ r →
    A.limsupLE (liftDisc A (fun z t => q (ray z t)) d b) x r
  regularity : Control A (fun z t => q (ray z t)) c

namespace Charts

variable {s : Bundle.Scale R} {B : Bundle.Space X R} {A : Atlas R Z D I S}
    {action : Bundle.Action G X} {ray : Z → R → X} {q : X → R}
    (p : Charts s B A action ray q)

theorem escape (he : Bundle.Exhausts s B q) (K : Z → Prop) (hk : A.compact K) :
    ∃ d r, p.c < d ∧ ∀ z, K z → ∀ t, q (ray z t) < d → t < r := by
  obtain ⟨d, hd, _⟩ := p.line.large p.c p.c
  obtain ⟨L, hL, sub⟩ := he d
  obtain ⟨r, hr⟩ := p.escapeCompact K hk L hL
  exact ⟨d, r, hd, fun z hz t ht => hr z hz t (sub _ ((p.order _ _).mpr ht))⟩

theorem levels (he : Bundle.Exhausts s B q) (z : Z) :
    LevelData (fun t => q (ray z t)) p.c := by
  refine ⟨p.atZero z, ?_, p.uscRay z, persists p.line (p.annulus z) p.c,
    convex p.line (p.annulus z)⟩
  intro t
  obtain ⟨d, r, hd, bound⟩ := p.escape he _ (p.singleton z)
  obtain ⟨b, ht, hr⟩ := p.line.large t r
  refine ⟨b, ht, Scalar.ltNotLe.mpr ?_⟩
  intro h
  have hlt : q (ray z b) < d :=
    Scalar.ltNotLe.mpr fun bad => Scalar.ltNotLe.mp hd (Scalar.trans bad h)
  exact Scalar.ltNotLe.mp hr (Scalar.weak (bound z rfl b hlt))

def family (he : Bundle.Exhausts s B q) (inv : ∀ k x, q (action.act k x) = q x) :
    Family A where
  u := fun z t => q (ray z t)
  c := p.c
  levels := p.levels he
  shift := by
    intro z w a hw t
    obtain ⟨k, h⟩ := p.rotate z w a hw t
    rw [h, inv]
  openSublevel := p.opened
  escape := p.escape he
  pullback := p.pullback
  upperLimit := p.upperLimit
  control := p.regularity

end Charts
end ChenXiao.Annulus
