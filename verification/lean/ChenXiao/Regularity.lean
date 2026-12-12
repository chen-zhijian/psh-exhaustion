import ChenXiao.Main

/-!
# Regularity indices and statements with the strict exhaustion convention

Jets, the norm on the coordinate derivatives and the chart system have to
be supplied. The condition at exponent zero is represented by Cᵏ.
The estimates at positive exponent are entirely local.
-/

namespace ChenXiao.Regularity

open Analysis
open Value (fin)
open Radius (Scalar)

variable {R X Y T : Type} [Scalar R]

/-- The endpoint called one is part of the model of the real line. -/
structure UnitScale (R : Type) [Scalar R] where
  one : R
  pos : Scalar.zero < one

inductive Class (o : UnitScale R) where
  | finite (k : Nat)
  | smooth
  | analytic
  | holder (k : Nat) (α : R) (pos : Scalar.zero < α) (bound : α ≤ o.one)

def lip (o : UnitScale R) : Class o :=
  .holder 0 o.one o.pos (Scalar.refl _)

/-- Classes for which the smooth flat cutoff is available. -/
inductive Flexible {o : UnitScale R} : Class o → Prop where
  | finite (k : Nat) : Flexible (.finite k)
  | smooth : Flexible .smooth
  | holder (k : Nat) (α : R) (p : Scalar.zero < α) (h : α ≤ o.one) :
      Flexible (.holder k α p h)

variable {o : UnitScale R}

theorem noAnalytic : ¬ Flexible (o := o) .analytic := by
  intro h
  cases h

/-- All derivatives are real coordinate derivatives. A chart is allowed
to range over restrictions to smaller open subsets. The k-th jet
distance means the norm of the difference of the two k-th derivatives. -/
structure Calculus (X R : Type) [Scalar R] where
  chart : Type
  patch : chart → X → Prop
  cover : ∀ x, ∃ i, patch i x
  continuousDerivative : (X → R) → Nat → Prop
  analytic : (X → R) → Prop
  analyticSmooth : ∀ u, analytic u → ∀ k, continuousDerivative u k
  distance : chart → X → X → R
  jetDistance : chart → (X → R) → Nat → X → X → R
  power : R → R → R

namespace Calculus
variable (A : Calculus X R)

def Ck (u : X → R) (k : Nat) : Prop :=
  ∀ j, j ≤ k → A.continuousDerivative u j

def Estimate (u : X → R) (k : Nat) (α : R) : Prop :=
  ∀ x, ∃ i C, A.patch i x ∧ Scalar.zero < C ∧
    ∀ y z, A.patch i y → A.patch i z →
      A.jetDistance i u k y z ≤ C * A.power (A.distance i y z) α

def regular (u : X → R) : Class o → Prop
  | .finite k => A.Ck u k
  | .smooth => ∀ j, A.continuousDerivative u j
  | .analytic => A.analytic u
  | .holder k α _ _ => A.Ck u k ∧ A.Estimate u k α

theorem forget (u : X → R) (r : Class o) (h : A.regular u r) : A.Ck u 0 := by
  intro j hj
  have e : j = 0 := Nat.eq_zero_of_le_zero hj
  subst j
  cases r with
  | finite k => exact h 0 (Nat.zero_le k)
  | smooth => exact h 0
  | analytic => exact A.analyticSmooth u h 0
  | holder k _ _ _ => exact h.1 0 (Nat.zero_le k)

def Strong : Class o → Prop
  | .finite k => 1 ≤ k
  | .smooth => True
  | .analytic => True
  | .holder k _ _ _ => 1 ≤ k

theorem cOne (u : X → R) (r : Class o) (hr : Strong r) (h : A.regular u r) :
    A.Ck u 1 := by
  intro j hj
  cases r with
  | finite k => exact h j (Nat.le_trans hj hr)
  | smooth => exact h j
  | analytic => exact A.analyticSmooth u h j
  | holder k _ _ _ => exact h.1 j (Nat.le_trans hj hr)

end Calculus

/-- All thresholds in this predicate are finite. -/
def HasClass (D : Domain X T R) (A : Calculus X R) (r : Class o) : Prop :=
  ∃ u : X → R, Psh D (fun x => fin (u x)) ∧ A.regular u r ∧
    Exhausts D.space (fun x => fin (u x))

variable {D : Domain X T R} {A : Calculus X R} {r : Class o}

theorem continuous (h : HasClass D A r) : HasClass D A (o := o) (.finite 0) := by
  obtain ⟨u, hp, hr, he⟩ := h
  exact ⟨u, hp, A.forget u r hr, he⟩

theorem noStronger (h : ¬ HasClass D A (o := o) (.finite 1))
    (hr : Calculus.Strong r) : ¬ HasClass D A r := by
  rintro ⟨u, hp, hu, he⟩
  exact h ⟨u, hp, A.cOne u r hr hu, he⟩

/-- Local-to-global identification of the predicates used by the bundle
proof on the same total space. It does not mention exhaustion or metrics. -/
structure Charts (D : Domain X T R) (A : Calculus X R) (r : Class o)
    (B : Bundle.Space X R) : Prop where
  compact : B.compact = D.space.compact
  read : ∀ u, Bundle.Good (scale R) B u →
    Psh D (fun x => fin (u x)) ∧ A.regular u r
  localize : ∀ u, Psh D (fun x => fin (u x)) → A.regular u r → Bundle.Good (scale R) B u

variable {B : Bundle.Space X R}

theorem Charts.strict (c : Charts D A r B) : HasClass D A r ↔ Bundle.Has (scale R) B := by
  have levels (u : X → R) : Exhausts D.space (fun x => fin (u x)) ↔
      Bundle.Exhausts (scale R) B u := by
    unfold Exhausts Bundle.Exhausts
    rw [c.compact]
    exact Iff.rfl
  constructor
  · rintro ⟨u, hp, hreg, h⟩
    exact ⟨u, c.localize u hp hreg, (levels u).mp h⟩
  · rintro ⟨u, hg, he⟩
    have h := c.read u hg
    exact ⟨u, h.1, h.2, (levels u).mpr he⟩

/-- For each of the classes in (3.1), the weight predicate in the atlas
is required to have the same interpretation as the regularity on functions. -/
structure MetricCharts (d : RadialData B) (r : Class o) where
  base : Calculus d.Z R
  compatibility : ∀ f, d.atlas.regular f ↔ base.regular f r

def HasMetric {d : RadialData B} (m : MetricCharts d r) : Prop :=
  ∃ w : Radius.Weights d.atlas, m.base.regular w.psi r

theorem weights {d : RadialData B} (m : MetricCharts d r) :
    Nonempty (Radius.Weights d.atlas) ↔ HasMetric m := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w, (m.compatibility _).mp w.regular⟩
  · rintro ⟨w, _⟩
    exact ⟨w⟩

theorem theorem34 (c : Charts D A r B) {d : RadialData B}
    (m : MetricCharts d r) (n : NormData B d) :
    HasClass D A r ↔ HasMetric m :=
  c.strict.trans ((lineCriterion n).trans (weights m))

theorem corollary36 {V : Bundle.Space Y R} {E : Domain Y T R}
    {C : Calculus Y R} (c : Charts E C r V) {d : RadialData B}
    (m : MetricCharts d r) (n : NormData B d) (p : Bundle.ProperMap (scale R) B V)
    (i : Bundle.Incidence p) (cutoffs : Flexible r → Bundle.Cutoff (scale R) V)
    (hr : Flexible r) : HasClass E C r ↔ HasMetric m :=
  c.strict.trans ((vectorCriterion n p i (cutoffs hr)).trans (weights m))

theorem analyticVector {V : Bundle.Space Y R} {E : Domain Y T R}
    {C : Calculus Y R} (c : Charts E C (o := o) .analytic V) {d : RadialData B}
    (m : MetricCharts d (o := o) .analytic) (p : Bundle.ProperMap (scale R) B V) :
    HasClass E C (o := o) .analytic → HasMetric m :=
  fun h => (weights m).mp (vectorNecessity d p (c.strict.mp h))

/-- The exact regularity threshold and its consequences for the
specified realization. Only the model data are parameters here. -/
theorem threefold {L C : Bundle.Space X R}
    (l : Charts D A (lip o) L) (c : Charts D A (o := o) (.finite 1) C)
    (p : Projective.Data D.space) (g : Ruled D.space L C) :
    Modification.Connected D.space ∧ p.smooth ∧ p.dim = 3 ∧ p.quasiProjective ∧
    HasClass D A (lip o) ∧ ¬ HasClass D A (o := o) (.finite 1) ∧
    HasClass D A (o := o) (.finite 0) ∧ ¬ HasClass D A (o := o) .smooth ∧
    ∀ r : Class o, Calculus.Strong r → ¬ HasClass D A r := by
  obtain ⟨conn, smooth, dim, qp, h, k⟩ := theorem11 p g
  have lipEx := l.strict.mpr ((chartExhaustion g.lipCharts).mpr h)
  have noC1 : ¬ HasClass D A (o := o) (.finite 1) :=
    fun h1 => k ((chartExhaustion g.c1Charts).mp (c.strict.mp h1))
  exact ⟨conn, smooth, dim, qp, lipEx, noC1, continuous lipEx,
    noStronger noC1 (r := .smooth) trivial, fun _ hr => noStronger noC1 hr⟩

end ChenXiao.Regularity
