import ChenXiao.Grauert
import ChenXiao.Bundle
import ChenXiao.Exhaustion
import ChenXiao.Stein
import ChenXiao.Annulus
import ChenXiao.Projective

/-!
# From metric weights to the threefold statements

Each occurrence of a regularity class is represented by its predicate on
charts in the volume space and in the weight atlas. The respective line
data must be supplied for the intended class. No theorem in this file
asserts that the input structures have been constructed on a manifold.
-/

namespace ChenXiao

open Radius (Scalar)
open Analysis.Value (fin)

noncomputable section

variable {R X Y : Type} [Scalar R]

/-- Use one order on the radial parameters and on exhaustion values. -/
def scale (R : Type) [Scalar R] : Bundle.Scale R := by
  classical
  exact {
    zero := Scalar.zero
    lt := (· < ·)
    le := (· ≤ ·)
    strict := fun _ _ => Scalar.ltNotLe
    trans := fun h k => Scalar.trans h k
    join := fun a b => if a ≤ b then b else a
    left := by
      intro a b t h
      split
      · rename_i k
        exact Scalar.ltLe h k
      · exact h
    right := by
      intro a b t h
      split
      · exact h
      · rename_i k
        exact Scalar.ltLe h (Scalar.weak (Scalar.ltNotLe.mpr k))
  }

/-- A witness for a finite psh exhaustion in the specified regularity class.
For the bounded-weight argument one uses the class of locally bounded
functions and truncates an arbitrary exhaustion first. -/
abbrev Witness (B : Bundle.Space X R) :=
  {q : X → R // Bundle.Good (scale R) B q ∧ Bundle.Exhausts (scale R) B q}

theorem witness_iff (B : Bundle.Space X R) :
    Nonempty (Witness B) ↔ Bundle.Has (scale R) B := by
  constructor
  · rintro ⟨⟨q, h⟩⟩
    exact ⟨q, h⟩
  · rintro ⟨q, h⟩
    exact ⟨⟨q, h⟩⟩

/-- Geometric inputs for one direction of the line criterion. The chart
parameterization and the circle action are fixed before an exhaustion is
chosen. The averaging acts on the given function. -/
structure RadialData (B : Bundle.Space X R) where
  Z : Type
  Disc : Type
  Interior : Type
  Circle : Type
  atlas : Radius.Atlas R Z Disc Interior Circle
  haar : Bundle.Average Circle (scale R)
  action : Bundle.Action Circle X
  avg : Bundle.Averaging (Witness B) (scale R) B haar action
  original : ∀ e, avg.input e = e.val
  ray : Z → R → X
  charts : ∀ q, Bundle.GoodOn (scale R) B (Bundle.whole X) q →
    (∀ k x, q (action.act k x) = q x) →
    Nonempty (Annulus.Charts (scale R) B atlas action ray q)

/-- A metric is represented by its compatible weights. The dual-norm
identities, comparison with the reference metric and local analytic
rules remain inputs. The norm is constructed by gluing local formulae. -/
structure NormData (B : Bundle.Space X R) (d : RadialData B) where
  transition : Radius.Weights d.atlas → Bundle.Transition X R
  foot : ∀ w, (transition w).index → X → d.Z
  pullback : ∀ w i x, (transition w).chart i x →
    (transition w).weight i x = w.psi (foot w i x)
  charts : ∀ w q, (∀ i x, (transition w).chart i x →
    q x = Bundle.chartNorm (transition w) i x) →
    Nonempty (Bundle.NormCharts (scale R) B q) ∧
    Nonempty (Bundle.Comparison (scale R) B q)

variable {B : Bundle.Space X R}

/-- The profile is the actual orbit mean on the chosen ray. This makes
the choice of level and the sign of the logarithmic weights inspectable. -/
theorem RadialData.profile (d : RadialData B) (e : Witness B) :
    ∃ F : Radius.Family d.atlas, ∀ z t,
      F.u z t = Bundle.orbitMean d.haar d.action e.val (d.ray z t) := by
  have valid := d.avg.eligible e
  let q := Bundle.orbitMean d.haar d.action (d.avg.input e)
  have hg : Bundle.GoodOn (scale R) B (Bundle.whole X) q :=
    ⟨d.avg.regularity e, Bundle.orbit_upper d.avg e,
      Bundle.orbit_submean d.haar d.action _ valid d.avg.rotates
        (d.avg.fubini e) (d.avg.submean e)⟩
  have inv := Bundle.orbit_invariant d.haar d.action _ valid d.avg.haar
  obtain ⟨p⟩ := d.charts q hg inv
  have he := Bundle.orbit_exhausts d.haar d.action _ valid d.avg.compactAction
    (d.avg.exhaustive e)
  refine ⟨p.family he inv, ?_⟩
  intro z t
  change Bundle.orbitMean d.haar d.action (d.avg.input e) _ = _
  rw [d.original]

theorem RadialData.metric (d : RadialData B) :
    Bundle.Has (scale R) B → Nonempty (Radius.Weights d.atlas) := by
  intro h
  obtain ⟨e⟩ := (witness_iff B).mpr h
  obtain ⟨F, _⟩ := d.profile e
  exact ⟨F.weights⟩

theorem NormData.formula {d : RadialData B} (n : NormData B d)
    (w : Radius.Weights d.atlas) :
    ∃ q, Bundle.Good (scale R) B q ∧ Bundle.Exhausts (scale R) B q ∧
      ∀ i x, (n.transition w).chart i x →
        q x = (n.transition w).mul ((n.transition w).sq i x)
          ((n.transition w).exp (w.psi (n.foot w i x))) := by
  obtain ⟨q, eq, _⟩ := Bundle.glue_norm (n.transition w)
  obtain ⟨⟨a⟩, ⟨c⟩⟩ := n.charts w q eq
  obtain ⟨g, h⟩ := Bundle.squaredNorm a c
  refine ⟨q, g, h, ?_⟩
  intro i x hx
  rw [← n.pullback w i x hx]
  exact eq i x hx

theorem NormData.exhaustion {d : RadialData B} (n : NormData B d) :
    Nonempty (Radius.Weights d.atlas) → Bundle.Has (scale R) B := by
  rintro ⟨w⟩
  obtain ⟨q, hg, he, _⟩ := n.formula w
  exact ⟨q, hg, he⟩

/-- Theorem 3.4, conditional on the analytic data for the class in question. -/
theorem lineCriterion {d : RadialData B} (n : NormData B d) :
    Bundle.Has (scale R) B ↔ Nonempty (Radius.Weights d.atlas) :=
  ⟨d.metric, n.exhaustion⟩

/-- Corollary 3.6 and the finite locally bounded version of Corollary 3.7.
The cutoff premise is unavailable for the real analytic class. -/
theorem vectorCriterion {V : Bundle.Space Y R} {d : RadialData B}
    (n : NormData B d) (p : Bundle.ProperMap (scale R) B V)
    (i : Bundle.Incidence p) (k : Bundle.Cutoff (scale R) V) :
    Bundle.Has (scale R) V ↔ Nonempty (Radius.Weights d.atlas) :=
  (Bundle.vector_reduction i k).trans (lineCriterion n)

theorem vectorNecessity {V : Bundle.Space Y R} (d : RadialData B)
    (p : Bundle.ProperMap (scale R) B V) :
    Bundle.Has (scale R) V → Nonempty (Radius.Weights d.atlas) :=
  Bundle.vectorForward p d.metric

/-- Local and global disc tests must be compatible. For the class with no
prescribed regularity, boundedness below suffices in the forward direction.
No continuity of u is required. -/
structure BoundedCharts {T : Type} (D : Analysis.Domain X T R) (B : Bundle.Space X R) : Prop where
  compact : B.compact = D.space.compact
  localize : ∀ u : X → R, Analysis.Psh D (fun x => fin (u x)) →
    (∀ x, Scalar.zero ≤ u x) → Bundle.Good (scale R) B u
  globalize : ∀ u, Bundle.Good (scale R) B u → Analysis.Psh D (fun x => fin (u x))

theorem finiteReduction {T : Type} {D : Analysis.Domain X T R} (c : BoundedCharts D B) :
    Analysis.Has D ↔ Bundle.Has (scale R) B := by
  have levels (u : X → R) : Analysis.Exhausts D.space (fun x => fin (u x)) ↔
      Bundle.Exhausts (scale R) B u := by
    unfold Analysis.Exhausts Bundle.Exhausts
    rw [c.compact]
    exact Iff.rfl
  constructor
  · rintro ⟨f, hf, he⟩
    obtain ⟨u, hu, h, lo, _⟩ := Analysis.truncate hf he Scalar.zero
    exact ⟨u, c.localize u hu lo, (levels u).mp h⟩
  · rintro ⟨u, hu, he⟩
    exact ⟨_, c.globalize u hu, (levels u).mpr he⟩

theorem boundedLine {T : Type} {D : Analysis.Domain X T R} (c : BoundedCharts D B)
    {d : RadialData B} (n : NormData B d) :
    Analysis.Has D ↔ Nonempty (Radius.Weights d.atlas) :=
  (finiteReduction c).trans (lineCriterion n)

theorem boundedVector {T : Type} {D : Analysis.Domain Y T R} {V : Bundle.Space Y R}
    (c : BoundedCharts D V) {d : RadialData B} (n : NormData B d)
    (p : Bundle.ProperMap (scale R) B V) (i : Bundle.Incidence p)
    (k : Bundle.Cutoff (scale R) V) :
    Analysis.Has D ↔ Nonempty (Radius.Weights d.atlas) :=
  (finiteReduction c).trans (vectorCriterion n p i k)

/-- Agreement of the compact sets and the one continuity condition needed
to use compact closed sublevels in Section 4. -/
structure ContinuousCharts (base : Modification.Space X) (B : Bundle.Space X R) : Prop where
  compact : B.compact = base.compact
  up : ∀ r : R, ∃ t, r < t
  lower : ∀ q, Bundle.Good (scale R) B q → ∀ c, base.opened (fun x => c < q x)

theorem chartExhaustion {base : Modification.Space X} (c : ContinuousCharts base B) :
    Bundle.Has (scale R) B ↔ Modification.Admits base (Bundle.Good (scale R) B) := by
  have levels (q : X → R) (h : Bundle.Good (scale R) B q) :
      Bundle.Exhausts (scale R) B q ↔ Modification.Exhausts base q := by
    unfold Bundle.Exhausts
    rw [c.compact]
    exact Analysis.closed_iff base q c.up (c.lower q h)
  constructor
  · rintro ⟨q, h, he⟩
    exact ⟨q, h, (levels q h).mp he⟩
  · rintro ⟨q, h, he⟩
    exact ⟨q, h, (levels q h).mpr he⟩

/-- Remaining data for the distinguished ruled surface and its dual
total space. Only the Lipschitz norm direction and C¹ radial direction
are needed. Nothing here asserts existence of an exhaustion. -/
structure Ruled (base : Modification.Space X) (L C : Bundle.Space X R) where
  lipschitz : RadialData L
  differentiable : RadialData C
  lipNorm : NormData L lipschitz
  surface : Grauert.Construction (Nonempty (Radius.Weights lipschitz.atlas))
    (Nonempty (Radius.Weights differentiable.atlas))
  lipCharts : ContinuousCharts base L
  c1Charts : ContinuousCharts base C

variable {base : Modification.Space X} {L C : Bundle.Space X R}

def Gap (base : Modification.Space X) (L C : Bundle.Space X R) : Prop :=
  Modification.Admits base (Bundle.Good (scale R) L) ∧
    ¬ Modification.Admits base (Bundle.Good (scale R) C)

/-- Analytic conclusion of Theorem 1.1 on the specified total space. -/
theorem exhaustionGap (r : Ruled base L C) : Gap base L C := by
  have h := Grauert.gap r.surface
  exact ⟨(chartExhaustion r.lipCharts).mp (r.lipNorm.exhaustion h.1),
    fun hc => h.2 (r.differentiable.metric ((chartExhaustion r.c1Charts).mpr hc))⟩

/-- Theorem 1.1 for a supplied projective realization of the ruled data.
The realization itself is a mathematical obligation. -/
theorem theorem11 (p : Projective.Data base) (r : Ruled base L C) :
    Modification.Connected base ∧ p.smooth ∧ p.dim = 3 ∧ p.quasiProjective ∧
    Modification.Admits base (Bundle.Good (scale R) L) ∧
    ¬ Modification.Admits base (Bundle.Good (scale R) C) := by
  obtain ⟨h, s, dim, qp⟩ := Projective.geometry p
  exact ⟨h, s, dim, qp, exhaustionGap r⟩

/-- Theorem 1.2 with its regularity gap supplied by Theorem 1.1. -/
theorem theorem12 (r : Ruled base L C)
    (models : ∀ x, Modification.PointData base (Bundle.Good (scale R) L)
      (Bundle.Good (scale R) C) x) (x : X) :
    Modification.Conclusion (models x) :=
  Modification.theorem12 models (exhaustionGap r) x

/-- A continuous-to-smooth upgrade would contradict the gap. -/
theorem nakano (r : Ruled base L C) (continuous smooth : (X → R) → Prop)
    (forgetLip : ∀ u, Bundle.Good (scale R) L u → continuous u)
    (forgetSmooth : ∀ u, smooth u → Bundle.Good (scale R) C u) :
    Modification.Admits base continuous ∧ ¬ Modification.Admits base smooth := by
  obtain ⟨⟨u, hu, he⟩, noC1⟩ := exhaustionGap r
  refine ⟨⟨u, forgetLip u hu, he⟩, ?_⟩
  rintro ⟨v, hv, hh⟩
  exact noC1 ⟨v, forgetSmooth v hv, hh⟩

end
end ChenXiao
