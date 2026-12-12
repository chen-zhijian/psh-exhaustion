import ChenXiao.Descent
import ChenXiao.Regularity
import ChenXiao.Residue

/-!
# Principal-parts example and its consequences

This file connects the analytic obstruction and the norm construction to
the same total space. In particular the nonsplitting of the cocycle in the
canonical-bundle example is derived from the residue theorem. The existence
of geometric realizations of the hypotheses has not been proved.
-/

namespace ChenXiao.Results

open Analysis Regularity
open Analysis.Value (fin)
open Radius (Scalar)

noncomputable section

variable {R X Y T : Type} [Scalar R] {o : UnitScale R}
    {D : Domain X T R} {A : Calculus X R}

/-- The input data for the choice F = K_B. The two metric chart conditions
ensure that the weight tests have the asserted regularity on the base. -/
structure Canonical (D : Domain X T R) (A : Calculus X R) (o : UnitScale R) where
  projective : Projective.Data D.space
  lineLip : Bundle.Space X R
  lineC1 : Bundle.Space X R
  lipLocal : Charts D A (lip o) lineLip
  c1Local : Charts D A (o := o) (.finite 1) lineC1
  lipGlobal : ContinuousCharts D.space lineLip
  c1Global : ContinuousCharts D.space lineC1
  rLip : RadialData lineLip
  rC1 : RadialData lineC1
  lipAtlas : MetricCharts rLip (lip o)
  c1Atlas : MetricCharts rC1 (o := o) (.finite 1)
  squaredNorm : NormData lineLip rLip
  curve : Residue.Atlas
  residue : Residue.ResidueTheory curve
  geometric : Residue.Geometry curve (Nonempty (Radius.Weights rLip.atlas))
    (Nonempty (Radius.Weights rC1.atlas))

namespace Canonical

def ruled (c : Canonical D A o) : Ruled D.space c.lineLip c.lineC1 where
  lipschitz := c.rLip
  differentiable := c.rC1
  lipNorm := c.squaredNorm
  surface := Residue.construction c.curve c.residue c.geometric
  lipCharts := c.lipGlobal
  c1Charts := c.c1Global

theorem metricGap (c : Canonical D A o) : HasMetric c.lipAtlas ∧ ¬ HasMetric c.c1Atlas := by
  have h := Residue.gap c.curve c.residue c.geometric
  exact ⟨(weights c.lipAtlas).mp h.1, fun k => h.2 ((weights c.c1Atlas).mpr k)⟩

/-- Conditional statement of Theorem 1.1 for the canonical-bundle example.
All exhaustions here use the strict sublevels from page 1. -/
theorem theorem11 (c : Canonical D A o) :
    Modification.Connected D.space ∧ c.projective.smooth ∧ c.projective.dim = 3 ∧
    c.projective.quasiProjective ∧ HasClass D A (lip o) ∧
    ¬ HasClass D A (o := o) (.finite 1) ∧
    HasClass D A (o := o) (.finite 0) ∧ ¬ HasClass D A (o := o) .smooth ∧
    ∀ r : Class o, Calculus.Strong r → ¬ HasClass D A r :=
  threefold c.lipLocal c.c1Local c.projective c.ruled

abbrev Model (c : Canonical D A o) (x : X) :=
  Modification.PointData D.space (Bundle.Good (scale R) c.lineLip)
    (Bundle.Good (scale R) c.lineC1) x

/-- Each selected point gets a modification. Its analytic predicates
are the ones used in the two cutoff constructions. -/
theorem theorem12 (c : Canonical D A o) (models : ∀ x, Model c x) :
    ∀ x, Modification.Conclusion (models x) :=
  ChenXiao.theorem12 c.ruled models

end Canonical

/-- A map with the pullback properties needed at one regularity index. -/
structure Pullback (D : Domain X T R) (E : Domain Y T R) (A : Calculus X R)
    (B : Calculus Y R) (r : Class o) (p : X → Y) : Prop where
  holomorphic : Map D E p
  proper : Proper D E p
  regular : ∀ u, B.regular u r → A.regular (u ∘ p) r

variable {E : Domain Y T R} {B : Calculus Y R} {r : Class o} {p : X → Y}

theorem Pullback.has (h : Pullback D E A B r p) (e : HasClass E B r) : HasClass D A r := by
  obtain ⟨u, hp, hr, he⟩ := e
  exact ⟨u ∘ p, pull (v := fun z => fin (u z)) h.holomorphic hp, h.regular u hr,
    pull_exhaustion (v := fun z => fin (u z)) h.proper he⟩

/-- A compact factor, with the product topology specified through the
compact rectangle theorem, continuity of projection, and closed slices. -/
structure Factor {Y : Type} (base : Modification.Space X)
    (total : Modification.Space (X × Y)) (y : Y) : Prop where
  rectangle : ∀ K, base.compact K → total.compact (fun z => K z.1)
  closedSlice : total.opened (fun z => z.2 ≠ y)
  proj : ∀ K, total.compact K → base.compact (Modification.image Prod.fst K)

theorem sectionProper {Z : Domain (X × Y) T R} {y : Y}
    (f : Factor D.space Z.space y) : Proper D Z (fun x => (x,y)) := by
  intro K k
  have hc := Z.space.diffOpen k f.closedSlice
  have im := f.proj _ hc
  have e : Modification.image Prod.fst (fun z => K z ∧ ¬ z.2 ≠ y) =
      (fun x => K (x,y)) := by
    funext x
    apply propext
    constructor
    · rintro ⟨⟨a,b⟩, ⟨ha, hb⟩, hx⟩
      change a = x at hx
      have eq : b = y := Classical.byContradiction hb
      subst a
      subst b
      exact ha
    · intro h
      exact ⟨(x,y), ⟨h, fun bad => bad rfl⟩, rfl⟩
  rw [e] at im
  exact im

/-- This gives the higher dimensional counterexamples when Y is a
compact complex manifold of the prescribed dimension. -/
theorem productGap {Z : Domain (X × Y) T R} {y : Y} (C : Calculus (X × Y) R)
    (c : Canonical D A o) (f : Factor D.space Z.space y)
    (p : Map Z D Prod.fst) (i : Map D Z (fun x => (x,y)))
    (liftLip : ∀ u, A.regular u (lip o) → C.regular (u ∘ Prod.fst) (lip o))
    (restrictC1 : ∀ v, C.Ck v 1 → A.Ck (fun x => v (x,y)) 1) :
    HasClass Z C (lip o) ∧ ¬ HasClass Z C (o := o) (.finite 1) := by
  obtain ⟨_, _, _, _, h, hn, _⟩ := c.theorem11
  have proj : Pullback Z D C A (lip o) Prod.fst := ⟨p, f.rectangle, liftLip⟩
  have inc : Pullback D Z A C (o := o) (.finite 1) (fun x => (x,y)) :=
    ⟨i, sectionProper f, restrictC1⟩
  exact ⟨proj.has h, fun bad => hn (inc.has bad)⟩

end
end ChenXiao.Results

