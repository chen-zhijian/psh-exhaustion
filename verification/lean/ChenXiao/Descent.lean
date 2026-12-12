import ChenXiao.Disc
import ChenXiao.Stein

/-!
# Theorems 1.3 and 1.4 with a common disc test

For 1.3 the quantifier over resolutions is represented by an arbitrary
indexed family with one designated good resolution. For 1.4 the target
and the component families are part of Stein.Setting. The point-set and
order arguments are independent of the analytic realizations.
-/

namespace ChenXiao

open Analysis
open Analysis.Value (fin bot)
open Radius (Scalar)

section Normal
variable {R T Y : Type} [Scalar R]

structure LocalFunctions (D : Domain Y T R) where
  C : Type
  re : C → R
  hol : (Y → Prop) → (Y → C) → Prop

def LocalFunctions.realPart {D : Domain Y T R} (A : LocalFunctions D)
    (u : Y → Value R) (y : Y) : Prop :=
  ∃ U g, D.space.opened U ∧ U y ∧ A.hol U g ∧ ∀ z, U z → u z = fin (A.re (g z))

/-- The three alternatives, including the assertion for every resolution.
The input NormalData pertains only to the chosen good resolution g. -/
theorem theorem13 {J : Type} {X : J → Type} {E : Domain Y T R}
    {D : (i : J) → Domain (X i) T R} {sy : (Y → Value R) → Prop}
    {sx : (i : J) → (X i → Value R) → Prop}
    (p : ∀ i, DiscResolution (D i) E (sx i) sy) (g : J)
    (sing : Y → Prop) (A : LocalFunctions E)
    (data : Surface.NormalData (p g).resolution.projection sing A.realPart) :
    (Has E ↔ ∃ i, Has (D i)) ∧
    (Has E ↔ ∃ u, Psh E u ∧ sy u ∧ Exhausts E.space u ∧
      ∀ y, sing y → A.realPart u y) ∧
    (∀ u, Psh E u → sy u → Exhausts E.space u → ∀ i,
      Psh (D i) (u ∘ (p i).map) ∧ sx i (u ∘ (p i).map) ∧
      Exhausts (D i).space (u ∘ (p i).map)) := by
  obtain ⟨resolution, adapted, pullAll⟩ := Surface.normalSurface
    (fun i => (p i).resolution.projection) (fun i => (p i).resolution.descent) g sing A.realPart data
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨i, hi⟩ := resolution.mp ((surface_has sy).mpr h)
      exact ⟨i, (surface_has (sx i)).mp hi⟩
    · rintro ⟨i, hi⟩
      exact (surface_has sy).mp (resolution.mpr ⟨i, (surface_has (sx i)).mpr hi⟩)
  · constructor
    · intro h
      obtain ⟨u, hu, hs, he, hr⟩ := adapted.mp ((surface_has sy).mpr h)
      exact ⟨u, hu, hs, (surface_exhausts sy).mp he, hr⟩
    · rintro ⟨u, hu, _, he, _⟩
      exact ⟨u, hu, he⟩
  · intro u hu hs he i
    obtain ⟨h, k, e⟩ := pullAll u hu hs ((surface_exhausts sy).mpr he) i
    exact ⟨h, k, (surface_exhausts (sx i)).mp e⟩

end Normal

section Fibers
variable {X S T : Type} {F : X → S} {D : Stein.Setting F} [Scalar D.R]
variable {M : Domain X T D.R}

/-- Inputs relating the local geometry of a map to the source domain.
The sublevel theorem here is the external [24, Proposition 4.4].
The parameter u is the original exhaustion, possibly minus infinity. -/
structure FiberGeometry (D : Stein.Setting F) [Scalar D.R]
    (M : Domain X T D.R) (u : X → Value D.R) : Prop where
  topo : Topology M.space
  compact : D.compact = M.space.compact
  closed : ∀ A, D.closed A → M.space.opened (fun x => ¬ A x)
  order : ∀ a b, D.lt a b ↔ a < b
  levelMono : ∀ n m, n ≤ m → D.level n ≤ D.level m
  cofinal : ∀ a, ∃ n, a < D.level n
  positive : ∀ n, Scalar.zero < D.level n
  rho : ∀ x, fin (D.rho x) = Value.join (u x) (fin Scalar.zero)
  connected : ∀ s C, Stein.CompactPart D s C → Modification.ConnectedOn M.space C
  support : Nonempty (Support M)
  access : ∀ s C, Stein.CompactPart D s C → Accessible M C
  sublevel : ∀ v : X → Value D.R, Psh M v → Exhausts M.space v →
    ∀ U, D.hc U → ∀ c, D.hc (fun x => U x ∧ v x < fin c)

namespace FiberGeometry
variable {u : X → Value D.R} (g : FiberGeometry D M u)
include g

theorem identify (n : Nat) :
    Stein.stage D n = (fun x => u x < fin (D.level n)) := by
  funext x
  apply propext
  unfold Stein.stage
  rw [g.order]
  change fin (D.rho x) < fin (D.level n) ↔ _
  rw [g.rho, Value.join_iff]
  exact ⟨And.left, fun h => ⟨h, g.positive n⟩⟩

theorem stages (hp : Psh M u) (he : Exhausts M.space u)
    (closedUnions : Stein.ClosedUnions D) : Stein.Exhaustion D where
  cofinal := by
    intro t
    obtain ⟨n, hn⟩ := g.cofinal t
    exact ⟨n, (g.order _ _).mpr hn⟩
  increasing := by
    intro n m h x hx
    exact (g.order _ _).mpr (Scalar.ltLe ((g.order _ _).mp hx) (g.levelMono n m h))
  enclosure := by
    intro n
    rw [g.identify, g.compact]
    exact he _
  closedSubset := by
    intro A K ha hk sub
    rw [g.compact] at hk ⊢
    have cut : (fun x => K x ∧ ¬ ¬ A x) = A := by
      funext x
      exact propext ⟨fun h => Classical.byContradiction h.2, fun h => ⟨sub x h, fun h' => h' h⟩⟩
    rw [← cut]
    exact M.space.diffOpen hk (g.closed A ha)
  closedBlock := Stein.closedBlockOfUnions closedUnions
  maximum := by
    intro s C hc x y hx hy
    have k : M.space.compact C := g.compact ▸ hc.2
    obtain ⟨support⟩ := g.support
    have eq := constant_compact g.topo k (g.connected s C hc)
      (support.maximum (g.access s C hc)) hp x y hx hy
    apply Value.fin.inj
    rw [g.rho x, g.rho y, eq]
  sublevel := by
    intro U h n
    rw [g.identify]
    exact g.sublevel u hp he U h _

end FiberGeometry

/-- Theorem 1.4, allowing a discontinuous and extended-valued exhaustion.
The local Stein and relative reduction inputs are separate from it. -/
theorem theorem14 {u : X → Value D.R} (g : FiberGeometry D M u)
    (hp : Psh M u) (he : Exhausts M.space u)
    (localRules : Stein.LocalRules D)
    (reductions : Stein.Reductions D (g.stages hp he localRules.closedUnions))
    (fibers : ∀ s C, D.comp s C → M.space.compact C ∨ D.stein C) :
    D.hc (Stein.Full X) := by
  apply Stein.theorem61 ⟨g.stages hp he localRules.closedUnions, reductions, localRules⟩
  intro s C hc
  rw [g.compact]
  exact fibers s C hc

end Fibers
end ChenXiao
