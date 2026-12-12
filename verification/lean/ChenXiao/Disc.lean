import ChenXiao.Maximum

/-!
# Two uses of the disc test

Properness and the lifting of discs imply descent of a psh pullback.
The local maximum principle follows from the strict mean inequality on
a nonempty open arc and local accessibility by chains of analytic discs.
The arguments include extended values.
-/

namespace ChenXiao.Analysis

open Radius (Scalar)
open Value (fin bot)
variable {R X Y T : Type} [Scalar R]
    {D : Domain X T R} {E : Domain Y T R} {π : X → Y}

/-- A proper surjection is a quotient map. We work in a relatively
compact neighborhood to avoid assuming a closed-map theorem. -/
theorem quotientOpen (s : Modification.Space X) (t : Modification.Space Y)
    (top : Topology t) (p : Modification.ProperOnto s t π)
    (U : Y → Prop) (o : s.opened (fun x => U (π x)))
    (inter : ∀ {V W}, t.opened V → t.opened W → t.opened (fun y => V y ∧ W y)) :
    t.opened U := by
  apply top.localOpen
  intro y hy
  obtain ⟨V, K, hv, hk, inc, sub⟩ := t.thicken (t.pointCompact y)
  let B := fun x => K (π x) ∧ ¬ U (π x)
  have hB : s.compact B := s.diffOpen (p.precompact hk) o
  have opened := t.complementOpen (p.imageCompact hB)
  refine ⟨_, inter hv opened, ⟨inc y rfl, ?_⟩, ?_⟩
  · rintro ⟨x, hx, e⟩
    exact hx.2 (e.symm ▸ hy)
  · rintro z ⟨hz, good⟩
    obtain ⟨x, ex⟩ := p.surj z
    apply Classical.byContradiction
    intro bad
    exact good ⟨x, ⟨ex.symm ▸ sub z hz, ex.symm ▸ bad⟩, ex⟩

/-- Test discs are encoded by their centers and boundary traces. -/
def Lifts (D : Domain X T R) (E : Domain Y T R) (π : X → Y) : Prop :=
  ∀ y γ, E.disc y γ → ∃ x δ, D.disc x δ ∧ π x = y ∧ π ∘ δ = γ

theorem descendPsh (top : Topology E.space) (p : Modification.ProperOnto D.space E.space π)
    (m : Map D E π) (l : Lifts D E π) (v : Y → Value R) :
    Psh D (v ∘ π) ↔ Psh E v := by
  refine ⟨fun h => ⟨?_, ?_⟩, pull m⟩
  · intro c
    exact quotientOpen _ _ top p (fun y => v y < fin c) (h.1 c) E.inter
  · intro y γ hy
    obtain ⟨x, δ, hd, rfl, rfl⟩ := l y γ hy
    rw [← m.same]
    exact h.2 x δ hd

/-- A boundary mean with full support. On the circle, the second field
is strict because the integral of a positive constant over an open
nonempty arc is positive. Only upper semicontinuous traces are tested. -/
structure Support (D : Domain X T R) where
  opened : (T → Prop) → Prop
  strict : ∀ (g : T → Value R) (b : R),
    (∀ c : R, opened (fun t => g t < fin c)) → (∀ t, g t ≤ fin b) →
    (∃ t, g t < fin b) → D.mean g < fin b
  boundary : ∀ x γ, D.disc x γ → ∀ U, D.space.opened U → opened (U ∘ γ)

/-- Each step joins the center to a boundary point of a disc in K.
Only the trace of a step is needed in the submean inequality. -/
inductive Reach (D : Domain X T R) (K : X → Prop) (x : X) : X → Prop
  | start : Reach D K x x
  | step {y : X} {γ : T → X} (previous : Reach D K x y)
      (disc : D.disc y γ) (inside : ∀ t, K (γ t)) (t : T) : Reach D K x (γ t)

def Accessible (D : Domain X T R) (K : X → Prop) : Prop :=
  ∀ x, K x → ∃ U, D.space.opened U ∧ U x ∧ ∀ y, K y → U y → Reach D K x y

variable {K : X → Prop} {x y : X} {f : X → Value R}

theorem Support.propagate (s : Support D) (hf : Psh D f)
    (h : ∀ z, K z → f z ≤ f x) (r : Reach D K x y) : f y = f x := by
  induction r with
  | start => rfl
  | @step z γ prev hd inside t ih =>
    rcases Value.eq_or_lt (h _ (inside t)) with eq | lt
    · exact eq
    cases e : f x with
    | bot =>
      rw [e] at lt
      cases v : f (γ t) <;> rw [v] at lt <;> exact False.elim lt
    | fin b =>
      have high : fin b ≤ D.mean (f ∘ γ) := (ih.trans e) ▸ hf.2 z γ hd
      have low : D.mean (f ∘ γ) < fin b := s.strict (f ∘ γ) b
        (fun c => s.boundary z γ hd _ (hf.1 c)) (fun a => e ▸ h _ (inside a))
        ⟨t, e ▸ lt⟩
      exact False.elim ((Value.lt_iff _ _).mp low high)

theorem Support.maximum (s : Support D) (a : Accessible D K) : MaxPrinciple D K := by
  intro f hf x hx h
  obtain ⟨U, o, u, access⟩ := a x hx
  exact ⟨U, o, u, fun y hy v => s.propagate hf h (access y hy v)⟩

/-- Data on a proper resolution before any descent or maximum theorem. -/
structure DiscResolution (D : Domain X T R) (E : Domain Y T R)
    (sx : (X → Value R) → Prop) (sy : (Y → Value R) → Prop) where
  map : X → Y
  source : Topology D.space
  target : Topology E.space
  proper : Modification.ProperOnto D.space E.space map
  hol : Map D E map
  lift : Lifts D E map
  smoothPull : ∀ v, sy v → sx (v ∘ map)
  support : Support D
  connected : ∀ y, Modification.ConnectedOn D.space (fun x => map x = y)
  access : ∀ y, Accessible D (fun x => map x = y)

variable {sx : (X → Value R) → Prop} {sy : (Y → Value R) → Prop}

def DiscResolution.resolution (p : DiscResolution D E sx sy) : Resolution D E sx sy where
  map := p.map
  topo := p.source
  proper := p.proper
  hol := p.hol
  smoothPull := p.smoothPull
  connected := p.connected
  localMax := fun y => p.support.maximum (p.access y)
  normal := fun v => (descendPsh p.target p.proper p.hol p.lift v).mp

/-- The (i) ↔ (ii) part of Theorem 1.3, for a specified resolution.
It does not require the regularization or current-theoretic inputs. -/
theorem DiscResolution.equivalence (p : DiscResolution D E sx sy) : Has E ↔ Has D := by
  exact (surface_has sy).symm.trans
    ((Surface.descent_iff p.resolution.projection p.resolution.descent).trans (surface_has sx))

end ChenXiao.Analysis
