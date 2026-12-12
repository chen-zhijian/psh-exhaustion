import ChenXiao.Exhaustion

/-!
# A compact maximum argument common to the two descent theorems

The threshold cover uses values actually attained by the function. In
particular there is no use of continuity, an infimum or an integral at
points where the exhaustion takes the value minus infinity.
-/

namespace ChenXiao.Analysis

open Radius (Scalar)
open Value (bot fin)
variable {R X T Y : Type} [Scalar R]

structure Topology (s : Modification.Space X) : Prop where
  localOpen : ∀ U : X → Prop,
    (∀ x, U x → ∃ V, s.opened V ∧ V x ∧ ∀ y, V y → U y) → s.opened U
  finite : ∀ K, s.compact K → ∀ W : X → X → Prop,
    (∀ x, K x → s.opened (W x)) → (∀ y, K y → ∃ x, K x ∧ W x y) →
    ∃ l : List X, ∀ y, K y → ∃ x, x ∈ l ∧ K x ∧ W x y

theorem Value.lt_iff (a b : Value R) : a < b ↔ ¬ b ≤ a := by
  cases a <;> cases b
  · exact iff_of_false (fun h => h) (fun h => h True.intro)
  · exact ⟨fun _ h => h, fun _ => True.intro⟩
  · exact iff_of_false (fun h => h) (fun h => h True.intro)
  · exact Scalar.ltNotLe

theorem Value.weak {a b : Value R} (h : a < b) : a ≤ b := by
  cases b with
  | bot => cases a <;> exact False.elim h
  | fin y =>
    cases a with
    | bot => exact True.intro
    | fin x => exact Scalar.weak (show x < y from h)

theorem Value.eq_or_lt {a b : Value R} (h : a ≤ b) : a = b ∨ a < b := by
  cases a with
  | bot =>
    cases b with
    | bot => exact Or.inl rfl
    | fin _ => exact Or.inr True.intro
  | fin x =>
    cases b with
    | bot => exact False.elim h
    | fin y =>
      rcases Scalar.casesLe (show x ≤ y from h) with lt | eq
      · exact Or.inr lt
      · exact Or.inl (congrArg fin eq)

theorem finiteMax (K : X → Prop) (f : X → Value R) (a : X) (ha : K a) (l : List X) :
    ∃ x, K x ∧ ∀ y, y ∈ l → K y → f y ≤ f x := by
  induction l with
  | nil => exact ⟨a, ha, fun _ h => nomatch h⟩
  | cons y l ih =>
    obtain ⟨x, hx, max⟩ := ih
    by_cases h : K y ∧ ¬ f y ≤ f x
    · have hxy : f x ≤ f y := Value.weak ((Value.lt_iff _ _).mpr h.2)
      refine ⟨y, h.1, ?_⟩
      intro z hz hK
      rcases List.mem_cons.mp hz with rfl | mem
      · exact Value.refl _
      · exact Value.trans (max z mem hK) hxy
    · refine ⟨x, hx, ?_⟩
      intro z hz hK
      rcases List.mem_cons.mp hz with rfl | mem
      · exact Classical.byContradiction fun hn => h ⟨hK, hn⟩
      · exact max z mem hK

variable {D : Domain X T R} {f : X → Value R} {K : X → Prop}

theorem openBelow (h : Upper D.space f) (v : Value R) :
    D.space.opened (fun x => f x < v) := by
  cases v with
  | fin r => exact h r
  | bot =>
    apply Radius.transportOpen D.empty
    intro x
    cases f x <;> exact Iff.rfl

theorem compactMax (t : Topology D.space) (k : D.space.compact K)
    (a : X) (ha : K a) (hf : Upper D.space f) :
    ∃ x, K x ∧ ∀ y, K y → f y ≤ f x := by
  apply Classical.byContradiction
  intro h
  have improves : ∀ y, K y → ∃ x, K x ∧ f y < f x := by
    intro y hy
    apply Classical.byContradiction
    intro hn
    apply h
    refine ⟨y, hy, ?_⟩
    intro x hx
    exact Classical.byContradiction fun gt => hn ⟨x, hx, (Value.lt_iff _ _).mpr gt⟩
  obtain ⟨l, cover⟩ := t.finite K k (fun x y => f y < f x)
    (fun x _ => openBelow (D := D) hf (f x)) improves
  obtain ⟨m, hm, maximal⟩ := finiteMax K f a ha l
  obtain ⟨x, hl, hx, gt⟩ := cover m hm
  exact (Value.lt_iff _ _).mp gt (maximal x hl hx)

/-- Local form of the maximum principle along an analytic set. -/
def MaxPrinciple (D : Domain X T R) (K : X → Prop) : Prop :=
  ∀ f, Psh D f → ∀ x, K x → (∀ y, K y → f y ≤ f x) →
    ∃ U, D.space.opened U ∧ U x ∧ ∀ y, K y → U y → f y = f x

theorem constant_compact (t : Topology D.space) (k : D.space.compact K)
    (conn : Modification.ConnectedOn D.space K) (mp : MaxPrinciple D K)
    (hf : Psh D f) (x y : X) (hx : K x) (hy : K y) : f x = f y := by
  obtain ⟨m, hm, hmax⟩ := compactMax (D := D) t k x hx hf.1
  let U : X → Prop := fun z => ∃ V, D.space.opened V ∧ V z ∧ ∀ w, K w → V w → f w = f m
  let W : X → Prop := fun z => f z < f m
  have o : D.space.opened U := by
    apply t.localOpen
    rintro z ⟨V, ho, hz, he⟩
    exact ⟨V, ho, hz, fun _ hw => ⟨V, ho, hw, he⟩⟩
  have cover : ∀ z, K z → U z ∨ W z := by
    intro z hz
    rcases Value.eq_or_lt (hmax z hz) with e | lt
    · left
      have maxz : ∀ w, K w → f w ≤ f z := fun w hw => e.symm ▸ hmax w hw
      obtain ⟨V, ho, hV, const⟩ := mp f hf z hz maxz
      exact ⟨V, ho, hV, fun w hw hv => (const w hw hv).trans e⟩
    · exact Or.inr lt
  have disjoint : ∀ z, K z → U z → W z → False := by
    rintro z hz ⟨V, _, hv, h⟩ gt
    apply (Value.lt_iff _ _).mp gt
    rw [h z hz hv]
    exact Value.refl _
  have incl (z : X) (hz : K z) : f z = f m := by
    rcases Value.eq_or_lt (hmax z hz) with e | lt
    · exact e
    · exact False.elim (conn U W o (openBelow (D := D) hf.1 (f m)) cover disjoint
        m z hm hz (mp f hf m hm hmax) lt)
  exact (incl x hx).trans (incl y hy).symm

/-- Only the analytic descent of a pullback remains in the descent
predicate once the fibers have the local maximum property. -/
structure Resolution (D : Domain X T R) (E : Domain Y T R)
    (smoothD : (X → Value R) → Prop) (smoothE : (Y → Value R) → Prop) where
  map : X → Y
  topo : Topology D.space
  proper : Modification.ProperOnto D.space E.space map
  hol : Map D E map
  smoothPull : ∀ v, smoothE v → smoothD (v ∘ map)
  connected : ∀ y, Modification.ConnectedOn D.space (fun x => map x = y)
  localMax : ∀ y, MaxPrinciple D (fun x => map x = y)
  normal : ∀ w, Psh D (w ∘ map) → Psh E w

namespace Resolution
variable {E : Domain Y T R} {sx : (X → Value R) → Prop} {sy : (Y → Value R) → Prop}

def projection (p : Resolution D E sx sy) :
    Surface.Projection (surface D sx) (surface E sy) where
  map := p.map
  onto := p.proper.surj
  proper := fun _ h => p.proper.precompact h
  imageCompact := fun _ h => p.proper.imageCompact h
  pullPsh := fun _ h => pull p.hol h
  pullSmooth := p.smoothPull

theorem descent (p : Resolution D E sx sy) : Surface.Descent p.projection := by
  refine ⟨?_, p.normal⟩
  intro u hu x z e
  exact constant_compact p.topo (p.proper.precompact (E.space.pointCompact (p.map z)))
    (p.connected (p.map z)) (p.localMax (p.map z)) hu x z e rfl

end Resolution
end ChenXiao.Analysis

