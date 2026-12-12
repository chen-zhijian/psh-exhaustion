import ChenXiao.Radius
import ChenXiao.Modification
import ChenXiao.Surface

/-!
# Exhaustions, truncation and compact factors

A point with value ⊥ belongs to every finite strict sublevel. All disc
inequalities below use the same boundary parameter type. A disc consists of
its centre and boundary trace, with membership in the chosen test family.
This file does not assert the disc characterization on complex spaces.
-/

namespace ChenXiao.Analysis

open Radius (Scalar)
variable {R X Y T : Type} [Scalar R]

inductive Value (R : Type) where
  | bot
  | fin (r : R)

namespace Value

instance : LE (Value R) where
  le a b := match a, b with
    | bot, _ => True
    | fin _, bot => False
    | fin a, fin b => a ≤ b

instance : LT (Value R) where
  lt a b := match a, b with
    | _, bot => False
    | bot, fin _ => True
    | fin a, fin b => a < b

theorem refl (a : Value R) : a ≤ a := by
  cases a with
  | bot => exact True.intro
  | fin x => exact Scalar.refl x

theorem trans {a b c : Value R} (ab : a ≤ b) (bc : b ≤ c) : a ≤ c := by
  cases a with
  | bot => exact True.intro
  | fin x =>
    cases b with
    | bot => exact False.elim ab
    | fin y =>
      cases c with
      | bot => exact False.elim bc
      | fin z => exact Scalar.trans (x := x) (y := y) (z := z) ab bc

theorem le_lt {a b : Value R} {r : R} (ab : a ≤ b) (br : b < fin r) :
    a < fin r := by
  cases a with
  | bot => exact True.intro
  | fin x =>
    cases b with
    | bot => exact False.elim ab
    | fin y =>
      show x < r
      exact Scalar.ltNotLe.mpr (fun h => Scalar.ltNotLe.mp (show y < r from br)
        (Scalar.trans h (show x ≤ y from ab)))

noncomputable def join (a b : Value R) : Value R := by
  classical
  exact if a ≤ b then b else a

theorem le_join (a b : Value R) : a ≤ join a b ∧ b ≤ join a b := by
  classical
  unfold join
  split
  · rename_i h
    exact ⟨h, refl _⟩
  · rename_i h
    refine ⟨refl _, ?_⟩
    cases a with
    | bot => exact False.elim (h True.intro)
    | fin x =>
      cases b with
      | bot => exact True.intro
      | fin y => exact Scalar.weak ((Scalar.ltNotLe (x := y) (y := x)).mpr h)

theorem join_iff (a b : Value R) (r : R) :
    join a b < fin r ↔ a < fin r ∧ b < fin r := by
  constructor
  · intro h
    exact ⟨le_lt (le_join a b).1 h, le_lt (le_join a b).2 h⟩
  · rintro ⟨h, k⟩
    unfold join
    split
    · exact k
    · exact h

theorem join_le {a b c : Value R} (h : a ≤ c) (k : b ≤ c) : join a b ≤ c := by
  unfold join
  split
  · exact k
  · exact h

theorem finite_join (a : Value R) (b : R) : ∃ r, join a (fin b) = fin r := by
  cases he : join a (fin b) with
  | bot =>
    have hb := (le_join a (fin b)).2
    rw [he] at hb
    exact False.elim hb
  | fin r => exact ⟨r, rfl⟩

end Value

open Value

def Upper (s : Modification.Space X) (f : X → Value R) : Prop :=
  ∀ c : R, s.opened (fun x => f x < fin c)

def Exhausts (s : Modification.Space X) (f : X → Value R) : Prop :=
  ∀ c : R, ∃ K : X → Prop, s.compact K ∧ ∀ x, f x < fin c → K x

structure Domain (X T R : Type) [Scalar R] where
  space : Modification.Space X
  full : space.opened (fun _ => True)
  empty : space.opened (fun _ => False)
  inter : ∀ {U V}, space.opened U → space.opened V → space.opened (fun x => U x ∧ V x)
  disc : X → (T → X) → Prop
  mean : (T → Value R) → Value R
  constMean : ∀ b, mean (fun _ => fin b) = fin b
  mono : ∀ (x : X) (γ : T → X), disc x γ → ∀ f g, Upper space f → Upper space g →
    (∀ z, f z ≤ g z) → mean (f ∘ γ) ≤ mean (g ∘ γ)

def Psh (D : Domain X T R) (f : X → Value R) : Prop :=
  Upper D.space f ∧ ∀ x γ, D.disc x γ → f x ≤ D.mean (f ∘ γ)

def Has (D : Domain X T R) : Prop := ∃ f, Psh D f ∧ Exhausts D.space f

variable {D : Domain X T R} {E : Domain Y T R} {f g : X → Value R}

theorem majorant (h : Exhausts D.space f) (k : ∀ x, f x ≤ g x) :
    Exhausts D.space g := by
  intro c
  obtain ⟨K, hc, hi⟩ := h c
  exact ⟨K, hc, fun x hx => hi x (le_lt (k x) hx)⟩

theorem const_psh (D : Domain X T R) (b : R) : Psh D (fun _ => fin b) := by
  constructor
  · intro c
    change D.space.opened (fun _ => b < c)
    by_cases h : b < c
    · simpa only [h] using D.full
    · simpa only [h] using D.empty
  · intro x γ _
    change fin b ≤ D.mean (fun _ => fin b)
    rw [D.constMean]
    exact Value.refl _

theorem max_psh (hf : Psh D f) (hg : Psh D g) :
    Psh D (fun x => join (f x) (g x)) := by
  have hu : Upper D.space (fun x => join (f x) (g x)) := by
    intro c
    have e : (fun x => join (f x) (g x) < fin c) =
        (fun x => f x < fin c ∧ g x < fin c) := funext fun _ => propext (join_iff _ _ _)
    rw [e]
    exact D.inter (hf.1 c) (hg.1 c)
  refine ⟨hu, ?_⟩
  intro x γ hd
  exact join_le
    (Value.trans (hf.2 x γ hd) (D.mono x γ hd f _ hf.1 hu (fun z => (le_join _ _).1)))
    (Value.trans (hg.2 x γ hd) (D.mono x γ hd g _ hg.1 hu (fun z => (le_join _ _).2)))

/-- The original psh exhaustion need not be finite or continuous. -/
theorem truncate (hf : Psh D f) (he : Exhausts D.space f) (b : R) :
    ∃ v : X → R, Psh D (fun x => fin (v x)) ∧ Exhausts D.space (fun x => fin (v x)) ∧
      (∀ x, b ≤ v x) ∧ (∀ c, b < c → ∀ x, v x < c ↔ f x < fin c) := by
  let v : X → R := fun x => Classical.choose (finite_join (f x) b)
  have eq : ∀ x, join (f x) (fin b) = fin (v x) := fun x =>
    Classical.choose_spec (finite_join (f x) b)
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · rw [← funext eq]
    exact max_psh hf (const_psh D b)
  · apply majorant (D := D) he
    intro x
    rw [← eq x]
    exact (le_join _ _).1
  · intro x
    have h := (le_join (f x) (fin b)).2
    rw [eq x] at h
    exact h
  · intro c h x
    change fin (v x) < fin c ↔ _
    rw [← eq x, join_iff]
    exact ⟨And.left, fun k => ⟨k, h⟩⟩

/-- A finite psh exhaustion bounded below is locally bounded in finite
coordinates. The unbounded-above order supplies a neighbourhood at x. -/
theorem local_bounds (up : ∀ r : R, ∃ t, r < t) (v : X → R)
    (hv : Psh D (fun x => fin (v x))) (b : R) (lo : ∀ x, b ≤ v x) (x : X) :
    ∃ (U : X → Prop) (c : R), D.space.opened U ∧ U x ∧ ∀ y, U y → b ≤ v y ∧ v y < c := by
  obtain ⟨c, hc⟩ := up (v x)
  exact ⟨fun y => v y < c, c, hv.1 c, hc, fun y hy => ⟨lo y, hy⟩⟩

/-- Strict relative compactness and compact closed sublevels are equivalent
for continuous finite functions. The forward direction uses only lsc. -/
theorem closed_iff (s : Modification.Space X) (v : X → R)
    (up : ∀ r : R, ∃ t, r < t) (lower : ∀ c, s.opened (fun x => c < v x)) :
    Exhausts s (fun x => fin (v x)) ↔ Modification.Exhausts s v := by
  constructor
  · intro h c
    obtain ⟨d, hd⟩ := up c
    obtain ⟨K, k, sub⟩ := h d
    have e : (fun x => v x ≤ c) = (fun x => K x ∧ ¬ c < v x) := by
      funext x
      exact propext ⟨fun hx => ⟨sub x (le_lt (a := fin (v x)) (b := fin c)
        (r := d) hx hd), Scalar.leNotLt.mp hx⟩, fun hx => Scalar.leNotLt.mpr hx.2⟩
    rw [e]
    exact s.diffOpen k (lower c)
  · intro h c
    exact ⟨_, h c, fun _ hx => Scalar.weak hx⟩

/-- A disc-preserving map with compatible boundary means. -/
structure Map (D : Domain X T R) (E : Domain Y T R) (π : X → Y) : Prop where
  cont : ∀ U, E.space.opened U → D.space.opened (fun x => U (π x))
  discs : ∀ x γ, D.disc x γ → E.disc (π x) (π ∘ γ)
  same : D.mean = E.mean

def Proper (D : Domain X T R) (E : Domain Y T R) (π : X → Y) : Prop :=
  ∀ K, E.space.compact K → D.space.compact (fun x => K (π x))

variable {π : X → Y} {v : Y → Value R}

theorem pull (m : Map D E π) (h : Psh E v) : Psh D (v ∘ π) := by
  refine ⟨fun c => m.cont _ (h.1 c), ?_⟩
  intro x γ hd
  rw [m.same]
  exact h.2 _ _ (m.discs x γ hd)

theorem pull_exhaustion (m : Proper D E π) (h : Exhausts E.space v) :
    Exhausts D.space (v ∘ π) := by
  intro c
  obtain ⟨K, k, sub⟩ := h c
  exact ⟨_, m _ k, fun x hx => sub _ hx⟩

/-- On a closed holomorphic retract, the restriction of any psh exhaustion
is an exhaustion. The projection must also be proper for the converse. -/
theorem retract (p : X → Y) (i : Y → X) (hp : Map D E p) (hi : Map E D i)
    (pp : Proper D E p) (pi : Proper E D i) :
    Has D ↔ Has E := by
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨_, pull hi hu, pull_exhaustion pi he⟩
  · rintro ⟨u, hu, he⟩
    exact ⟨_, pull hp hu, pull_exhaustion pp he⟩

def surface (D : Domain X T R) (smooth : (X → Value R) → Prop) :
    Surface.Space X (Value R) := ⟨D.space.compact, Psh D, smooth⟩

theorem surface_exhausts (smooth : (X → Value R) → Prop) :
    (surface D smooth).Exhausts f ↔ Exhausts D.space f := by
  constructor
  · exact fun h c => h (fin c)
  · intro h c
    cases c with
    | bot =>
      refine ⟨_, D.space.emptyCompact, ?_⟩
      intro x hx
      cases h : f x <;> rw [h] at hx <;> exact hx
    | fin r => exact h r

theorem surface_has (smooth : (X → Value R) → Prop) :
    (surface D smooth).HasPsh ↔ Has D := by
  constructor
  · rintro ⟨u, hp, he⟩
    exact ⟨u, hp, (surface_exhausts smooth).mp he⟩
  · rintro ⟨u, hp, he⟩
    exact ⟨u, hp, (surface_exhausts smooth).mpr he⟩

end ChenXiao.Analysis
