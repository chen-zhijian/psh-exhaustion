import Std

/-!
# Chen–Xiao, §6. Holomorphic convexity over a Stein target

This file proves conditional reductions. The geometry used by the proofs is
recorded in the input structures. In particular, none of the declarations
here constructs a category of complex spaces or proves the analytic theorems
listed in Stein.md. The quotient, set calculations, chain arguments and
reductions below are independent of a choice of analytic implementation.
-/

namespace ChenXiao.Stein

abbrev Region (X : Type) := X → Prop

variable {X S Z : Type} {F : X → S}

def Inside (U V : Region X) := ∀ x, U x → V x
def Image (f : X → S) (U : Region X) : Region S := fun s => ∃ x, U x ∧ f x = s
def Fiber (f : X → S) (s : S) : Region X := fun x => f x = s
def Full (X : Type) : Region X := fun _ => True

theorem region_eq {U V : Region X} (h : Inside U V) (k : Inside V U) : U = V :=
  funext fun x => propext ⟨h x, k x⟩

/-- A finite chain of steps, each contained in one member of a family. -/
inductive Chain (P : Region X → Prop) : X → X → Prop
  | here (x : X) : Chain P x x
  | step {x y z : X} (tail : Chain P x y) (C : Region X) (hc : P C)
      (hy : C y) (hz : C z) : Chain P x z

theorem constantOnChain {P : Region X → Prop} {u : X → Z}
    (h : ∀ C, P C → ∀ x y, C x → C y → u x = u y)
    {x y} (c : Chain P x y) : u x = u y := by
  induction c with
  | here => rfl
  | step _ C hc hy hz ih => exact ih.trans (h C hc _ _ hy hz)

theorem Chain.trans {P : Region X → Prop} {x y z : X}
    (a : Chain P x y) (b : Chain P y z) : Chain P x z := by
  induction b with
  | here => exact a
  | step _ C hc hy hz ih => exact .step ih C hc hy hz

theorem Chain.symm {P : Region X → Prop} {x y : X}
    (a : Chain P x y) : Chain P y x := by
  induction a with
  | here => exact .here _
  | step _ C hc hy hz ih => exact Chain.trans (.step (.here _) C hc hz hy) ih

/-- Scalar operations used after truncating the original exhaustion at zero.
The analytic interpretation is real arithmetic, with positive cofinal levels. -/
structure Setting (F : X → S) where
  R : Type
  lt : R → R → Prop
  le : R → R → Prop
  level : Nat → R
  sup : R → R → R
  barrier : R → R → R
  rho : X → R
  compact : Region X → Prop
  closed : Region X → Prop
  isOpen : Region X → Prop
  cl : Region X → Region X
  stein : Region X → Prop
  hc : Region X → Prop
  compactS : Region S → Prop
  openS : Region S → Prop
  clS : Region S → Region S
  steinS : Region S → Prop
  comp : S → Region X → Prop
  cpsh : Region X → (X → R) → Prop
  cpshS : Region S → (S → R) → Prop

variable {D : Setting F}

def stage (D : Setting F) (n : Nat) : Region X :=
  fun x => D.lt (D.rho x) (D.level n)

def Dichotomy (D : Setting F) :=
  ∀ s C, D.comp s C → D.compact C ∨ D.stein C

def CompactPart (D : Setting F) (s : S) (C : Region X) :=
  D.comp s C ∧ D.compact C

def OnCompact (D : Setting F) (s : S) (x : X) :=
  ∃ C, CompactPart D s C ∧ C x

def Block (D : Setting F) (s : S) (x : X) : Region X :=
  fun y => Chain (CompactPart D s) x y

def Covered (P : Region X → Prop) (U : Region X) :=
  ∀ x, U x → ∃ C, P C ∧ C x ∧ Inside C U

/-- Every subfamily of the compact irreducible components is locally
finite, so its union is closed. -/
def ClosedUnions (D : Setting F) :=
  ∀ s U, Covered (CompactPart D s) U → D.closed U

theorem blockCovered {s : S} {x : X} (hx : OnCompact D s x) :
    Covered (CompactPart D s) (Block D s x) := by
  intro y hy
  have hh : OnCompact D s y := by
    cases hy with
    | here => exact hx
    | step _ C hc _ hz => exact ⟨C, hc, hz⟩
  obtain ⟨C, hc, cy⟩ := hh
  exact ⟨C, hc, cy, fun _ cz => Chain.step hy C hc cy cz⟩

theorem closedBlockOfUnions (cl : ClosedUnions D) (s : S) (x : X)
    (hx : OnCompact D s x) : D.closed (Block D s x) :=
  cl s _ (blockCovered hx)

def CompactBlocks (D : Setting F) (s : S) :=
  ∀ x, OnCompact D s x → D.compact (Block D s x)

def RelativeHC (D : Setting F) (U : Region X) :=
  ∀ s, ∃ B, D.openS B ∧ B s ∧ D.hc (fun x => U x ∧ B (F x))

structure Exhaustion (D : Setting F) : Prop where
  cofinal : ∀ t, ∃ n, D.lt t (D.level n)
  increasing : ∀ n m, n ≤ m → Inside (stage D n) (stage D m)
  enclosure : ∀ n, ∃ K, D.compact K ∧ Inside (stage D n) K
  closedSubset : ∀ A K, D.closed A → D.compact K → Inside A K → D.compact A
  closedBlock : ∀ s x, OnCompact D s x → D.closed (Block D s x)
  maximum : ∀ s C, CompactPart D s C → ∀ x y, C x → C y → D.rho x = D.rho y
  sublevel : ∀ U, D.hc U → ∀ n, D.hc (fun x => U x ∧ stage D n x)

theorem compactBlocks (e : Exhaustion D) (s : S) : CompactBlocks D s := by
  intro x hx
  obtain ⟨n, hn⟩ := e.cofinal (D.rho x)
  obtain ⟨K, hk, hK⟩ := e.enclosure n
  apply e.closedSubset _ _ (e.closedBlock s x hx) hk
  intro y hy
  apply hK y
  unfold stage
  rw [← constantOnChain (e.maximum s) hy]
  exact hn

/-! ## Lemma 6.2. The equivalence relation of the direct limit -/

/-- Each relation is the fiber relation of a relative reduction on a stage.
No global relation, global reduction or Stein conclusion is supplied here. -/
structure Tower (D : Setting F) where
  rel : Nat → X → X → Prop
  domain : ∀ n x y, rel n x y → stage D n x
  refl : ∀ n x, stage D n x → rel n x x
  symm : ∀ n x y, rel n x y → rel n y x
  trans : ∀ n x y z, rel n x y → rel n y z → rel n x z
  sameValue : ∀ n x y, rel n x y → D.rho x = D.rho y
  sameTarget : ∀ n x y, rel n x y → F x = F y
  /-- Holomorphic scalar tests on a fiber of F, extended arbitrarily
  outside that fiber. The functions separating reduction points can be
  obtained by pulling back functions on the corresponding Stein fiber. -/
  Scalar : Type
  hol : Region X → (X → Scalar) → Prop
  connAnalytic : Region X → Prop
  fiberGeometry : ∀ m x, stage D m x → D.compact (rel m x) ∧ connAnalytic (rel m x)
  maximum : ∀ U C, D.compact C → connAnalytic C → Inside C U →
    ∀ f, hol U f → ∀ x y, C x → C y → f x = f y
  separation : ∀ n x y, stage D n x → stage D n y → F x = F y →
    (∀ f, hol (fun z => stage D n z ∧ F z = F x) f → f x = f y) → rel n x y

namespace Tower

variable (T : Tower D)

theorem saturated (n m : Nat) (x y : X) (h : T.rel m x y)
    (hx : stage D n x) : stage D n y := by
  unfold stage
  rw [← T.sameValue m x y h]
  exact hx

/-- Every reduction fiber lying in a second stage is contracted by
that stage's reduction. This gives pointwise compatibility directly. -/
theorem collapse {m n : Nat} {x y : X} (h : T.rel m x y) (hx : stage D n x) :
    T.rel n x y := by
  have hm := T.domain m x y h
  obtain ⟨hk, ha⟩ := T.fiberGeometry m x hm
  have hi : Inside (T.rel m x) (fun z => stage D n z ∧ F z = F x) :=
    fun z hz => ⟨T.saturated n m x z hz hx, (T.sameTarget m x z hz).symm⟩
  apply T.separation n x y hx (T.saturated n m x y h hx) (T.sameTarget m x y h)
  intro f hf
  exact T.maximum _ _ hk ha hi f hf x y (T.refl m x hm) h

theorem compatibility {m n : Nat} {x y : X} (hn : stage D n x) (hm : stage D m x) :
    T.rel n x y ↔ T.rel m x y :=
  ⟨fun h => T.collapse h hm, fun h => T.collapse h hn⟩

theorem extendRel (e : Exhaustion D) {n m : Nat} (hn : n ≤ m) {x y} (h : T.rel n x y) :
    T.rel m x y :=
  T.collapse h (e.increasing n m hn x (T.domain n x y h))

def equiv (e : Exhaustion D) : Setoid X where
  r x y := ∃ n, T.rel n x y
  iseqv := {
    refl := by
      intro x
      obtain ⟨n, hn⟩ := e.cofinal (D.rho x)
      exact ⟨n, T.refl n x hn⟩
    symm := by
      intro x y h
      obtain ⟨n, hn⟩ := h
      exact ⟨n, T.symm n x y hn⟩
    trans := by
      intro x y z h k
      obtain ⟨n, hn⟩ := h
      obtain ⟨m, hm⟩ := k
      cases Nat.le_total n m with
      | inl hnm => exact ⟨m, T.trans m x y z (T.extendRel e hnm hn) hm⟩
      | inr hmn => exact ⟨n, T.trans n x y z hn (T.extendRel e hmn hm)⟩
  }

variable (e : Exhaustion D)

abbrev Base := Quotient (T.equiv e)
def q (x : X) : T.Base e := Quotient.mk (T.equiv e) x
def g : T.Base e → S := Quotient.lift F (by
  intro x y h
  obtain ⟨n, hn⟩ := h
  exact T.sameTarget n x y hn)
def descended : T.Base e → D.R := Quotient.lift D.rho (by
  intro x y h
  obtain ⟨n, hn⟩ := h
  exact T.sameValue n x y hn)

theorem factor (x : X) : T.g e (T.q e x) = F x := rfl
theorem pullback (x : X) : T.descended e (T.q e x) = D.rho x := rfl
theorem onto (y : T.Base e) : ∃ x, T.q e x = y := by
  exact Quotient.inductionOn y fun x => ⟨x, rfl⟩

theorem sameStage {n : Nat} {x y} (hx : stage D n x) :
    T.q e x = T.q e y ↔ T.rel n x y := by
  constructor
  · intro he
    have h : ∃ m, T.rel m x y := Quotient.exact he
    obtain ⟨m, hm⟩ := h
    exact T.collapse hm hx
  · intro h
    apply Quotient.sound
    exact ⟨n, h⟩

def patch (n : Nat) : Region (T.Base e) := Image (T.q e) (stage D n)

theorem patchEq (n : Nat) (y : T.Base e) :
    T.patch e n y ↔ D.lt (T.descended e y) (D.level n) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · obtain ⟨x, rfl⟩ := T.onto e y
    exact fun h => ⟨x, h, rfl⟩

theorem preimagePatch (n : Nat) (x : X) :
    T.patch e n (T.q e x) ↔ stage D n x := T.patchEq e n _

def slice (s : S) (n : Nat) : Region (T.Base e) :=
  fun y => T.patch e n y ∧ T.g e y = s

theorem sliceMono (s : S) (n m : Nat) (h : n ≤ m) :
    Inside (T.slice e s n) (T.slice e s m) := by
  rintro y ⟨⟨x, hx, he⟩, hg⟩
  exact ⟨⟨x, e.increasing n m h x hx, he⟩, hg⟩

theorem sliceUnion (s : S) (y : T.Base e) :
    (∃ n, T.slice e s n y) ↔ T.g e y = s := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · intro h
    obtain ⟨n, hn⟩ := e.cofinal (T.descended e y)
    exact ⟨n, (T.patchEq e n y).mpr hn, h⟩

end Tower

def ProperTo (kX : Region X → Prop) (kS : Region S → Prop) (f : X → S) :=
  ∀ K, kS K → kX (fun x => K (f x))

def Exhausts (D : Setting F) (k : Region Z → Prop) (v : Z → D.R) :=
  ∀ n, ∃ K, k K ∧ Inside (fun z => D.lt (v z) (D.level n)) K

/-- Use all upper bounds of the modulus on the set. This definition
also handles the empty set without a convention for its supremum. -/
def Hull (D : Setting F) (tests : (Z → D.R) → Prop) (K : Region Z) : Region Z :=
  fun z => ∀ f, tests f → ∀ b, (∀ t, K t → D.le (f t) b) → D.le (f z) b

theorem hullMap {φ : X → Z} {u : (X → D.R) → Prop} {v : (Z → D.R) → Prop}
    (pull : ∀ f, v f → u (fun x => f (φ x))) (K : Region X) :
    Inside (Hull D u K) (fun x => Hull D v (Image φ K) (φ x)) := by
  intro x hx f hf b hb
  exact hx _ (pull f hf) b (fun t ht => hb _ ⟨t, ht, rfl⟩)

theorem finiteBound (L : List Nat) : ∃ m, ∀ n, n ∈ L → n ≤ m := by
  induction L with
  | nil => exact ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons k L ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨max k m, ?_⟩
    intro n hn
    cases List.mem_cons.mp hn with
    | inl h => exact h.symm ▸ Nat.le_max_left k m
    | inr h => exact Nat.le_trans (hm n h) (Nat.le_max_right k m)

/-- Analytic structure on the set-theoretic direct limit. The two
Steinness results here are [24, Prop. 4.2] as applied to this setting.
The modulus tests are the absolute values of all global holomorphic
functions on the respective spaces. -/
structure Gluing (D : Setting F) (e : Exhaustion D) (T : Tower D) where
  compact : Region (T.Base e) → Prop
  stein : Region (T.Base e) → Prop
  isOpen : Region (T.Base e) → Prop
  relOpen : Region (T.Base e) → Region (T.Base e) → Prop
  psh : (T.Base e → D.R) → Prop
  finiteCover : ∀ K, compact K → ∀ U : Nat → Region (T.Base e),
    (∀ n, isOpen (U n)) → (∀ y, K y → ∃ n, U n y) →
    ∃ L : List Nat, ∀ y, K y → ∃ n, n ∈ L ∧ U n y
  stageOpen : ∀ n, D.isOpen (stage D n)
  quotientOpen : ∀ V, D.isOpen (fun x => V (T.q e x)) → isOpen V
  restrictOpen : ∀ U W, isOpen U → relOpen (fun y => U y ∧ W y) W
  properStage : ∀ n K, compact K → Inside K (T.patch e n) →
    D.compact (fun x => stage D n x ∧ K (T.q e x))
  continuousImage : ∀ K, D.compact K → compact (Image (T.q e) K)
  descent : ProperTo D.compact compact (T.q e) → ∀ v : T.Base e → D.R,
    (∀ x, v (T.q e x) = D.rho x) → psh v
  steinMorphism : ∀ n s, ∃ B : Region S, B s ∧
    stein (fun y => T.patch e n y ∧ B (T.g e y))
  steinLevel : ∀ U, stein U → ∀ s, stein (fun y => U y ∧ T.g e y = s)
  steinUnion : ∀ v, psh v → Exhausts D compact v → ∀ s (U : Nat → Region (T.Base e)),
    (∀ n, relOpen (U n) (Fiber (T.g e) s)) → (∀ n, stein (U n)) →
    (∀ n m, n ≤ m → Inside (U n) (U m)) →
    (∀ y, (∃ n, U n y) ↔ T.g e y = s) → stein (Fiber (T.g e) s)
  steinMap : ∀ v, psh v → Exhausts D compact v →
    (∀ s, stein (Fiber (T.g e) s)) → stein (Full (T.Base e))
  testsX : (X → D.R) → Prop
  testsY : (T.Base e → D.R) → Prop
  pullTest : ∀ f, testsY f → testsX (fun x => f (T.q e x))
  steinHull : stein (Full (T.Base e)) → ∀ K, compact K → compact (Hull D testsY K)
  hullCriterion : (∀ K, D.compact K → ∃ L, D.compact L ∧ Inside (Hull D testsX K) L) →
    D.hc (Full X)

namespace Gluing

variable {e : Exhaustion D} {T : Tower D} (G : Gluing D e T)

theorem openPatch (n : Nat) : G.isOpen (T.patch e n) := by
  apply G.quotientOpen
  have he : (fun x => T.patch e n (T.q e x)) = stage D n :=
    funext fun x => propext (T.preimagePatch e n x)
  rw [he]
  exact G.stageOpen n

theorem bounded (K : Region (T.Base e)) (hk : G.compact K) :
    ∃ n, Inside K (T.patch e n) := by
  have cover : ∀ y, K y → ∃ n, T.patch e n y := by
    intro y _
    obtain ⟨n, hn⟩ := e.cofinal (T.descended e y)
    exact ⟨n, (T.patchEq e n y).mpr hn⟩
  obtain ⟨L, hL⟩ := G.finiteCover K hk _ G.openPatch cover
  obtain ⟨m, hm⟩ := finiteBound L
  refine ⟨m, ?_⟩
  intro y hy
  obtain ⟨n, hn, x, hx, eq⟩ := hL y hy
  exact ⟨x, e.increasing n m (hm n hn) x hx, eq⟩

theorem openSlice (s : S) (n : Nat) : G.relOpen (T.slice e s n) (Fiber (T.g e) s) :=
  G.restrictOpen _ _ (G.openPatch n)

theorem steinSlice (s : S) (n : Nat) : G.stein (T.slice e s n) := by
  obtain ⟨B, hb, hs⟩ := G.steinMorphism n s
  have he : T.slice e s n = (fun y => (T.patch e n y ∧ B (T.g e y)) ∧ T.g e y = s) := by
    apply region_eq
    · intro y hy
      exact ⟨⟨hy.1, hy.2.symm ▸ hb⟩, hy.2⟩
    · exact fun _ hy => ⟨hy.1.1, hy.2⟩
  rw [he]
  exact G.steinLevel _ hs s

theorem properOverStein (hp : ProperTo D.compact G.compact (T.q e))
    (hs : G.stein (Full (T.Base e))) : D.hc (Full X) := by
  apply G.hullCriterion
  intro K hk
  have kimage := G.continuousImage K hk
  exact ⟨_, hp _ (G.steinHull hs _ kimage), hullMap G.pullTest K⟩

end Gluing

theorem properLimit {e : Exhaustion D} {T : Tower D} (G : Gluing D e T) :
    ProperTo D.compact G.compact (T.q e) := by
  intro K hK
  obtain ⟨n, hn⟩ := G.bounded K hK
  have h : (fun x => K (T.q e x)) = (fun x => stage D n x ∧ K (T.q e x)) :=
    region_eq (fun x hx => ⟨(T.preimagePatch e n x).mp (hn _ hx), hx⟩)
      (fun _ hx => hx.2)
  rw [h]
  exact G.properStage n K hK hn

theorem exhaustsLimit {e : Exhaustion D} {T : Tower D} (G : Gluing D e T) :
    Exhausts D G.compact (T.descended e) := by
  intro n
  obtain ⟨K, hk, hK⟩ := e.enclosure n
  refine ⟨Image (T.q e) K, G.continuousImage K hk, ?_⟩
  intro y hy
  obtain ⟨x, hx, he⟩ := (T.patchEq e n y).mpr hy
  exact ⟨x, hK x hx, he⟩

def Reductions (D : Setting F) (e : Exhaustion D) :=
  (∀ n, RelativeHC D (stage D n)) → ∃ T : Tower D, Nonempty (Gluing D e T)

theorem lemma62 (e : Exhaustion D) (r : Reductions D e)
    (h : ∀ n, RelativeHC D (stage D n)) : D.hc (Full X) := by
  obtain ⟨T, ⟨G⟩⟩ := r h
  have hp := properLimit G
  have he := exhaustsLimit G
  have hd := G.descent hp (T.descended e) (T.pullback e)
  apply G.properOverStein hp
  apply G.steinMap _ hd he
  intro s
  exact G.steinUnion _ hd he s (T.slice e s) (G.openSlice s) (G.steinSlice s)
    (T.sliceMono e s) (T.sliceUnion e s)

/-! ## Lemma 6.3. A compact wall, an auxiliary domain and its barrier -/

def Touched (D : Setting F) (s : S) (K : Region X) : Region X :=
  fun y => ∃ x, K x ∧ OnCompact D s x ∧ Block D s x y

def Rest (D : Setting F) (s : S) (K : Region X) : Region X :=
  fun y => OnCompact D s y ∧ ¬ Touched D s K y

theorem restClosed (cl : ClosedUnions D) (s : S) (K : Region X) :
    D.closed (Rest D s K) := by
  apply cl s
  rintro y ⟨⟨C, hc, cy⟩, nt⟩
  refine ⟨C, hc, cy, ?_⟩
  intro z cz
  refine ⟨⟨C, hc, cz⟩, ?_⟩
  rintro ⟨x, hx, hcx, hxz⟩
  exact nt ⟨x, hx, hcx, Chain.step hxz C hc cz cy⟩

def OverList (U : X → Region X) (L : List X) : Region X :=
  fun y => ∃ x, x ∈ L ∧ U x y

theorem compactOverList (empty : D.compact (fun _ => False))
    (join : ∀ A K, D.compact A → D.compact K → D.compact (fun x => A x ∨ K x))
    (U : X → Region X) (L : List X) (h : ∀ x, x ∈ L → D.compact (U x)) :
    D.compact (OverList U L) := by
  induction L with
  | nil =>
    have he : OverList U [] = (fun _ => False) := by
      funext y
      simp [OverList]
    rw [he]
    exact empty
  | cons x xs ih =>
    have he : OverList U (x :: xs) = (fun y => U x y ∨ OverList U xs y) := by
      apply region_eq
      · rintro y ⟨z, hz, hy⟩
        cases List.mem_cons.mp hz with
        | inl hzx => exact .inl (hzx ▸ hy)
        | inr hzs => exact .inr ⟨z, hzs, hy⟩
      · rintro y (hy | ⟨z, hz, hy⟩)
        · exact ⟨x, .head _, hy⟩
        · exact ⟨z, .tail _ hz, hy⟩
    rw [he]
    exact join _ _ (h x (.head _)) (ih fun z hz => h z (.tail _ hz))

def Wall (D : Setting F) (W : Region X) : Region X :=
  fun x => D.cl W x ∧ ¬ W x

def Tube (F : X → S) (B : Region S) (U : Region X) : Region X :=
  fun x => B (F x) ∧ U x

def Ambient (F : X → S) (B : Region S) (W N : Region X) : Region X :=
  fun x => B (F x) ∧ (W x ∨ N x)

def Weak (D : Setting F) (U : Region X) (u : X → D.R) (b : D.R) : Region X :=
  fun x => U x ∧ D.le (u x) b

def WeakS (D : Setting F) (B : Region S) (u : S → D.R) (b : D.R) : Region S :=
  fun s => B s ∧ D.le (u s) b

def Sub (D : Setting F) (V : Region X) (h : X → D.R) (b : D.R) : Region X :=
  fun x => V x ∧ D.lt (h x) b

noncomputable def capped (D : Setting F) (W : Region X) (a : D.R)
    (ψ : X → D.R) (x : X) : D.R := by
  classical
  exact if W x then a else D.sup a (ψ x)

def eta (D : Setting F) (h : X → D.R) (b : D.R) (σ : S → D.R) (x : X) :=
  D.sup (D.barrier b (h x)) (σ (F x))

def RelProper (D : Setting F) (B : Region S) (O : Region X) :=
  ∀ H, D.compactS H → Inside H B → D.compact (Tube F H (D.cl O))

def ContinuousExhaustion (D : Setting F) (O : Region X) :=
  ∃ v, D.cpsh O v ∧ ∀ n, D.compact (Weak D O v (D.level n))

def LocalConclusion (D : Setting F) (s : S) (K : Region X) :=
  ∃ B O, D.openS B ∧ B s ∧ D.steinS B ∧ D.isOpen O ∧ D.hc O ∧
    Inside O (fun x => B (F x)) ∧ Inside (Tube F B K) O ∧ RelProper D B O

/-- The order properties and one numerical identity used in the proof.
For b fixed use barrier b t = 1/(b-t); take c = b - 1/level n. -/
structure Arithmetic (D : Setting F) : Prop where
  higher : ∀ a, ∃ b, D.lt a b
  trans : ∀ a b c, D.lt a b → D.lt b c → D.lt a c
  leOfLt : ∀ a b, D.lt a b → D.le a b
  leLt : ∀ a b c, D.le a b → D.lt b c → D.lt a c
  eq : ∀ a b, D.le a b → (¬ D.lt a b) → a = b
  supLt : ∀ a b c, D.lt (D.sup a b) c ↔ D.lt a c ∧ D.lt b c
  supLe : ∀ a b c, D.le (D.sup a b) c ↔ D.le a c ∧ D.le b c
  supOfLt : ∀ a b, D.lt b a → D.sup a b = a
  cut : ∀ b n, ∃ c, D.lt c b ∧ ∀ t, D.lt t b →
    (D.le (D.barrier b t) (D.level n) ↔ D.le t c)

/-- Topological and analytic inputs for the local construction. -/
structure LocalRules (D : Setting F) : Prop where
  arith : Arithmetic D
  emptyCompact : D.compact (fun _ => False)
  closedUnions : ClosedUnions D
  /-- Select a point in each compact irreducible component meeting K.
  This uses local finiteness only for irreducible components. -/
  representatives : ∀ s K, D.compact K → ∃ L : List X,
    (∀ x, x ∈ L → K x ∧ OnCompact D s x) ∧
    ∀ C, CompactPart D s C → (∃ x, K x ∧ C x) → ∃ z, z ∈ L ∧ C z
  unionCompact : ∀ A K, D.compact A → D.compact K → D.compact (fun x => A x ∨ K x)
  separate : ∀ A E, D.compact A → D.closed E → (∀ x, A x → ¬ E x) →
    ∃ W, D.isOpen W ∧ D.compact (D.cl W) ∧ Inside A W ∧ (∀ x, D.cl W x → ¬ E x)
  componentsCover : ∀ s x, F x = s → ∃ C, D.comp s C ∧ C x
  /-- Steinness of the locally finite union and the Stein-neighborhood theorem. -/
  siu : ∀ s, (∀ C, D.comp s C → ¬ D.compact C → D.stein C) →
    ∃ N, D.isOpen N ∧ D.stein N ∧ ∀ C, D.comp s C → ¬ D.compact C → Inside C N
  /-- The target has a Stein neighborhood basis. -/
  avoidCompact : ∀ s H, D.compactS H → ¬ H s →
    ∃ B, D.openS B ∧ B s ∧ D.steinS B ∧ Inside B (D.clS B) ∧ ∀ y, H y → ¬ D.clS B y
  imageCompact : ∀ K, D.compact K → D.compactS (Image F K)
  cutClosed : ∀ U K, D.closed U → D.compact K → D.compact (fun x => U x ∧ K x)
  cutOpen : ∀ K U, D.compact K → D.isOpen U → D.compact (fun x => K x ∧ ¬ U x)
  preimageClosure : ∀ B, D.closed (fun x => D.clS B (F x))
  preimageCompact : ∀ H, D.compactS H → D.closed (fun x => H (F x))
  exhaustionX : ∀ N, D.isOpen N → D.stein N →
    ∃ ψ, D.cpsh N ψ ∧ ∀ b, D.compact (Weak D N ψ b)
  exhaustionS : ∀ B, D.openS B → D.steinS B →
    ∃ σ, D.cpshS B σ ∧ ∀ t, D.compactS (WeakS D B σ t)
  bounded : ∀ N ψ L, D.cpsh N ψ → D.compact L → Inside L N →
    ∃ a, ∀ x, L x → D.lt (ψ x) a
  openAmbient : ∀ B W N, D.openS B → D.isOpen W → D.isOpen N →
    D.isOpen (Ambient F B W N)
  outsideClosure : ∀ W, D.isOpen (fun x => ¬ D.cl W x)
  openIntersection : ∀ U V, D.isOpen U → D.isOpen V → D.isOpen (fun x => U x ∧ V x)
  /-- Locality for continuous plurisubharmonicity. -/
  localCpsh : ∀ V f, D.isOpen V →
    (∀ x, V x → ∃ U g, D.isOpen U ∧ U x ∧ D.cpsh U g ∧ ∀ y, U y → f y = g y) →
    D.cpsh V f
  constant : ∀ U a, D.isOpen U → D.cpsh U (fun _ => a)
  restrict : ∀ V U f, D.cpsh V f → D.isOpen U → Inside U V → D.cpsh U f
  maxCpsh : ∀ U f g, D.cpsh U f → D.cpsh U g → D.cpsh U (fun x => D.sup (f x) (g x))
  openSub : ∀ V h b, D.isOpen V → D.cpsh V h → D.isOpen (Sub D V h b)
  reciprocal : ∀ V h b, D.cpsh V h →
    D.cpsh (Sub D V h b) (fun x => D.barrier b (h x))
  pullbackCpsh : ∀ B σ U, D.cpshS B σ → D.isOpen U →
    Inside U (fun x => B (F x)) → D.cpsh U (fun x => σ (F x))
  toClosure : ∀ W, Inside W (D.cl W)
  compactClosed : ∀ K, D.compact K → D.closed K
  leastClosed : ∀ U Q, D.closed Q → Inside U Q → Inside (D.cl U) Q
  closureClosed : ∀ U, D.closed (D.cl U)
  contCut : ∀ V h K c, D.cpsh V h → D.compact K → Inside K V → D.compact (Weak D K h c)
  fiberStein : ∀ N, D.stein N → ∀ s, D.stein (Tube F (fun u => u = s) N)
  /-- The boundary theorem [25, Cor. 2.5], specialized to the present ambient tube. -/
  boundaryCriterion : ∀ B O N, D.openS B → D.steinS B → D.isOpen O →
    Inside O (fun x => B (F x)) → RelProper D B O → ContinuousExhaustion D O →
    D.isOpen N → (∀ s, B s → D.stein (Tube F (fun u => u = s) N)) →
    Inside (Tube F B (Wall D O)) N → D.hc O

theorem LocalRules.shrink (a : LocalRules D) (s : S) (W N : Region X)
    (ow : D.isOpen W) (kw : D.compact (D.cl W)) (onb : D.isOpen N)
    (edge : ∀ x, Wall D W x → F x = s → N x) :
    ∃ B, D.openS B ∧ B s ∧ D.steinS B ∧ Inside B (D.clS B) ∧
      Inside (Tube F (D.clS B) (Wall D W)) N := by
  classical
  let bad : Region X := fun x => Wall D W x ∧ ¬ N x
  have kb : D.compact bad := a.cutOpen _ N (a.cutOpen _ W kw ow) onb
  have ns : ¬ Image F bad s := by
    rintro ⟨x, ⟨hx, hn⟩, hs⟩
    exact hn (edge x hx hs)
  obtain ⟨B, ob, sb, bs, ib, dis⟩ := a.avoidCompact s _ (a.imageCompact bad kb) ns
  refine ⟨B, ob, sb, bs, ib, ?_⟩
  intro x hx
  exact Classical.byContradiction fun hn => dis _ ⟨x, ⟨hx.2, hn⟩, rfl⟩ hx.1

theorem LocalRules.wallCompact (a : LocalRules D) (W : Region X) (B : Region S)
    (ow : D.isOpen W) (kw : D.compact (D.cl W)) :
    D.compact (Tube F (D.clS B) (Wall D W)) :=
  a.cutClosed _ _ (a.preimageClosure B) (a.cutOpen _ _ kw ow)

theorem LocalRules.tubeCompact (a : LocalRules D) (H : Region S) (Q : Region X)
    (kh : D.compactS H) (kq : D.compact Q) : D.compact (Tube F H Q) :=
  a.cutClosed _ Q (a.preimageCompact H kh) kq

theorem LocalRules.compactHull (a : LocalRules D) (U Q : Region X)
    (kq : D.compact Q) (hi : Inside U Q) : Inside (D.cl U) Q :=
  a.leastClosed U Q (a.compactClosed Q kq) hi

theorem LocalRules.closedCut (a : LocalRules D) (Q U : Region X) (kq : D.compact Q)
    (hi : Inside (D.cl U) Q) (H : Region S) (kh : D.compactS H) :
    D.compact (Tube F H (D.cl U)) := by
  have he : D.cl U = (fun x => D.cl U x ∧ Q x) :=
    region_eq (fun x hx => ⟨hx, hi x hx⟩) (fun _ hx => hx.1)
  rw [he]
  exact a.tubeCompact H _ kh (a.cutClosed _ Q (a.closureClosed U) kq)

/-- Check all three neighborhoods needed for the piecewise potential. -/
theorem LocalRules.patchRule (a : LocalRules D) (B : Region S) (W N : Region X)
    (u : D.R) (ψ : X → D.R) (ob : D.openS B) (ow : D.isOpen W) (onb : D.isOpen N)
    (hψ : D.cpsh N ψ) (edge : ∀ x, B (F x) → Wall D W x → N x ∧ D.lt (ψ x) u) :
    D.cpsh (Ambient F B W N) (capped D W u ψ) := by
  classical
  apply a.localCpsh _ _ (a.openAmbient B W N ob ow onb)
  intro x hx
  by_cases w : W x
  · refine ⟨W, fun _ => u, ow, w, a.constant W u ow, ?_⟩
    intro y wy
    simp [capped, wy]
  by_cases cw : D.cl W x
  · have ho := a.openSub N ψ u onb hψ
    refine ⟨Sub D N ψ u, fun _ => u, ho, edge x hx.1 ⟨cw, w⟩, a.constant _ u ho, ?_⟩
    intro y hy
    simp [capped, a.arith.supOfLt u _ hy.2]
  · let U : Region X := fun y => N y ∧ ¬ D.cl W y
    have ho : D.isOpen U := a.openIntersection _ _ onb (a.outsideClosure W)
    have hi : Inside U N := fun _ hy => hy.1
    have hm := a.maxCpsh N _ _ (a.constant N u onb) hψ
    refine ⟨U, _, ho, ⟨hx.2.resolve_left w, cw⟩, a.restrict N U _ hm ho hi, ?_⟩
    intro y hy
    have wy : ¬ W y := fun hw => hy.2 (a.toClosure W y hw)
    simp [capped, wy]

theorem LocalRules.barrierRule (a : LocalRules D) (V : Region X) (h : X → D.R)
    (b : D.R) (B : Region S) (σ : S → D.R) (ov : D.isOpen V) (hh : D.cpsh V h)
    (hs : D.cpshS B σ) (hi : Inside V (fun x => B (F x))) :
    D.cpsh (Sub D V h b) (eta D h b σ) :=
  a.maxCpsh _ _ _ (a.reciprocal V h b hh)
    (a.pullbackCpsh B σ _ hs (a.openSub V h b ov hh) (fun x hx => hi x hx.1))

theorem LocalRules.finiteMeeting (a : LocalRules D) (s : S) (K : Region X)
    (hk : D.compact K) (hb : CompactBlocks D s) :
    D.compact (Touched D s K) ∧ D.closed (Rest D s K) := by
  obtain ⟨L, hL, hits⟩ := a.representatives s K hk
  have he : Touched D s K = OverList (Block D s) L := by
    apply region_eq
    · rintro y ⟨x, hx, ⟨C, hc, cx⟩, xy⟩
      obtain ⟨z, hz, cz⟩ := hits C hc ⟨x, hx, cx⟩
      exact ⟨z, hz, Chain.trans (.step (.here z) C hc cz cx) xy⟩
    · rintro y ⟨x, hx, xy⟩
      exact ⟨x, (hL x hx).1, (hL x hx).2, xy⟩
  rw [he]
  exact ⟨compactOverList a.emptyCompact a.unionCompact _ _ (fun x hx => hb x (hL x hx).2),
    restClosed a.closedUnions s K⟩

theorem chooseWall (a : LocalRules D) {s : S} {K : Region X}
    (hk : D.compact K) (hb : CompactBlocks D s) :
    ∃ W, D.isOpen W ∧ D.compact (D.cl W) ∧ Inside K W ∧
      ∀ x, Wall D W x → ¬ OnCompact D s x := by
  obtain ⟨ht, hr⟩ := a.finiteMeeting s K hk hb
  have hd : ∀ x, K x ∨ Touched D s K x → ¬ Rest D s K x := by
    rintro x (h | h) ⟨hc, hn⟩
    · exact hn ⟨x, h, hc, Chain.here x⟩
    · exact hn h
  obtain ⟨W, ho, hw, hi, he⟩ := a.separate _ _ (a.unionCompact K _ hk ht) hr hd
  refine ⟨W, ho, hw, fun x hx => hi x (.inl hx), ?_⟩
  intro x hx hc
  exact he x hx.1 ⟨hc, fun h => hx.2 (hi x (.inr h))⟩

theorem subDescription (a : Arithmetic D) {B : Region S} {N W : Region X}
    {u b : D.R} (h : D.lt u b) (ψ : X → D.R) (x : X) :
    Sub D (Ambient F B W N) (capped D W u ψ) b x ↔
    B (F x) ∧ (W x ∨ (N x ∧ D.lt (ψ x) b)) := by
  classical
  by_cases hw : W x
  · simp [Sub, Ambient, capped, hw, h]
  · simp [Sub, Ambient, capped, hw, a.supLt, h, and_assoc]

/-- Compute the compact sublevels of the auxiliary continuous exhaustion.
In particular, the reciprocal is applied to h, never to rho. -/
theorem continuousBarrier (a : LocalRules D) {V Q : Region X} {B : Region S}
    {h : X → D.R} {b : D.R} (ov : D.isOpen V) (hh : D.cpsh V h)
    (ho : D.openS B) (hs : D.steinS B)
    (hi : Inside V (fun x => B (F x))) (hk : D.compact Q)
    (hv : Inside (Tube F B Q) V) (hq : Inside (Sub D V h b) Q) :
    ContinuousExhaustion D (Sub D V h b) := by
  obtain ⟨σ, hσ, hkσ⟩ := a.exhaustionS B ho hs
  refine ⟨eta D h b σ, a.barrierRule V h b B σ ov hh hσ hi, ?_⟩
  intro n
  obtain ⟨c, hc, hcut⟩ := a.arith.cut b n
  let H := WeakS D B σ (D.level n)
  let K := Tube F H Q
  have hkv : Inside K V := fun x hx => hv x ⟨hx.1.1, hx.2⟩
  have hEq : Weak D (Sub D V h b) (eta D h b σ) (D.level n) = Weak D K h c := by
    apply region_eq
    · intro x hx
      have hu := (a.arith.supLe _ _ _).mp hx.2
      exact ⟨⟨⟨hi x hx.1.1, hu.2⟩, hq x hx.1⟩, (hcut _ hx.1.2).mp hu.1⟩
    · intro x hx
      have hb := a.arith.leLt _ _ _ hx.2 hc
      exact ⟨⟨hkv x hx.1, hb⟩, (a.arith.supLe _ _ _).mpr
        ⟨(hcut _ hb).mpr hx.2, hx.1.1.2⟩⟩
  rw [hEq]
  exact a.contCut V h K c hh (a.tubeCompact H Q (hkσ _) hk) hkv

theorem lemma63 (a : LocalRules D) {s : S} {K : Region X}
    (hk : D.compact K) (hb : CompactBlocks D s)
    (hn : ∀ C, D.comp s C → ¬ D.compact C → D.stein C) :
    LocalConclusion D s K := by
  classical
  obtain ⟨W, ow, kw, iw, wall⟩ := chooseWall a hk hb
  obtain ⟨N, onb, sn, cover⟩ := a.siu s hn
  have hwall : ∀ x, Wall D W x → F x = s → N x := by
    intro x hx hf
    obtain ⟨C, hc, hxc⟩ := a.componentsCover s x hf
    exact cover C hc (fun h => wall x hx ⟨C, ⟨hc, h⟩, hxc⟩) x hxc
  obtain ⟨B, ob, sb, bs, ib, il⟩ := a.shrink s W N ow kw onb hwall
  obtain ⟨ψ, hψ, kψ⟩ := a.exhaustionX N onb sn
  obtain ⟨u, hu⟩ := a.bounded N ψ _ hψ (a.wallCompact W B ow kw) il
  obtain ⟨b, ub⟩ := a.arith.higher u
  let V := Ambient F B W N
  let h := capped D W u ψ
  let O := Sub D V h b
  let Q : Region X := fun x => D.cl W x ∨ Weak D N ψ b x
  have iwall : ∀ x, B (F x) → Wall D W x → N x ∧ D.lt (ψ x) u := by
    intro x hs hx
    exact ⟨il x ⟨ib _ hs, hx⟩, hu x ⟨ib _ hs, hx⟩⟩
  have hh : D.cpsh V h := a.patchRule B W N u ψ ob ow onb hψ iwall
  have oo : D.isOpen O := a.openSub V h b (a.openAmbient B W N ob ow onb) hh
  have descr : ∀ x, O x ↔ B (F x) ∧ (W x ∨ (N x ∧ D.lt (ψ x) b)) :=
    subDescription a.arith ub ψ
  have kq : D.compact Q := a.unionCompact _ _ kw (kψ b)
  have oq : Inside O Q := by
    intro x hx
    cases ((descr x).mp hx).2 with
    | inl hw => exact .inl (a.toClosure W x hw)
    | inr hn' => exact .inr ⟨hn'.1, a.arith.leOfLt _ _ hn'.2⟩
  have qv : Inside (Tube F B Q) V := by
    rintro x ⟨hf, hx⟩
    refine ⟨hf, ?_⟩
    cases hx with
    | inr hn' => exact .inr hn'.1
    | inl hw =>
      by_cases w : W x
      · exact .inl w
      · exact .inr (iwall x hf ⟨hw, w⟩).1
  have coq := a.compactHull O Q kq oq
  have proper : RelProper D B O := fun H hh' _ => a.closedCut Q O kq coq H hh'
  have ce : ContinuousExhaustion D O :=
    continuousBarrier a (a.openAmbient B W N ob ow onb) hh ob bs (fun _ hx => hx.1) kq qv oq
  have edge : ∀ x, Tube F B (Wall D O) x → N x ∧ ψ x = b := by
    rintro x ⟨hf, ho, no⟩
    have nw : ¬ W x := fun hw => no ((descr x).mpr ⟨hf, .inl hw⟩)
    have nl : N x → ¬ D.lt (ψ x) b :=
      fun hnx hlt => no ((descr x).mpr ⟨hf, .inr ⟨hnx, hlt⟩⟩)
    cases coq x ho with
    | inl hw =>
      obtain ⟨hnx, hlow⟩ := iwall x hf ⟨hw, nw⟩
      exact False.elim (nl hnx (a.arith.trans _ _ _ hlow ub))
    | inr hnx => exact ⟨hnx.1, a.arith.eq _ _ hnx.2 (nl hnx.1)⟩
  have incl : Inside O (fun x => B (F x)) := fun _ hx => hx.1.1
  have hc := a.boundaryCriterion B O N ob bs oo incl proper ce onb
    (fun t _ => a.fiberStein N sn t) (fun x hx => (edge x hx).1)
  exact ⟨B, O, ob, sb, bs, oo, hc, incl,
    fun x hx => (descr x).mpr ⟨hx.1, .inl (iw x hx.2)⟩, proper⟩

/-! ## Theorem 6.1 (= Theorem 1.4) -/

structure Inputs (D : Setting F) : Prop where
  exhaustion : Exhaustion D
  reductions : Reductions D exhaustion
  neighborhoods : LocalRules D

theorem relativeStages (geo : Inputs D) (h : Dichotomy D) (n : Nat) :
    RelativeHC D (stage D n) := by
  intro s
  obtain ⟨K, hk, ik⟩ := geo.exhaustion.enclosure n
  have hn : ∀ C, D.comp s C → ¬ D.compact C → D.stein C := by
    intro C hc hnc
    exact (h s C hc).resolve_left hnc
  obtain ⟨B, O, ob, bs, _, _, ho, ib, io, _⟩ :=
    lemma63 geo.neighborhoods hk (compactBlocks geo.exhaustion s) hn
  have he : (fun x => stage D n x ∧ B (F x)) = (fun x => O x ∧ stage D n x) :=
    region_eq (fun x hx => ⟨io x ⟨hx.2, ik x hx.1⟩, hx.1⟩)
      (fun x hx => ⟨hx.2, ib x hx.1⟩)
  refine ⟨B, ob, bs, ?_⟩
  rw [he]
  exact geo.exhaustion.sublevel O ho n

theorem theorem61 (geo : Inputs D) (h : Dichotomy D) : D.hc (Full X) :=
  lemma62 geo.exhaustion geo.reductions (relativeStages geo h)

/-- Encode minus infinity by `none`. No topology on the extended values is
needed for the comparison of strict sublevels at positive thresholds. -/
def extendedStage (D : Setting F) (u : X → Option D.R) (n : Nat) : Region X :=
  fun x => match u x with
  | none => True
  | some t => D.lt t (D.level n)

def trunc (D : Setting F) (z : D.R) (v : Option D.R) : D.R :=
  match v with
  | none => z
  | some t => D.sup z t

/-- The analytic inputs here act on the initial, possibly discontinuous
exhaustion. Its values may include minus infinity. -/
structure RawExhaustion (D : Setting F) where
  zero : D.R
  original : X → Option D.R
  truncates : ∀ x, D.rho x = trunc D zero (original x)
  positive : ∀ n, D.lt zero (D.level n)
  cofinal : ∀ t, ∃ n, D.lt t (D.level n)
  increasing : ∀ n m, n ≤ m →
    Inside (extendedStage D original n) (extendedStage D original m)
  enclosure : ∀ n, ∃ K, D.compact K ∧ Inside (extendedStage D original n) K
  closedSubset : ∀ A K, D.closed A → D.compact K → Inside A K → D.compact A
  closedBlock : ∀ s x, OnCompact D s x → D.closed (Block D s x)
  maximum : ∀ s C, CompactPart D s C → ∀ x y, C x → C y → original x = original y
  sublevel : ∀ U, D.hc U → ∀ n, D.hc (fun x => U x ∧ extendedStage D original n x)

theorem truncationStages (a : Arithmetic D) (r : RawExhaustion D) (n : Nat) :
    stage D n = extendedStage D r.original n := by
  funext x
  apply propext
  unfold stage extendedStage
  rw [r.truncates x]
  cases r.original x with
  | none => exact ⟨fun _ => trivial, fun _ => r.positive n⟩
  | some t => exact ⟨fun h => ((a.supLt _ _ _).mp h).2,
      fun h => (a.supLt _ _ _).mpr ⟨r.positive n, h⟩⟩

theorem truncateExhaustion (a : Arithmetic D) (r : RawExhaustion D) : Exhaustion D where
  cofinal := r.cofinal
  increasing := by
    intro n m h
    rw [truncationStages a r n, truncationStages a r m]
    exact r.increasing n m h
  enclosure := by
    intro n
    rw [truncationStages a r n]
    exact r.enclosure n
  closedSubset := r.closedSubset
  closedBlock := r.closedBlock
  maximum := by
    intro s C hc x y hx hy
    rw [r.truncates x, r.truncates y, r.maximum s C hc x y hx hy]
  sublevel := by
    intro U hu n
    rw [truncationStages a r n]
    exact r.sublevel U hu n

theorem theorem61Raw (a : LocalRules D) (r : RawExhaustion D)
    (red : Reductions D (truncateExhaustion a.arith r)) (h : Dichotomy D) :
    D.hc (Full X) :=
  theorem61 ⟨truncateExhaustion a.arith r, red, a⟩ h

/-! ## Corollaries 6.4 and 6.5 -/

/-- Geometry of a pure n-dimensional source with n-1 equations and an
exceptional analytic subset E whose connected components are compact. -/
structure Dimensions (D : Setting F) (K E : Region X) where
  localDim : X → Nat
  dim : Region X → Nat
  compactK : D.compact K
  closed : ∀ s C, D.comp s C → D.closed C
  lower : ∀ s C, D.comp s C → 1 ≤ dim C
  compare : ∀ s C, D.comp s C → ∀ x, C x → dim C ≤ localDim x
  inExceptional : ∀ s C, D.comp s C → Inside C E →
    ∃ A, D.compact A ∧ Inside C A
  /-- The complement of a proper analytic subset of an irreducible
  component is dense. Here the closed set containing it is K. -/
  dense : ∀ s C, D.comp s C → ¬ Inside C E →
    (∀ x, C x → ¬ E x → K x) → Inside C K
  curve : ∀ s C, D.comp s C → dim C = 1 → ¬ D.compact C → D.stein C

theorem dimensionDichotomy {K E : Region X} (e : Exhaustion D) (d : Dimensions D K E)
    (low : ∀ x, ¬ K x → ¬ E x → d.localDim x ≤ 1) : Dichotomy D := by
  classical
  intro s C hc
  by_cases hk : D.compact C
  · exact .inl hk
  right
  refine d.curve s C hc ?_ hk
  refine Nat.le_antisymm ?_ (d.lower s C hc)
  apply Classical.byContradiction
  intro high
  by_cases he : Inside C E
  · obtain ⟨A, ha, hi⟩ := d.inExceptional s C hc he
    exact hk (e.closedSubset C A (d.closed s C hc) ha hi)
  · apply hk
    apply e.closedSubset C K (d.closed s C hc) d.compactK
    apply d.dense s C hc he
    intro x hx ne
    exact Classical.byContradiction fun nk =>
      high (Nat.le_trans (d.compare s C hc x hx) (low x nk ne))

theorem corollary64 {K E : Region X} (geo : Inputs D) (d : Dimensions D K E)
    (low : ∀ x, ¬ K x → ¬ E x → d.localDim x ≤ 1) : D.hc (Full X) :=
  theorem61 geo (dimensionDichotomy geo.exhaustion d low)

/-- The map in Corollary 6.5 is not fixed in advance. A tuple of n-1
global functions supplies a setting for the dimension criterion. -/
structure RankData (X C : Type) (n : Nat) where
  K : Region X
  sing : Region X
  globalFn : Type
  restricted : Type
  restrictFn : globalFn → restricted
  eval : globalFn → X → C
  rankGlobal : X → Nat
  rankRestricted : X → Nat
  hcX : Prop
  fiberDim : (Fin (n-1) → restricted) → X → Nat
  surj : ∀ a, ∃ f, restrictFn f = a
  sameGerms : ∀ x, ¬ K x → ¬ sing x → rankRestricted x = rankGlobal x
  /-- Vîjîitu [25, Thm. 3.1] on the quotient by the restriction kernel. -/
  selectTuple : 2 ≤ n → (∃ x, ¬ K x ∧ ¬ sing x) →
    (∀ x, ¬ K x → ¬ sing x → rankRestricted x = n-1) →
    ∃ a, ∀ x, ¬ K x → ¬ sing x → fiberDim a x = 1
  /-- Stability of the local fiber germ under the lift of a tuple. -/
  ambient : ∀ f : Fin (n-1) → globalFn,
    ∃ D : Setting (fun (x : X) (i : Fin (n-1)) => eval (f i) x),
      ∃ d : Dimensions D K sing, Inputs D ∧ (D.hc (Full X) ↔ hcX) ∧
        ∀ x, ¬ K x → ¬ sing x → d.localDim x = fiberDim (fun i => restrictFn (f i)) x
  density : (∀ x, ¬ sing x → K x) → ∀ x, K x
  compactCase : (∀ x, K x) → hcX

theorem corollary65 {C : Type} {n : Nat} (r : RankData X C n) (hn : 2 ≤ n)
    (h : ∀ x, ¬ r.K x → ¬ r.sing x → r.rankGlobal x = n-1) : r.hcX := by
  classical
  by_cases ne : ∃ x, ¬ r.K x ∧ ¬ r.sing x
  · have hr : ∀ x, ¬ r.K x → ¬ r.sing x → r.rankRestricted x = n-1 :=
      fun x k s => (r.sameGerms x k s).trans (h x k s)
    obtain ⟨a, ha⟩ := r.selectTuple hn ne hr
    let f := fun i => Classical.choose (r.surj (a i))
    have liftEq : (fun i => r.restrictFn (f i)) = a :=
      funext fun i => Classical.choose_spec (r.surj (a i))
    obtain ⟨D', d, geo, he, hd⟩ := r.ambient f
    apply he.mp
    apply corollary64 geo d
    intro x k s
    have heq : d.localDim x = 1 := by rw [hd x k s, liftEq, ha x k s]
    exact Nat.le_of_eq heq
  · apply r.compactCase
    apply r.density
    intro x s
    exact Classical.byContradiction fun k => ne ⟨x, k, s⟩

/-! ## Corollary 6.6. Description of the positive-dimensional fibers -/

/-- Geometric data for the Remmert reduction q. The data about components
of q-fibers do not assert that they are components of F-fibers. -/
structure Reduction (D : Setting F) (q : X → Z) where
  positive : Region X → Prop
  connected : Region X → Prop
  analytic : Region X → Prop
  hol : (Z → S) → Prop
  /-- The scalar tests are holomorphic functions on the Stein target. -/
  Scalar : Type
  test : (S → Scalar) → Prop
  separate : ∀ a b, (∀ u, test u → u a = u b) → a = b
  scalarConstant : ∀ u, test u → ∀ x y, q x = q y → u (F x) = u (F y)
  holDescent : ∀ g : Z → S, (∀ x, F x = g (q x)) → hol g
  contract : ∀ s C, CompactPart D s C → ∀ x y, C x → C y → q x = q y
  nonemptyFiber : ∀ z, ∃ x, q x = z
  compactFiber : ∀ z, D.compact (Fiber q z)
  connectedFiber : ∀ z, connected (Fiber q z)
  liesOver : ∀ s C, D.comp s C → Inside C (Fiber F s)
  positiveMono : ∀ A C, positive A → Inside A C → positive C
  /-- A positive-dimensional connected compact fiber has no isolated
  zero-dimensional irreducible component. Also choose an ambient component. -/
  through : ∀ z s, positive (Fiber q z) → Inside (Fiber q z) (Fiber F s) →
    ∀ x, q x = z → ∃ A C : Region X, A x ∧ Inside A (Fiber q z) ∧ D.compact A ∧
      analytic A ∧ positive A ∧ D.comp s C ∧ Inside A C
  noStein : ∀ A C, D.compact A → analytic A → positive A → Inside A C → ¬ D.stein C
  closedUnions : ClosedUnions D
  /-- A connected subset cannot meet both sides of a partition by
  disjoint closed subsets. -/
  noSeparation : ∀ T A B, connected T → D.closed A → D.closed B →
    (∀ x, T x → A x ∨ B x) → (∀ x, A x → ¬ B x) →
    (∃ x, T x ∧ A x) → (∃ x, T x ∧ B x) → False
  finiteMeeting : ∀ s K, D.compact K → ∃ L : List (Region X),
    ∀ C, D.comp s C → (∃ x, C x ∧ K x) → C ∈ L

variable {q : X → Z}

theorem factorization (r : Reduction D q) : ∃ g, r.hol g ∧ ∀ x, F x = g (q x) := by
  let pick := fun z => Classical.choose (r.nonemptyFiber z)
  let g := fun z => F (pick z)
  have hf : ∀ x, F x = g (q x) := by
    intro x
    apply r.separate
    intro u hu
    have hp : q (pick (q x)) = q x := Classical.choose_spec (r.nonemptyFiber (q x))
    exact r.scalarConstant u hu x (pick (q x)) hp.symm
  exact ⟨g, r.holDescent g hf, hf⟩

def ConnectedUnion (r : Reduction D q) (s : S) (T : Region X) :=
  (∃ x, T x) ∧ r.connected T ∧
    ∀ x, T x → ∃ C, CompactPart D s C ∧ r.positive C ∧ Inside C T ∧ C x

def MaximalUnion (r : Reduction D q) (s : S) (T : Region X) :=
  ConnectedUnion r s T ∧ ∀ U, ConnectedUnion r s U → Inside T U → Inside U T

def FiniteUnion (r : Reduction D q) (s : S) (T : Region X) :=
  ∃ L : List (Region X), (∀ C, C ∈ L → CompactPart D s C ∧ r.positive C) ∧
    ∀ x, T x ↔ ∃ C, C ∈ L ∧ C x

theorem Reduction.linked (r : Reduction D q) (s : S) (T : Region X)
    (ct : r.connected T)
    (cover : ∀ x, T x → ∃ C, CompactPart D s C ∧ r.positive C ∧ Inside C T ∧ C x)
    (x y : X) (hx : T x) (hy : T y) : Chain (CompactPart D s) x y := by
  classical
  let A : Region X := fun z => T z ∧ Block D s x z
  let B : Region X := fun z => T z ∧ ¬ Block D s x z
  have closedA : D.closed A := by
    apply r.closedUnions s
    rintro z ⟨hz, hz'⟩
    obtain ⟨C, hc, _, ci, cz⟩ := cover z hz
    exact ⟨C, hc, cz, fun w cw => ⟨ci w cw, Chain.step hz' C hc cz cw⟩⟩
  have closedB : D.closed B := by
    apply r.closedUnions s
    rintro z ⟨hz, hz'⟩
    obtain ⟨C, hc, _, ci, cz⟩ := cover z hz
    exact ⟨C, hc, cz, fun w cw => ⟨ci w cw, fun hw => hz' (Chain.step hw C hc cw cz)⟩⟩
  apply Classical.byContradiction
  intro h
  refine r.noSeparation T A B ct closedA closedB ?_ (fun _ ha hb => hb.2 ha.2)
    ⟨x, hx, hx, .here x⟩ ⟨y, hy, hy, h⟩
  intro z hz
  by_cases hz' : Block D s x z
  · exact .inl ⟨hz, hz'⟩
  · exact .inr ⟨hz, hz'⟩

theorem unionInFiber {r : Reduction D q} {s : S} {T : Region X}
    (h : ConnectedUnion r s T) {x : X} (hx : T x) :
    Inside T (Fiber q (q x)) := by
  intro y hy
  exact constantOnChain (r.contract s) (r.linked s T h.2.1 h.2.2 y x hy hx)

theorem finiteUnion {r : Reduction D q} {s : S} {T : Region X}
    (h : ConnectedUnion r s T) : FiniteUnion r s T := by
  classical
  obtain ⟨x, hx⟩ := h.1
  have hi := unionInFiber h hx
  obtain ⟨L, hl⟩ := r.finiteMeeting s _ (r.compactFiber (q x))
  let P : Region X → Prop := fun C => CompactPart D s C ∧ r.positive C ∧ Inside C T
  let M := L.filter (fun C => decide (P C))
  have spec (C : Region X) : C ∈ M ↔ C ∈ L ∧ P C := by
    simp [M, List.mem_filter]
  refine ⟨M, ?_, ?_⟩
  · intro C hc
    have hp := ((spec C).mp hc).2
    exact ⟨hp.1, hp.2.1⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨C, hc, hp, hiC, hyC⟩ := h.2.2 y hy
      exact ⟨C, (spec C).mpr ⟨hl C hc.1 ⟨y, hyC, hi y hy⟩, hc, hp, hiC⟩, hyC⟩
    · rintro ⟨C, hc, hyC⟩
      exact ((spec C).mp hc).2.2.2 y hyC

theorem fiberUnion (r : Reduction D q) (h : Dichotomy D) {z : Z} {s : S}
    (hp : r.positive (Fiber q z)) (hf : Inside (Fiber q z) (Fiber F s)) :
    ConnectedUnion r s (Fiber q z) := by
  refine ⟨r.nonemptyFiber z, r.connectedFiber z, ?_⟩
  intro x hx
  obtain ⟨A, C, ax, _, ka, aa, pa, hc, ac⟩ := r.through z s hp hf x hx
  have kc := (h s C hc).resolve_right (r.noStein A C ka aa pa ac)
  have hcx := ac x ax
  refine ⟨C, ⟨hc, kc⟩, r.positiveMono A C pa ac, ?_, hcx⟩
  intro y hy
  exact (r.contract s C ⟨hc, kc⟩ y x hy hcx).trans hx

theorem maximalIff (r : Reduction D q) (h : Dichotomy D) (T : Region X) :
    (∃ z, T = Fiber q z ∧ r.positive T) ↔ ∃ s, MaximalUnion r s T := by
  obtain ⟨g, _, fg⟩ := factorization r
  constructor
  · rintro ⟨z, rfl, hp⟩
    have hf : Inside (Fiber q z) (Fiber F (g z)) :=
      fun x hx => (fg x).trans (congrArg g hx)
    refine ⟨g z, fiberUnion r h hp hf, ?_⟩
    intro U hu hi
    obtain ⟨x, hx⟩ := r.nonemptyFiber z
    intro y hy
    have eq : q y = q x := unionInFiber hu (hi x hx) y hy
    exact eq.trans hx
  · rintro ⟨s, ht, hm⟩
    obtain ⟨x, hx⟩ := ht.1
    obtain ⟨C, hc, hp, ic, cx⟩ := ht.2.2 x hx
    have ti := unionInFiber ht hx
    have pt := r.positiveMono C T hp ic
    have pq := r.positiveMono T _ pt ti
    have fx : F x = s := r.liesOver s C hc.1 x cx
    have hf : Inside (Fiber q (q x)) (Fiber F s) := by
      intro y hy
      exact (fg y).trans ((congrArg g hy).trans ((fg x).symm.trans fx))
    exact ⟨q x, region_eq ti (hm _ (fiberUnion r h pq hf) ti), pt⟩

theorem corollary66 (r : Reduction D q) (h : Dichotomy D) :
    (∃ g, r.hol g ∧ ∀ x, F x = g (q x)) ∧
    (∀ s T, ConnectedUnion r s T → FiniteUnion r s T) ∧
    (∀ T, (∃ z, T = Fiber q z ∧ r.positive T) ↔ ∃ s, MaximalUnion r s T) :=
  ⟨factorization r, fun _ _ hu => finiteUnion hu, maximalIff r h⟩

end ChenXiao.Stein


