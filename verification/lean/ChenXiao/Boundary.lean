import ChenXiao.Surface

/-!
# Chen–Xiao, pp. 19–20 and 23

The boundary argument uses finite scalars K on a collar away from the
support of the current. The potential in the interior may take −∞.
An inequality `¬ b ≤ a` expresses a strict inequality a < b over the reals.
-/

namespace ChenXiao.Boundary

open ChenXiao.Surface

variable {X K : Type} [Lean.Grind.CommRing K] [LE K]

theorem subMono (o : EstimateOrder K) {a b d e : K} (h : a ≤ b) (g : e ≤ d) :
    a - d ≤ b - e := by
  have hh := o.add _ _ _ _ h (o.neg _ _ g)
  rw [show a + -d = a - d by grind, show b + -e = b - e by grind] at hh
  exact hh

/-- In a fixed boundary chart, use constants common to the approximating
domains. On the inner part enlarge C until it absorbs the Green bound / d. -/
structure Barrier (D : X → Prop) (ρ : X → K) (c : K) (w : Nat → X → K) where
  C : K
  d : K
  cSeq : Nat → K
  r : Nat → X → K
  region : Nat → X → Prop
  sign : 0 ≤ C
  levels : ∀ j, cSeq j ≤ c
  approx : ∀ j y, D y → ρ y ≤ r j y
  exterior : ∀ j y, D y → ¬ region j y → w j y = 0
  inner : ∀ j y, D y → region j y → r j y ≤ c - d → w j y ≤ C * d
  outer : ∀ j y, D y → region j y → ¬ r j y ≤ c - d → w j y ≤ C * (cSeq j - r j y)

structure PositivePart (pos : K → K) : Prop where
  self : ∀ t, t ≤ pos t
  zero : ∀ t, 0 ≤ pos t
  bound : ∀ t s, t ≤ s → 0 ≤ s → pos t ≤ s

variable {ρ v : X → K} {c : K} {w : Nat → X → K} {D A E : X → Prop} {pos : K → K}

theorem Barrier.control (b : Barrier D ρ c w) (o : EstimateOrder K)
    (p : PositivePart pos) (j : Nat) (y : X) (hy : D y) :
    w j y ≤ b.C * pos (c - ρ y) := by
  by_cases inDomain : b.region j y
  · have hr := b.approx j y hy
    by_cases deep : b.r j y ≤ c - b.d
    · have hd : b.d ≤ c - ρ y := by
        have h := subMono o (o.refl c) (o.trans _ _ _ hr deep)
        rw [show c - (c - b.d) = b.d by grind] at h
        exact h
      exact o.trans _ _ _ (b.inner j y hy inDomain deep)
        (o.mul _ _ _ b.sign (o.trans _ _ _ hd (p.self _)))
    · exact o.trans _ _ _ (b.outer j y hy inDomain deep)
        (o.mul _ _ _ b.sign (o.trans _ _ _ (subMono o (b.levels j) hr) (p.self _)))
  · have h := o.mul _ _ _ b.sign (p.zero (c - ρ y))
    rw [show b.C * 0 = 0 by grind] at h
    rw [b.exterior j y hy inDomain]
    exact h

/-- Averages are used only for integrable functions. Positivity and
linearity therefore have all necessary integrability hypotheses. -/
structure Mean (B : X → Prop) (K : Type) [Lean.Grind.CommRing K] [LE K] where
  avg : (X → K) → K
  ok : (X → K) → Prop
  mono : ∀ f g, ok f → ok g → (∀ y, B y → f y ≤ g y) → avg f ≤ avg g
  shift : ∀ (a : K) f, ok f →
    ok (fun y => a - f y) ∧ avg (fun y => a - f y) = a - avg f
  scale : ∀ (a : K) f, ok f →
    ok (fun y => a * f y) ∧ avg (fun y => a * f y) = a * avg f

/-- The gap estimate is valid even for discontinuous ρ. The assumptions
on the mean are restricted to the functions being compared. -/
theorem Mean.gap {x : X} {M : K} (m : Mean D K) (o : EstimateOrder K)
    (p : PositivePart pos) (onEdge : c ≤ ρ x) (hx : D x)
    (upper : ∀ y, D y → ρ y ≤ M) (submean : ρ x ≤ m.avg ρ)
    (okρ : m.ok ρ) (okGap : m.ok (fun y => pos (c - ρ y))) :
    m.avg (fun y => pos (c - ρ y)) ≤ M - ρ x := by
  have hc := o.trans _ _ _ onEdge (upper x hx)
  have point : ∀ y, D y → pos (c - ρ y) ≤ M - ρ y := by
    intro y hy
    apply p.bound
    · exact subMono o hc (o.refl _)
    · have h := subMono o (upper y hy) (o.refl (ρ y))
      rw [show ρ y - ρ y = 0 by grind] at h
      exact h
  obtain ⟨ok, linear⟩ := m.shift M ρ okρ
  have h := m.mono _ _ okGap ok point
  rw [linear] at h
  exact o.trans _ _ _ h (subMono o (o.refl M) submean)

abbrev Balls (X : Type) := Nat → X → X → Prop

variable {B : Balls X}

/-- Distributional convergence on an open patch where v is continuous.
Each test is nonnegative, smooth, compactly supported and of mass one.
The lower and upper estimates are the two order properties used here.
The sequence w may already have been restricted to a subsequence. -/
structure WeakLimit (B : Balls X) (D : X → Prop) (w : Nat → X → K) (v : X → K) where
  Test : Type
  integrate : Test → (X → K) → K
  continuity : ∀ y, D y → ∀ a, ¬ v y ≤ a →
    ∃ d n, ¬ d ≤ a ∧ ∀ z, B n y z → D z ∧ d ≤ v z
  bump : ∀ n y, D y → (∀ z, B n y z → D z) → ∃ t,
    (∀ j a, (∀ z, B n y z → w j z ≤ a) → integrate t (w j) ≤ a) ∧
    (∀ d, (∀ z, B n y z → d ≤ v z) → d ≤ integrate t v)
  convergence : ∀ t a, ¬ integrate t v ≤ a →
    ∃ N : Nat, ∀ j, N ≤ j → ¬ integrate t (w j) ≤ a

theorem WeakLimit.pass (l : WeakLimit B D w v) (o : EstimateOrder K)
    (a : K) (uniform : ∀ j y, D y → w j y ≤ a) :
    ∀ y, D y → v y ≤ a := by
  intro y hy
  apply Classical.byContradiction
  intro h
  obtain ⟨d, n, hd, nbhd⟩ := l.continuity y hy a h
  obtain ⟨t, above, below⟩ := l.bump n y hy (fun z hz => (nbhd z hz).1)
  have low := below d (fun z hz => (nbhd z hz).2)
  have strict : ¬ l.integrate t v ≤ a := fun ha => hd (o.trans _ _ _ low ha)
  obtain ⟨N, beyond⟩ := l.convergence t a strict
  exact beyond N (Nat.le_refl N) (above N a (fun z hz => uniform N z (nbhd z hz).1))

/-- A decreasing sequence of local coordinate balls. The inner sets
B n x can be chosen inside the corresponding half-radius coordinate balls. -/
structure Chart (B : Balls X) (A : X → Prop) (ρ v : X → K) (c : K)
    (w : Nat → X → K) (pos : K → K) (x : X) where
  domain : X → Prop
  barrier : Barrier domain ρ c w
  ball : Nat → X → Prop
  inside : ∀ n y, ball n y → domain y
  center : ∀ n, ball n x
  M : Nat → K
  upper : ∀ n y, ball n y → ρ y ≤ M n
  edge : c ≤ ρ x
  usc : ∀ δ : K, ¬ δ ≤ 0 → ∃ n, ¬ δ ≤ M n - ρ x
  mean : ∀ n, Mean (ball n) K
  okρ : ∀ n, (mean n).ok ρ
  okGap : ∀ n, (mean n).ok (fun y => pos (c - ρ y))
  okw : ∀ n j, (mean n).ok (w j)
  submean : ∀ n, ρ x ≤ (mean n).avg ρ
  C : K
  sign : 0 ≤ C
  interior : ∀ n j y, B n x y → w j y ≤ C * (mean n).avg (w j)
  limit : ∀ n, WeakLimit B (fun y => A y ∧ B n x y) w v

variable {x : X}

theorem Chart.control (d : Chart B A ρ v c w pos x) (o : EstimateOrder K)
    (p : PositivePart pos) (n : Nat) :
    ∀ y, A y ∧ B n x y → v y ≤ d.C * (d.barrier.C * (d.M n - ρ x)) := by
  apply (d.limit n).pass o
  intro j y hy
  have gap := (d.mean n).gap o p d.edge (d.center n) (d.upper n)
    (d.submean n) (d.okρ n) (d.okGap n)
  obtain ⟨ok, linear⟩ := (d.mean n).scale d.barrier.C _ (d.okGap n)
  have h := (d.mean n).mono _ _ (d.okw n j) ok
    (fun z hz => d.barrier.control o p j z (d.inside n z hz))
  rw [linear] at h
  exact o.trans _ _ _ (d.interior n j y hy.2)
    (o.mul _ _ _ d.sign (o.trans _ _ _ h (o.mul _ _ _ d.barrier.sign gap)))

/-- Continuity of multiplication by a fixed nonnegative constant at zero. -/
def ScaleSmall (K : Type) [Lean.Grind.CommRing K] [LE K] : Prop :=
  ∀ a ε : K, 0 ≤ a → ¬ ε ≤ 0 → ∃ δ : K, ¬ δ ≤ 0 ∧ ∀ r, ¬ δ ≤ r → ¬ ε ≤ a * r

theorem Chart.decay (d : Chart B A ρ v c w pos x) (o : EstimateOrder K)
    (p : PositivePart pos) (sc : ScaleSmall K) (ε : K) (he : ¬ ε ≤ 0) :
    ∃ n, ∀ y, A y → B n x y → ¬ ε ≤ v y := by
  obtain ⟨δ, hd, hδ⟩ := sc d.C ε d.sign he
  obtain ⟨η, ht, hη⟩ := sc d.barrier.C δ d.barrier.sign hd
  obtain ⟨n, hn⟩ := d.usc η ht
  refine ⟨n, ?_⟩
  intro y ha hb h
  exact hδ _ (hη _ hn) (o.trans _ _ _ h (d.control o p n y ⟨ha, hb⟩))

/-- Dyadic metric balls. Compactness is used only for the finite subcover. -/
structure CompactBoundary (B : Balls X) (E : X → Prop) : Prop where
  mono : ∀ n m x y, n ≤ m → B m x y → B n x y
  triangle : ∀ n x y z, B (n+1) x y → B (n+1) y z → B n x z
  subcover : ∀ r : X → Nat, ∃ L : List X,
    (∀ z, z ∈ L → E z) ∧ ∀ x, E x → ∃ z, z ∈ L ∧ B (r z + 1) z x

theorem finiteIndex (r : X → Nat) (L : List X) :
    ∃ N, ∀ z, z ∈ L → r z + 1 ≤ N := by
  induction L with
  | nil => exact ⟨0, fun _ h => by simp at h⟩
  | cons a rest ih =>
    obtain ⟨M, hm⟩ := ih
    refine ⟨M + r a + 1, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · have h := hm z hz
      omega

theorem CompactBoundary.uniform (d : CompactBoundary B E) (P : X → Prop)
    (pointwise : ∀ x, E x → ∃ n, ∀ y, B n x y → P y) :
    ∃ N, ∀ x, E x → ∀ y, B N x y → P y := by
  classical
  have atEach : ∀ x, ∃ n, E x → ∀ y, B n x y → P y := by
    intro x
    by_cases h : E x
    · obtain ⟨n, hn⟩ := pointwise x h
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun hx => False.elim (h hx)⟩
  let r : X → Nat := fun x => Classical.choose (atEach x)
  obtain ⟨L, good, cover⟩ := d.subcover r
  obtain ⟨N, hn⟩ := finiteIndex r L
  refine ⟨N, ?_⟩
  intro x hx y hy
  obtain ⟨z, hz, hzx⟩ := cover x hx
  have hzy := d.triangle (r z) z x y hzx (d.mono _ _ _ _ (hn z hz) hy)
  exact Classical.choose_spec (atEach z) (good z hz) y hzy

def UniformDecay (B : Balls X) (E A : X → Prop) (v : X → K) : Prop :=
  ∀ ε : K, ¬ ε ≤ 0 → ∃ N, ∀ x, E x → ∀ y, B N x y → A y → ¬ ε ≤ v y

theorem uniformBoundary (compact : CompactBoundary B E) (o : EstimateOrder K)
    (p : PositivePart pos) (sc : ScaleSmall K)
    (charts : ∀ x, E x → Chart B A ρ v c w pos x) : UniformDecay B E A v := by
  intro ε he
  apply compact.uniform (fun y => A y → ¬ ε ≤ v y)
  intro x hx
  obtain ⟨n, hn⟩ := (charts x hx).decay o p sc ε he
  exact ⟨n, fun y hb ha => hn y ha hb⟩

/-! ## Transfer to regular sublevels and the surface argument. -/

variable {R : Type} [LT R] {S : Space X R} {U : X → Prop}

/-- A is the collar in U where the negative of u is finite. The set F
models the closure of U. Removing a union of open balls about the boundary
leaves a closed subset of F, hence a compact set. -/
structure Trimming (S : Space X R) (B : Balls X) (U E A : X → Prop) where
  F : X → Prop
  inside : ∀ y, U y → F y
  offEdge : ∀ y, F y → ¬ E y → U y
  centered : ∀ n x, B n x x
  closedPart : ∀ n, S.compact (fun y => F y ∧ ∀ x, E x → ¬ B n x y)
  collar : ∃ m, ∀ x, E x → ∀ y, U y → B m x y → A y

def CompactIn (S : Space X R) (U D : X → Prop) : Prop :=
  ∃ L, S.compact L ∧ (∀ y, L y → U y) ∧ ∀ y, D y → L y

omit [LT R] in
theorem compactAway (compact : CompactBoundary B E) (t : Trimming S B U E A)
    (decay : UniformDecay B E A v) (D : X → Prop) (subset : ∀ y, D y → U y)
    (ε : K) (positive : ¬ ε ≤ 0) (gap : ∀ y, A y → D y → ε ≤ v y) :
    CompactIn S U D := by
  obtain ⟨N, hn⟩ := decay ε positive
  obtain ⟨M, hm⟩ := t.collar
  refine ⟨_, t.closedPart (M + N), ?_, ?_⟩
  · intro y hy
    exact t.offEdge y hy.1 (fun e => hy.2 y e (t.centered _ _))
  · intro y hy
    have hu := subset y hy
    refine ⟨t.inside y hu, ?_⟩
    intro x hx hb
    have ha := hm x hx y hu (compact.mono M (M + N) x y (by omega) hb)
    exact hn x hx y (compact.mono N (M + N) x y (by omega) hb) ha (gap y ha hy)

/-- Sard selection supplies an injective sequence of levels. Passing to the
component enclosing the compact set Q requires relative compactness of the
strict sublevel in U. This is precisely the input proved by compactAway. -/
structure Candidates {X R K : Type} [LT R] [Lean.Grind.CommRing K] [LE K]
    (S : Space X R) (U A exceptional Q : X → Prop) (u : X → R) (v : X → K)
    (Good : (X → Prop) → (X → Prop) → Prop) where
  bad : List R
  values : ∀ y, exceptional y → U y → u y ∈ bad
  s : Nat → R
  distinct : ∀ i j, s i = s j → i = j
  eps : Nat → K
  positive : ∀ n, ¬ eps n ≤ 0
  gap : ∀ n y, A y → u y < s n → eps n ≤ v y
  component : ∀ n, CompactIn S U (fun y => U y ∧ u y < s n) →
    ∃ H, Good Q H ∧ ∀ y, H y → U y ∧ u y = s n

variable {exceptional Q : X → Prop} {u : X → R}
  {Good : (X → Prop) → (X → Prop) → Prop}

noncomputable def Candidates.levels
    (d : Candidates S U A exceptional Q u v Good)
    (compact : CompactBoundary B E) (t : Trimming S B U E A)
    (decay : UniformDecay B E A v) :
    Levels (R := R) exceptional Q Good := by
  have select : ∀ n, ∃ H, Good Q H ∧ ∀ y, H y → U y ∧ u y = d.s n := by
    intro n
    apply d.component n
    exact compactAway compact t decay _ (fun _ h => h.1) (d.eps n)
      (d.positive n) (fun y ha hy => d.gap n y ha hy.2)
  exact {
    u := u
    U := U
    bad := d.bad
    exceptional := d.values
    s := d.s
    distinct := d.distinct
    B := fun n => Classical.choose (select n)
    regular := fun n => (Classical.choose_spec (select n)).1
    level := fun n => (Classical.choose_spec (select n)).2
  }

theorem admissibleBoundary (compact : CompactBoundary B E) (o : EstimateOrder K)
    (p : PositivePart pos) (sc : ScaleSmall K)
    (charts : ∀ x, E x → Chart B A ρ v c w pos x)
    (t : Trimming S B U E A) (d : Candidates S U A exceptional Q u v Good) :
    ∃ H, Good Q H ∧ ∀ x, exceptional x → ¬ H x := by
  have hd := uniformBoundary compact o p sc charts
  exact (d.levels compact t hd).avoid

/-! ## Proposition 5.4. Extension from an ordinary double crossing. -/

section Node

variable {P Q W C : Type} [Lean.Grind.CommRing C]

def IsRestriction (a : P) (b : Q) (Hol : (P → Q → W → C) → Prop)
    (h : P → Q → W → C) : Prop :=
  ∃ F, Hol F ∧ ∀ x y w, x = a ∨ y = b → F x y w = h x y w

/-- A neighborhood of a crossing is represented by a product. The nodal
function h is read only on the two branches. Pullback to each coordinate
plane and addition and subtraction preserve ambient holomorphicity. -/
structure Ambient (a : P) (b : Q) (Hol : (P → Q → W → C) → Prop) : Prop where
  first : ∀ f, Hol f → Hol (fun x _ w => f x b w)
  second : ∀ g, Hol g → Hol (fun _ y w => g a y w)
  add : ∀ f g, Hol f → Hol g → Hol (fun x y w => f x y w + g x y w)
  sub : ∀ f g, Hol f → Hol g → Hol (fun x y w => f x y w - g x y w)

theorem crossingExtension {a : P} {b : Q} {Hol : (P → Q → W → C) → Prop}
    (laws : Ambient a b Hol) (h f g : P → Q → W → C) (hf : Hol f) (hg : Hol g)
    (left : ∀ x w, f x b w = h x b w) (right : ∀ y w, g a y w = h a y w) :
    IsRestriction a b Hol h := by
  let F := fun (x : P) (y : Q) (w : W) => f x b w + g a y w - f a b w
  have hf' := laws.first f hf
  have hg' := laws.second g hg
  have hh := laws.second _ hf'
  refine ⟨F, laws.sub _ _ (laws.add _ _ hf' hg') hh, ?_⟩
  intro x y w hxy
  rcases hxy with hx | hy
  · subst x
    unfold F
    rw [right y w]
    grind
  · subst y
    unfold F
    rw [left x w, right b w, left a w]
    grind

theorem weakNormalCrossing {a : P} {b : Q} {Hol : (P → Q → W → C) → Prop}
    (laws : Ambient a b Hol)
    (continuous regularHol : (P → Q → W → C) → Prop)
    (extendLeft : ∀ h, continuous h → regularHol h → ∃ f, Hol f ∧ ∀ x w, f x b w = h x b w)
    (extendRight : ∀ h, continuous h → regularHol h → ∃ g, Hol g ∧ ∀ y w, g a y w = h a y w) :
    ∀ h, continuous h → regularHol h → IsRestriction a b Hol h := by
  intro h hc hr
  obtain ⟨f, hf, left⟩ := extendLeft h hc hr
  obtain ⟨g, hg, right⟩ := extendRight h hc hr
  exact crossingExtension laws h f g hf hg left right

end Node

end ChenXiao.Boundary
