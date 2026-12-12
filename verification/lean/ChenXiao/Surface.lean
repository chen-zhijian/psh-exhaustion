import Std

/-!
# Chen–Xiao, §5. Surface regularization

This file proves reductions. The analytic inputs are explicit fields of data,
not results about an existing implementation of complex spaces. In particular
the existence of the negative potential is a separate analytic input.

R is intended to be the reals with a bottom element (no positive infinity).
Smoothness is intended to include finiteness. Strict sublevels suffice.
-/

namespace ChenXiao.Surface

structure Space (X R : Type) where
  compact : (X → Prop) → Prop
  psh : (X → R) → Prop
  smooth : (X → R) → Prop

variable {X Y R : Type} [LT R]

def Space.Exhausts (S : Space X R) (u : X → R) : Prop :=
  ∀ c : R, ∃ K : X → Prop, S.compact K ∧ ∀ x, u x < c → K x

def Space.HasPsh (S : Space X R) : Prop :=
  ∃ u, S.psh u ∧ S.Exhausts u

def Space.HasSmooth (S : Space X R) : Prop :=
  ∃ u, S.psh u ∧ S.smooth u ∧ S.Exhausts u

def Space.HasAdapted (S : Space X R) (A : (X → R) → Prop) : Prop :=
  ∃ u, S.psh u ∧ S.smooth u ∧ S.Exhausts u ∧ A u

variable {S : Space X R} {T : Space Y R}

theorem on_compact (all : S.compact (fun _ => True)) (v : X → R) :
    S.Exhausts v :=
  fun _ => ⟨_, all, fun _ _ => True.intro⟩

theorem sublevels (u v : X → R) (he : S.Exhausts u)
    (h : ∀ c : R, ∃ b : R, ∀ x, v x < c → u x < b) : S.Exhausts v := by
  intro c
  obtain ⟨b, hb⟩ := h c
  obtain ⟨K, hK, hk⟩ := he b
  exact ⟨K, hK, fun x hx => hk x (hb x hx)⟩

def imageSet (π : X → Y) (K : X → Prop) (y : Y) : Prop :=
  ∃ x, K x ∧ π x = y

/-- Only properties of a proper holomorphic surjection used below. -/
structure Projection (S : Space X R) (T : Space Y R) where
  map : X → Y
  onto : ∀ y, ∃ x, map x = y
  proper : ∀ K, T.compact K → S.compact (fun x => K (map x))
  imageCompact : ∀ K, S.compact K → T.compact (imageSet map K)
  pullPsh : ∀ v, T.psh v → S.psh (v ∘ map)
  pullSmooth : ∀ v, T.smooth v → S.smooth (v ∘ map)

theorem Projection.pullEx (p : Projection S T) {u : Y → R}
    (he : T.Exhausts u) : S.Exhausts (u ∘ p.map) := by
  intro c
  obtain ⟨K, hK, hk⟩ := he c
  exact ⟨_, p.proper K hK, fun x hx => hk (p.map x) hx⟩

theorem Projection.pushEx (p : Projection S T) {u : Y → R}
    (he : S.Exhausts (u ∘ p.map)) : T.Exhausts u := by
  intro c
  obtain ⟨K, hK, hk⟩ := he c
  refine ⟨_, p.imageCompact K hK, ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := p.onto y
  exact ⟨x, hk x hy, rfl⟩

theorem Projection.pull (p : Projection S T) (h : T.HasPsh) : S.HasPsh := by
  obtain ⟨v, hv, he⟩ := h
  exact ⟨_, p.pullPsh v hv, p.pullEx he⟩

theorem Projection.pullRegular (p : Projection S T) {v : Y → R}
    (hv : T.psh v) (hs : T.smooth v) (he : T.Exhausts v) :
    S.psh (v ∘ p.map) ∧ S.smooth (v ∘ p.map) ∧ S.Exhausts (v ∘ p.map) :=
  ⟨p.pullPsh v hv, p.pullSmooth v hs, p.pullEx he⟩

omit [LT R] in
theorem factor {π : X → Y} (onto : ∀ y, ∃ x, π x = y) (v : X → R)
    (compatible : ∀ x z, π x = π z → v x = v z) :
    ∃ w : Y → R, v = w ∘ π := by
  let s : Y → X := fun y => Classical.choose (onto y)
  refine ⟨fun y => v (s y), ?_⟩
  funext x
  exact compatible x (s (π x)) (Classical.choose_spec (onto (π x))).symm

/-- The compact connected fiber maximum principle and the psh descent theorem. -/
structure Descent (p : Projection S T) : Prop where
  fiber : ∀ v, S.psh v → ∀ x z, p.map x = p.map z → v x = v z
  pushPsh : ∀ w, S.psh (w ∘ p.map) → T.psh w

theorem descent_iff (p : Projection S T) (D : Descent p) :
    T.HasPsh ↔ S.HasPsh := by
  refine ⟨p.pull, ?_⟩
  rintro ⟨v, hv, he⟩
  obtain ⟨w, hw⟩ := factor p.onto v (D.fiber v hv)
  rw [hw] at hv he
  exact ⟨w, D.pushPsh w hv, p.pushEx he⟩

/-! ## The scalar identity (5.1) and Stokes cancellation in Lemma 5.2. -/

section Coefficients

variable {K : Type} [Lean.Grind.CommRing K]

/-- In a unitary frame the off-diagonal entry is b+ic. -/
structure Levi (K : Type) where
  a : K
  b : K
  c : K
  d : K

def Levi.squared (h : Levi K) : K :=
  h.a * h.a + h.d * h.d + 2 * (h.b * h.b + h.c * h.c)

def Levi.wedge (h : Levi K) : K :=
  2 * (h.a * h.d - (h.b * h.b + h.c * h.c))

theorem primitiveCoefficient (h : Levi K) (traceZero : h.a + h.d = 0) :
    h.wedge = -h.squared := by
  calc
    h.wedge = (h.a + h.d) * (h.a + h.d) - h.squared := by
      unfold Levi.wedge Levi.squared
      grind
    _ = -h.squared := by rw [traceZero]; grind

/-- On the boundary, coefficients x,y,z belong to α and u,v,w to db.
The expression is the coefficient of (b α) ∧ (db ∧ α) when dα = 0. -/
structure CollarJet (K : Type) where
  b : K
  x : K
  y : K
  z : K
  u : K
  v : K
  w : K

def CollarJet.density (j : CollarJet K) : K :=
  j.b * j.x * (j.v * j.z - j.w * j.y) +
  j.b * j.y * (j.w * j.x - j.u * j.z) +
  j.b * j.z * (j.u * j.y - j.v * j.x)

theorem stokesCancellation (j : CollarJet K) : j.density = 0 := by
  unfold CollarJet.density
  grind

/-- Given the trace equation and Stokes formula, the entire Levi form
vanishes. The implication from zero squared integral to pointwise
vanishing is the positivity and continuity input for this particular form. -/
theorem annulusVanishing {D F : Type} (h : D → Levi K) (jet : F → CollarJet K)
    (volume : (D → K) → K) (boundary : (F → K) → K)
    (traceZero : ∀ x, (h x).a + (h x).d = 0)
    (stokes : volume (fun x => (h x).wedge) = boundary (fun y => (jet y).density))
    (integralNeg : ∀ f : D → K, volume (fun x => -f x) = -volume f)
    (zeroBoundary : boundary (fun _ => 0) = 0)
    (definite : volume (fun x => (h x).squared) = 0 →
      ∀ x, h x = ⟨0, 0, 0, 0⟩) : ∀ x, h x = ⟨0, 0, 0, 0⟩ := by
  have hi : (fun x => (h x).wedge) = (fun x => -(h x).squared) :=
    funext (fun x => primitiveCoefficient _ (traceZero x))
  have hb : (fun y => (jet y).density) = (fun _ => 0) :=
    funext (fun y => stokesCancellation (jet y))
  rw [hi, hb, zeroBoundary, integralNeg (fun x => (h x).squared)] at stokes
  apply definite
  grind

end Coefficients

/-! ## Lemma 5.2. Growth and pluriharmonicity away from the collars. -/

/-- Use natural numbers for the height of the finite values of v, e.g.
`floor(max(v+2,0))`. Index 0 represents the central region before the
first collar. Assumptions on the patched function are local or per shell. -/
structure Patches {X R : Type} [LT R] (S : Space X R) (E : X → Prop)
    (ph : (X → R) → X → Prop) where
  v : X → R
  psh : S.psh v
  smooth : S.smooth v
  K : Nat → X → Prop
  compact : ∀ n, S.compact (K n)
  height : R → Nat
  mono : ∀ r s, r < s → height r ≤ height s
  base : Nat → Nat
  step : ∀ n, base n + 1 ≤ base (n+1)
  shell : X → Nat
  outside : ∀ n x, ¬ K n x → n ≤ shell x
  bound : ∀ x, base (shell x) ≤ height (v x)
  collar : Nat → X → Prop
  avoids : ∀ n x, E x → ¬ collar n x
  away : ∀ x, (∀ n, ¬ collar n x) → ph v x

variable {E : X → Prop} {ph : (X → R) → X → Prop}

theorem Patches.growth (p : Patches S E ph) (n : Nat) : n ≤ p.base n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.le_trans (Nat.succ_le_succ ih) (p.step n)

theorem Patches.exhausts (p : Patches S E ph) : S.Exhausts p.v := by
  intro c
  refine ⟨_, p.compact (p.height c + 1), ?_⟩
  intro x hx
  apply Classical.byContradiction
  intro hout
  have h₁ := p.outside (p.height c + 1) x hout
  have h₂ := p.growth (p.shell x)
  have h₃ := p.bound x
  have h₄ := p.mono _ _ hx
  omega

theorem Patches.adapted (p : Patches S E ph) :
    S.HasAdapted (fun u => ∀ x, E x → ph u x) :=
  ⟨p.v, p.psh, p.smooth, p.exhausts, fun x hx => p.away x (fun n => p.avoids n x hx)⟩

/-! ## Theorem 5.1, Case 1. Convergence of the error and regular levels. -/

def Small (positive : R → Prop) (a : Nat → R) : Prop :=
  ∀ ε, positive ε → ∃ N : Nat, ∀ n, N ≤ n → a n < ε

/-- The two summands bound the mixed integral and the boundary error.
Typical terms are 2C ‖ddᶜAⱼ/dV‖∞ and C' hⱼ. -/
structure Energy (R : Type) [LT R] where
  positive : R → Prop
  plus : R → R → R
  half : ∀ ε, positive ε → ∃ δ, positive δ ∧ ∀ a b, a < δ → b < δ → plus a b < ε
  mixed : Nat → R
  boundary : Nat → R
  normSq : Nat → R
  mixedSmall : Small positive mixed
  boundarySmall : Small positive boundary
  upper : ∀ n ε, plus (mixed n) (boundary n) < ε → normSq n < ε

theorem Energy.small (e : Energy R) : Small e.positive e.normSq := by
  intro ε hε
  obtain ⟨δ, hδ, half⟩ := e.half ε hε
  obtain ⟨M, hm⟩ := e.mixedSmall δ hδ
  obtain ⟨N, hn⟩ := e.boundarySmall δ hδ
  refine ⟨M + N, ?_⟩
  intro n h
  exact e.upper n ε (half _ _ (hm n (by omega)) (hn n (by omega)))

section Estimates

variable {K : Type} [Lean.Grind.CommRing K] [LE K]

/-- The elementary order laws used on the finite real scalars. -/
structure EstimateOrder (K : Type) [Lean.Grind.CommRing K] [LE K] : Prop where
  refl : ∀ a : K, a ≤ a
  trans : ∀ a b c : K, a ≤ b → b ≤ c → a ≤ c
  add : ∀ a b c d : K, a ≤ b → c ≤ d → a + c ≤ b + d
  neg : ∀ a b : K, a ≤ b → -b ≤ -a
  mul : ∀ a b c : K, 0 ≤ a → b ≤ c → a * b ≤ a * c

/-- Pass from h times the coarea integral bounded by D to the lower
bound on the boundary integral. The input ε = h² avoids any division. -/
theorem boundaryEstimate (ord : EstimateOrder K) (C D h ε length edge : K)
    (square : ε = h * h) (sign : 0 ≤ C * h) (coarea : h * length ≤ D)
    (stokesLower : -(C * ε * length) ≤ edge) :
    -(C * D * h) ≤ edge := by
  have main := ord.mul _ _ _ sign coarea
  have left : C * ε * length = C * h * (h * length) := by rw [square]; grind
  have right : C * D * h = C * h * D := by grind
  rw [← left, ← right] at main
  exact ord.trans _ _ _ (ord.neg _ _ main) stokesLower

/-- A2 denotes the integral of A∧A, cross the doubled mixed term, and
edge the integral of (ddᶜu)². This is the scalar estimate on page 19. -/
theorem primitiveError (ord : EstimateOrder K)
    (A2 cross edge normSq limitMix limitEdge : K)
    (identity : normSq = -A2 + cross - edge)
    (positive : 0 ≤ A2) (mixed : cross ≤ limitMix) (lower : -limitEdge ≤ edge) :
    normSq ≤ limitMix + limitEdge := by
  have upper := ord.add _ _ _ _ (ord.add _ _ _ _ (ord.neg _ _ positive) mixed)
    (ord.neg _ _ lower)
  have l : -A2 + cross + -edge = normSq := by rw [identity]; grind
  have r : -(0 : K) + limitMix + -(-limitEdge) = limitMix + limitEdge := by grind
  rw [l, r] at upper
  exact upper

/-- A pointwise comparison followed by the submean inequality.
Here r = ρ(x), M = sup_B ρ, and pos denotes the positive part. -/
theorem meanGap {D : Type} (ord : EstimateOrder K) (average : (D → K) → K)
    (pos : K → K) (ρ : D → K) (c r M : K) (atBoundary : c ≤ r)
    (submean : r ≤ average ρ) (upper : ∀ y, ρ y ≤ M) (center : r ≤ M)
    (posBound : ∀ a b, a ≤ b → 0 ≤ b → pos a ≤ b)
    (monotone : (∀ y, pos (c - ρ y) ≤ M - ρ y) →
      average (fun y => pos (c - ρ y)) ≤ average (fun y => M - ρ y))
    (linear : average (fun y => M - ρ y) = M - average ρ) :
    average (fun y => pos (c - ρ y)) ≤ M - r := by
  have subMono : ∀ a b d e : K, a ≤ b → e ≤ d → a - d ≤ b - e := by
    intro a b d e ha hd
    have h := ord.add _ _ _ _ ha (ord.neg _ _ hd)
    rw [show a + -d = a - d by grind, show b + -e = b - e by grind] at h
    exact h
  have point : ∀ y, pos (c - ρ y) ≤ M - ρ y := by
    intro y
    apply posBound
    · exact subMono _ _ _ _ (ord.trans _ _ _ atBoundary center) (ord.refl _)
    · have h := subMono _ _ _ _ (upper y) (ord.refl (ρ y))
      rw [show ρ y - ρ y = 0 by grind] at h
      exact h
  have h := monotone point
  rw [linear] at h
  exact ord.trans _ _ _ h (subMono _ _ _ _ (ord.refl _) submean)

end Estimates

/-- Numerical data of the regular level domains Uⱼ, with all integrations
and the choice of levels left to the analytic input. -/
structure CoareaData (K : Type) [Lean.Grind.CommRing K] [LE K] [LT K] where
  ord : EstimateOrder K
  compare : ∀ a b c : K, a ≤ b → b < c → a < c
  positive : K → Prop
  half : ∀ ε, positive ε → ∃ δ, positive δ ∧ ∀ a b, a < δ → b < δ → a + b < ε
  C : K
  D : K
  h : Nat → K
  eps : Nat → K
  length : Nat → K
  edge : Nat → K
  A2 : Nat → K
  cross : Nat → K
  normSq : Nat → K
  mixedBound : Nat → K
  square : ∀ n, eps n = h n * h n
  sign : ∀ n, 0 ≤ C * h n
  coarea : ∀ n, h n * length n ≤ D
  edgeLower : ∀ n, -(C * eps n * length n) ≤ edge n
  identity : ∀ n, normSq n = -A2 n + cross n - edge n
  nonnegative : ∀ n, 0 ≤ A2 n
  mixed : ∀ n, cross n ≤ mixedBound n
  mixedSmall : Small positive mixedBound
  bandSmall : Small positive (fun n => C * D * h n)

theorem CoareaData.small {K : Type} [Lean.Grind.CommRing K] [LE K] [LT K]
    (d : CoareaData K) : Small d.positive d.normSq := by
  have upper : ∀ n, d.normSq n ≤ d.mixedBound n + d.C * d.D * d.h n := by
    intro n
    have hb := boundaryEstimate d.ord d.C d.D (d.h n) (d.eps n) (d.length n)
      (d.edge n) (d.square n) (d.sign n) (d.coarea n) (d.edgeLower n)
    exact primitiveError d.ord _ _ _ _ _ _ (d.identity n) (d.nonnegative n) (d.mixed n) hb
  let e : Energy K := {
    positive := d.positive
    plus := fun a b => a + b
    half := d.half
    mixed := d.mixedBound
    boundary := fun n => d.C * d.D * d.h n
    normSq := d.normSq
    mixedSmall := d.mixedSmall
    boundarySmall := d.bandSmall
    upper := fun n ε => d.compare _ _ ε (upper n)
  }
  exact e.small

/-- Separate the finite scalars of the estimates from the extended
exhaustion values. No ring structure on the latter is needed. -/
structure AnalysisStage where
  K : Type
  algebra : Lean.Grind.CommRing K
  le : LE K
  lt : LT K
  data : @CoareaData K algebra le lt

def AnalysisStage.TendsToZero (e : AnalysisStage) : Prop :=
  @Small e.K e.lt
    (@CoareaData.positive e.K e.algebra e.le e.lt e.data)
    (@CoareaData.normSq e.K e.algebra e.le e.lt e.data)

theorem AnalysisStage.small (e : AnalysisStage) : e.TendsToZero :=
  @CoareaData.small e.K e.algebra e.le e.lt e.data

omit [LT R] in
/-- Eventually an injective sequence avoids every member of a finite list. -/
theorem avoidFinite (s : Nat → R) (inj : ∀ i j, s i = s j → i = j)
    (bad : List R) : ∃ m : Nat, ∀ n : Nat, m ≤ n → s n ∉ bad := by
  induction bad with
  | nil => exact ⟨0, fun _ _ => by simp⟩
  | cons a rest ih =>
    obtain ⟨m, hm⟩ := ih
    by_cases h : ∃ k, s k = a
    · obtain ⟨k, hk⟩ := h
      refine ⟨m + k + 1, ?_⟩
      intro n hn hmem
      rcases List.mem_cons.mp hmem with ha | htail
      · have hnk := inj n k (ha.trans hk.symm)
        omega
      · exact hm n (by omega) htail
    · refine ⟨m, ?_⟩
      intro n hn hmem
      rcases List.mem_cons.mp hmem with ha | htail
      · exact h ⟨n, ha⟩
      · exact hm n hn htail

/-- `Good Q B` means B is the boundary of an admissible domain enclosing Q.
Sard's theorem and the negative potential provide candidate levels. The list
of exceptional values is allowed to be empty, e.g. for the smooth theorem. -/
structure Levels {X R : Type} (E Q : X → Prop) (Good : (X → Prop) → (X → Prop) → Prop) where
  u : X → R
  U : X → Prop
  bad : List R
  exceptional : ∀ x, E x → U x → u x ∈ bad
  s : Nat → R
  distinct : ∀ i j, s i = s j → i = j
  B : Nat → X → Prop
  regular : ∀ n, Good Q (B n)
  level : ∀ n x, B n x → U x ∧ u x = s n

omit [LT R] in
theorem Levels.avoid {Q : X → Prop} {Good : (X → Prop) → (X → Prop) → Prop}
    (l : Levels (R := R) E Q Good) :
    ∃ B, Good Q B ∧ ∀ x, E x → ¬ B x := by
  obtain ⟨n, hn⟩ := avoidFinite l.s l.distinct l.bad
  refine ⟨_, l.regular n, ?_⟩
  intro x hx hb
  obtain ⟨hu, heq⟩ := l.level n x hb
  apply hn n (Nat.le_refl n)
  rw [← heq]
  exact l.exceptional x hx hu

/-! ## Theorem 5.1, Case 2. Curve currents and separation. -/

/-- A nonempty finite sum of positive multiples of curve currents.
Zero coefficients have been discarded. -/
inductive SumOf {J : Type} (atom : J → Prop) (plus : J → J → J) : J → Prop where
  | single (a : J) : atom a → SumOf atom plus a
  | join (a b : J) : SumOf atom plus a → SumOf atom plus b → SumOf atom plus (plus a b)

structure Cone (J : Type) (feasible : Prop) where
  test : J → Prop
  curve : J → Prop
  plus : J → J → J
  positive : J → Prop
  support : ∀ j, test j → SumOf curve plus j
  curveMass : ∀ j, curve j → positive j
  additive : ∀ j k, positive j → positive k → positive (plus j k)
  separation : (∀ j, test j → positive j) → feasible

theorem Cone.solve {J : Type} {feasible : Prop} (c : Cone J feasible) : feasible := by
  apply c.separation
  intro j hj
  have hp := c.support j hj
  clear hj
  induction hp with
  | single a ha => exact c.curveMass a ha
  | join a b _ _ h₁ h₂ => exact c.additive a b h₁ h₂

/-- The substantial analytic inputs are displayed here. `zero V` means that
0 belongs to the closure of the normalized test set for V. `theta Q` means
that the strictly positive smooth correction exists near the enlarged Q. -/
structure Separation {X R : Type} [LT R] (S : Space X R) (E : X → Prop)
    (ph : (X → R) → X → Prop) (HC : Prop) where
  Domain : Type
  zero : Domain → Prop
  strict : Domain → Prop
  separate : ∀ V, ¬ zero V → strict V
  J : Type
  theta : (X → Prop) → Prop
  cone : (∀ V, strict V) → ∀ Q, S.compact Q → Cone J (theta Q)
  oneConvex : (X → Prop) → Prop
  sardStrong : ∀ Q, S.compact Q → theta Q → oneConvex Q
  unionConvex : (∀ Q, S.compact Q → oneConvex Q) → HC
  Good : (X → Prop) → (X → Prop) → Prop
  estimates : ∀ V, zero V → ∀ Q, S.compact Q → AnalysisStage
  potential : ∀ V (h : zero V) Q (k : S.compact Q),
    (estimates V h Q k).TendsToZero → Levels (R := R) E Q Good
  patch : (∀ Q, S.compact Q → ∃ B, Good Q B ∧ ∀ x, E x → ¬ B x) → Patches S E ph

theorem Separation.alternative {HC : Prop} (d : Separation S E ph HC) :
    HC ∨ S.HasAdapted (fun u => ∀ x, E x → ph u x) := by
  by_cases h : ∃ V, d.zero V
  · obtain ⟨V, hV⟩ := h
    right
    have levels : ∀ Q, S.compact Q → ∃ B, d.Good Q B ∧ ∀ x, E x → ¬ B x := by
      intro Q k
      exact (d.potential V hV Q k (d.estimates V hV Q k).small).avoid
    exact (d.patch levels).adapted
  · left
    have hs : ∀ V, d.strict V := fun V => d.separate V (fun hv => h ⟨V, hv⟩)
    exact d.unionConvex (fun Q k => d.sardStrong Q k (d.cone hs Q k).solve)

theorem smoothSurface (HC : Prop) (ph : (X → R) → X → Prop)
    (constant : ∃ u, S.psh u ∧ S.smooth u) (remmert : HC → S.HasSmooth)
    (data : ¬ S.compact (fun _ => True) → S.HasPsh →
      Separation S (fun _ => False) ph HC) (h : S.HasPsh) : S.HasSmooth := by
  by_cases k : S.compact (fun _ => True)
  · obtain ⟨u, hu, hs⟩ := constant
    exact ⟨u, hu, hs, on_compact k u⟩
  · rcases (data k h).alternative with hc | ⟨u, hu, hs, he, _⟩
    · exact remmert hc
    · exact ⟨u, hu, hs, he⟩

/-! ## Lemma 5.3. Delete closed disagreement sets, glue, and descend. -/

def safeCore {n : Nat} (W : Fin n → X → Prop) (bad : Fin n → Fin n → X → Prop)
    (x : X) : Prop :=
  (∃ i, W i x) ∧ ∀ i j, ¬ bad i j x

def shrink (π : X → Y) (N : X → Prop) (y : Y) : Prop :=
  ∀ x, π x = y → N x

/-- Local holomorphic functions include the real constant a. Their real
parts equal v on the smaller chart. A closed set bad i j contains all
disagreement on that overlap and is disjoint from the central fiber. -/
structure Primitives (π : X → Y) (p : Y) (v : X → R)
    (localReal : (Y → R) → Y → Prop) where
  C : Type
  zero : C
  re : C → R
  n : Nat
  W : Fin n → X → Prop
  f : Fin n → X → C
  bad : Fin n → Fin n → X → Prop
  cover : ∀ x, π x = p → ∃ i, W i x
  normalized : ∀ x, π x = p → ∀ i j, ¬ bad i j x
  overlap : ∀ i j x, W i x → W j x → ¬ bad i j x → f i x = f j x
  realPart : ∀ i x, W i x → re (f i x) = v x
  openX : (X → Prop) → Prop
  openY : (Y → Prop) → Prop
  coreOpen : openX (safeCore W bad)
  properClosed : ∀ N, openX N → openY (shrink π N)
  hol : (Y → Prop) → (Y → C) → Prop
  pushHol : ∀ B (F : X → C), openY B → (∀ x, B (π x) → ∃ i, W i x) →
    (∀ i x, B (π x) → W i x → F x = f i x) →
    ∃ g, hol B g ∧ ∀ x, B (π x) → g (π x) = F x
  toLocal : ∀ B g (w : Y → R), openY B → B p → hol B g →
    (∀ y, B y → re (g y) = w y) → localReal w p

omit [LT R] in
theorem Primitives.descend {π : X → Y} {p : Y} {v : X → R}
    {localReal : (Y → R) → Y → Prop} (d : Primitives π p v localReal)
    (onto : ∀ y, ∃ x, π x = y) (w : Y → R) (hw : v = w ∘ π) :
    localReal w p := by
  classical
  let N := safeCore d.W d.bad
  let B := shrink π N
  have op : d.openY B := d.properClosed N d.coreOpen
  have bp : B p := fun x hx => ⟨d.cover x hx, d.normalized x hx⟩
  have inc : ∀ x, B (π x) → N x := fun x h => h x rfl
  let F : X → d.C := fun x =>
    if h : ∃ i, d.W i x then d.f (Classical.choose h) x else d.zero
  have matchesChart : ∀ i x, B (π x) → d.W i x → F x = d.f i x := by
    intro i x h hx
    have hc := (inc x h).1
    unfold F
    rw [dif_pos hc]
    exact d.overlap _ _ _ (Classical.choose_spec hc) hx ((inc x h).2 _ _)
  obtain ⟨g, hg, hgF⟩ := d.pushHol B F op (fun x h => (inc x h).1) matchesChart
  refine d.toLocal B g w op bp hg ?_
  intro y hy
  obtain ⟨x, rfl⟩ := onto y
  obtain ⟨i, hi⟩ := (inc x hy).1
  rw [hgF x hy, matchesChart i x hy hi, d.realPart i x hi]
  exact congrArg (fun u : X → R => u x) hw

/-! ## Holomorphic hulls under a good resolution. -/

/-- Tests are the absolute values of holomorphic functions. -/
def hull (tests : (X → R) → Prop) (K : X → Prop) (x : X) : Prop :=
  ∀ f, tests f → ∀ b, (∀ z, K z → ¬ b < f z) → ¬ b < f x

def HolConvex (S : Space X R) (tests : (X → R) → Prop) : Prop :=
  ∀ K, S.compact K → S.compact (hull tests K)

structure Functions (π : X → Y) (A : (X → R) → Prop) (B : (Y → R) → Prop) : Prop where
  pull : ∀ g, B g → A (g ∘ π)
  push : ∀ f, A f → ∃ g, B g ∧ f = g ∘ π

variable {A : (X → R) → Prop} {B : (Y → R) → Prop}

theorem hull_preimage (p : Projection S T) (f : Functions p.map A B)
    (K : Y → Prop) (x : X) :
    hull A (fun z => K (p.map z)) x ↔ hull B K (p.map x) := by
  constructor
  · intro h g hg b hb
    exact h _ (f.pull g hg) b (fun z hz => hb (p.map z) hz)
  · intro h u hu b hb
    obtain ⟨g, hg, rfl⟩ := f.push u hu
    apply h g hg b
    intro y hy
    obtain ⟨z, rfl⟩ := p.onto y
    exact hb z hy

theorem convexDescent (p : Projection S T) (f : Functions p.map A B)
    (hc : HolConvex S A) : HolConvex T B := by
  intro K hK
  let L := hull A (fun x => K (p.map x))
  have eq : imageSet p.map L = hull B K := by
    funext y
    apply propext
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hull_preimage p f K x).mp hx
    · intro hy
      obtain ⟨x, rfl⟩ := p.onto y
      exact ⟨x, (hull_preimage p f K x).mpr hy, rfl⟩
  rw [← eq]
  exact p.imageCompact L (hc _ (p.proper K hK))

/-- The Remmert reduction and the local flattening constructions.
We only need that the modified function dominates the old one, expressed
by inclusion of strict sublevels. -/
structure Flattening {Y R : Type} [LT R] (T : Space Y R) (adapted : (Y → R) → Prop) where
  Z : Type
  base : Space Z R
  q : Projection T base
  old : Z → R
  newFun : Z → R
  exhaust : base.Exhausts old
  increase : ∀ z c, newFun z < c → old z < c
  psh : base.psh newFun
  smooth : base.smooth newFun
  localForm : adapted (newFun ∘ q.map)

theorem Flattening.result {adapted : (Y → R) → Prop} (d : Flattening T adapted) :
    T.HasAdapted adapted := by
  have he : d.base.Exhausts d.newFun :=
    sublevels _ _ d.exhaust (fun c => ⟨c, fun z => d.increase z c⟩)
  exact ⟨_, d.q.pullPsh _ d.psh, d.q.pullSmooth _ d.smooth, d.q.pullEx he, d.localForm⟩

def Adapted (sing : Y → Prop) (localReal : (Y → R) → Y → Prop) (w : Y → R) : Prop :=
  ∀ y, sing y → localReal w y

/-- Inputs for a good resolution, separate from those for all resolutions. -/
structure NormalData {X Y R : Type} [LT R] {S : Space X R} {T : Space Y R}
    (p : Projection S T) (sing : Y → Prop) (localReal : (Y → R) → Y → Prop) where
  ph : (X → R) → X → Prop
  testsX : (X → R) → Prop
  testsY : (Y → R) → Prop
  functions : Functions p.map testsX testsY
  compactConvex : S.compact (fun _ => True) → HolConvex S testsX
  branches : ¬ S.compact (fun _ => True) → S.HasPsh →
    Separation S (fun x => sing (p.map x)) ph (HolConvex S testsX)
  flatten : HolConvex T testsY → Flattening T (Adapted sing localReal)
  localData : ∀ v y, sing y → (∀ x, p.map x = y → ph v x) →
    Primitives p.map y v localReal
  smoothDescent : ∀ w, S.smooth (w ∘ p.map) → Adapted sing localReal w → T.smooth w

theorem regularize (p : Projection S T) (D : Descent p)
    {sing : Y → Prop} {localReal : (Y → R) → Y → Prop}
    (d : NormalData p sing localReal) (h : T.HasPsh) :
    T.HasAdapted (Adapted sing localReal) := by
  have alt : HolConvex S d.testsX ∨
      S.HasAdapted (fun v => ∀ x, sing (p.map x) → d.ph v x) := by
    by_cases k : S.compact (fun _ => True)
    · exact Or.inl (d.compactConvex k)
    · exact (d.branches k (p.pull h)).alternative
  rcases alt with hc | ⟨v, hv, hs, he, hph⟩
  · exact (d.flatten (convexDescent p d.functions hc)).result
  · obtain ⟨w, hw⟩ := factor p.onto v (D.fiber v hv)
    have ha : Adapted sing localReal w := by
      intro y hy
      have hnear : ∀ x, p.map x = y → d.ph v x := by
        intro x hx
        apply hph
        rw [hx]
        exact hy
      exact (d.localData v y hy hnear).descend p.onto w hw
    rw [hw] at hv hs he
    exact ⟨w, D.pushPsh _ hv, d.smoothDescent w hs ha, p.pushEx he, ha⟩

/-- Theorem 1.3 relative to an indexed family of resolutions including a
good resolution g. The last clause works for every index, for the same w. -/
theorem normalSurface {I : Type} {X : I → Type} {S : (i : I) → Space (X i) R}
    (p : ∀ i, Projection (S i) T) (D : ∀ i, Descent (p i)) (g : I)
    (sing : Y → Prop) (localReal : (Y → R) → Y → Prop)
    (d : NormalData (p g) sing localReal) :
    (T.HasPsh ↔ ∃ i, (S i).HasPsh) ∧
    (T.HasPsh ↔ T.HasAdapted (Adapted sing localReal)) ∧
    (∀ w, T.psh w → T.smooth w → T.Exhausts w → ∀ i,
      (S i).psh (w ∘ (p i).map) ∧ (S i).smooth (w ∘ (p i).map) ∧
      (S i).Exhausts (w ∘ (p i).map)) := by
  refine ⟨⟨fun h => ⟨g, (p g).pull h⟩, ?_⟩, ⟨regularize (p g) (D g) d, ?_⟩, ?_⟩
  · rintro ⟨i, hi⟩
    exact (descent_iff (p i) (D i)).mpr hi
  · rintro ⟨w, hw, _, he, _⟩
    exact ⟨w, hw, he⟩
  · intro w hw hs he i
    exact (p i).pullRegular hw hs he

/-! ## Proposition 5.4. Independent obstructions on the two nodal examples. -/

def Escapes (S : Space X R) (seq : Nat → X) : Prop :=
  ∀ K, S.compact K → ∃ n, ¬ K (seq n)

theorem no_exhaustion_on_orbit (seq : Nat → X) (esc : Escapes S seq)
    (upper : ∀ r : R, ∃ c, r < c) (v : X → R) (a : R) (flat : ∀ n, v (seq n) = a) :
    ¬ S.Exhausts v := by
  intro he
  obtain ⟨c, hc⟩ := upper a
  obtain ⟨K, hK, hk⟩ := he c
  obtain ⟨n, hout⟩ := esc K hK
  exact hout (hk (seq n) (by rw [flat n]; exact hc))

/-- For λ = 2 the orbit is 1, 2, 4, ... in the fiber over ν(z). -/
theorem nodalOrbit {Z W : Type} (q : Z → W → Y) (a b z : Z) (orbit : Nat → W)
    (identify : ∀ n, q a (orbit n) = q b (orbit (n+1)))
    (esc : Escapes T (fun n => q z (orbit n)))
    (upper : ∀ r : R, ∃ c, r < c)
    (maxPrinciple : ∀ v, T.psh v → ∀ i j w, v (q i w) = v (q j w))
    (resolution : Projection S T → Prop) (p : Projection S T)
    (hres : resolution p) (upstairs : S.HasSmooth) :
    (∃ p' : Projection S T, resolution p' ∧ S.HasPsh) ∧ ¬ T.HasPsh := by
  obtain ⟨u, hu, _, heu⟩ := upstairs
  refine ⟨⟨p, hres, u, hu, heu⟩, ?_⟩
  rintro ⟨v, hv, he⟩
  have flat : ∀ n, v (q z (orbit n)) = v (q z (orbit 0)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      calc
        v (q z (orbit (n+1))) = v (q b (orbit (n+1))) := maxPrinciple v hv _ _ _
        _ = v (q a (orbit n)) := congrArg v (identify n).symm
        _ = v (q z (orbit n)) := maxPrinciple v hv _ _ _
        _ = v (q z (orbit 0)) := ih
  exact no_exhaustion_on_orbit _ esc upper v _ flat he

/-- For λ = 1 the restriction to the closed singular line would attain
a minimum and be harmonic. The conclusion allows a smooth psh exhaustion. -/
theorem singularLine {W : Type} (ι : W → Y) (A : (Y → R) → Prop)
    (harmonic : (W → R) → Prop) (orbit : Nat → W)
    (esc : Escapes T (fun n => ι (orbit n)))
    (upper : ∀ r : R, ∃ c, r < c)
    (restrict : ∀ v, A v → harmonic (v ∘ ι))
    (attain : ∀ v, T.smooth v → T.Exhausts v → ∃ z, ∀ w, ¬ v (ι w) < v (ι z))
    (minimum : ∀ f, harmonic f → ∀ z, (∀ w, ¬ f w < f z) → ∀ w, f w = f z)
    (squareNorm : T.HasSmooth) : T.HasPsh ∧ ¬ T.HasAdapted A := by
  obtain ⟨u, hu, _, heu⟩ := squareNorm
  refine ⟨⟨u, hu, heu⟩, ?_⟩
  rintro ⟨v, _, hs, he, ha⟩
  obtain ⟨z, hz⟩ := attain v hs he
  have flat := minimum _ (restrict v ha) z hz
  exact no_exhaustion_on_orbit _ esc upper v (v (ι z)) (fun n => flat (orbit n)) he

/-! ## Remark 5.1. Flattening above a compact singular locus. -/

/-- Here V is a neighborhood of the singular locus. The input `extend`
is the elementary local gluing rule for a function constant on V and
smooth psh on the isomorphism locus. No normality of the target is used. -/
theorem compactSingular (p : Projection S T) (V : Y → Prop) (zero : R)
    (v : X → R) (χ : R → R)
    (he : S.Exhausts v) (hχ : S.psh (χ ∘ v) ∧ S.smooth (χ ∘ v))
    (grows : ∀ c, ∃ b, ∀ t, χ t < c → t < b)
    (flat : ∀ x, V (p.map x) → χ (v x) = zero)
    (off : ∀ x z, p.map x = p.map z → ¬ V (p.map x) → x = z)
    (extend : ∀ w, S.psh (w ∘ p.map) → S.smooth (w ∘ p.map) →
      (∀ y, V y → w y = zero) → T.psh w ∧ T.smooth w) :
    T.HasAdapted (fun w => ∀ y, V y → w y = zero) := by
  have e : S.Exhausts (χ ∘ v) := by
    apply sublevels v _ he
    intro c
    obtain ⟨b, hb⟩ := grows c
    exact ⟨b, fun x => hb (v x)⟩
  have compat : ∀ x z, p.map x = p.map z → (χ ∘ v) x = (χ ∘ v) z := by
    intro x z hx
    by_cases h : V (p.map x)
    · have hz : V (p.map z) := hx ▸ h
      exact (flat x h).trans (flat z hz).symm
    · exact congrArg (χ ∘ v) (off x z hx h)
  obtain ⟨w, hw⟩ := factor p.onto _ compat
  have vanishes : ∀ y, V y → w y = zero := by
    intro y hy
    obtain ⟨x, rfl⟩ := p.onto y
    have eq : χ (v x) = w (p.map x) := congrArg (fun u : X → R => u x) hw
    exact eq.symm.trans (flat x hy)
  rw [hw] at hχ e
  obtain ⟨hpsh, hs⟩ := extend w hχ.1 hχ.2 vanishes
  exact ⟨w, hpsh, hs, p.pushEx e, vanishes⟩

end ChenXiao.Surface
