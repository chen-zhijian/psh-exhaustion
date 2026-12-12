import Std

/-!
# Chen–Xiao, §4. Proper modifications and the opposite-order construction

The topological and cycle arguments below are generic. `Descent` lists the
analytic closure laws for the chosen regularity class. `BlowupAt` lists the
local complex-geometric data still needed from a theory of blowups.
-/

namespace ChenXiao.Modification

/-! ## Compact sublevels -/

/-- Only the topological operations used in this section are recorded. -/
structure Space (X : Type) where
  opened : (X → Prop) → Prop
  compact : (X → Prop) → Prop
  emptyCompact : compact (fun _ => False)
  pointCompact : ∀ x, compact (fun y => y = x)
  unionCompact : ∀ {U V}, compact U → compact V → compact (fun x => U x ∨ V x)
  diffOpen : ∀ {K D}, compact K → opened D → compact (fun x => K x ∧ ¬ D x)
  complementOpen : ∀ {K}, compact K → opened (fun x => ¬ K x)
  thicken : ∀ {K}, compact K → ∃ U C, opened U ∧ compact C ∧
    (∀ x, K x → U x) ∧ (∀ x, U x → C x)

variable {X Y Z R : Type}

def image (f : Y → X) (V : Y → Prop) (x : X) : Prop := ∃ y, V y ∧ f y = x

structure ProperOnto (t : Space Y) (s : Space X) (f : Y → X) : Prop where
  surj : ∀ x, ∃ y, f y = x
  continuous : ∀ {U}, s.opened U → t.opened (fun y => U (f y))
  precompact : ∀ {K}, s.compact K → t.compact (fun y => K (f y))
  imageCompact : ∀ {C}, t.compact C → s.compact (image f C)

theorem ProperOnto.comp {s : Space X} {t : Space Y} {r : Space Z}
    {f : Y → X} {g : Z → Y} (hf : ProperOnto t s f) (hg : ProperOnto r t g) :
    ProperOnto r s (fun z => f (g z)) where
  surj := by
    intro x
    obtain ⟨y, hy⟩ := hf.surj x
    obtain ⟨z, hz⟩ := hg.surj y
    exact ⟨z, by rw [hz, hy]⟩
  continuous := fun h => hg.continuous (hf.continuous h)
  precompact := fun h => hg.precompact (hf.precompact h)
  imageCompact := by
    intro C hC
    have h : image (fun z => f (g z)) C = image f (image g C) := by
      funext x
      apply propext
      constructor
      · rintro ⟨z, hz, e⟩
        exact ⟨g z, ⟨z, hz, rfl⟩, e⟩
      · rintro ⟨y, ⟨z, hz, e⟩, hy⟩
        exact ⟨z, hz, (congrArg f e).trans hy⟩
    rw [h]
    exact hf.imageCompact (hg.imageCompact hC)

def Exhausts [LE R] (s : Space X) (u : X → R) : Prop :=
  ∀ a, s.compact (fun x => u x ≤ a)

def Admits [LE R] (s : Space X) (P : (X → R) → Prop) : Prop :=
  ∃ u, P u ∧ Exhausts s u

/-- Surjectivity gives exact sublevel images, including at exceptional fibers. -/
theorem sublevel_image [LE R] {f : Y → X} (hf : ∀ x, ∃ y, f y = x)
    {u : X → R} {v : Y → R} (h : ∀ y, u (f y) = v y) (a : R) :
    (fun x => u x ≤ a) = image f (fun y => v y ≤ a) := by
  funext x
  apply propext
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hf x
    refine ⟨y, ?_, hy⟩
    change v y ≤ a
    rw [← h y, hy]
    exact hx
  · rintro ⟨y, hy, rfl⟩
    rw [h y]
    exact hy

/-- A section on all of X, with uniqueness of the lifted point away from K.
On K one can choose arbitrary lifts. They do not affect the descended cutoff. -/
structure InverseAway (f : Y → X) (K : X → Prop) where
  inv : X → Y
  right : ∀ x, f (inv x) = x
  left : ∀ y, ¬ K (f y) → inv (f y) = y

def InverseAway.comp {f : Y → X} {g : Z → Y} {K : X → Prop}
    (i : InverseAway f K) (j : InverseAway g (fun y => K (f y))) :
    InverseAway (fun z => f (g z)) K where
  inv := fun x => j.inv (i.inv x)
  right := by
    intro x
    rw [j.right, i.right]
  left := by
    intro z hz
    rw [i.left (g z) hz, j.left z hz]

/-- The inverse image of a closed lower ray under a continuous nondecreasing
unbounded-above real function is empty or another closed lower ray. -/
def RayLaw [LE R] (χ : R → R) : Prop :=
  ∀ a, (∀ r, ¬ χ r ≤ a) ∨ ∃ b, ∀ r, χ r ≤ a ↔ r ≤ b

/-- A weak form of order completeness on the value line. -/
structure ValueLine (R : Type) [LE R] where
  closed : (R → Prop) → Prop
  total : ∀ a b : R, a ≤ b ∨ b ≤ a
  trans : ∀ a b c : R, a ≤ b → b ≤ c → a ≤ c
  maximum : ∀ D, closed D → (∃ r, D r) → (∃ b, ∀ r, D r → r ≤ b) →
    ∃ m, D m ∧ ∀ r, D r → r ≤ m

/-- The cutoff needs only these three properties for compactness. -/
structure CutoffControl [LE R] (l : ValueLine R) (χ : R → R) : Prop where
  closedSublevel : ∀ a, l.closed (fun r => χ r ≤ a)
  monotone : ∀ r s, r ≤ s → χ r ≤ χ s
  escapes : ∀ a, ∃ b, ∀ r, b ≤ r → ¬ χ r ≤ a

theorem CutoffControl.rays [LE R] {l : ValueLine R} {χ : R → R}
    (h : CutoffControl l χ) : RayLaw χ := by
  intro a
  by_cases ha : ∃ r, χ r ≤ a
  · obtain ⟨b, hb⟩ := h.escapes a
    have bound : ∀ r, χ r ≤ a → r ≤ b := by
      intro r hr
      rcases l.total r b with hle | hge
      · exact hle
      · exact False.elim (hb r hge hr)
    obtain ⟨m, hm, hmax⟩ := l.maximum _ (h.closedSublevel a) ha ⟨b, bound⟩
    exact Or.inr ⟨m, fun r => ⟨hmax r, fun hr => l.trans _ _ _ (h.monotone r m hr) hm⟩⟩
  · exact Or.inl (fun r hr => ha ⟨r, hr⟩)

theorem cutoff_exhausts [LE R] {t : Space Y} {F : Y → R} {χ : R → R}
    (hF : Exhausts t F) (hχ : RayLaw χ) : Exhausts t (fun y => χ (F y)) := by
  intro a
  rcases hχ a with he | ⟨b, hb⟩
  · have eq : (fun y => χ (F y) ≤ a) = (fun _ : Y => False) := by
      funext y
      exact propext ⟨he (F y), False.elim⟩
    rw [eq]
    exact t.emptyCompact
  · have eq : (fun y => χ (F y) ≤ a) = (fun y => F y ≤ b) := by
      funext y
      exact propext (hb (F y))
    rw [eq]
    exact hF b

/-- The analytic inputs for Proposition 4.1. P and Q mean "psh of class
R" downstairs and upstairs. The order type of the values is also a parameter.
`admissible` is intended to select smooth nondecreasing convex functions. -/
structure Descent [LE R] (s : Space X) (t : Space Y) (f : Y → X)
    (K : X → Prop) (i : InverseAway f K) (P : (X → R) → Prop)
    (Q : (Y → R) → Prop) where
  zero : R
  line : ValueLine R
  admissible : (R → R) → Prop
  onOpen : (X → Prop) → (X → R) → Prop
  pull : ∀ u, P u → Q (fun y => u (f y))
  bound : ∀ F C, Q F → t.compact C → ∃ c, ∀ y, C y → F y ≤ c
  cutoff : ∀ c, ∃ χ, admissible χ ∧ CutoffControl line χ ∧ ∀ r, r ≤ c → χ r = zero
  compose : ∀ χ F, admissible χ → Q F → Q (fun y => χ (F y))
  offCenter : ∀ F, Q F → onOpen (fun x => ¬ K x) (fun x => F (i.inv x))
  flat : ∀ U u, s.opened U → (∀ x, U x → u x = zero) → onOpen U u
  glue : ∀ U V u, s.opened U → s.opened V → (∀ x, U x ∨ V x) →
    onOpen U u → onOpen V u → P u

variable {s : Space X} {t : Space Y} {f : Y → X} {K : X → Prop}
  {P : (X → R) → Prop} {Q : (Y → R) → Prop}

/-- Proposition 4.1 from the stated analytic closure laws, for each supported
regularity separately. The descent is constructed by flattening near K. -/
theorem invariance [LE R] (hf : ProperOnto t s f) (hK : s.compact K)
    (i : InverseAway f K) (d : Descent s t f K i P Q) :
    Admits t Q ↔ Admits s P := by
  classical
  constructor
  · rintro ⟨F, hF, eF⟩
    obtain ⟨U, C, hU, hC, hKU, hUC⟩ := s.thicken hK
    obtain ⟨c, hc⟩ := d.bound F _ hF (hf.precompact hC)
    obtain ⟨χ, ha, hχ, hzero⟩ := d.cutoff c
    let G := fun x => χ (F (i.inv x))
    have low : ∀ y, U (f y) → χ (F y) = d.zero :=
      fun y hy => hzero _ (hc y (hUC _ hy))
    have flat : ∀ x, U x → G x = d.zero := by
      intro x hx
      exact low (i.inv x) (by rw [i.right]; exact hx)
    have lift : ∀ y, G (f y) = χ (F y) := by
      intro y
      by_cases h : K (f y)
      · exact (flat _ (hKU _ h)).trans (low _ (hKU _ h)).symm
      · unfold G
        rw [i.left y h]
    have cover : ∀ x, U x ∨ ¬ K x := by
      intro x
      by_cases hx : K x
      · exact Or.inl (hKU x hx)
      · exact Or.inr hx
    refine ⟨G, d.glue _ _ _ hU (s.complementOpen hK) cover
      (d.flat U G hU flat) (d.offCenter _ (d.compose χ F ha hF)), ?_⟩
    intro a
    rw [sublevel_image (u := G) (v := fun y => χ (F y)) hf.surj lift a]
    exact hf.imageCompact (cutoff_exhausts eF hχ.rays a)
  · rintro ⟨u, hu, eu⟩
    exact ⟨_, d.pull u hu, fun a => hf.precompact (eu a)⟩

theorem transferGap [LE R] {P' : (X → R) → Prop} {Q' : (Y → R) → Prop}
    (hf : ProperOnto t s f) (hK : s.compact K) (i : InverseAway f K)
    (d : Descent s t f K i P Q) (e : Descent s t f K i P' Q')
    (gap : Admits s P ∧ ¬ Admits s P') : Admits t Q ∧ ¬ Admits t Q' :=
  ⟨(invariance hf hK i d).mpr gap.1,
    fun bad => gap.2 ((invariance hf hK i e).mp bad)⟩

/-! ## The two iterated blowup charts -/

/-- The intersection of w = 0 and uv = w² consists of the two coordinate
directions. The argument applies to homogeneous representatives. -/
theorem crossing_points (mul : R → R → R) (z : R)
    (zeroMul : ∀ a, mul z a = z)
    (noDiv : ∀ a b, mul a b = z → a = z ∨ b = z)
    {u v w : R} (nonzero : ¬ (u = z ∧ v = z ∧ w = z))
    (line : w = z) (conic : mul u v = mul w w) :
    (u ≠ z ∧ v = z ∧ w = z) ∨ (u = z ∧ v ≠ z ∧ w = z) := by
  rw [line, zeroMul] at conic
  rcases noDiv _ _ conic with hu | hv
  · exact Or.inr ⟨hu, fun hv => nonzero ⟨hu, hv, line⟩, line⟩
  · exact Or.inl ⟨fun hu => nonzero ⟨hu, hv, line⟩, hv, line⟩

/-- In the chart (r,z₂,t), the map to W is (rt,z₂,z₂t). On the
first divisor z₂ = 0, the fiber over the crossing splits as two axes.
This is a statement about supports, without the divisor multiplicities. -/
theorem split_support (mul : R → R → R) (z : R)
    (zeroMul : ∀ a, mul z a = z) (mulZero : ∀ a, mul a z = z)
    (noDiv : ∀ a b, mul a b = z → a = z ∨ b = z) (r s' t' : R) :
    (mul r t' = z ∧ s' = z ∧ mul s' t' = z) ↔
    (r = z ∧ s' = z) ∨ (t' = z ∧ s' = z) := by
  constructor
  · rintro ⟨h, hs, _⟩
    rcases noDiv r t' h with hr | ht
    · exact Or.inl ⟨hr, hs⟩
    · exact Or.inr ⟨ht, hs⟩
  · rintro (⟨hr, hs⟩ | ⟨ht, hs⟩)
    · exact ⟨by rw [hr, zeroMul], hs, by rw [hs, zeroMul]⟩
    · exact ⟨by rw [ht, mulZero], hs, by rw [hs, zeroMul]⟩

/-- Connectedness of D by the absence of a relatively open separation. -/
def ConnectedOn (s : Space X) (D : X → Prop) : Prop :=
  ∀ U V, s.opened U → s.opened V → (∀ x, D x → U x ∨ V x) →
    (∀ x, D x → U x → V x → False) →
    ∀ a b, D a → D b → U a → V b → False

def Connected (s : Space X) : Prop := Nonempty X ∧ ConnectedOn s (fun _ => True)

def Separate (s : Space X) (a b : X) : Prop :=
  ∃ U V, s.opened U ∧ s.opened V ∧ U a ∧ V b ∧ (∀ x, U x → V x → False)

def Hausdorff (s : Space X) : Prop := ∀ a b, a ≠ b → Separate s a b

/-- Local information on the two open charts after identification over
their overlap. The first chart contains W minus q, the second W minus p. -/
structure Charts (t : Space Y) (s : Space X) (f : Y → X) where
  U : X → Prop
  V : X → Prop
  p : X
  q : X
  distinct : p ≠ q
  offQ : ∀ x, x ≠ q → U x
  offP : ∀ x, x ≠ p → V x
  meets : ∃ y, U (f y) ∧ V (f y)
  connU : ConnectedOn t (fun y => U (f y))
  connV : ConnectedOn t (fun y => V (f y))
  sepU : ∀ a b, U (f a) → U (f b) → a ≠ b → Separate t a b
  sepV : ∀ a b, V (f a) → V (f b) → a ≠ b → Separate t a b
  continuous : ∀ {D}, s.opened D → t.opened (fun y => D (f y))
  imageCompact : ∀ {C}, t.compact C → s.compact (image f C)
  liftU : ∀ x, U x → ∃ y, f y = x
  liftV : ∀ x, V x → ∃ y, f y = x
  properU : ∀ A, s.compact A → (∀ x, A x → U x) → t.compact (fun y => A (f y))
  properV : ∀ B, s.compact B → (∀ x, B x → V x) → t.compact (fun y => B (f y))

theorem Charts.cover (c : Charts t s f) (x : X) : c.U x ∨ c.V x := by
  by_cases h : x = c.p
  · exact Or.inl (c.offQ x (fun e => c.distinct (h.symm.trans e)))
  · exact Or.inr (c.offP x h)

/-- With just two omitted points one can avoid a general compact refinement
theorem. Remove disjoint neighborhoods of q and p from K, respectively. -/
theorem Charts.refineCompact (c : Charts t s f) (hs : Hausdorff s)
    (L : X → Prop) (hL : s.compact L) : ∃ A B,
    s.compact A ∧ s.compact B ∧ (∀ x, A x → c.U x) ∧ (∀ x, B x → c.V x) ∧
    (∀ x, L x ↔ A x ∨ B x) := by
  obtain ⟨D, E, hD, hE, hp, hq, disj⟩ := hs c.p c.q c.distinct
  refine ⟨fun x => L x ∧ ¬ E x, fun x => L x ∧ ¬ D x,
    s.diffOpen hL hE, s.diffOpen hL hD, ?_, ?_, ?_⟩
  · intro x hx
    exact c.offQ x (fun e => hx.2 (by rw [e]; exact hq))
  · intro x hx
    exact c.offP x (fun e => hx.2 (by rw [e]; exact hp))
  · intro x
    constructor
    · intro hx
      by_cases he : E x
      · exact Or.inr ⟨hx, fun hd => disj x hd he⟩
      · exact Or.inl ⟨hx, he⟩
    · intro h
      exact h.elim (fun a => a.1) (fun b => b.1)

theorem Charts.connected (c : Charts t s f) : Connected t := by
  obtain ⟨m, hmU, hmV⟩ := c.meets
  refine ⟨⟨m⟩, ?_⟩
  intro A B hA hB cover disj a b _ _ ha hb
  have cu := c.connU A B hA hB (fun y _ => cover y trivial)
    (fun y _ => disj y trivial)
  have cv := c.connV A B hA hB (fun y _ => cover y trivial)
    (fun y _ => disj y trivial)
  rcases cover m trivial with h | h
  · rcases c.cover (f b) with hu | hv
    · exact cu m b hmU hu h hb
    · exact cv m b hmV hv h hb
  · rcases c.cover (f a) with hu | hv
    · exact cu a m hu hmU ha h
    · exact cv a m hv hmV ha h

theorem Charts.hausdorff (c : Charts t s f) (h : Hausdorff s) : Hausdorff t := by
  intro a b hab
  by_cases same : f a = f b
  · rcases c.cover (f a) with hu | hv
    · exact c.sepU a b hu (same ▸ hu) hab
    · exact c.sepV a b hv (same ▸ hv) hab
  · obtain ⟨U, V, hU, hV, ha, hb, hd⟩ := h _ _ same
    exact ⟨_, _, c.continuous hU, c.continuous hV, ha, hb, fun y => hd (f y)⟩

theorem Charts.proper (c : Charts t s f) (hs : Hausdorff s) : ProperOnto t s f where
  surj := by
    intro x
    exact (c.cover x).elim (c.liftU x) (c.liftV x)
  continuous := c.continuous
  imageCompact := c.imageCompact
  precompact := by
    intro L hL
    obtain ⟨A, B, hA, hB, ua, vb, eq⟩ := c.refineCompact hs L hL
    have h : (fun y => L (f y)) = (fun y => A (f y) ∨ B (f y)) := by
      funext y
      exact propext (eq _)
    rw [h]
    exact t.unionCompact (c.properU A hA ua) (c.properV B hB vb)

/-! ## The Hironaka cycle relation -/

/-- Classes of the fibers in H₂(N, ℝ). The four equalities are the inputs
from multiplicity-one divisor pullback and homology of fibers over ℙ¹. -/
structure FiberClasses where
  H : Type
  add : H → H → H
  zero : H
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zeroAdd : ∀ a, add zero a = a
  cancelRight : ∀ a b c, add a c = add b c → a = b
  Rp : H
  Rq : H
  Tp : H
  Tq : H
  α : H
  β : H
  Ap : α = add Rp Tp
  Aq : α = Tq
  Bp : β = Tp
  Bq : β = add Rq Tq

/-- A chart at one crossing. `cycle` takes the orders of a nonzero local
equation along the two compact components, then maps the resulting cycle
to homology. The single fiber on the other divisor has class [t = 0]. -/
structure LocalFactors (H : Type) (add : H → H → H) where
  Eqn : Type
  multiply : Eqn → Eqn → Eqn
  cycle : Eqn → H
  product : ∀ a b, cycle (multiply a b) = add (cycle a) (cycle b)
  r : Eqn
  t : Eqn
  splitFiber : H
  simpleFiber : H
  splitEq : splitFiber = cycle (multiply r t)
  simpleEq : simpleFiber = cycle t

/-- The order of the two blowups switches between p and q. The homology
input identifies the fibers of each map to the corresponding rational curve. -/
structure OppositeFibers where
  H : Type
  add : H → H → H
  zero : H
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zeroAdd : ∀ a, add zero a = a
  cancelRight : ∀ a b c, add a c = add b c → a = b
  p : LocalFactors H add
  q : LocalFactors H add
  alongA : p.splitFiber = q.simpleFiber
  alongB : p.simpleFiber = q.splitFiber

def OppositeFibers.toClasses (o : OppositeFibers) : FiberClasses where
  H := o.H
  add := o.add
  zero := o.zero
  assoc := o.assoc
  zeroAdd := o.zeroAdd
  cancelRight := o.cancelRight
  Rp := o.p.cycle o.p.r
  Rq := o.q.cycle o.q.r
  Tp := o.p.cycle o.p.t
  Tq := o.q.cycle o.q.t
  α := o.p.splitFiber
  β := o.p.simpleFiber
  Ap := o.p.splitEq.trans (o.p.product _ _)
  Aq := o.alongA.trans o.q.simpleEq
  Bp := o.p.simpleEq
  Bq := o.alongB.trans (o.q.splitEq.trans (o.q.product _ _))

/-- Equation (4.1). Only associativity, a left zero and right cancellation
are needed. In particular no ordered structure on homology is required. -/
theorem cycle_relation (d : FiberClasses) : d.add d.Rp d.Rq = d.zero := by
  apply d.cancelRight _ _ d.Tq
  calc
    d.add (d.add d.Rp d.Rq) d.Tq = d.add d.Rp (d.add d.Rq d.Tq) := d.assoc _ _ _
    _ = d.add d.Rp d.β := congrArg (d.add d.Rp) d.Bq.symm
    _ = d.add d.Rp d.Tp := congrArg (d.add d.Rp) d.Bp
    _ = d.α := d.Ap.symm
    _ = d.Tq := d.Aq
    _ = d.add d.zero d.Tq := (d.zeroAdd _).symm

/-- Integration of a Kähler form on the two strict transforms. -/
structure PositivePairing (d : FiberClasses) where
  V : Type
  plus : V → V → V
  zero : V
  positive : V → Prop
  sumPositive : ∀ a b, positive a → positive b → positive (plus a b)
  zeroNotPositive : ¬ positive zero
  integral : d.H → V
  mapAdd : ∀ a b, integral (d.add a b) = plus (integral a) (integral b)
  mapZero : integral d.zero = zero
  posP : positive (integral d.Rp)
  posQ : positive (integral d.Rq)

theorem no_pairing (d : FiberClasses) : ¬ Nonempty (PositivePairing d) := by
  rintro ⟨p⟩
  have h := p.sumPositive _ _ p.posP p.posQ
  rw [← p.mapAdd, cycle_relation, p.mapZero] at h
  exact p.zeroNotPositive h

/-! ## Assembly at an arbitrary point -/

structure Geometry where
  smoothThreefold : {X : Type} → Space X → Prop
  kahler : {X : Type} → Space X → Prop
  hol : {X Y : Type} → Space X → Space Y → (X → Y) → (X → Prop) → Prop
  comp : ∀ {X Y Z : Type} {s : Space X} {t : Space Y} {r : Space Z}
    {f : X → Y} {g : Y → Z} {U : X → Prop} {V : Y → Prop},
    hol s t f U → hol t r g V → (∀ x, U x → V (f x)) → hol s r (fun x => g (f x)) U

/-- Remaining geometric construction at x. The chart input is local to the
gluing of the two iterated blowups. No non-Kähler assertion is assumed. -/
structure BlowupAt (base : Space X) (x : X) where
  geom : Geometry
  N : Type
  W : Type
  upstairs : Space N
  middle : Space W
  b : W → X
  ν : N → W
  blowup : ProperOnto middle base b
  middleHausdorff : Hausdorff middle
  charts : Charts upstairs middle ν
  smooth : geom.smoothThreefold upstairs
  i : InverseAway b (fun a => a = x)
  j : InverseAway ν (fun w => b w = x)
  holB : geom.hol middle base b (fun _ => True)
  holNu : geom.hol upstairs middle ν (fun _ => True)
  holI : geom.hol base middle i.inv (fun a => a ≠ x)
  holJ : geom.hol middle upstairs j.inv (fun w => b w ≠ x)
  fibers : OppositeFibers
  integrate : geom.kahler upstairs → Nonempty (PositivePairing fibers.toClasses)

variable {base : Space X} {x : X}

def BlowupAt.μ (m : BlowupAt base x) (a : m.N) := m.b (m.ν a)

def IsModification (m : BlowupAt base x) : Prop :=
  Connected m.upstairs ∧ Hausdorff m.upstairs ∧ m.geom.smoothThreefold m.upstairs ∧
  ProperOnto m.upstairs base m.μ ∧ m.geom.hol m.upstairs base m.μ (fun _ => True) ∧
  ∃ k : InverseAway m.μ (fun a => a = x),
    m.geom.hol base m.upstairs k.inv (fun a => a ≠ x)

/-- Proposition 4.2 conditional on the input geometry at the chosen point. -/
theorem hironaka (m : BlowupAt base x) : IsModification m ∧ ¬ m.geom.kahler m.upstairs := by
  refine ⟨⟨m.charts.connected, m.charts.hausdorff m.middleHausdorff, m.smooth,
    m.blowup.comp (m.charts.proper m.middleHausdorff),
    m.geom.comp (f := m.ν) (g := m.b) m.holNu m.holB (fun _ _ => trivial),
    m.i.comp m.j, ?_⟩, fun h => no_pairing m.fibers.toClasses (m.integrate h)⟩
  apply m.geom.comp (f := m.i.inv) (g := m.j.inv) m.holI m.holJ
  intro a ha
  change m.b (m.i.inv a) ≠ x
  rw [m.i.right]
  exact ha

structure PointData [LE R] (s : Space X) (lip c1 : (X → R) → Prop) (x : X) where
  model : BlowupAt s x
  lipUp : (model.N → R) → Prop
  c1Up : (model.N → R) → Prop
  lipRules : Descent s model.upstairs model.μ (fun a => a = x)
    (model.i.comp model.j) lip lipUp
  c1Rules : Descent s model.upstairs model.μ (fun a => a = x)
    (model.i.comp model.j) c1 c1Up

variable {lip c1 : (X → R) → Prop}

def Conclusion [LE R] (d : PointData base lip c1 x) : Prop :=
  IsModification d.model ∧ ¬ d.model.geom.kahler d.model.upstairs ∧
  Admits d.model.upstairs d.lipUp ∧ ¬ Admits d.model.upstairs d.c1Up

/-- Theorem 1.2 as a reduction to the pointwise construction and the two
regularity instances of Proposition 4.1. -/
theorem theorem12 [LE R] (family : ∀ a : X, PointData base lip c1 a)
    (gap : Admits base lip ∧ ¬ Admits base c1) (a : X) : Conclusion (family a) := by
  let d := family a
  obtain ⟨hm, hn⟩ := hironaka d.model
  exact ⟨hm, hn, transferGap
    (d.model.blowup.comp (d.model.charts.proper d.model.middleHausdorff))
    (base.pointCompact a) (d.model.i.comp d.model.j) d.lipRules d.c1Rules gap⟩

end ChenXiao.Modification
