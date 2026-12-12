import Std

/-!
Chen and Xiao, arXiv:2612.09791v1, Lemmas 3.1, 3.2 and Corollaries 3.6, 3.7.
The scalar, integration, compactness and local analytic interfaces are explicit
parameters. In particular, no instance of complex analytic geometry is postulated.
-/

namespace ChenXiao.Bundle

/-- Only the order properties used below. In the application R is the real line. -/
structure Scale (R : Type) where
  zero : R
  lt : R → R → Prop
  le : R → R → Prop
  strict : ∀ a b, lt a b ↔ ¬ le b a
  trans : ∀ {a b c}, le a b → le b c → le a c
  join : R → R → R
  left : ∀ {a b t}, lt t a → lt t (join a b)
  right : ∀ {a b t}, lt t b → lt t (join a b)

/-- A disc is represented by its centre and boundary trace. Admissibility
includes the existence of an extension to a neighbourhood of the closed disc. -/
structure Space (X R : Type) where
  compact : (X → Prop) → Prop
  isOpen : (X → Prop) → Prop
  regular : (X → Prop) → (X → R) → Prop
  upper : (X → Prop) → (X → R) → Prop
  angle : Type
  mean : (angle → R) → R
  disc : (X → Prop) → X → (angle → X) → Prop
  inside : ∀ {D x γ}, disc D x γ → D x ∧ ∀ t, D (γ t)
  regCongr : ∀ {D : X → Prop} {f g : X → R},
    (∀ x, D x → f x = g x) → regular D f → regular D g
  uscCongr : ∀ {D : X → Prop} {f g : X → R},
    (∀ x, D x → f x = g x) → upper D f → upper D g

variable {X Y B G R : Type} {s : Scale R} {S : Space X R} {T : Space Y R}

def Submean (s : Scale R) (S : Space X R) (D : X → Prop) (f : X → R) : Prop :=
  ∀ x γ, S.disc D x γ → s.le (f x) (S.mean (fun t => f (γ t)))

def PshOn (s : Scale R) (S : Space X R) (D : X → Prop) (f : X → R) : Prop :=
  S.upper D f ∧ Submean s S D f

def GoodOn (s : Scale R) (S : Space X R) (D : X → Prop) (f : X → R) : Prop :=
  S.regular D f ∧ PshOn s S D f

def Good (s : Scale R) (S : Space X R) (f : X → R) : Prop :=
  ∀ x, ∃ D, S.isOpen D ∧ D x ∧ GoodOn s S D f

/-- Relative compactness is expressed by containment in a compact set. This
uses strict sublevels, including for discontinuous functions. -/
def Exhausts (s : Scale R) (S : Space X R) (f : X → R) : Prop :=
  ∀ c, ∃ K, S.compact K ∧ ∀ x, s.lt (f x) c → K x

def Has (s : Scale R) (S : Space X R) : Prop :=
  ∃ f, Good s S f ∧ Exhausts s S f

theorem goodOn_congr {D : X → Prop} {f g : X → R}
    (h : GoodOn s S D f) (eq : ∀ x, D x → f x = g x) : GoodOn s S D g := by
  refine ⟨S.regCongr eq h.1, S.uscCongr eq h.2.1, ?_⟩
  intro x γ hγ
  have h' := h.2.2 x γ hγ
  have e : (fun t => f (γ t)) = (fun t => g (γ t)) :=
    funext (fun t => eq (γ t) ((S.inside hγ).2 t))
  rw [eq x (S.inside hγ).1, e] at h'
  exact h'

/-! ### Uniform comparison with an auxiliary disc bundle (Lemma 3.1) -/

structure Base (B : Type) where
  isOpen : (B → Prop) → Prop
  finite : ∀ U : B → B → Prop, (∀ b, isOpen (U b)) → (∀ b, U b b) →
    ∃ l : List B, ∀ z, ∃ b, b ∈ l ∧ U b z

theorem finiteBound (s : Scale R) (l : List B) (A : B → R) :
    ∃ M, ∀ b, b ∈ l → ∀ t, s.lt t (A b) → s.lt t M := by
  induction l with
  | nil =>
    refine ⟨s.zero, ?_⟩
    intro b hb
    cases hb
  | cons a l ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨s.join (A a) M, ?_⟩
    intro b hb t ht
    cases List.mem_cons.mp hb with
    | inl h => subst b; exact s.left ht
    | inr h => exact s.right (hM b h t ht)

structure LocalLower (s : Scale R) (t : Base B) (ratio : B → R) where
  a : B → R
  near : B → B → Prop
  positive : ∀ b, s.lt s.zero (a b)
  opened : ∀ b, t.isOpen (near b)
  here : ∀ b, near b b
  lower : ∀ b z, near b z → s.lt (a b) (ratio z)

/-- The continuous case uses half of the value at the centre. For bounded
weights one can instead use the local lower bound on the weight. -/
def lowerOfContinuous (t : Base B) (ratio : B → R)
    (positive : ∀ b, s.lt s.zero (ratio b))
    (lowerOpen : ∀ a, t.isOpen (fun b => s.lt a (ratio b)))
    (half : R → R) (halves : ∀ r, s.lt s.zero r → s.lt s.zero (half r) ∧ s.lt (half r) r) :
    LocalLower s t ratio where
  a := fun b => half (ratio b)
  near := fun b z => s.lt (half (ratio b)) (ratio z)
  positive := fun b => (halves _ (positive b)).1
  opened := fun b => lowerOpen (half (ratio b))
  here := fun b => (halves _ (positive b)).2
  lower := fun _ _ h => h

/-- q(v) = ratio(π(v)) k(v). The field divide is scalar arithmetic,
with threshold(a,c) = c/a in the intended instance. -/
structure Comparison (s : Scale R) (S : Space X R) (q : X → R) where
  base : Type
  topology : Base base
  proj : X → base
  k : X → R
  ratio : base → R
  mul : R → R → R
  threshold : R → R → R
  control : LocalLower s topology ratio
  identity : ∀ v, q v = mul (ratio (proj v)) (k v)
  nonneg : ∀ v, s.le s.zero (k v)
  divide : ∀ a b t c, s.lt s.zero a → s.lt a b → s.le s.zero t →
    s.lt (mul b t) c → s.lt t (threshold a c)
  discs : Exhausts s S k

theorem comparison_exhausts {q : X → R} (d : Comparison s S q) :
    Exhausts s S q := by
  intro c
  let a := d.control.a
  obtain ⟨l, hl⟩ := d.topology.finite d.control.near d.control.opened d.control.here
  obtain ⟨M, hM⟩ := finiteBound s l (fun b => d.threshold (a b) c)
  obtain ⟨K, hK, hk⟩ := d.discs M
  refine ⟨K, hK, ?_⟩
  intro v hv
  obtain ⟨b, hb, hu⟩ := hl (d.proj v)
  rw [d.identity v] at hv
  exact hk v (hM b hb _ (d.divide (a b) (d.ratio (d.proj v)) (d.k v) c
    (d.control.positive b) (d.control.lower b _ hu) (d.nonneg v) hv))

/-- The transition factor a is |g_ij|². The two inverse factors cancel
in the product even when the fibre coordinate vanishes. -/
structure Transition (X R : Type) where
  index : Type
  chart : index → X → Prop
  cover : ∀ x, ∃ i, chart i x
  sq : index → X → R
  weight : index → X → R
  factor : index → index → X → R
  one : R
  mul : R → R → R
  inv : R → R
  exp : R → R
  log : R → R
  sub : R → R → R
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  unit : ∀ a, mul a one = a
  coordChange : ∀ i j x, chart i x → chart j x →
    sq j x = mul (sq i x) (factor i j x)
  weightChange : ∀ i j x, chart i x → chart j x →
    weight j x = sub (weight i x) (log (factor i j x))
  invertible : ∀ i j x, chart i x → chart j x →
    mul (factor i j x) (inv (factor i j x)) = one
  expChange : ∀ i j x, chart i x → chart j x → ∀ t,
    exp (sub t (log (factor i j x))) = mul (inv (factor i j x)) (exp t)

def chartNorm (d : Transition X R) (i : d.index) (x : X) : R :=
  d.mul (d.sq i x) (d.exp (d.weight i x))

theorem chart_agreement (d : Transition X R) (i j : d.index) (x : X)
    (hi : d.chart i x) (hj : d.chart j x) : chartNorm d j x = chartNorm d i x := by
  have h := d.invertible i j x hi hj
  unfold chartNorm
  rw [d.coordChange i j x hi hj, d.weightChange i j x hi hj, d.expChange i j x hi hj,
    ← d.assoc _ _ (d.exp (d.weight i x)), d.assoc (d.sq i x) (d.factor i j x)
      (d.inv (d.factor i j x)), h, d.unit]

theorem glue_norm (d : Transition X R) :
    ∃ q : X → R, (∀ i x, d.chart i x → q x = chartNorm d i x) ∧
      ∀ r : X → R, (∀ i x, d.chart i x → r x = chartNorm d i x) → r = q := by
  let atPoint : X → d.index := fun x => Classical.choose (d.cover x)
  have member : ∀ x, d.chart (atPoint x) x := fun x => Classical.choose_spec (d.cover x)
  refine ⟨fun x => chartNorm d (atPoint x) x, ?_, ?_⟩
  · exact fun i x hx => chart_agreement d i _ x hx (member x)
  · exact fun r hr => funext (fun x => hr _ x (member x))

/-- Scalar monotonicity, upper semicontinuity, linearity and Jensen on
admissible traces. The integral identities are used only for psh inputs. -/
structure DiscCalculus (s : Scale R) (S : Space X R)
    (add : R → R → R) (exp : R → R) : Prop where
  addLe : ∀ a b c d, s.le a b → s.le c d → s.le (add a c) (add b d)
  expLe : ∀ a b, s.le a b → s.le (exp a) (exp b)
  addUpper : ∀ D f g, S.upper D f → S.upper D g → S.upper D (fun x => add (f x) (g x))
  expUpper : ∀ D f, S.upper D f → S.upper D (fun x => exp (f x))
  linear : ∀ D f g, PshOn s S D f → PshOn s S D g → ∀ x γ, S.disc D x γ →
    S.mean (fun t => add (f (γ t)) (g (γ t))) =
      add (S.mean (fun t => f (γ t))) (S.mean (fun t => g (γ t)))
  jensen : ∀ D f, PshOn s S D f → ∀ x γ, S.disc D x γ →
    s.le (exp (S.mean (fun t => f (γ t)))) (S.mean (fun t => exp (f (γ t))))

theorem add_psh {add : R → R → R} {exp : R → R} (d : DiscCalculus s S add exp)
    {D : X → Prop} {f g : X → R} (hf : PshOn s S D f) (hg : PshOn s S D g) :
    PshOn s S D (fun x => add (f x) (g x)) := by
  refine ⟨d.addUpper D f g hf.1 hg.1, ?_⟩
  intro x γ hd
  rw [d.linear D f g hf hg x γ hd]
  exact d.addLe _ _ _ _ (hf.2 x γ hd) (hg.2 x γ hd)

theorem exp_psh {add : R → R → R} {exp : R → R} (d : DiscCalculus s S add exp)
    {D : X → Prop} {f : X → R} (hf : PshOn s S D f) :
    PshOn s S D (fun x => exp (f x)) := by
  refine ⟨d.expUpper D f hf.1, ?_⟩
  intro x γ hd
  exact s.trans (d.expLe _ _ (hf.2 x γ hd)) (d.jensen D f hf x γ hd)

/-- Local rules for (3.2). logSq is used only on the complement of the
zero section. The metric weight has already been pulled back to the chart. -/
structure NormCharts (s : Scale R) (S : Space X R) (q : X → R) where
  index : Type
  chart : index → X → Prop
  off : index → X → Prop
  opened : ∀ i, S.isOpen (chart i)
  cover : ∀ x, ∃ i, chart i x
  weight : index → X → R
  logSq : index → X → R
  sq : index → X → R
  exp : R → R
  add : R → R → R
  mul : R → R → R
  formula : ∀ i x, chart i x → q x = mul (sq i x) (exp (weight i x))
  subset : ∀ i x, off i x → chart i x
  logFormula : ∀ i x, off i x → ∀ t, mul (sq i x) (exp t) = exp (add (logSq i x) t)
  goodWeight : ∀ i, GoodOn s S (chart i) (weight i)
  logPsh : ∀ i, PshOn s S (off i) (logSq i)
  restrictPsh : ∀ i f, PshOn s S (chart i) f → PshOn s S (off i) f
  calculus : DiscCalculus s S add exp
  regProduct : ∀ i f, S.regular (chart i) f →
    S.regular (chart i) (fun x => mul (sq i x) (exp (f x)))
  remove : ∀ (i : index) (r f g : X → R), S.upper (chart i) r →
    (∀ x, chart i x → f x = mul (sq i x) (exp (r x))) → PshOn s S (off i) g →
    (∀ x, off i x → f x = g x) → PshOn s S (chart i) f

theorem norm_good {q : X → R} (d : NormCharts s S q) : Good s S q := by
  intro x
  obtain ⟨i, hi⟩ := d.cover x
  refine ⟨d.chart i, d.opened i, hi, ?_⟩
  have h := d.goodWeight i
  have r := d.regProduct i _ h.1
  have p := exp_psh d.calculus (add_psh d.calculus (d.logPsh i) (d.restrictPsh i _ h.2))
  have rg := S.regCongr (D := d.chart i)
    (f := fun v => d.mul (d.sq i v) (d.exp (d.weight i v))) (g := q)
    (fun v hv => (d.formula i v hv).symm) r
  refine ⟨rg, d.remove i _ q _ h.2.1 (d.formula i) p ?_⟩
  intro v hv
  exact (d.formula i v (d.subset i v hv)).trans (d.logFormula i v hv _)

theorem squaredNorm {q : X → R} (localData : NormCharts s S q)
    (comparison : Comparison s S q) : Good s S q ∧ Exhausts s S q :=
  ⟨norm_good localData, comparison_exhausts comparison⟩

structure LineData (Metric Exhaustion : Prop) where
  total : Type
  scalar : Type
  scale : Scale scalar
  space : Space total scalar
  meaning : Exhaustion ↔ Has scale space
  data : Metric → ∃ q, Nonempty (NormCharts scale space q) ∧
    Nonempty (Comparison scale space q)

theorem line {Metric Exhaustion : Prop} (d : LineData Metric Exhaustion) :
    Metric → Exhaustion := by
  intro h
  obtain ⟨q, ⟨a⟩, ⟨b⟩⟩ := d.data h
  exact d.meaning.mpr ⟨q, squaredNorm a b⟩

/-! ### Compact-group averaging (Lemma 3.2) -/

/-- The domain condition prevents any assumption that all functions integrate. -/
structure Average (G : Type) (s : Scale R) where
  valid : (G → R) → Prop
  mean : (G → R) → R
  constValid : ∀ c, valid (fun _ => c)
  normalized : ∀ c, mean (fun _ => c) = c
  mono : ∀ f g, valid f → valid g → (∀ t, s.le (f t) (g t)) → s.le (mean f) (mean g)

structure Action (G X : Type) where
  act : G → X → X
  mul : G → G → G
  inv : G → G
  assoc : ∀ g h x, act g (act h x) = act (mul g h) x
  cancel : ∀ g x, act (inv g) (act g x) = x

def orbitMean (a : Average G s) (u : Action G X) (f : X → R) (x : X) : R :=
  a.mean (fun g => f (u.act g x))

def IntegrableOrbits (a : Average G s) (u : Action G X) (f : X → R) : Prop :=
  ∀ x, a.valid (fun g => f (u.act g x))

theorem orbit_invariant (a : Average G s) (u : Action G X) (f : X → R)
    (hf : IntegrableOrbits a u f)
    (haar : ∀ p, a.valid p → ∀ k, a.mean (fun g => p (u.mul g k)) = a.mean p)
    (k : G) (x : X) : orbitMean a u f (u.act k x) = orbitMean a u f x := by
  have heq : (fun g => f (u.act g (u.act k x))) = (fun g => f (u.act (u.mul g k) x)) :=
    funext (fun g => congrArg f (u.assoc g k x))
  unfold orbitMean
  rw [heq]
  exact haar _ (hf x) k

theorem below_somewhere (a : Average G s) (p : G → R) (hp : a.valid p)
    (c : R) (h : s.lt (a.mean p) c) : ∃ g, s.lt (p g) c := by
  apply Classical.byContradiction
  intro hn
  have lower : ∀ g, s.le c (p g) := by
    intro g
    apply Classical.byContradiction
    intro hng
    exact hn ⟨g, (s.strict _ _).mpr hng⟩
  have bound := a.mono (fun _ => c) p (a.constValid c) hp lower
  rw [a.normalized c] at bound
  exact (s.strict _ _).mp h bound

def saturation (u : Action G X) (K : X → Prop) (x : X) : Prop :=
  ∃ g y, K y ∧ u.act g y = x

theorem orbit_exhausts (a : Average G s) (u : Action G X) (f : X → R)
    (hf : IntegrableOrbits a u f)
    (compactAction : ∀ K, S.compact K → S.compact (saturation u K))
    (h : Exhausts s S f) : Exhausts s S (orbitMean a u f) := by
  intro c
  obtain ⟨K, hK, sub⟩ := h c
  refine ⟨saturation u K, compactAction K hK, ?_⟩
  intro x hx
  obtain ⟨g, hg⟩ := below_somewhere a _ (hf x) c hx
  exact ⟨u.inv g, u.act g x, sub _ hg, u.cancel g x⟩

def whole (X : Type) : X → Prop := fun _ => True

theorem orbit_submean (a : Average G s) (u : Action G X) (f : X → R)
    (hf : IntegrableOrbits a u f)
    (rotates : ∀ x γ, S.disc (whole X) x γ → ∀ g,
      S.disc (whole X) (u.act g x) (fun t => u.act g (γ t)))
    (fubini : ∀ x γ, S.disc (whole X) x γ →
      a.valid (fun g => S.mean (fun t => f (u.act g (γ t)))) ∧
      a.mean (fun g => S.mean (fun t => f (u.act g (γ t)))) =
        S.mean (fun t => orbitMean a u f (γ t)))
    (h : Submean s S (whole X) f) : Submean s S (whole X) (orbitMean a u f) := by
  intro x γ hd
  obtain ⟨hvalid, hswap⟩ := fubini x γ hd
  rw [← hswap]
  exact a.mono _ _ (hf x) hvalid (fun g => h _ _ (rotates x γ hd g))

/-- The triangle inequality for an integral of a difference. -/
structure MeanDistance (a : Average G s) where
  dist : R → R → R
  triangle : ∀ p q, a.valid p → a.valid q →
    a.valid (fun g => dist (p g) (q g)) ∧
    s.le (dist (a.mean p) (a.mean q)) (a.mean (fun g => dist (p g) (q g)))

theorem uniform_bound {a : Average G s} (d : MeanDistance a)
    (p q : G → R) (hp : a.valid p) (hq : a.valid q)
    (B : R) (h : ∀ g, s.le (d.dist (p g) (q g)) B) :
    s.le (d.dist (a.mean p) (a.mean q)) B := by
  obtain ⟨hd, ht⟩ := d.triangle p q hp hq
  have hm := a.mono _ (fun _ => B) hd (a.constValid B) h
  rw [a.normalized B] at hm
  exact s.trans ht hm

def Continuous (s : Scale R) (S : Space X R) (dist : R → R → R) (f : X → R) : Prop :=
  ∀ x ε, s.lt s.zero ε → ∃ U, S.isOpen U ∧ U x ∧ ∀ y, U y → s.lt (dist (f x) (f y)) ε

/-- The input modulus is uniform over the compact group, with e.g. δ = ε/2. -/
theorem orbit_continuous {a : Average G s} (d : MeanDistance a)
    (u : Action G X) (f : X → R) (hf : IntegrableOrbits a u f)
    (equicont : ∀ x ε, s.lt s.zero ε → ∃ δ, s.lt δ ε ∧ ∃ U, S.isOpen U ∧ U x ∧
      ∀ y, U y → ∀ g, s.le (d.dist (f (u.act g x)) (f (u.act g y))) δ) :
    Continuous s S d.dist (orbitMean a u f) := by
  intro x ε hε
  obtain ⟨δ, hδ, U, hU, hx, bound⟩ := equicont x ε hε
  refine ⟨U, hU, hx, ?_⟩
  intro y hy
  have h := uniform_bound d _ _ (hf x) (hf y) δ (bound y hy)
  apply (s.strict _ _).mpr
  intro hrev
  exact (s.strict _ _).mp hδ (s.trans hrev h)

/-- With D the order-k derivative, P the corresponding rotated derivatives
and B(x,y) = C |x-y|^α this transfers the local Hölder estimate. The same
proof with D the function itself transfers a uniform modulus of continuity. -/
theorem derivative_estimate {a : Average G s} (d : MeanDistance a)
    (P : X → G → R) (D : X → R) (B : X → X → R)
    (eligible : ∀ x, a.valid (P x)) (underIntegral : ∀ x, D x = a.mean (P x))
    (uniform : ∀ x y g, s.le (d.dist (P x g) (P y g)) (B x y))
    (x y : X) : s.le (d.dist (D x) (D y)) (B x y) := by
  rw [underIntegral x, underIntegral y]
  exact uniform_bound d _ _ (eligible x) (eligible y) _ (uniform x y)

/-- Convergence after integrating uniformly convergent Taylor polynomials.
The integrated coefficients, radius and uniform remainder come from analysis. -/
theorem taylor_limit {a : Average G s} (d : MeanDistance a)
    (P : Nat → G → R) (f : G → R) (T : Nat → R)
    (hp : ∀ n, a.valid (P n)) (hf : a.valid f) (termwise : ∀ n, T n = a.mean (P n))
    (uniform : ∀ ε, s.lt s.zero ε → ∃ N : Nat, ∀ n, N ≤ n →
      ∀ g, s.le (d.dist (P n g) (f g)) ε) :
    ∀ ε, s.lt s.zero ε → ∃ N : Nat, ∀ n, N ≤ n → s.le (d.dist (T n) (a.mean f)) ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := uniform ε hε
  refine ⟨N, ?_⟩
  intro n hn
  rw [termwise n]
  exact uniform_bound d _ _ (hp n) hf ε (hN n hn)

/-! ### Input to the logarithmic-radius construction -/

/-- E parametrizes the original exhaustion witnesses. In the discontinuous
case take input e = max(ρ,0), and take extra regularity to be trivial.
The majorant is an integrable function of the group variable alone. -/
structure Averaging (E : Type) (s : Scale R) (S : Space X R)
    (a : Average G s) (u : Action G X) where
  input : E → X → R
  exhaustive : ∀ e, Exhausts s S (input e)
  submean : ∀ e, Submean s S (whole X) (input e)
  eligible : ∀ e, IntegrableOrbits a u (input e)
  compactAction : ∀ K, S.compact K → S.compact (saturation u K)
  haar : ∀ p, a.valid p → ∀ k, a.mean (fun g => p (u.mul g k)) = a.mean p
  rotates : ∀ x γ, S.disc (whole X) x γ → ∀ g,
    S.disc (whole X) (u.act g x) (fun t => u.act g (γ t))
  fubini : ∀ e x γ, S.disc (whole X) x γ →
    a.valid (fun g => S.mean (fun t => input e (u.act g (γ t)))) ∧
    a.mean (fun g => S.mean (fun t => input e (u.act g (γ t)))) =
      S.mean (fun t => orbitMean a u (input e) (γ t))
  upperTest : ∀ q : X → R, (∀ x c, s.lt (q x) c →
    ∃ U, S.isOpen U ∧ U x ∧ ∀ y, U y → s.lt (q y) c) → S.upper (whole X) q
  majorant : ∀ e x c, s.lt (orbitMean a u (input e) x) c →
    ∃ m, a.valid m ∧ s.lt (a.mean m) c ∧ ∃ U, S.isOpen U ∧ U x ∧
      ∀ y, U y → ∀ g, s.le (input e (u.act g y)) (m g)
  regularity : ∀ e, S.regular (whole X) (orbitMean a u (input e))

variable {E : Type} {a : Average G s} {u : Action G X}

theorem orbit_upper (d : Averaging E s S a u) (e : E) :
    S.upper (whole X) (orbitMean a u (d.input e)) := by
  apply d.upperTest
  intro x c hx
  obtain ⟨m, hm, hc, U, hU, hxU, major⟩ := d.majorant e x c hx
  refine ⟨U, hU, hxU, ?_⟩
  intro y hy
  have h := a.mono _ m (d.eligible e y) hm (major y hy)
  apply (s.strict _ _).mpr
  intro hcy
  exact (s.strict _ _).mp hc (s.trans hcy h)

/-- Specialize F to Radius.Family A. Only the passage from an invariant
exhaustion to data in logarithmic charts is requested of charts. -/
theorem averagedFamily {F : Type} (d : Averaging E s S a u)
    (charts : ∀ q, GoodOn s S (whole X) q → Exhausts s S q →
      (∀ k x, q (u.act k x) = q x) → Nonempty F) (e : E) : Nonempty F := by
  have h := d.eligible e
  apply charts (orbitMean a u (d.input e))
  · exact ⟨d.regularity e, orbit_upper d e,
      orbit_submean a u _ h d.rotates (d.fubini e) (d.submean e)⟩
  · exact orbit_exhausts a u _ h d.compactAction (d.exhaustive e)
  · exact orbit_invariant a u _ h d.haar

/-! ### The incidence map and flattening (Corollaries 3.6 and 3.7) -/

def image (b : X → Y) (K : X → Prop) (y : Y) : Prop := ∃ x, K x ∧ b x = y

/-- X is Tot(O(-1)) and Y is Tot(E*). -/
structure ProperMap (s : Scale R) (S : Space X R) (T : Space Y R) where
  b : X → Y
  proper : ∀ K, T.compact K → S.compact (fun x => K (b x))
  pull : ∀ f, Good s T f → Good s S (fun x => f (b x))

theorem pull_exhausts (p : ProperMap s S T) {f : Y → R}
    (he : Exhausts s T f) : Exhausts s S (fun x => f (p.b x)) := by
  intro a
  obtain ⟨K, hK, hsub⟩ := he a
  exact ⟨_, p.proper K hK, fun x hx => hsub (p.b x) hx⟩

theorem pull_has (p : ProperMap s S T) (h : Has s T) : Has s S := by
  obtain ⟨f, hf, he⟩ := h
  exact ⟨_, p.pull f hf, pull_exhausts p he⟩

/-- The lift j is extended arbitrarily on the zero section. None of its
identities, or pullback assertions, are required there. -/
structure Incidence (p : ProperMap s S T) where
  onto : ∀ y, ∃ x, p.b x = y
  compactImage : ∀ K, S.compact K → T.compact (image p.b K)
  Z : Y → Prop
  complementOpen : T.isOpen (fun y => ¬ Z y)
  j : Y → X
  inverse : ∀ x, ¬ Z (p.b x) → j (p.b x) = x
  invPull : ∀ q, Good s S q → GoodOn s T (fun y => ¬ Z y) (fun y => q (j y))
  U : Y → Prop
  nbhd : ∀ y, Z y → U y
  openU : T.isOpen U
  compactNbhd : ∃ K, T.compact K ∧ ∀ y, U y → K y
  constGood : GoodOn s T U (fun _ => s.zero)
  upperBound : ∀ q, Good s S q → ∀ K, S.compact K →
    ∃ c, ∀ x, K x → s.lt (q x) c

/-- The cutoff is used only in the converse. In particular this interface need
not be inhabited for real analytic regularity. -/
structure Cutoff (s : Scale R) (T : Space Y R) where
  χ : R → R → R
  flat : ∀ c t, s.lt t c → χ c t = s.zero
  cofinal : ∀ c a, ∃ A, ∀ t, s.lt (χ c t) a → s.lt t A
  compose : ∀ c D f, GoodOn s T D f → GoodOn s T D (fun y => χ c (f y))

/-- Remark 3.2 rules out this cutoff construction. It leaves open the
possibility of obtaining an analytic exhaustion by some other construction. -/
theorem cutoff_not_analytic (k : Cutoff s T) (c : R) (analytic : (R → R) → Prop)
    (identity : ∀ f, analytic f → (∀ t, s.lt t c → f t = s.zero) → ∀ t, f t = s.zero)
    (refl : ∀ t, s.le t t) (positive : ∃ a, s.lt s.zero a) :
    ¬ analytic (k.χ c) := by
  intro h
  obtain ⟨a, ha⟩ := positive
  obtain ⟨A, hA⟩ := k.cofinal c a
  have hzero := identity _ h (k.flat c) A
  have haa : s.lt (k.χ c A) a := by rw [hzero]; exact ha
  exact (s.strict A A).mp (hA A haa) (refl A)

variable {p : ProperMap s S T}

theorem lift_inverse (i : Incidence p) (y : Y) (hy : ¬ i.Z y) : p.b (i.j y) = y := by
  obtain ⟨x, hx⟩ := i.onto y
  subst y
  exact congrArg p.b (i.inverse x hy)

theorem choose_level (i : Incidence p) (q : X → R) (hq : Good s S q) :
    ∃ c, ∀ x, i.U (p.b x) → s.lt (q x) c := by
  obtain ⟨K, hK, hsub⟩ := i.compactNbhd
  obtain ⟨c, h⟩ := i.upperBound q hq _ (p.proper K hK)
  exact ⟨c, fun x hx => h x (hsub (p.b x) hx)⟩

noncomputable def flatten (i : Incidence p) (k : Cutoff s T)
    (q : X → R) (c : R) (y : Y) : R := by
  classical
  exact if i.Z y then s.zero else k.χ c (q (i.j y))

theorem flatten_away (i : Incidence p) (k : Cutoff s T) (q : X → R) (c : R)
    (y : Y) (hy : ¬ i.Z y) : flatten i k q c y = k.χ c (q (i.j y)) := by
  unfold flatten
  exact if_neg hy

theorem flatten_on_neighborhood (i : Incidence p) (k : Cutoff s T)
    (q : X → R) (c : R) (level : ∀ x, i.U (p.b x) → s.lt (q x) c)
    (y : Y) (hy : i.U y) : flatten i k q c y = s.zero := by
  by_cases hz : i.Z y
  · unfold flatten
    exact if_pos hz
  · rw [flatten_away i k q c y hz]
    apply k.flat
    apply level
    rw [lift_inverse i y hz]
    exact hy

theorem flatten_identity (i : Incidence p) (k : Cutoff s T)
    (q : X → R) (c : R) (level : ∀ x, i.U (p.b x) → s.lt (q x) c)
    (x : X) : flatten i k q c (p.b x) = k.χ c (q x) := by
  by_cases hz : i.Z (p.b x)
  · have hu := i.nbhd _ hz
    exact (flatten_on_neighborhood i k q c level _ hu).trans (k.flat _ _ (level x hu)).symm
  · rw [flatten_away i k q c _ hz, i.inverse x hz]

theorem flatten_good (i : Incidence p) (k : Cutoff s T) (q : X → R)
    (hq : Good s S q) (c : R) (level : ∀ x, i.U (p.b x) → s.lt (q x) c) :
    Good s T (flatten i k q c) := by
  intro y
  by_cases hz : i.Z y
  · refine ⟨i.U, i.openU, i.nbhd y hz, goodOn_congr i.constGood ?_⟩
    exact fun z hz' => (flatten_on_neighborhood i k q c level z hz').symm
  · refine ⟨_, i.complementOpen, hz, goodOn_congr (k.compose c _ _ (i.invPull q hq)) ?_⟩
    exact fun z hz' => (flatten_away i k q c z hz').symm

/-- Exact image equality needs only surjectivity. Compactness of the sublevel
itself is never used in the discontinuous case. -/
theorem sublevel_image (i : Incidence p) (k : Cutoff s T)
    (q : X → R) (c : R) (level : ∀ x, i.U (p.b x) → s.lt (q x) c)
    (a : R) (y : Y) :
    s.lt (flatten i k q c y) a ↔ image p.b (fun x => s.lt (k.χ c (q x)) a) y := by
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := i.onto y
    subst y
    rw [flatten_identity i k q c level x] at hy
    exact ⟨x, hy, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    subst y
    rw [flatten_identity i k q c level x]
    exact hx

theorem flatten_exhausts (i : Incidence p) (k : Cutoff s T)
    (q : X → R) (he : Exhausts s S q) (c : R)
    (level : ∀ x, i.U (p.b x) → s.lt (q x) c) :
    Exhausts s T (flatten i k q c) := by
  intro a
  obtain ⟨A, hA⟩ := k.cofinal c a
  obtain ⟨K, hK, hsub⟩ := he A
  refine ⟨image p.b K, i.compactImage K hK, ?_⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := (sublevel_image i k q c level a y).mp hy
  exact ⟨x, hsub x (hA (q x) hx), hxy⟩

theorem vector_reduction (i : Incidence p) (k : Cutoff s T) : Has s T ↔ Has s S := by
  refine ⟨pull_has p, ?_⟩
  rintro ⟨q, hq, he⟩
  obtain ⟨c, h⟩ := choose_level i q hq
  exact ⟨_, flatten_good i k q hq c h, flatten_exhausts i k q he c h⟩

/-- One direction requires only a proper holomorphic projection and the
corresponding line-bundle direction, including for real analytic data. -/
theorem vectorForward {Metric : Prop} (b : ProperMap s S T)
    (lineForward : Has s S → Metric) : Has s T → Metric :=
  fun h => lineForward (pull_has b h)

structure VectorData (Metric Exhaustion : Prop) where
  upstairs : Type
  downstairs : Type
  scalar : Type
  scale : Scale scalar
  lineSpace : Space upstairs scalar
  vectorSpace : Space downstairs scalar
  projection : ProperMap scale lineSpace vectorSpace
  incidence : Incidence projection
  cutoff : Cutoff scale vectorSpace
  meaning : Exhaustion ↔ Has scale vectorSpace
  lineCriterion : Has scale lineSpace ↔ Metric

theorem vector {Metric Exhaustion : Prop} (d : VectorData Metric Exhaustion) :
    Exhaustion ↔ Metric :=
  d.meaning.trans ((vector_reduction d.incidence d.cutoff).trans d.lineCriterion)

/-! ### The compact curves in Remark 3.1 -/

/-- C is intended to pick out compact connected complex curves. -/
inductive CurveChain (C : (X → Prop) → Prop) : X → X → Prop where
  | refl (x) : CurveChain C x x
  | step {x y z D} : CurveChain C x y → C D → D y → D z → CurveChain C x z

theorem constant_along_chain {C : (X → Prop) → Prop} (f : X → R)
    (h : ∀ D, C D → ∀ x y, D x → D y → f x = f y)
    {x y : X} (path : CurveChain C x y) : f x = f y := by
  induction path with
  | refl => rfl
  | step _ hD hx hy ih => exact ih.trans (h _ hD _ _ hx hy)

structure Sweep (s : Scale R) (S : Space X R) where
  curve : (X → Prop) → Prop
  Z : X → Prop
  zeroCurve : curve Z
  point : X
  onZero : Z point
  graphs : ∀ y, Z y ∨ ∃ D, curve D ∧ D y ∧ ∃ z, D z ∧ Z z
  maximum : ∀ f, Good s S f → ∀ D, curve D → ∀ x y, D x → D y → f x = f y
  noncompact : ¬ S.compact (whole X)
  above : ∀ r, ∃ c, s.lt r c

theorem graphs_connect (d : Sweep s S) (y : X) : CurveChain d.curve d.point y := by
  have zero : ∀ z, d.Z z → CurveChain d.curve d.point z :=
    fun _ hz => .step (.refl _) d.zeroCurve d.onZero hz
  rcases d.graphs y with hy | ⟨D, hD, hy, z, hz, hz'⟩
  · exact zero y hy
  · exact .step (zero z hz') hD hz hy

theorem sweep_obstruction (d : Sweep s S) : ¬ Has s S := by
  rintro ⟨f, hf, he⟩
  obtain ⟨c, hc⟩ := d.above (f d.point)
  obtain ⟨K, hK, incl⟩ := he c
  have eq : K = whole X := by
    apply funext
    intro y
    apply propext
    refine ⟨fun _ => True.intro, fun _ => incl y ?_⟩
    rw [← constant_along_chain f (d.maximum f hf) (graphs_connect d y)]
    exact hc
  exact d.noncompact (eq ▸ hK)

/-- Apply with the proper inclusion of the restriction to the exceptional curve. -/
theorem restriction_obstruction (d : Sweep s S) (incl : ProperMap s S T) : ¬ Has s T :=
  fun h => sweep_obstruction d (pull_has incl h)

end ChenXiao.Bundle
