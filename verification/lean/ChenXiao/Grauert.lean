import Std

/-!
Chen–Xiao, arXiv:2612.09791v1, §2.

The numerical and order arguments below are internal. Analytic and geometric
inputs are parameters, in particular the passage to a graph trace, the
Laplacian rules, the weight identity, the germ calculus and the local curvature
estimates. See Grauert.md for the intended interpretation of each interface.
-/

namespace ChenXiao.Grauert

/-! ## The ruled surface, Proposition 2.1 -/

/-- For a curve other than Y and a fibre, y = Y·C and r = P·C. -/
inductive Curve where
  | negative
  | fiber
  | horizontal (y r : Nat) (hr : 0 < r)

/-- The class Y + nP on the ruled surface with Y² = −d. -/
def degree (d n : Nat) : Curve → Int
  | .negative => -(d : Int) + n
  | .fiber => 1
  | .horizontal y r _ => ((y + n * r : Nat) : Int)

def pairing (d n m : Nat) : Int := -(d : Int) + n + m

def NakaiTest (d n : Nat) : Prop :=
  0 < pairing d n n ∧ ∀ c, 0 < degree d n c

theorem intersections (d : Nat) :
    pairing d d d = d ∧ degree d d .negative = 0 ∧ degree d d .fiber = 1 ∧
    pairing d (2*d) (2*d) = (3 : Int) * d ∧
    degree d (2*d) .negative = d ∧ degree d (2*d) .fiber = 1 := by
  refine ⟨?_, ?_, rfl, ?_, ?_, rfl⟩
  · unfold pairing
    omega
  · simp only [degree]
    omega
  · unfold pairing
    omega
  · simp only [degree]
    omega

theorem positiveAway (d n : Nat) (hn : 0 < n) (c : Curve) (h : c ≠ .negative) :
    0 < degree d n c := by
  cases c with
  | negative => exact False.elim (h rfl)
  | fiber => exact Int.zero_lt_one
  | horizontal y r hr =>
    have hp : 0 < n * r := Nat.mul_pos hn hr
    simp only [degree]
    omega

theorem nefAndPositiveSquare (d : Nat) (hd : 0 < d) :
    0 < pairing d d d ∧ (∀ c, 0 ≤ degree d d c) ∧
    (∀ c, c ≠ .negative → 0 < degree d d c) := by
  refine ⟨?_, ?_, positiveAway d d hd⟩
  · unfold pairing
    omega
  · intro c
    by_cases h : c = .negative
    · subst c
      exact Int.ge_of_eq (intersections d).2.1
    · exact Int.le_of_lt (positiveAway d d hd c h)

theorem ampleTest (d : Nat) (hd : 0 < d) : NakaiTest d (2*d) := by
  constructor
  · unfold pairing
    omega
  · intro c
    by_cases h : c = .negative
    · rw [h]
      simp only [degree]
      omega
    · exact positiveAway d (2*d) (by omega) c h

/-- Scalar operations for the complex-valued affine transition functions.
Only the displayed laws are used in the obstruction proof. -/
structure ComplexOps where
  V : Type
  zero : V
  one : V
  negI : V
  add : V → V → V
  mul : V → V → V
  neg : V → V
  inv : V → V
  logNormSq : V → V
  times : Nat → V → V
  divide : Nat → V → V
  mulNeg : ∀ a b, mul a (neg b) = neg (mul a b)
  negMul : ∀ a b, mul (neg a) b = neg (mul a b)
  oneMul : ∀ a, mul one a = a
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mulZero : ∀ a, mul a zero = zero
  zeroAdd : ∀ a, add zero a = a
  negSumCancel : ∀ a b, add (neg (add a b)) b = neg a
  divideAdd : ∀ m a b, divide m (add a b) = add (divide m a) (divide m b)
  divideMul : ∀ m a b, divide m (mul a b) = mul a (divide m b)
  cancelNat : ∀ m, 0 < m → ∀ a, divide m (times m a) = a

/-- The coordinate functions are totalized away from their patches.
The holomorphicity test is only on the indicated patch. -/
structure Extension where
  K : ComplexOps
  X : Type
  I : Type
  patch : I → X → Prop
  g : I → I → X → K.V
  c : I → I → X → K.V
  hol : I → (X → K.V) → Prop
  holNeg : ∀ i f, hol i f → hol i (fun x => K.neg (f x))
  holDivide : ∀ i f m, 0 < m → hol i f → hol i (fun x => K.divide m (f x))

/-- A collection of local lifts vᵢ + aᵢ fᵢ which agree on overlaps. -/
def Splits (A : Extension) : Prop :=
  ∃ a : A.I → A.X → A.K.V, (∀ i, A.hol i (a i)) ∧
    ∀ i j x, A.patch i x → A.patch j x →
      a i x = A.K.add (A.K.mul (A.g i j x) (a j x)) (A.c i j x)

/-- Coordinates over sheets of a finite multisection. At exceptional values
one may count points with multiplicity. The affine identity for the averaging
operation and the analytic extension of its values are inputs. -/
structure TraceData (A : Extension) where
  n : Nat
  positive : 0 < n
  avg : (Fin n → A.K.V) → A.K.V
  affine : ∀ (u : Fin n → A.K.V) g c,
    avg (fun s => A.K.add (A.K.mul g (u s)) c) =
      A.K.add (A.K.mul g (avg u)) c
  t : A.I → A.X → Fin n → A.K.V
  change : ∀ i j x, A.patch i x → A.patch j x → ∀ s,
    t i x s = A.K.add (A.K.mul (A.g i j x) (t j x s)) (A.c i j x)
  holTrace : ∀ i, A.hol i (fun x => avg (t i x))

theorem traceSplits {A : Extension} (T : TraceData A) : Splits A := by
  refine ⟨fun i x => T.avg (T.t i x), T.holTrace, ?_⟩
  intro i j x hi hj
  exact (congrArg T.avg (funext (T.change i j x hi hj))).trans
    (T.affine (T.t j x) (A.g i j x) (A.c i j x))

/-- A zero divisor disjoint from Y would furnish the multisection.
The divisor and normalization results needed to furnish it are hypotheses. -/
theorem sectionsVanish {A : Extension} (hn : ¬ Splits A)
    {Sections : Nat → Type} (vanishes : ∀ m, Sections m → Prop)
    (extract : ∀ m, 0 < m → ∀ s : Sections m,
      ¬ vanishes m s → Nonempty (TraceData A)) :
    ∀ m, 0 < m → ∀ s : Sections m, vanishes m s := by
  intro m hm s
  apply Classical.byContradiction
  intro hs
  obtain ⟨T⟩ := extract m hm s hs
  exact hn (traceSplits T)

/-! ## Submean limits and holomorphic normal derivatives, Lemma 2.2 -/

/-- Fragment of a densely ordered real line used in the submean limit. -/
structure OrderedScalars where
  V : Type
  lt : V → V → Prop
  le : V → V → Prop
  neg : V → V
  origin : V
  shift : V → V → V
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  leTrans : ∀ {x y z}, le x y → le y z → le x z
  shiftMono : ∀ {x y}, le x y → ∀ e, le (shift x e) (shift y e)
  small : ∀ {x y}, lt x y → ∃ e, lt origin e ∧ lt (shift (shift x e) e) y
  reverse : ∀ {x y}, ¬ le x y → lt y x
  exclude : ∀ {x y}, le x y → lt y x → False
  anti : ∀ {x y}, le x y → le y x → x = y
  unneg : ∀ {x y}, le (neg x) (neg y) → le y x

structure Discs (R : OrderedScalars) (X : Type) where
  Disc : Type
  center : Disc → X
  boundary : Disc → X → Prop
  integrable : Disc → (X → R.V) → Prop
  avg : Disc → (X → R.V) → R.V
  shiftInt : ∀ d (u : X → R.V) e,
    integrable d u → integrable d (fun x => R.shift (u x) e)
  avgMono : ∀ d (u v : X → R.V),
    integrable d u → integrable d v →
    (∀ x, boundary d x → R.le (u x) (v x)) → R.le (avg d u) (avg d v)
  avgNeg : ∀ d (u : X → R.V), integrable d u →
    avg d (fun x => R.neg (u x)) = R.neg (avg d u)
  avgShift : ∀ d (u : X → R.V) e, integrable d u →
    avg d (fun x => R.shift (u x) e) = R.shift (avg d u) e

def MeanValue {R : OrderedScalars} {X : Type} (D : Discs R X) (u : X → R.V) : Prop :=
  ∀ d, u (D.center d) = D.avg d u

/-- The two one-sided estimates used from locally uniform convergence.
One N works simultaneously at all boundary points of the chosen disc. -/
structure SubmeanTrace {R : OrderedScalars} {X : Type} (D : Discs R X)
    (v : Nat → X → R.V) (u : X → R.V) : Prop where
  integrable : ∀ d, D.integrable d u
  submean : ∀ d, ∃ N, ∀ n, N ≤ n →
    D.integrable d (v n) ∧ R.le (v n (D.center d)) (D.avg d (v n))
  control : ∀ d e, R.lt R.origin e → ∃ N, ∀ n, N ≤ n →
    R.le (u (D.center d)) (R.shift (v n (D.center d)) e) ∧
    ∀ x, D.boundary d x → R.le (v n x) (R.shift (u x) e)

theorem limitSubmean {R : OrderedScalars} {X : Type} {D : Discs R X}
    {v : Nat → X → R.V} {u : X → R.V} (T : SubmeanTrace D v u) (d : D.Disc) :
    R.le (u (D.center d)) (D.avg d u) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨e, he, hgap⟩ := R.small (R.reverse h)
  obtain ⟨i, hi⟩ := T.submean d
  obtain ⟨j, hj⟩ := T.control d e he
  obtain ⟨hcenter, hboundary⟩ := hj (i+j) (by omega)
  obtain ⟨hint, hsub⟩ := hi (i+j) (by omega)
  have havg := D.avgMono d (v (i+j)) (fun x => R.shift (u x) e)
    hint (D.shiftInt d u e (T.integrable d)) hboundary
  rw [D.avgShift d u e (T.integrable d)] at havg
  exact R.exclude (R.leTrans hcenter
    (R.shiftMono (R.leTrans hsub havg) e)) hgap

/-- Analytic rules for one coordinate disc. All operations involving
derivatives are evaluated only on the patch. -/
structure Calculus (A : Extension) (i : A.I) where
  R : OrderedScalars
  D : Discs R A.X
  re : A.K.V → R.V
  im : A.K.V → R.V
  reNeg : ∀ w, re (A.K.neg w) = R.neg (re w)
  negIRule : ∀ w, re (A.K.mul A.K.negI w) = im w
  z : A.X → A.K.V
  holOne : A.hol i (fun _ => A.K.one)
  holNegI : A.hol i (fun _ => A.K.negI)
  holZ : A.hol i z
  holNegIZ : A.hol i (fun x => A.K.mul A.K.negI (z x))
  step : Nat → R.V
  positive : ∀ n, R.lt R.origin (step n)
  tendsToZero : ∀ e, R.lt R.origin e → ∃ N, ∀ n, N ≤ n → R.lt (step n) e
  scale : R.V → A.K.V → A.K.V
  overTwice : R.V → R.V → R.V
  continuousOn : (A.X → A.K.V) → Prop
  smoothOn : (A.X → A.K.V) → Prop
  lap : (A.X → A.K.V) → A.X → A.K.V
  dbar : (A.X → A.K.V) → A.X → A.K.V
  four : A.K.V → A.K.V
  cancelFour : ∀ a, four a = A.K.zero → a = A.K.zero
  contZ : ∀ f, continuousOn f → continuousOn (fun x => A.K.mul (z x) (f x))
  meanRule : ∀ f, continuousOn f →
    MeanValue D (fun x => re (f x)) → MeanValue D (fun x => im (f x)) →
    smoothOn f ∧ ∀ x, A.patch i x → lap f x = A.K.zero
  lapZ : ∀ f, smoothOn f → ∀ x, A.patch i x →
    lap (fun y => A.K.mul (z y) (f y)) x =
      A.K.add (A.K.mul (z x) (lap f x)) (four (dbar f x))
  cr : ∀ f, smoothOn f → (∀ x, A.patch i x → dbar f x = A.K.zero) → A.hol i f

/-- Sample the actual weight on w = tₙ f, then divide by 2tₙ. -/
def graph {A : Extension} {i : A.I} (C : Calculus A i)
    (weight : A.X → A.K.V → C.R.V) (f : A.X → A.K.V) (n : Nat) (x : A.X) : C.R.V :=
  C.overTwice (weight x (C.scale (C.step n) (f x))) (C.step n)

/-- Normalized weight and the consequences of psh and C¹ on every
holomorphic graph. The same weight is used on every graph and disc. -/
structure Jet {A : Extension} {i : A.I} (C : Calculus A i) where
  weight : A.X → A.K.V → C.R.V
  onCurve : ∀ x, A.patch i x → weight x A.K.zero = C.R.origin
  b : A.X → A.K.V
  continuous : C.continuousOn b
  test : ∀ f, A.hol i f → SubmeanTrace C.D (graph C weight f)
    (fun x => C.re (A.K.mul (f x) (b x)))

theorem bothSigns {A : Extension} {i : A.I} {C : Calculus A i}
    (J : Jet C) (f : A.X → A.K.V) (hf : A.hol i f) :
    MeanValue C.D (fun x => C.re (A.K.mul (f x) (J.b x))) := by
  intro d
  have hp := limitSubmean (J.test f hf) d
  have hn := limitSubmean (J.test _ (A.holNeg i f hf)) d
  simp only [A.K.negMul, C.reNeg] at hn
  have hint := (J.test f hf).integrable d
  rw [C.D.avgNeg d _ hint] at hn
  exact C.R.anti hp (C.R.unneg hn)

theorem holomorphicJet {A : Extension} {i : A.I} {C : Calculus A i}
    (J : Jet C) : A.hol i J.b := by
  have hr := bothSigns J _ C.holOne
  have hi := bothSigns J _ C.holNegI
  have hzr := bothSigns J _ C.holZ
  have hzi := bothSigns J _ C.holNegIZ
  simp only [A.K.oneMul] at hr
  simp only [C.negIRule] at hi
  simp only [A.K.assoc, C.negIRule] at hzi
  obtain ⟨hs, hb⟩ := C.meanRule J.b J.continuous hr hi
  have hzb := (C.meanRule _ (C.contZ J.b J.continuous) hzr hzi).2
  apply C.cr J.b hs
  intro x hx
  have h := C.lapZ J.b hs x hx
  rw [hzb x hx, hb x hx, A.K.mulZero, A.K.zeroAdd] at h
  exact C.cancelFour _ h.symm

/-! ## The first-order obstruction, Proposition 2.3 -/

/-- The frame transition γ = 1 − cw. -/
def factor (K : ComplexOps) (c w : K.V) : K.V :=
  K.add K.one (K.neg (K.mul c w))

/-- The normal coordinate change w ↦ gw/(1−cw). -/
def normalMap (K : ComplexOps) (g c w : K.V) : K.V :=
  K.mul (K.mul g w) (K.inv (factor K c w))

/-- The correction −m log |1−cw|² for the weight of a tensor power. -/
def correction (K : ComplexOps) (m : Nat) (c w : K.V) : K.V :=
  K.neg (K.times m (K.logNormSq (factor K c w)))

/-- Wirtinger calculus at w = 0. Only the germ at zero is used, so a
logarithm or quotient can take arbitrary values at a pole elsewhere. -/
structure FirstOrder (K : ComplexOps) where
  nearEq : (K.V → K.V) → (K.V → K.V) → Prop
  cOne : (K.V → K.V) → Prop
  dw : (K.V → K.V) → K.V
  locality : ∀ f h, nearEq f h → dw f = dw h
  sum : ∀ f h, cOne f → cOne h →
    dw (fun w => K.add (f w) (h w)) = K.add (dw f) (dw h)
  chain : ∀ f g c, cOne f →
    dw (fun w => f (normalMap K g c w)) = K.mul g (dw f)
  logRegular : ∀ m c, cOne (correction K m c)
  logDerivative : ∀ m c, dw (correction K m c) = K.times m c

/-- Complexifications of the real weights are regarded as germs on the
normal line, with the undifferentiated transition relation (2.8). -/
structure BoundaryJets (A : Extension) (m : Nat) where
  calculus : ∀ i, Calculus A i
  jet : ∀ i, Jet (calculus i)
  embed : ∀ i, (calculus i).R.V → A.K.V
  rules : FirstOrder A.K
  regular : ∀ i x, A.patch i x →
    rules.cOne (fun w => embed i ((jet i).weight x w))
  derivative : ∀ i x, A.patch i x →
    rules.dw (fun w => embed i ((jet i).weight x w)) = (jet i).b x
  change : ∀ i j x, A.patch i x → A.patch j x →
    rules.nearEq
      (fun w => embed j ((jet j).weight x (normalMap A.K (A.g i j x) (A.c i j x) w)))
      (fun w => A.K.add (embed i ((jet i).weight x w)) (correction A.K m (A.c i j x) w))

theorem differentiate {A : Extension} {m : Nat} (J : BoundaryJets A m)
    (i j : A.I) (x : A.X) (hi : A.patch i x) (hj : A.patch j x) :
    A.K.mul (A.g i j x) ((J.jet j).b x) =
      A.K.add ((J.jet i).b x) (A.K.times m (A.c i j x)) := by
  have h := J.rules.locality _ _ (J.change i j x hi hj)
  have hl := J.rules.chain _ (A.g i j x) (A.c i j x) (J.regular j x hj)
  have hr := J.rules.sum _ _ (J.regular i x hi) (J.rules.logRegular m (A.c i j x))
  rw [hl, hr, J.derivative j x hj, J.derivative i x hi, J.rules.logDerivative] at h
  exact h

theorem jetSplits {A : Extension} {m : Nat} (J : BoundaryJets A m) (hm : 0 < m) :
    Splits A := by
  refine ⟨fun i x => A.K.neg (A.K.divide m ((J.jet i).b x)), ?_, ?_⟩
  · intro i
    exact A.holNeg i _ (A.holDivide i _ m hm (holomorphicJet (J.jet i)))
  · intro i j x hi hj
    have ht := congrArg (A.K.divide m) (differentiate J i j x hi hj)
    rw [A.K.divideMul, A.K.divideAdd, A.K.cancelNat m hm] at ht
    change A.K.neg (A.K.divide m ((J.jet i).b x)) =
      A.K.add (A.K.mul (A.g i j x) (A.K.neg (A.K.divide m ((J.jet j).b x)))) (A.c i j x)
    rw [A.K.mulNeg, ht, A.K.negSumCancel]

theorem noPower {A : Extension} (hn : ¬ Splits A) (metric : Nat → Prop)
    (normalize : ∀ m, 0 < m → metric m → Nonempty (BoundaryJets A m)) :
    ∀ m, 0 < m → ¬ metric m := by
  intro m hm h
  obtain ⟨J⟩ := normalize m hm h
  exact hn (jetSplits J hm)

/-! ## Curvature and gluing, Lemma 2.4 and Proposition 2.5 -/

/-- Order and arithmetic laws needed below. The quotient identity is
(a s)(b/s) = a b for s positive. -/
structure Scale where
  R : OrderedScalars
  zero : R.V
  add : R.V → R.V → R.V
  mul : R.V → R.V → R.V
  div : R.V → R.V → R.V
  weaken : ∀ {x y}, R.lt x y → R.le x y
  total : ∀ {x y}, ¬ R.lt x y → R.le y x
  step : ∀ {x y z}, R.lt x y → R.le y z → R.lt x z
  stepLeft : ∀ {x y z}, R.le x y → R.lt y z → R.lt x z
  prodPos : ∀ {x y}, R.lt zero x → R.lt zero y → R.lt zero (mul x y)
  quotPos : ∀ {x y}, R.lt zero x → R.lt zero y → R.lt zero (div x y)
  prodNonneg : ∀ {x y}, R.le zero x → R.le zero y → R.le zero (mul x y)
  prodLe : ∀ {x y u v}, R.le zero x → R.le zero y → R.le x u → R.le y v →
    R.le (mul x y) (mul u v)
  addRight : ∀ {x y}, R.le zero y → R.le x (add x y)
  addLeft : ∀ {x y}, R.le zero x → R.le y (add x y)
  cancel : ∀ a b s, R.lt zero s → mul (mul a s) (div b s) = mul a b

/-- Pointwise criterion for a positive Hermitian two by two matrix.
The last argument is the modulus of the off-diagonal entry. -/
def PositiveMatrix (S : Scale) (x y t : S.R.V) : Prop :=
  S.R.lt S.zero x ∧ S.R.lt S.zero y ∧ S.R.lt (S.mul t t) (S.mul x y)

/-- Normalized bounds from (2.11) and (2.12) on the punctured tube.
Here a = Λa₀ − C, b = Λb₀/2, and M = C + 1. -/
structure LeviBounds (S : Scale) {X : Type} (U : X → Prop) where
  a : S.R.V
  b : S.R.V
  M : S.R.V
  ha : S.R.lt S.zero a
  hb : S.R.lt S.zero b
  margin : S.R.lt (S.mul M M) (S.mul a b)
  s : X → S.R.V
  t11 : X → S.R.V
  t22 : X → S.R.V
  off : X → S.R.V
  hs : ∀ x, U x → S.R.lt S.zero (s x)
  lower11 : ∀ x, U x → S.R.le (S.mul a (s x)) (t11 x)
  lower22 : ∀ x, U x → S.R.le (S.div b (s x)) (t22 x)
  nonneg : ∀ x, U x → S.R.le S.zero (off x)
  upper : ∀ x, U x → S.R.le (off x) M

theorem positiveLevi {S : Scale} {X : Type} {U : X → Prop}
    (L : LeviBounds S U) (x : X) (hx : U x) :
    PositiveMatrix S (L.t11 x) (L.t22 x) (L.off x) := by
  have hs := L.hs x hx
  have hp := S.prodPos L.ha hs
  have hq := S.quotPos L.hb hs
  have hprod := S.prodLe (S.weaken hp) (S.weaken hq) (L.lower11 x hx) (L.lower22 x hx)
  rw [S.cancel L.a L.b _ hs] at hprod
  have hoff := S.prodLe (L.nonneg x hx) (L.nonneg x hx) (L.upper x hx) (L.upper x hx)
  exact ⟨S.step hp (L.lower11 x hx), S.step hq (L.lower22 x hx),
    S.stepLeft hoff (S.step L.margin hprod)⟩

/-- Scalar identities and inequalities used to combine the separate
estimates for θ and ddᶜs. -/
structure Arithmetic (S : Scale) where
  one : S.R.V
  addMon : ∀ {a b x y}, S.R.le a b → S.R.le x y → S.R.le (S.add a x) (S.add b y)
  mulMon : ∀ {a x y}, S.R.lt S.zero a → S.R.le x y → S.R.le (S.mul a x) (S.mul a y)
  negMon : ∀ {x y}, S.R.le x y → S.R.le (S.R.neg y) (S.R.neg x)
  divMon : ∀ {x y s}, S.R.lt S.zero s → S.R.le x y → S.R.le (S.div x s) (S.div y s)
  divCancel : ∀ a s, S.R.lt S.zero s → S.div (S.mul a s) s = a
  negCancel : ∀ x y, S.add (S.R.neg x) (S.add x y) = y
  addCancel : ∀ x y, S.add x (S.add (S.R.neg x) y) = y
  negMul : ∀ x y, S.mul (S.R.neg x) y = S.R.neg (S.mul x y)
  assoc : ∀ x y z, S.mul (S.mul x y) z = S.mul x (S.mul y z)
  dist : ∀ x y z, S.mul (S.add x y) z = S.add (S.mul x z) (S.mul y z)
  mulDiv : ∀ x y z, S.mul x (S.div y z) = S.div (S.mul x y) z
  addDiv : ∀ x y z, S.div (S.add x y) z = S.add (S.div x z) (S.div y z)

/-- The six estimates in (2.11), the two choices in (2.12), and the
two smallness conditions achieved by shrinking the neighborhood. B = Λb/2. -/
structure RawLevi (S : Scale) {X : Type} (U : X → Prop) where
  ar : Arithmetic S
  a : S.R.V
  b : S.R.V
  C : S.R.V
  lam : S.R.V
  B : S.R.V
  pos : S.R.lt S.zero lam
  half : S.add B B = S.mul lam b
  posB : S.R.lt S.zero B
  posA : S.R.lt S.zero (S.add (S.R.neg C) (S.mul lam a))
  margin : S.R.lt (S.mul (S.add C ar.one) (S.add C ar.one))
    (S.mul (S.add (S.R.neg C) (S.mul lam a)) B)
  s : X → S.R.V
  hs : ∀ x, U x → S.R.lt S.zero (s x)
  theta1 : X → S.R.V
  theta2 : X → S.R.V
  thetaOff : X → S.R.V
  dd1 : X → S.R.V
  dd2 : X → S.R.V
  ddOff : X → S.R.V
  off : X → S.R.V
  theta11 : ∀ x, U x → S.R.le (S.R.neg (S.mul C (s x))) (theta1 x)
  theta22 : ∀ x, U x → S.R.le (S.R.neg C) (theta2 x)
  theta12 : ∀ x, U x → S.R.le (thetaOff x) C
  dd11 : ∀ x, U x → S.R.le (S.mul a (s x)) (dd1 x)
  dd22 : ∀ x, U x → S.R.le (S.div b (s x)) (dd2 x)
  dd12 : ∀ x, U x → S.R.le (ddOff x) (S.mul C (s x))
  small1 : ∀ x, U x → S.R.le (S.mul C (s x)) B
  small2 : ∀ x, U x → S.R.le (S.mul lam (S.mul C (s x))) ar.one
  nonneg : ∀ x, U x → S.R.le S.zero (off x)
  triangle : ∀ x, U x → S.R.le (off x) (S.add (thetaOff x) (S.mul lam (ddOff x)))

namespace RawLevi
variable {S : Scale} {X : Type} {U : X → Prop}

def t11 (L : RawLevi S U) (x : X) := S.add (L.theta1 x) (S.mul L.lam (L.dd1 x))
def t22 (L : RawLevi S U) (x : X) := S.add (L.theta2 x) (S.mul L.lam (L.dd2 x))

def normalized (L : RawLevi S U) : LeviBounds S U where
  a := S.add (S.R.neg L.C) (S.mul L.lam L.a)
  b := L.B
  M := S.add L.C L.ar.one
  ha := L.posA
  hb := L.posB
  margin := L.margin
  s := L.s
  t11 := L.t11
  t22 := L.t22
  off := L.off
  hs := L.hs
  lower11 := by
    intro x hx
    have h := L.ar.addMon (L.theta11 x hx) (L.ar.mulMon L.pos (L.dd11 x hx))
    rw [← L.ar.negMul, ← L.ar.assoc, ← L.ar.dist] at h
    exact h
  lower22 := by
    intro x hx
    have hc := L.ar.divMon (L.hs x hx) (L.small1 x hx)
    rw [L.ar.divCancel _ _ (L.hs x hx)] at hc
    have ht := S.R.leTrans (L.ar.negMon hc) (L.theta22 x hx)
    have h := L.ar.addMon ht (L.ar.mulMon L.pos (L.dd22 x hx))
    rw [L.ar.mulDiv, ← L.half, L.ar.addDiv, L.ar.negCancel] at h
    exact h
  nonneg := L.nonneg
  upper := by
    intro x hx
    have hd := S.R.leTrans (L.ar.mulMon L.pos (L.dd12 x hx)) (L.small2 x hx)
    exact S.R.leTrans (L.triangle x hx) (L.ar.addMon (L.theta12 x hx) hd)

end RawLevi

/-- In any nonzero tangent direction, the chain rule for a convex
regularized maximum gives this lower bound. Nonnegative partial derivatives
summing to one have at least one positive member. -/
structure Mixture (S : Scale) (x y z : S.R.V) where
  p : S.R.V
  q : S.R.V
  hp : S.R.le S.zero p
  hq : S.R.le S.zero q
  somePos : S.R.lt S.zero p ∨ S.R.lt S.zero q
  lower : S.R.le (S.add (S.mul p x) (S.mul q y)) z

theorem strictMixture {S : Scale} {x y z : S.R.V}
    (T : Mixture S x y z) (hx : S.R.lt S.zero x) (hy : S.R.lt S.zero y) :
    S.R.lt S.zero z := by
  refine S.step ?_ T.lower
  cases T.somePos with
  | inl h => exact S.step (S.prodPos h hx) (S.addRight (S.prodNonneg T.hq (S.weaken hy)))
  | inr h => exact S.step (S.prodPos h hy) (S.addLeft (S.prodNonneg T.hp (S.weaken hx)))

/-- Open collars q < 2a, a < q < b, b/2 < q, written without division. -/
structure Collar (S : Scale) (X : Type) where
  q : X → S.R.V
  a : S.R.V
  twiceA : S.R.V
  halfB : S.R.V
  b : S.R.V
  nearGap : S.R.lt a twiceA
  separation : S.R.lt twiceA halfB
  farGap : S.R.lt halfB b

namespace Collar
variable {S : Scale} {X : Type}

def inside (C : Collar S X) (x : X) : Prop := S.R.lt (C.q x) C.twiceA
def band (C : Collar S X) (x : X) : Prop := S.R.lt C.a (C.q x) ∧ S.R.lt (C.q x) C.b
def outside (C : Collar S X) (x : X) : Prop := S.R.lt C.halfB (C.q x)

theorem cover (C : Collar S X) (x : X) : C.inside x ∨ C.band x ∨ C.outside x := by
  by_cases hi : C.inside x
  · exact Or.inl hi
  by_cases ho : C.outside x
  · exact Or.inr (Or.inr ho)
  exact Or.inr (Or.inl ⟨S.step C.nearGap (S.total hi), S.stepLeft (S.total ho) C.farGap⟩)

theorem separate (C : Collar S X) (x : X) (hi : C.inside x) (ho : C.outside x) : False :=
  S.R.exclude (S.weaken C.separation) (S.R.trans ho hi)

/-- A function agreeing with each of the three formulas on an entire
open region, so that the two seams are covered by neighborhoods. -/
theorem paste (C : Collar S X) (f m g : X → S.R.V)
    (left : ∀ x, C.inside x → C.band x → m x = f x)
    (right : ∀ x, C.outside x → C.band x → m x = g x) :
    ∃ u : X → S.R.V, (∀ x, C.inside x → u x = f x) ∧
      (∀ x, C.band x → u x = m x) ∧ (∀ x, C.outside x → u x = g x) := by
  classical
  let u := fun x => if C.inside x then f x else if C.outside x then g x else m x
  refine ⟨u, ?_, ?_, ?_⟩
  · intro x hi
    simp only [u, if_pos hi]
  · intro x hm
    by_cases hi : C.inside x
    · simp only [u, if_pos hi, left x hi hm]
    by_cases ho : C.outside x
    · simp only [u, if_neg hi, if_pos ho, right x ho hm]
    · simp only [u, if_neg hi, if_neg ho]
  · intro x ho
    have hi : ¬ C.inside x := fun h => C.separate x h ho
    simp only [u, if_neg hi, if_pos ho]

end Collar

/-- The analytic inputs to the metric construction. 'good U f' means
that U is open, the weight φ₀+f is locally Lipschitz and psh on U, and is smooth
strictly psh off D. 'levi f x v' includes the background φ₀. -/
structure PatchSystem (LipMetric : Prop) where
  S : Scale
  X : Type
  C : Collar S X
  D : X → Prop
  away : ∀ x, C.band x → ¬ D x
  L : RawLevi S (fun x => (C.inside x ∨ C.band x) ∧ ¬ D x)
  inner : X → S.R.V
  outer : X → S.R.V
  eps : S.R.V
  epsPos : S.R.lt S.zero eps
  reg : S.R.V → S.R.V → S.R.V
  regLeft : ∀ a b, S.R.le (S.add b eps) a → reg a b = a
  regRight : ∀ a b, S.R.le (S.add a eps) b → reg a b = b
  nearMargin : ∀ x, C.inside x → C.band x → S.R.le (S.add (outer x) eps) (inner x)
  farMargin : ∀ x, C.outside x → C.band x → S.R.le (S.add (inner x) eps) (outer x)
  good : (X → Prop) → (X → S.R.V) → Prop
  agree : ∀ (U : X → Prop) (f g : X → S.R.V),
    (∀ x, U x → f x = g x) → good U g → good U f
  remove : (∀ x, C.inside x → ¬ D x → PositiveMatrix S (L.t11 x) (L.t22 x) (L.off x)) →
    good C.inside inner
  outerGood : good C.outside outer
  Direction : X → Type
  levi : (X → S.R.V) → ∀ x, Direction x → S.R.V
  innerPositive : ∀ x, C.band x → PositiveMatrix S (L.t11 x) (L.t22 x) (L.off x) →
    ∀ v, S.R.lt S.zero (levi inner x v)
  outerPositive : ∀ x, C.band x → ∀ v, S.R.lt S.zero (levi outer x v)
  chainRule : ∀ x, C.band x → ∀ v,
    Mixture S (levi inner x v) (levi outer x v) (levi (fun y => reg (inner y) (outer y)) x v)
  smoothBand : (X → S.R.V) → Prop
  smoothReg : smoothBand (fun y => reg (inner y) (outer y))
  leviTest : ∀ f, smoothBand f →
    (∀ x, C.band x → ∀ v, S.R.lt S.zero (levi f x v)) → good C.band f
  realize : ∀ u, (∀ x, C.inside x ∨ C.band x ∨ C.outside x) →
    good C.inside u → good C.band u → good C.outside u → LipMetric

theorem glueMetric {LipMetric : Prop} (P : PatchSystem LipMetric) : LipMetric := by
  let m := fun x => P.reg (P.inner x) (P.outer x)
  have hinner : P.good P.C.inside P.inner := by
    apply P.remove
    intro x hi hd
    exact positiveLevi P.L.normalized x ⟨Or.inl hi, hd⟩
  have hband : P.good P.C.band m := by
    apply P.leviTest m P.smoothReg
    intro x hb v
    have hp := positiveLevi P.L.normalized x ⟨Or.inr hb, P.away x hb⟩
    exact strictMixture (P.chainRule x hb v) (P.innerPositive x hb hp v) (P.outerPositive x hb v)
  obtain ⟨u, ui, um, uo⟩ := P.C.paste P.inner m P.outer
    (fun x hi hb => P.regLeft _ _ (P.nearMargin x hi hb))
    (fun x ho hb => P.regRight _ _ (P.farMargin x ho hb))
  exact P.realize u P.C.cover (P.agree _ _ _ ui hinner)
    (P.agree _ _ _ um hband) (P.agree _ _ _ uo P.outerGood)

/-! ## Specialization to the ruled example, Propositions 2.3 and 2.6 -/

/-- 'metric m' concerns a neighborhood of Y. 'C1Metric' concerns all of S.
The first two inputs to 'build' are the numerical and algebro-geometric
data, not a globally glued metric. -/
structure Construction (LipMetric C1Metric : Prop) where
  d : Nat
  positive : 0 < d
  ample : Prop
  nakai : NakaiTest d (2*d) → ample
  build : 0 < d → ample → Nonempty (PatchSystem LipMetric)
  A : Extension
  nonsplit : ¬ Splits A
  metric : Nat → Prop
  restrict : C1Metric → metric 1
  normalize : ∀ m, 0 < m → metric m → Nonempty (BoundaryJets A m)

theorem gap {LipMetric C1Metric : Prop} (d : Construction LipMetric C1Metric) :
    LipMetric ∧ ¬ C1Metric := by
  obtain ⟨P⟩ := d.build d.positive (d.nakai (ampleTest d.d d.positive))
  exact ⟨glueMetric P,
    fun h => noPower d.nonsplit d.metric d.normalize 1 (by decide) (d.restrict h)⟩

/-! ## Minimal singularities from bounded potentials, Proposition 2.6 -/

/-- An absent real value denotes minus infinity. -/
def Below (S : Scale) (v : Option S.R.V) (b : S.R.V) : Prop :=
  match v with
  | none => True
  | some a => S.R.le a b

theorem belowMono {S : Scale} {v : Option S.R.V} {b c : S.R.V}
    (h : Below S v b) (hbc : S.R.le b c) : Below S v c := by
  cases v with
  | none => exact True.intro
  | some a => exact S.R.leTrans h hbc

theorem finiteBound (S : Scale) {I : Type} (B : I → S.R.V → Prop)
    (up : ∀ i a b, S.R.le a b → B i a → B i b)
    (bounds : ∀ i, ∃ a, B i a) (patches : List I) :
    ∃ c, ∀ i, i ∈ patches → B i c := by
  induction patches with
  | nil =>
    refine ⟨S.zero, ?_⟩
    intro i hi
    simp at hi
  | cons i l ih =>
    obtain ⟨a, ha⟩ := bounds i
    obtain ⟨b, hb⟩ := ih
    by_cases h : S.R.lt a b
    · refine ⟨b, ?_⟩
      intro j hj
      cases List.mem_cons.mp hj with
      | inl he => subst j; exact up i a b (S.weaken h) ha
      | inr he => exact hb j he
    · refine ⟨a, ?_⟩
      intro j hj
      cases List.mem_cons.mp hj with
      | inl he => subst j; exact ha
      | inr he => exact up j b a (S.total h) (hb j he)

/-- Global potentials relative to one smooth reference metric. In the
geometric application X is compact, and one chooses a finite cover of
relatively compact charts. A competing θ-psh potential can equal −∞. -/
structure Potentials (S : Scale) where
  ar : Arithmetic S
  X : Type
  I : Type
  patches : List I
  patch : I → X → Prop
  covers : ∀ x, ∃ i, i ∈ patches ∧ patch i x
  u : X → S.R.V
  bounded : ∀ i, ∃ a b, ∀ x, patch i x → S.R.le a (u x) ∧ S.R.le (u x) b
  competitor : (X → Option S.R.V) → Prop
  boundedAbove : ∀ v, competitor v → ∀ i, ∃ b, ∀ x, patch i x → Below S (v x) b

theorem minimalSingularities {S : Scale} (P : Potentials S)
    (v : P.X → Option S.R.V) (hv : P.competitor v) :
    ∃ c, ∀ x, Below S (v x) (S.add (P.u x) c) := by
  have refl : ∀ a, S.R.le a a :=
    fun _ => S.total (fun h => S.R.exclude (S.weaken h) h)
  let B := fun (i : P.I) (c : S.R.V) =>
    ∀ x, P.patch i x → Below S (v x) (S.add (P.u x) c)
  have up : ∀ i a b, S.R.le a b → B i a → B i b := by
    intro i a b hab ha x hx
    exact belowMono (ha x hx) (P.ar.addMon (refl (P.u x)) hab)
  have hb : ∀ i, ∃ c, B i c := by
    intro i
    obtain ⟨a, _, hu⟩ := P.bounded i
    obtain ⟨b, htop⟩ := P.boundedAbove v hv i
    refine ⟨S.add (S.R.neg a) b, ?_⟩
    intro x hx
    have h := P.ar.addMon (hu x hx).1 (refl (S.add (S.R.neg a) b))
    rw [P.ar.addCancel] at h
    exact belowMono (htop x hx) h
  obtain ⟨c, hc⟩ := finiteBound S B up hb P.patches
  refine ⟨c, ?_⟩
  intro x
  obtain ⟨i, hi, hx⟩ := P.covers x
  exact hc i hi x hx

end ChenXiao.Grauert
