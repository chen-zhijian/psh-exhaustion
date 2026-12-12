import Std

/-!
# Logarithmic radii on the dual line bundle

Chen–Xiao, arXiv:2612.09791v1, Propositions 3.3 and 3.5 and Theorem 3.4.
The formal arguments below are relative to the scalar, topological, measure
and disc interfaces. In particular, no regularity of the selected radius is
assumed in the input. The two directions of the geometric reconstruction
that still need a model are explicit arguments of `criterion`.
-/

namespace ChenXiao.Radius

/-- Ordered scalar laws used in the proof. The intended scalar is the real
line, with `zero` its additive identity. -/
class Scalar (R : Type) extends LE R, LT R, Add R, Neg R, Sub R, Mul R, Div R where
  zero : R
  refl : ∀ x : R, x ≤ x
  trans : ∀ {x y z : R}, x ≤ y → y ≤ z → x ≤ z
  antisymm : ∀ {x y : R}, x ≤ y → y ≤ x → x = y
  weak : ∀ {x y : R}, x < y → x ≤ y
  ltLe : ∀ {x y z : R}, x < y → y ≤ z → x < z
  ltNotLe : ∀ {x y : R}, x < y ↔ ¬ y ≤ x
  leNotLt : ∀ {x y : R}, x ≤ y ↔ ¬ y < x
  casesLe : ∀ {x y : R}, x ≤ y → x < y ∨ x = y
  negLe : ∀ {x y : R}, -x ≤ -y ↔ y ≤ x
  negLt : ∀ {x y : R}, -x < y ↔ -y < x
  negAdd : ∀ x y : R, -(x + y) = -x - y
  subLe : ∀ {x y z : R}, x - y ≤ z ↔ x ≤ z + y
  slopeSign : ∀ {a b x y : R}, a < b → (zero < (y - x) / (b - a) ↔ x < y)
  slopeBound : ∀ {a b x y m : R}, a < b →
    (m ≤ (y - x) / (b - a) ↔ m * (b - a) ≤ y - x)
  complete : ∀ V : R → Prop, (∃ x, V x) → (∃ t, ∀ x, V x → x ≤ t) →
    ∃ s, (∀ x, V x → x ≤ s) ∧ (∀ t, (∀ x, V x → x ≤ t) → s ≤ t)

variable {R Z D I S : Type} [Scalar R]

def secant (u : R → R) (a b : R) : R := (u b - u a) / (b - a)

/-- The secant characterization of convexity, two consequences of (3.5),
and one-sided openness at the fixed level c, from continuity in t. -/
structure LevelData (u : R → R) (c : R) : Prop where
  left : ∀ t, ∃ a, a < t ∧ u a < c
  right : ∀ t, ∃ b, t < b ∧ c < u b
  openBelow : ∀ t, u t < c → ∃ d, t < d ∧ u d < c
  openAbove : ∀ t, c < u t → ∃ d, d < t ∧ c < u d
  convex : ∀ a b d, a < b → b < d → secant u a b ≤ secant u b d

namespace LevelData

variable {u v : R → R} {c s t : R}

theorem rise (p : LevelData u c) {a b d : R}
    (hab : a < b) (hbd : b < d) (hval : u a < u b) : u b < u d := by
  have hpos : Scalar.zero < secant u a b := (Scalar.slopeSign hab).mpr hval
  have hpos' := Scalar.ltLe hpos (p.convex a b d hab hbd)
  exact (Scalar.slopeSign hbd).mp hpos'

theorem highBound (p : LevelData u c) (ht : c < u t) (x : R) (hx : u x < c) :
    x ≤ t := by
  apply Scalar.leNotLt.mpr
  intro htx
  obtain ⟨a, hat, ha⟩ := p.left t
  have hval := p.rise hat htx (Scalar.ltLe ha (Scalar.weak ht))
  exact Scalar.ltNotLe.mp hx (Scalar.trans (Scalar.weak ht) (Scalar.weak hval))

/-- Construct the root by the least-upper-bound property. Neither a root
selector nor a strict monotonicity premise is supplied by the input. -/
theorem existsRoot (p : LevelData u c) : ∃ x, u x = c := by
  obtain ⟨a, _, ha⟩ := p.left c
  obtain ⟨b, _, hb⟩ := p.right a
  obtain ⟨s, hub, hlub⟩ := Scalar.complete (fun x => u x < c) ⟨a, ha⟩ ⟨b, p.highBound hb⟩
  refine ⟨s, Scalar.antisymm ?_ ?_⟩
  · apply Scalar.leNotLt.mpr
    intro h
    obtain ⟨d, hds, hd⟩ := p.openAbove s h
    exact Scalar.ltNotLe.mp hds (hlub d (p.highBound hd))
  · apply Scalar.leNotLt.mpr
    intro h
    obtain ⟨d, hsd, hd⟩ := p.openBelow s h
    exact Scalar.ltNotLe.mp hsd (hub d hd)

noncomputable def radius (p : LevelData u c) : R := Classical.choose p.existsRoot

theorem atRadius (p : LevelData u c) : u p.radius = c :=
  Classical.choose_spec p.existsRoot

theorem above (p : LevelData u c) (hs : u s = c) (hst : s < t) : c < u t := by
  obtain ⟨a, has, ha⟩ := p.left s
  have hlow : u a < u s := by rw [hs]; exact ha
  have hval := p.rise has hst hlow
  rw [hs] at hval
  exact hval

theorem below (p : LevelData u c) (hs : u s = c) (hts : t < s) : u t < c := by
  apply Scalar.ltNotLe.mpr
  intro hct
  obtain ⟨a, hat, ha⟩ := p.left t
  have hval := p.rise hat hts (Scalar.ltLe ha hct)
  rw [hs] at hval
  exact Scalar.ltNotLe.mp hval hct

/-- Both the open and the closed sublevel test are needed. -/
theorem belowIff (p : LevelData u c) (hs : u s = c) : u t < c ↔ t < s := by
  refine ⟨?_, p.below hs⟩
  intro htc
  apply Scalar.ltNotLe.mpr
  intro hst
  rcases Scalar.casesLe hst with hlt | heq
  · exact Scalar.ltNotLe.mp htc (Scalar.weak (p.above hs hlt))
  · rw [← heq, hs] at htc
    exact Scalar.ltNotLe.mp htc (Scalar.refl _)

theorem aboveIff (p : LevelData u c) (hs : u s = c) : c < u t ↔ s < t := by
  refine ⟨?_, p.above hs⟩
  intro hct
  apply Scalar.ltNotLe.mpr
  intro hts
  rcases Scalar.casesLe hts with hlt | heq
  · exact Scalar.ltNotLe.mp hct (Scalar.weak (p.below hs hlt))
  · rw [heq, hs] at hct
    exact Scalar.ltNotLe.mp hct (Scalar.refl _)

theorem closedIff (p : LevelData u c) (hs : u s = c) : u t ≤ c ↔ t ≤ s := by
  constructor
  · intro htc
    exact Scalar.leNotLt.mpr fun hst => Scalar.leNotLt.mp htc (p.above hs hst)
  · intro hts
    exact Scalar.leNotLt.mpr fun hct =>
      Scalar.leNotLt.mp hts ((p.aboveIff hs).mp hct)

theorem unique (p : LevelData u c) (hs : u s = c) (ht : u t = c) : s = t := by
  apply Scalar.antisymm
  · exact (p.closedIff ht).mp (by rw [hs]; exact Scalar.refl _)
  · exact (p.closedIff hs).mp (by rw [ht]; exact Scalar.refl _)

/-- With a = log |g_jk|² the new radial profile satisfies v(t+a)=u(t). -/
theorem frame (p : LevelData u c) (q : LevelData v c) (a : R)
    (shift : ∀ t, v (t + a) = u t) : q.radius = p.radius + a :=
  q.unique q.atRadius ((shift p.radius).trans p.atRadius)

/-- Positivity in (3.9) from the supporting slope inequality. -/
theorem transverse (p : LevelData u c) (hs : u s = c) (dt : R)
    (support : ∀ a, a < s → secant u a s ≤ dt) : Scalar.zero < dt := by
  obtain ⟨a, has, ha⟩ := p.left s
  have hval : u a < u s := by rw [hs]; exact ha
  have hpos : Scalar.zero < secant u a s := (Scalar.slopeSign has).mpr hval
  exact Scalar.ltLe hpos (support a has)

end LevelData

def BoundedOn (f : Z → R) (K : Z → Prop) : Prop :=
  ∃ l r : R, ∀ z, K z → l ≤ f z ∧ f z ≤ r

def Lower (isOpen : (Z → Prop) → Prop) (f : Z → R) : Prop :=
  ∀ t, isOpen (fun z => t < f z)

def Upper (isOpen : (Z → Prop) → Prop) (f : Z → R) : Prop :=
  ∀ t, isOpen (fun z => f z < t)

theorem transportOpen {isOpen : (Z → Prop) → Prop} {p q : Z → Prop}
    (h : isOpen p) (eqv : ∀ z, p z ↔ q z) : isOpen q := by
  have e : p = q := funext fun z => propext (eqv z)
  exact e ▸ h

/-- Analytic inputs for the boundary circle. The penalty is n times the
chordal distance. Separation expresses its uniform growth away from an
open neighborhood of x. The infimum laws apply only to bounded-below data. -/
structure Circle (S R : Type) [Scalar R] where
  isOpen : (S → Prop) → Prop
  continuous : (S → R) → Prop
  penalty : Nat → S → S → R
  diag : ∀ n x (v : R), v + penalty n x x = v
  nonneg : ∀ n x y (v : R), v ≤ v + penalty n x y
  more : ∀ n x y (v : R), v + penalty n x y ≤ v + penalty (n + 1) x y
  triangle : ∀ n x y z (v : R), v + penalty n x z ≤ (v + penalty n y z) + penalty n x y
  separation : ∀ x U, isOpen U → U x → ∀ l t : R, ∃ n, ∀ y, ¬ U y →
    ∀ v : R, l ≤ v → t ≤ v + penalty n x y
  lipschitz : ∀ n (f : S → R), (∀ x y, f x ≤ f y + penalty n x y) → continuous f
  infimum : (S → R) → R
  infLe : ∀ f : S → R, (∃ l, ∀ x, l ≤ f x) → ∀ x, infimum f ≤ f x
  leInf : ∀ (f : S → R) t, (∀ y, t ≤ f y) → t ≤ infimum f
  mean : (S → R) → R
  meanNeg : ∀ f : S → R, mean (fun x => -(f x)) = -(mean f)
  /-- Monotone convergence in the form of a common upper bound. -/
  mct : ∀ (a : S → R) (b : Nat → S → R), BoundedOn a (fun _ => True) →
    (∀ n, continuous (b n)) → (∀ n x, b n x ≤ b (n + 1) x) →
    (∀ n x, b n x ≤ a x) → (∀ x t, t < a x → ∃ n, t ≤ b n x) →
    ∀ r, (∀ n, mean (b n) ≤ r) → mean a ≤ r

namespace Circle

variable (C : Circle S R) {a : S → R}

def envelope (a : S → R) (n : Nat) (x : S) : R :=
  C.infimum (fun y => a y + C.penalty n x y)

theorem cone (ha : BoundedOn a (fun _ => True)) (n : Nat) (x y : S) :
    C.envelope a n x ≤ a y + C.penalty n x y := by
  obtain ⟨l, _, h⟩ := ha
  exact C.infLe (fun z => a z + C.penalty n x z)
    ⟨l, fun z => Scalar.trans (h z trivial).1 (C.nonneg n x z (a z))⟩ y

theorem minorant (ha : BoundedOn a (fun _ => True)) (n : Nat) (x : S) :
    C.envelope a n x ≤ a x := by
  have h := C.cone ha n x x
  rw [C.diag] at h
  exact h

theorem increasing (ha : BoundedOn a (fun _ => True)) (n : Nat) (x : S) :
    C.envelope a n x ≤ C.envelope a (n + 1) x :=
  C.leInf _ _ fun y => Scalar.trans (C.cone ha n x y) (C.more n x y (a y))

theorem continuousEnvelope (ha : BoundedOn a (fun _ => True)) (n : Nat) :
    C.continuous (C.envelope a n) := by
  apply C.lipschitz n
  intro x y
  apply Scalar.subLe.mp
  apply C.leInf
  intro z
  exact Scalar.subLe.mpr (Scalar.trans (C.cone ha n x z) (C.triangle n x y z (a z)))

/-- Approximation from below without assuming a continuous boundary radius. -/
theorem approaches (ha : BoundedOn a (fun _ => True)) (hl : Lower C.isOpen a)
    (x : S) (t : R) (ht : t < a x) : ∃ n, t ≤ C.envelope a n x := by
  obtain ⟨l, _, hb⟩ := ha
  obtain ⟨n, hn⟩ := C.separation x (fun y => t < a y) (hl t) ht l t
  refine ⟨n, ?_⟩
  apply C.leInf
  intro y
  by_cases hy : t < a y
  · exact Scalar.trans (Scalar.weak hy) (C.nonneg n x y (a y))
  · exact hn y hy (a y) (hb y trivial).1

/-- A bound tested on every continuous minorant passes to a bounded lsc
function. This is the limit argument on page 14. -/
theorem boundMean (ha : BoundedOn a (fun _ => True)) (hl : Lower C.isOpen a)
    (r : R) (test : ∀ b, C.continuous b → (∀ x, b x ≤ a x) → C.mean b ≤ r) :
    C.mean a ≤ r :=
  C.mct a (C.envelope a) ha (C.continuousEnvelope ha) (C.increasing ha)
    (C.minorant ha) (C.approaches ha hl) r
    (fun n => test _ (C.continuousEnvelope ha n) (C.minorant ha n))

end Circle

/-- Z is the disjoint union of base charts, D indexes test discs, I is the
open disc and S its boundary. An overlap z w a includes the change of frame
a = log |g_jk|². The predicates on functions retain the analytic obligations
of interpreting this structure on an actual manifold. -/
structure Atlas (R Z D I S : Type) [Scalar R] where
  isOpen : (Z → Prop) → Prop
  compact : (Z → Prop) → Prop
  finiteCover : ∀ K, compact K → ∀ W : R → Z → Prop, (∀ t, isOpen (W t)) →
    (∀ z, K z → ∃ t, W t z) →
    ∃ ts : List R, ∀ z, K z → ∃ t, t ∈ ts ∧ W t z
  overlap : Z → Z → R → Prop
  regular : (Z → R) → Prop
  regularNeg : ∀ f : Z → R, regular f → regular (fun z => -(f z))
  circle : Circle S R
  interior : D → I → Z
  boundary : D → S → Z
  center : I
  boundaryCompact : ∀ d, compact (fun z => ∃ x, boundary d x = z)
  boundaryContinuous : ∀ d U, isOpen U → circle.isOpen (fun x => U (boundary d x))
  harmonic : (S → R) → I → R
  centerMean : ∀ b, circle.continuous b → harmonic b center = circle.mean b
  subharmonic : (I → R) → Prop
  limsupLE : (I → R) → S → R → Prop
  maximum : ∀ q c, subharmonic q → (∀ x, limsupLE q x c) → ∀ p, q p ≤ c

variable {A : Atlas R Z D I S}

/-- The local estimate in the orientation f(w) < f(z). Both orders of the
two points are quantified, so this gives the absolute-value estimate (3.10)
when the gauge is |z-w|^α. -/
def LocalEstimate (isOpen : (Z → Prop) → Prop) (g : Z → Z → R) (f : Z → R) : Prop :=
  ∀ x, ∃ (B : Z → Prop) (m C : R), isOpen B ∧ B x ∧ Scalar.zero < m ∧
    Scalar.zero < C ∧ ∀ z w, B z → B w → f w < f z →
      m * (f z - f w) ≤ C * g z w

/-- Data on a relatively compact ball, chosen before estimating the
unknown implicit function. The value b is strictly below the crossing. -/
structure Patch (u : Z → R → R) (c : R) (g : Z → Z → R) (B : Z → Prop) where
  a : R
  b : R
  d : R
  m : R
  C : R
  ab : a < b
  mPos : Scalar.zero < m
  cPos : Scalar.zero < C
  margin : ∀ z, B z → u z b < c ∧ c < u z d
  slope : ∀ z, B z → m ≤ secant (u z) a b
  oscillation : ∀ z w, B z → B w → ∀ t, b < t → t < d →
    u w t - u z t ≤ C * g z w

theorem Patch.estimate {u : Z → R → R} {c : R} {g : Z → Z → R} {B : Z → Prop}
    (P : Patch u c g B) (h : ∀ z, LevelData (u z) c) (f : Z → R)
    (hf : ∀ z, u z (f z) = c) (z w : Z) (hz : B z) (hw : B w)
    (hwz : f w < f z) : P.m * (f z - f w) ≤ P.C * g z w := by
  have hb : P.b < f w := ((h w).belowIff (hf w)).mp (P.margin w hw).1
  have hd : f w < P.d := ((h w).aboveIff (hf w)).mp (P.margin w hw).2
  have h₁ := (h z).convex P.a P.b (f w) P.ab hb
  have h₂ := (h z).convex P.b (f w) (f z) hb hwz
  have h₃ : P.m ≤ secant (u z) (f w) (f z) :=
    Scalar.trans (P.slope z hz) (Scalar.trans h₁ h₂)
  have h₄ : P.m * (f z - f w) ≤ u z (f z) - u z (f w) :=
    (Scalar.slopeBound hwz).mp h₃
  have heq : u z (f z) = u w (f w) := (hf z).trans (hf w).symm
  rw [heq] at h₄
  exact Scalar.trans h₄ (P.oscillation z w hz hw (f w) hb hd)

/-- Alternatives for transferring regularity. The bounded case takes
regular = True, with local bounds proved separately. In the implicit case
the appropriate implicit function theorem remains an analytic input. -/
inductive Control (A : Atlas R Z D I S) (u : Z → R → R) (c : R) : Prop where
  | bounded (trivialReg : ∀ f, A.regular f)
  | continuous (upperTest : ∀ t, A.isOpen (fun z => c < u z t))
      (recognize : ∀ f, Lower A.isOpen f → Upper A.isOpen f → A.regular f)
  | implicitFn (upperTest : ∀ t, A.isOpen (fun z => c < u z t))
      (deriv : Z → R → R)
      (support : ∀ z t a, a < t → secant (u z) a t ≤ deriv z t)
      (ift : ∀ f, Lower A.isOpen f → Upper A.isOpen f → (∀ z, u z (f z) = c) →
        (∀ z, Scalar.zero < deriv z (f z)) → A.regular f)
  | holder (g : Z → Z → R)
      (patches : ∀ x, ∃ B, A.isOpen B ∧ B x ∧ Nonempty (Patch u c g B))
      (recognize : ∀ f, LocalEstimate A.isOpen g f → A.regular f)

/-- Local Hölder calculus at a fixed exponent. Division by a positive
Hölder denominator is permitted locally, without a global lower bound. -/
structure HolderOps (Z R : Type) [Scalar R] where
  holds : (Z → R) → Prop
  constants : ∀ a, holds (fun _ => a)
  negative : ∀ f, holds f → holds (fun z => -(f z))
  sum : ∀ f g, holds f → holds g → holds (fun z => f z + g z)
  product : ∀ f g, holds f → holds g → holds (fun z => f z * g z)
  quotient : ∀ f g, holds f → holds g → (∀ z, Scalar.zero < g z) →
    holds (fun z => f z / g z)

/-- Polynomials in functions allowed as coefficients in the jet formula. -/
inductive Polynomial (atom : (Z → R) → Prop) : (Z → R) → Prop where
  | input (f) (h : atom f) : Polynomial atom f
  | constant (a : R) : Polynomial atom (fun _ => a)
  | negative {f} (p : Polynomial atom f) : Polynomial atom (fun z => -(f z))
  | sum {f g} (p : Polynomial atom f) (q : Polynomial atom g) :
      Polynomial atom (fun z => f z + g z)
  | product {f g} (p : Polynomial atom f) (q : Polynomial atom g) :
      Polynomial atom (fun z => f z * g z)

theorem Polynomial.holder {atom : (Z → R) → Prop} {f : Z → R}
    (p : Polynomial atom f) (H : HolderOps Z R) (ha : ∀ v, atom v → H.holds v) :
    H.holds f := by
  induction p with
  | input v h => exact ha v h
  | constant a => exact H.constants a
  | negative _ ih => exact H.negative _ ih
  | sum _ _ ih ik => exact H.sum _ _ ih ik
  | product _ _ ih ik => exact H.product _ _ ih ik

/-- For k ≥ 1 the polynomial uses derivatives of f up to k-1 and
derivatives of U up to k evaluated on the graph of f. -/
def jetInput (low : (Z → R) → (Z → R) → Prop) (mixed : (Z → R → R) → Prop)
    (f v : Z → R) : Prop :=
  low f v ∨ ∃ d, mixed d ∧ v = fun z => d z (f z)

structure JetData (A : Atlas R Z D I S) (u : Z → R → R) (c : R) where
  H : HolderOps Z R
  ck : (Z → R) → Prop
  low : (Z → R) → (Z → R) → Prop
  top : (Z → R) → (Z → R) → Prop
  mixed : (Z → R → R) → Prop
  upperTest : ∀ t, A.isOpen (fun z => c < u z t)
  dt : Z → R → R
  support : ∀ z t a, a < t → secant (u z) a t ≤ dt z t
  derivative : mixed dt
  ift : ∀ f, Lower A.isOpen f → Upper A.isOpen f → (∀ z, u z (f z) = c) →
    (∀ z, Scalar.zero < dt z (f z)) → ck f
  lowerHolder : ∀ f, ck f → ∀ v, low f v → H.holds v
  graphHolder : ∀ f, ck f → ∀ d, mixed d → H.holds (fun z => d z (f z))
  differentiate : ∀ f, ck f → (∀ z, u z (f z) = c) → (∀ z, Scalar.zero < dt z (f z)) →
    ∀ v, top f v → ∃ p, Polynomial (jetInput low mixed f) p ∧
      v = fun z => -(p z) / dt z (f z)
  recognize : ∀ f, ck f → (∀ v, top f v → H.holds v) → A.regular f

/-- The Cᵏ implicit function theorem plus the differentiated identity
suffices for the higher Hölder case. -/
theorem JetData.control {u : Z → R → R} {c : R} (J : JetData A u c) : Control A u c := by
  refine Control.implicitFn J.upperTest J.dt J.support ?_
  intro f hl hu hf hs
  have hck := J.ift f hl hu hf hs
  have ha : ∀ v, jetInput J.low J.mixed f v → J.H.holds v := by
    intro v hv
    rcases hv with h | ⟨d, hd, e⟩
    · exact J.lowerHolder f hck v h
    · rw [e]
      exact J.graphHolder f hck d hd
  apply J.recognize f hck
  intro v hv
  obtain ⟨p, hp, e⟩ := J.differentiate f hck hf hs v hv
  rw [e]
  exact J.H.quotient _ _ (J.H.negative _ (hp.holder J.H ha))
    (J.graphHolder f hck J.dt J.derivative) hs

/-- Restricted pullback via the harmonic extension of boundary data.
In the intended application a holomorphic function with this real part
exists only on the open disc. No boundary extension of it is assumed. -/
def liftDisc (A : Atlas R Z D I S) (u : Z → R → R) (d : D) (b : S → R) : I → R :=
  fun p => u (A.interior d p) (A.harmonic b p)

/-- Information required from a circle-averaged psh exhaustion before
selecting any radii. For arbitrary exhaustions one first truncates at zero. -/
structure Family (A : Atlas R Z D I S) where
  u : Z → R → R
  c : R
  levels : ∀ z, LevelData (u z) c
  shift : ∀ z w a, A.overlap z w a → ∀ t, u w (t + a) = u z t
  openSublevel : ∀ t, A.isOpen (fun z => u z t < c)
  /-- Relative compactness of a strictly larger sublevel gives an upper
  bound on logarithmic moduli in any compact set of base charts. -/
  escape : ∀ K, A.compact K → ∃ d r : R, c < d ∧
    ∀ z, K z → ∀ t, u z t < d → t < r
  pullback : ∀ d b, A.circle.continuous b → A.subharmonic (liftDisc A u d b)
  upperLimit : ∀ d b, A.circle.continuous b → ∀ x r, u (A.boundary d x) (b x) ≤ r →
    A.limsupLE (liftDisc A u d b) x r
  control : Control A u c

/-- A compatible family of psh weights, with the analytic-disc
characterization of plurisubharmonicity written out. -/
structure Weights (A : Atlas R Z D I S) where
  psi : Z → R
  transition : ∀ z w a, A.overlap z w a → psi w = psi z - a
  upper : Upper A.isOpen psi
  bounded : ∀ K, A.compact K → BoundedOn psi K
  submean : ∀ d, psi (A.interior d A.center) ≤ A.circle.mean (fun x => psi (A.boundary d x))
  regular : A.regular psi

namespace Family

variable (F : Family A)

noncomputable def sigma (z : Z) : R := (F.levels z).radius

theorem eqLevel (z : Z) : F.u z (F.sigma z) = F.c := (F.levels z).atRadius

theorem change (z w : Z) (a : R) (hw : A.overlap z w a) :
    F.sigma w = F.sigma z + a :=
  (F.levels z).frame (F.levels w) a (F.shift z w a hw)

theorem lower : Lower A.isOpen F.sigma :=
  fun t => transportOpen (F.openSublevel t) fun z => (F.levels z).belowIff (F.eqLevel z)

theorem upper (h : ∀ t, A.isOpen (fun z => F.c < F.u z t)) :
    Upper A.isOpen F.sigma :=
  fun t => transportOpen (h t) fun z => (F.levels z).aboveIff (F.eqLevel z)

theorem commonLower (ts : List R) : ∃ l : R, ∀ t, t ∈ ts → l ≤ t := by
  induction ts with
  | nil => exact ⟨Scalar.zero, fun _ h => by cases h⟩
  | cons a ts ih =>
    obtain ⟨b, hb⟩ := ih
    have hmin : ∃ l : R, l ≤ a ∧ l ≤ b := by
      by_cases hab : a < b
      · exact ⟨a, Scalar.refl _, Scalar.weak hab⟩
      · exact ⟨b, Scalar.leNotLt.mpr hab, Scalar.refl _⟩
    obtain ⟨l, hla, hlb⟩ := hmin
    refine ⟨l, ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with e | h
    · rw [e]
      exact hla
    · exact Scalar.trans hlb (hb t h)

/-- The inner barrier follows from an open cover. For a discontinuous
exhaustion the outer barrier instead uses the larger sublevel. -/
theorem barriers (K : Z → Prop) (hk : A.compact K) :
    ∃ l r : R, ∀ z, K z → F.u z l < F.c ∧ F.c < F.u z r := by
  have hcov : ∀ z, K z → ∃ t, F.u z t < F.c := by
    intro z _
    obtain ⟨a, _, ha⟩ := (F.levels z).left F.c
    exact ⟨a, ha⟩
  obtain ⟨ts, hts⟩ := A.finiteCover K hk (fun t z => F.u z t < F.c) F.openSublevel hcov
  obtain ⟨l, hl⟩ := commonLower ts
  obtain ⟨d, r, hd, hr⟩ := F.escape K hk
  refine ⟨l, r, ?_⟩
  intro z hz
  obtain ⟨t, hmem, ht⟩ := hts z hz
  constructor
  · have hbelow := ((F.levels z).belowIff (F.eqLevel z)).mp ht
    apply ((F.levels z).belowIff (F.eqLevel z)).mpr
    exact Scalar.ltNotLe.mpr fun h =>
      Scalar.ltNotLe.mp hbelow (Scalar.trans h (hl t hmem))
  · have hlarge : d ≤ F.u z r := Scalar.leNotLt.mpr fun h =>
      Scalar.ltNotLe.mp (hr z hz r h) (Scalar.refl _)
    exact Scalar.ltLe hd hlarge

theorem bounded (K : Z → Prop) (hk : A.compact K) : BoundedOn F.sigma K := by
  obtain ⟨l, r, h⟩ := F.barriers K hk
  refine ⟨l, r, ?_⟩
  intro z hz
  exact ⟨Scalar.weak (((F.levels z).belowIff (F.eqLevel z)).mp (h z hz).1),
    Scalar.weak (((F.levels z).aboveIff (F.eqLevel z)).mp (h z hz).2)⟩

theorem regular : A.regular F.sigma := by
  cases F.control with
  | bounded h => exact h F.sigma
  | continuous ht h => exact h _ F.lower (F.upper ht)
  | implicitFn ht dt support ift =>
    apply ift _ F.lower (F.upper ht) F.eqLevel
    intro z
    exact (F.levels z).transverse (F.eqLevel z) _ (support z (F.sigma z))
  | holder g patches h =>
    apply h
    intro x
    obtain ⟨B, ho, hx, ⟨P⟩⟩ := patches x
    exact ⟨B, P.m, P.C, ho, hx, P.mPos, P.cPos, P.estimate F.levels F.sigma F.eqLevel⟩

/-- The maximum principle and the closed sublevel test convert any
continuous boundary minorant into a lower barrier for the radius. -/
theorem discComparison (d : D) (b : S → R) (hc : A.circle.continuous b)
    (hb : ∀ x, b x ≤ F.sigma (A.boundary d x)) (p : I) :
    A.harmonic b p ≤ F.sigma (A.interior d p) := by
  apply ((F.levels (A.interior d p)).closedIff (F.eqLevel _)).mp
  refine A.maximum (liftDisc A F.u d b) F.c (F.pullback d b hc) ?_ p
  intro x
  apply F.upperLimit d b hc x F.c
  exact ((F.levels (A.boundary d x)).closedIff (F.eqLevel _)).mpr (hb x)

theorem radiusMean (d : D) :
    A.circle.mean (fun x => F.sigma (A.boundary d x)) ≤ F.sigma (A.interior d A.center) := by
  have hb : BoundedOn (fun x => F.sigma (A.boundary d x)) (fun _ => True) := by
    obtain ⟨l, r, h⟩ := F.bounded _ (A.boundaryCompact d)
    exact ⟨l, r, fun x _ => h (A.boundary d x) ⟨x, rfl⟩⟩
  have hl : Lower A.circle.isOpen (fun x => F.sigma (A.boundary d x)) :=
    fun t => A.boundaryContinuous d _ (F.lower t)
  apply A.circle.boundMean hb hl
  intro b hc h
  rw [← A.centerMean b hc]
  exact F.discComparison d b hc h A.center

noncomputable def weights : Weights A where
  psi := fun z => -(F.sigma z)
  transition := by
    intro z w a hw
    exact (congrArg Neg.neg (F.change z w a hw)).trans (Scalar.negAdd _ _)
  upper := fun t => transportOpen (F.lower (-t)) fun _ => Scalar.negLt.symm
  bounded := by
    intro K hk
    obtain ⟨l, r, h⟩ := F.bounded K hk
    exact ⟨-r, -l, fun z hz =>
      ⟨Scalar.negLe.mpr (h z hz).2, Scalar.negLe.mpr (h z hz).1⟩⟩
  submean := by
    intro d
    change -(F.sigma (A.interior d A.center)) ≤
      A.circle.mean (fun x => -(F.sigma (A.boundary d x)))
    rw [A.circle.meanNeg (fun x => F.sigma (A.boundary d x))]
    exact Scalar.negLe.mpr (F.radiusMean d)
  regular := A.regularNeg _ F.regular

end Family

/-- The analytic construction, with compatible weights as the output.
Specialize `control` to the bounded alternative for Proposition 3.5. -/
theorem toWeights {E : Type} (average : E → Nonempty (Family A)) :
    Nonempty E → Nonempty (Weights A) := by
  rintro ⟨e⟩
  obtain ⟨F⟩ := average e
  exact ⟨F.weights⟩

/-- The conditional bundle equivalence. The construction of the averaged
family, the realization of the weights, and the dual-norm construction
are explicit dependencies. -/
theorem criterion {E M : Type} (average : E → Nonempty (Family A))
    (interpret : Weights A → Nonempty M) (norm : Nonempty M → Nonempty E) :
    Nonempty E ↔ Nonempty M := by
  refine ⟨?_, norm⟩
  intro h
  obtain ⟨w⟩ := toWeights average h
  exact interpret w

end ChenXiao.Radius
