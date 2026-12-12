import Std

/-!
# Chen and Xiao, arXiv:2612.09791v1

Partial Lean 4.24.0 formalization. The principal results require
explicit analytic and geometric inputs. See STATUS.md in the
source project for their mathematical scope.
-/

/- Original module: ChenXiao.Radius -/
section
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
end

/- Original module: ChenXiao.Bundle -/
section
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
end

/- Original module: ChenXiao.Annulus -/
section
/-!
# Geometric construction of the radial profiles in Sections 3.1 and 3.2

On an annulus subtract m log |λ|² from a radial subharmonic function.
The maximum principle bounds any middle circle by one of the two boundary
values. All arguments here work without lower semicontinuity in the base.
-/

namespace ChenXiao.Annulus

open Radius

variable {R X G Z D I S : Type} [Scalar R]

/-- Two elementary rearrangements and the one-sided continuity of an
affine function. The order is dense and unbounded above. -/
structure Affine (R : Type) [Scalar R] : Prop where
  dense : ∀ a b : R, a < b → ∃ t, a < t ∧ t < b
  large : ∀ a b : R, ∃ t, a < t ∧ b < t
  rearrange : ∀ a b u v m : R, u - m * a ≤ v - m * b ↔ m * (b - a) ≤ v - u
  upper : ∀ a b u v m : R, a < b →
    (v - m * b ≤ u - m * a ↔ (v - u) / (b - a) ≤ m)
  left : ∀ u c t m : R, c < u → ∃ x, x < t ∧ c - m * x < u - m * t
  mono : ∀ u v s : R, u ≤ v → u - s ≤ v - s

def BoundaryMax (u : R → R) : Prop :=
  ∀ a b d m, a < b → b < d →
    u b - m * b ≤ u a - m * a ∨ u b - m * b ≤ u d - m * d

theorem convex (l : Affine R) {u : R → R} (h : BoundaryMax u)
    (a b d : R) (ab : a < b) (bd : b < d) :
    secant u a b ≤ secant u b d := by
  apply Scalar.leNotLt.mpr
  intro ht
  obtain ⟨m, lo, hi⟩ := l.dense _ _ ht
  rcases h a b d m ab bd with left | right
  · exact Scalar.ltNotLe.mp hi ((l.upper a b _ _ m ab).mp left)
  · exact Scalar.ltNotLe.mp lo
      ((Scalar.slopeBound bd).mpr ((l.rearrange b d _ _ m).mp right))

/-- On the left of t use any secant starting at t as an upper bound
on the slope. This prevents a jump up to u(t) across the chosen level. -/
theorem persists (l : Affine R) {u : R → R} (h : BoundaryMax u)
    (c t : R) (hc : c < u t) : ∃ x, x < t ∧ c < u x := by
  obtain ⟨b, hb, _⟩ := l.large t t
  let m := secant u t b
  obtain ⟨x, hx, ht⟩ := l.left (u t) c t m hc
  have bound := (l.upper x t (u x) (u t) m hx).mpr (convex l h x t b hx hb)
  refine ⟨x, hx, Scalar.ltNotLe.mpr ?_⟩
  intro hxc
  exact Scalar.ltNotLe.mp ht (Scalar.trans bound (l.mono _ _ _ hxc))

/-- The geometric data refer to the mean q, before selecting a level root.
escapeCompact bounds the logarithmic parameter over a compact base patch
when the corresponding point of the total space lies in a compact set. -/
structure Charts (s : Bundle.Scale R) (B : Bundle.Space X R)
    (A : Atlas R Z D I S) (action : Bundle.Action G X)
    (ray : Z → R → X) (q : X → R) where
  order : ∀ x y, s.lt x y ↔ x < y
  line : Affine R
  c : R
  singleton : ∀ z, A.compact (fun w => w = z)
  escapeCompact : ∀ K, A.compact K → ∀ L, B.compact L →
    ∃ r : R, ∀ z, K z → ∀ t, L (ray z t) → t < r
  atZero : ∀ z t, ∃ a, a < t ∧ q (ray z a) < c
  uscRay : ∀ z t, q (ray z t) < c → ∃ d, t < d ∧ q (ray z d) < c
  annulus : ∀ z, BoundaryMax (fun t => q (ray z t))
  rotate : ∀ z w a, A.overlap z w a → ∀ t,
    ∃ k, ray w (t + a) = action.act k (ray z t)
  opened : ∀ t, A.isOpen (fun z => q (ray z t) < c)
  pullback : ∀ d b, A.circle.continuous b →
    A.subharmonic (liftDisc A (fun z t => q (ray z t)) d b)
  upperLimit : ∀ d b, A.circle.continuous b → ∀ x r, q (ray (A.boundary d x) (b x)) ≤ r →
    A.limsupLE (liftDisc A (fun z t => q (ray z t)) d b) x r
  regularity : Control A (fun z t => q (ray z t)) c

namespace Charts

variable {s : Bundle.Scale R} {B : Bundle.Space X R} {A : Atlas R Z D I S}
    {action : Bundle.Action G X} {ray : Z → R → X} {q : X → R}
    (p : Charts s B A action ray q)

theorem escape (he : Bundle.Exhausts s B q) (K : Z → Prop) (hk : A.compact K) :
    ∃ d r, p.c < d ∧ ∀ z, K z → ∀ t, q (ray z t) < d → t < r := by
  obtain ⟨d, hd, _⟩ := p.line.large p.c p.c
  obtain ⟨L, hL, sub⟩ := he d
  obtain ⟨r, hr⟩ := p.escapeCompact K hk L hL
  exact ⟨d, r, hd, fun z hz t ht => hr z hz t (sub _ ((p.order _ _).mpr ht))⟩

theorem levels (he : Bundle.Exhausts s B q) (z : Z) :
    LevelData (fun t => q (ray z t)) p.c := by
  refine ⟨p.atZero z, ?_, p.uscRay z, persists p.line (p.annulus z) p.c,
    convex p.line (p.annulus z)⟩
  intro t
  obtain ⟨d, r, hd, bound⟩ := p.escape he _ (p.singleton z)
  obtain ⟨b, ht, hr⟩ := p.line.large t r
  refine ⟨b, ht, Scalar.ltNotLe.mpr ?_⟩
  intro h
  have hlt : q (ray z b) < d :=
    Scalar.ltNotLe.mpr fun bad => Scalar.ltNotLe.mp hd (Scalar.trans bad h)
  exact Scalar.ltNotLe.mp hr (Scalar.weak (bound z rfl b hlt))

def family (he : Bundle.Exhausts s B q) (inv : ∀ k x, q (action.act k x) = q x) :
    Family A where
  u := fun z t => q (ray z t)
  c := p.c
  levels := p.levels he
  shift := by
    intro z w a hw t
    obtain ⟨k, h⟩ := p.rotate z w a hw t
    rw [h, inv]
  openSublevel := p.opened
  escape := p.escape he
  pullback := p.pullback
  upperLimit := p.upperLimit
  control := p.regularity

end Charts
end ChenXiao.Annulus
end

/- Original module: ChenXiao.Surface -/
section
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
end

/- Original module: ChenXiao.Boundary -/
section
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
end

/- Original module: ChenXiao.Modification -/
section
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
end

/- Original module: ChenXiao.Exhaustion -/
section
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
end

/- Original module: ChenXiao.Maximum -/
section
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
end

/- Original module: ChenXiao.Disc -/
section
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
end

/- Original module: ChenXiao.Stein -/
section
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
end

/- Original module: ChenXiao.Descent -/
section
/-!
# Theorems 1.3 and 1.4 with a common disc test

For 1.3 the quantifier over resolutions is represented by an arbitrary
indexed family with one designated good resolution. For 1.4 the target
and the component families are part of Stein.Setting. The point-set and
order arguments are independent of the analytic realizations.
-/

namespace ChenXiao

open Analysis
open Analysis.Value (fin bot)
open Radius (Scalar)

section Normal
variable {R T Y : Type} [Scalar R]

structure LocalFunctions (D : Domain Y T R) where
  C : Type
  re : C → R
  hol : (Y → Prop) → (Y → C) → Prop

def LocalFunctions.realPart {D : Domain Y T R} (A : LocalFunctions D)
    (u : Y → Value R) (y : Y) : Prop :=
  ∃ U g, D.space.opened U ∧ U y ∧ A.hol U g ∧ ∀ z, U z → u z = fin (A.re (g z))

/-- The three alternatives, including the assertion for every resolution.
The input NormalData pertains only to the chosen good resolution g. -/
theorem theorem13 {J : Type} {X : J → Type} {E : Domain Y T R}
    {D : (i : J) → Domain (X i) T R} {sy : (Y → Value R) → Prop}
    {sx : (i : J) → (X i → Value R) → Prop}
    (p : ∀ i, DiscResolution (D i) E (sx i) sy) (g : J)
    (sing : Y → Prop) (A : LocalFunctions E)
    (data : Surface.NormalData (p g).resolution.projection sing A.realPart) :
    (Has E ↔ ∃ i, Has (D i)) ∧
    (Has E ↔ ∃ u, Psh E u ∧ sy u ∧ Exhausts E.space u ∧
      ∀ y, sing y → A.realPart u y) ∧
    (∀ u, Psh E u → sy u → Exhausts E.space u → ∀ i,
      Psh (D i) (u ∘ (p i).map) ∧ sx i (u ∘ (p i).map) ∧
      Exhausts (D i).space (u ∘ (p i).map)) := by
  obtain ⟨resolution, adapted, pullAll⟩ := Surface.normalSurface
    (fun i => (p i).resolution.projection) (fun i => (p i).resolution.descent) g sing A.realPart data
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨i, hi⟩ := resolution.mp ((surface_has sy).mpr h)
      exact ⟨i, (surface_has (sx i)).mp hi⟩
    · rintro ⟨i, hi⟩
      exact (surface_has sy).mp (resolution.mpr ⟨i, (surface_has (sx i)).mpr hi⟩)
  · constructor
    · intro h
      obtain ⟨u, hu, hs, he, hr⟩ := adapted.mp ((surface_has sy).mpr h)
      exact ⟨u, hu, hs, (surface_exhausts sy).mp he, hr⟩
    · rintro ⟨u, hu, _, he, _⟩
      exact ⟨u, hu, he⟩
  · intro u hu hs he i
    obtain ⟨h, k, e⟩ := pullAll u hu hs ((surface_exhausts sy).mpr he) i
    exact ⟨h, k, (surface_exhausts (sx i)).mp e⟩

end Normal

section Fibers
variable {X S T : Type} {F : X → S} {D : Stein.Setting F} [Scalar D.R]
variable {M : Domain X T D.R}

/-- Inputs relating the local geometry of a map to the source domain.
The sublevel theorem here is the external [24, Proposition 4.4].
The parameter u is the original exhaustion, possibly minus infinity. -/
structure FiberGeometry (D : Stein.Setting F) [Scalar D.R]
    (M : Domain X T D.R) (u : X → Value D.R) : Prop where
  topo : Topology M.space
  compact : D.compact = M.space.compact
  closed : ∀ A, D.closed A → M.space.opened (fun x => ¬ A x)
  order : ∀ a b, D.lt a b ↔ a < b
  levelMono : ∀ n m, n ≤ m → D.level n ≤ D.level m
  cofinal : ∀ a, ∃ n, a < D.level n
  positive : ∀ n, Scalar.zero < D.level n
  rho : ∀ x, fin (D.rho x) = Value.join (u x) (fin Scalar.zero)
  connected : ∀ s C, Stein.CompactPart D s C → Modification.ConnectedOn M.space C
  support : Nonempty (Support M)
  access : ∀ s C, Stein.CompactPart D s C → Accessible M C
  sublevel : ∀ v : X → Value D.R, Psh M v → Exhausts M.space v →
    ∀ U, D.hc U → ∀ c, D.hc (fun x => U x ∧ v x < fin c)

namespace FiberGeometry
variable {u : X → Value D.R} (g : FiberGeometry D M u)
include g

theorem identify (n : Nat) :
    Stein.stage D n = (fun x => u x < fin (D.level n)) := by
  funext x
  apply propext
  unfold Stein.stage
  rw [g.order]
  change fin (D.rho x) < fin (D.level n) ↔ _
  rw [g.rho, Value.join_iff]
  exact ⟨And.left, fun h => ⟨h, g.positive n⟩⟩

theorem stages (hp : Psh M u) (he : Exhausts M.space u)
    (closedUnions : Stein.ClosedUnions D) : Stein.Exhaustion D where
  cofinal := by
    intro t
    obtain ⟨n, hn⟩ := g.cofinal t
    exact ⟨n, (g.order _ _).mpr hn⟩
  increasing := by
    intro n m h x hx
    exact (g.order _ _).mpr (Scalar.ltLe ((g.order _ _).mp hx) (g.levelMono n m h))
  enclosure := by
    intro n
    rw [g.identify, g.compact]
    exact he _
  closedSubset := by
    intro A K ha hk sub
    rw [g.compact] at hk ⊢
    have cut : (fun x => K x ∧ ¬ ¬ A x) = A := by
      funext x
      exact propext ⟨fun h => Classical.byContradiction h.2, fun h => ⟨sub x h, fun h' => h' h⟩⟩
    rw [← cut]
    exact M.space.diffOpen hk (g.closed A ha)
  closedBlock := Stein.closedBlockOfUnions closedUnions
  maximum := by
    intro s C hc x y hx hy
    have k : M.space.compact C := g.compact ▸ hc.2
    obtain ⟨support⟩ := g.support
    have eq := constant_compact g.topo k (g.connected s C hc)
      (support.maximum (g.access s C hc)) hp x y hx hy
    apply Value.fin.inj
    rw [g.rho x, g.rho y, eq]
  sublevel := by
    intro U h n
    rw [g.identify]
    exact g.sublevel u hp he U h _

end FiberGeometry

/-- Theorem 1.4, allowing a discontinuous and extended-valued exhaustion.
The local Stein and relative reduction inputs are separate from it. -/
theorem theorem14 {u : X → Value D.R} (g : FiberGeometry D M u)
    (hp : Psh M u) (he : Exhausts M.space u)
    (localRules : Stein.LocalRules D)
    (reductions : Stein.Reductions D (g.stages hp he localRules.closedUnions))
    (fibers : ∀ s C, D.comp s C → M.space.compact C ∨ D.stein C) :
    D.hc (Stein.Full X) := by
  apply Stein.theorem61 ⟨g.stages hp he localRules.closedUnions, reductions, localRules⟩
  intro s C hc
  rw [g.compact]
  exact fibers s C hc

end Fibers
end ChenXiao
end

/- Original module: ChenXiao.Grauert -/
section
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
end

/- Original module: ChenXiao.Levi -/
section
/-!
# Two coefficient computations in (3.11)

All input data are real and imaginary parts of directional derivatives.
These calculations concern the second jets. The rules identifying these
coefficients with derivatives of the actual compositions require calculus.
-/

namespace ChenXiao.Levi

variable {K : Type} [Lean.Grind.CommRing K]

def sq (x y : K) := x * x + y * y

/-- The value of the exponential is an arbitrary positive scalar. The
coordinates (x,y), (a,b) and (u,v) represent λ, ∂ϕ(ξ) and η. -/
def expanded (e x y a b u v H : K) : K :=
  e * (sq u v + 2 * (u * (x * a - y * b) + v * (x * b + y * a)) +
    sq x y * (sq a b + H))

theorem completeSquare (e x y a b u v H : K) :
    expanded e x y a b u v H =
      e * (sq (u + (x * a - y * b)) (v + (x * b + y * a)) + sq x y * H) := by
  unfold expanded sq
  grind

/-- Take η = -λ ∂ϕ(ξ) to kill the square in the converse test. -/
theorem horizontal (e x y a b H : K) :
    expanded e x y a b (-(x * a - y * b)) (-(x * b + y * a)) H =
      e * (sq x y * H) := by
  rw [completeSquare]
  unfold sq
  grind

/-- With V(z,ζ) = U(z,Re ζ), let V₂ be its Levi form in the direction
(ξ,2∂σ(ξ)). The four coefficients are those of U in that direction.
Here a+ib is ∂σ(ξ), p+iq is U_zt(ξ), and K is the real scalar ring. -/
def tangent (H p q tt a b : K) : K :=
  H + 2 * (p * a + q * b) + tt * sq a b

theorem implicitIdentity (H p q tt a b ut sigmaLevi : K)
    (twiceDifferentiated :
      H + p*a + q*b + (p*a + q*b) + tt*a*a + tt*b*b + ut*sigmaLevi = 0) :
    ut * (-sigmaLevi) = tangent H p q tt a b := by
  unfold tangent sq
  grind

variable [LE K]

structure Signs (K : Type) [Lean.Grind.CommRing K] [LE K] : Prop where
  square : ∀ x : K, 0 ≤ x*x
  sum : ∀ x y : K, 0 ≤ x → 0 ≤ y → 0 ≤ x+y
  product : ∀ x y : K, 0 ≤ x → 0 ≤ y → 0 ≤ x*y
  cancel : ∀ x y : K, 0 ≤ x → x ≠ 0 → 0 ≤ x*y → 0 ≤ y

theorem sq_nonneg (s : Signs K) (x y : K) : 0 ≤ sq x y :=
  s.sum _ _ (s.square x) (s.square y)

theorem normTest (s : Signs K) (e x y a b H : K)
    (he : 0 ≤ e) (hh : 0 ≤ H) (u v : K) :
    0 ≤ expanded e x y a b u v H := by
  rw [completeSquare]
  exact s.product _ _ he (s.sum _ _ (sq_nonneg s _ _) (s.product _ _ (sq_nonneg s x y) hh))

theorem normTestIff (s : Signs K) (e x y a b H : K)
    (he : 0 ≤ e) (he' : e ≠ 0) (off : sq x y ≠ 0) :
    (∀ u v, 0 ≤ expanded e x y a b u v H) ↔ 0 ≤ H := by
  refine ⟨?_, normTest s e x y a b H he⟩
  intro h
  have low := h (-(x * a - y * b)) (-(x * b + y * a))
  rw [horizontal] at low
  exact s.cancel _ _ (sq_nonneg s x y) off (s.cancel _ _ he he' low)

theorem implicitTest (s : Signs K) (H p q tt a b ut sigmaLevi : K)
    (twiceDifferentiated :
      H + p*a + q*b + (p*a + q*b) + tt*a*a + tt*b*b + ut*sigmaLevi = 0)
    (semipositive : 0 ≤ tangent H p q tt a b) (up : 0 ≤ ut) (nz : ut ≠ 0) :
    0 ≤ -sigmaLevi := by
  apply s.cancel _ _ up nz
  rw [implicitIdentity H p q tt a b ut sigmaLevi twiceDifferentiated]
  exact semipositive

end ChenXiao.Levi
end

/- Original module: ChenXiao.Projective -/
section
/-!
# The projective completion in (3.12)

The quotient calculation uses the group of nonzero scalars, a fiberwise
action and a zero section. It does not require an additive structure on the
fibers. A separate list of geometric inputs specifies regularity of the
coordinate maps and the algebraic structure of the ambient variety.
-/

namespace ChenXiao.Projective

open ChenXiao.Modification (Space Connected ConnectedOn)

variable {X : Type}

/-- Here X is the total space of E. The intended scalar group is ℂˣ. -/
structure Bundle (X : Type) where
  B : Type
  π : X → B
  zero : B → X
  sectionLaw : ∀ y, π (zero y) = y
  G : Type
  one : G
  mul : G → G → G
  inv : G → G
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  oneMul : ∀ a, mul one a = a
  mulOne : ∀ a, mul a one = a
  invMul : ∀ a, mul (inv a) a = one
  mulInv : ∀ a, mul a (inv a) = one
  act : G → X → X
  identityAct : ∀ x, act one x = x
  productAct : ∀ a b x, act (mul a b) x = act a (act b x)
  fiberAct : ∀ a x, π (act a x) = π x
  zeroAct : ∀ a y, act a (zero y) = zero y

namespace Bundle

variable (b : Bundle X)

theorem cancel (g a : b.G) : b.mul (b.inv (b.mul g a)) g = b.inv a := by
  calc
    _ = b.mul (b.mul (b.inv (b.mul g a)) g) b.one := (b.mulOne _).symm
    _ = b.mul (b.mul (b.inv (b.mul g a)) g) (b.mul a (b.inv a)) := by rw [b.mulInv]
    _ = b.mul (b.mul (b.inv (b.mul g a)) (b.mul g a)) (b.inv a) := by
      rw [← b.assoc, b.assoc (b.inv (b.mul g a)) g a]
    _ = b.inv a := by rw [b.invMul, b.oneMul]

theorem unscale (g : b.G) (x : X) : b.act (b.inv g) (b.act g x) = x := by
  rw [← b.productAct, b.invMul, b.identityAct]

/-- The first coordinate is zero for none and a nonzero scalar for some.
Only the simultaneous zero is excluded. -/
structure Pair where
  first : Option b.G
  second : X
  valid : first = none → second ≠ b.zero (b.π second)

def same (u v : b.Pair) : Prop :=
  ∃ g, v.first = u.first.map (b.mul g) ∧ v.second = b.act g u.second

def orbits : Setoid b.Pair where
  r := b.same
  iseqv := by
    constructor
    · intro u
      refine ⟨b.one, ?_, (b.identityAct u.second).symm⟩
      cases u.first with
      | none => rfl
      | some a => exact congrArg some (b.oneMul a).symm
    · rintro u v ⟨g, h, k⟩
      refine ⟨b.inv g, ?_, ?_⟩
      · rw [h]
        cases u.first with
        | none => rfl
        | some a =>
          change some a = some (b.mul (b.inv g) (b.mul g a))
          rw [← b.assoc, b.invMul, b.oneMul]
      · rw [k, b.unscale]
    · rintro u v w ⟨g, h, k⟩ ⟨a, e, d⟩
      refine ⟨b.mul a g, ?_, ?_⟩
      · rw [e, h]
        cases u.first with
        | none => rfl
        | some t => exact congrArg some (b.assoc a g t).symm
      · rw [d, k, b.productAct]

abbrev Ambient := Quotient b.orbits

def point (u : b.Pair) : b.Ambient := Quotient.mk b.orbits u

/-- Simultaneous multiplication by any nonzero scalar is everywhere defined. -/
def scale (g : b.G) (u : b.Pair) : b.Pair where
  first := u.first.map (b.mul g)
  second := b.act g u.second
  valid := by
    intro h hz
    have e : u.first = none := by
      cases h' : u.first with
      | none => rfl
      | some a => rw [h'] at h; cases h
    rw [b.fiberAct] at hz
    have k := congrArg (b.act (b.inv g)) hz
    rw [b.unscale, b.zeroAct] at k
    exact u.valid e k

theorem point_scale (g : b.G) (u : b.Pair) : b.point (b.scale g u) = b.point u :=
  (Quotient.sound (s := b.orbits) (a := u) (b := b.scale g u) ⟨g, rfl, rfl⟩).symm

def projection : b.Ambient → b.B :=
  Quotient.lift (fun u : b.Pair => b.π u.second) (by
    rintro u v ⟨g, _, e⟩
    change b.π u.second = b.π v.second
    rw [e, b.fiberAct])

/-- Normalized second coordinate v/a, with no affine value at infinity. -/
def normalize (u : b.Pair) : Option X :=
  u.first.map (fun a => b.act (b.inv a) u.second)

theorem normalize_same (u v : b.Pair) (h : b.same u v) :
    b.normalize u = b.normalize v := by
  obtain ⟨g, hf, hs⟩ := h
  unfold normalize
  rw [hf, hs]
  cases u.first with
  | none => rfl
  | some a =>
    change some (b.act (b.inv a) u.second) =
      some (b.act (b.inv (b.mul g a)) (b.act g u.second))
    rw [← b.productAct, b.cancel]

def ratio : b.Ambient → Option X :=
  Quotient.lift b.normalize b.normalize_same

def embed (x : X) : b.Ambient :=
  b.point ⟨some b.one, x, by intro e; cases e⟩

theorem projection_embed (x : X) : b.projection (b.embed x) = b.π x := rfl

theorem ratio_embed (x : X) : b.ratio (b.embed x) = some x := by
  change some (b.act (b.inv b.one) x) = some x
  have h : b.inv b.one = b.one := (b.mulOne _).symm.trans (b.invMul b.one)
  rw [h, b.identityAct]

theorem embed_ratio (q : b.Ambient) (x : X) (e : b.ratio q = some x) :
    b.embed x = q := by
  revert e
  refine Quotient.inductionOn q ?_
  rintro ⟨a, v, valid⟩
  cases a with
  | none => intro e; cases e
  | some g =>
    intro e
    change some (b.act (b.inv g) v) = some x at e
    symm
    apply Quotient.sound
    exact ⟨b.inv g, congrArg some (b.invMul g).symm, (Option.some.inj e).symm⟩

/-! ### The divisor at infinity as a second quotient -/

abbrev Nonzero := { x : X // x ≠ b.zero (b.π x) }

def lineOrbits : Setoid b.Nonzero where
  r := fun u v => ∃ g, v.val = b.act g u.val
  iseqv := by
    constructor
    · exact fun u => ⟨b.one, (b.identityAct u.val).symm⟩
    · rintro u v ⟨g, e⟩
      exact ⟨b.inv g, by rw [e, b.unscale]⟩
    · rintro u v w ⟨g, h⟩ ⟨a, k⟩
      exact ⟨b.mul a g, by rw [k, h, b.productAct]⟩

abbrev Lines := Quotient b.lineOrbits

def infinity : b.Lines → b.Ambient :=
  Quotient.lift (fun v : b.Nonzero => b.point ⟨none, v.val, fun _ => v.property⟩) (by
    rintro v w ⟨g, h⟩
    exact Quotient.sound (s := b.orbits) ⟨g, rfl, h⟩)

theorem infinity_injective (l m : b.Lines) (e : b.infinity l = b.infinity m) : l = m := by
  revert e
  refine Quotient.inductionOn₂ l m ?_
  intro v w h
  have h' : b.same ⟨none, v.val, fun _ => v.property⟩ ⟨none, w.val, fun _ => w.property⟩ :=
    Quotient.exact (s := b.orbits) h
  obtain ⟨g, _, hg⟩ := h'
  exact Quotient.sound (s := b.lineOrbits) ⟨g, hg⟩

def AtInfinity (q : b.Ambient) : Prop := ∃ l, b.infinity l = q

theorem infinity_iff (q : b.Ambient) : b.AtInfinity q ↔ b.ratio q = none := by
  constructor
  · rintro ⟨l, rfl⟩
    exact Quotient.inductionOn l (fun _ => rfl)
  · refine Quotient.inductionOn q ?_
    rintro ⟨a, v, h⟩
    cases a with
    | none =>
      intro _
      exact ⟨Quotient.mk b.lineOrbits ⟨v, h rfl⟩, rfl⟩
    | some g => intro e; cases e

def FinitePoint (q : b.Ambient) : Prop := ¬ b.AtInfinity q

abbrev Affine := { q : b.Ambient // b.FinitePoint q }

def affine (x : X) : b.Affine :=
  ⟨b.embed x, fun h => by
    have e := (b.infinity_iff _).mp h
    rw [b.ratio_embed] at e
    cases e⟩

def extract (a : b.Affine) : X :=
  match h : b.ratio a.val with
  | some x => x
  | none => False.elim (a.property ((b.infinity_iff _).mpr h))

theorem ratio_extract (a : b.Affine) : b.ratio a.val = some (b.extract a) := by
  unfold extract
  split
  · assumption
  · rename_i e
    exact False.elim (a.property ((b.infinity_iff _).mpr e))

theorem left_inverse (x : X) : b.extract (b.affine x) = x := by
  exact Option.some.inj ((b.ratio_extract (b.affine x)).symm.trans (b.ratio_embed x))

theorem right_inverse (a : b.Affine) : b.affine (b.extract a) = a :=
  Subtype.ext (b.embed_ratio a.val _ (b.ratio_extract a))

theorem projection_extract (a : b.Affine) : b.π (b.extract a) = b.projection a.val := by
  rw [← b.projection_embed, b.embed_ratio a.val _ (b.ratio_extract a)]

/-- The set-theoretic content of (3.12), including both inverse laws. -/
theorem affine_bijection :
    (∀ x y, b.affine x = b.affine y → x = y) ∧
      (∀ a : b.Affine, ∃ x, b.affine x = a) := by
  constructor
  · intro x y h
    exact (b.left_inverse x).symm.trans ((congrArg b.extract h).trans (b.left_inverse y))
  · exact fun a => ⟨b.extract a, b.right_inverse a⟩

/-- A connected zero section meets every connected fiber. An open
separation of X would therefore give a separation of the base. -/
theorem connected (total : Space X) (surface : Space b.B)
    (hs : Connected surface)
    (hz : ∀ U, total.opened U → surface.opened (fun a => U (b.zero a)))
    (hf : ∀ a, ConnectedOn total (fun x => b.π x = a)) : Connected total := by
  obtain ⟨⟨a⟩, hbase⟩ := hs
  refine ⟨⟨b.zero a⟩, ?_⟩
  intro U V hu hv cover disj x y _ _ hx hy
  have fiber (z : X) := hf (b.π z) U V hu hv (fun u _ => cover u trivial)
    (fun u _ => disj u trivial)
  have hzx : U (b.zero (b.π x)) := by
    rcases cover (b.zero (b.π x)) trivial with e | e
    · exact e
    · exact False.elim (fiber x _ _ rfl (b.sectionLaw _) hx e)
  have hzy : V (b.zero (b.π y)) := by
    rcases cover (b.zero (b.π y)) trivial with e | e
    · exact False.elim (fiber y _ _ (b.sectionLaw _) rfl e hy)
    · exact e
  exact hbase _ _ (hz U hu) (hz V hv) (fun s _ => cover (b.zero s) trivial)
    (fun s _ => disj (b.zero s) trivial) (b.π x) (b.π y) trivial trivial hzx hzy

end Bundle

/-! ### Geometric interpretation -/

/-- Geometric inputs for E over a projective surface. Smoothness and dimension
use the vector bundle rules. Projectivity of the ambient bundle, closedness
of the hyperplane and regularity of the two formulas require an algebraic
interpretation of the quotient. -/
structure Data (base : Space X) where
  b : Bundle X
  surface : Space b.B
  connectedSurface : Connected surface
  continuousZero : ∀ U, base.opened U → surface.opened (fun a => U (b.zero a))
  connectedFiber : ∀ a, ConnectedOn base (fun x => b.π x = a)
  dim : Nat
  surfaceDim : Nat
  rank : Nat
  two : surfaceDim = 2
  line : rank = 1
  dimensionFormula : dim = surfaceDim + rank
  smooth : Prop
  smoothSurface : Prop
  algebraicBundle : Prop
  projectiveSurface : Prop
  projectiveAmbient : Prop
  surfaceSmooth : smoothSurface
  surfaceProjective : projectiveSurface
  algebraic : algebraicBundle
  smoothTotal : smoothSurface → algebraicBundle → smooth
  projectiveBundle : projectiveSurface → algebraicBundle → projectiveAmbient
  closedZ : (b.Ambient → Prop) → Prop
  openZ : (b.Ambient → Prop) → Prop
  hyperplane : closedZ (fun q => b.ratio q = none)
  complement : ∀ D, closedZ D → openZ (fun q => ¬ D q)
  regularTo : (X → b.Ambient) → Prop
  regularFrom : ∀ D : b.Ambient → Prop, ({ q // D q } → X) → Prop
  unitRegular : regularTo b.embed
  ratioRegular : regularFrom b.FinitePoint b.extract

variable {base : Space X}

/-- A witness of quasi-projectivity in this particular projective ambient
space. It consists of a Zariski open subset and mutually inverse regular maps. -/
def Data.quasiProjective (p : Data base) : Prop :=
  p.projectiveAmbient ∧ ∃ D : p.b.Ambient → Prop, p.openZ D ∧
    ∃ (f : X → {q // D q}) (g : {q // D q} → X),
      p.regularTo (fun x => (f x).val) ∧ p.regularFrom D g ∧
      (∀ x, g (f x) = x) ∧ (∀ q, f (g q) = q)

theorem complement_open (p : Data base) : p.openZ p.b.FinitePoint := by
  have h : p.b.AtInfinity = (fun q => p.b.ratio q = none) := by
    funext q
    exact propext (p.b.infinity_iff q)
  apply p.complement p.b.AtInfinity
  rw [h]
  exact p.hyperplane

theorem quasi_projective (p : Data base) : p.quasiProjective :=
  ⟨p.projectiveBundle p.surfaceProjective p.algebraic,
    p.b.FinitePoint, complement_open p, p.b.affine, p.b.extract,
    p.unitRegular, p.ratioRegular, p.b.left_inverse, p.b.right_inverse⟩

/-- The geometric part of Theorem 1.1 for the supplied dual line bundle. -/
theorem geometry (p : Data base) :
    Connected base ∧ p.smooth ∧ p.dim = 3 ∧ p.quasiProjective := by
  refine ⟨p.b.connected base p.surface p.connectedSurface p.continuousZero p.connectedFiber,
    p.smoothTotal p.surfaceSmooth p.algebraic, ?_, quasi_projective p⟩
  rw [p.dimensionFormula, p.two, p.line]

end ChenXiao.Projective
end

/- Original module: ChenXiao.Main -/
section
/-!
# From metric weights to the threefold statements

Each occurrence of a regularity class is represented by its predicate on
charts in the volume space and in the weight atlas. The respective line
data must be supplied for the intended class. No theorem in this file
asserts that the input structures have been constructed on a manifold.
-/

namespace ChenXiao

open Radius (Scalar)
open Analysis.Value (fin)

noncomputable section

variable {R X Y : Type} [Scalar R]

/-- Use one order on the radial parameters and on exhaustion values. -/
def scale (R : Type) [Scalar R] : Bundle.Scale R := by
  classical
  exact {
    zero := Scalar.zero
    lt := (· < ·)
    le := (· ≤ ·)
    strict := fun _ _ => Scalar.ltNotLe
    trans := fun h k => Scalar.trans h k
    join := fun a b => if a ≤ b then b else a
    left := by
      intro a b t h
      split
      · rename_i k
        exact Scalar.ltLe h k
      · exact h
    right := by
      intro a b t h
      split
      · exact h
      · rename_i k
        exact Scalar.ltLe h (Scalar.weak (Scalar.ltNotLe.mpr k))
  }

/-- A witness for a finite psh exhaustion in the specified regularity class.
For the bounded-weight argument one uses the class of locally bounded
functions and truncates an arbitrary exhaustion first. -/
abbrev Witness (B : Bundle.Space X R) :=
  {q : X → R // Bundle.Good (scale R) B q ∧ Bundle.Exhausts (scale R) B q}

theorem witness_iff (B : Bundle.Space X R) :
    Nonempty (Witness B) ↔ Bundle.Has (scale R) B := by
  constructor
  · rintro ⟨⟨q, h⟩⟩
    exact ⟨q, h⟩
  · rintro ⟨q, h⟩
    exact ⟨⟨q, h⟩⟩

/-- Geometric inputs for one direction of the line criterion. The chart
parameterization and the circle action are fixed before an exhaustion is
chosen. The averaging acts on the given function. -/
structure RadialData (B : Bundle.Space X R) where
  Z : Type
  Disc : Type
  Interior : Type
  Circle : Type
  atlas : Radius.Atlas R Z Disc Interior Circle
  haar : Bundle.Average Circle (scale R)
  action : Bundle.Action Circle X
  avg : Bundle.Averaging (Witness B) (scale R) B haar action
  original : ∀ e, avg.input e = e.val
  ray : Z → R → X
  charts : ∀ q, Bundle.GoodOn (scale R) B (Bundle.whole X) q →
    (∀ k x, q (action.act k x) = q x) →
    Nonempty (Annulus.Charts (scale R) B atlas action ray q)

/-- A metric is represented by its compatible weights. The dual-norm
identities, comparison with the reference metric and local analytic
rules remain inputs. The norm is constructed by gluing local formulae. -/
structure NormData (B : Bundle.Space X R) (d : RadialData B) where
  transition : Radius.Weights d.atlas → Bundle.Transition X R
  foot : ∀ w, (transition w).index → X → d.Z
  pullback : ∀ w i x, (transition w).chart i x →
    (transition w).weight i x = w.psi (foot w i x)
  charts : ∀ w q, (∀ i x, (transition w).chart i x →
    q x = Bundle.chartNorm (transition w) i x) →
    Nonempty (Bundle.NormCharts (scale R) B q) ∧
    Nonempty (Bundle.Comparison (scale R) B q)

variable {B : Bundle.Space X R}

/-- The profile is the actual orbit mean on the chosen ray. This makes
the choice of level and the sign of the logarithmic weights inspectable. -/
theorem RadialData.profile (d : RadialData B) (e : Witness B) :
    ∃ F : Radius.Family d.atlas, ∀ z t,
      F.u z t = Bundle.orbitMean d.haar d.action e.val (d.ray z t) := by
  have valid := d.avg.eligible e
  let q := Bundle.orbitMean d.haar d.action (d.avg.input e)
  have hg : Bundle.GoodOn (scale R) B (Bundle.whole X) q :=
    ⟨d.avg.regularity e, Bundle.orbit_upper d.avg e,
      Bundle.orbit_submean d.haar d.action _ valid d.avg.rotates
        (d.avg.fubini e) (d.avg.submean e)⟩
  have inv := Bundle.orbit_invariant d.haar d.action _ valid d.avg.haar
  obtain ⟨p⟩ := d.charts q hg inv
  have he := Bundle.orbit_exhausts d.haar d.action _ valid d.avg.compactAction
    (d.avg.exhaustive e)
  refine ⟨p.family he inv, ?_⟩
  intro z t
  change Bundle.orbitMean d.haar d.action (d.avg.input e) _ = _
  rw [d.original]

theorem RadialData.metric (d : RadialData B) :
    Bundle.Has (scale R) B → Nonempty (Radius.Weights d.atlas) := by
  intro h
  obtain ⟨e⟩ := (witness_iff B).mpr h
  obtain ⟨F, _⟩ := d.profile e
  exact ⟨F.weights⟩

theorem NormData.formula {d : RadialData B} (n : NormData B d)
    (w : Radius.Weights d.atlas) :
    ∃ q, Bundle.Good (scale R) B q ∧ Bundle.Exhausts (scale R) B q ∧
      ∀ i x, (n.transition w).chart i x →
        q x = (n.transition w).mul ((n.transition w).sq i x)
          ((n.transition w).exp (w.psi (n.foot w i x))) := by
  obtain ⟨q, eq, _⟩ := Bundle.glue_norm (n.transition w)
  obtain ⟨⟨a⟩, ⟨c⟩⟩ := n.charts w q eq
  obtain ⟨g, h⟩ := Bundle.squaredNorm a c
  refine ⟨q, g, h, ?_⟩
  intro i x hx
  rw [← n.pullback w i x hx]
  exact eq i x hx

theorem NormData.exhaustion {d : RadialData B} (n : NormData B d) :
    Nonempty (Radius.Weights d.atlas) → Bundle.Has (scale R) B := by
  rintro ⟨w⟩
  obtain ⟨q, hg, he, _⟩ := n.formula w
  exact ⟨q, hg, he⟩

/-- Theorem 3.4, conditional on the analytic data for the class in question. -/
theorem lineCriterion {d : RadialData B} (n : NormData B d) :
    Bundle.Has (scale R) B ↔ Nonempty (Radius.Weights d.atlas) :=
  ⟨d.metric, n.exhaustion⟩

/-- Corollary 3.6 and the finite locally bounded version of Corollary 3.7.
The cutoff premise is unavailable for the real analytic class. -/
theorem vectorCriterion {V : Bundle.Space Y R} {d : RadialData B}
    (n : NormData B d) (p : Bundle.ProperMap (scale R) B V)
    (i : Bundle.Incidence p) (k : Bundle.Cutoff (scale R) V) :
    Bundle.Has (scale R) V ↔ Nonempty (Radius.Weights d.atlas) :=
  (Bundle.vector_reduction i k).trans (lineCriterion n)

theorem vectorNecessity {V : Bundle.Space Y R} (d : RadialData B)
    (p : Bundle.ProperMap (scale R) B V) :
    Bundle.Has (scale R) V → Nonempty (Radius.Weights d.atlas) :=
  Bundle.vectorForward p d.metric

/-- Local and global disc tests must be compatible. For the class with no
prescribed regularity, boundedness below suffices in the forward direction.
No continuity of u is required. -/
structure BoundedCharts {T : Type} (D : Analysis.Domain X T R) (B : Bundle.Space X R) : Prop where
  compact : B.compact = D.space.compact
  localize : ∀ u : X → R, Analysis.Psh D (fun x => fin (u x)) →
    (∀ x, Scalar.zero ≤ u x) → Bundle.Good (scale R) B u
  globalize : ∀ u, Bundle.Good (scale R) B u → Analysis.Psh D (fun x => fin (u x))

theorem finiteReduction {T : Type} {D : Analysis.Domain X T R} (c : BoundedCharts D B) :
    Analysis.Has D ↔ Bundle.Has (scale R) B := by
  have levels (u : X → R) : Analysis.Exhausts D.space (fun x => fin (u x)) ↔
      Bundle.Exhausts (scale R) B u := by
    unfold Analysis.Exhausts Bundle.Exhausts
    rw [c.compact]
    exact Iff.rfl
  constructor
  · rintro ⟨f, hf, he⟩
    obtain ⟨u, hu, h, lo, _⟩ := Analysis.truncate hf he Scalar.zero
    exact ⟨u, c.localize u hu lo, (levels u).mp h⟩
  · rintro ⟨u, hu, he⟩
    exact ⟨_, c.globalize u hu, (levels u).mpr he⟩

theorem boundedLine {T : Type} {D : Analysis.Domain X T R} (c : BoundedCharts D B)
    {d : RadialData B} (n : NormData B d) :
    Analysis.Has D ↔ Nonempty (Radius.Weights d.atlas) :=
  (finiteReduction c).trans (lineCriterion n)

theorem boundedVector {T : Type} {D : Analysis.Domain Y T R} {V : Bundle.Space Y R}
    (c : BoundedCharts D V) {d : RadialData B} (n : NormData B d)
    (p : Bundle.ProperMap (scale R) B V) (i : Bundle.Incidence p)
    (k : Bundle.Cutoff (scale R) V) :
    Analysis.Has D ↔ Nonempty (Radius.Weights d.atlas) :=
  (finiteReduction c).trans (vectorCriterion n p i k)

/-- Agreement of the compact sets and the one continuity condition needed
to use compact closed sublevels in Section 4. -/
structure ContinuousCharts (base : Modification.Space X) (B : Bundle.Space X R) : Prop where
  compact : B.compact = base.compact
  up : ∀ r : R, ∃ t, r < t
  lower : ∀ q, Bundle.Good (scale R) B q → ∀ c, base.opened (fun x => c < q x)

theorem chartExhaustion {base : Modification.Space X} (c : ContinuousCharts base B) :
    Bundle.Has (scale R) B ↔ Modification.Admits base (Bundle.Good (scale R) B) := by
  have levels (q : X → R) (h : Bundle.Good (scale R) B q) :
      Bundle.Exhausts (scale R) B q ↔ Modification.Exhausts base q := by
    unfold Bundle.Exhausts
    rw [c.compact]
    exact Analysis.closed_iff base q c.up (c.lower q h)
  constructor
  · rintro ⟨q, h, he⟩
    exact ⟨q, h, (levels q h).mp he⟩
  · rintro ⟨q, h, he⟩
    exact ⟨q, h, (levels q h).mpr he⟩

/-- Remaining data for the distinguished ruled surface and its dual
total space. Only the Lipschitz norm direction and C¹ radial direction
are needed. Nothing here asserts existence of an exhaustion. -/
structure Ruled (base : Modification.Space X) (L C : Bundle.Space X R) where
  lipschitz : RadialData L
  differentiable : RadialData C
  lipNorm : NormData L lipschitz
  surface : Grauert.Construction (Nonempty (Radius.Weights lipschitz.atlas))
    (Nonempty (Radius.Weights differentiable.atlas))
  lipCharts : ContinuousCharts base L
  c1Charts : ContinuousCharts base C

variable {base : Modification.Space X} {L C : Bundle.Space X R}

def Gap (base : Modification.Space X) (L C : Bundle.Space X R) : Prop :=
  Modification.Admits base (Bundle.Good (scale R) L) ∧
    ¬ Modification.Admits base (Bundle.Good (scale R) C)

/-- Analytic conclusion of Theorem 1.1 on the specified total space. -/
theorem exhaustionGap (r : Ruled base L C) : Gap base L C := by
  have h := Grauert.gap r.surface
  exact ⟨(chartExhaustion r.lipCharts).mp (r.lipNorm.exhaustion h.1),
    fun hc => h.2 (r.differentiable.metric ((chartExhaustion r.c1Charts).mpr hc))⟩

/-- Theorem 1.1 for a supplied projective realization of the ruled data.
The realization itself is a mathematical obligation. -/
theorem theorem11 (p : Projective.Data base) (r : Ruled base L C) :
    Modification.Connected base ∧ p.smooth ∧ p.dim = 3 ∧ p.quasiProjective ∧
    Modification.Admits base (Bundle.Good (scale R) L) ∧
    ¬ Modification.Admits base (Bundle.Good (scale R) C) := by
  obtain ⟨h, s, dim, qp⟩ := Projective.geometry p
  exact ⟨h, s, dim, qp, exhaustionGap r⟩

/-- Theorem 1.2 with its regularity gap supplied by Theorem 1.1. -/
theorem theorem12 (r : Ruled base L C)
    (models : ∀ x, Modification.PointData base (Bundle.Good (scale R) L)
      (Bundle.Good (scale R) C) x) (x : X) :
    Modification.Conclusion (models x) :=
  Modification.theorem12 models (exhaustionGap r) x

/-- A continuous-to-smooth upgrade would contradict the gap. -/
theorem nakano (r : Ruled base L C) (continuous smooth : (X → R) → Prop)
    (forgetLip : ∀ u, Bundle.Good (scale R) L u → continuous u)
    (forgetSmooth : ∀ u, smooth u → Bundle.Good (scale R) C u) :
    Modification.Admits base continuous ∧ ¬ Modification.Admits base smooth := by
  obtain ⟨⟨u, hu, he⟩, noC1⟩ := exhaustionGap r
  refine ⟨⟨u, forgetLip u hu, he⟩, ?_⟩
  rintro ⟨v, hv, hh⟩
  exact noC1 ⟨v, forgetSmooth v hv, hh⟩

end
end ChenXiao
end

/- Original module: ChenXiao.Regularity -/
section
/-!
# Regularity indices and statements with the strict exhaustion convention

Jets, the norm on the coordinate derivatives and the chart system have to
be supplied. The condition at exponent zero is represented by Cᵏ.
The estimates at positive exponent are entirely local.
-/

namespace ChenXiao.Regularity

open Analysis
open Value (fin)
open Radius (Scalar)

variable {R X Y T : Type} [Scalar R]

/-- The endpoint called one is part of the model of the real line. -/
structure UnitScale (R : Type) [Scalar R] where
  one : R
  pos : Scalar.zero < one

inductive Class (o : UnitScale R) where
  | finite (k : Nat)
  | smooth
  | analytic
  | holder (k : Nat) (α : R) (pos : Scalar.zero < α) (bound : α ≤ o.one)

def lip (o : UnitScale R) : Class o :=
  .holder 0 o.one o.pos (Scalar.refl _)

/-- Classes for which the smooth flat cutoff is available. -/
inductive Flexible {o : UnitScale R} : Class o → Prop where
  | finite (k : Nat) : Flexible (.finite k)
  | smooth : Flexible .smooth
  | holder (k : Nat) (α : R) (p : Scalar.zero < α) (h : α ≤ o.one) :
      Flexible (.holder k α p h)

variable {o : UnitScale R}

theorem noAnalytic : ¬ Flexible (o := o) .analytic := by
  intro h
  cases h

/-- All derivatives are real coordinate derivatives. A chart is allowed
to range over restrictions to smaller open subsets. The k-th jet
distance means the norm of the difference of the two k-th derivatives. -/
structure Calculus (X R : Type) [Scalar R] where
  chart : Type
  patch : chart → X → Prop
  cover : ∀ x, ∃ i, patch i x
  continuousDerivative : (X → R) → Nat → Prop
  analytic : (X → R) → Prop
  analyticSmooth : ∀ u, analytic u → ∀ k, continuousDerivative u k
  distance : chart → X → X → R
  jetDistance : chart → (X → R) → Nat → X → X → R
  power : R → R → R

namespace Calculus
variable (A : Calculus X R)

def Ck (u : X → R) (k : Nat) : Prop :=
  ∀ j, j ≤ k → A.continuousDerivative u j

def Estimate (u : X → R) (k : Nat) (α : R) : Prop :=
  ∀ x, ∃ i C, A.patch i x ∧ Scalar.zero < C ∧
    ∀ y z, A.patch i y → A.patch i z →
      A.jetDistance i u k y z ≤ C * A.power (A.distance i y z) α

def regular (u : X → R) : Class o → Prop
  | .finite k => A.Ck u k
  | .smooth => ∀ j, A.continuousDerivative u j
  | .analytic => A.analytic u
  | .holder k α _ _ => A.Ck u k ∧ A.Estimate u k α

theorem forget (u : X → R) (r : Class o) (h : A.regular u r) : A.Ck u 0 := by
  intro j hj
  have e : j = 0 := Nat.eq_zero_of_le_zero hj
  subst j
  cases r with
  | finite k => exact h 0 (Nat.zero_le k)
  | smooth => exact h 0
  | analytic => exact A.analyticSmooth u h 0
  | holder k _ _ _ => exact h.1 0 (Nat.zero_le k)

def Strong : Class o → Prop
  | .finite k => 1 ≤ k
  | .smooth => True
  | .analytic => True
  | .holder k _ _ _ => 1 ≤ k

theorem cOne (u : X → R) (r : Class o) (hr : Strong r) (h : A.regular u r) :
    A.Ck u 1 := by
  intro j hj
  cases r with
  | finite k => exact h j (Nat.le_trans hj hr)
  | smooth => exact h j
  | analytic => exact A.analyticSmooth u h j
  | holder k _ _ _ => exact h.1 j (Nat.le_trans hj hr)

end Calculus

/-- All thresholds in this predicate are finite. -/
def HasClass (D : Domain X T R) (A : Calculus X R) (r : Class o) : Prop :=
  ∃ u : X → R, Psh D (fun x => fin (u x)) ∧ A.regular u r ∧
    Exhausts D.space (fun x => fin (u x))

variable {D : Domain X T R} {A : Calculus X R} {r : Class o}

theorem continuous (h : HasClass D A r) : HasClass D A (o := o) (.finite 0) := by
  obtain ⟨u, hp, hr, he⟩ := h
  exact ⟨u, hp, A.forget u r hr, he⟩

theorem noStronger (h : ¬ HasClass D A (o := o) (.finite 1))
    (hr : Calculus.Strong r) : ¬ HasClass D A r := by
  rintro ⟨u, hp, hu, he⟩
  exact h ⟨u, hp, A.cOne u r hr hu, he⟩

/-- Local-to-global identification of the predicates used by the bundle
proof on the same total space. It does not mention exhaustion or metrics. -/
structure Charts (D : Domain X T R) (A : Calculus X R) (r : Class o)
    (B : Bundle.Space X R) : Prop where
  compact : B.compact = D.space.compact
  read : ∀ u, Bundle.Good (scale R) B u →
    Psh D (fun x => fin (u x)) ∧ A.regular u r
  localize : ∀ u, Psh D (fun x => fin (u x)) → A.regular u r → Bundle.Good (scale R) B u

variable {B : Bundle.Space X R}

theorem Charts.strict (c : Charts D A r B) : HasClass D A r ↔ Bundle.Has (scale R) B := by
  have levels (u : X → R) : Exhausts D.space (fun x => fin (u x)) ↔
      Bundle.Exhausts (scale R) B u := by
    unfold Exhausts Bundle.Exhausts
    rw [c.compact]
    exact Iff.rfl
  constructor
  · rintro ⟨u, hp, hreg, h⟩
    exact ⟨u, c.localize u hp hreg, (levels u).mp h⟩
  · rintro ⟨u, hg, he⟩
    have h := c.read u hg
    exact ⟨u, h.1, h.2, (levels u).mpr he⟩

/-- For each of the classes in (3.1), the weight predicate in the atlas
is required to have the same interpretation as the regularity on functions. -/
structure MetricCharts (d : RadialData B) (r : Class o) where
  base : Calculus d.Z R
  compatibility : ∀ f, d.atlas.regular f ↔ base.regular f r

def HasMetric {d : RadialData B} (m : MetricCharts d r) : Prop :=
  ∃ w : Radius.Weights d.atlas, m.base.regular w.psi r

theorem weights {d : RadialData B} (m : MetricCharts d r) :
    Nonempty (Radius.Weights d.atlas) ↔ HasMetric m := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w, (m.compatibility _).mp w.regular⟩
  · rintro ⟨w, _⟩
    exact ⟨w⟩

theorem theorem34 (c : Charts D A r B) {d : RadialData B}
    (m : MetricCharts d r) (n : NormData B d) :
    HasClass D A r ↔ HasMetric m :=
  c.strict.trans ((lineCriterion n).trans (weights m))

theorem corollary36 {V : Bundle.Space Y R} {E : Domain Y T R}
    {C : Calculus Y R} (c : Charts E C r V) {d : RadialData B}
    (m : MetricCharts d r) (n : NormData B d) (p : Bundle.ProperMap (scale R) B V)
    (i : Bundle.Incidence p) (cutoffs : Flexible r → Bundle.Cutoff (scale R) V)
    (hr : Flexible r) : HasClass E C r ↔ HasMetric m :=
  c.strict.trans ((vectorCriterion n p i (cutoffs hr)).trans (weights m))

theorem analyticVector {V : Bundle.Space Y R} {E : Domain Y T R}
    {C : Calculus Y R} (c : Charts E C (o := o) .analytic V) {d : RadialData B}
    (m : MetricCharts d (o := o) .analytic) (p : Bundle.ProperMap (scale R) B V) :
    HasClass E C (o := o) .analytic → HasMetric m :=
  fun h => (weights m).mp (vectorNecessity d p (c.strict.mp h))

/-- The exact regularity threshold and its consequences for the
specified realization. Only the model data are parameters here. -/
theorem threefold {L C : Bundle.Space X R}
    (l : Charts D A (lip o) L) (c : Charts D A (o := o) (.finite 1) C)
    (p : Projective.Data D.space) (g : Ruled D.space L C) :
    Modification.Connected D.space ∧ p.smooth ∧ p.dim = 3 ∧ p.quasiProjective ∧
    HasClass D A (lip o) ∧ ¬ HasClass D A (o := o) (.finite 1) ∧
    HasClass D A (o := o) (.finite 0) ∧ ¬ HasClass D A (o := o) .smooth ∧
    ∀ r : Class o, Calculus.Strong r → ¬ HasClass D A r := by
  obtain ⟨conn, smooth, dim, qp, h, k⟩ := theorem11 p g
  have lipEx := l.strict.mpr ((chartExhaustion g.lipCharts).mpr h)
  have noC1 : ¬ HasClass D A (o := o) (.finite 1) :=
    fun h1 => k ((chartExhaustion g.c1Charts).mp (c.strict.mp h1))
  exact ⟨conn, smooth, dim, qp, lipEx, noC1, continuous lipEx,
    noStronger noC1 (r := .smooth) trivial, fun _ hr => noStronger noC1 hr⟩

end ChenXiao.Regularity
end

/- Original module: ChenXiao.Residue -/
section
/-!
An explicit representative of a nonzero class for F = K_B in §2.
The construction uses one principal part dz/z. The analytic rules for the
atlas and the compact-curve residue theorem are explicit inputs.
-/

namespace ChenXiao.Residue

open Grauert

def sub (K : ComplexOps) (x y : K.V) := K.add x (K.neg y)

structure Laws (K : ComplexOps) where
  nonzero : K.one ≠ K.zero
  assoc : ∀ a b c, K.add (K.add a b) c = K.add a (K.add b c)
  comm : ∀ a b, K.add a b = K.add b a
  cancel : ∀ a, K.add a (K.neg a) = K.zero
  negNeg : ∀ a, K.neg (K.neg a) = a
  negAdd : ∀ a b, K.neg (K.add a b) = K.add (K.neg a) (K.neg b)
  dist : ∀ a b c, K.mul a (K.add b c) = K.add (K.mul a b) (K.mul a c)

theorem telescoping {K : ComplexOps} (H : Laws K) (a b c : K.V) :
    K.add (sub K a b) (sub K b c) = sub K a c := by
  unfold sub
  rw [H.assoc, ← H.assoc (K.neg b), H.comm (K.neg b) b, H.cancel, K.zeroAdd]

theorem rearrange {K : ComplexOps} (H : Laws K) (a b t : K.V) :
    sub K a (K.add t (sub K a b)) = sub K b t := by
  unfold sub
  rw [H.comm t, H.negAdd, H.negAdd a, H.negNeg, ← H.assoc a,
    ← H.assoc a, H.cancel, K.zeroAdd]

/-- The canonical frame on the distinguished chart is dz. The other
charts omit the point q. Frame changes satisfy ωⱼ = gᵢⱼ ωᵢ. -/
structure Atlas where
  K : ComplexOps
  laws : Laws K
  X : Type
  I : Type
  patch : I → X → Prop
  cover : ∀ x, ∃ i, patch i x
  star : I
  q : X
  atStar : patch star q
  unique : ∀ i, patch i q → i = star
  z : X → K.V
  centered : z q = K.zero
  nonvanishing : ∀ x, patch star x → x ≠ q → z x ≠ K.zero
  g : I → I → X → K.V
  identity : ∀ i x, patch i x → g i i x = K.one
  transition : ∀ i j k x, patch i x → patch j x → patch k x →
    K.mul (g i j x) (g j k x) = g i k x
  hol : (X → Prop) → (X → K.V) → Prop
  restrict : ∀ (U V : X → Prop) f, (∀ x, V x → U x) → hol U f → hol V f
  congr : ∀ (U : X → Prop) (f h : X → K.V),
    (∀ x, U x → f x = h x) → hol U h → hol U f
  zero : ∀ U, hol U (fun _ => K.zero)
  neg : ∀ U f, hol U f → hol U (fun x => K.neg (f x))
  divide : ∀ U f m, 0 < m → hol U f → hol U (fun x => K.divide m (f x))
  difference : ∀ U f h, hol U f → hol U h → hol U (fun x => sub K (f x) (h x))
  product : ∀ U f h, hol U f → hol U h → hol U (fun x => K.mul (f x) (h x))
  frameHol : ∀ i j, hol (fun x => patch i x ∧ patch j x) (g i j)
  invHol : hol (fun x => patch star x ∧ x ≠ q) (fun x => K.inv (z x))

/-- Values at q of coefficients with a pole are irrelevant to their germs. -/
noncomputable def principal (A : Atlas) (i : A.I) : A.X → A.K.V := by
  classical
  exact if i = A.star then fun x => A.K.inv (A.z x) else fun _ => A.K.zero

theorem principalStar (A : Atlas) :
    principal A A.star = fun x => A.K.inv (A.z x) := by
  simp [principal]

theorem away (A : Atlas) (i : A.I) :
    A.hol (fun x => A.patch i x ∧ x ≠ A.q) (principal A i) := by
  by_cases h : i = A.star
  · subst i
    rw [principalStar]
    exact A.invHol
  · simp only [principal, if_neg h]
    exact A.zero _

noncomputable def shift (A : Atlas) (i j : A.I) (x : A.X) :=
  sub A.K (principal A i x) (A.K.mul (A.g i j x) (principal A j x))

theorem diagonal (A : Atlas) (i : A.I) (x : A.X) (hi : A.patch i x) :
    shift A i i x = A.K.zero := by
  unfold shift sub
  rw [A.identity i x hi, A.K.oneMul, A.laws.cancel]

theorem holomorphicShift (A : Atlas) (i j : A.I) :
    A.hol (fun x => A.patch i x ∧ A.patch j x) (shift A i j) := by
  by_cases h : i = j
  · subst j
    exact A.congr _ _ _ (fun x hx => diagonal A i x hx.1) (A.zero _)
  · let U := fun x => A.patch i x ∧ A.patch j x
    have avoid : ∀ x, U x → x ≠ A.q := by
      intro x hx hxq
      subst x
      exact h ((A.unique i hx.1).trans (A.unique j hx.2).symm)
    have hi := A.restrict _ U _ (fun x hx => ⟨hx.1, avoid x hx⟩) (away A i)
    have hj := A.restrict _ U _ (fun x hx => ⟨hx.2, avoid x hx⟩) (away A j)
    exact A.difference _ _ _ hi (A.product _ _ _ (A.frameHol i j) hj)

theorem cocycle (A : Atlas) (i j k : A.I) (x : A.X)
    (hi : A.patch i x) (hj : A.patch j x) (hk : A.patch k x) :
    A.K.add (shift A i j x) (A.K.mul (A.g i j x) (shift A j k x)) = shift A i k x := by
  unfold shift sub
  rw [A.laws.dist, A.K.mulNeg, ← A.K.assoc, A.transition i j k x hi hj hk]
  exact telescoping A.laws _ _ _

/-- The affine chart transition of the complement of the negative section. -/
noncomputable def affine (A : Atlas) (i j : A.I) (x : A.X) (t : A.K.V) :=
  A.K.add (A.K.mul (A.g i j x) t) (shift A i j x)

theorem affineIdentity (A : Atlas) (i : A.I) (x : A.X) (hi : A.patch i x)
    (t : A.K.V) : affine A i i x t = t := by
  unfold affine
  rw [A.identity i x hi, A.K.oneMul, diagonal A i x hi, A.laws.comm, A.K.zeroAdd]

theorem compose (A : Atlas) (i j k : A.I) (x : A.X)
    (hi : A.patch i x) (hj : A.patch j x) (hk : A.patch k x) (t : A.K.V) :
    affine A i j x (affine A j k x t) = affine A i k x t := by
  unfold affine
  rw [A.laws.dist, ← A.K.assoc, A.transition i j k x hi hj hk,
    A.laws.assoc, A.laws.comm _ (shift A i j x), cocycle A i j k x hi hj hk]

theorem inverse (A : Atlas) (i j : A.I) (x : A.X)
    (hi : A.patch i x) (hj : A.patch j x) :
    Function.LeftInverse (affine A i j x) (affine A j i x) ∧
    Function.RightInverse (affine A i j x) (affine A j i x) := by
  constructor
  · intro t
    exact (compose A i j i x hi hj hi t).trans (affineIdentity A i x hi t)
  · intro t
    exact (compose A j i j x hj hi hj t).trans (affineIdentity A j x hj t)

noncomputable def extension (A : Atlas) : Extension where
  K := A.K
  X := A.X
  I := A.I
  patch := A.patch
  g := A.g
  c := shift A
  hol := fun i => A.hol (A.patch i)
  holNeg := fun i => A.neg (A.patch i)
  holDivide := fun i => A.divide (A.patch i)

def Compatible (A : Atlas) (f : A.I → A.X → A.K.V) : Prop :=
  ∀ i j x, A.patch i x → A.patch j x → x ≠ A.q →
    f i x = A.K.mul (A.g i j x) (f j x)

/-- Meromorphic germs and residues in the distinguished frame dz. The
global theorem is specialized to differentials with at most one pole. -/
structure ResidueTheory (A : Atlas) where
  meromorphicAt : (A.X → A.K.V) → Prop
  res : (A.X → A.K.V) → A.K.V
  inverse : meromorphicAt (fun x => A.K.inv (A.z x))
  unitResidue : res (fun x => A.K.inv (A.z x)) = A.K.one
  regular : ∀ h, A.hol (A.patch A.star) h → meromorphicAt h ∧ res h = A.K.zero
  difference : ∀ f h, meromorphicAt f → meromorphicAt h →
    meromorphicAt (fun x => sub A.K (f x) (h x)) ∧
    res (fun x => sub A.K (f x) (h x)) = sub A.K (res f) (res h)
  globalResidue : ∀ f, Compatible A f →
    (∀ i, A.hol (fun x => A.patch i x ∧ x ≠ A.q) (f i)) →
    meromorphicAt (f A.star) → res (f A.star) = A.K.zero

theorem differential (A : Atlas) (R : ResidueTheory A) (hs : Splits (extension A)) :
    ∃ f, Compatible A f ∧ (∀ i, A.hol (fun x => A.patch i x ∧ x ≠ A.q) (f i)) ∧
      R.meromorphicAt (f A.star) ∧ R.res (f A.star) = A.K.one := by
  obtain ⟨a, ha, hchange⟩ := hs
  let f := fun (i : A.I) (x : A.X) => sub A.K (principal A i x) (a i x)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j x hi hj _
    have h : a i x = A.K.add (A.K.mul (A.g i j x) (a j x)) (shift A i j x) :=
      hchange i j x hi hj
    unfold f
    rw [h, shift, rearrange A.laws]
    unfold sub
    rw [A.laws.dist, A.K.mulNeg]
  · intro i
    have h := A.restrict (A.patch i) (fun x => A.patch i x ∧ x ≠ A.q) (a i)
      (fun _ hx => hx.1) (ha i)
    exact A.difference _ _ _ (away A i) h
  · obtain ⟨hm, hz⟩ := R.regular (a A.star) (ha A.star)
    obtain ⟨hd, hr⟩ := R.difference _ _ R.inverse hm
    unfold f
    rw [principalStar]
    refine ⟨hd, ?_⟩
    rw [hr, R.unitResidue, hz]
    have hzero : A.K.neg A.K.zero = A.K.zero := by
      have h := A.laws.cancel A.K.zero
      rw [A.K.zeroAdd] at h
      exact h
    unfold sub
    rw [hzero, A.laws.comm, A.K.zeroAdd]

theorem nonsplit (A : Atlas) (R : ResidueTheory A) : ¬ Splits (extension A) := by
  intro hs
  obtain ⟨f, hcompat, hhol, hm, hr⟩ := differential A R hs
  exact A.laws.nonzero (hr.symm.trans (R.globalResidue f hcompat hhol hm))

/-- The remaining geometric inputs, specialized to d = deg K_B = 2g−2.
There is no nonsplitting hypothesis. -/
structure Geometry (A : Atlas) (L C : Prop) where
  genus : Nat
  high : 2 ≤ genus
  ample : Prop
  nakai : NakaiTest (2*genus-2) (2*(2*genus-2)) → ample
  build : 0 < 2*genus-2 → ample → Nonempty (PatchSystem L)
  metric : Nat → Prop
  restrict : C → metric 1
  normalize : ∀ m, 0 < m → metric m → Nonempty (BoundaryJets (extension A) m)

noncomputable def construction {L C : Prop} (A : Atlas) (R : ResidueTheory A)
    (D : Geometry A L C) : Construction L C where
  d := 2*D.genus-2
  positive := by have h := D.high; omega
  ample := D.ample
  nakai := D.nakai
  build := D.build
  A := extension A
  nonsplit := nonsplit A R
  metric := D.metric
  restrict := D.restrict
  normalize := D.normalize

theorem gap {L C : Prop} (A : Atlas) (R : ResidueTheory A) (D : Geometry A L C) :
    L ∧ ¬ C := Grauert.gap (construction A R D)

end ChenXiao.Residue
end

/- Original module: ChenXiao.Results -/
section
/-!
# Principal-parts example and its consequences

This file connects the analytic obstruction and the norm construction to
the same total space. In particular the nonsplitting of the cocycle in the
canonical-bundle example is derived from the residue theorem. The existence
of geometric realizations of the hypotheses has not been proved.
-/

namespace ChenXiao.Results

open Analysis Regularity
open Analysis.Value (fin)
open Radius (Scalar)

noncomputable section

variable {R X Y T : Type} [Scalar R] {o : UnitScale R}
    {D : Domain X T R} {A : Calculus X R}

/-- The input data for the choice F = K_B. The two metric chart conditions
ensure that the weight tests have the asserted regularity on the base. -/
structure Canonical (D : Domain X T R) (A : Calculus X R) (o : UnitScale R) where
  projective : Projective.Data D.space
  lineLip : Bundle.Space X R
  lineC1 : Bundle.Space X R
  lipLocal : Charts D A (lip o) lineLip
  c1Local : Charts D A (o := o) (.finite 1) lineC1
  lipGlobal : ContinuousCharts D.space lineLip
  c1Global : ContinuousCharts D.space lineC1
  rLip : RadialData lineLip
  rC1 : RadialData lineC1
  lipAtlas : MetricCharts rLip (lip o)
  c1Atlas : MetricCharts rC1 (o := o) (.finite 1)
  squaredNorm : NormData lineLip rLip
  curve : Residue.Atlas
  residue : Residue.ResidueTheory curve
  geometric : Residue.Geometry curve (Nonempty (Radius.Weights rLip.atlas))
    (Nonempty (Radius.Weights rC1.atlas))

namespace Canonical

def ruled (c : Canonical D A o) : Ruled D.space c.lineLip c.lineC1 where
  lipschitz := c.rLip
  differentiable := c.rC1
  lipNorm := c.squaredNorm
  surface := Residue.construction c.curve c.residue c.geometric
  lipCharts := c.lipGlobal
  c1Charts := c.c1Global

theorem metricGap (c : Canonical D A o) : HasMetric c.lipAtlas ∧ ¬ HasMetric c.c1Atlas := by
  have h := Residue.gap c.curve c.residue c.geometric
  exact ⟨(weights c.lipAtlas).mp h.1, fun k => h.2 ((weights c.c1Atlas).mpr k)⟩

/-- Conditional statement of Theorem 1.1 for the canonical-bundle example.
All exhaustions here use the strict sublevels from page 1. -/
theorem theorem11 (c : Canonical D A o) :
    Modification.Connected D.space ∧ c.projective.smooth ∧ c.projective.dim = 3 ∧
    c.projective.quasiProjective ∧ HasClass D A (lip o) ∧
    ¬ HasClass D A (o := o) (.finite 1) ∧
    HasClass D A (o := o) (.finite 0) ∧ ¬ HasClass D A (o := o) .smooth ∧
    ∀ r : Class o, Calculus.Strong r → ¬ HasClass D A r :=
  threefold c.lipLocal c.c1Local c.projective c.ruled

abbrev Model (c : Canonical D A o) (x : X) :=
  Modification.PointData D.space (Bundle.Good (scale R) c.lineLip)
    (Bundle.Good (scale R) c.lineC1) x

/-- Each selected point gets a modification. Its analytic predicates
are the ones used in the two cutoff constructions. -/
theorem theorem12 (c : Canonical D A o) (models : ∀ x, Model c x) :
    ∀ x, Modification.Conclusion (models x) :=
  ChenXiao.theorem12 c.ruled models

end Canonical

/-- A map with the pullback properties needed at one regularity index. -/
structure Pullback (D : Domain X T R) (E : Domain Y T R) (A : Calculus X R)
    (B : Calculus Y R) (r : Class o) (p : X → Y) : Prop where
  holomorphic : Map D E p
  proper : Proper D E p
  regular : ∀ u, B.regular u r → A.regular (u ∘ p) r

variable {E : Domain Y T R} {B : Calculus Y R} {r : Class o} {p : X → Y}

theorem Pullback.has (h : Pullback D E A B r p) (e : HasClass E B r) : HasClass D A r := by
  obtain ⟨u, hp, hr, he⟩ := e
  exact ⟨u ∘ p, pull (v := fun z => fin (u z)) h.holomorphic hp, h.regular u hr,
    pull_exhaustion (v := fun z => fin (u z)) h.proper he⟩

/-- A compact factor, with the product topology specified through the
compact rectangle theorem, continuity of projection, and closed slices. -/
structure Factor {Y : Type} (base : Modification.Space X)
    (total : Modification.Space (X × Y)) (y : Y) : Prop where
  rectangle : ∀ K, base.compact K → total.compact (fun z => K z.1)
  closedSlice : total.opened (fun z => z.2 ≠ y)
  proj : ∀ K, total.compact K → base.compact (Modification.image Prod.fst K)

theorem sectionProper {Z : Domain (X × Y) T R} {y : Y}
    (f : Factor D.space Z.space y) : Proper D Z (fun x => (x,y)) := by
  intro K k
  have hc := Z.space.diffOpen k f.closedSlice
  have im := f.proj _ hc
  have e : Modification.image Prod.fst (fun z => K z ∧ ¬ z.2 ≠ y) =
      (fun x => K (x,y)) := by
    funext x
    apply propext
    constructor
    · rintro ⟨⟨a,b⟩, ⟨ha, hb⟩, hx⟩
      change a = x at hx
      have eq : b = y := Classical.byContradiction hb
      subst a
      subst b
      exact ha
    · intro h
      exact ⟨(x,y), ⟨h, fun bad => bad rfl⟩, rfl⟩
  rw [e] at im
  exact im

/-- This gives the higher dimensional counterexamples when Y is a
compact complex manifold of the prescribed dimension. -/
theorem productGap {Z : Domain (X × Y) T R} {y : Y} (C : Calculus (X × Y) R)
    (c : Canonical D A o) (f : Factor D.space Z.space y)
    (p : Map Z D Prod.fst) (i : Map D Z (fun x => (x,y)))
    (liftLip : ∀ u, A.regular u (lip o) → C.regular (u ∘ Prod.fst) (lip o))
    (restrictC1 : ∀ v, C.Ck v 1 → A.Ck (fun x => v (x,y)) 1) :
    HasClass Z C (lip o) ∧ ¬ HasClass Z C (o := o) (.finite 1) := by
  obtain ⟨_, _, _, _, h, hn, _⟩ := c.theorem11
  have proj : Pullback Z D C A (lip o) Prod.fst := ⟨p, f.rectangle, liftLip⟩
  have inc : Pullback D Z A C (o := o) (.finite 1) (fun x => (x,y)) :=
    ⟨i, sectionProper f, restrictC1⟩
  exact ⟨proj.has h, fun bad => hn (inc.has bad)⟩

end
end ChenXiao.Results
end
