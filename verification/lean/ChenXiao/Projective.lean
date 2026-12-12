import ChenXiao.Modification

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
