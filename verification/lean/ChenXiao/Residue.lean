import ChenXiao.Grauert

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
