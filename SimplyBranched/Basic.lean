/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Limits.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.HProjective.Basic
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
public import StacksFrontier.RingTheory.RegularLocalRing.FlatLocalHom

/-!
# Foundations for curves, finite covers, and simply branched covers

This file develops the scheme-theoretic definitions used in the formalisation of
Spencer's *Simply Branched Covers of Curves and Wild Conductor Exponents*:

* Base change notation (`baseChangeScheme`, `baseChangeHom`, `baseChangeSnd`).
* Properness of relative projective space `projectiveSpaceOver n S ↘ S`.
* Smooth proper geometrically connected curves over a field (`SmoothCurve`),
  smooth projective curves (`SmoothProjectiveCurve`), and relative families of smooth
  proper curves (`RelativeSmoothCurve`).
* Finite flat covers of curves (`CurveCover`) and relative families (`RelativeCurveCover`).
* Geometric points (`GeomPoint`), scheme-theoretic geometric fibres (`geomFibre`),
  ramification multiplicities (`CurveCover.ramificationIdx`), and simply branched covers
  (`IsSimplyBranched`, `IsSimplyBranchedFamily`).
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

namespace SimplyBranched

open AlgebraicGeometry

/-! ### Base change helpers -/

/-- The base change `S' ×_S X` of a morphism `f : X ⟶ S` along `g : S' ⟶ S`. -/
abbrev baseChangeScheme {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) : Scheme.{u} :=
  pullback g f

/-- The structure morphism `S' ×_S X ⟶ S'` of the base change. -/
abbrev baseChangeHom {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) :
    baseChangeScheme f g ⟶ S' :=
  pullback.fst g f

/-- The top projection `S' ×_S X ⟶ X` of the base change. -/
abbrev baseChangeSnd {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) :
    baseChangeScheme f g ⟶ X :=
  pullback.snd g f

/-- The pullback square defining `baseChangeScheme f g`. -/
lemma isPullback_baseChange {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) :
    IsPullback (baseChangeSnd f g) (baseChangeHom f g) f g :=
  (IsPullback.of_hasPullback g f).flip

/-! ### Properness of relative projective space -/

section ProjectiveSpaceProper

/-- The integral model `projectiveSpaceAtUniverse.{u} n` is proper over the terminal scheme. -/
theorem isProper_terminal_from_projectiveSpaceAtUniverse (n : ℕ) :
    IsProper (terminal.from (projectiveSpaceAtUniverse.{u} n)) :=
  AlgebraicGeometry.ProjectiveSpace.isProper_terminal_from.{u} n

/-- **Relative projective space `ℙⁿ_S ⟶ S` is proper over every base scheme `S`.** -/
instance isProper_projectiveSpaceOver (n : ℕ) (S : Scheme.{u}) :
    IsProper (projectiveSpaceOver n S ↘ S) := by
  change IsProper (pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n)))
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n))).flip
    (isProper_terminal_from_projectiveSpaceAtUniverse n)

end ProjectiveSpaceProper

/-! ### Smooth proper curves and families -/

/-- A smooth proper geometrically connected curve over a field `k`. -/
structure SmoothCurve (k : Type u) [Field k] where
  /-- The underlying scheme of the curve. -/
  toScheme : Scheme.{u}
  /-- The structure morphism to `Spec k`. -/
  str : toScheme ⟶ Spec (.of k)
  /-- Smoothness of relative dimension `1`. -/
  smoothRelDim : SmoothOfRelativeDimension 1 str := by infer_instance
  /-- Properness over `Spec k`. -/
  proper : IsProper str := by infer_instance
  /-- Geometric connectedness over `Spec k`. -/
  geometricallyConnected : GeometricallyConnected str := by infer_instance

attribute [instance] SmoothCurve.smoothRelDim SmoothCurve.proper SmoothCurve.geometricallyConnected

namespace SmoothCurve

variable {k : Type u} [Field k] (C : SmoothCurve k)

instance : Smooth C.str :=
  SmoothOfRelativeDimension.smooth 1 C.str

instance : Flat C.str :=
  inferInstance

instance : LocallyOfFinitePresentation C.str :=
  inferInstance

instance : LocallyOfFiniteType C.str :=
  inferInstance

instance : IsSeparated C.str :=
  inferInstance

instance : QuasiCompact C.str :=
  inferInstance

instance : CompactSpace C.toScheme :=
  QuasiCompact.compactSpace_of_compactSpace C.str

instance : ConnectedSpace C.toScheme :=
  GeometricallyConnected.connectedSpace_of_subsingleton C.str

instance : Nonempty C.toScheme :=
  inferInstance

/-- Base change of a smooth proper curve along a field extension `K / k`. -/
def baseChange (K : Type u) [Field K] [Algebra k K] (C : SmoothCurve k) : SmoothCurve K where
  toScheme := pullback (Spec.map (CommRingCat.ofHom (algebraMap k K))) C.str
  str := pullback.fst _ _
  smoothRelDim := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @SmoothOfRelativeDimension 1) (IsPullback.of_hasPullback _ C.str).flip inferInstance
  proper := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsProper) (IsPullback.of_hasPullback _ C.str).flip inferInstance
  geometricallyConnected := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @GeometricallyConnected) (IsPullback.of_hasPullback _ C.str).flip inferInstance

end SmoothCurve

/-- A smooth proper geometrically connected curve equipped with an `H`-projective embedding
into `ℙⁿ_k`. -/
structure SmoothProjectiveCurve (k : Type u) [Field k] extends SmoothCurve k where
  /-- H-projectivity over `Spec k`. -/
  hprojective : Stacks.HProjective.IsHProjective str

/-- A family of smooth proper geometrically connected curves over a base scheme `S`. -/
structure RelativeSmoothCurve (S : Scheme.{u}) where
  /-- The total space of the family. -/
  toScheme : Scheme.{u}
  /-- The structure morphism to `S`. -/
  str : toScheme ⟶ S
  /-- Smoothness of relative dimension `1`. -/
  smoothRelDim : SmoothOfRelativeDimension 1 str := by infer_instance
  /-- Properness over `S`. -/
  proper : IsProper str := by infer_instance
  /-- Geometric connectedness of all fibres. -/
  geometricallyConnected : GeometricallyConnected str := by infer_instance

attribute [instance] RelativeSmoothCurve.smoothRelDim RelativeSmoothCurve.proper
  RelativeSmoothCurve.geometricallyConnected

namespace RelativeSmoothCurve

variable {S : Scheme.{u}}

instance (X : RelativeSmoothCurve S) : Smooth X.str :=
  SmoothOfRelativeDimension.smooth 1 X.str

/-- Base change of a smooth proper curve family along a morphism of base schemes `g : S' ⟶ S`. -/
def baseChange {S' : Scheme.{u}} (g : S' ⟶ S) (X : RelativeSmoothCurve S) :
    RelativeSmoothCurve S' where
  toScheme := pullback g X.str
  str := pullback.fst g X.str
  smoothRelDim := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @SmoothOfRelativeDimension 1) (IsPullback.of_hasPullback g X.str).flip inferInstance
  proper := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsProper) (IsPullback.of_hasPullback g X.str).flip inferInstance
  geometricallyConnected := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @GeometricallyConnected) (IsPullback.of_hasPullback g X.str).flip inferInstance

/-- The fibre of a smooth proper curve family over a `k`-point `y : Spec k ⟶ S`. -/
def fibre (X : RelativeSmoothCurve S) {k : Type u} [Field k] (y : Spec (.of k) ⟶ S) :
    SmoothCurve k where
  toScheme := pullback y X.str
  str := pullback.fst y X.str
  smoothRelDim := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @SmoothOfRelativeDimension 1) (IsPullback.of_hasPullback y X.str).flip inferInstance
  proper := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsProper) (IsPullback.of_hasPullback y X.str).flip inferInstance
  geometricallyConnected := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @GeometricallyConnected) (IsPullback.of_hasPullback y X.str).flip inferInstance

end RelativeSmoothCurve

/-- View a `SmoothCurve k` as a relative smooth curve over `Spec k`. -/
def SmoothCurve.toRelativeSmoothCurve {k : Type u} [Field k] (C : SmoothCurve k) :
    RelativeSmoothCurve (Spec (.of k)) where
  toScheme := C.toScheme
  str := C.str

/-! ### Finite covers of curves and relative curve covers -/

/-- A finite flat cover `π : C ⟶ D` of constant positive degree between smooth proper
geometrically connected curves over `k`. -/
structure CurveCover (k : Type u) [Field k] (C D : SmoothCurve k) where
  /-- The underlying scheme morphism `C ⟶ D`. -/
  toHom : C.toScheme ⟶ D.toScheme
  /-- Compatibility with the structure morphisms to `Spec k`. -/
  over : toHom ≫ D.str = C.str
  /-- Finiteness of `π`. -/
  finite : IsFinite toHom := by infer_instance
  /-- Flatness of `π`. -/
  flat : Flat toHom := by infer_instance
  /-- Local finite presentation (so `π` is finite locally free). -/
  lfp : LocallyOfFinitePresentation toHom := by infer_instance
  /-- The degree of the cover. -/
  deg : ℕ
  /-- Positivity of the degree. -/
  deg_pos : 0 < deg
  /-- Every fibre has rank equal to `deg`. -/
  finrank_eq : ∀ y : D.toScheme, toHom.finrank y = deg

attribute [instance] CurveCover.finite CurveCover.flat CurveCover.lfp

namespace CurveCover

variable {k : Type u} [Field k] {C D : SmoothCurve k}

instance (π : CurveCover k C D) : Surjective π.toHom := by
  refine (Scheme.Hom.one_le_finrank_iff_surjective π.toHom).mp fun y => ?_
  rw [π.finrank_eq y]
  exact π.deg_pos

lemma isPullback_baseChangeCover {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    {C D : SmoothCurve k} (π : CurveCover k C D) :
    IsPullback
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K))) C.str)
      (pullback.map (Spec.map (CommRingCat.ofHom (algebraMap k K))) C.str
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) D.str
        (𝟙 _) π.toHom (𝟙 _) (by simp) (by simp [π.over]))
      π.toHom
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K))) D.str) := by
  refine (IsPullback.of_right ?_ (by simp) (IsPullback.of_hasPullback _ D.str)).flip
  have hbot : π.toHom ≫ D.str = C.str := π.over
  simpa [hbot] using IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap k K))) C.str

/-- Base change of a `CurveCover` along a field extension `K / k`. -/
def baseChange (K : Type u) [Field K] [Algebra k K] (π : CurveCover k C D) :
    CurveCover K (C.baseChange K) (D.baseChange K) where
  toHom := pullback.map (Spec.map (CommRingCat.ofHom (algebraMap k K))) C.str
    (Spec.map (CommRingCat.ofHom (algebraMap k K))) D.str
    (𝟙 _) π.toHom (𝟙 _) (by simp) (by simp [π.over])
  over := by simp [SmoothCurve.baseChange]
  finite := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsFinite) (isPullback_baseChangeCover K π) inferInstance
  flat := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Flat) (isPullback_baseChangeCover K π) inferInstance
  lfp := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @LocallyOfFinitePresentation) (isPullback_baseChangeCover K π) inferInstance
  deg := π.deg
  deg_pos := π.deg_pos
  finrank_eq y := by
    change Scheme.Hom.finrank
      (pullback.map (Spec.map (CommRingCat.ofHom (algebraMap k K))) C.str
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) D.str
        (𝟙 _) π.toHom (𝟙 _) _ _) y = π.deg
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_baseChangeCover K π) y, π.finrank_eq]

end CurveCover

/-- A finite flat cover `cov : X ⟶ D` of constant positive degree between relative smooth
proper curves over `S`. -/
structure RelativeCurveCover (S : Scheme.{u}) (X D : RelativeSmoothCurve S) where
  /-- The underlying scheme morphism `X ⟶ D`. -/
  toHom : X.toScheme ⟶ D.toScheme
  /-- Compatibility with the structure morphisms to `S`. -/
  over : toHom ≫ D.str = X.str
  /-- Finiteness of `cov`. -/
  finite : IsFinite toHom := by infer_instance
  /-- Flatness of `cov`. -/
  flat : Flat toHom := by infer_instance
  /-- Local finite presentation (so `cov` is finite locally free). -/
  lfp : LocallyOfFinitePresentation toHom := by infer_instance
  /-- The degree of the cover. -/
  deg : ℕ
  /-- Positivity of the degree. -/
  deg_pos : 0 < deg
  /-- Every fibre has rank equal to `deg`. -/
  finrank_eq : ∀ y : D.toScheme, toHom.finrank y = deg

attribute [instance] RelativeCurveCover.finite RelativeCurveCover.flat RelativeCurveCover.lfp

namespace RelativeCurveCover

variable {S : Scheme.{u}} {X D : RelativeSmoothCurve S}

lemma isPullback_baseChangeRelCover {S S' : Scheme.{u}} (g : S' ⟶ S)
    {X D : RelativeSmoothCurve S} (cov : RelativeCurveCover S X D) :
    IsPullback
      (pullback.snd g X.str)
      (pullback.map g X.str g D.str (𝟙 S') cov.toHom (𝟙 S) (by simp) (by simp [cov.over]))
      cov.toHom
      (pullback.snd g D.str) := by
  refine (IsPullback.of_right ?_ (by simp) (IsPullback.of_hasPullback g D.str)).flip
  have hbot : cov.toHom ≫ D.str = X.str := cov.over
  simpa [hbot] using IsPullback.of_hasPullback g X.str

/-- Base change of a relative curve cover along `g : S' ⟶ S`. -/
def baseChange {S' : Scheme.{u}} (g : S' ⟶ S) (cov : RelativeCurveCover S X D) :
    RelativeCurveCover S' (X.baseChange g) (D.baseChange g) where
  toHom := pullback.map g X.str g D.str (𝟙 S') cov.toHom (𝟙 S) (by simp) (by simp [cov.over])
  over := by simp [RelativeSmoothCurve.baseChange]
  finite := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsFinite) (isPullback_baseChangeRelCover g cov) inferInstance
  flat := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Flat) (isPullback_baseChangeRelCover g cov) inferInstance
  lfp := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @LocallyOfFinitePresentation) (isPullback_baseChangeRelCover g cov) inferInstance
  deg := cov.deg
  deg_pos := cov.deg_pos
  finrank_eq y := by
    change Scheme.Hom.finrank
      (pullback.map g X.str g D.str (𝟙 S') cov.toHom (𝟙 S) _ _) y = cov.deg
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_baseChangeRelCover g cov) y, cov.finrank_eq]

/-- Fibre of a relative curve cover over a `k`-point `y : Spec k ⟶ S`. -/
def fibre (cov : RelativeCurveCover S X D) {k : Type u} [Field k] (y : Spec (.of k) ⟶ S) :
    CurveCover k (X.fibre y) (D.fibre y) :=
  let b := cov.baseChange y
  { toHom := b.toHom
    over := b.over
    finite := b.finite
    flat := b.flat
    lfp := b.lfp
    deg := b.deg
    deg_pos := b.deg_pos
    finrank_eq := b.finrank_eq }

end RelativeCurveCover

/-! ### Geometric points, geometric fibres, and ramification multiplicities -/

/-- A geometric point `Spec Ω ⟶ X` of a scheme `X`, where `Ω` is an algebraically closed
field in the same universe as `X`. -/
structure GeomPoint (X : Scheme.{u}) where
  /-- The algebraically closed field of the geometric point. -/
  field : Type u
  /-- Field instance. -/
  [isField : Field field]
  /-- Algebraic closedness. -/
  [algClosed : IsAlgClosed field]
  /-- The underlying scheme morphism `Spec Ω ⟶ X`. -/
  toHom : Spec (.of field) ⟶ X

attribute [instance] GeomPoint.isField GeomPoint.algClosed

/-- The scheme-theoretic geometric fibre `X ×_Y Spec Ω` of a morphism `f : X ⟶ Y` over a
geometric point `y : Spec Ω ⟶ Y`. -/
def geomFibre {X Y : Scheme.{u}} (f : X ⟶ Y) (y : GeomPoint Y) : Scheme.{u} :=
  pullback f y.toHom

/-- The projection from the geometric fibre to `Spec Ω`. -/
abbrev geomFibreProj {X Y : Scheme.{u}} (f : X ⟶ Y) (y : GeomPoint Y) :
    geomFibre f y ⟶ Spec (.of y.field) :=
  pullback.snd f y.toHom

/-- The projection from the geometric fibre to `X`. -/
abbrev geomFibreFst {X Y : Scheme.{u}} (f : X ⟶ Y) (y : GeomPoint Y) :
    geomFibre f y ⟶ X :=
  pullback.fst f y.toHom

section GeomFibreAlgebra

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (y : GeomPoint Y)

/-- The canonical `y.field`-algebra structure on global sections of `geomFibre f y`. -/
@[instance_reducible]
def geomFibreSectionsAlgebra : Algebra y.field Γ(geomFibre f y, ⊤) :=
  ((Scheme.ΓSpecIso (.of y.field)).inv ≫ (geomFibreProj f y).appTop).hom.toAlgebra

/-- The canonical `y.field`-algebra structure on the stalk of `geomFibre f y` at `x`. -/
@[instance_reducible]
def geomFibreStalkAlgebra (x : geomFibre f y) :
    Algebra y.field ((geomFibre f y).presheaf.stalk x) :=
  let _ := geomFibreSectionsAlgebra f y
  (((geomFibre f y).presheaf.Γgerm x).hom.comp (algebraMap y.field Γ(geomFibre f y, ⊤))).toAlgebra

end GeomFibreAlgebra

namespace ArtinianFibreAux

/-- Localization of a commutative Artinian ring `A` at a maximal ideal `I` is isomorphic to
`A ⧸ I ^ n` once `(nilradical A) ^ n = ⊥` and `0 < n`. -/
lemma isLocalization_atPrime_quotPow {A : Type*} [CommRing A] [IsArtinianRing A]
    (I : MaximalSpectrum A) {n : ℕ} (hn0 : 0 < n) (hn : nilradical A ^ n = ⊥) :
    let _ : Algebra A (A ⧸ I.asIdeal ^ n) := inferInstance
    IsLocalization.AtPrime (A ⧸ I.asIdeal ^ n) I.asIdeal := by
  classical
  let e := IsArtinianRing.quotNilradicalPowEquivPi A n
  let eBot : A ≃ₐ[A] A ⧸ nilradical A ^ n :=
    (AlgEquiv.quotientBot A A).symm.trans (Ideal.quotientEquivAlgOfEq A hn.symm)
  let eqv : A ≃ₐ[A] (∀ J : MaximalSpectrum A, A ⧸ J.asIdeal ^ n) := eBot.trans e
  have heqv_apply : ∀ a : A, ∀ J : MaximalSpectrum A,
      eqv a J = Ideal.Quotient.mk (J.asIdeal ^ n) a := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    let : Field (A ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    have hs_ne : Ideal.Quotient.mk I.asIdeal s ≠ 0 := by
      intro h0
      exact hs ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    have ha_q : (Ideal.Quotient.mk I.asIdeal s)⁻¹ * Ideal.Quotient.mk I.asIdeal s = 1 :=
      inv_mul_cancel₀ hs_ne
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk I.asIdeal s)⁻¹
    rw [← ha, ← map_mul, ← map_one (Ideal.Quotient.mk I.asIdeal), Ideal.Quotient.eq] at ha_q
    have hy : 1 - a * s ∈ I.asIdeal := by
      simpa [neg_sub] using I.asIdeal.neg_mem ha_q
    set y : A := 1 - a * s
    have hyn : y ^ n ∈ I.asIdeal ^ n := Ideal.pow_mem_pow hy n
    have hgeom : (1 - y) * (∑ i ∈ Finset.range n, y ^ i) = 1 - y ^ n := by
      calc
        (1 - y) * (∑ i ∈ Finset.range n, y ^ i)
            = -((y - 1) * ∑ i ∈ Finset.range n, y ^ i) := by ring
        _ = -(y ^ n - 1) := by rw [mul_geom_sum]
        _ = 1 - y ^ n := by ring
    have h1y : 1 - y = a * s := by simp [y]
    rw [h1y] at hgeom
    refine isUnit_iff_exists_inv'.mpr ⟨Ideal.Quotient.mk (I.asIdeal ^ n)
      (a * ∑ i ∈ Finset.range n, y ^ i), ?_⟩
    change Ideal.Quotient.mk (I.asIdeal ^ n) (a * ∑ i ∈ Finset.range n, y ^ i) *
      Ideal.Quotient.mk (I.asIdeal ^ n) s = 1
    rw [← map_mul, mul_right_comm a _ s, hgeom]
    exact Ideal.Quotient.eq.mpr (by simpa using hyn)
  · intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨⟨a, 1⟩, by simp⟩
  · intro a b hab
    let s : A := eqv.symm (Pi.single I (1 : A ⧸ I.asIdeal ^ n))
    have hsI : Ideal.Quotient.mk (I.asIdeal ^ n) s = 1 := by
      have h := congrFun (eqv.apply_symm_apply (Pi.single I (1 : A ⧸ I.asIdeal ^ n))) I
      rw [heqv_apply, Pi.single_eq_same] at h
      exact h
    have hs_ne : ∀ J : MaximalSpectrum A, J ≠ I →
        Ideal.Quotient.mk (J.asIdeal ^ n) s = 0 := by
      intro J hJI
      have h := congrFun (eqv.apply_symm_apply (Pi.single I (1 : A ⧸ I.asIdeal ^ n))) J
      rw [heqv_apply, Pi.single_eq_of_ne hJI] at h
      exact h
    have hsI_mem : s - 1 ∈ I.asIdeal ^ n := by
      rw [← Ideal.Quotient.eq, map_one]
      exact hsI
    have hs_notMem : s ∉ I.asIdeal := by
      intro hs_mem
      have hle : I.asIdeal ^ n ≤ I.asIdeal := Ideal.pow_le_self hn0.ne'
      have h1 : (1 : A) ∈ I.asIdeal := by
        simpa using I.asIdeal.sub_mem hs_mem (hle hsI_mem)
      exact I.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    refine ⟨⟨s, show s ∈ I.asIdeal.primeCompl from hs_notMem⟩, ?_⟩
    apply eqv.injective
    ext J
    show eqv (s * a) J = eqv (s * b) J
    rw [heqv_apply, heqv_apply, map_mul, map_mul]
    by_cases hJI : J = I
    · subst hJI
      have hab' : Ideal.Quotient.mk (J.asIdeal ^ n) a =
          Ideal.Quotient.mk (J.asIdeal ^ n) b := hab
      simp [hsI, hab']
    · simp [hs_ne J hJI]

/-- The `Ω`-algebra equivalence between a stalk of an Artinian affine scheme `F` over `Ω`
and the factor `Γ(F, ⊤) ⧸ I ^ n`. -/
def stalkEquivQuotPow {Ω : Type u} [Field Ω] (F : Scheme.{u}) [IsAffine F]
    (hAlg : Algebra Ω Γ(F, ⊤)) [Module.Finite Ω Γ(F, ⊤)]
    {n : ℕ} (hn0 : 0 < n) (hn : nilradical Γ(F, ⊤) ^ n = ⊥) (x : F) :
    let _ : Algebra Ω (F.presheaf.stalk x) :=
      (((F.presheaf.Γgerm x).hom).comp (algebraMap Ω Γ(F, ⊤))).toAlgebra
    let _ : IsArtinianRing Γ(F, ⊤) := isArtinian_of_tower Ω inferInstance
    let I := IsArtinianRing.primeSpectrumEquivMaximalSpectrum
      ((isAffineOpen_top F).primeIdealOf ⟨x, Set.mem_univ x⟩)
    F.presheaf.stalk x ≃ₐ[Ω] (Γ(F, ⊤) ⧸ I.asIdeal ^ n) := by
  let _ : Algebra Ω (F.presheaf.stalk x) :=
    (((F.presheaf.Γgerm x).hom).comp (algebraMap Ω Γ(F, ⊤))).toAlgebra
  let _ : IsArtinianRing Γ(F, ⊤) := isArtinian_of_tower Ω inferInstance
  let q := (isAffineOpen_top F).primeIdealOf ⟨x, Set.mem_univ x⟩
  let I := IsArtinianRing.primeSpectrumEquivMaximalSpectrum q
  let _ : Algebra Γ(F, ⊤) (F.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk F.presheaf ⟨x, Set.mem_univ x⟩
  have _ : IsScalarTower Ω Γ(F, ⊤) (F.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsLocalization.AtPrime (F.presheaf.stalk x) I.asIdeal :=
    (isAffineOpen_top F).isLocalization_stalk ⟨x, Set.mem_univ x⟩
  have _ : IsLocalization.AtPrime (Γ(F, ⊤) ⧸ I.asIdeal ^ n) I.asIdeal :=
    isLocalization_atPrime_quotPow I hn0 hn
  exact (IsLocalization.algEquiv I.asIdeal.primeCompl (F.presheaf.stalk x)
    (Γ(F, ⊤) ⧸ I.asIdeal ^ n)).restrictScalars Ω

end ArtinianFibreAux

namespace CurveCover

variable {k : Type u} [Field k] {C D : SmoothCurve k}

/-- The type of points of the geometric fibre of `π : C ⟶ D` at `y : GeomPoint D`. -/
abbrev fibrePts (π : CurveCover k C D) (y : GeomPoint D.toScheme) : Type u :=
  geomFibre π.toHom y

/-- The scheme `geomFibre π.toHom y` is finite over `Spec y.field`. -/
instance (π : CurveCover k C D) (y : GeomPoint D.toScheme) :
    IsFinite (geomFibreProj π.toHom y) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsFinite) (IsPullback.of_hasPullback π.toHom y.toHom) π.finite

/-- The geometric fibre of a finite cover is an affine scheme. -/
instance isAffine_geomFibre (π : CurveCover k C D) (y : GeomPoint D.toScheme) :
    IsAffine (geomFibre π.toHom y) :=
  isAffine_of_isAffineHom (geomFibreProj π.toHom y)

/-- Global sections of `geomFibre π.toHom y` form a finite-dimensional `y.field`-algebra. -/
instance finiteDimensional_geomFibre (π : CurveCover k C D) (y : GeomPoint D.toScheme) :
    let _ := geomFibreSectionsAlgebra π.toHom y
    FiniteDimensional y.field Γ(geomFibre π.toHom y, ⊤) := by
  let _ := geomFibreSectionsAlgebra π.toHom y
  have hfin : (geomFibreProj π.toHom y).appTop.hom.Finite :=
    (geomFibreProj π.toHom y).finite_appTop
  have hiso : ((Scheme.ΓSpecIso (.of y.field)).inv).hom.Finite :=
    RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
  change Module.Finite y.field Γ(geomFibre π.toHom y, ⊤)
  exact RingHom.Finite.comp hfin hiso

/-- Bijection between points of an Artinian affine fibre `geomFibre π.toHom y` and the
maximal spectrum of its coordinate ring `Γ(geomFibre π.toHom y, ⊤)`. -/
def fibrePtsEquivMaximalSpectrum (π : CurveCover k C D) (y : GeomPoint D.toScheme) :
    let _ := geomFibreSectionsAlgebra π.toHom y
    let _ : IsArtinianRing Γ(geomFibre π.toHom y, ⊤) := isArtinian_of_tower y.field inferInstance
    π.fibrePts y ≃ MaximalSpectrum Γ(geomFibre π.toHom y, ⊤) :=
  let _ := geomFibreSectionsAlgebra π.toHom y
  let _ : IsArtinianRing Γ(geomFibre π.toHom y, ⊤) := isArtinian_of_tower y.field inferInstance
  let eTop : (geomFibre π.toHom y) ≃ (⊤ : (geomFibre π.toHom y).Opens) :=
    ⟨fun x => ⟨x, Set.mem_univ x⟩, fun x => x.1, fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
  let eIso : (⊤ : (geomFibre π.toHom y).Opens).toScheme ≃
      PrimeSpectrum Γ(geomFibre π.toHom y, ⊤) :=
    (TopCat.homeoOfIso (asIso ((isAffineOpen_top (geomFibre π.toHom y)).isoSpec.hom.base))).toEquiv
  (eTop.trans eIso).trans IsArtinianRing.primeSpectrumEquivMaximalSpectrum

/-- The geometric fibre has finitely many points. -/
instance finite_fibrePts (π : CurveCover k C D) (y : GeomPoint D.toScheme) :
    Finite (π.fibrePts y) := by
  let _ := geomFibreSectionsAlgebra π.toHom y
  have : IsArtinianRing Γ(geomFibre π.toHom y, ⊤) :=
    isArtinian_of_tower y.field inferInstance
  exact Finite.of_equiv _ (π.fibrePtsEquivMaximalSpectrum y).symm

/-- The `y.field`-dimension of global sections of `geomFibre π.toHom y` equals `π.deg`. -/
theorem finrank_geomFibre_eq_deg (π : CurveCover k C D) (y : GeomPoint D.toScheme) :
    let _ := geomFibreSectionsAlgebra π.toHom y
    Module.finrank y.field Γ(geomFibre π.toHom y, ⊤) = π.deg := by
  let _ := geomFibreSectionsAlgebra π.toHom y
  let F := geomFibre π.toHom y
  let p := geomFibreProj π.toHom y
  let z₀ : Spec (.of y.field) := default
  let φ : CommRingCat.of y.field ⟶ Γ(F, ⊤) :=
    (Scheme.ΓSpecIso (.of y.field)).inv ≫ p.appTop
  have hp_eq : p = F.isoSpec.hom ≫ Spec.map φ := by
    have h1 : F.isoSpec.hom ≫ Spec.map p.appTop = p ≫ (Spec (.of y.field)).isoSpec.hom :=
      Scheme.isoSpec_hom_naturality p
    calc
      p = p ≫ (Spec (.of y.field)).isoSpec.hom ≫ (Spec (.of y.field)).isoSpec.inv := by simp
      _ = (F.isoSpec.hom ≫ Spec.map p.appTop) ≫ Spec.map (Scheme.ΓSpecIso (.of y.field)).inv := by
        rw [← Category.assoc, h1, Scheme.isoSpec_Spec_inv]
      _ = F.isoSpec.hom ≫ Spec.map φ := by
        rw [Category.assoc, ← Spec.map_comp]
  have hdeg : p.finrank z₀ = π.deg := by
    change (pullback.snd π.toHom y.toHom).finrank z₀ = π.deg
    rw [Scheme.Hom.finrank_pullback_snd π.toHom y.toHom z₀, π.finrank_eq]
  have hfin : φ.hom.Finite := by
    change Module.Finite y.field Γ(F, ⊤)
    infer_instance
  have hflat : φ.hom.Flat := by
    let _ : Algebra y.field Γ(F, ⊤) := φ.hom.toAlgebra
    rw [← RingHom.algebraMap_toAlgebra φ.hom, RingHom.flat_algebraMap_iff]
    infer_instance
  have : IsFinite (Spec.map φ) := by rw [IsFinite.SpecMap_iff]; exact hfin
  have : Flat (Spec.map φ) := by rw [Flat.SpecMap_iff]; exact hflat
  let z₀' : PrimeSpectrum y.field := z₀
  have hrank : p.finrank z₀ = Module.rankAtStalk (R := y.field) Γ(F, ⊤) z₀' := by
    rw [hp_eq, Scheme.Hom.finrank_comp_left_of_isIso]
    change Scheme.Hom.finrank (Spec.map φ) z₀' = _
    rw [Scheme.Hom.finrank_SpecMap_eq_finrank hfin hflat]
    rfl
  have hloc : IsLocalization z₀'.asIdeal.primeCompl y.field := by
    refine ⟨?_, fun s => ⟨⟨s, 1⟩, by simp⟩, fun {a b} h => ⟨⟨1, by simp⟩, by simpa using h⟩⟩
    rintro ⟨s, hs⟩
    exact isUnit_iff_ne_zero.mpr (fun h0 => hs (by subst h0; exact z₀'.asIdeal.zero_mem))
  have _ : IsLocalization z₀'.asIdeal.primeCompl y.field := hloc
  let eLoc : Localization.AtPrime z₀'.asIdeal ≃ₐ[y.field] y.field :=
    IsLocalization.algEquiv z₀'.asIdeal.primeCompl (Localization.AtPrime z₀'.asIdeal) y.field
  let eAlg : (Localization.AtPrime z₀'.asIdeal ⊗[y.field] Γ(F, ⊤)) ≃ₐ[y.field] Γ(F, ⊤) :=
    (Algebra.TensorProduct.congr eLoc (AlgEquiv.refl)).trans
      (Algebra.TensorProduct.lid y.field Γ(F, ⊤))
  have hfinrank_tensor :
      Module.finrank (Localization.AtPrime z₀'.asIdeal)
        (Localization.AtPrime z₀'.asIdeal ⊗[y.field] Γ(F, ⊤)) =
      Module.finrank y.field Γ(F, ⊤) := by
    refine Algebra.finrank_eq_of_equiv_equiv eLoc.toRingEquiv eAlg.toRingEquiv (RingHom.ext fun c => ?_)
    simp [eAlg, Algebra.TensorProduct.algebraMap_apply, Algebra.smul_def]
  rw [← hdeg, hrank, Module.rankAtStalk_eq_finrank_tensorProduct z₀', hfinrank_tensor]

/-- The ramification multiplicity of a point `x` in the geometric fibre of `π : C ⟶ D`
over `y : GeomPoint D.toScheme`, defined as the dimension of the local ring `𝒪_{C_{\bar y}, x}`
over the algebraically closed residue field `y.field`. -/
def ramificationIdx (π : CurveCover k C D) (y : GeomPoint D.toScheme) (x : π.fibrePts y) : ℕ :=
  let _ := geomFibreStalkAlgebra π.toHom y x
  Module.finrank y.field ((geomFibre π.toHom y).presheaf.stalk x)

/-- Every point of a geometric fibre has ramification multiplicity at least `1`. -/
theorem one_le_ramificationIdx (π : CurveCover k C D) (y : GeomPoint D.toScheme)
    (x : π.fibrePts y) : 1 ≤ π.ramificationIdx y x := by
  let _ := geomFibreSectionsAlgebra π.toHom y
  let _ := geomFibreStalkAlgebra π.toHom y x
  have : IsArtinianRing Γ(geomFibre π.toHom y, ⊤) := isArtinian_of_tower y.field inferInstance
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_nilradical (R := Γ(geomFibre π.toHom y, ⊤))
  set n := m + 1
  have hn0 : 0 < n := Nat.succ_pos m
  have hn : nilradical Γ(geomFibre π.toHom y, ⊤) ^ n = ⊥ := by
    rw [pow_succ, hm]
    exact zero_mul _
  let eqv := ArtinianFibreAux.stalkEquivQuotPow (geomFibre π.toHom y)
    (geomFibreSectionsAlgebra π.toHom y) hn0 hn x
  have : Module.Finite y.field ((geomFibre π.toHom y).presheaf.stalk x) :=
    Module.Finite.equiv eqv.toLinearEquiv.symm
  exact Nat.succ_le_of_lt (Module.finrank_pos (R := y.field)
    (M := (geomFibre π.toHom y).presheaf.stalk x))

/-- **The sum of the ramification multiplicities over a geometric fibre equals `π.deg`.** -/
theorem sum_ramificationIdx_eq_deg (π : CurveCover k C D) (y : GeomPoint D.toScheme)
    [Fintype (π.fibrePts y)] :
    (∑ x : π.fibrePts y, π.ramificationIdx y x) = π.deg := by
  classical
  let _ := geomFibreSectionsAlgebra π.toHom y
  let F := geomFibre π.toHom y
  let A := Γ(F, ⊤)
  have : IsArtinianRing A := isArtinian_of_tower y.field inferInstance
  let _ : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_nilradical (R := A)
  set n := m + 1
  have hn0 : 0 < n := Nat.succ_pos m
  have hn : nilradical A ^ n = ⊥ := by
    rw [pow_succ, hm]
    exact zero_mul _
  let ePi : A ≃ₐ[y.field] ∀ I : MaximalSpectrum A, A ⧸ I.asIdeal ^ n :=
    ((AlgEquiv.quotientBot y.field A).symm.trans (Ideal.quotientEquivAlgOfEq y.field hn.symm)).trans
      { toRingEquiv := (IsArtinianRing.quotNilradicalPowEquivPi A n).toRingEquiv
        commutes' := fun _ => rfl }
  have hpi : (∑ I : MaximalSpectrum A, Module.finrank y.field (A ⧸ I.asIdeal ^ n)) = π.deg := by
    rw [← Module.finrank_pi_fintype y.field, ← ePi.toLinearEquiv.finrank_eq]
    exact π.finrank_geomFibre_eq_deg y
  rw [← hpi]
  refine Finset.sum_equiv (π.fibrePtsEquivMaximalSpectrum y) (by simp) fun x _ => ?_
  let _ := geomFibreStalkAlgebra π.toHom y x
  exact (ArtinianFibreAux.stalkEquivQuotPow F (geomFibreSectionsAlgebra π.toHom y) hn0 hn x).toLinearEquiv.finrank_eq

/-- A cover `π : C ⟶ D` is étale (unramified) over a geometric point `y` when every point in
its geometric fibre has ramification multiplicity `1`. -/
def isEtaleAtGeomPoint (π : CurveCover k C D) (y : GeomPoint D.toScheme) : Prop :=
  ∀ x : π.fibrePts y, π.ramificationIdx y x = 1

/-- A cover `π : C ⟶ D` is simply ramified over a geometric point `y` when its geometric fibre
has a unique point of ramification multiplicity `2` and all other points have multiplicity `1`. -/
def isSimplyBranchedAt (π : CurveCover k C D) (y : GeomPoint D.toScheme) : Prop :=
  (∃! x₀ : π.fibrePts y, π.ramificationIdx y x₀ = 2) ∧
    (∀ x : π.fibrePts y, π.ramificationIdx y x = 1 ∨ π.ramificationIdx y x = 2)

/-- A finite flat cover `π : C ⟶ D` of smooth proper curves over `k` is **simply branched**
if it is generically étale (separable) and every geometric fibre is either étale or simply
ramified (has one ramification point of index `2` and remaining points unramified). -/
structure IsSimplyBranched (π : CurveCover k C D) : Prop where
  /-- Separability: geometric fibres over generic points are unramified. -/
  generic_etale : ∀ y : GeomPoint D.toScheme,
    IsGenericPoint (y.toHom (default : Spec (.of y.field))) Set.univ → π.isEtaleAtGeomPoint y
  /-- Simple branching dichotomy: every geometric fibre is étale or has one double point. -/
  fibre_dichotomy : ∀ y : GeomPoint D.toScheme, π.isEtaleAtGeomPoint y ∨ π.isSimplyBranchedAt y

/-- **Characterization of simple branching by geometric fibre cardinality and ramification:**
every geometric fibre of `π` is étale or simply ramified if and only if every geometric fibre
has at least `deg π - 1` distinct points. -/
theorem fibre_dichotomy_iff_card_geomFibre (π : CurveCover k C D) :
    (∀ y : GeomPoint D.toScheme, π.isEtaleAtGeomPoint y ∨ π.isSimplyBranchedAt y) ↔
      (∀ y : GeomPoint D.toScheme, π.deg - 1 ≤ Nat.card (π.fibrePts y)) := by
  classical
  constructor
  · intro h y
    have : Fintype (π.fibrePts y) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    rcases h y with het | ⟨⟨x₀, hx₀, hx₀_uniq⟩, hle2⟩
    · have hcard : Fintype.card (π.fibrePts y) = π.deg := by
        rw [← Finset.card_univ, Finset.card_eq_sum_ones]
        calc
          (∑ _x : π.fibrePts y, 1) = ∑ x : π.fibrePts y, π.ramificationIdx y x :=
            Finset.sum_congr rfl fun x _ => (het x).symm
          _ = π.deg := π.sum_ramificationIdx_eq_deg y
      omega
    · have hsum : (∑ x : π.fibrePts y, π.ramificationIdx y x) =
          π.ramificationIdx y x₀ + ∑ x ∈ Finset.univ.erase x₀, π.ramificationIdx y x := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
      have hrest : ∀ x ∈ Finset.univ.erase x₀, π.ramificationIdx y x = 1 := by
        intro x hx
        rcases hle2 x with h1 | h2
        · exact h1
        · exact absurd (hx₀_uniq x h2) (Finset.ne_of_mem_erase hx)
      have hsum_erase : (∑ x ∈ Finset.univ.erase x₀, π.ramificationIdx y x) =
          Fintype.card (π.fibrePts y) - 1 := by
        rw [Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]
      rw [π.sum_ramificationIdx_eq_deg y, hx₀, hsum_erase] at hsum
      have hpos : 1 ≤ Fintype.card (π.fibrePts y) :=
        Finset.card_pos.mpr ⟨x₀, Finset.mem_univ x₀⟩
      omega
  · intro h y
    have : Fintype (π.fibrePts y) := Fintype.ofFinite _
    have hcard : π.deg - 1 ≤ Fintype.card (π.fibrePts y) := by
      simpa [Nat.card_eq_fintype_card] using h y
    have hsum : (∑ x : π.fibrePts y, π.ramificationIdx y x) = π.deg :=
      π.sum_ramificationIdx_eq_deg y
    have hpos : ∀ x : π.fibrePts y, 1 ≤ π.ramificationIdx y x := π.one_le_ramificationIdx y
    have hdiff : (∑ x : π.fibrePts y, (π.ramificationIdx y x - 1)) + Fintype.card (π.fibrePts y) =
        π.deg := by
      rw [← hsum, ← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx := hpos x
      omega
    have hle1 : (∑ x : π.fibrePts y, (π.ramificationIdx y x - 1)) ≤ 1 := by omega
    by_cases hzero : (∑ x : π.fibrePts y, (π.ramificationIdx y x - 1)) = 0
    · left
      intro x
      have hx0 : π.ramificationIdx y x - 1 = 0 :=
        Finset.sum_eq_zero_iff.mp hzero x (Finset.mem_univ x)
      have := hpos x
      omega
    · right
      have hone : (∑ x : π.fibrePts y, (π.ramificationIdx y x - 1)) = 1 := by omega
      obtain ⟨x₀, -, hx₀⟩ : ∃ x₀ ∈ (Finset.univ : Finset (π.fibrePts y)),
          π.ramificationIdx y x₀ - 1 = 1 := by
        by_contra hnone
        push Not at hnone
        have hlt : ∀ x ∈ (Finset.univ : Finset (π.fibrePts y)), π.ramificationIdx y x - 1 ≤ 0 := by
          intro x hx
          have hx_le : π.ramificationIdx y x - 1 ≤ 1 :=
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx).trans hone.le
          exact Nat.le_of_lt_succ (lt_of_le_of_ne hx_le (hnone x hx))
        have hle0 : (∑ x : π.fibrePts y, (π.ramificationIdx y x - 1)) ≤ 0 := by
          simpa using Finset.sum_le_sum hlt
        omega
      have herase : (∑ x ∈ Finset.univ.erase x₀, (π.ramificationIdx y x - 1)) = 0 := by
        have hs := Finset.add_sum_erase Finset.univ (fun x => π.ramificationIdx y x - 1)
          (Finset.mem_univ x₀)
        omega
      have hx₀_eq : π.ramificationIdx y x₀ = 2 := by omega
      have hrest : ∀ x, x ≠ x₀ → π.ramificationIdx y x = 1 := by
        intro x hne
        have hx0 := Finset.sum_eq_zero_iff.mp herase x
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩)
        have := hpos x
        omega
      refine ⟨⟨x₀, hx₀_eq, fun x hx => by
        by_contra hne
        have h1 := hrest x hne
        omega⟩, fun x => ?_⟩
      by_cases hx : x = x₀
      · right; subst hx; exact hx₀_eq
      · left; exact hrest x hx

/-- Equivalence between `IsSimplyBranched π` and generic étaleness plus `deg π - 1 ≤ #fibre`. -/
theorem isSimplyBranched_iff_ramification (π : CurveCover k C D) :
    π.IsSimplyBranched ↔
      (∀ y : GeomPoint D.toScheme,
        IsGenericPoint (y.toHom (default : Spec (.of y.field))) Set.univ → π.isEtaleAtGeomPoint y) ∧
      (∀ y : GeomPoint D.toScheme, π.deg - 1 ≤ Nat.card (π.fibrePts y)) := by
  rw [← fibre_dichotomy_iff_card_geomFibre π]
  exact ⟨fun h => ⟨h.generic_etale, h.fibre_dichotomy⟩,
    fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

end CurveCover

/-- A relative curve cover `cov : X ⟶ D` over `S` is a **family of simply branched covers**
when its fibre over every field-valued point of `S` is simply branched. -/
def RelativeCurveCover.IsSimplyBranchedFamily {S : Scheme.{u}} {X D : RelativeSmoothCurve S}
    (cov : RelativeCurveCover S X D) : Prop :=
  ∀ {k : Type u} [Field k] (y : Spec (.of k) ⟶ S), (cov.fibre y).IsSimplyBranched

end SimplyBranched
