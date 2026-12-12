/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.CharP.LocalRing
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Field.Krasner
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.Topology.Algebra.Valued.LocallyCompact
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
public import StacksFrontier.AlgebraicGeometry.GrassmannianScheme.ChartMatrix
public import StacksFrontier.AlgebraicGeometry.HProjective.Basic
public import StacksFrontier.AlgebraicGeometry.Limits.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.ProjectiveCurve.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.BaseChange
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.StandardAffineChart
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Grassmannian
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OverBase
public import StacksFrontier.AlgebraicGeometry.Recovery27.GrassmannianScheme
public import StacksFrontier.RingTheory.RegularLocalRing.FlatLocalHom
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
-- Imported last so `CategoryTheory.Abelian.instIsStableUnderCobaseChangeMonomorphisms`
-- (duplicated in Mathlib's `CommSq` and `Monomorphisms`) resolves identically in
-- `Challenge` and `Solution` under `lake comparator`.
public import Mathlib.CategoryTheory.Abelian.Monomorphisms

/-!
# Standalone Specification Definitions

Shared definitions for the standalone statements of the main theorems from Harry Spencer
(*Simply Branched Covers of Curves and Wild Conductor Exponents*, arXiv:2607.24454), stated
without importing `SimplyBranched` and imported by both `Challenge.lean` and `Solution.lean`.
-/

@[expose] public noncomputable section

universe u

namespace SimplyBranchedChallenge

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
open scoped TensorProduct IntermediateField NNReal Polynomial Topology nonZeroDivisors

/-! ## Section 1: Smooth Proper Curves, Finite Covers, and Simple Branching -/

section CurvesAndCovers

/-- The integral model `projectiveSpaceAtUniverse.{u} n` is proper over the terminal scheme. -/
theorem isProper_terminal_from_projectiveSpaceAtUniverse (n : ℕ) :
    IsProper (terminal.from (projectiveSpaceAtUniverse.{u} n)) :=
  AlgebraicGeometry.ProjectiveSpace.isProper_terminal_from.{u} n

/-- Relative projective space `ℙⁿ_S ⟶ S` is proper over every base scheme `S`. -/
instance isProper_projectiveSpaceOver (n : ℕ) (S : Scheme.{u}) :
    IsProper (projectiveSpaceOver n S ↘ S) := by
  change IsProper (pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n)))
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n))).flip
    (isProper_terminal_from_projectiveSpaceAtUniverse n)

/-- A smooth proper geometrically connected curve over a field `k`. -/
structure SmoothCurve (k : Type u) [Field k] where
  toScheme : Scheme.{u}
  str : toScheme ⟶ Spec (.of k)
  smoothRelDim : SmoothOfRelativeDimension 1 str := by infer_instance
  proper : IsProper str := by infer_instance
  geometricallyConnected : GeometricallyConnected str := by infer_instance

attribute [instance] SmoothCurve.smoothRelDim SmoothCurve.proper SmoothCurve.geometricallyConnected

namespace SmoothCurve

variable {k : Type u} [Field k] (C : SmoothCurve k)

instance : Smooth C.str := SmoothOfRelativeDimension.smooth 1 C.str
instance : Flat C.str := inferInstance
instance : LocallyOfFinitePresentation C.str := inferInstance
instance : LocallyOfFiniteType C.str := inferInstance
instance : IsSeparated C.str := inferInstance
instance : QuasiCompact C.str := inferInstance
instance : CompactSpace C.toScheme := QuasiCompact.compactSpace_of_compactSpace C.str
instance : ConnectedSpace C.toScheme := GeometricallyConnected.connectedSpace_of_subsingleton C.str
instance : Nonempty C.toScheme := inferInstance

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

/-- A family of smooth proper geometrically connected curves over a base scheme `S`. -/
structure RelativeSmoothCurve (S : Scheme.{u}) where
  toScheme : Scheme.{u}
  str : toScheme ⟶ S
  smoothRelDim : SmoothOfRelativeDimension 1 str := by infer_instance
  proper : IsProper str := by infer_instance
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

/-- A finite flat cover `π : C ⟶ D` of constant positive degree between smooth proper
geometrically connected curves over `k`. -/
structure CurveCover (k : Type u) [Field k] (C D : SmoothCurve k) where
  toHom : C.toScheme ⟶ D.toScheme
  «over» : toHom ≫ D.str = C.str
  finite : IsFinite toHom := by infer_instance
  flat : Flat toHom := by infer_instance
  lfp : LocallyOfFinitePresentation toHom := by infer_instance
  deg : ℕ
  deg_pos : 0 < deg
  finrank_eq : ∀ y : D.toScheme, toHom.finrank y = deg

attribute [instance] CurveCover.finite CurveCover.flat CurveCover.lfp

/-- A finite flat cover `cov : X ⟶ D` of constant positive degree between relative smooth
proper curves over `S`. -/
structure RelativeCurveCover (S : Scheme.{u}) (X D : RelativeSmoothCurve S) where
  toHom : X.toScheme ⟶ D.toScheme
  «over» : toHom ≫ D.str = X.str
  finite : IsFinite toHom := by infer_instance
  flat : Flat toHom := by infer_instance
  lfp : LocallyOfFinitePresentation toHom := by infer_instance
  deg : ℕ
  deg_pos : 0 < deg
  finrank_eq : ∀ y : D.toScheme, toHom.finrank y = deg

attribute [instance] RelativeCurveCover.finite RelativeCurveCover.flat RelativeCurveCover.lfp

namespace RelativeCurveCover

variable {S : Scheme.{u}} {X D : RelativeSmoothCurve S}

lemma isPullback_baseChangeRelCover {S' : Scheme.{u}} (g : S' ⟶ S)
    (cov : RelativeCurveCover S X D) :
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
  «over» := by simp [RelativeSmoothCurve.baseChange]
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
    «over» := b.over
    finite := b.finite
    flat := b.flat
    lfp := b.lfp
    deg := b.deg
    deg_pos := b.deg_pos
    finrank_eq := b.finrank_eq }

end RelativeCurveCover

/-- A geometric point `Spec Ω ⟶ X` of a scheme `X`, where `Ω` is an algebraically closed field. -/
structure GeomPoint (X : Scheme.{u}) where
  field : Type u
  [isField : Field field]
  [algClosed : IsAlgClosed field]
  toHom : Spec (.of field) ⟶ X

attribute [instance] GeomPoint.isField GeomPoint.algClosed

/-- The scheme-theoretic geometric fibre `X ×_Y Spec Ω` of `f : X ⟶ Y` over `y : GeomPoint Y`. -/
def geomFibre {X Y : Scheme.{u}} (f : X ⟶ Y) (y : GeomPoint Y) : Scheme.{u} :=
  pullback f y.toHom

/-- A finite flat cover `π : C ⟶ D` of degree `d` is étale over a geometric point `y` iff its
geometric fibre has `d` distinct points. -/
def CurveCover.isEtaleAtGeomPoint {k : Type u} [Field k] {C D : SmoothCurve k}
    (π : CurveCover k C D) (y : GeomPoint D.toScheme) : Prop :=
  Nat.card (geomFibre π.toHom y) = π.deg

/-- A finite flat cover `π : C ⟶ D` is **simply branched** if it is generically étale and every
geometric fibre has at least `deg π - 1` distinct points (equivalently, every geometric fibre is
either étale or has a unique ramification point of index `2`). -/
structure CurveCover.IsSimplyBranched {k : Type u} [Field k] {C D : SmoothCurve k}
    (π : CurveCover k C D) : Prop where
  generic_etale : ∀ y : GeomPoint D.toScheme,
    IsGenericPoint (y.toHom (default : Spec (.of y.field))) Set.univ → π.isEtaleAtGeomPoint y
  fibre_card : ∀ y : GeomPoint D.toScheme, π.deg - 1 ≤ Nat.card (geomFibre π.toHom y)

/-- The projective line `ℙ¹_k` packaged as a `SmoothCurve k`. -/
def projectiveLine (k : Type u) [Field k] : SmoothCurve k where
  toScheme := projectiveSpaceOver 1 (Spec (.of k))
  str := projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k)
  smoothRelDim := projectiveSpaceOver.smoothOfRelativeDimension 1 (Spec (.of k))
  proper := isProper_projectiveSpaceOver 1 (Spec (.of k))
  geometricallyConnected := by
    rw [GeometricallyConnected.eq_geometrically,
      geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
    intro K _ _
    have hiso : Limits.pullback (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k))
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≅
        projectiveSpaceOver 1 (Spec (.of K)) :=
      (pullbackSymmetry _ _).trans
        ((pullbackRightPullbackFstIso (terminal.from (Spec (.of k)))
            (terminal.from (projectiveSpaceAtUniverse.{u} 1))
            (Spec.map (CommRingCat.ofHom (algebraMap k K)))).trans
          (pullback.congrHom (terminal.comp_from _) rfl))
    rw [hiso.hom.homeomorph.connectedSpace_iff]
    have _ : IsIntegral (projectiveSpaceOver 1 (Spec (.of K))) :=
      isIntegral_projectiveSpace_one K
    infer_instance

end CurvesAndCovers

/-! ## Section 2: Analytic / `p`-Adic Topology on `K`-Points -/

section PadicTopologyDefs

/-- A `K`-rational point `Spec K ⟶ X` of a scheme `X`. -/
abbrev KPoint (K : Type u) [Field K] (X : Scheme.{u}) : Type u :=
  Spec (.of K) ⟶ X

/-- The `K`-rational points of a `K`-scheme `str : S ⟶ Spec K`. -/
abbrev KPointOver {K : Type u} [Field K] {S : Scheme.{u}} (str : S ⟶ Spec (.of K)) : Type u :=
  { x : KPoint K S // x ≫ str = 𝟙 (Spec (.of K)) }

/-- The unique point of `Spec (.of K)`. -/
def specFieldPoint (K : Type u) [Field K] : Spec (.of K) :=
  default

/-- Pointwise topology on `R →ₐ[K] K` induced by coercion to functions `R → K`. -/
@[instance_reducible]
def algHomPadicTopology (K R : Type u) [Field K] [TopologicalSpace K] [CommRing R] [Algebra K R] :
    TopologicalSpace (R →ₐ[K] K) :=
  TopologicalSpace.induced (fun φ : R →ₐ[K] K => (φ : R → K)) Pi.topologicalSpace

lemma le_preimage_top {X Y : Scheme.{u}} (f : X ⟶ Y) (U : X.Opens) : U ≤ f ⁻¹ᵁ ⊤ :=
  le_top.trans_eq (by simp)

/-- The canonical `K`-algebra structure on `Γ(S, U)` induced by `str : S ⟶ Spec K`. -/
@[instance_reducible]
def chartAlg {K : Type u} [Field K] {S : Scheme.{u}} (str : S ⟶ Spec (CommRingCat.of K))
    (U : S.Opens) : Algebra K Γ(S, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ str.appLE ⊤ U (le_preimage_top str U)).hom.toAlgebra

/-- The `K`-algebra homomorphism `Γ(S, U) →ₐ[K] K` associated to a `K`-point landing in `U`. -/
def chartMap {K : Type u} [Field K] {S : Scheme.{u}} (str : S ⟶ Spec (CommRingCat.of K))
    {U : S.Opens} (x : KPointOver str) (hx : x.1 (specFieldPoint K) ∈ U) :
    let _ := chartAlg str U
    Γ(S, U) →ₐ[K] K :=
  let _ := chartAlg str U
  let hx_pre : ⊤ ≤ x.1 ⁻¹ᵁ U := fun z _ => by simpa [Subsingleton.elim z (specFieldPoint K)] using hx
  { toRingHom := (x.1.appLE U ⊤ hx_pre ≫
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom
    commutes' := fun c => by
      change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          str.appLE ⊤ U (le_preimage_top str U) ≫
          x.1.appLE U ⊤ hx_pre ≫
          (Scheme.ΓSpecIso (CommRingCat.of K)).hom) c = c
      have hcomp :
          str.appLE ⊤ U (le_preimage_top str U) ≫ x.1.appLE U ⊤ hx_pre =
            (x.1 ≫ str).appTop := by
        rw [Scheme.Hom.appLE_comp_appLE]
        exact ((x.1 ≫ str).app_eq_appLE (U := ⊤)).symm
      have hxstr : (x.1 ≫ str).appTop = Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of K))) := by
        rw [x.2]
      have htot :
          (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
            str.appLE ⊤ U (le_preimage_top str U) ≫
            x.1.appLE U ⊤ hx_pre ≫
            (Scheme.ΓSpecIso (CommRingCat.of K)).hom = 𝟙 (CommRingCat.of K) := by
        rw [← Category.assoc _ (x.1.appLE U ⊤ hx_pre), hcomp, hxstr,
          Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
      exact congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K => f c) htot }

/-- Image in `KPointOver str` of an open subset `W ⊆ (Γ(S, U) →ₐ[K] K)` on an affine chart `U`. -/
def chartImage {K : Type u} [Field K] {S : Scheme.{u}} (str : S ⟶ Spec (CommRingCat.of K))
    {U : S.Opens} (_hU : IsAffineOpen U) (W : Set (let _ := chartAlg str U; Γ(S, U) →ₐ[K] K)) :
    Set (KPointOver str) :=
  { x | ∃ hx : x.1 (specFieldPoint K) ∈ U, chartMap str x hx ∈ W }

/-- The canonical analytic / `p`-adic topology on `KPointOver str` generated by affine chart open sets. -/
@[instance_reducible]
def padicTopology {K : Type u} [Field K] [TopologicalSpace K] {S : Scheme.{u}}
    (str : S ⟶ Spec (CommRingCat.of K)) : TopologicalSpace (KPointOver str) :=
  TopologicalSpace.generateFrom
    { B : Set (KPointOver str) | ∃ (U : S.Opens) (hU : IsAffineOpen U)
      (W : Set (let _ := chartAlg str U; Γ(S, U) →ₐ[K] K)),
      (@IsOpen _ (let _ := chartAlg str U; algHomPadicTopology K Γ(S, U)) W) ∧
        B = chartImage str hU W }

section InfinityPoint

attribute [local implicit_reducible] projectiveSpaceAtUniverse

/-- The standard affine chart around `∞ = [0 : 1]` on `ℙ¹_S`. -/
def InfChart (S : Scheme.{u}) : 𝔸(ULift.{u} (Fin 1); S) ⟶ projectiveSpaceOver 1 S :=
  projectiveSpaceOver.affineChart 1 1 (Equiv.ulift.trans (finSuccAboveEquiv (1 : Fin 2))) S

/-- The `K`-rational point `∞ = [0 : 1]` of `ℙ¹_K`. -/
def infinityPoint (K : Type u) [Field K] : KPointOver (projectiveLine K).str :=
  ⟨AffineSpace.homOfVector (𝟙 (Spec (.of K))) (fun _ => 0) ≫ InfChart (Spec (.of K)), by
    dsimp only [InfChart, projectiveLine]
    rw [Category.assoc, projectiveSpaceOver.affineChart_over, AffineSpace.homOfVector_over]⟩

/-- The `AlgebraicClosure K`-geometric point at `∞ ∈ ℙ¹_K`. -/
def infinityGeomPoint (K : Type u) [Field K] : GeomPoint (projectiveLine K).toScheme :=
  ⟨AlgebraicClosure K, Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫
    (infinityPoint K).1⟩

end InfinityPoint

end PadicTopologyDefs

/-! ## Section 3: Deformations over `k[t]/(t^{n+1})` and `k[[t]]` -/

section FormalDeformations

/-- The truncated polynomial algebra `k[t]/(t^{n+1})`. -/
abbrev TruncPoly (k : Type u) [Field k] (n : ℕ) : Type u :=
  Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)}

namespace TruncPoly

variable {k : Type u} [Field k]

/-- The residue `k`-algebra map `k[t]/(t^{n+1}) →ₐ[k] k` given by `t ↦ 0`. -/
def aug (n : ℕ) : TruncPoly k n →ₐ[k] k :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)}) (Polynomial.aeval (0 : k))
    (fun f hf => by
      rw [Ideal.mem_span_singleton] at hf
      obtain ⟨q, rfl⟩ := hf
      simp [map_mul, map_pow])

/-- The canonical projection `k[t]/(t^{m+1}) →ₐ[k] k[t]/(t^{n+1})` for `n ≤ m`. -/
def proj {m n : ℕ} (h : n ≤ m) : TruncPoly k m →ₐ[k] TruncPoly k n :=
  Ideal.Quotient.factorₐ k (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow (Polynomial.X : Polynomial k) (Nat.add_le_add_right h 1))

theorem comp_aug {m n : ℕ} (h : n ≤ m) : (aug (k := k) n).comp (proj (k := k) h) = aug (k := k) m := by
  ext f
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  simp [aug, proj]

end TruncPoly

/-- The augmentation `k[[t]] →ₐ[k] k` given by constant coefficient. -/
def powerSeriesAug (k : Type u) [Field k] : PowerSeries k →ₐ[k] k where
  toRingHom := PowerSeries.constantCoeff
  commutes' r := PowerSeries.constantCoeff_C r

/-- The quotient `k`-algebra map `PowerSeries k →ₐ[k] TruncPoly k n` modulo `(t^{n+1})`. -/
def truncToTruncPoly (k : Type u) [Field k] (n : ℕ) : PowerSeries k →ₐ[k] TruncPoly k n where
  toFun f := Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) f)
  map_one' := by rw [PowerSeries.trunc_one]; rfl
  map_mul' f g := by
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc]
    simp only [hd, ↓reduceIte, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hd, ← Polynomial.coe_mul]
    rw [Polynomial.coeff_coe, sub_self]
  map_zero' := by rw [map_zero, map_zero]
  map_add' f g := by rw [map_add, map_add]
  commutes' r := by rw [PowerSeries.algebraMap_apply, PowerSeries.trunc_C]; rfl

theorem aug_comp_truncToTruncPoly (k : Type u) [Field k] (n : ℕ) :
    (TruncPoly.aug (k := k) n).comp (truncToTruncPoly k n) = powerSeriesAug k := by
  ext f
  change Polynomial.aeval (0 : k) (PowerSeries.trunc (n + 1) f) = PowerSeries.constantCoeff f
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_trunc]
  simp

/-- The canonical morphism `Spec A ⟶ Spec k` from a `k`-algebra `A`. -/
abbrev baseSpecMap (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    Spec (.of A) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

/-- The constant relative smooth curve `D ×_k Spec A` over `Spec A`. -/
def constCurve {k : Type u} [Field k] (D : SmoothCurve k) (A : Type u)
    [CommRing A] [Algebra k A] : RelativeSmoothCurve (Spec (.of A)) :=
  D.toRelativeSmoothCurve.baseChange (baseSpecMap k A)

/-- The base point `Spec k ⟶ Spec A` attached to an augmentation `aug : A →ₐ[k] k`. -/
def reductionPoint {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) : Spec (.of k) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom aug.toRingHom)

theorem reductionPoint_comp_algebraMap {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) :
    reductionPoint aug ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = 𝟙 (Spec (.of k)) := by
  rw [reductionPoint, ← Spec.map_comp]
  convert Spec.map_id (CommRingCat.of k)
  ext x
  exact aug.commutes x

set_option backward.isDefEq.respectTransparency false in
/-- The canonical isomorphism `(D ×_k Spec A) ×_{Spec A} Spec k ≅ D` over `Spec k`. -/
def constCurveFibreIso {k : Type u} [Field k] (D : SmoothCurve k) {A : Type u}
    [CommRing A] [Algebra k A] (aug : A →ₐ[k] k) :
    ((constCurve D A).fibre (reductionPoint aug)).toScheme ≅ D.toScheme where
  hom := pullback.snd (reductionPoint aug) (constCurve D A).str ≫
    pullback.snd (baseSpecMap k A) D.toRelativeSmoothCurve.str
  inv := pullback.lift D.toRelativeSmoothCurve.str
    (pullback.lift (D.toRelativeSmoothCurve.str ≫ reductionPoint aug) (𝟙 D.toScheme) (by
      rw [Category.assoc, reductionPoint_comp_algebraMap, Category.comp_id, Category.id_comp]))
    (by
      change D.toRelativeSmoothCurve.str ≫ reductionPoint aug =
        pullback.lift (D.toRelativeSmoothCurve.str ≫ reductionPoint aug) (𝟙 D.toScheme) _ ≫
          pullback.fst (baseSpecMap k A) D.toRelativeSmoothCurve.str
      rw [pullback.lift_fst])
  hom_inv_id := by
    dsimp only [RelativeSmoothCurve.fibre]
    have hfst : pullback.fst (baseSpecMap k A) D.toRelativeSmoothCurve.str = (constCurve D A).str := rfl
    have hDA : pullback.snd (baseSpecMap k A) D.toRelativeSmoothCurve.str ≫
          D.toRelativeSmoothCurve.str = (constCurve D A).str ≫ baseSpecMap k A := by
      change pullback.snd _ _ ≫ _ = pullback.fst _ _ ≫ _; exact pullback.condition.symm
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, Category.assoc, hDA,
        ← Category.assoc, ← pullback.condition, Category.assoc,
        reductionPoint_comp_algebraMap, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pullback.lift_fst,
          ← Category.assoc (pullback.snd (baseSpecMap k A) D.toRelativeSmoothCurve.str)
            D.toRelativeSmoothCurve.str,
          hDA, ← Category.assoc (pullback.snd (reductionPoint aug) (constCurve D A).str),
          ← Category.assoc (pullback.snd (reductionPoint aug) (constCurve D A).str),
          ← pullback.condition, Category.assoc _ (reductionPoint aug),
          reductionPoint_comp_algebraMap, Category.comp_id, pullback.condition, hfst]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.comp_id]
  inv_hom_id := by
    dsimp only [RelativeSmoothCurve.fibre]
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_snd]

set_option backward.isDefEq.respectTransparency false in
/-- Pullback compatibility isomorphism `((constCurve D A).baseChange spec(φ)).toScheme ≅ (constCurve D B).toScheme`. -/
def constCurveBaseChangeIso {k : Type u} [Field k] (D : SmoothCurve k) {A B : Type u}
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) :
    ((constCurve D A).baseChange (Spec.map (CommRingCat.ofHom φ.toRingHom))).toScheme ≅
      (constCurve D B).toScheme where
  hom := pullback.lift (pullback.fst _ _)
    (pullback.snd (Spec.map (CommRingCat.ofHom φ.toRingHom)) (constCurve D A).str ≫
      pullback.snd (baseSpecMap k A) D.str)
    (by
      dsimp only [constCurve, RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str,
        SmoothCurve.toRelativeSmoothCurve]
      have hcomp : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ baseSpecMap k A = baseSpecMap k B := by
        rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext x; simp
      rw [← hcomp, ← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
        Category.assoc])
  inv := pullback.lift (pullback.fst _ _)
    (pullback.lift
      (pullback.fst (baseSpecMap k B) D.str ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
      (pullback.snd (baseSpecMap k B) D.str)
      (by
        dsimp only [constCurve, RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str,
          SmoothCurve.toRelativeSmoothCurve]
        rw [Category.assoc]
        have hcomp : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ baseSpecMap k A = baseSpecMap k B := by
          rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext x; simp
        rw [hcomp, pullback.condition]))
    (by
      dsimp only [constCurve, RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str,
        SmoothCurve.toRelativeSmoothCurve]
      simp)
  hom_inv_id := by
    dsimp only [constCurve, RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str,
      SmoothCurve.toRelativeSmoothCurve]
    apply pullback.hom_ext
    · simp
    · apply pullback.hom_ext
      · simp [pullback.condition]
      · simp
  inv_hom_id := by
    dsimp only [constCurve, RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str,
      SmoothCurve.toRelativeSmoothCurve]
    apply pullback.hom_ext <;> simp

/-- A deformation of a finite flat cover `π : C ⟶ D` over an augmented `k`-algebra `(A, aug)`. -/
structure DeformationOver {k : Type u} [Field k] {C D : SmoothCurve k}
    (π : CurveCover k C D) {A : Type u} [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) where
  C_A : RelativeSmoothCurve (Spec (.of A))
  cover : RelativeCurveCover (Spec (.of A)) C_A (constCurve D A)
  deg_eq : cover.deg = π.deg
  redIso : (C_A.fibre (reductionPoint aug)).toScheme ≅ C.toScheme
  redIso_str : redIso.hom ≫ C.str = (C_A.fibre (reductionPoint aug)).str
  redIso_cover : (cover.fibre (reductionPoint aug)).toHom ≫ (constCurveFibreIso D aug).hom =
    redIso.hom ≫ π.toHom

namespace DeformationOver

/-- Isomorphism of deformations of `π` over `(A, aug)`. -/
structure Isomorphic {k : Type u} [Field k] {C D : SmoothCurve k} {π : CurveCover k C D}
    {A : Type u} [CommRing A] [Algebra k A] {aug : A →ₐ[k] k}
    (𝒟₁ 𝒟₂ : DeformationOver π aug) : Prop where
  exists_iso : ∃ (e : 𝒟₁.C_A.toScheme ≅ 𝒟₂.C_A.toScheme),
    e.hom ≫ 𝒟₂.cover.toHom = 𝒟₁.cover.toHom ∧
    ∃ (e₀ : (𝒟₁.C_A.fibre (reductionPoint aug)).toScheme ≅
      (𝒟₂.C_A.fibre (reductionPoint aug)).toScheme),
      e₀.hom ≫ pullback.snd (reductionPoint aug) 𝒟₂.C_A.str =
        pullback.snd (reductionPoint aug) 𝒟₁.C_A.str ≫ e.hom ∧
      e₀.hom ≫ 𝒟₂.redIso.hom = 𝒟₁.redIso.hom

set_option backward.isDefEq.respectTransparency false in
/-- Base change of a deformation along a `k`-algebra map `φ : A →ₐ[k] B`. -/
def baseChange {k : Type u} [Field k] {C D : SmoothCurve k} {π : CurveCover k C D}
    {A : Type u} [CommRing A] [Algebra k A] {aug : A →ₐ[k] k}
    (𝒟 : DeformationOver π aug) {B : Type u} [CommRing B] [Algebra k B]
    {augB : B →ₐ[k] k} (φ : A →ₐ[k] B) (haug : augB.comp φ = aug) :
    DeformationOver π augB where
  C_A := 𝒟.C_A.baseChange (Spec.map (CommRingCat.ofHom φ.toRingHom))
  cover :=
    let b := 𝒟.cover.baseChange (Spec.map (CommRingCat.ofHom φ.toRingHom))
    let e := constCurveBaseChangeIso D φ
    { toHom := b.toHom ≫ e.hom
      «over» := by
        dsimp only [e, b, constCurveBaseChangeIso, constCurve, RelativeSmoothCurve.baseChange,
          RelativeSmoothCurve.str, SmoothCurve.toRelativeSmoothCurve]
        rw [Category.assoc, pullback.lift_fst]
        exact b.over
      finite := MorphismProperty.comp_mem _ b.toHom e.hom b.finite inferInstance
      flat := MorphismProperty.comp_mem _ b.toHom e.hom b.flat inferInstance
      lfp := MorphismProperty.comp_mem _ b.toHom e.hom b.lfp inferInstance
      deg := b.deg
      deg_pos := b.deg_pos
      finrank_eq := fun y => by
        have hpb : IsPullback (𝟙 _) b.toHom (b.toHom ≫ e.hom) e.hom :=
          IsPullback.of_horiz_isIso ⟨by simp⟩
        let y₀ : (RelativeSmoothCurve.baseChange (Spec.map (CommRingCat.ofHom φ.toRingHom))
            (constCurve D A)).toScheme := e.inv y
        have hy : y = e.hom y₀ := by rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl
        change Scheme.Hom.finrank (b.toHom ≫ e.hom) y = b.deg
        rw [hy, ← Scheme.Hom.finrank_of_isPullback (𝟙 _) b.toHom (b.toHom ≫ e.hom) e.hom hpb y₀,
          b.finrank_eq] }
  deg_eq := 𝒟.deg_eq
  redIso :=
    { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd _ _) (by
        dsimp only [RelativeSmoothCurve.fibre, RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str]
        have hred : reductionPoint augB ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) = reductionPoint aug := by
          rw [reductionPoint, ← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext x
          exact RingHom.congr_fun (congrArg AlgHom.toRingHom haug) x
        rw [← hred, ← Category.assoc, pullback.condition, Category.assoc, pullback.condition, Category.assoc])
      inv := pullback.lift (pullback.fst _ _)
        (pullback.lift (pullback.fst (reductionPoint aug) 𝒟.C_A.str ≫ reductionPoint augB)
          (pullback.snd (reductionPoint aug) 𝒟.C_A.str) (by
            have hred : reductionPoint augB ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) = reductionPoint aug := by
              rw [reductionPoint, ← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext x
              exact RingHom.congr_fun (congrArg AlgHom.toRingHom haug) x
            rw [Category.assoc, hred, pullback.condition]))
        (by dsimp only [RelativeSmoothCurve.fibre, RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str]; simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · dsimp only [RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str]; simp [pullback.condition]
          · simp
      inv_hom_id := by apply pullback.hom_ext <;> simp } ≪≫ 𝒟.redIso
  redIso_str := by
    simp only [Iso.trans_hom, Category.assoc, 𝒟.redIso_str]
    change _ ≫ (pullback.fst _ _) = _
    dsimp only [RelativeSmoothCurve.fibre, RelativeSmoothCurve.str]
    simp
  redIso_cover := by
    simp only [Iso.trans_hom, Category.assoc, ← 𝒟.redIso_cover]
    trans (pullback.snd (reductionPoint augB)
          (𝒟.C_A.baseChange (Spec.map (CommRingCat.ofHom φ.toRingHom))).str ≫
        pullback.snd (Spec.map (CommRingCat.ofHom φ.toRingHom)) 𝒟.C_A.str ≫
        𝒟.cover.toHom ≫ pullback.snd (baseSpecMap k A) D.toRelativeSmoothCurve.str)
    · dsimp only [RelativeCurveCover.fibre, RelativeCurveCover.baseChange, constCurveFibreIso]
      rw [← Category.assoc]
      change (pullback.map _ _ _ _ _ _ _ _ _ ≫ pullback.snd _ _) ≫ _ = _
      rw [pullback.lift_snd, Category.assoc, Category.assoc]
      dsimp only [constCurveBaseChangeIso]
      erw [pullback.lift_snd]
      rw [← Category.assoc (pullback.map _ _ _ _ _ 𝒟.cover.toHom _ _ _), pullback.lift_snd, Category.assoc]
      rfl
    · dsimp only [RelativeCurveCover.fibre, RelativeCurveCover.baseChange, constCurveFibreIso]
      rw [← Category.assoc (pullback.map _ _ _ _ _ 𝒟.cover.toHom _ _ _), pullback.lift_snd,
        Category.assoc (pullback.snd (reductionPoint aug) _), ← Category.assoc (pullback.lift _ _ _),
        pullback.lift_snd, Category.assoc]

end DeformationOver

/-- A compatible formal system of deformations of `π` over `k[t]/(t^{n+1})`. -/
structure CompatibleFormalSystem {k : Type u} [Field k] {C D : SmoothCurve k}
    (π : CurveCover k C D) where
  defAt : ∀ n : ℕ, DeformationOver π (TruncPoly.aug (k := k) n)
  compat : ∀ n : ℕ,
    DeformationOver.Isomorphic
      ((defAt (n + 1)).baseChange (TruncPoly.proj (k := k) (Nat.le_succ n))
        (TruncPoly.comp_aug (k := k) (Nat.le_succ n)))
      (defAt n)

end FormalDeformations

/-! ## Section 4: Non-Degenerate Curve Embeddings and Grassmannian Pencils -/

section FixedSourcePencils

open Stacks.Ample Stacks.ProjectiveSpaceModuli Stacks.ProjectiveFromSections Grassmannian

/-- A non-degenerate closed immersion of a smooth projective curve `C` into `ℙ^r_k` (`1 ≤ r`)
via `r + 1` linearly independent generating global sections of an invertible sheaf `L`. -/
structure NonDegenerateCurveEmbedding (k : Type u) [Field k] (r : ℕ) where
  one_le_rank : 1 ≤ r
  curve : SmoothCurve k
  bundle : curve.toScheme.Modules
  isInvertible : IsInvertibleModule curve.toScheme bundle
  sections : Fin (r + 1) → Γ(bundle, ⊤)
  generates : GeneratesStalks sections
  linearIndependent : ∀ c : Fin (r + 1) → k,
    (∑ i, ((Scheme.ΓSpecIso (.of k)).inv ≫ curve.str.appTop) (c i) • sections i) = 0 →
      c = 0
  isClosedImmersion : IsClosedImmersion (toProjectiveSpaceOver sections generates curve.str)

attribute [instance] NonDegenerateCurveEmbedding.isInvertible
attribute [instance] NonDegenerateCurveEmbedding.isClosedImmersion

/-- A `K`-point `q` of `Gr(r - 1, r + 1)_k` defines a simply branched projection center for `emb`
when its `2 × (r + 1)` chart matrix defines two generating sections of `emb.bundle` over `C_K`
whose induced morphism `C_K ⟶ ℙ¹_K` is a simply branched curve cover. -/
def IsSimplyBranchedCenterPoint {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (q : Spec (.of K) ⟶ Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k))) : Prop :=
  let pK : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let C_K := emb.curve.baseChange K
  let pC : C_K.toScheme ⟶ emb.curve.toScheme := pullback.snd pK emb.curve.str
  let L_K : C_K.toScheme.Modules := (Scheme.Modules.pullback pC).obj emb.bundle
  let _ : IsInvertibleModule C_K.toScheme L_K := inferInstance
  ∃ (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1))
    (p : Spec (.of K) ⟶ Spec (.of (MvPolynomial (Grassmannian.ChartIndex.{u} ι) (ULift.{u} ℤ))))
    (M : Matrix (Fin 2) (Fin (r + 1)) K)
    (s : Fin 2 → Γ(L_K, ⊤))
    (hs_gen : GeneratesStalks s)
    (π : CurveCover K C_K (projectiveLine K)),
    p ≫ Grassmannian.chart (r - 1) (r + 1) ι =
      q ≫ Grassmannian.schemeOver.toIntegral (r - 1) (r + 1) (Spec (.of k)) ∧
    (∀ a j, M a j = (Scheme.ΓSpecIso (.of K)).hom.hom
      (Grassmannian.chartMatrix ι (AffineSpace.toSpecMvPolyIntEquiv _ p)
        (Fin.cast (by have := emb.one_le_rank; omega) a) j)) ∧
    (∀ a, s a = ∑ j : Fin (r + 1),
      ((Scheme.ΓSpecIso (.of K)).inv ≫ C_K.str.appTop) (M a j) •
        pullbackGlobalSections pC emb.bundle (emb.sections j)) ∧
    π.toHom = toProjectiveSpaceOver s hs_gen C_K.str ∧
    π.IsSimplyBranched

/-- A `K`-point `V` of `Gr(2, r + 1)_K` defines a simply branched pencil for `emb` when the unique
rank-2 matrix `M : Matrix (Fin 2) (Fin (r + 1)) K` orthogonal to the `(r - 1) × (r + 1)` chart
matrix of `V` produces generating sections on `C_K = C ×_K Spec K` whose projection `C_K ⟶ ℙ¹_K`
is a simply branched curve cover. -/
def IsSimplyBranchedDualPoint {K : Type u} [Field K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding K r)
    (V : KPointOver (Grassmannian.schemeOver.over 2 (r + 1) (Spec (.of K))).hom) : Prop :=
  let pK : Spec (.of K) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K))
  let C_K := emb.curve.baseChange K
  let pC : C_K.toScheme ⟶ emb.curve.toScheme := pullback.snd pK emb.curve.str
  let L_K : C_K.toScheme.Modules := (Scheme.Modules.pullback pC).obj emb.bundle
  let _ : IsInvertibleModule C_K.toScheme L_K := inferInstance
  ∃ (ιV : Fin ((r + 1) - 2) ↪ Fin (r + 1))
    (pV : Spec (.of K) ⟶ Spec (.of (MvPolynomial (Grassmannian.ChartIndex.{u} ιV) (ULift.{u} ℤ))))
    (M : Matrix (Fin 2) (Fin (r + 1)) K)
    (ιM : Fin 2 ↪ Fin (r + 1))
    (s : Fin 2 → Γ(L_K, ⊤))
    (hs_gen : GeneratesStalks s)
    (π : CurveCover K C_K (projectiveLine K)),
    pV ≫ Grassmannian.chart 2 (r + 1) ιV =
      V.1 ≫ Grassmannian.schemeOver.toIntegral 2 (r + 1) (Spec (.of K)) ∧
    IsUnit (M.submatrix id ιM).det ∧
    ((Grassmannian.chartMatrix ιV (AffineSpace.toSpecMvPolyIntEquiv _ pV)).map
      (Scheme.ΓSpecIso (.of K)).hom.hom) * M.transpose = 0 ∧
    (∀ a, s a = ∑ j : Fin (r + 1),
      ((Scheme.ΓSpecIso (.of K)).inv ≫ C_K.str.appTop) (M a j) •
        pullbackGlobalSections pC emb.bundle (emb.sections j)) ∧
    π.toHom = toProjectiveSpaceOver s hs_gen C_K.str ∧
    π.IsSimplyBranched

end FixedSourcePencils

/-! ## Section 5: Wild Conductor Exponent and Branch-Orbit Weight -/

section LocalIntegers

/-- The multiplicative valuation `x ↦ ‖x‖₊` on an ultrametric normed field. -/
def normValuation (L : Type*) [NontriviallyNormedField L] [IsUltrametricDist L] :
    Valuation L ℝ≥0 where
  toFun x := ‖x‖₊
  map_zero' := nnnorm_zero
  map_one' := nnnorm_one
  map_mul' := nnnorm_mul
  map_add_le_max' x y := by
    change (‖x + y‖ : ℝ) ≤ max ‖x‖ ‖y‖
    exact IsUltrametricDist.norm_add_le_max x y

/-- The valuation subring `{ x : L | ‖x‖ ≤ 1 }` of an ultrametric normed field `L`. -/
def normRingOfIntegers (L : Type*) [NontriviallyNormedField L]
    [IsUltrametricDist L] : ValuationSubring L :=
  (normValuation L).valuationSubring

lemma mem_normRingOfIntegers_iff {L : Type*} [NontriviallyNormedField L]
    [IsUltrametricDist L] {x : L} :
    x ∈ normRingOfIntegers L ↔ ‖x‖ ≤ 1 := by
  change (‖x‖₊ : ℝ≥0) ≤ 1 ↔ ‖x‖ ≤ 1
  exact NNReal.coe_le_coe

lemma mem_maximalIdeal_normRingOfIntegers_iff {L : Type*} [NontriviallyNormedField L]
    [IsUltrametricDist L] {x : normRingOfIntegers L} :
    x ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ↔ ‖(x : L)‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_exists_inv]
  constructor
  · intro hnot
    by_contra! hle
    have hx1 : ‖(x : L)‖ = 1 := le_antisymm (mem_normRingOfIntegers_iff.mp x.2) hle
    have hx0 : (x : L) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx1
      exact zero_ne_one hx1
    have hinv : ‖(x : L)⁻¹‖ ≤ 1 := by rw [norm_inv, hx1, inv_one]
    exact hnot ⟨⟨(x : L)⁻¹, mem_normRingOfIntegers_iff.mpr hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
  · rintro hlt ⟨y, hy⟩
    have hmul : (x : L) * (y : L) = 1 := congrArg Subtype.val hy
    have hy1 : ‖(y : L)‖ ≤ 1 := mem_normRingOfIntegers_iff.mp y.2
    have h1 : (1 : ℝ) = ‖(x : L)‖ * ‖(y : L)‖ := by rw [← norm_mul, hmul, norm_one]
    have hlt1 : ‖(x : L)‖ * ‖(y : L)‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hy1) hlt
    linarith

/-- Ring homomorphism from `normRingOfIntegers M` to `normRingOfIntegers L` for a normed algebra. -/
def normRingOfIntegersMap {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M]
    [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra M L] :
    normRingOfIntegers M →+* normRingOfIntegers L where
  toFun x := ⟨algebraMap M L (x : M), mem_normRingOfIntegers_iff.mpr <| by
    rw [norm_algebraMap']
    exact mem_normRingOfIntegers_iff.mp x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

instance instAlgebraNormRingOfIntegers {M L : Type*} [NontriviallyNormedField M]
    [IsUltrametricDist M] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] :
    Algebra (normRingOfIntegers M) (normRingOfIntegers L) :=
  (normRingOfIntegersMap (M := M) (L := L)).toAlgebra

lemma algebraMap_normRingOfIntegers_apply {M L : Type*} [NontriviallyNormedField M]
    [IsUltrametricDist M] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] (x : normRingOfIntegers M) :
    ((algebraMap (normRingOfIntegers M) (normRingOfIntegers L) x : normRingOfIntegers L) : L) =
      algebraMap M L (x : M) :=
  rfl

instance instIsScalarTowerNormRingOfIntegers {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra M L] :
    IsScalarTower (normRingOfIntegers M) (normRingOfIntegers L) L where
  smul_assoc x y z := by
    change ((x • y : normRingOfIntegers L) : L) * z = (x : M) • ((y : L) * z)
    rw [Algebra.smul_def, Algebra.smul_def]
    change algebraMap M L (x : M) * (y : L) * z = algebraMap M L (x : M) * ((y : L) * z)
    rw [mul_assoc]

instance instIsScalarTowerBaseNormRing {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra M L] :
    IsScalarTower (normRingOfIntegers M) M L where
  smul_assoc x y z := by
    change ((x : M) • y) • z = (x : M) • (y • z)
    rw [smul_assoc]

instance instIsScalarTowerNormRingTower {B M L : Type*} [NontriviallyNormedField B]
    [IsUltrametricDist B] [NontriviallyNormedField M] [IsUltrametricDist M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra B M] [NormedAlgebra M L] [NormedAlgebra B L] [IsScalarTower B M L] :
    IsScalarTower (normRingOfIntegers B) (normRingOfIntegers M) (normRingOfIntegers L) where
  smul_assoc x y z := by
    ext1
    change algebraMap M L (algebraMap B M (x : B) * (y : M)) * (z : L) =
      algebraMap B L (x : B) * (algebraMap M L (y : M) * (z : L))
    rw [map_mul, ← IsScalarTower.algebraMap_apply B M L, mul_assoc]

lemma algebraMap_normRingOfIntegers_injective {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra M L] :
    Function.Injective (algebraMap (normRingOfIntegers M) (normRingOfIntegers L)) := by
  intro x y hxy
  ext1
  apply (algebraMap M L).injective
  exact congrArg Subtype.val hxy

instance instFaithfulSMulNormRing {M L : Type*} [NontriviallyNormedField M]
    [IsUltrametricDist M] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] :
    FaithfulSMul (normRingOfIntegers M) (normRingOfIntegers L) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr algebraMap_normRingOfIntegers_injective

instance instIsTorsionFreeNormRing {M L : Type*} [NontriviallyNormedField M]
    [IsUltrametricDist M] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] :
    Module.IsTorsionFree (normRingOfIntegers M) (normRingOfIntegers L) where
  isSMulRegular r hr x y hxy := by
    have hr0 : r ≠ 0 := hr.ne_zero
    have hmul : algebraMap (normRingOfIntegers M) (normRingOfIntegers L) r * x =
        algebraMap (normRingOfIntegers M) (normRingOfIntegers L) r * y := by
      simpa only [Algebra.smul_def] using hxy
    have hr_ne : algebraMap (normRingOfIntegers M) (normRingOfIntegers L) r ≠ 0 := by
      simpa only [map_zero] using
        (algebraMap_normRingOfIntegers_injective (M := M) (L := L)).ne hr0
    exact mul_left_cancel₀ hr_ne hmul

instance instLiesOverNormRing {M L : Type*} [NontriviallyNormedField M]
    [IsUltrametricDist M] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] :
    (IsLocalRing.maximalIdeal (normRingOfIntegers L)).LiesOver
      (IsLocalRing.maximalIdeal (normRingOfIntegers M)) where
  «over» := by
    ext x
    rw [Ideal.mem_comap, mem_maximalIdeal_normRingOfIntegers_iff,
      mem_maximalIdeal_normRingOfIntegers_iff]
    change ‖(x : M)‖ < 1 ↔ ‖algebraMap M L (x : M)‖ < 1
    rw [norm_algebraMap']

instance instIsLocalHomNormRingOfIntegers {M L : Type*} [NontriviallyNormedField M]
    [IsUltrametricDist M] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] :
    IsLocalHom (algebraMap (normRingOfIntegers M) (normRingOfIntegers L)) where
  map_nonunit x hx := by
    rw [isUnit_iff_exists_inv] at hx ⊢
    obtain ⟨y, hy⟩ := hx
    have hxy : (x : M) ≠ 0 := by
      intro hx0
      have hsub : (algebraMap (normRingOfIntegers M) (normRingOfIntegers L) x : L) * (y : L) = 1 :=
        congrArg Subtype.val hy
      rw [algebraMap_normRingOfIntegers_apply, hx0, map_zero, zero_mul] at hsub
      exact zero_ne_one hsub
    have hnorm1 : ‖(x : M)‖ = 1 := by
      apply le_antisymm (mem_normRingOfIntegers_iff.mp x.2)
      have hy1 : ‖(y : L)‖ ≤ 1 := mem_normRingOfIntegers_iff.mp y.2
      have hmul : algebraMap M L (x : M) * (y : L) = 1 := congrArg Subtype.val hy
      have h1 : ‖algebraMap M L (x : M)‖ * ‖(y : L)‖ = 1 := by
        rw [← norm_mul, hmul, norm_one]
      rw [norm_algebraMap'] at h1
      nlinarith [norm_pos_iff.mpr hxy]
    have hinv : ‖(x : M)⁻¹‖ ≤ 1 := by rw [norm_inv, hnorm1, inv_one]
    exact ⟨⟨(x : M)⁻¹, mem_normRingOfIntegers_iff.mpr hinv⟩, Subtype.ext (mul_inv_cancel₀ hxy)⟩

instance instIsFractionRingNormRingOfIntegers {M : Type*} [NontriviallyNormedField M]
    [IsUltrametricDist M] :
    IsFractionRing (normRingOfIntegers M) M := by
  refine IsFractionRing.of_field (normRingOfIntegers M) M fun z => ?_
  by_cases hz : ‖z‖ ≤ 1
  · exact ⟨⟨z, mem_normRingOfIntegers_iff.mpr hz⟩, 1, by simp⟩
  · have hz1 : 1 < ‖z‖ := lt_of_not_ge hz
    have hzinv : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hz1.le
    exact ⟨1, ⟨z⁻¹, mem_normRingOfIntegers_iff.mpr hzinv⟩, by simp⟩

/-- Equivalence between `normRingOfIntegers ℚ_[p]` and `ℤ_[p]`. -/
def normRingOfIntegersPadicEquiv (p : ℕ) [Fact p.Prime] :
    normRingOfIntegers ℚ_[p] ≃+* ℤ_[p] where
  toFun x := ⟨(x : ℚ_[p]), mem_normRingOfIntegers_iff.mp x.2⟩
  invFun z := ⟨(z : ℚ_[p]), mem_normRingOfIntegers_iff.mpr z.norm_le_one⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

lemma isDiscreteValuationRing_normRingOfIntegers_padic (p : ℕ) [Fact p.Prime] :
    IsDiscreteValuationRing (normRingOfIntegers ℚ_[p]) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (normRingOfIntegersPadicEquiv p).symm

lemma finite_residueField_normRingOfIntegers_padic (p : ℕ) [Fact p.Prime] :
    Finite (IsLocalRing.ResidueField (normRingOfIntegers ℚ_[p])) := by
  have e : IsLocalRing.ResidueField (normRingOfIntegers ℚ_[p]) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv (normRingOfIntegersPadicEquiv p)).trans
      PadicInt.residueField
  exact Finite.of_equiv (ZMod p) e.symm.toEquiv

lemma charP_residueField_normRingOfIntegers_padic (p : ℕ) [Fact p.Prime] :
    CharP (IsLocalRing.ResidueField (normRingOfIntegers ℚ_[p])) p := by
  have e : ZMod p ≃+* IsLocalRing.ResidueField (normRingOfIntegers ℚ_[p]) :=
    PadicInt.residueField.symm.trans
      (IsLocalRing.ResidueField.mapEquiv (normRingOfIntegersPadicEquiv p)).symm
  exact charP_of_injective_ringHom e.toRingHom.injective p

/-- Norm-induced multiplicative algebra norm for any normed field extension `L / M`. -/
def normedAlgebraToMulAlgebraNorm (M L : Type*) [NontriviallyNormedField M]
    [NontriviallyNormedField L] [NormedAlgebra M L] :
    MulAlgebraNorm M L where
  toFun x := ‖x‖
  map_zero' := norm_zero
  add_le' := norm_add_le
  neg' := norm_neg
  map_one' := norm_one
  map_mul' := norm_mul
  smul' r x := norm_smul r x
  eq_zero_of_map_eq_zero' _x hx := norm_eq_zero.mp hx

lemma normRingOfIntegers_isIntegralClosure {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] [FiniteDimensional M L] :
    IsIntegralClosure (normRingOfIntegers L) (normRingOfIntegers M) L where
  algebraMap_injective := Subtype.coe_injective
  isIntegral_iff {x} := by
    constructor
    · rintro ⟨q, hqm, hqe⟩
      have hx_le : ‖x‖ ≤ 1 := by
        let f : M[X] := q.map (algebraMap (normRingOfIntegers M) M)
        have hfm : f.Monic := hqm.map _
        have hfe : Polynomial.aeval x f = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_map]
          have hc : (algebraMap M L).comp (algebraMap (normRingOfIntegers M) M) =
              algebraMap (normRingOfIntegers M) L :=
            IsScalarTower.algebraMap_eq (normRingOfIntegers M) M L
          simpa only [hc, ← Polynomial.aeval_def] using hqe
        let fn := normedAlgebraToMulAlgebraNorm M L
        have hpm : IsPowMul fn.toAlgebraNorm := fun a n _ => by
          change ‖a ^ n‖ = ‖a‖ ^ n
          exact norm_pow a n
        have hna : IsNonarchimedean fn.toAlgebraNorm := fun a b =>
          IsUltrametricDist.norm_add_le_max a b
        have hroot : fn.toAlgebraNorm x ≤ spectralValue f :=
          norm_root_le_spectralValue hpm hna hfm hfe
        have hsp : spectralValue f ≤ 1 := (spectralValue_le_one_iff hfm).mpr fun n => by
          rw [Polynomial.coeff_map]
          exact mem_normRingOfIntegers_iff.mp (q.coeff n).2
        exact le_trans hroot hsp
      exact ⟨⟨x, mem_normRingOfIntegers_iff.mpr hx_le⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      have hx : ‖(a : L)‖ ≤ 1 := mem_normRingOfIntegers_iff.mp a.2
      have halg : IsIntegral M (a : L) := Algebra.IsIntegral.isIntegral (a : L)
      let f : M[X] := minpoly M (a : L)
      have hspec : spectralValue f ≤ 1 := by
        rw [NormedAlgebra.norm_eq_spectralNorm M] at hx
        exact hx
      have hcoeff : ∀ n, f.coeff n ∈ normRingOfIntegers M := fun n =>
        mem_normRingOfIntegers_iff.mpr ((spectralValue_le_one_iff (minpoly.monic halg)).mp hspec n)
      have hsub : (↑f.coeffs : Set M) ⊆ (normRingOfIntegers M).toSubring := by
        intro c hc
        obtain ⟨n, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
        exact hcoeff n
      let q : (normRingOfIntegers M)[X] := f.toSubring (normRingOfIntegers M).toSubring hsub
      refine ⟨q, (Polynomial.monic_toSubring _ _ _).mpr (minpoly.monic halg), ?_⟩
      rw [Polynomial.eval₂_eq_eval_map]
      have hmap : q.map (algebraMap (normRingOfIntegers M) L) =
          f.map (algebraMap M L) := by
        have hsub' : algebraMap (normRingOfIntegers M) L =
            (algebraMap M L).comp (Subring.subtype (normRingOfIntegers M).toSubring) := rfl
        rw [hsub', ← Polynomial.map_map, Polynomial.map_toSubring]
      rw [hmap, Polynomial.eval_map_algebraMap]
      exact minpoly.aeval M (a : L)

lemma integralClosure_isDedekindDomain_aux (A K L C : Type*) [CommRing A]
    [IsDedekindDomain A] [Field K] [Field L] [CommRing C] [IsDomain C]
    [Algebra A K] [Algebra K L] [Algebra A L] [Algebra A C] [Algebra C L]
    [IsScalarTower A K L] [IsScalarTower A C L] [IsFractionRing A K]
    [Algebra.IsSeparable K L] [FiniteDimensional K L] [IsIntegralClosure C A L] :
    IsDedekindDomain C :=
  IsIntegralClosure.isDedekindDomain A K L C

lemma integralClosure_finite_aux (A K L C : Type*) [CommRing A]
    [IsDedekindDomain A] [Field K] [Field L] [CommRing C] [IsDomain C]
    [Algebra A K] [Algebra K L] [Algebra A L] [Algebra A C] [Algebra C L]
    [IsScalarTower A K L] [IsScalarTower A C L] [IsFractionRing A K]
    [Algebra.IsSeparable K L] [FiniteDimensional K L] [IsIntegralClosure C A L] :
    Module.Finite A C :=
  IsIntegralClosure.finite A K L C

lemma isDedekindDomain_of_isDiscreteValuationRing_aux (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    IsDedekindDomain R :=
  inferInstance

lemma isDiscreteValuationRing_of_dedekind_not_field_aux (R : Type*) [CommRing R]
    [IsDedekindDomain R] [IsLocalRing R] (hnotF : ¬ IsField R) :
    IsDiscreteValuationRing R where
  not_a_field' := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq] at hnotF
    exact hnotF

lemma normRingOfIntegers_isDedekindDomain {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M] [CharZero M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] [FiniteDimensional M L]
    (hD : IsDedekindDomain (normRingOfIntegers M)) :
    IsDedekindDomain (normRingOfIntegers L) :=
  @integralClosure_isDedekindDomain_aux (normRingOfIntegers M) M L (normRingOfIntegers L)
    _ hD _ _ _ _ _ _ _ _ _ _ _ _ _ _ (normRingOfIntegers_isIntegralClosure)

lemma normRingOfIntegers_module_finite {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M] [CharZero M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] [FiniteDimensional M L]
    (hD : IsDedekindDomain (normRingOfIntegers M)) :
    Module.Finite (normRingOfIntegers M) (normRingOfIntegers L) :=
  @integralClosure_finite_aux (normRingOfIntegers M) M L (normRingOfIntegers L)
    _ hD _ _ _ _ _ _ _ _ _ _ _ _ _ _ (normRingOfIntegers_isIntegralClosure)

lemma normRingOfIntegers_not_isField {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] (hM : ¬ IsField (normRingOfIntegers M)) :
    ¬ IsField (normRingOfIntegers L) := by
  intro hL
  apply hM
  rw [IsLocalRing.isField_iff_maximalIdeal_eq] at hL ⊢
  ext x
  constructor
  · intro hx
    have hx' : algebraMap (normRingOfIntegers M) (normRingOfIntegers L) x ∈
        IsLocalRing.maximalIdeal (normRingOfIntegers L) := by
      rw [mem_maximalIdeal_normRingOfIntegers_iff (L := L), algebraMap_normRingOfIntegers_apply,
        norm_algebraMap']
      exact mem_maximalIdeal_normRingOfIntegers_iff.mp hx
    rw [hL, Ideal.mem_bot] at hx'
    exact (algebraMap_normRingOfIntegers_injective (M := M) (L := L)) (by simpa using hx')
  · intro hx
    rw [Ideal.mem_bot] at hx
    rw [hx]
    exact zero_mem _

lemma normRingOfIntegers_isDiscreteValuationRing {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M] [CharZero M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] [FiniteDimensional M L]
    (hDVR : IsDiscreteValuationRing (normRingOfIntegers M)) :
    IsDiscreteValuationRing (normRingOfIntegers L) := by
  have hDed_M : IsDedekindDomain (normRingOfIntegers M) :=
    @isDedekindDomain_of_isDiscreteValuationRing_aux (normRingOfIntegers M) _ _ hDVR
  have hD : IsDedekindDomain (normRingOfIntegers L) :=
    normRingOfIntegers_isDedekindDomain hDed_M
  have hnotF : ¬ IsField (normRingOfIntegers L) :=
    normRingOfIntegers_not_isField hDVR.not_isField
  exact @isDiscreteValuationRing_of_dedekind_not_field_aux (normRingOfIntegers L) _ hD
    inferInstance hnotF

lemma normRingOfIntegers_compactSpace {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [ProperSpace M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] [FiniteDimensional M L] :
    CompactSpace (normRingOfIntegers L) := by
  have hP : ProperSpace L := FiniteDimensional.proper M L
  have hC : IsCompact (Metric.closedBall (0 : L) 1) := hP.isCompact_closedBall 0 1
  have hset : (normRingOfIntegers L : Set L) = Metric.closedBall (0 : L) 1 := by
    ext x
    simp [SetLike.mem_coe, mem_normRingOfIntegers_iff, Metric.mem_closedBall, dist_zero_right]
  rw [← isCompact_univ_iff, Subtype.isCompact_iff, Set.image_univ, Subtype.range_coe_subtype]
  rw [show {x : L | x ∈ normRingOfIntegers L} = Metric.closedBall 0 1 from hset]
  exact hC

lemma normRingOfIntegers_finite_residueField {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [ProperSpace M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] [FiniteDimensional M L] :
    Finite (IsLocalRing.ResidueField (normRingOfIntegers L)) := by
  have hComp : CompactSpace (normRingOfIntegers L) :=
    normRingOfIntegers_compactSpace (M := M) (L := L)
  let π := IsLocalRing.residue (normRingOfIntegers L)
  have hOpenFiber : ∀ q : IsLocalRing.ResidueField (normRingOfIntegers L),
      IsOpen (π ⁻¹' {q}) := by
    intro q
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective q
    rw [isOpen_iff_mem_nhds]
    intro b hb
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hb
    have hball : Metric.ball b 1 ⊆ π ⁻¹' {π a} := by
      intro c hc
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hc
      have hsub : c - b ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) :=
        mem_maximalIdeal_normRingOfIntegers_iff.mpr hc
      have h0 : π (c - b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hsub
      rw [map_sub, sub_eq_zero] at h0
      simpa [Set.mem_preimage, Set.mem_singleton_iff, hb] using h0
    exact Filter.mem_of_superset (Metric.ball_mem_nhds b zero_lt_one) hball
  obtain ⟨s, hs⟩ := (isCompact_univ_iff.mpr hComp).elim_finite_subcover
    (fun q => ⇑π ⁻¹' {q}) hOpenFiber (fun x _ => Set.mem_iUnion.mpr ⟨π x, rfl⟩)
  have hsurj : (s : Set (IsLocalRing.ResidueField (normRingOfIntegers L))) = Set.univ := by
    ext q
    simp only [Finset.mem_coe, Set.mem_univ, iff_true]
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective q
    have ha := hs (Set.mem_univ a)
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop] at ha
    obtain ⟨q', hq', hqq⟩ := ha
    change π a ∈ s
    rw [hqq]
    exact hq'
  have hfin : Fintype (IsLocalRing.ResidueField (normRingOfIntegers L)) :=
    ⟨s, fun q => by rw [← Finset.mem_coe, hsurj]; exact Set.mem_univ q⟩
  exact @Finite.of_fintype _ hfin

lemma normRingOfIntegers_charP_residueField {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M]
    [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra M L]
    (q : ℕ) [hC : CharP (IsLocalRing.ResidueField (normRingOfIntegers M)) q] :
    CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) q := by
  let f : IsLocalRing.ResidueField (normRingOfIntegers M) →+*
      IsLocalRing.ResidueField (normRingOfIntegers L) :=
    IsLocalRing.ResidueField.map (algebraMap (normRingOfIntegers M) (normRingOfIntegers L))
  exact charP_of_injective_ringHom f.injective q

/-- For any finite extension `K / ℚ_[p]`, `normRingOfIntegers K` is a DVR with finite
residue field of characteristic `p`. -/
lemma localFieldData_of_padicExt (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] :
    IsDiscreteValuationRing (normRingOfIntegers K) ∧
      CompleteSpace K ∧
      ProperSpace K ∧
      Finite (IsLocalRing.ResidueField (normRingOfIntegers K)) ∧
      CharP (IsLocalRing.ResidueField (normRingOfIntegers K)) p := by
  exact
    ⟨normRingOfIntegers_isDiscreteValuationRing (M := ℚ_[p]) (L := K)
       (isDiscreteValuationRing_normRingOfIntegers_padic p),
     FiniteDimensional.complete ℚ_[p] K,
     FiniteDimensional.proper ℚ_[p] K,
     normRingOfIntegers_finite_residueField (M := ℚ_[p]) (L := K),
     @normRingOfIntegers_charP_residueField ℚ_[p] K _ _ _ _ _ p
       (charP_residueField_normRingOfIntegers_padic p)⟩

/-- Wrapper around `AlgebraicClosure K` equipped with the unique spectral norm extending `K`.
Using a distinct `def` avoids any typeclass collision with `PadicAlgCl p` when `K = ℚ_[p]`. -/
def NormedAlgCl (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] : Type _ :=
  AlgebraicClosure K

namespace NormedAlgCl

section Instances

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

instance instNontriviallyNormedField : NontriviallyNormedField (NormedAlgCl K) :=
  spectralNorm.nontriviallyNormedField K (AlgebraicClosure K)

instance instNormedAlgebra : NormedAlgebra K (NormedAlgCl K) :=
  spectralNorm.normedAlgebra K (AlgebraicClosure K)

instance instIsAlgClosed : IsAlgClosed (NormedAlgCl K) :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure K))

instance instIsAlgebraic : Algebra.IsAlgebraic K (NormedAlgCl K) :=
  inferInstanceAs (Algebra.IsAlgebraic K (AlgebraicClosure K))

instance instIsUltrametricDist : IsUltrametricDist (NormedAlgCl K) :=
  IsUltrametricDist.of_normedAlgebra K

instance instIsKrasner : IsKrasner K (NormedAlgCl K) :=
  IsKrasner.of_completeSpace K (NormedAlgCl K)

instance instNormedAlgebraIntermediateField (F : IntermediateField K (NormedAlgCl K)) :
    NormedAlgebra F (NormedAlgCl K) where
  norm_smul_le r x := by
    change ‖(r : NormedAlgCl K) * x‖ ≤ ‖r‖ * ‖x‖
    exact (norm_mul _ _).le

instance instIsUltrametricDistIntermediateField (F : IntermediateField K (NormedAlgCl K)) :
    IsUltrametricDist F where
  dist_triangle_max x y z :=
    IsUltrametricDist.dist_triangle_max (x : NormedAlgCl K) y z

instance instCompleteSpaceIntermediateField (F : IntermediateField K (NormedAlgCl K))
    [FiniteDimensional K F] :
    CompleteSpace F :=
  FiniteDimensional.complete K F

instance instIsKrasnerIntermediateField (F : IntermediateField K (NormedAlgCl K))
    [FiniteDimensional K F] :
    IsKrasner F (NormedAlgCl K) :=
  IsKrasner.of_completeSpace F (NormedAlgCl K)

end Instances

end NormedAlgCl


/-- Wrapper around `AlgebraicClosure K` for finite extensions `K / ℚ_[p]`, carrying spectral
norm and Krasner instances without requiring `[CompleteSpace K]` in signatures. -/
def PadicAlgClExt (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] : Type _ :=
  AlgebraicClosure K

namespace PadicAlgClExt

section Instances

variable (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
  [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

instance instNontriviallyNormedField : NontriviallyNormedField (PadicAlgClExt p K) :=
  let _ : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  spectralNorm.nontriviallyNormedField K (AlgebraicClosure K)

instance instNormedAlgebra : NormedAlgebra K (PadicAlgClExt p K) :=
  let _ : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  spectralNorm.normedAlgebra K (AlgebraicClosure K)

instance instIsAlgClosed : IsAlgClosed (PadicAlgClExt p K) :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure K))

instance instIsAlgebraic : Algebra.IsAlgebraic K (PadicAlgClExt p K) :=
  inferInstanceAs (Algebra.IsAlgebraic K (AlgebraicClosure K))

instance instIsUltrametricDist : IsUltrametricDist (PadicAlgClExt p K) :=
  IsUltrametricDist.of_normedAlgebra K

instance instNormedAlgebraIntermediateField (F : IntermediateField K (PadicAlgClExt p K)) :
    NormedAlgebra F (PadicAlgClExt p K) where
  norm_smul_le r x := by
    change ‖(r : PadicAlgClExt p K) * x‖ ≤ ‖r‖ * ‖x‖
    exact (norm_mul _ _).le

instance instIsUltrametricDistIntermediateField (F : IntermediateField K (PadicAlgClExt p K)) :
    IsUltrametricDist F where
  dist_triangle_max x y z :=
    IsUltrametricDist.dist_triangle_max (x : PadicAlgClExt p K) y z

end Instances

set_option backward.isDefEq.respectTransparency false in
/-- Canonical identification `Gal(K̄/K) ≃* (PadicAlgClExt p K ≃ₐ[K] PadicAlgClExt p K)`. -/
def absGalEquiv (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    Field.absoluteGaloisGroup K ≃* (PadicAlgClExt p K ≃ₐ[K] PadicAlgClExt p K) where
  toFun σ := { toRingEquiv := σ.toRingEquiv, commutes' := σ.commutes }
  invFun τ := { toRingEquiv := τ.toRingEquiv, commutes' := τ.commutes }
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Restriction of `Field.absoluteGaloisGroup K` to a normal intermediate field
`L : IntermediateField K (PadicAlgClExt p K)`. -/
def absGalRestrictHom (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (PadicAlgClExt p K)) [Normal K L] :
    Field.absoluteGaloisGroup K →* (L ≃ₐ[K] L) :=
  (AlgEquiv.restrictNormalHom L).comp (absGalEquiv p K).toMonoidHom

end PadicAlgClExt

end LocalIntegers

section ElladicAction

/-- Geometric base change `C ×_K Spec K̄` of a smooth curve `C` over `K`. -/
def geomBaseChange {K : Type u} [Field K] (C : SmoothCurve K) : Scheme.{u} :=
  Limits.pullback C.str
    (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))

/-- Multiplication by `c : ℤ_[ℓ]` as a continuous endomorphism of `ℤ_[ℓ]`. -/
def mulPadicIntCont {ℓ : ℕ} [Fact ℓ.Prime] (c : ℤ_[ℓ]) :
    ContinuousMap ℤ_[ℓ] ℤ_[ℓ] where
  toFun a := c * a
  continuous_toFun := continuous_const.mul continuous_id

/-- Multiplication by `c : ℤ_[ℓ]` on the presheaf `continuousMapPresheafAb (ℤ_[ℓ])`. -/
def mulEllAdicPresheaf (ℓ : ℕ) [Fact ℓ.Prime] (c : ℤ_[ℓ]) :
    continuousMapPresheafAb.{0} (ℤ_[ℓ]) ⟶ continuousMapPresheafAb.{0} (ℤ_[ℓ]) where
  app U := AddCommGrpCat.ofHom
    { toFun := fun f => (mulPadicIntCont c).comp f
      map_zero' := ContinuousMap.ext fun x => by simp [mulPadicIntCont]
      map_add' := fun f g => ContinuousMap.ext fun x => by simp [mulPadicIntCont, mul_add] }
  naturality _ _ _ :=
    AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => ContinuousMap.ext fun _ => rfl)

lemma mulEllAdicPresheaf_one {ℓ : ℕ} [Fact ℓ.Prime] :
    mulEllAdicPresheaf ℓ 1 = 𝟙 _ :=
  NatTrans.ext <| funext fun _ =>
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ =>
      ContinuousMap.ext fun _ => by
        dsimp [mulEllAdicPresheaf, mulPadicIntCont]
        exact one_mul _

lemma mulEllAdicPresheaf_zero {ℓ : ℕ} [Fact ℓ.Prime] :
    mulEllAdicPresheaf ℓ 0 = 0 :=
  NatTrans.ext <| funext fun _ =>
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ =>
      ContinuousMap.ext fun _ => by
        dsimp [mulEllAdicPresheaf, mulPadicIntCont]
        exact zero_mul _

lemma mulEllAdicPresheaf_add {ℓ : ℕ} [Fact ℓ.Prime] (a b : ℤ_[ℓ]) :
    mulEllAdicPresheaf ℓ (a + b) = mulEllAdicPresheaf ℓ a + mulEllAdicPresheaf ℓ b :=
  NatTrans.ext <| funext fun _ =>
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ =>
      ContinuousMap.ext fun _ => by
        dsimp [mulEllAdicPresheaf, mulPadicIntCont]
        exact add_mul _ _ _

lemma mulEllAdicPresheaf_mul {ℓ : ℕ} [Fact ℓ.Prime] (a b : ℤ_[ℓ]) :
    mulEllAdicPresheaf ℓ (a * b) = mulEllAdicPresheaf ℓ b ≫ mulEllAdicPresheaf ℓ a :=
  NatTrans.ext <| funext fun _ =>
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ =>
      ContinuousMap.ext fun _ => by
        dsimp [mulEllAdicPresheaf, mulPadicIntCont]
        exact mul_assoc _ _ _

/-- Induced endomorphism of `X.ellAdicSheaf ℓ` given by scalar multiplication by `c : ℤ_[ℓ]`. -/
def ellAdicSheafSMul (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (c : ℤ_[ℓ]) :
    X.ellAdicSheaf ℓ ⟶ X.ellAdicSheaf ℓ :=
  ((Scheme.ProEt.forget X ⋙ Over.forget _).sheafPushforwardContinuous _ _
    Scheme.proetaleTopology).map ⟨mulEllAdicPresheaf ℓ c⟩

/-- Induced endomorphism of the universe-lifted sheaf defining `X.EllAdicCohomology ℓ n`. -/
def ellAdicCohomologySheafSMul (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (c : ℤ_[ℓ]) :
    (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ) ⟶
      (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ) :=
  (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).map
    (ellAdicSheafSMul X ℓ c)

set_option backward.isDefEq.respectTransparency false in
/-- `ℤ_[ℓ]`-module structure on `X.EllAdicCohomology ℓ n`. -/
instance instModulePadicIntEllAdicCohomology (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Module ℤ_[ℓ] (X.EllAdicCohomology ℓ n) where
  smul c x := Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ c) n x
  one_smul x := by
    have h1 : ellAdicCohomologySheafSMul X ℓ 1 = 𝟙 _ := by
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      rintro ⟨f⟩
      dsimp [ellAdicCohomologySheafSMul, ellAdicSheafSMul, mulEllAdicPresheaf, mulPadicIntCont]
      exact congrArg ULift.up (ContinuousMap.ext fun y => one_mul _)
    change Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ 1) n x = x
    rw [h1]
    exact Sheaf.H.map_id_apply x
  mul_smul a b x := by
    have hm : ellAdicCohomologySheafSMul X ℓ (a * b) =
        ellAdicCohomologySheafSMul X ℓ b ≫ ellAdicCohomologySheafSMul X ℓ a := by
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      rintro ⟨f⟩
      dsimp [ellAdicCohomologySheafSMul, ellAdicSheafSMul, mulEllAdicPresheaf, mulPadicIntCont]
      exact congrArg ULift.up (ContinuousMap.ext fun y => mul_assoc _ _ _)
    change x.comp (Abelian.Ext.mk₀ (ellAdicCohomologySheafSMul X ℓ (a * b))) (add_zero n) =
      (x.comp (Abelian.Ext.mk₀ (ellAdicCohomologySheafSMul X ℓ b)) (add_zero n)).comp
        (Abelian.Ext.mk₀ (ellAdicCohomologySheafSMul X ℓ a)) (add_zero n)
    rw [hm, ← Abelian.Ext.mk₀_comp_mk₀,
      Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by lia)]
  smul_zero c := (Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ c) n).map_zero
  smul_add c x y := (Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ c) n).map_add x y
  add_smul a b x := by
    have ha : ellAdicCohomologySheafSMul X ℓ (a + b) =
        ellAdicCohomologySheafSMul X ℓ a + ellAdicCohomologySheafSMul X ℓ b := by
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      rintro ⟨f⟩
      dsimp [ellAdicCohomologySheafSMul, ellAdicSheafSMul, mulEllAdicPresheaf, mulPadicIntCont]
      exact congrArg ULift.up (ContinuousMap.ext fun y => add_mul _ _ _)
    change Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ (a + b)) n x =
      Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ a) n x +
        Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ b) n x
    rw [ha]
    exact Sheaf.H.map_add_apply (ellAdicCohomologySheafSMul X ℓ a)
      (ellAdicCohomologySheafSMul X ℓ b) x
  zero_smul x := by
    have hz : ellAdicCohomologySheafSMul X ℓ 0 = 0 := by
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      rintro ⟨f⟩
      dsimp [ellAdicCohomologySheafSMul, ellAdicSheafSMul, mulEllAdicPresheaf, mulPadicIntCont]
      exact congrArg ULift.up (ContinuousMap.ext fun y => zero_mul _)
    change Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ 0) n x = 0
    have hzz : ellAdicCohomologySheafSMul X ℓ 0 + ellAdicCohomologySheafSMul X ℓ 0 =
        ellAdicCohomologySheafSMul X ℓ 0 := by rw [hz, zero_add]
    have h0 := Sheaf.H.map_add_apply (ellAdicCohomologySheafSMul X ℓ 0)
      (ellAdicCohomologySheafSMul X ℓ 0) x
    rw [hzz] at h0
    exact add_left_cancel (a := Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ 0) n x)
      (by simpa [add_zero] using h0.symm)

/-- The first `ℓ`-adic étale cohomology `H¹_ét(C_{K̄}, ℚ_ℓ) = ℚ_ℓ ⊗_{ℤ_ℓ} H¹(C_{K̄}, ℤ_ℓ)`. -/
def elladicH1 {K : Type u} [Field K] (C : SmoothCurve K) (ℓ : ℕ) [Fact ℓ.Prime] :
    Type (u + 1) :=
  ℚ_[ℓ] ⊗[ℤ_[ℓ]] ((geomBaseChange C).EllAdicCohomology ℓ 1)

instance instAddCommGroupElladicH1 {K : Type u} [Field K] (C : SmoothCurve K)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    AddCommGroup (elladicH1 C ℓ) :=
  inferInstanceAs (AddCommGroup (ℚ_[ℓ] ⊗[ℤ_[ℓ]] ((geomBaseChange C).EllAdicCohomology ℓ 1)))

instance instModulePadicElladicH1 {K : Type u} [Field K] (C : SmoothCurve K)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    Module ℚ_[ℓ] (elladicH1 C ℓ) :=
  inferInstanceAs (Module ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] ((geomBaseChange C).EllAdicCohomology ℓ 1)))

section ProEtPullback

set_option backward.isDefEq.respectTransparency.types false in
/-- Post-composition functor `X.ProEt ⥤ Y.ProEt` along an isomorphism `f : X ⟶ Y`. -/
def proEtMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] : X.ProEt ⥤ Y.ProEt where
  obj U := @Scheme.ProEt.mk Y U.left (U.hom ≫ f) inferInstance
  map {U V} g := MorphismProperty.Over.homMk g.left
    (by change g.left ≫ (V.hom ≫ f) = U.hom ≫ f
        rw [← Category.assoc, MorphismProperty.Over.w g])
  map_id _ := MorphismProperty.Over.Hom.ext rfl
  map_comp _ _ := MorphismProperty.Over.Hom.ext rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
lemma proEtMap_obj_left {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] (U : X.ProEt) :
    ((proEtMap f).obj U).left = U.left :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
lemma proEtMap_map_left {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] {U V : X.ProEt} (g : U ⟶ V) :
    ((proEtMap f).map g).left = g.left :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Equivalence `X.ProEt ≌ Y.ProEt` induced by an isomorphism `h : X ≅ Y`. -/
def proEtEquiv {X Y : Scheme.{u}} (h : X ≅ Y) : X.ProEt ≌ Y.ProEt where
  functor := proEtMap h.hom
  inverse := proEtMap h.inv
  unitIso := NatIso.ofComponents (fun U => MorphismProperty.Over.isoMk (Iso.refl _)
    (by change 𝟙 U.left ≫ ((U.hom ≫ h.hom) ≫ h.inv) = U.hom; simp))
    (fun _ => MorphismProperty.Over.Hom.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp))
  counitIso := NatIso.ofComponents (fun V => MorphismProperty.Over.isoMk (Iso.refl _)
    (by change 𝟙 V.left ≫ V.hom = (V.hom ≫ h.inv) ≫ h.hom; simp))
    (fun _ => MorphismProperty.Over.Hom.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp))
  functor_unitIso_comp _ :=
    MorphismProperty.Over.Hom.ext (by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; simp)

set_option backward.isDefEq.respectTransparency.types false in
lemma proEtMap_preserves_precoverage {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    {U : X.ProEt} {R : Presieve U} (hR : R ∈ Scheme.ProEt.precoverage X U) :
    R.map (proEtMap f) ∈ Scheme.ProEt.precoverage Y ((proEtMap f).obj U) := by
  change (R.map (proEtMap f)).map (Scheme.ProEt.forget Y ⋙ Over.forget Y) ∈
    Scheme.proetalePrecoverage _
  have heq : (R.map (proEtMap f)).map (Scheme.ProEt.forget Y ⋙ Over.forget Y) =
      R.map (Scheme.ProEt.forget X ⋙ Over.forget X) := by
    funext Z g
    apply propext
    constructor
    · rintro ⟨⟨hq⟩⟩
      exact Presieve.map_map hq
    · rintro ⟨hq⟩
      exact Presieve.map_map (Presieve.map_map hq)
  rw [heq]
  exact hR

set_option backward.isDefEq.respectTransparency.types false in
lemma proEtEquiv_functor_coverPreserving {X Y : Scheme.{u}} (h : X ≅ Y) :
    CoverPreserving (Scheme.ProEt.topology X) (Scheme.ProEt.topology Y) (proEtEquiv h).functor where
  cover_preserve {U S} hS := by
    let e := proEtEquiv h
    have hpush_id : ∀ {A : X.ProEt} (T : Sieve A) {B : Y.ProEt} (g : B ⟶ e.functor.obj A),
        T.functorPushforward e.functor g ↔
          T (e.inverse.map g ≫ e.unitIso.inv.app A : e.inverse.obj B ⟶ A) := by
      intro A T B g
      constructor
      · rintro ⟨W, p, u, hp, rfl⟩
        have hnat := e.unitIso.inv.naturality p
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
        have hinv : (e.inverse.map u ≫ e.inverse.map (e.functor.map p) ≫ e.unitIso.inv.app A :
              e.inverse.obj B ⟶ A) =
            ((e.inverse.map u ≫ e.unitIso.inv.app W : e.inverse.obj B ⟶ W) ≫ p) := by
          rw [hnat, ← Category.assoc]
        rw [Functor.map_comp, Category.assoc, hinv]
        exact T.downward_closed hp _
      · intro hg
        refine ⟨e.inverse.obj B, (e.inverse.map g ≫ e.unitIso.inv.app A : e.inverse.obj B ⟶ A),
          e.counitIso.inv.app B, hg, ?_⟩
        have hc := e.counitIso.inv.naturality g
        have htri := e.counitInv_functor_comp A
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
          Equivalence.counitInv, Equivalence.unitInv] at hc htri
        rw [Functor.map_comp, ← Category.assoc, ← hc, Category.assoc, htri, Category.comp_id]
    induction hS with
    | of A R hR =>
      rw [← Sieve.generate_map_eq_functorPushforward]
      exact Precoverage.generate_mem_toGrothendieck (proEtMap_preserves_precoverage h.hom hR)
    | top =>
      rw [Sieve.functorPushforward_top]
      exact GrothendieckTopology.top_mem _ _
    | pullback A T hT B f ih =>
      have hpb : (T.pullback f).functorPushforward e.functor =
          (T.functorPushforward e.functor).pullback (e.functor.map f) := by
        ext W g
        simp only [hpush_id, Sieve.pullback_apply]
        simp [Functor.map_comp, Category.assoc]
      rw [hpb]
      exact GrothendieckTopology.pullback_stable _ _ ih
    | transitive A R T hR hT ihR ihT =>
      refine GrothendieckTopology.transitive _ ihR _ ?_
      intro B g hg
      obtain ⟨W, p, u, hp, rfl⟩ := hg
      have hpb : (T.pullback p).functorPushforward e.functor =
          (T.functorPushforward e.functor).pullback (e.functor.map p) := by
        ext Z q
        simp only [hpush_id, Sieve.pullback_apply]
        simp [Functor.map_comp, Category.assoc]
      have hstep : (T.functorPushforward e.functor).pullback (e.functor.map p) ∈
          Scheme.ProEt.topology Y (e.functor.obj W) := hpb ▸ ihT hp
      rw [Sieve.pullback_comp]
      exact GrothendieckTopology.pullback_stable _ u hstep

set_option backward.isDefEq.respectTransparency.types false in
instance instFullProEtMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (proEtMap f).Full :=
  (proEtEquiv (asIso f)).fullyFaithfulFunctor.full

set_option backward.isDefEq.respectTransparency.types false in
instance instFaithfulProEtMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (proEtMap f).Faithful :=
  (proEtEquiv (asIso f)).fullyFaithfulFunctor.faithful

set_option backward.isDefEq.respectTransparency.types false in
instance instIsContinuousProEtMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (proEtMap f).IsContinuous (Scheme.ProEt.topology X) (Scheme.ProEt.topology Y) :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfDownwardsClosed (Scheme.ProEt.topology Y) (proEtMap f)
      (fun {_ d} _ => ⟨(proEtEquiv (asIso f)).inverse.obj d,
        (proEtEquiv (asIso f)).counitIso.app d⟩))
    (proEtEquiv_functor_coverPreserving (asIso f))

set_option backward.isDefEq.respectTransparency.types false in
instance instIsContinuousProEtMapComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIso f] [IsIso g] :
    (proEtMap f ⋙ proEtMap g).IsContinuous (Scheme.ProEt.topology X) (Scheme.ProEt.topology Z) :=
  Functor.isContinuous_comp (proEtMap f) (proEtMap g)
    (Scheme.ProEt.topology X) (Scheme.ProEt.topology Y) (Scheme.ProEt.topology Z)

set_option backward.isDefEq.respectTransparency.types false in
/-- Canonical isomorphism `proEtMap h.inv ⋙ proEtMap h.hom ≅ 𝟭 Y.ProEt` for `h : X ≅ Y`. -/
def proEtMapInvCompIso {X Y : Scheme.{u}} (h : X ≅ Y) :
    proEtMap h.inv ⋙ proEtMap h.hom ≅ 𝟭 Y.ProEt :=
  NatIso.ofComponents
    (fun U => MorphismProperty.Over.isoMk (Iso.refl U.left)
      (by change 𝟙 U.left ≫ U.hom = (U.hom ≫ h.inv) ≫ h.hom; simp))
    (fun _ => MorphismProperty.Over.Hom.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp))

set_option backward.isDefEq.respectTransparency.types false in
lemma proEtMapInvCompIso_hom_app_left {X Y : Scheme.{u}} (h : X ≅ Y) (U : Y.ProEt) :
    ((proEtMapInvCompIso h).hom.app U).left = 𝟙 U.left :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma proEtMapInvCompIso_inv_app_left {X Y : Scheme.{u}} (h : X ≅ Y) (U : Y.ProEt) :
    ((proEtMapInvCompIso h).inv.app U).left = 𝟙 U.left :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Canonical isomorphism `proEtMap (𝟙 X) ≅ 𝟭 X.ProEt`. -/
def proEtMapIdIso (X : Scheme.{u}) :
    proEtMap (𝟙 X) ≅ 𝟭 X.ProEt :=
  NatIso.ofComponents
    (fun U => MorphismProperty.Over.isoMk (Iso.refl U.left)
      (by change 𝟙 U.left ≫ U.hom = U.hom ≫ 𝟙 X; simp))
    (fun _ => MorphismProperty.Over.Hom.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp))

set_option backward.isDefEq.respectTransparency.types false in
lemma proEtMapIdIso_hom_app_left (X : Scheme.{u}) (U : X.ProEt) :
    ((proEtMapIdIso X).hom.app U).left = 𝟙 U.left :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma proEtMapIdIso_inv_app_left (X : Scheme.{u}) (U : X.ProEt) :
    ((proEtMapIdIso X).inv.app U).left = 𝟙 U.left :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Canonical isomorphism `proEtMap f ⋙ proEtMap g ≅ proEtMap (f ≫ g)`. -/
def proEtMapCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso f] [IsIso g] :
    proEtMap f ⋙ proEtMap g ≅ proEtMap (f ≫ g) :=
  NatIso.ofComponents
    (fun U => MorphismProperty.Over.isoMk (Iso.refl U.left)
      (by change 𝟙 U.left ≫ U.hom ≫ (f ≫ g) = (U.hom ≫ f) ≫ g; simp [Category.assoc]))
    (fun _ => MorphismProperty.Over.Hom.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp))

set_option backward.isDefEq.respectTransparency.types false in
lemma proEtMapCompIso_hom_app_left {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIso f] [IsIso g] (U : X.ProEt) :
    ((proEtMapCompIso f g).hom.app U).left = 𝟙 U.left :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma proEtMapCompIso_inv_app_left {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIso f] [IsIso g] (U : X.ProEt) :
    ((proEtMapCompIso f g).inv.app U).left = 𝟙 U.left :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Equivalence of sheaf categories `Sheaf (Scheme.ProEt.topology Y) Ab ≌ Sheaf (Scheme.ProEt.topology X) Ab`
induced by a scheme isomorphism `h : X ≅ Y`. -/
def proEtSheafEquiv {X Y : Scheme.{u}} (h : X ≅ Y) :
    Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1} ≌ Sheaf (Scheme.ProEt.topology X) Ab.{u + 1} where
  functor := (proEtMap h.hom).sheafPushforwardContinuous Ab.{u + 1}
    (Scheme.ProEt.topology X) (Scheme.ProEt.topology Y)
  inverse := (proEtMap h.inv).sheafPushforwardContinuous Ab.{u + 1}
    (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X)
  unitIso :=
    (Functor.sheafPushforwardContinuousId' (eF'' := proEtMapInvCompIso h)
      Ab.{u + 1} (Scheme.ProEt.topology Y)).symm ≪≫
      (Functor.sheafPushforwardContinuousComp _ _ _ _ _ _).symm
  counitIso :=
    (Functor.sheafPushforwardContinuousComp _ _ _ _ _ _) ≪≫
      Functor.sheafPushforwardContinuousId' (eF'' := proEtMapInvCompIso h.symm)
        Ab.{u + 1} (Scheme.ProEt.topology X)
  functor_unitIso_comp F := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    have hmor : (proEtMap h.hom).map ((proEtMapInvCompIso h.symm).inv.app U.unop) ≫
        (proEtMapInvCompIso h).hom.app ((proEtMap h.hom).obj U.unop) =
        𝟙 ((proEtMap h.hom).obj U.unop) :=
      MorphismProperty.Over.Hom.ext (by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; simp)
    change F.obj.map ((proEtMapInvCompIso h).hom.app ((proEtMap h.hom).obj U.unop)).op ≫
        F.obj.map ((proEtMap h.hom).map ((proEtMapInvCompIso h.symm).inv.app U.unop)).op =
      𝟙 (F.obj.obj (op ((proEtMap h.hom).obj U.unop)))
    rw [← Functor.map_comp, ← op_comp, hmor]
    exact F.obj.map_id _

instance instAdditiveProEtSheafEquiv {X Y : Scheme.{u}} (h : X ≅ Y) :
    (proEtSheafEquiv h).functor.Additive where
  map_add := by intros; ext1; rfl

instance instIsEquivalenceProEtSheafEquiv {X Y : Scheme.{u}} (h : X ≅ Y) :
    (proEtSheafEquiv h).functor.IsEquivalence :=
  (proEtSheafEquiv h).isEquivalence_functor

instance instPreservesFiniteLimitsProEtSheafEquiv {X Y : Scheme.{u}} (h : X ≅ Y) :
    PreservesFiniteLimits (proEtSheafEquiv h).functor :=
  inferInstance

instance instPreservesFiniteColimitsProEtSheafEquiv {X Y : Scheme.{u}} (h : X ≅ Y) :
    PreservesFiniteColimits (proEtSheafEquiv h).functor :=
  inferInstance

set_option backward.isDefEq.respectTransparency.types false in
/-- The terminal object `Scheme.ProEt.mk (𝟙 X)` of `X.ProEt`. -/
def proEtTerminal (X : Scheme.{u}) : X.ProEt :=
  @Scheme.ProEt.mk X X (𝟙 X) inferInstance

set_option backward.isDefEq.respectTransparency.types false in
def isTerminal_proEtTerminal (X : Scheme.{u}) : IsTerminal (proEtTerminal X) :=
  IsTerminal.ofUniqueHom
    (fun U => MorphismProperty.Over.homMk U.hom
      (by change U.hom ≫ 𝟙 X = U.hom; simp))
    (fun U m => MorphismProperty.Over.Hom.ext (by
      have hw := MorphismProperty.Over.w m
      erw [Category.comp_id] at hw
      exact hw))

set_option backward.isDefEq.respectTransparency false in
/-- Canonical morphism `constZ_X ⟶ Φ_k (constZ_Y)` on `X.ProEt`, built via `constantSheafAdj`. -/
def constSheafPullbackHom {X Y : Scheme.{u}} (k : X ≅ Y) :
    (constantSheaf (Scheme.ProEt.topology X) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ)) ⟶
      (proEtSheafEquiv k).functor.obj
        ((constantSheaf (Scheme.ProEt.topology Y) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))) :=
  let hTX := isTerminal_proEtTerminal X
  let hTY := isTerminal_proEtTerminal Y
  let adjX := constantSheafAdj (Scheme.ProEt.topology X) Ab.{u + 1} hTX
  let adjY := constantSheafAdj (Scheme.ProEt.topology Y) Ab.{u + 1} hTY
  let constZ_Y := (constantSheaf (Scheme.ProEt.topology Y) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  (adjX.homEquiv (AddCommGrpCat.of (ULift ℤ)) ((proEtSheafEquiv k).functor.obj constZ_Y)).symm
    (adjY.unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
      constZ_Y.obj.map (hTY.from ((proEtMap k.hom).obj (proEtTerminal X))).op)

lemma constSheafPullbackHom_unit_comp {X Y : Scheme.{u}} (k : X ≅ Y) :
    let hTX := isTerminal_proEtTerminal X
    let hTY := isTerminal_proEtTerminal Y
    let adjX := constantSheafAdj (Scheme.ProEt.topology X) Ab.{u + 1} hTX
    let adjY := constantSheafAdj (Scheme.ProEt.topology Y) Ab.{u + 1} hTY
    let constZ_Y := (constantSheaf (Scheme.ProEt.topology Y) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
    adjX.unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
        (constSheafPullbackHom k).hom.app (op (proEtTerminal X)) =
      adjY.unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
        constZ_Y.obj.map (hTY.from ((proEtMap k.hom).obj (proEtTerminal X))).op := by
  let hTX := isTerminal_proEtTerminal X
  let adjX := constantSheafAdj (Scheme.ProEt.topology X) Ab.{u + 1} hTX
  exact (adjX.homEquiv _ _).right_inv _

set_option backward.isDefEq.respectTransparency false in
lemma constSheafPullbackHom_hom_inv {X Y : Scheme.{u}} (k : X ≅ Y) :
    constSheafPullbackHom k ≫
        (proEtSheafEquiv k).functor.map (constSheafPullbackHom k.symm) ≫
        (proEtSheafEquiv k).counitIso.hom.app
          ((constantSheaf (Scheme.ProEt.topology X) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))) =
      𝟙 _ := by
  let JX := Scheme.ProEt.topology X
  let JY := Scheme.ProEt.topology Y
  let constZ_X := (constantSheaf JX Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  let constZ_Y := (constantSheaf JY Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  let hTX := isTerminal_proEtTerminal X
  let hTY := isTerminal_proEtTerminal Y
  let adjX := constantSheafAdj JX Ab.{u + 1} hTX
  apply (adjX.homEquiv (AddCommGrpCat.of (ULift ℤ)) constZ_X).injective
  simp only [Adjunction.homEquiv_unit]
  have hcounit : ((proEtSheafEquiv k).counitIso.hom.app constZ_X).hom.app (op (proEtTerminal X)) =
      constZ_X.obj.map ((proEtMapInvCompIso k.symm).inv.app (proEtTerminal X)).op := by
    ext x
    rfl
  change adjX.unit.app _ ≫ (constSheafPullbackHom k).hom.app (op (proEtTerminal X)) ≫
      (constSheafPullbackHom k.symm).hom.app (op ((proEtMap k.hom).obj (proEtTerminal X))) ≫
      ((proEtSheafEquiv k).counitIso.hom.app constZ_X).hom.app (op (proEtTerminal X)) =
    adjX.unit.app _ ≫ 𝟙 _
  rw [Category.comp_id, ← Category.assoc, constSheafPullbackHom_unit_comp k, Category.assoc]
  have hnat := (constSheafPullbackHom k.symm).hom.naturality
    (hTY.from ((proEtMap k.hom).obj (proEtTerminal X))).op
  change constZ_Y.obj.map (hTY.from ((proEtMap k.hom).obj (proEtTerminal X))).op ≫
      (constSheafPullbackHom k.symm).hom.app (op ((proEtMap k.hom).obj (proEtTerminal X))) =
    (constSheafPullbackHom k.symm).hom.app (op (proEtTerminal Y)) ≫
      constZ_X.obj.map ((proEtMap k.inv).map
        (hTY.from ((proEtMap k.hom).obj (proEtTerminal X)))).op at hnat
  rw [← Category.assoc (constZ_Y.obj.map _), hnat]
  simp only [← Category.assoc]
  erw [constSheafPullbackHom_unit_comp k.symm]
  simp only [Category.assoc]
  erw [hcounit]
  erw [← Functor.map_comp, ← Functor.map_comp, ← op_comp]
  have hfin : adjX.unit.app (AddCommGrpCat.of (ULift ℤ)) ≫ constZ_X.obj.map
      (((proEtMapInvCompIso k.symm).inv.app (proEtTerminal X) ≫
        (proEtMap k.inv).map (hTY.from ((proEtMap k.hom).obj (proEtTerminal X)))) ≫
        hTX.from ((proEtMap k.symm.hom).obj (proEtTerminal Y))).op =
      adjX.unit.app (AddCommGrpCat.of (ULift ℤ)) := by
    rw [hTX.hom_ext (((proEtMapInvCompIso k.symm).inv.app (proEtTerminal X) ≫
        (proEtMap k.inv).map (hTY.from ((proEtMap k.hom).obj (proEtTerminal X)))) ≫
        hTX.from ((proEtMap k.symm.hom).obj (proEtTerminal Y))) (𝟙 (proEtTerminal X))]
    erw [show constZ_X.obj.map (𝟙 (proEtTerminal X)).op = 𝟙 _ from constZ_X.obj.map_id _,
      Category.comp_id]
  exact hfin

set_option backward.isDefEq.respectTransparency false in
/-- The canonical isomorphism `constZ_X ≅ Φ_h (constZ_Y)` on `X.ProEt`, built via `constantSheafAdj`. -/
def constSheafPullbackIso {X Y : Scheme.{u}} (h : X ≅ Y) :
    (constantSheaf (Scheme.ProEt.topology X) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ)) ≅
      (proEtSheafEquiv h).functor.obj
        ((constantSheaf (Scheme.ProEt.topology Y) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))) :=
  let JX := Scheme.ProEt.topology X
  let JY := Scheme.ProEt.topology Y
  let constZ_X := (constantSheaf JX Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  let constZ_Y := (constantSheaf JY Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  { hom := constSheafPullbackHom h
    inv := (proEtSheafEquiv h).functor.map (constSheafPullbackHom h.symm) ≫
      (proEtSheafEquiv h).counitIso.hom.app constZ_X
    hom_inv_id := constSheafPullbackHom_hom_inv h
    inv_hom_id := by
      let e := proEtSheafEquiv h
      let homInv : constZ_Y ⟶ e.inverse.obj constZ_X := constSheafPullbackHom h.symm
      apply e.fullyFaithfulInverse.map_injective
      rw [CategoryTheory.Functor.map_id]
      have hc : e.unitIso.inv.app constZ_Y =
          (proEtSheafEquiv h.symm).counitIso.hom.app constZ_Y := by
        apply Sheaf.hom_ext
        apply NatTrans.ext
        funext U
        change constZ_Y.obj.map ((proEtMapInvCompIso h).inv.app U.unop).op =
          constZ_Y.obj.map ((proEtMapInvCompIso h.symm.symm).inv.app U.unop).op
        have heq : (proEtMapInvCompIso h).inv.app U.unop =
            (proEtMapInvCompIso h.symm.symm).inv.app U.unop :=
          MorphismProperty.Over.Hom.ext (by simp)
        rw [heq]
      have hconj : e.unitIso.hom.app constZ_Y ≫
          e.inverse.map ((e.functor.map homInv ≫
            e.counitIso.hom.app constZ_X) ≫ constSheafPullbackHom h) ≫
          e.unitIso.inv.app constZ_Y = 𝟙 constZ_Y := by
        calc
          e.unitIso.hom.app constZ_Y ≫
              e.inverse.map ((e.functor.map homInv ≫
                e.counitIso.hom.app constZ_X) ≫ constSheafPullbackHom h) ≫
              e.unitIso.inv.app constZ_Y
            = ((e.unitIso.hom.app constZ_Y ≫
                e.inverse.map (e.functor.map homInv)) ≫
                e.inverse.map (e.counitIso.hom.app constZ_X)) ≫
                e.inverse.map (constSheafPullbackHom h) ≫ e.unitIso.inv.app constZ_Y := by
                  simp only [Functor.map_comp, Category.assoc]
          _ = (homInv ≫ (e.unitIso.hom.app (e.inverse.obj constZ_X) ≫
                e.inverse.map (e.counitIso.hom.app constZ_X))) ≫
                e.inverse.map (constSheafPullbackHom h) ≫ e.unitIso.inv.app constZ_Y := by
                  rw [← Functor.comp_map e.functor e.inverse homInv,
                    ← e.unitIso.hom.naturality homInv]
                  simp only [Functor.id_map, Category.assoc]
          _ = homInv ≫
                e.inverse.map (constSheafPullbackHom h) ≫ e.unitIso.inv.app constZ_Y := by
                  rw [e.unit_inverse_comp constZ_X, Category.comp_id]
          _ = constSheafPullbackHom h.symm ≫
                (proEtSheafEquiv h.symm).functor.map (constSheafPullbackHom h) ≫
                (proEtSheafEquiv h.symm).counitIso.hom.app constZ_Y := by
                  erw [hc]; rfl
          _ = 𝟙 constZ_Y := by simpa using constSheafPullbackHom_hom_inv h.symm
      calc
        e.inverse.map ((e.functor.map (constSheafPullbackHom h.symm) ≫
            e.counitIso.hom.app constZ_X) ≫ constSheafPullbackHom h)
          = e.inverse.map ((e.functor.map homInv ≫
              e.counitIso.hom.app constZ_X) ≫ constSheafPullbackHom h) := rfl
        _ = (e.unitIso.inv.app constZ_Y ≫ e.unitIso.hom.app constZ_Y) ≫
              e.inverse.map ((e.functor.map homInv ≫
                e.counitIso.hom.app constZ_X) ≫ constSheafPullbackHom h) ≫
              (e.unitIso.inv.app constZ_Y ≫ e.unitIso.hom.app constZ_Y) := by
                rw [← NatTrans.comp_app, e.unitIso.inv_hom_id, NatTrans.id_app, Category.id_comp]
                exact (Category.comp_id _).symm
        _ = e.unitIso.inv.app constZ_Y ≫ (e.unitIso.hom.app constZ_Y ≫
              e.inverse.map ((e.functor.map homInv ≫
                e.counitIso.hom.app constZ_X) ≫ constSheafPullbackHom h) ≫
              e.unitIso.inv.app constZ_Y) ≫ e.unitIso.hom.app constZ_Y := by
                simp only [Category.assoc]
        _ = e.unitIso.inv.app constZ_Y ≫ 𝟙 constZ_Y ≫ e.unitIso.hom.app constZ_Y := by rw [hconj]
        _ = 𝟙 _ := by simp }

set_option backward.isDefEq.respectTransparency false in
/-- Natural isomorphism `((proEtSheafEquiv h).functor).obj F_Y ≅ F_X` on the `ℓ`-adic sheaf
for a scheme isomorphism `h : X ≅ Y`. -/
def ellAdicSheafPullbackIsoOfIso {X Y : Scheme.{u}} (ℓ : ℕ) [Fact ℓ.Prime] (h : X ≅ Y) :
    (proEtSheafEquiv h).functor.obj
        ((sheafCompose (Scheme.ProEt.topology Y) AddCommGrpCat.uliftFunctor.{u + 1}).obj
          (Y.ellAdicSheaf ℓ)) ≅
      (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ) where
  hom := ⟨{
    app := fun _ => 𝟙 _
    naturality := fun {U V} g => by
      simp only [Category.comp_id, Category.id_comp]
      change AddCommGrpCat.uliftFunctor.map
          ((continuousMapPresheafAb.{0} ℤ_[ℓ]).map ((proEtMap h.hom).map g.unop).left.op) =
        AddCommGrpCat.uliftFunctor.map
          ((continuousMapPresheafAb.{0} ℤ_[ℓ]).map g.unop.left.op)
      rw [proEtMap_map_left] }⟩
  inv := ⟨{
    app := fun _ => 𝟙 _
    naturality := fun {U V} g => by
      simp only [Category.comp_id, Category.id_comp]
      change AddCommGrpCat.uliftFunctor.map
          ((continuousMapPresheafAb.{0} ℤ_[ℓ]).map g.unop.left.op) =
        AddCommGrpCat.uliftFunctor.map
          ((continuousMapPresheafAb.{0} ℤ_[ℓ]).map ((proEtMap h.hom).map g.unop).left.op)
      rw [proEtMap_map_left] }⟩
  hom_inv_id := by
    ext1
    ext1
    funext U
    exact Category.id_comp _
  inv_hom_id := by
    ext1
    ext1
    funext U
    exact Category.id_comp _

/-- Natural isomorphism `((proEtSheafEquiv h).functor).obj F_X ≅ F_X` on the `ℓ`-adic sheaf. -/
abbrev ellAdicSheafPullbackIso (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (h : X ≅ X) :
    (proEtSheafEquiv h).functor.obj
        ((sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
          (X.ellAdicSheaf ℓ)) ≅
      (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ) :=
  ellAdicSheafPullbackIsoOfIso ℓ h

set_option backward.isDefEq.respectTransparency false in
/-- Pullback `ℤ_[ℓ]`-linear map `Y.EllAdicCohomology ℓ n →ₗ[ℤ_[ℓ]] X.EllAdicCohomology ℓ n`
induced by a scheme isomorphism `h : X ≅ Y`. -/
def ellAdicMapOfSchemeIso {X Y : Scheme.{u}} (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (h : X ≅ Y) :
    Y.EllAdicCohomology ℓ n →ₗ[ℤ_[ℓ]] X.EllAdicCohomology ℓ n :=
  let Φ := (proEtSheafEquiv h).functor
  let F_Y := (sheafCompose (Scheme.ProEt.topology Y) AddCommGrpCat.uliftFunctor.{u + 1}).obj
    (Y.ellAdicSheaf ℓ)
  let constZ_Y := (constantSheaf (Scheme.ProEt.topology Y) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  let f : Y.EllAdicCohomology ℓ n →+ X.EllAdicCohomology ℓ n :=
    { toFun := fun e =>
        ((Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
          (Φ.mapExtAddHom constZ_Y F_Y n e) (zero_add n)).comp
          (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom) (add_zero n)
      map_zero' := by
        simp only [map_zero, Abelian.Ext.comp_zero, Abelian.Ext.zero_comp]
      map_add' := fun x y => by
        simp only [map_add, Abelian.Ext.comp_add, Abelian.Ext.add_comp] }
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun c x => by
      dsimp [f]
      change (((Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
          (Φ.mapExtAddHom constZ_Y F_Y n
            (Sheaf.H.map (ellAdicCohomologySheafSMul Y ℓ c) n x)) (zero_add n)).comp
          (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom) (add_zero n)) =
        Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ c) n
          (((Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
            (Φ.mapExtAddHom constZ_Y F_Y n x) (zero_add n)).comp
            (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom) (add_zero n))
      simp only [Sheaf.H.map_apply, Functor.mapExtAddHom_apply,
        Abelian.Ext.mapExactFunctor_comp _ _ _ (add_zero n), Abelian.Ext.mapExactFunctor_mk₀]
      have hcomm : Φ.map (ellAdicCohomologySheafSMul Y ℓ c) ≫
          (ellAdicSheafPullbackIsoOfIso ℓ h).hom =
          (ellAdicSheafPullbackIsoOfIso ℓ h).hom ≫ ellAdicCohomologySheafSMul X ℓ c := by
        ext1
        ext1
        funext U
        dsimp only [Φ, proEtSheafEquiv, ellAdicCohomologySheafSMul,
          Functor.sheafPushforwardContinuous]
        ext x
        rfl
      calc
        ((Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
            ((x.mapExactFunctor Φ).comp (Abelian.Ext.mk₀ (Φ.map (ellAdicCohomologySheafSMul Y ℓ c)))
              (add_zero n)) (zero_add n)).comp
            (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom) (add_zero n)
          = (Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
              (((x.mapExactFunctor Φ).comp (Abelian.Ext.mk₀ (Φ.map (ellAdicCohomologySheafSMul Y ℓ c)))
                (add_zero n)).comp (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom) (add_zero n))
              (zero_add n) :=
              Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by lia)
        _ = (Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
              ((x.mapExactFunctor Φ).comp
                ((Abelian.Ext.mk₀ (Φ.map (ellAdicCohomologySheafSMul Y ℓ c))).comp
                  (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom) (add_zero 0))
                (add_zero n)) (zero_add n) := by
              rw [Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by lia)]
        _ = (Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
              ((x.mapExactFunctor Φ).comp
                ((Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom).comp
                  (Abelian.Ext.mk₀ (ellAdicCohomologySheafSMul X ℓ c)) (add_zero 0))
                (add_zero n)) (zero_add n) := by
              rw [Abelian.Ext.mk₀_comp_mk₀, hcomm, ← Abelian.Ext.mk₀_comp_mk₀]
        _ = (Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
              (((x.mapExactFunctor Φ).comp (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom)
                (add_zero n)).comp (Abelian.Ext.mk₀ (ellAdicCohomologySheafSMul X ℓ c)) (add_zero n))
              (zero_add n) := by
              rw [← Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by lia)]
        _ = ((Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
              ((x.mapExactFunctor Φ).comp (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom)
                (add_zero n)) (zero_add n)).comp
              (Abelian.Ext.mk₀ (ellAdicCohomologySheafSMul X ℓ c)) (add_zero n) :=
              (Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by lia)).symm
        _ = (((Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp (x.mapExactFunctor Φ)
              (zero_add n)).comp (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom)
              (add_zero n)).comp (Abelian.Ext.mk₀ (ellAdicCohomologySheafSMul X ℓ c)) (add_zero n) := by
              congr 1
              exact (Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by lia)).symm }

/-- Automorphism of `X.EllAdicCohomology ℓ n` induced by `h : X ≅ X`, `ℤ_[ℓ]`-linear. -/
abbrev ellAdicAutOfSchemeIso (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (h : X ≅ X) :
    X.EllAdicCohomology ℓ n →ₗ[ℤ_[ℓ]] X.EllAdicCohomology ℓ n :=
  ellAdicMapOfSchemeIso ℓ n h

/-- Underlying ring endomorphism of an element of `Field.absoluteGaloisGroup K`. -/
def absGalHom {K : Type u} [Field K] (σ : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K →+* AlgebraicClosure K :=
  (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).toRingEquiv.toRingHom

set_option backward.isDefEq.respectTransparency false in
/-- Scheme automorphism of `geomBaseChange C` induced by `σ : Gal(K̄/K)`. -/
def baseGalIso {K : Type u} [Field K] (C : SmoothCurve K)
    (σ : Field.absoluteGaloisGroup K) :
    geomBaseChange C ≅ geomBaseChange C :=
  have hw : ∀ (τ : Field.absoluteGaloisGroup K),
      Spec.map (CommRingCat.ofHom (absGalHom τ)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) := by
    intro τ
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    exact (τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).commutes x
  let hom : geomBaseChange C ⟶ geomBaseChange C :=
    Limits.pullback.map C.str _ C.str _ (𝟙 _)
      (Spec.map (CommRingCat.ofHom (absGalHom σ))) (𝟙 _)
      (by simp) (by simpa using (hw σ).symm)
  let inv : geomBaseChange C ⟶ geomBaseChange C :=
    Limits.pullback.map C.str _ C.str _ (𝟙 _)
      (Spec.map (CommRingCat.ofHom (absGalHom σ⁻¹))) (𝟙 _)
      (by simp) (by simpa using (hw σ⁻¹).symm)
  { hom := hom
    inv := inv
    hom_inv_id := by
      dsimp [hom, inv]
      rw [Limits.pullback.map_comp]
      apply Limits.pullback.hom_ext
      · simp [geomBaseChange, Limits.pullback.map]
      · simp only [geomBaseChange, Limits.pullback.map, Limits.pullback.lift_snd,
          Category.id_comp]
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        nth_rw 2 [← Category.comp_id (Limits.pullback.snd C.str _)]
        congr 1
        rw [← Spec.map_id (CommRingCat.of (AlgebraicClosure K)), ← CommRingCat.ofHom_id]
        congr 2
        ext x
        exact (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).apply_symm_apply x
    inv_hom_id := by
      dsimp [hom, inv]
      rw [Limits.pullback.map_comp]
      apply Limits.pullback.hom_ext
      · simp [geomBaseChange, Limits.pullback.map]
      · simp only [geomBaseChange, Limits.pullback.map, Limits.pullback.lift_snd,
          Category.id_comp]
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        nth_rw 2 [← Category.comp_id (Limits.pullback.snd C.str _)]
        congr 1
        rw [← Spec.map_id (CommRingCat.of (AlgebraicClosure K)), ← CommRingCat.ofHom_id]
        congr 2
        ext x
        exact (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).symm_apply_apply x }

set_option backward.isDefEq.respectTransparency false in
lemma baseGalIso_mul {K : Type u} [Field K] (C : SmoothCurve K)
    (σ τ : Field.absoluteGaloisGroup K) :
    baseGalIso C (σ * τ) = baseGalIso C σ ≪≫ baseGalIso C τ := by
  ext1
  dsimp [baseGalIso]
  rw [Limits.pullback.map_comp]
  apply Limits.pullback.hom_ext
  · simp [Limits.pullback.map]
  · simp only [Limits.pullback.map, Limits.pullback.lift_snd]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2

set_option backward.isDefEq.respectTransparency false in
lemma baseGalIso_one {K : Type u} [Field K] (C : SmoothCurve K) :
    baseGalIso C 1 = Iso.refl (geomBaseChange C) := by
  ext1
  dsimp only [baseGalIso, geomBaseChange]
  apply Limits.pullback.hom_ext
  · simp [Limits.pullback.map]
  · simp only [Limits.pullback.map, Limits.pullback.lift_snd, Iso.refl_hom,
      Category.id_comp]
    nth_rw 2 [← Category.comp_id (Limits.pullback.snd C.str _)]
    congr 1
    rw [← Spec.map_id (CommRingCat.of (AlgebraicClosure K)), ← CommRingCat.ofHom_id]
    congr 2

set_option backward.isDefEq.respectTransparency.types false in
lemma ellAdicAutOfSchemeIso_id (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (x) :
    ellAdicAutOfSchemeIso X ℓ n (Iso.refl X) x = x := by
  let J := Scheme.ProEt.topology X
  let constZ := (constantSheaf J Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  let F := (sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1}).obj (X.ellAdicSheaf ℓ)
  let hT := isTerminal_proEtTerminal X
  let adj := constantSheafAdj J Ab.{u + 1} hT
  let tau : (proEtSheafEquiv (Iso.refl X)).functor ≅ 𝟭 _ :=
    Functor.sheafPushforwardContinuousId' (eF'' := proEtMapIdIso X) Ab.{u + 1} J
  have hκ : (constSheafPullbackIso (Iso.refl X)).hom ≫ tau.hom.app constZ = 𝟙 constZ := by
    apply (adj.homEquiv (AddCommGrpCat.of (ULift ℤ)) constZ).injective
    simp only [Adjunction.homEquiv_unit]
    have htau : (tau.hom.app constZ).hom.app (op (proEtTerminal X)) =
        constZ.obj.map ((proEtMapIdIso X).inv.app (proEtTerminal X)).op := by
      ext y
      rfl
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    change adj.unit.app _ ≫ (constSheafPullbackHom (Iso.refl X)).hom.app (op (proEtTerminal X)) ≫
        (tau.hom.app constZ).hom.app (op (proEtTerminal X)) = adj.unit.app _ ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, constSheafPullbackHom_unit_comp (Iso.refl X)]
    dsimp only [proEtSheafEquiv, Functor.sheafPushforwardContinuous] at htau ⊢
    rw [Category.assoc, htau, ← Functor.map_comp, ← op_comp]
    have ht : (proEtMapIdIso X).inv.app (proEtTerminal X) ≫
        hT.from ((proEtMap (Iso.refl X).hom).obj (proEtTerminal X)) = 𝟙 (proEtTerminal X) :=
      hT.hom_ext _ _
    erw [ht, constZ.obj.map_id, Category.comp_id]
  have hη : tau.inv.app F ≫ (ellAdicSheafPullbackIso X ℓ (Iso.refl X)).hom = 𝟙 F := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    have htau : (tau.inv.app F).hom.app U = F.obj.map ((proEtMapIdIso X).hom.app U.unop).op := by
      ext y
      rfl
    have hl : ((proEtMapIdIso X).hom.app U.unop).left = 𝟙 U.unop.left :=
      proEtMapIdIso_hom_app_left X U.unop
    dsimp only [proEtSheafEquiv, Functor.sheafPushforwardContinuous] at htau ⊢
    change (tau.inv.app F).hom.app U ≫ 𝟙 _ = 𝟙 _
    rw [htau, Category.comp_id]
    change AddCommGrpCat.uliftFunctor.map
        ((continuousMapPresheafAb.{0} ℤ_[ℓ]).map ((proEtMapIdIso X).hom.app U.unop).left.op) = 𝟙 _
    rw [hl]
    have hgoal (S : _) : AddCommGrpCat.uliftFunctor.map
        ((continuousMapPresheafAb.{0} ℤ_[ℓ]).map (𝟙 S).op) =
      𝟙 (AddCommGrpCat.uliftFunctor.obj
        ((continuousMapPresheafAb.{0} ℤ_[ℓ]).obj (op S))) := by
      rw [op_id, (continuousMapPresheafAb.{0} ℤ_[ℓ]).map_id, AddCommGrpCat.uliftFunctor.map_id]
    exact hgoal U.unop.left
  have hη' : (ellAdicSheafPullbackIso X ℓ (Iso.refl X)).hom = tau.hom.app F := by
    calc
      (ellAdicSheafPullbackIso X ℓ (Iso.refl X)).hom
        = (tau.hom.app F ≫ tau.inv.app F) ≫ (ellAdicSheafPullbackIso X ℓ (Iso.refl X)).hom := by
            rw [← NatTrans.comp_app, tau.hom_inv_id, NatTrans.id_app, Category.id_comp]
      _ = tau.hom.app F ≫ (tau.inv.app F ≫ (ellAdicSheafPullbackIso X ℓ (Iso.refl X)).hom) :=
            Category.assoc _ _ _
      _ = tau.hom.app F := by rw [hη]; erw [Category.comp_id]
  change ((Abelian.Ext.mk₀ (constSheafPullbackIso (Iso.refl X)).hom).comp
      (x.mapExactFunctor (proEtSheafEquiv (Iso.refl X)).functor) (zero_add n)).comp
      (Abelian.Ext.mk₀ (ellAdicSheafPullbackIso X ℓ (Iso.refl X)).hom) (add_zero n) = x
  rw [hη', Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by lia),
    Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp (τ := tau.hom) x,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by lia),
    Abelian.Ext.mk₀_comp_mk₀, hκ, Abelian.Ext.mk₀_id_comp, Abelian.Ext.id_mapExactFunctor]

set_option backward.isDefEq.respectTransparency.types false in
/-- Contravariant functoriality of `ellAdicMapOfSchemeIso` under composition of scheme isomorphisms. -/
lemma ellAdicMapOfSchemeIso_comp {X Y Z : Scheme.{u}} (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (h₁ : X ≅ Y) (h₂ : Y ≅ Z) :
    ellAdicMapOfSchemeIso ℓ n (h₁ ≪≫ h₂) =
      (ellAdicMapOfSchemeIso ℓ n h₁).comp (ellAdicMapOfSchemeIso ℓ n h₂) := by
  ext x
  let JX := Scheme.ProEt.topology X
  let JY := Scheme.ProEt.topology Y
  let JZ := Scheme.ProEt.topology Z
  let constZ_Y := (constantSheaf JY Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  let constZ_Z := (constantSheaf JZ Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  let F_Z := (sheafCompose JZ AddCommGrpCat.uliftFunctor.{u + 1}).obj (Z.ellAdicSheaf ℓ)
  let hTX := isTerminal_proEtTerminal X
  let hTY := isTerminal_proEtTerminal Y
  let hTZ := isTerminal_proEtTerminal Z
  let adjX := constantSheafAdj JX Ab.{u + 1} hTX
  let adjZ := constantSheafAdj JZ Ab.{u + 1} hTZ
  let tau : (proEtSheafEquiv h₂).functor ⋙ (proEtSheafEquiv h₁).functor ≅
      (proEtSheafEquiv (h₁ ≪≫ h₂)).functor :=
    Functor.sheafPushforwardContinuousComp' (eFG := proEtMapCompIso h₁.hom h₂.hom)
      Ab.{u + 1} JX JY JZ
  have hκ : (constSheafPullbackIso (h₁ ≪≫ h₂)).hom ≫ tau.inv.app constZ_Z =
      (constSheafPullbackIso h₁).hom ≫
        (proEtSheafEquiv h₁).functor.map (constSheafPullbackIso h₂).hom := by
    apply (adjX.homEquiv (AddCommGrpCat.of (ULift ℤ)) _).injective
    simp only [Adjunction.homEquiv_unit]
    have htau : (tau.inv.app constZ_Z).hom.app (op (proEtTerminal X)) =
        constZ_Z.obj.map ((proEtMapCompIso h₁.hom h₂.hom).hom.app (proEtTerminal X)).op := by
      ext y
      rfl
    change adjX.unit.app _ ≫ (constSheafPullbackHom (h₁ ≪≫ h₂)).hom.app (op (proEtTerminal X)) ≫
        (tau.inv.app constZ_Z).hom.app (op (proEtTerminal X)) =
      adjX.unit.app _ ≫ (constSheafPullbackHom h₁).hom.app (op (proEtTerminal X)) ≫
        (constSheafPullbackHom h₂).hom.app (op ((proEtMap h₁.hom).obj (proEtTerminal X)))
    have hnat := (constSheafPullbackHom h₂).hom.naturality
      (hTY.from ((proEtMap h₁.hom).obj (proEtTerminal X))).op
    change constZ_Y.obj.map (hTY.from ((proEtMap h₁.hom).obj (proEtTerminal X))).op ≫
        (constSheafPullbackHom h₂).hom.app (op ((proEtMap h₁.hom).obj (proEtTerminal X))) =
      (constSheafPullbackHom h₂).hom.app (op (proEtTerminal Y)) ≫
        constZ_Z.obj.map ((proEtMap h₂.hom).map
          (hTY.from ((proEtMap h₁.hom).obj (proEtTerminal X)))).op at hnat
    have hL :
        adjX.unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
            (constSheafPullbackHom (h₁ ≪≫ h₂)).hom.app (op (proEtTerminal X)) ≫
              (tau.inv.app constZ_Z).hom.app (op (proEtTerminal X)) =
          adjZ.unit.app (AddCommGrpCat.of (ULift ℤ)) ≫ constZ_Z.obj.map
            ((proEtMapCompIso h₁.hom h₂.hom).hom.app (proEtTerminal X) ≫
              hTZ.from ((proEtMap (h₁ ≪≫ h₂).hom).obj (proEtTerminal X))).op := by
      rw [← Category.assoc, constSheafPullbackHom_unit_comp (h₁ ≪≫ h₂)]
      dsimp only [proEtSheafEquiv, Functor.sheafPushforwardContinuous] at htau ⊢
      rw [Category.assoc, htau, ← Functor.map_comp, ← op_comp]
    have hR :
        adjX.unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
            (constSheafPullbackHom h₁).hom.app (op (proEtTerminal X)) ≫
              (constSheafPullbackHom h₂).hom.app (op ((proEtMap h₁.hom).obj (proEtTerminal X))) =
          adjZ.unit.app (AddCommGrpCat.of (ULift ℤ)) ≫ constZ_Z.obj.map
            ((proEtMap h₂.hom).map (hTY.from ((proEtMap h₁.hom).obj (proEtTerminal X))) ≫
              hTZ.from ((proEtMap h₂.hom).obj (proEtTerminal Y))).op := by
      rw [← Category.assoc]
      erw [constSheafPullbackHom_unit_comp h₁]
      dsimp only [proEtSheafEquiv, Functor.sheafPushforwardContinuous] at hnat ⊢
      rw [Category.assoc, hnat, ← Category.assoc]
      erw [constSheafPullbackHom_unit_comp h₂]
      rw [Category.assoc, ← Functor.map_comp, ← op_comp]
    have hEq :
        ((proEtMapCompIso h₁.hom h₂.hom).hom.app (proEtTerminal X) ≫
          hTZ.from ((proEtMap (h₁ ≪≫ h₂).hom).obj (proEtTerminal X))) =
        ((proEtMap h₂.hom).map (hTY.from ((proEtMap h₁.hom).obj (proEtTerminal X))) ≫
          hTZ.from ((proEtMap h₂.hom).obj (proEtTerminal Y))) :=
      hTZ.hom_ext _ _
    refine Eq.trans hL ?_
    rw [hEq]
    exact hR.symm
  have hη : tau.hom.app F_Z ≫ (ellAdicSheafPullbackIsoOfIso ℓ (h₁ ≪≫ h₂)).hom =
      (proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom ≫
        (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    have htau : (tau.hom.app F_Z).hom.app U =
        F_Z.obj.map ((proEtMapCompIso h₁.hom h₂.hom).inv.app U.unop).op := by
      ext y
      rfl
    have hl : ((proEtMapCompIso h₁.hom h₂.hom).inv.app U.unop).left = 𝟙 U.unop.left :=
      proEtMapCompIso_inv_app_left h₁.hom h₂.hom U.unop
    dsimp only [proEtSheafEquiv, Functor.sheafPushforwardContinuous] at htau ⊢
    change (tau.hom.app F_Z).hom.app U ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [htau, Category.comp_id, Category.comp_id]
    change AddCommGrpCat.uliftFunctor.map
        ((continuousMapPresheafAb.{0} ℤ_[ℓ]).map
          ((proEtMapCompIso h₁.hom h₂.hom).inv.app U.unop).left.op) = 𝟙 _
    rw [hl]
    have hgoal (S : _) : AddCommGrpCat.uliftFunctor.map
        ((continuousMapPresheafAb.{0} ℤ_[ℓ]).map (𝟙 S).op) =
      𝟙 (AddCommGrpCat.uliftFunctor.obj
        ((continuousMapPresheafAb.{0} ℤ_[ℓ]).obj (op S))) := by
      rw [op_id, (continuousMapPresheafAb.{0} ℤ_[ℓ]).map_id, AddCommGrpCat.uliftFunctor.map_id]
    exact hgoal U.unop.left
  have hη' : (ellAdicSheafPullbackIsoOfIso ℓ (h₁ ≪≫ h₂)).hom =
      tau.inv.app F_Z ≫ ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom ≫
        (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom) := by
    calc
      (ellAdicSheafPullbackIsoOfIso ℓ (h₁ ≪≫ h₂)).hom
        = (tau.inv.app F_Z ≫ tau.hom.app F_Z) ≫ (ellAdicSheafPullbackIsoOfIso ℓ (h₁ ≪≫ h₂)).hom := by
            rw [← NatTrans.comp_app, tau.inv_hom_id, NatTrans.id_app, Category.id_comp]
      _ = tau.inv.app F_Z ≫ (tau.hom.app F_Z ≫ (ellAdicSheafPullbackIsoOfIso ℓ (h₁ ≪≫ h₂)).hom) :=
            Category.assoc _ _ _
      _ = tau.inv.app F_Z ≫ ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom ≫
            (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom) := by rw [hη]
  change ((Abelian.Ext.mk₀ (constSheafPullbackIso (h₁ ≪≫ h₂)).hom).comp
      (x.mapExactFunctor (proEtSheafEquiv (h₁ ≪≫ h₂)).functor) (zero_add n)).comp
      (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ (h₁ ≪≫ h₂)).hom) (add_zero n) =
    ((Abelian.Ext.mk₀ (constSheafPullbackIso h₁).hom).comp
      ((((Abelian.Ext.mk₀ (constSheafPullbackIso h₂).hom).comp
        (x.mapExactFunctor (proEtSheafEquiv h₂).functor) (zero_add n)).comp
        (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom) (add_zero n)).mapExactFunctor
          (proEtSheafEquiv h₁).functor) (zero_add n)).comp
      (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom) (add_zero n)
  calc
    ((Abelian.Ext.mk₀ (constSheafPullbackIso (h₁ ≪≫ h₂)).hom).comp
        (x.mapExactFunctor (proEtSheafEquiv (h₁ ≪≫ h₂)).functor) (zero_add n)).comp
        (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ (h₁ ≪≫ h₂)).hom) (add_zero n)
      = ((Abelian.Ext.mk₀ (constSheafPullbackIso (h₁ ≪≫ h₂)).hom).comp
          (x.mapExactFunctor (proEtSheafEquiv (h₁ ≪≫ h₂)).functor) (zero_add n)).comp
          ((Abelian.Ext.mk₀ (tau.inv.app F_Z)).comp
            (Abelian.Ext.mk₀ ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom ≫
              (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom)) (add_zero 0)) (add_zero n) := by
            rw [Abelian.Ext.mk₀_comp_mk₀, hη']
    _ = (Abelian.Ext.mk₀ (constSheafPullbackIso (h₁ ≪≫ h₂)).hom).comp
          (((x.mapExactFunctor (proEtSheafEquiv (h₁ ≪≫ h₂)).functor).comp
            (Abelian.Ext.mk₀ (tau.inv.app F_Z)) (add_zero n)).comp
            (Abelian.Ext.mk₀ ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom ≫
              (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom)) (add_zero n)) (zero_add n) := by
            rw [Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by lia),
              ← Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by lia)]
    _ = (Abelian.Ext.mk₀ (constSheafPullbackIso (h₁ ≪≫ h₂)).hom).comp
          (((Abelian.Ext.mk₀ (tau.inv.app constZ_Z)).comp
            (x.mapExactFunctor ((proEtSheafEquiv h₂).functor ⋙ (proEtSheafEquiv h₁).functor))
            (zero_add n)).comp
            (Abelian.Ext.mk₀ ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom ≫
              (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom)) (add_zero n)) (zero_add n) := by
            rw [Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp (τ := tau.inv) x]
    _ = (((Abelian.Ext.mk₀ (constSheafPullbackIso (h₁ ≪≫ h₂)).hom).comp
            (Abelian.Ext.mk₀ (tau.inv.app constZ_Z)) (zero_add 0)).comp
          (x.mapExactFunctor ((proEtSheafEquiv h₂).functor ⋙ (proEtSheafEquiv h₁).functor))
          (zero_add n)).comp
          (Abelian.Ext.mk₀ ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom ≫
            (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom)) (add_zero n) := by
            rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by lia),
              ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by lia)]
    _ = (((Abelian.Ext.mk₀ (constSheafPullbackIso h₁).hom).comp
            (Abelian.Ext.mk₀ ((proEtSheafEquiv h₁).functor.map (constSheafPullbackIso h₂).hom))
            (zero_add 0)).comp
          (x.mapExactFunctor ((proEtSheafEquiv h₂).functor ⋙ (proEtSheafEquiv h₁).functor))
          (zero_add n)).comp
          ((Abelian.Ext.mk₀ ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom)).comp
            (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom) (add_zero 0)) (add_zero n) := by
            rw [Abelian.Ext.mk₀_comp_mk₀, hκ,
              ← Abelian.Ext.mk₀_comp_mk₀ (constSheafPullbackIso h₁).hom
                ((proEtSheafEquiv h₁).functor.map (constSheafPullbackIso h₂).hom),
              ← Abelian.Ext.mk₀_comp_mk₀
                ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom)
                (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom]
    _ = ((Abelian.Ext.mk₀ (constSheafPullbackIso h₁).hom).comp
          (((Abelian.Ext.mk₀ ((proEtSheafEquiv h₁).functor.map (constSheafPullbackIso h₂).hom)).comp
            (x.mapExactFunctor ((proEtSheafEquiv h₂).functor ⋙ (proEtSheafEquiv h₁).functor))
            (zero_add n)).comp
            (Abelian.Ext.mk₀ ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom))
            (add_zero n)) (zero_add n)).comp
          (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom) (add_zero n) := by
            rw [Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ (constSheafPullbackIso h₁).hom) _ _
                (zero_add 0) (zero_add n) (by lia),
              ← Abelian.Ext.comp_assoc _ _
                (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom)
                (add_zero n) (add_zero 0) (by lia),
              Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ (constSheafPullbackIso h₁).hom) _ _
                (zero_add n) (add_zero n) (by lia)]
    _ = ((Abelian.Ext.mk₀ (constSheafPullbackIso h₁).hom).comp
          ((((Abelian.Ext.mk₀ (constSheafPullbackIso h₂).hom).comp
            (x.mapExactFunctor (proEtSheafEquiv h₂).functor) (zero_add n)).comp
            (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom) (add_zero n)).mapExactFunctor
              (proEtSheafEquiv h₁).functor) (zero_add n)).comp
          (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom) (add_zero n) := by
            simp only [Abelian.Ext.comp_mapExactFunctor, Abelian.Ext.mapExactFunctor_comp,
              Abelian.Ext.mapExactFunctor_mk₀]

lemma ellAdicAutOfSchemeIso_comp (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (h₁ h₂ : X ≅ X) (x) :
    ellAdicAutOfSchemeIso X ℓ n (h₁ ≪≫ h₂) x =
      ellAdicAutOfSchemeIso X ℓ n h₁ (ellAdicAutOfSchemeIso X ℓ n h₂ x) :=
  LinearMap.congr_fun (ellAdicMapOfSchemeIso_comp ℓ n h₁ h₂) x

set_option backward.isDefEq.respectTransparency.types false in
/-- The `ℚ_[ℓ]`-linear representation of `Gal(K̄/K)` on `H¹_ét(C_{K̄}, ℚ_ℓ)`. -/
def elladicH1Rep {K : Type u} [Field K] (C : SmoothCurve K) (ℓ : ℕ) [Fact ℓ.Prime] :
    Representation ℚ_[ℓ] (Field.absoluteGaloisGroup K) (elladicH1 C ℓ) where
  toFun σ :=
    TensorProduct.AlgebraTensorModule.map LinearMap.id
      (ellAdicAutOfSchemeIso (geomBaseChange C) ℓ 1 (baseGalIso C σ))
  map_one' := by
    ext x
    refine TensorProduct.inductionOn x (fun q m => ?_) (fun x y hx hy => by
      simp only [map_add] at hx hy ⊢
      rw [hx, hy])
    dsimp only [Module.End.one_apply, TensorProduct.AlgebraTensorModule.map_tmul]
    rw [baseGalIso_one, ellAdicAutOfSchemeIso_id]
    rfl
  map_mul' σ τ := by
    ext x
    refine TensorProduct.inductionOn x (fun q m => ?_) (fun x y hx hy => by
      simp only [map_add] at hx hy ⊢
      rw [hx, hy])
    dsimp only [Module.End.mul_apply, TensorProduct.AlgebraTensorModule.map_tmul]
    rw [baseGalIso_mul, ellAdicAutOfSchemeIso_comp]
    rfl

end ProEtPullback

end ElladicAction

section LocalWildWeightDefs

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

lemma exists_maximalIdeal_pow_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n = I := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
  refine ⟨n, ?_⟩
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, hn]

lemma maximalIdeal_pow_injective {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {a b : ℕ}
    (h : IsLocalRing.maximalIdeal R ^ a = IsLocalRing.maximalIdeal R ^ b) :
    a = b := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_pow] at h
  have hle : ∀ {m n : ℕ}, Ideal.span {ϖ ^ m} = Ideal.span {ϖ ^ n} → m ≤ n → m = n := by
    intro m n hmn hmle
    by_contra hne
    have hlt : m < n := lt_of_le_of_ne hmle hne
    have hmem : ϖ ^ m ∈ Ideal.span {ϖ ^ n} := hmn ▸ Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    have hmul : ϖ ^ m * 1 = ϖ ^ m * (ϖ ^ (n - m) * c) := by
      calc ϖ ^ m * 1 = ϖ ^ m := mul_one _
        _ = ϖ ^ n * c := hc
        _ = ϖ ^ (m + (n - m)) * c := by rw [Nat.add_sub_cancel' hlt.le]
        _ = ϖ ^ m * (ϖ ^ (n - m) * c) := by rw [pow_add, mul_assoc]
    have h1 := mul_left_cancel₀ (pow_ne_zero m hϖ.ne_zero) hmul
    have hpos : 1 ≤ n - m := Nat.sub_pos_of_lt hlt
    rw [← Nat.sub_add_cancel hpos, pow_succ'] at h1
    exact hϖ.not_isUnit (isUnit_of_dvd_one ⟨ϖ ^ (n - m - 1) * c, by rw [mul_assoc] at h1; exact h1⟩)
  rcases le_total a b with hab | hba
  · exact hle h hab
  · exact (hle h.symm hba).symm

lemma maximalIdeal_pow_le_pow_iff {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {a b : ℕ} :
    IsLocalRing.maximalIdeal R ^ a ≤ IsLocalRing.maximalIdeal R ^ b ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hlt
    have hab : a < b := lt_of_not_ge hlt
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hmem : ϖ ^ a ∈ Ideal.span {ϖ ^ b} := by
      rw [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
      exact h (by
        rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
        exact Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    have hmul : ϖ ^ a * 1 = ϖ ^ a * (ϖ ^ (b - a) * c) := by
      calc ϖ ^ a * 1 = ϖ ^ a := mul_one _
        _ = ϖ ^ b * c := hc
        _ = ϖ ^ (a + (b - a)) * c := by rw [Nat.add_sub_cancel' hab.le]
        _ = ϖ ^ a * (ϖ ^ (b - a) * c) := by rw [pow_add, mul_assoc]
    have h1 := mul_left_cancel₀ (pow_ne_zero a hϖ.ne_zero) hmul
    have hpos : 1 ≤ b - a := Nat.sub_pos_of_lt hab
    rw [← Nat.sub_add_cancel hpos, pow_succ'] at h1
    exact hϖ.not_isUnit (isUnit_of_dvd_one ⟨ϖ ^ (b - a - 1) * c, by rw [mul_assoc] at h1; exact h1⟩)
  · exact fun h => Ideal.pow_le_pow_right h

lemma maximalIdeal_pow_ne_bot {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (n : ℕ) :
    IsLocalRing.maximalIdeal R ^ n ≠ ⊥ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  intro hbot
  have hmem : ϖ ^ n ∈ (⊥ : Ideal R) := hbot ▸ Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.mem_bot] at hmem
  exact pow_ne_zero n hϖ.ne_zero hmem

/-- The normalized valuation `n : ℕ` such that `I = maximalIdeal R ^ n` in a DVR `R`. -/
def idealValDVR (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (I : Ideal R) (hI : I ≠ ⊥) : ℕ :=
  Classical.choose (exists_maximalIdeal_pow_eq hI)

lemma maximalIdeal_pow_idealValDVR {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (I : Ideal R) (hI : I ≠ ⊥) :
    IsLocalRing.maximalIdeal R ^ idealValDVR R I hI = I :=
  Classical.choose_spec (exists_maximalIdeal_pow_eq hI)

lemma idealValDVR_maximalIdeal_pow {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (n : ℕ) :
    idealValDVR R (IsLocalRing.maximalIdeal R ^ n) (maximalIdeal_pow_ne_bot n) = n :=
  maximalIdeal_pow_injective (maximalIdeal_pow_idealValDVR _ _)

lemma idealValDVR_eq_of_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (h : I = J) :
    idealValDVR R I hI = idealValDVR R J hJ :=
  maximalIdeal_pow_injective <| by
    rw [maximalIdeal_pow_idealValDVR, maximalIdeal_pow_idealValDVR, h]

lemma algebraMap_injective_of_tower (A M B L : Type*) [CommRing A] [CommRing B]
    [Field M] [Field L] [Algebra A B] [Algebra A M] [Algebra B L] [Algebra A L] [Algebra M L]
    [IsScalarTower A B L] [IsScalarTower A M L]
    [IsFractionRing A M] [IsFractionRing B L] :
    Function.Injective (algebraMap A B) := by
  have hcomp : (algebraMap B L).comp (algebraMap A B) = (algebraMap M L).comp (algebraMap A M) := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply A B L, ← IsScalarTower.algebraMap_apply A M L]
  have hinj : Function.Injective ((algebraMap M L).comp (algebraMap A M)) :=
    (algebraMap M L).injective.comp (IsFractionRing.injective A M)
  have hinj' : Function.Injective ((algebraMap B L).comp (algebraMap A B)) :=
    hcomp ▸ hinj
  intro x y hxy
  exact hinj' (by simp [hxy])

lemma isSeparable_fractionRing_of_tower (A M B L : Type*)
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Field M] [Field L] [Algebra A B] [Algebra A M] [Algebra B L] [Algebra A L] [Algebra M L]
    [hTowerABL : IsScalarTower A B L] [hTowerAML : IsScalarTower A M L] [FaithfulSMul A B]
    [hFracAM : IsFractionRing A M] [hFracBL : IsFractionRing B L] [Algebra.IsSeparable M L] :
    Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
  let e₁ : M ≃+* FractionRing A := (FractionRing.algEquiv A M).symm.toRingEquiv
  let e₂ : L ≃+* FractionRing B := (FractionRing.algEquiv B L).symm.toRingEquiv
  have H : RingHom.comp (algebraMap (FractionRing A) (FractionRing B)) (↑e₁ : M →+* FractionRing A) =
      RingHom.comp (↑e₂ : L →+* FractionRing B) (algebraMap M L) := by
    apply IsLocalization.ringHom_ext A⁰
    ext x
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
      e₁, e₂, AlgEquiv.coe_toRingEquiv]
    change algebraMap (FractionRing A) (FractionRing B)
        ((FractionRing.algEquiv A M).symm (algebraMap A M x)) =
      (FractionRing.algEquiv B L).symm (algebraMap M L (algebraMap A M x))
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing B),
      ← IsScalarTower.algebraMap_apply A M L, IsScalarTower.algebraMap_apply A B L,
      AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply A B (FractionRing B)]
  exact Algebra.IsSeparable.of_equiv_equiv e₁ e₂ H

def LocalValRing (p : ℕ) [Fact p.Prime] (K M : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField M] [IsUltrametricDist M]
    [NormedAlgebra K M] [FiniteDimensional K M] : Type _ :=
  normRingOfIntegers M

namespace LocalValRing

section SingleRingInstances

variable (p : ℕ) [Fact p.Prime] (K M : Type*)
variable [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable [NontriviallyNormedField M] [IsUltrametricDist M]
  [NormedAlgebra K M] [FiniteDimensional K M]

instance instCommRing : CommRing (LocalValRing p K M) :=
  inferInstanceAs (CommRing (normRingOfIntegers M))

instance instIsDomain : IsDomain (LocalValRing p K M) :=
  inferInstanceAs (IsDomain (normRingOfIntegers M))

instance instIsLocalRing : IsLocalRing (LocalValRing p K M) :=
  inferInstanceAs (IsLocalRing (normRingOfIntegers M))

instance instIsDiscreteValuationRing : IsDiscreteValuationRing (LocalValRing p K M) := by
  have hCompK : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  have hDVR_K : IsDiscreteValuationRing (normRingOfIntegers K) :=
    (localFieldData_of_padicExt p K).1
  have hCharK : CharZero K :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  exact @normRingOfIntegers_isDiscreteValuationRing K M _ _ hCompK hCharK _ _ _ _ hDVR_K

lemma instIsDedekindDomain : IsDedekindDomain (LocalValRing p K M) :=
  inferInstance

@[instance 2000]
instance instAlgebraField : Algebra (LocalValRing p K M) M :=
  inferInstanceAs (Algebra (normRingOfIntegers M) M)

instance instFaithfulSMulField : FaithfulSMul (LocalValRing p K M) M :=
  inferInstanceAs (FaithfulSMul (normRingOfIntegers M) M)

@[instance 2000]
instance instIsFractionRing : IsFractionRing (LocalValRing p K M) M :=
  inferInstanceAs (IsFractionRing (normRingOfIntegers M) M)

@[instance 2100]
instance instIsFractionRingSemifield :
    @IsFractionRing (LocalValRing p K M)
      (@CommRing.toCommSemiring _ (inferInstance : CommRing (LocalValRing p K M)))
      M
      (@Semifield.toCommSemiring M (@Field.toSemifield M (@NormedField.toField M inferInstance)))
      (inferInstance : Algebra (LocalValRing p K M) M) :=
  instIsFractionRing p K M

@[instance 2200]
instance instIsFractionRingField :
    @IsFractionRing (LocalValRing p K M)
      (@CommRing.toCommSemiring _ (inferInstance : CommRing (LocalValRing p K M)))
      M
      (@CommRing.toCommSemiring M (@Field.toCommRing M (@NormedField.toField M inferInstance)))
      (inferInstance : Algebra (LocalValRing p K M) M) :=
  instIsFractionRing p K M

instance instCharPResidue : CharP (IsLocalRing.ResidueField (LocalValRing p K M)) p := by
  have hCharK : CharP (IsLocalRing.ResidueField (normRingOfIntegers K)) p :=
    (localFieldData_of_padicExt p K).2.2.2.2
  exact @normRingOfIntegers_charP_residueField K M _ _ _ _ _ p hCharK

instance instFiniteResidue : Finite (IsLocalRing.ResidueField (LocalValRing p K M)) := by
  have hProperK : ProperSpace K := (localFieldData_of_padicExt p K).2.2.1
  exact @normRingOfIntegers_finite_residueField K M _ _ hProperK _ _ _ _

instance instPerfectFieldResidue : PerfectField (IsLocalRing.ResidueField (LocalValRing p K M)) :=
  PerfectField.ofFinite

end SingleRingInstances

section TowerInstances

variable (p : ℕ) [Fact p.Prime] (K M L : Type*)
variable [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable [NontriviallyNormedField M] [IsUltrametricDist M]
  [NormedAlgebra K M] [FiniteDimensional K M]
variable [NontriviallyNormedField L] [IsUltrametricDist L]
  [NormedAlgebra K L] [FiniteDimensional K L] [NormedAlgebra M L]
  [FiniteDimensional M L] [IsScalarTower K M L]

instance instAlgebraBase : Algebra (LocalValRing p K M) (LocalValRing p K L) :=
  inferInstanceAs (Algebra (normRingOfIntegers M) (normRingOfIntegers L))

instance instIsLocalHom : IsLocalHom (algebraMap (LocalValRing p K M) (LocalValRing p K L)) :=
  inferInstanceAs (IsLocalHom (algebraMap (normRingOfIntegers M) (normRingOfIntegers L)))

@[instance 50]
instance instAlgebraMiddleToTopField : Algebra (LocalValRing p K M) L :=
  inferInstanceAs (Algebra (normRingOfIntegers M) L)

instance instIsScalarTowerField : IsScalarTower (LocalValRing p K M) (LocalValRing p K L) L :=
  inferInstanceAs (IsScalarTower (normRingOfIntegers M) (normRingOfIntegers L) L)

instance instIsScalarTowerBaseField : IsScalarTower (LocalValRing p K M) M L :=
  inferInstanceAs (IsScalarTower (normRingOfIntegers M) M L)

instance instIsIntegralClosure : IsIntegralClosure (LocalValRing p K L) (LocalValRing p K M) L := by
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  have hCompM : CompleteSpace M := FiniteDimensional.complete K M
  exact @normRingOfIntegers_isIntegralClosure M L _ _ hCompM _ _ _ _

instance instModuleFinite : Module.Finite (LocalValRing p K M) (LocalValRing p K L) := by
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  have hCompM : CompleteSpace M := FiniteDimensional.complete K M
  have hCharM : CharZero M :=
    charZero_of_injective_ringHom (f := (algebraMap K M).comp (algebraMap ℚ_[p] K))
      ((algebraMap K M).injective.comp (algebraMap ℚ_[p] K).injective)
  exact @normRingOfIntegers_module_finite M L _ _ hCompM hCharM _ _ _ _
    (instIsDedekindDomain p K M)

instance instIsTorsionFree : Module.IsTorsionFree (LocalValRing p K M) (LocalValRing p K L) :=
  inferInstanceAs (Module.IsTorsionFree (normRingOfIntegers M) (normRingOfIntegers L))

instance instFaithfulSMul : FaithfulSMul (LocalValRing p K M) (LocalValRing p K L) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ hxy =>
    Subtype.ext ((algebraMap M L).injective (congrArg Subtype.val hxy))

instance instIsSeparableFractionRing :
    Algebra.IsSeparable (FractionRing (LocalValRing p K M))
      (FractionRing (LocalValRing p K L)) := by
  have : CharZero M :=
    charZero_of_injective_ringHom (f := (algebraMap K M).comp (algebraMap ℚ_[p] K))
      ((algebraMap K M).injective.comp (algebraMap ℚ_[p] K).injective)
  have : Algebra.IsSeparable M L := inferInstance
  exact isSeparable_fractionRing_of_tower (LocalValRing p K M) M (LocalValRing p K L) L
    (hTowerABL := LocalValRing.instIsScalarTowerField p K M L)
    (hTowerAML := LocalValRing.instIsScalarTowerBaseField p K M L)
    (hFracAM := LocalValRing.instIsFractionRing p K M)
    (hFracBL := LocalValRing.instIsFractionRing p K L)

instance instIsSeparableResidue :
    Algebra.IsSeparable (IsLocalRing.ResidueField (LocalValRing p K M))
      (IsLocalRing.ResidueField (LocalValRing p K L)) :=
  inferInstance

instance instIsScalarTowerThree {B : Type*} [NontriviallyNormedField B]
    [IsUltrametricDist B] [NormedAlgebra K B] [FiniteDimensional K B]
    [NormedAlgebra B M] [FiniteDimensional B M] [NormedAlgebra B L] [FiniteDimensional B L]
    [IsScalarTower K B M] [IsScalarTower K B L] [IsScalarTower B M L] :
    IsScalarTower (LocalValRing p K B) (LocalValRing p K M) (LocalValRing p K L) :=
  inferInstanceAs (IsScalarTower (normRingOfIntegers B) (normRingOfIntegers M)
    (normRingOfIntegers L))

end TowerInstances

/-- Equivalence between `LocalValRing p K M` and `normRingOfIntegers M`. -/
def toNormRing (p : ℕ) [Fact p.Prime] (K M : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField M] [IsUltrametricDist M]
    [NormedAlgebra K M] [FiniteDimensional K M] :
    LocalValRing p K M ≃+* normRingOfIntegers M :=
  RingEquiv.refl _

/-- Underlying field element of `x : LocalValRing p K M`. -/
abbrev val {p : ℕ} [Fact p.Prime] {K M : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField M] [IsUltrametricDist M]
    [NormedAlgebra K M] [FiniteDimensional K M] (x : LocalValRing p K M) : M :=
  (toNormRing p K M x).1

end LocalValRing

section TermDefs

variable (p : ℕ) [Fact p.Prime] (K M : Type*)
variable [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable [NontriviallyNormedField M] [IsUltrametricDist M]
  [NormedAlgebra K M] [FiniteDimensional K M]

/-- Normalized exponent of the different ideal `𝒟_{M/K} = 𝓂_M ^ d`. -/
def differentExponent : ℕ :=
  idealValDVR (LocalValRing p K M) (differentIdeal (LocalValRing p K K) (LocalValRing p K M))
    (differentIdeal_ne_bot)

lemma maximalIdeal_pow_differentExponent :
    IsLocalRing.maximalIdeal (LocalValRing p K M) ^ differentExponent p K M =
      differentIdeal (LocalValRing p K K) (LocalValRing p K M) :=
  maximalIdeal_pow_idealValDVR _ _

/-- Normalized valuation `v_K(Δ_{M/K})` of the discriminant ideal `N_{M/K}(𝒟_{M/K})`. -/
def discriminantValuation : ℕ :=
  Ideal.inertiaDeg (IsLocalRing.maximalIdeal (LocalValRing p K M)) (LocalValRing p K K) *
    differentExponent p K M

lemma discriminantIdeal_eq_pow :
    Ideal.relNorm (LocalValRing p K K) (differentIdeal (LocalValRing p K K) (LocalValRing p K M)) =
      IsLocalRing.maximalIdeal (LocalValRing p K K) ^ discriminantValuation p K M := by
  rw [← maximalIdeal_pow_differentExponent p K M, map_pow,
    Ideal.relNorm_eq_pow_of_isMaximal (IsLocalRing.maximalIdeal (LocalValRing p K M))
      (IsLocalRing.maximalIdeal (LocalValRing p K K)),
    ← pow_mul, discriminantValuation, mul_comm]

lemma discriminantValuation_eq_idealValDVR :
    discriminantValuation p K M =
      idealValDVR (LocalValRing p K K)
        (Ideal.relNorm (LocalValRing p K K)
          (differentIdeal (LocalValRing p K K) (LocalValRing p K M)))
        (by
          rw [discriminantIdeal_eq_pow p K M]
          exact maximalIdeal_pow_ne_bot _) := by
  symm
  exact (idealValDVR_eq_of_eq _ (maximalIdeal_pow_ne_bot _)
    (discriminantIdeal_eq_pow p K M)).trans (idealValDVR_maximalIdeal_pow _)

/-- The wild local weight `v_K(Δ_{M/K}) - [M : K] + f_{M/K}` (Spencer §1.2). -/
def localWildTerm : ℤ :=
  (discriminantValuation p K M : ℤ) - (Module.finrank K M : ℤ) +
    (Ideal.inertiaDeg (IsLocalRing.maximalIdeal (LocalValRing p K M)) (LocalValRing p K K) : ℤ)

end TermDefs

end LocalWildWeightDefs

section RamificationAndWildWeight

/-- Ring automorphism of `normRingOfIntegers L` induced by `σ : L ≃ₐ[K] L`. -/
def galRingEquiv {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [Algebra.IsAlgebraic K L] (σ : L ≃ₐ[K] L) :
    normRingOfIntegers L ≃+* normRingOfIntegers L where
  toFun x := ⟨σ (x : L), mem_normRingOfIntegers_iff.mpr <| by
    have hspec := spectralNorm_eq_of_equiv (K := K) (L := L) σ (x : L)
    have hnorm : ‖σ (x : L)‖ = ‖(x : L)‖ := by
      simpa only [NormedAlgebra.norm_eq_spectralNorm K] using hspec.symm
    rw [hnorm]; exact mem_normRingOfIntegers_iff.mp x.2⟩
  invFun x := ⟨σ⁻¹ (x : L), mem_normRingOfIntegers_iff.mpr <| by
    have hspec := spectralNorm_eq_of_equiv (K := K) (L := L) σ⁻¹ (x : L)
    have hnorm : ‖σ⁻¹ (x : L)‖ = ‖(x : L)‖ := by
      simpa only [NormedAlgebra.norm_eq_spectralNorm K] using hspec.symm
    rw [hnorm]; exact mem_normRingOfIntegers_iff.mp x.2⟩
  left_inv x := Subtype.ext (AlgEquiv.symm_apply_apply σ _)
  right_inv x := Subtype.ext (AlgEquiv.apply_symm_apply σ _)
  map_mul' _ _ := Subtype.ext (map_mul σ _ _)
  map_add' _ _ := Subtype.ext (map_add σ _ _)

lemma galRingEquiv_mem_maximalIdeal_pow_iff {K L : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [Algebra.IsAlgebraic K L] (σ : L ≃ₐ[K] L) (k : ℕ)
    (y : normRingOfIntegers L) :
    galRingEquiv σ y ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ k ↔
      y ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ k := by
  have hmax_of : ∀ (τ : L ≃ₐ[K] L),
      (IsLocalRing.maximalIdeal (normRingOfIntegers L)).map (galRingEquiv τ).toRingHom ≤
        IsLocalRing.maximalIdeal (normRingOfIntegers L) := by
    intro τ
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap, mem_maximalIdeal_normRingOfIntegers_iff]
    change ‖τ (z : L)‖ < 1
    have hspec := spectralNorm_eq_of_equiv (K := K) (L := L) τ (z : L)
    have hnorm : ‖τ (z : L)‖ = ‖(z : L)‖ := by
      simpa only [NormedAlgebra.norm_eq_spectralNorm K] using hspec.symm
    rw [hnorm]
    exact mem_maximalIdeal_normRingOfIntegers_iff.mp hz
  have hpow_of : ∀ (τ : L ≃ₐ[K] L) (z : normRingOfIntegers L),
      z ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ k →
        galRingEquiv τ z ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ k := by
    intro τ z hz
    have hle : (IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ k).map (galRingEquiv τ).toRingHom ≤
        IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ k := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono (hmax_of τ) k
    exact hle (Ideal.mem_map_of_mem _ hz)
  constructor
  · intro hy
    have hinv : galRingEquiv σ⁻¹ (galRingEquiv σ y) = y := by
      ext; exact AlgEquiv.symm_apply_apply σ (y : L)
    rw [← hinv]; exact hpow_of σ⁻¹ _ hy
  · exact hpow_of σ y

/-- Lower ramification subgroup `G_i` (`i : ℕ`) of `Gal(L/K)`. -/
def lowerRamificationGroup (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [Algebra.IsAlgebraic K L] (i : ℕ) :
    Subgroup (L ≃ₐ[K] L) where
  carrier := { σ | ∀ x : normRingOfIntegers L,
    galRingEquiv σ x - x ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ (i + 1) }
  one_mem' x := by
    have : galRingEquiv (1 : L ≃ₐ[K] L) x = x := by ext; rfl
    rw [this, sub_self]; exact zero_mem _
  mul_mem' {σ τ} hσ hτ x := by
    have hsplit : galRingEquiv (σ * τ) x - x =
        galRingEquiv σ (galRingEquiv τ x - x) + (galRingEquiv σ x - x) := by
      ext1; change σ (τ (x : L)) - (x : L) = σ (τ (x : L) - (x : L)) + (σ (x : L) - (x : L))
      rw [map_sub]; ring
    rw [hsplit]
    exact Ideal.add_mem _ ((galRingEquiv_mem_maximalIdeal_pow_iff σ (i + 1) _).mpr (hτ x)) (hσ x)
  inv_mem' {σ} hσ x := by
    have hsplit : galRingEquiv σ⁻¹ x - x = -(galRingEquiv σ (galRingEquiv σ⁻¹ x) - galRingEquiv σ⁻¹ x) := by
      ext1; change σ⁻¹ (x : L) - (x : L) = -(σ (σ.symm (x : L)) - σ⁻¹ (x : L))
      rw [AlgEquiv.apply_symm_apply]; ring
    rw [hsplit]; exact neg_mem (hσ _)

/-- Lower ramification subgroup `G_i` for a finite extension `L / K` over `ℚ_[p]`. -/
abbrev padicLowerRamificationGroup (p : ℕ) [Fact p.Prime] (K L : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] (i : ℕ) :
    Subgroup (L ≃ₐ[K] L) :=
  @lowerRamificationGroup K L _ _ (FiniteDimensional.complete ℚ_[p] K) _ _ _
    (Algebra.IsAlgebraic.of_finite K L) i

/-- The Herbrand function `φ_{L/K} : ℝ → ℝ`. -/
def herbrandPhi (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
    [FiniteDimensional K L] (t : ℝ) : ℝ :=
  if t ≤ 0 then t
  else
    let m := Nat.ceil t
    let g := fun i =>
      (Nat.card (padicLowerRamificationGroup p K L i) : ℝ) /
      (Nat.card (padicLowerRamificationGroup p K L 0) : ℝ)
    (∑ i ∈ Finset.Ico 1 m, g i) + (t - (m - 1 : ℕ)) * g m

/-- Inverse Herbrand function `ψ_{L/K}(u) = inf { t | u ≤ φ_{L/K}(t) }`. -/
def herbrandPsi (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
    [FiniteDimensional K L] (u : ℝ) : ℝ :=
  sInf { t : ℝ | u ≤ herbrandPhi p K L t }

/-- Upper ramification subgroup `G^u` of `Gal(L/K)`. -/
def upperRamificationGroup (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
    [FiniteDimensional K L] (u : ℝ) : Subgroup (L ≃ₐ[K] L) :=
  if u < 0 then ⊤
  else padicLowerRamificationGroup p K L (Nat.ceil (herbrandPsi p K L u))

/-- Absolute upper ramification subgroup `G_K^u ≤ Gal(K̄/K)` for `u : ℝ`. -/
def absUpperRamificationGroup (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (u : ℝ) :
    Subgroup (Field.absoluteGaloisGroup K) where
  carrier := { σ | ∀ (L : IntermediateField K (PadicAlgClExt p K))
    [FiniteDimensional K L] [Normal K L],
    PadicAlgClExt.absGalRestrictHom p K L σ ∈ upperRamificationGroup p K L u }
  one_mem' L _ _ := by rw [map_one]; exact Subgroup.one_mem _
  mul_mem' {σ τ} hσ hτ L _ _ := by rw [map_mul]; exact Subgroup.mul_mem _ (hσ L) (hτ L)
  inv_mem' {σ} hσ L _ _ := by rw [map_inv]; exact Subgroup.inv_mem _ (hσ L)

/-- Submodule of `H`-invariants of a representation `ρ`. -/
def fixedBySubgroup {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) : Submodule k V where
  carrier := { v | ∀ g ∈ H, ρ g v = v }
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  zero_mem' g _ := map_zero _
  smul_mem' c x hx g hg := by rw [map_smul, hx g hg]

/-- Swan conductor `sw_K(ρ)` of a `ℚ_[ℓ]`-representation `ρ` of `Gal(K̄/K)`. -/
def swanConductor (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (Field.absoluteGaloisGroup K) V) : ℝ :=
  sSup { s : ℝ | ∃ (n : ℕ) (q : Fin (n + 1) → ℚ),
    q 0 = 0 ∧ StrictMono q ∧
    s = ∑ k : Fin n, ((q k.succ - q k.castSucc : ℚ) : ℝ) *
      (Module.finrank ℚ_[ℓ]
        (V ⧸ fixedBySubgroup ρ (absUpperRamificationGroup p K (q k.succ : ℝ))) : ℝ) }

/-- Wild conductor exponent `sw_K(H¹_ét(C_{K̄}, ℚ_ℓ))` of a smooth proper curve `C` over `K / ℚ_[p]`. -/
def wildConductorExponent (p : ℕ) [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (C : SmoothCurve K) (ℓ : ℕ) [Fact ℓ.Prime] : ℝ :=
  swanConductor p K (elladicH1Rep C ℓ)

/-- `K̄`-points of a smooth curve `D` over `K`. -/
def KBarPoint {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (D : SmoothCurve K) : Type u :=
  { x : Spec (CommRingCat.of (NormedAlgCl K)) ⟶ D.toScheme //
    x ≫ D.str = Spec.map (CommRingCat.ofHom (algebraMap K (NormedAlgCl K))) }

instance instMulActionGalKBarPoint {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (D : SmoothCurve K) :
    MulAction (NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (KBarPoint D) where
  smul σ x :=
    ⟨Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.1, by
      rw [Category.assoc, x.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; ext a; exact σ.commutes a⟩
  one_smul x := by
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom (RingHom.id _)) ≫ x.1 = x.1
    rw [CommRingCat.ofHom_id, Spec.map_id _, Category.id_comp]
  mul_smul σ τ x := by
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom ((σ * τ).toRingHom)) ≫ x.1 =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ x.1)
    have hhom : (σ * τ).toRingHom = RingHom.comp σ.toRingHom τ.toRingHom := rfl
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hhom]

/-- View a `K̄`-point of `D` as a geometric point `GeomPoint D.toScheme`. -/
def geomPointOfKBarPoint {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {D : SmoothCurve K} (x : KBarPoint D) : GeomPoint D.toScheme where
  field := NormedAlgCl K
  toHom := x.1

/-- Field of definition `K(b)` of a `K̄`-point `x`, defined as the fixed field of its stabilizer. -/
def fieldOfKBarPoint {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {D : SmoothCurve K} (x : KBarPoint D) :
    IntermediateField K (NormedAlgCl K) :=
  IntermediateField.fixedField (MulAction.stabilizer (NormedAlgCl K ≃ₐ[K] NormedAlgCl K) x)

/-- Wild conductor branch-orbit invariant `w_K(π)` (Spencer §1.2):
`w_K(π) = ∑_{b ∈ B} (deg π - #π⁻¹(b)) · (v_K(Δ_{K(b)/K}) - [K(b) : K] + f_{K(b)/K})`,
summed over `Gal(K̄/K)`-orbits `b` of closed (`[K(b) : K] < ∞`) branch points of `π`. -/
def w_K (p : ℕ) [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C D : SmoothCurve K} (π : CurveCover K C D) : ℤ := by
  classical
  exact ∑ᶠ b : Quotient (MulAction.orbitRel (NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (KBarPoint D)),
    let x := Quotient.out b
    if hfin : FiniteDimensional K (fieldOfKBarPoint x) then
      ((π.deg : ℤ) - (Nat.card (geomFibre π.toHom (geomPointOfKBarPoint x)) : ℤ)) *
        @localWildTerm p _ K (fieldOfKBarPoint x) _ _ _ _ _ _ _ hfin
    else 0

/-- External hypothesis encapsulating the cited reduction of simply branched covers of degree `< p`
to degree-2 covers with the same branch locus and wild conductor exponent (Spencer §1.2). -/
structure SimplyBranchedDegreeTwoReduction (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) where
  reduce :
    ∀ {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
      [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
      {C : SmoothCurve K} (π : CurveCover K C (projectiveLine K)),
      π.IsSimplyBranched → π.isEtaleAtGeomPoint (infinityGeomPoint K) → π.deg < p →
      (π.deg = 1 → wildConductorExponent p C ℓ = 0) ∧
      (2 ≤ π.deg → ∃ (H : SmoothCurve K) (π_H : CurveCover K H (projectiveLine K)),
        π_H.deg = 2 ∧ π_H.isEtaleAtGeomPoint (infinityGeomPoint K) ∧
        (∀ y : GeomPoint (projectiveLine K).toScheme,
          π.isEtaleAtGeomPoint y ↔ π_H.isEtaleAtGeomPoint y) ∧
        wildConductorExponent p C ℓ = wildConductorExponent p H ℓ)

end RamificationAndWildWeight

end SimplyBranchedChallenge
