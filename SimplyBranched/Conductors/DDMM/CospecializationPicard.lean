/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.CospecializationGalois
public import SimplyBranched.Conductors.DDMM.EtaleCohomologyDefs
public import SimplyBranched.Deformation.SimplyBranchedHelpers
public import SimplyBranched.FixedSource.CurveFoundations
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.GenericFibre
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.RootOfUnityTwistOverRing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FirstCohomologyKilling.FiniteEtaleCover
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.CohomologySequence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.InverseImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.PullbackComposition
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootsOfUnityConstantOverRing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.MultiplicativeFirstCohomologyNaturality
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.RootsOfUnityFirstCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.RestrictionDegreeZero
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StrictlyHenselianSmallEtaleVanishing
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LocalConnectedness.DenseOpenLocallyNoetherian
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LocalConnectedness.NormalStrictHenselization
public import StacksFrontier.AlgebraicGeometry.PicardBaseChange.Injectivity
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedSections
public import StacksFrontier.RingTheory.Branches.MinimalPrimes

/-!
# Sections, Normality/Tag 0BQF, and Kummer/Tag 0CC5 Inputs for Cospecialization Injectivity

For a semistable model `M : SemistableModel p L H` over `𝒪_L` and a strict henselization
`S : StrictHenselizationDVR p L` with base-changed model `ℋ_R = S.modelBaseChange M.model.str`:
1. Smooth closed point on `M.specialFibre` (`exists_smoothClosedPoint_specialFibre`), lifting to
   an `S.Rsh`-section `exists_section_modelBaseChange` and `S.Lnr`-rational point
   `sectionToGenericFibre`.
2. Integrality, normality, and local Noetherianity of `ℋ_R`, giving full faithfulness of
   `finiteEtaleBaseChange (genericFibreToModelBaseChange S M)` (Stacks Tag 0BQF) and injectivity
   of `etaleCohomologyRestrictionMap` along `genericFibreToModelBaseChange S M`.
3. Vanishing `Subsingleton (etaleH1 (Spec (.of S.Rsh)) Λ)` and Kummer + Tag 0CC5 injectivity
   `eq_zero_of_constantExtRestriction_geom_and_section` on `H¹(H_{S.Lnr}, ℤ/ℓ^n)`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched SimplyBranched.WildConductor
open scoped TensorProduct

universe u

/-! ## Section 1: Smooth Closed Point on `M.specialFibre` and Rational Section on `H_{S.Lnr}` -/

section SmoothPointSection

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

/-- Every semistable special fibre `M.specialFibre` possesses a smooth closed point. -/
theorem exists_smoothClosedPoint_specialFibre (M : SemistableModel p L H) :
    ∃ x : M.specialFibre,
      IsClosed ({x} : Set M.specialFibre) ∧
      IsSmoothPoint (residueAlgCl L) M.specialFibre x := by
  obtain ⟨x₀⟩ := M.norm.nonempty_X₀
  obtain ⟨z₀, _⟩ := M.norm.ν_surj.surj x₀
  obtain ⟨v0, _, _⟩ :=
    (AlgebraicGeometry.sigmaOpenCover (fun w : M.graph.V => (M.graph.C w).toScheme)).exists_eq z₀
  let v : M.graph.V := v0
  let C := M.graph.C v
  let badEdge : M.graph.E → Set C.toScheme :=
    fun e => {y : C.toScheme | (M.norm.ν_v v).base y = (M.norm.nodeIso e).1}
  have hbadEdge_fin : ∀ e : M.graph.E, (badEdge e).Finite := fun e => by
    let s1 : Set C.toScheme := {y | (⟨v, y⟩ : Σ w : M.graph.V, (M.graph.C w).toScheme) =
      ⟨M.graph.src e, M.norm.p_src e⟩}
    let s2 : Set C.toScheme := {y | (⟨v, y⟩ : Σ w : M.graph.V, (M.graph.C w).toScheme) =
      ⟨M.graph.dst e, M.norm.p_dst e⟩}
    have hs1 : s1.Subsingleton := fun y₁ hy₁ y₂ hy₂ => by
      have heq : (⟨v, y₁⟩ : Σ w : M.graph.V, (M.graph.C w).toScheme) = ⟨v, y₂⟩ :=
        hy₁.trans hy₂.symm
      exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hs2 : s2.Subsingleton := fun y₁ hy₁ y₂ hy₂ => by
      have heq : (⟨v, y₁⟩ : Σ w : M.graph.V, (M.graph.C w).toScheme) = ⟨v, y₂⟩ :=
        hy₁.trans hy₂.symm
      exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    refine (hs1.finite.union hs2.finite).subset fun y hy => ?_
    exact (M.norm.ν_node_fiber e v y).mp hy
  have _ : Fintype M.graph.E := M.graph.fintypeE
  let bad : Set C.toScheme := {genericPoint C.toScheme} ∪ ⋃ e : M.graph.E, badEdge e
  have hbad_fin : bad.Finite := (Set.finite_singleton _).union (Set.finite_iUnion hbadEdge_fin)
  have _ : Infinite C.toScheme := SimplyBranched.Deformation.infinite_smoothCurve C
  obtain ⟨y, hy_not⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff hbad_fin)
  have hy_ne_gen : y ≠ genericPoint C.toScheme := fun h => hy_not.2 (Or.inl h)
  have hy_not_node : ∀ e : M.graph.E, (M.norm.ν_v v).base y ≠ (M.norm.nodeIso e).1 := fun e h =>
    hy_not.2 (Or.inr (Set.mem_iUnion.mpr ⟨e, h⟩))
  have hy_closed : IsClosed ({y} : Set C.toScheme) :=
    SimplyBranched.Deformation.isClosed_singleton_of_ne_genericPoint C hy_ne_gen
  have _ : IsProper M.model.str := M.model.proper
  have _ : IsSeparated (Limits.pullback.snd M.model.str (closedPointMorph L)) := inferInstance
  have _ : IsProper (M.norm.ν_v v ≫ Limits.pullback.snd M.model.str (closedPointMorph L)) := by
    rw [M.norm.ν_v_over]; exact C.proper
  have _ : IsProper (M.norm.ν_v v) :=
    IsProper.of_comp (M.norm.ν_v v) (Limits.pullback.snd M.model.str (closedPointMorph L))
  have hx_closed : IsClosed ({(M.norm.ν_v v).base y} : Set M.specialFibre) := by
    rw [← Set.image_singleton]
    exact (M.norm.ν_v v).isClosedMap {y} hy_closed
  refine ⟨(M.norm.ν_v v).base y, hx_closed, ?_⟩
  rcases M.norm.specialFiberNodal.1 _ hx_closed with hsm | hnod
  · exact hsm
  · exfalso
    let e := M.norm.nodeIso.symm ⟨(M.norm.ν_v v).base y, hnod⟩
    have heq : (M.norm.nodeIso e).1 = (M.norm.ν_v v).base y :=
      congrArg Subtype.val (M.norm.nodeIso.apply_symm_apply _)
    exact hy_not_node e heq.symm

/-- `M.model.str` is locally of finite presentation (proper over the Noetherian DVR `𝒪_L`). -/
instance instLocallyOfFinitePresentationModelStr (M : SemistableModel p L H) :
    LocallyOfFinitePresentation M.model.str := by
  have _ : IsDiscreteValuationRing (normRingOfIntegers L) :=
    isDiscreteValuationRing_normRingOfIntegers p L
  have _ : IsNoetherianRing (normRingOfIntegers L) := inferInstance
  have _ : IsLocallyNoetherian (Spec (.of (normRingOfIntegers L))) := inferInstance
  have _ : IsProper M.model.str := M.model.proper
  exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance

/-- Existence of an `S.Rsh`-section `Spec Rsh ⟶ S.modelBaseChange M.model.str`. -/
theorem exists_section_modelBaseChange (S : StrictHenselizationDVR p L)
    (M : SemistableModel p L H) :
    ∃ σ : Spec (.of S.Rsh) ⟶ S.modelBaseChange M.model.str,
      σ ≫ Limits.pullback.snd M.model.str S.baseMorph = 𝟙 (Spec (.of S.Rsh)) := by
  obtain ⟨x, hx_closed, hx_smooth⟩ := exists_smoothClosedPoint_specialFibre M
  have _ : Flat M.model.str := M.model.flat
  obtain ⟨σ, _, hσ_snd, _, _, _⟩ :=
    S.exists_section_of_smoothPoint M.model.str x hx_closed hx_smooth
  exact ⟨σ, hσ_snd⟩

/-- Given an `S.Rsh`-section `σ` of `ℋ_R`, produce the corresponding `S.Lnr`-rational point of
`curveBaseChange H S.Lnr`. -/
def sectionToGenericFibre (S : StrictHenselizationDVR p L) (M : SemistableModel p L H)
    (σ : Spec (.of S.Rsh) ⟶ S.modelBaseChange M.model.str)
    (hσ : σ ≫ Limits.pullback.snd M.model.str S.baseMorph = 𝟙 (Spec (.of S.Rsh))) :
    Spec (.of S.Lnr) ⟶ curveBaseChange H S.Lnr :=
  Limits.pullback.lift
    (Spec.map (CommRingCat.ofHom (algebraMap S.Rsh S.Lnr)) ≫ σ)
    (𝟙 (Spec (.of S.Lnr)))
    (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]) ≫
  (genericFibreIsoRsh S M).hom

/-- `sectionToGenericFibre` is a section of `curveBaseChange H S.Lnr ⟶ Spec S.Lnr`. -/
lemma sectionToGenericFibre_snd (S : StrictHenselizationDVR p L) (M : SemistableModel p L H)
    (σ : Spec (.of S.Rsh) ⟶ S.modelBaseChange M.model.str)
    (hσ : σ ≫ Limits.pullback.snd M.model.str S.baseMorph = 𝟙 (Spec (.of S.Rsh))) :
    sectionToGenericFibre S M σ hσ ≫
        Limits.pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr))) =
      𝟙 (Spec (.of S.Lnr)) := by
  rw [sectionToGenericFibre, Category.assoc, genericFibreIsoRsh_hom_snd, Limits.pullback.lift_snd]

/-- `sectionToGenericFibre` followed by `genericFibreToModelBaseChange` agrees with
`Spec (Rsh → Lnr) ≫ σ`. -/
lemma sectionToGenericFibre_comp_genericFibre (S : StrictHenselizationDVR p L)
    (M : SemistableModel p L H)
    (σ : Spec (.of S.Rsh) ⟶ S.modelBaseChange M.model.str)
    (hσ : σ ≫ Limits.pullback.snd M.model.str S.baseMorph = 𝟙 (Spec (.of S.Rsh))) :
    sectionToGenericFibre S M σ hσ ≫ genericFibreToModelBaseChange S M =
      Spec.map (CommRingCat.ofHom (algebraMap S.Rsh S.Lnr)) ≫ σ := by
  rw [sectionToGenericFibre, genericFibreToModelBaseChange, Category.assoc,
    Iso.hom_inv_id_assoc, Limits.pullback.lift_fst]

end SmoothPointSection

/-! ## Section 2: Integrality, Normality, and Open-Immersion Injectivity on `H¹(ℋ_R, Λ)` -/

section ModelNormalityAndOpenInjection

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

/-- `curveBaseChange H F` is integral for any extension field `F / K`. -/
instance instIsIntegralCurveBaseChange (H : SmoothCurve K) (F : Type u) [Field F] [Algebra K F] :
    IsIntegral (curveBaseChange H F) := by
  have _ : IsIntegral (H.baseChange F).toScheme := SimplyBranched.smoothCurve_isIntegral (H.baseChange F)
  have e : curveBaseChange H F ≅ (H.baseChange F).toScheme := pullbackSymmetry _ _
  exact IsIntegral.of_isIso e.inv

/-- `S.modelBaseChange M.model.str` is locally Noetherian. -/
instance instIsLocallyNoetherianModelBaseChange (S : StrictHenselizationDVR p L)
    (M : SemistableModel p L H) :
    IsLocallyNoetherian (S.modelBaseChange M.model.str) := by
  have _ : IsNoetherianRing S.Rsh := inferInstance
  have _ : IsLocallyNoetherian (Spec (.of S.Rsh)) := inferInstance
  have _ : IsProper M.model.str := M.model.proper
  have _ : LocallyOfFiniteType (Limits.pullback.snd M.model.str S.baseMorph) := inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian (Limits.pullback.snd M.model.str S.baseMorph)

/-- Ring equivalence `F ≃+* I.ResidueField` for an integral domain `R` with fraction field `F`
and zero prime ideal `I = ⊥`. -/
def fractionFieldEquivBotResidueField {R F : Type u} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (I : Ideal R) [I.IsPrime] (hI_bot : I = ⊥) :
    F ≃+* I.ResidueField :=
  have hinj : Function.Injective (algebraMap R I.ResidueField) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    rw [Ideal.algebraMap_residueField_eq_zero, hI_bot, Ideal.mem_bot] at hr
    exact hr
  let φ_to : F →+* I.ResidueField := IsFractionRing.lift (A := R) (K := F) hinj
  let φ_from : I.ResidueField →+* F :=
    Ideal.ResidueField.lift I (algebraMap R F)
      (fun a ha => by rw [hI_bot, Ideal.mem_bot] at ha; simp [ha])
      (fun r hr => by
        have hr0 : r ≠ 0 := fun h0 => hr (by rw [h0, hI_bot]; exact Submodule.zero_mem _)
        exact isUnit_iff_ne_zero.mpr (by
          simpa only [map_zero] using (IsFractionRing.injective R F).ne hr0))
  have hLR : φ_from.comp φ_to = RingHom.id F :=
    IsLocalization.ringHom_ext (nonZeroDivisors R) <| RingHom.ext fun r =>
      (congrArg φ_from (IsFractionRing.lift_algebraMap hinj r)).trans
        (Ideal.ResidueField.lift_algebraMap I (algebraMap R F) _ _ r)
  have hRL : φ_to.comp φ_from = RingHom.id I.ResidueField :=
    Ideal.ResidueField.ringHom_ext <| RingHom.ext fun r =>
      (congrArg φ_to (Ideal.ResidueField.lift_algebraMap I (algebraMap R F) _ _ r)).trans
        (IsFractionRing.lift_algebraMap hinj r)
  RingEquiv.ofRingHom φ_to φ_from hRL hLR

lemma fractionFieldEquivBotResidueField_algebraMap {R F : Type u} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (I : Ideal R) [I.IsPrime] (hI_bot : I = ⊥) (r : R) :
    fractionFieldEquivBotResidueField (F := F) I hI_bot (algebraMap R F r) =
      algebraMap R I.ResidueField r := by
  have hinj : Function.Injective (algebraMap R I.ResidueField) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    rw [Ideal.algebraMap_residueField_eq_zero, hI_bot, Ideal.mem_bot] at ha
    exact ha
  dsimp only [fractionFieldEquivBotResidueField]
  exact IsFractionRing.lift_algebraMap (A := R) (K := F) hinj r

/-- For an integral domain `R` with fraction field `F`, the residue field of the generic point
of `Spec R` is canonically isomorphic to `F`, compatibly with `Spec F ⟶ Spec R`. -/
lemma exists_genericPoint_iso_fractionField (R F : Type u) [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] :
    ∃ e : Spec ((Spec (.of R)).residueField (genericPoint (Spec (.of R)))) ≅ Spec (.of F),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R F)) =
        (Spec (.of R)).fromSpecResidueField (genericPoint (Spec (.of R))) := by
  let R' : CommRingCat.{u} := .of R
  let η : Spec R' := genericPoint (Spec R')
  have _ : η.asIdeal.IsPrime := η.isPrime
  have hI_bot : η.asIdeal = ⊥ :=
    congrArg PrimeSpectrum.asIdeal (AlgebraicGeometry.genericPoint_eq_bot_of_affine R')
  let eFrac : F ≃+* η.asIdeal.ResidueField :=
    fractionFieldEquivBotResidueField (R := R') (F := F) η.asIdeal hI_bot
  let e : Spec ((Spec R').residueField η) ≅ Spec (.of F) :=
    Scheme.Spec.mapIso (Scheme.Spec.residueFieldIso R' η).symm.op ≪≫
      Scheme.Spec.mapIso eFrac.toCommRingCatIso.op
  refine ⟨e, ?_⟩
  have hring : CommRingCat.ofHom (algebraMap R' F) ≫ eFrac.toCommRingCatIso.hom =
      CommRingCat.ofHom (algebraMap R' η.asIdeal.ResidueField) :=
    CommRingCat.hom_ext (RingHom.ext fun r =>
      fractionFieldEquivBotResidueField_algebraMap (R := R') (F := F) η.asIdeal hI_bot r)
  have h1 : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R' F)) =
      Spec.map (Scheme.Spec.residueFieldIso R' η).inv ≫
        (Spec.map eFrac.toCommRingCatIso.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R' F))) :=
    Category.assoc _ _ _
  have h2 : Spec.map eFrac.toCommRingCatIso.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R' F)) =
      Spec.map (CommRingCat.ofHom (algebraMap R' η.asIdeal.ResidueField)) :=
    (Spec.map_comp (CommRingCat.ofHom (algebraMap R' F)) eFrac.toCommRingCatIso.hom).symm.trans
      (congrArg Spec.map hring)
  exact h1.trans ((congrArg (Spec.map (Scheme.Spec.residueFieldIso R' η).inv ≫ ·) h2).trans
    (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField R' η))

/-- The base-changed model `S.modelBaseChange M.model.str` is integral (Stacks Tag 0BCM). -/
instance instIsIntegralModelBaseChange (S : StrictHenselizationDVR p L)
    (M : SemistableModel p L H) :
    IsIntegral (S.modelBaseChange M.model.str) := by
  let strR := Limits.pullback.snd M.model.str S.baseMorph
  have _ : Flat M.model.str := M.model.flat
  have _ : Flat strR := inferInstance
  have _ : IsIntegral (Spec (.of S.Rsh)) := inferInstance
  let η : Spec (.of S.Rsh) := genericPoint (Spec (.of S.Rsh))
  obtain ⟨hη_iso, hη_comm⟩ := exists_genericPoint_iso_fractionField S.Rsh S.Lnr
  let eFib : strR.fiber η ≅ curveBaseChange H S.Lnr :=
    pullbackMapIso (Iso.refl _) hη_iso (Iso.refl _) (by simp [strR])
      (by rw [Iso.refl_hom, Category.comp_id]; exact hη_comm.symm) ≪≫ genericFibreIsoRsh S M
  have _ : IsIntegral (strR.fiber η) := IsIntegral.of_isIso eFib.inv
  exact AlgebraicGeometry.isIntegral_of_flat_of_isIntegral_genericFiber strR

/-- `M.model.ℋ` is a normal scheme. -/
instance instIsNormalModelH (M : SemistableModel p L H) : IsNormal M.model.ℋ := by
  have _ : IsIntegral M.model.ℋ := M.model.integral
  refine (AlgebraicGeometry.isNormal_iff_stalk_normal M.model.ℋ).mpr fun x =>
    ⟨inferInstance, M.model.normal x⟩

/-- Normality of a scheme transports along an isomorphism. -/
lemma isNormal_of_iso_scheme {X Y : Scheme.{u}} (e : X ≅ Y) [IsNormal Y] : IsNormal X := by
  refine (AlgebraicGeometry.isNormal_iff_stalk_normal X).mpr fun x => ?_
  let r : Y.presheaf.stalk (e.hom x) ≃+* X.presheaf.stalk x :=
    (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv
  have _ : IsDomain (Y.presheaf.stalk (e.hom x)) := IsNormal.stalk_isDomain (e.hom x)
  have _ : IsIntegrallyClosed (Y.presheaf.stalk (e.hom x)) := IsNormal.stalk_normal (e.hom x)
  have _ : IsDomain (X.presheaf.stalk x) :=
    MulEquiv.isDomain (Y.presheaf.stalk (e.hom x)) r.symm.toMulEquiv
  exact ⟨inferInstance, IsIntegrallyClosed.of_equiv r⟩

/-- The spectrum of a normal ring is a normal scheme. -/
lemma isNormal_spec_of_isNormalRing {A : Type u} [CommRing A] (hA : IsNormalRing A) :
    IsNormal (Spec (.of A)) := by
  refine ((AlgebraicGeometry.isNormal_tfae (Spec (.of A))).out 3 1).mp ?_
  refine ⟨PUnit.{u + 1}, fun _ => ⟨⊤, isAffineOpen_top (Spec (.of A))⟩,
    TopologicalSpace.IsOpenCover.mk (by simp), fun _ => ?_⟩
  exact IsNormalRing.congr (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv hA

/-- `S.modelBaseChange M.model.str` is a normal scheme (ind-étale base change of affine opens). -/
instance instIsNormalModelBaseChange (S : StrictHenselizationDVR p L)
    (M : SemistableModel p L H) :
    IsNormal (S.modelBaseChange M.model.str) := by
  let 𝒪 := normRingOfIntegers L
  let ℋ := M.model.ℋ
  let ℋ_R := S.modelBaseChange M.model.str
  let p₁ : ℋ_R ⟶ ℋ := Limits.pullback.fst M.model.str S.baseMorph
  have hind : (CommAlgCat.etale.{u} 𝒪).ind.{u} (CommAlgCat.of 𝒪 S.Rsh) :=
    IsLocalRing.IsHenselization.ind_etale_of_universe_le (R := 𝒪) (L := residueAlgCl L) (Rh := S.Rsh)
  let 𝒰 := ℋ.affineOpenCover
  refine AlgebraicGeometry.isNormal_of_openCover (𝒰.openCover.pullback₁ p₁) fun i => ?_
  let B : CommRingCat.{u} := 𝒰.X i
  have hnormX : IsNormal (Spec B) := by
    have _ : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
    let U : ℋ.Opens := (𝒰.f i).opensRange
    have _ : IsNormal U.toScheme := AlgebraicGeometry.isNormal_open U
    exact isNormal_of_iso_scheme (𝒰.f i).isoOpensRange
  have hall : ∀ U : (Spec B).affineOpens, IsNormalRing Γ(Spec B, U) :=
    ((AlgebraicGeometry.isNormal_tfae (Spec B)).out 1 2).mp hnormX
  have hnormB : IsNormalRing B :=
    IsNormalRing.congr (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv
      (hall ⟨⊤, isAffineOpen_top (Spec B)⟩)
  let φ_i : CommRingCat.of 𝒪 ⟶ B := Spec.preimage (𝒰.f i ≫ M.model.str)
  let _ : Algebra 𝒪 B := φ_i.hom.toAlgebra
  have hnormTens : IsNormalRing (B ⊗[𝒪] S.Rsh) :=
    isNormalRing_tensorProduct_of_ind_etale B hnormB hind
  have hfac : 𝒰.f i ≫ M.model.str =
      Spec.map (CommRingCat.ofHom (algebraMap 𝒪 B)) := by
    rw [← Spec.map_preimage (𝒰.f i ≫ M.model.str)]
    rfl
  let e1 : (𝒰.openCover.pullback₁ p₁).X i ≅
      Limits.pullback (𝒰.f i ≫ M.model.str) S.baseMorph :=
    pullbackSymmetry _ _ ≪≫
      pullbackRightPullbackFstIso M.model.str S.baseMorph (𝒰.f i)
  let e2 : Limits.pullback (𝒰.f i ≫ M.model.str) S.baseMorph ≅
      Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 B)))
        (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 S.Rsh))) :=
    Limits.pullback.congrHom hfac rfl
  let e3 : Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 B)))
        (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 S.Rsh))) ≅
      Spec (.of (B ⊗[𝒪] S.Rsh)) :=
    pullbackSpecIso 𝒪 B S.Rsh
  have _ : IsNormal (Spec (.of (B ⊗[𝒪] S.Rsh))) := isNormal_spec_of_isNormalRing hnormTens
  exact isNormal_of_iso_scheme (e1 ≪≫ e2 ≪≫ e3)

/-- On an integral scheme, the stalk at any non-generic point is not a field. -/
lemma not_isField_stalk_of_ne_genericPoint {X : Scheme.{u}} [IsIntegral X]
    {x : X} (hx : x ≠ genericPoint X) : ¬ IsField (X.presheaf.stalk x) := by
  intro hf
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have _ : Nonempty U := ⟨⟨x, hxU⟩⟩
  have _ : IsDomain Γ(X, U) := IsIntegral.component_integral U
  let p := hU.primeIdealOf ⟨x, hxU⟩
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have _ : IsLocalization.AtPrime (X.presheaf.stalk x) p.asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  let e : Localization.AtPrime p.asIdeal ≃+* X.presheaf.stalk x :=
    (IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
      (X.presheaf.stalk x)).toRingEquiv
  have hf' : IsField (Localization.AtPrime p.asIdeal) :=
    { exists_pair_ne := ⟨e.symm 0, e.symm 1, fun h => by
        have h1 := congrArg e h
        simp only [RingEquiv.apply_symm_apply] at h1
        have _ : Nontrivial (X.presheaf.stalk x) := hf.nontrivial
        exact zero_ne_one h1⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {a} ha => by
        obtain ⟨b, hb⟩ := hf.mul_inv_cancel fun h0 =>
          ha (e.injective (h0.trans (map_zero e).symm))
        exact ⟨e.symm b, e.injective (by rw [map_mul, RingEquiv.apply_symm_apply, map_one, hb])⟩ }
  have hmax_bot : IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal) = ⊥ :=
    IsLocalRing.isField_iff_maximalIdeal_eq.mp hf'
  have hp_bot : p.asIdeal = ⊥ := by
    ext a
    simp only [Ideal.mem_bot]
    constructor
    · intro ha
      have hmem : algebraMap Γ(X, U) (Localization.AtPrime p.asIdeal) a ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal) := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ ha
      rw [hmax_bot, Ideal.mem_bot] at hmem
      exact IsLocalization.injective (Localization.AtPrime p.asIdeal)
        p.asIdeal.primeCompl_le_nonZeroDivisors (hmem.trans (map_zero _).symm)
    · rintro rfl; exact Submodule.zero_mem _
  have hgenU : genericPoint X ∈ U :=
    (genericPoint_specializes x).mem_open U.isOpen hxU
  have hgen_le : (hU.primeIdealOf ⟨genericPoint X, hgenU⟩).asIdeal ≤ p.asIdeal := by
    have hsp : hU.primeIdealOf ⟨genericPoint X, hgenU⟩ ⤳ p := by
      refine hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp ?_
      rw [hU.fromSpec_primeIdealOf ⟨genericPoint X, hgenU⟩, hU.fromSpec_primeIdealOf ⟨x, hxU⟩]
      exact genericPoint_specializes x
    exact (PrimeSpectrum.le_iff_specializes _ _).mpr hsp
  have heq_p : hU.primeIdealOf ⟨genericPoint X, hgenU⟩ = p :=
    PrimeSpectrum.ext (le_antisymm hgen_le (by rw [hp_bot]; exact bot_le))
  have hx_eq : genericPoint X = x := by
    have h1 := congrArg hU.fromSpec heq_p
    simpa only [p, hU.fromSpec_primeIdealOf] using h1
  exact hx hx_eq.symm

/-- Base change of finite étale covers along the generic fibre inclusion
`genericFibreToModelBaseChange S M : curveBaseChange H S.Lnr ⟶ ℋ_R` is fully faithful. -/
theorem fullyFaithful_finiteEtaleBaseChange_genericFibre (S : StrictHenselizationDVR p L)
    (M : SemistableModel p L H) :
    Nonempty (finiteEtaleBaseChange (genericFibreToModelBaseChange S M)).FullyFaithful := by
  let ℋ_R := S.modelBaseChange M.model.str
  have _ : IsIntegral ℋ_R := instIsIntegralModelBaseChange S M
  have _ : IsNormal ℋ_R := instIsNormalModelBaseChange S M
  have _ : IsLocallyNoetherian ℋ_R := instIsLocallyNoetherianModelBaseChange S M
  let j := genericFibreToModelBaseChange S M
  let U : ℋ_R.Opens := j.opensRange
  have hU_nonempty : (U : Set ℋ_R).Nonempty := by
    obtain ⟨y⟩ := (inferInstance : Nonempty (curveBaseChange H S.Lnr))
    exact ⟨j y, y, rfl⟩
  have hU_dense : Dense (U : Set ℋ_R) := U.isOpen.dense hU_nonempty
  have hgenU : genericPoint ℋ_R ∈ U :=
    ((genericPoint_spec ℋ_R).mem_open_set_iff U.isOpen).mpr (by simpa only [Set.univ_inter] using hU_nonempty)
  have hconn : ∀ x : ℋ_R, x ∉ U →
      IsConnectedPuncturedStrictHenselization (ℋ_R.presheaf.stalk x) := fun x hx => by
    have hx_ne : x ≠ genericPoint ℋ_R := fun h => hx (h ▸ hgenU)
    have _ : IsDomain (ℋ_R.presheaf.stalk x) := IsNormal.stalk_isDomain x
    have _ : IsIntegrallyClosed (ℋ_R.presheaf.stalk x) := IsNormal.stalk_normal x
    exact AlgebraicGeometry.isConnectedPuncturedStrictHenselization_of_isIntegrallyClosed
      (ℋ_R.presheaf.stalk x) (not_isField_stalk_of_ne_genericPoint hx_ne)
  obtain ⟨hffU⟩ := AlgebraicGeometry.fullyFaithful_finiteEtaleBaseChange_of_dense_of_isLocallyNoetherian
    ℋ_R U hU_dense hconn
  let e := j.isoOpensRange
  have hfac : j = e.hom ≫ U.ι := j.isoOpensRange_hom_ι.symm
  let natIso : finiteEtaleBaseChange j ≅ finiteEtaleBaseChange U.ι ⋙ finiteEtaleBaseChange e.hom :=
    finiteEtaleBaseChangeComp e.hom U.ι j hfac
  have _ : (finiteEtaleBaseChange e.hom).IsEquivalence :=
    AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso e.hom
  exact ⟨(hffU.comp (Functor.asEquivalence (finiteEtaleBaseChange e.hom)).fullyFaithfulFunctor).ofIso
    natIso.symm⟩

/-- Restriction `H¹(ℋ_R, Λ) → H¹(H_{S.Lnr}, Λ)` along `genericFibreToModelBaseChange S M`
is injective for any finite coefficient ring `Λ`. -/
theorem injective_genericFibre_etaleRestriction (S : StrictHenselizationDVR p L)
    (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] [Finite Λ] :
    Function.Injective (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1}
      (genericFibreToModelBaseChange S M)
      (etaleConstSheaf (S.modelBaseChange M.model.str) Λ) 1) := by
  obtain ⟨hff⟩ := fullyFaithful_finiteEtaleBaseChange_genericFibre S M
  have _ : (finiteEtaleBaseChange (genericFibreToModelBaseChange S M)).Full := hff.full
  have _ : (finiteEtaleBaseChange (genericFibreToModelBaseChange S M)).Faithful := hff.faithful
  have _ : Finite (AddCommGrpCat.of (ULift.{u + 1, 0} Λ)) := inferInstanceAs (Finite (ULift Λ))
  exact Stacks.EtaleCohomology.injective_etaleCohomologyRestrictionMap_constantSheaf_one
    (genericFibreToModelBaseChange S M) (AddCommGrpCat.of (ULift.{u + 1, 0} Λ))

end ModelNormalityAndOpenInjection

/-! ## Section 3: Vanishing on `Spec S.Rsh` and Kummer + Tag 0CC5 Injectivity on `H_{S.Lnr}` -/

section KummerPicardInjectivity

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

/-- First étale cohomology of the strictly henselian base `Spec S.Rsh` vanishes. -/
theorem subsingleton_etaleH1_specRsh (S : StrictHenselizationDVR p L)
    (Λ : Type) [CommRing Λ] :
    Subsingleton (etaleH1 (Spec (.of S.Rsh)) Λ) :=
  @Stacks.StrictlyHenselian.subsingleton_etaleCohomology_smallEtaleTopology
    S.Rsh _ (instStrictlyHenselianLocalRingRsh S) _ _ 1 le_rfl

/-- For a prime `ℓ ≠ p`, `ℓ ^ n` is invertible in `S.Rsh`. -/
theorem isUnit_primePow_Rsh (S : StrictHenselizationDVR p L) {ℓ : ℕ} [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) (n : ℕ) : IsUnit ((ℓ ^ n : ℕ) : S.Rsh) := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  intro h0
  have h1 : ((ℓ ^ n : ℕ) : residueAlgCl L) = 0 := by
    have h2 := congrArg S.resEquiv h0
    simpa only [map_natCast, map_zero] using h2
  have _ : CharP (residueAlgCl L) p := charP_residueAlgCl p L
  have hdvd : p ∣ ℓ ^ n := (CharP.cast_eq_zero_iff (residueAlgCl L) p (ℓ ^ n)).mp h1
  exact hpℓ ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime)
    (Fact.out : ℓ.Prime)).mp ((Fact.out : p.Prime).dvd_of_dvd_pow hdvd))

/-- Global sections of `curveBaseChange H S.Lnr` agree with `S.Lnr` via any `S.Lnr`-rational point. -/
lemma appTop_comp_section_eq_id (S : StrictHenselizationDVR p L) (H : SmoothCurve K)
    (σ_η : Spec (.of S.Lnr) ⟶ curveBaseChange H S.Lnr)
    (hσ_η : σ_η ≫ Limits.pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr))) =
      𝟙 (Spec (.of S.Lnr))) :
    σ_η.appTop ≫
        (Limits.pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr)))).appTop =
      𝟙 Γ(curveBaseChange H S.Lnr, ⊤) := by
  let X := curveBaseChange H S.Lnr
  let f_η : X ⟶ Spec (.of S.Lnr) :=
    Limits.pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr)))
  have _ : IsProper H.str := H.proper
  have _ : IsProper f_η := inferInstance
  let _ : Algebra S.Lnr Γ(X, ⊤) :=
    ((Scheme.ΓSpecIso (.of S.Lnr)).inv ≫ f_η.appTop).hom.toAlgebra
  have _ : Module.Finite S.Lnr Γ(X, ⊤) :=
    Stacks.AlgebraicGeometry.ProperSectionsGeom.moduleFinite_globalSections_of_isProper S.Lnr f_η
  have _ : Algebra.IsIntegral S.Lnr Γ(X, ⊤) := Algebra.IsIntegral.of_finite S.Lnr _
  have _ : Nonempty (⊤ : X.Opens) := ⟨⟨σ_η.base (IsLocalRing.closedPoint S.Lnr), trivial⟩⟩
  have _ : IsDomain Γ(X, ⊤) := IsIntegral.component_integral ⊤
  have hfield : IsField Γ(X, ⊤) :=
    (Algebra.IsIntegral.isField_iff_isField (R := S.Lnr) (S := Γ(X, ⊤))
      (algebraMap S.Lnr Γ(X, ⊤)).injective).mp (Field.toIsField S.Lnr)
  let _ : Field Γ(X, ⊤) := hfield.toField
  have _ : Nonempty (⊤ : (Spec (.of S.Lnr)).Opens) :=
    ⟨⟨IsLocalRing.closedPoint S.Lnr, trivial⟩⟩
  have _ : IsDomain Γ(Spec (.of S.Lnr), ⊤) := IsIntegral.component_integral ⊤
  have hret : f_η.appTop ≫ σ_η.appTop = 𝟙 Γ(Spec (.of S.Lnr), ⊤) := by
    rw [← Scheme.Hom.comp_appTop, hσ_η, Scheme.Hom.id_appTop]
  have hinj : Function.Injective σ_η.appTop.hom := RingHom.injective σ_η.appTop.hom
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply hinj
  change (f_η.appTop ≫ σ_η.appTop).hom (σ_η.appTop.hom a) = σ_η.appTop.hom a
  rw [hret]
  rfl

/-- Action of pullback on `H⁰(-, 𝐆_m)` read on global units via `Sheaf.H.equiv₀`. -/
lemma equiv₀_multiplicative_pullback {A B : Scheme.{u}} (g : B ⟶ A)
    (w : Sheaf.H.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} A) 0)
    (a : (Γ(A, ⊤))ˣ)
    (ha : Sheaf.H.equiv₀.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} A)
        (Stacks.EtaleCohomology.isTerminalEtaleMkId A) w =
      Stacks.Kummer.ofUnit.{u, 0} a) :
    Sheaf.H.equiv₀.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} B)
        (Stacks.EtaleCohomology.isTerminalEtaleMkId B)
        (Sheaf.H.map.{u + 1} (Stacks.Kummer.multiplicativeInverseImageComparison.{u, 0} g) 0
          (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} g _ 0 w)) =
      Stacks.Kummer.ofUnit.{u, 0} (Units.map g.appTop.hom.toMonoidHom a) := by
  let hTA := Stacks.EtaleCohomology.isTerminalEtaleMkId A
  rw [← Sheaf.H.equiv₀_naturality,
    Stacks.EtaleCohomology.equiv₀_etaleCohomologyRestrictionMap_zero, ha]
  let t := (hTA.isTerminalObj (Stacks.EtaleCohomology.smallEtaleBaseChange g)).from
    (Scheme.Etale.mk (𝟙 B))
  have hnat := ConcreteCategory.congr_hom
    ((Stacks.Kummer.multiplicativeInverseImageComparison.{u, 0} g).hom.naturality t.op)
    (((Stacks.EtaleCohomology.etaleAbelianInverseImageDirectImageAdj.{u, 0} g).unit.app
      (Stacks.Kummer.multiplicativeSheaf.{u, 0} A)).hom.app (op (Scheme.Etale.mk (𝟙 A)))
      (Stacks.Kummer.ofUnit.{u, 0} a))
  refine hnat.trans ((congrArg (fun z => (Stacks.Kummer.multiplicativeSheaf.{u, 0} B).obj.map
      t.op z) (Stacks.Kummer.multiplicativeInverseImageComparison_app_ofUnit.{u, 0} g
      (Scheme.Etale.mk (𝟙 A)) a)).trans ((Stacks.Kummer.map_ofUnit _ _).trans ?_))
  congr 1
  apply Units.ext
  have h1 : t.left ≫ Limits.pullback.snd (Scheme.Etale.mk (𝟙 A)).hom g = 𝟙 B :=
    MorphismProperty.Over.w t
  have hc : Limits.pullback.fst (Scheme.Etale.mk (𝟙 A)).hom g =
      Limits.pullback.snd (Scheme.Etale.mk (𝟙 A)).hom g ≫ g :=
    (Category.comp_id _).symm.trans Limits.pullback.condition
  have hm : t.left ≫ Limits.pullback.fst (Scheme.Etale.mk (𝟙 A)).hom g = g :=
    (congrArg (t.left ≫ ·) hc).trans
      ((Category.assoc t.left _ g).symm.trans ((congrArg (· ≫ g) h1).trans (Category.id_comp g)))
  have happ : (Limits.pullback.fst (Scheme.Etale.mk (𝟙 A)).hom g).appTop ≫ t.left.appTop =
      g.appTop :=
    (Scheme.Hom.comp_appTop t.left _).symm.trans (congrArg Scheme.Hom.appTop hm)
  exact congrArg (fun φ : Γ(A, ⊤) ⟶ Γ(B, ⊤) => φ.hom a.1) happ

/-- Pullback of `H⁰(-, 𝐆_m)` along `f_η` after `σ_η` is the identity on `curveBaseChange H S.Lnr`. -/
lemma h0Multiplicative_pullback_section_eq_self (S : StrictHenselizationDVR p L)
    (H : SmoothCurve K)
    (σ_η : Spec (.of S.Lnr) ⟶ curveBaseChange H S.Lnr)
    (hσ_η : σ_η ≫ Limits.pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr))) =
      𝟙 (Spec (.of S.Lnr)))
    (u : Sheaf.H.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} (curveBaseChange H S.Lnr)) 0) :
    let f_η := Limits.pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr)))
    Sheaf.H.map.{u + 1} (Stacks.Kummer.multiplicativeInverseImageComparison.{u, 0} f_η) 0
      (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} f_η _ 0
        (Sheaf.H.map.{u + 1} (Stacks.Kummer.multiplicativeInverseImageComparison.{u, 0} σ_η) 0
          (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} σ_η _ 0 u))) = u := by
  intro f_η
  let X := curveBaseChange H S.Lnr
  let hT_X := Stacks.EtaleCohomology.isTerminalEtaleMkId X
  apply (Sheaf.H.equiv₀.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} X) hT_X).injective
  obtain ⟨a, ha⟩ := Stacks.Kummer.ofUnit_surjective
    (Sheaf.H.equiv₀.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} X) hT_X u)
  have h1 := equiv₀_multiplicative_pullback σ_η u a ha.symm
  have h2 := equiv₀_multiplicative_pullback f_η _ (Units.map σ_η.appTop.hom.toMonoidHom a) h1
  refine h2.trans ?_
  rw [← ha]
  congr 1
  apply Units.ext
  change (σ_η.appTop ≫ f_η.appTop).hom a.1 = a.1
  rw [appTop_comp_section_eq_id S H σ_η hσ_η]
  rfl

/-- Tag 0CC5 Picard-vanishing step factored over abstract proper schemes over a field. -/
lemma h1RootsOfUnityToPicard_eq_zero_of_baseChange
    {k k' : Type u} [Field k] [Field k'] (φ : k →+* k')
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (g : Y ⟶ X) (e : Y ≅ Limits.pullback f (Spec.map (CommRingCat.ofHom φ)))
    (hg : g = e.hom ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom φ)))
    (m : ℕ) (β : Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} X m) 1)
    (hβ : Stacks.EtaleCohomology.rootsOfUnityPullbackMap.{u, 0, u + 1} g m 1 β = 0) :
    Stacks.Kummer.h1RootsOfUnityToPicard.{u + 1, 0, u} X m β = 0 := by
  have hpic_g : Stacks.Picard.schemePullbackClassHom g
      (Stacks.Kummer.h1RootsOfUnityToPicard.{u + 1, 0, u} X m β) = 0 := by
    rw [← Stacks.Kummer.h1RootsOfUnityToPicard_naturality, hβ, map_zero]
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have _ : QuasiSeparatedSpace X := AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated f
  have hfd : let _ := Stacks.AlgebraicGeometry.PicardBaseChange.globalSectionsAlgebra f;
      FiniteDimensional k Γ(X, ⊤) :=
    Stacks.AlgebraicGeometry.ProperSectionsGeom.moduleFinite_globalSections_of_isProper k f
  have hinj_pb :=
    Stacks.AlgebraicGeometry.PicardBaseChange.injective_picardPullback_of_finiteDimensional
      X φ f hfd
  have hfst_zero : Stacks.Picard.schemePullbackClassHom
      (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom φ)))
      (Stacks.Kummer.h1RootsOfUnityToPicard.{u + 1, 0, u} X m β) = 0 := by
    have hcomp : Stacks.Picard.schemePullbackClassHom e.inv
        (Stacks.Picard.schemePullbackClassHom g
          (Stacks.Kummer.h1RootsOfUnityToPicard.{u + 1, 0, u} X m β)) = 0 :=
      (congrArg (Stacks.Picard.schemePullbackClassHom e.inv) hpic_g).trans (map_zero _)
    have heq : e.inv ≫ g = Limits.pullback.fst f (Spec.map (CommRingCat.ofHom φ)) := by
      rw [hg, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hcomp' : Stacks.Picard.schemePullbackClass (e.inv ≫ g)
        (Stacks.Kummer.h1RootsOfUnityToPicard.{u + 1, 0, u} X m β) = 0 :=
      (Stacks.Picard.schemePullbackClass_comp e.inv g _).symm.trans hcomp
    exact heq ▸ hcomp'
  exact hinj_pb (hfst_zero.trans (map_zero _).symm)

/-- Kummer coboundary vanishing step factored over abstract schemes with a rational section. -/
lemma eq_zero_of_rootsOfUnity_picard_and_section
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 (Spec (.of k)))
    {m : ℕ} (hm0 : m ≠ 0)
    (hmX : IsUnit ((m : ℕ) : Γ(X, ⊤)))
    (hmS : IsUnit ((m : ℕ) : Γ(Spec (.of k), ⊤)))
    (h0_sec : ∀ u : Sheaf.H.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} X) 0,
      Sheaf.H.map.{u + 1} (Stacks.Kummer.multiplicativeInverseImageComparison.{u, 0} f) 0
        (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} f _ 0
          (Sheaf.H.map.{u + 1} (Stacks.Kummer.multiplicativeInverseImageComparison.{u, 0} σ) 0
            (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} σ _ 0 u))) = u)
    (β : Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} X m) 1)
    (hpic_zero : Stacks.Kummer.h1RootsOfUnityToPicard.{u + 1, 0, u} X m β = 0)
    (hβ_sec : Stacks.EtaleCohomology.rootsOfUnityPullbackMap.{u, 0, u + 1} σ m 1 β = 0) :
    β = 0 := by
  have hι_zero : Sheaf.H.map.{u + 1} (Stacks.Kummer.rootsOfUnityι.{u, 0} X m) 1 β = 0 :=
    (Stacks.Kummer.etaleH1MultiplicativeAddEquivPicard.{u + 1, 0, u} X).injective
      (hpic_zero.trans (map_zero _).symm)
  obtain ⟨u, hu⟩ := (Stacks.Kummer.mem_range_kummerδ_iff.{u + 1, u, 0} X hm0 hmX 0 β).mpr hι_zero
  let c : Sheaf.H.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} (Spec (.of k))) 0 :=
    Sheaf.H.map.{u + 1} (Stacks.Kummer.multiplicativeInverseImageComparison.{u, 0} σ) 0
      (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} σ _ 0 u)
  have hβ_pull : β = Stacks.EtaleCohomology.rootsOfUnityPullbackMap.{u, 0, u + 1} f m 1
      (Stacks.Kummer.kummerδ.{u + 1, u, 0} (Spec (.of k)) hm0 hmS 0 c) := by
    have hsq := Stacks.Kummer.etaleCohomologyRestrictionMap_kummerExtClass.{u, 0, u + 1}
      f hm0 hmS 0 1 rfl c
    rw [Stacks.EtaleCohomology.rootsOfUnityPullbackMap_apply]
    change β = Sheaf.H.map.{u + 1} (Stacks.Kummer.rootsOfUnityInverseImageComparison.{u, 0} f m) 1
      (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} f _ 1
        (c.comp (Stacks.Kummer.kummerSequence_shortExact.{u, 0} (Spec (.of k)) hm0 hmS).extClass rfl))
    rw [hsq]
    change β = Stacks.Kummer.kummerδ.{u + 1, u, 0} X hm0 hmX 0
      (Sheaf.H.map.{u + 1} (Stacks.Kummer.multiplicativeInverseImageComparison.{u, 0} f) 0
        (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} f _ 0 c))
    rw [h0_sec u, hu]
  let z := Stacks.Kummer.kummerδ.{u + 1, u, 0} (Spec (.of k)) hm0 hmS 0 c
  have h1 : Stacks.EtaleCohomology.rootsOfUnityPullbackMap.{u, 0, u + 1} (σ ≫ f) m 1 z = 0 := by
    rw [← Stacks.EtaleCohomology.rootsOfUnityPullbackMap_comp f σ (σ ≫ f) rfl m 1 z,
      ← hβ_pull, hβ_sec]
  have h2 : Stacks.EtaleCohomology.rootsOfUnityPullbackMap.{u, 0, u + 1} f m 1
      (Stacks.EtaleCohomology.rootsOfUnityPullbackMap.{u, 0, u + 1} (σ ≫ f) m 1 z) = 0 := by
    rw [h1, map_zero]
  rw [Stacks.EtaleCohomology.rootsOfUnityPullbackMap_comp (σ ≫ f) f f
    (by rw [hσ, Category.comp_id]) m 1 z] at h2
  exact hβ_pull.trans h2

/-- **Kummer + Tag 0CC5 injectivity on `H¹(H_{S.Lnr}, ℤ/ℓ^n)`**: any class in
`Ext¹(ℤ/ℓ^n, ℤ/ℓ^n)` on `curveBaseChange H S.Lnr` that vanishes on both `geomBaseChange H`
and an `S.Lnr`-rational point `σ_η` must be zero. -/
theorem eq_zero_of_constantExtRestriction_geom_and_section
    (S : StrictHenselizationDVR p L) (H : SmoothCurve K)
    {ℓ : ℕ} [Fact ℓ.Prime] (hpℓ : p ≠ ℓ) (n : ℕ)
    (σ_η : Spec (.of S.Lnr) ⟶ curveBaseChange H S.Lnr)
    (hσ_η : σ_η ≫ Limits.pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr))) =
      𝟙 (Spec (.of S.Lnr)))
    (e : Abelian.Ext.{u + 1}
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
        (curveBaseChange H S.Lnr).smallEtaleTopology)
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
        (curveBaseChange H S.Lnr).smallEtaleTopology) 1)
    (hgeom : Stacks.EtaleCohomology.constantExtRestriction (ZMod (ℓ ^ n))
      (geomBaseChangeToLnr S H) 1 e = 0)
    (hsec : Stacks.EtaleCohomology.constantExtRestriction (ZMod (ℓ ^ n)) σ_η 1 e = 0) :
    e = 0 := by
  let m := ℓ ^ n
  have hm0 : m ≠ 0 := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero
  let X := curveBaseChange H S.Lnr
  let f_η : X ⟶ Spec (.of S.Lnr) :=
    Limits.pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr)))
  have _ : IsProper H.str := H.proper
  have _ : IsProper f_η := inferInstance
  have _ : StrictlyHenselianLocalRing S.Rsh := instStrictlyHenselianLocalRingRsh S
  have hmR : IsUnit (m : S.Rsh) := isUnit_primePow_Rsh S hpℓ n
  obtain ⟨ζR, hζR, hsepR⟩ :=
    Stacks.Kummer.OverRing.exists_separated_root_of_henselianLocalRing S.Rsh hmR
  let ζ : S.Lnr := algebraMap S.Rsh S.Lnr ζR
  have hζ : ζ ^ m = 1 := by rw [← map_pow, hζR, map_one]
  have hsep : ∀ i : ℕ, 0 < i → i < m → IsUnit (1 - ζ ^ i) := fun i hi0 him => by
    have hu := (hsepR i hi0 him).map (algebraMap S.Rsh S.Lnr)
    simpa only [map_sub, map_one, map_pow] using hu
  have hmL : IsUnit (m : S.Lnr) := by
    simpa only [map_natCast] using hmR.map (algebraMap S.Rsh S.Lnr)
  have hmX : IsUnit ((m : ℕ) : Γ(X, ⊤)) := by
    simpa only [map_natCast] using hmL.map ((Scheme.ΓSpecIso (.of S.Lnr)).inv ≫ f_η.appTop).hom
  have hmS : IsUnit ((m : ℕ) : Γ(Spec (.of S.Lnr), ⊤)) := by
    simpa only [map_natCast] using hmL.map (Scheme.ΓSpecIso (.of S.Lnr)).inv.hom
  let ιX := Stacks.EtaleCohomology.OverRing.etaleModuleConstantUnderlyingIso hζ hm0 hsep hmL f_η
  let β : Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} X m) 1 :=
    Sheaf.H.map.{u + 1} ιX.hom 1 (Stacks.EtaleCohomology.extForgetSheafH (ZMod m) X _ 1 e)
  have hβ_geom : Stacks.EtaleCohomology.rootsOfUnityPullbackMap.{u, 0, u + 1}
      (geomBaseChangeToLnr S H) m 1 β = 0 := by
    have htw := Stacks.EtaleCohomology.OverRing.rootsOfUnityPullbackMap_extForgetSheafH
      hζ hm0 hsep hmL f_η (geomBaseChangeToLnr S H ≫ f_η) (geomBaseChangeToLnr S H)
      (RingHom.id S.Lnr) 1
      (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]) (by simp) e
    rw [hgeom, map_zero, map_zero, smul_zero] at htw
    exact htw
  have hβ_sec : Stacks.EtaleCohomology.rootsOfUnityPullbackMap.{u, 0, u + 1} σ_η m 1 β = 0 := by
    have htw := Stacks.EtaleCohomology.OverRing.rootsOfUnityPullbackMap_extForgetSheafH
      hζ hm0 hsep hmL f_η (𝟙 (Spec (.of S.Lnr))) σ_η
      (RingHom.id S.Lnr) 1 (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]; exact hσ_η)
      (by simp) e
    rw [hsec, map_zero, map_zero, smul_zero] at htw
    exact htw
  have hpic_zero : Stacks.Kummer.h1RootsOfUnityToPicard.{u + 1, 0, u} X m β = 0 :=
    h1RootsOfUnityToPicard_eq_zero_of_baseChange (embedLnrToAlgCl S).toRingHom f_η
      (geomBaseChangeToLnr S H) (geomBaseChangeIsoPullbackLnr S H)
      (geomBaseChangeToLnr_eq_iso_fst S H) m β hβ_geom
  have hβ_zero : β = 0 :=
    eq_zero_of_rootsOfUnity_picard_and_section f_η σ_η hσ_η hm0 hmX hmS
      (h0Multiplicative_pullback_section_eq_self S H σ_η hσ_η) β hpic_zero hβ_sec
  have hfor_zero : Stacks.EtaleCohomology.extForgetSheafH (ZMod m) X _ 1 e = 0 := by
    have hinv := congrArg (Sheaf.H.map.{u + 1} ιX.inv 1) hβ_zero
    rw [map_zero, ← Sheaf.H.map_comp_apply, ιX.hom_inv_id, Sheaf.H.map_id_apply] at hinv
    exact hinv
  exact (Stacks.EtaleCohomology.extForgetSheafH_bijective (ZMod m) X 1 _).1
    (hfor_zero.trans (map_zero _).symm)

end KummerPicardInjectivity

end SimplyBranched.Conductors.DDMM
