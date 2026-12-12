/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HerbrandSurjectivity
public import SimplyBranched.Conductors.DDMM.SemistableModelDef
public import SimplyBranched.Conductors.DDMM.StrictlyHenselianBase
public import Mathlib.RingTheory.Henselian
public import StacksFrontier.AlgebraicGeometry.Models.Basic
public import StacksFrontier.RingTheory.Henselian.EtaleLifting.IndEtale

/-!
# Base-Change Geometry over `S.Rsh` and Strict-Henselization Lifting of Inertia

For a semistable model `M : SemistableModel p L H` over `𝒪_L` and a strict henselization
`S : StrictHenselizationDVR p L`:
1. Base-change geometry over `S.Rsh`: cartesian square `isPullback_specialFibreToBaseChange`,
   generic-fibre identification `genericFibreIsoRsh : genericFibreRsh S M ≅ curveBaseChange H S.Lnr`,
   open immersion `genericFibreToModelBaseChange : curveBaseChange H S.Lnr ⟶ ℋ_R`,
   `geomBaseChangeToLnr : geomBaseChange H ⟶ curveBaseChange H S.Lnr`, and
   `geomFibreToModelBaseChange : geomBaseChange H ⟶ ℋ_R`.
2. Henselianity of `normRingOfIntegers (NormedAlgCl K)`, unique ind-étale lifting
   `indEtaleLiftHom`, unique inertia lift `liftInertiaToRsh : S.Rsh ≃+* S.Rsh`, compatibility
   `embedAlgCl_liftInertiaToLnr` for `σ₀ ∈ absWildInertia p K`, and the commuting model
   automorphism `autModelBaseChange : ℋ_R ≅ ℋ_R`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched SimplyBranched.WildConductor
open scoped Polynomial TensorProduct IntermediateField

universe u

/-! ## Section 1: Base-Change Geometry over `S.Rsh` -/

section BaseChangeGeometry

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

/-- `S.Rsh` is a strictly henselian local ring (henselian local with algebraically closed
residue field). -/
instance instStrictlyHenselianLocalRingRsh (S : StrictHenselizationDVR p L) :
    StrictlyHenselianLocalRing S.Rsh :=
  StrictlyHenselianLocalRing.mk

/-- `S.closedPointToRsh` sends the unique point of `Spec k̄` to the closed point of `Spec Rsh`. -/
theorem closedPointToRsh_apply_default (S : StrictHenselizationDVR p L) :
    S.closedPointToRsh (default : Spec (.of (residueAlgCl L))) =
      IsLocalRing.closedPoint S.Rsh := by
  let φ : S.Rsh →+* residueAlgCl L :=
    S.resEquiv.toRingHom.comp (IsLocalRing.residue S.Rsh)
  have _ : IsLocalHom φ := by
    have _ : IsLocalHom S.resEquiv.toRingHom := IsLocalHom.of_surjective _ S.resEquiv.surjective
    have _ : IsLocalHom (IsLocalRing.residue S.Rsh) :=
      IsLocalHom.of_surjective _ IsLocalRing.residue_surjective
    exact RingHom.isLocalHom_comp _ _
  have hdef : (default : Spec (.of (residueAlgCl L))) =
      IsLocalRing.closedPoint (residueAlgCl L) := Subsingleton.elim _ _
  rw [hdef]
  exact IsLocalRing.comap_closedPoint φ

/-- The defining cartesian square of the special fibre inside `S.modelBaseChange M.model.str`. -/
theorem isPullback_specialFibreToBaseChange (S : StrictHenselizationDVR p L)
    (M : SemistableModel p L H) :
    IsPullback (S.specialFibreToBaseChange M.model.str)
      (Limits.pullback.snd M.model.str (closedPointMorph L))
      (Limits.pullback.snd M.model.str S.baseMorph) S.closedPointToRsh := by
  have hbig : IsPullback (S.specialFibreToBaseChange M.model.str ≫
        Limits.pullback.fst M.model.str S.baseMorph)
      (Limits.pullback.snd M.model.str (closedPointMorph L))
      M.model.str (S.closedPointToRsh ≫ S.baseMorph) := by
    rw [S.closedPointToRsh_comp_baseMorph, StrictHenselizationDVR.specialFibreToBaseChange,
      Limits.pullback.lift_fst]
    exact IsPullback.of_hasPullback M.model.str (closedPointMorph L)
  have hcomm : S.specialFibreToBaseChange M.model.str ≫
        Limits.pullback.snd M.model.str S.baseMorph =
      Limits.pullback.snd M.model.str (closedPointMorph L) ≫ S.closedPointToRsh := by
    rw [StrictHenselizationDVR.specialFibreToBaseChange, Limits.pullback.lift_snd]
  exact IsPullback.of_right hbig hcomm (IsPullback.of_hasPullback M.model.str S.baseMorph)

/-- Canonical `K`-algebra equivalence `NormedAlgCl K ≃ₐ[K] AlgebraicClosure K`. -/
def normedAlgClToAlgCl (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] :
    NormedAlgCl K ≃ₐ[K] AlgebraicClosure K where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- `K`-algebra embedding `S.Lnr →ₐ[K] AlgebraicClosure K` induced by `S.embedAlgClK`. -/
def embedLnrToAlgCl (S : StrictHenselizationDVR p L) : S.Lnr →ₐ[K] AlgebraicClosure K :=
  (normedAlgClToAlgCl K).toAlgHom.comp S.embedAlgClK

/-- Generic fibre of `S.modelBaseChange M.model.str` over `Spec S.Lnr`. -/
abbrev genericFibreRsh (S : StrictHenselizationDVR p L) (M : SemistableModel p L H) : Scheme.{u} :=
  Limits.pullback (Limits.pullback.snd M.model.str S.baseMorph)
    (Spec.map (CommRingCat.ofHom (algebraMap S.Rsh S.Lnr)))

/-- Ring-map commutativity `Spec (Rsh → Lnr) ≫ Spec (𝒪_L → Rsh) = Spec (L → Lnr) ≫ Spec (𝒪_L → L)`. -/
lemma specMap_Rsh_Lnr_comp (S : StrictHenselizationDVR p L) :
    Spec.map (CommRingCat.ofHom (algebraMap S.Rsh S.Lnr)) ≫ S.baseMorph =
      Spec.map (CommRingCat.ofHom (algebraMap L S.Lnr)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L)) := by
  rw [StrictHenselizationDVR.baseMorph, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext r
  exact IsScalarTower.algebraMap_apply (normRingOfIntegers L) L S.Lnr r

/-- Ring-map commutativity `Spec (L → Lnr) ≫ Spec (K → L) = Spec (K → Lnr)`. -/
lemma specMap_L_Lnr_comp (S : StrictHenselizationDVR p L) :
    Spec.map (CommRingCat.ofHom (algebraMap L S.Lnr)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- Functorial isomorphism of pullbacks from isomorphisms of the legs. -/
def pullbackMapIso {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Scheme.{u}}
    {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) (eZ : Z₁ ≅ Z₂)
    (hf : f₁ ≫ eZ.hom = eX.hom ≫ f₂) (hg : g₁ ≫ eZ.hom = eY.hom ≫ g₂) :
    Limits.pullback f₁ g₁ ≅ Limits.pullback f₂ g₂ where
  hom := Limits.pullback.map f₁ g₁ f₂ g₂ eX.hom eY.hom eZ.hom hf hg
  inv := Limits.pullback.map f₂ g₂ f₁ g₁ eX.inv eY.inv eZ.inv
    (by rw [Iso.eq_inv_comp, ← Category.assoc, ← hf, Category.assoc, Iso.hom_inv_id, Category.comp_id])
    (by rw [Iso.eq_inv_comp, ← Category.assoc, ← hg, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  hom_inv_id := by
    apply Limits.pullback.hom_ext
    · simp
    · simp
  inv_hom_id := by
    apply Limits.pullback.hom_ext
    · simp
    · simp

/-- Identification of the generic fibre of `ℋ_R` over `Spec S.Lnr` with `curveBaseChange H S.Lnr`. -/
def genericFibreIsoRsh (S : StrictHenselizationDVR p L) (M : SemistableModel p L H) :
    genericFibreRsh S M ≅ curveBaseChange H S.Lnr :=
  let iOL := Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))
  let iKL := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let iLLnr := Spec.map (CommRingCat.ofHom (algebraMap L S.Lnr))
  let iRshLnr := Spec.map (CommRingCat.ofHom (algebraMap S.Rsh S.Lnr))
  let e1 : genericFibreRsh S M ≅ Limits.pullback M.model.str (iRshLnr ≫ S.baseMorph) :=
    pullbackLeftPullbackSndIso M.model.str S.baseMorph iRshLnr
  let e2 : Limits.pullback M.model.str (iRshLnr ≫ S.baseMorph) ≅
      Limits.pullback M.model.str (iLLnr ≫ iOL) :=
    Limits.pullback.congrHom rfl (specMap_Rsh_Lnr_comp S)
  let e3 : Limits.pullback M.model.str (iLLnr ≫ iOL) ≅
      Limits.pullback (Limits.pullback.snd M.model.str iOL) iLLnr :=
    (pullbackLeftPullbackSndIso M.model.str iOL iLLnr).symm
  let e4 : Limits.pullback (Limits.pullback.snd M.model.str iOL) iLLnr ≅
      Limits.pullback (Limits.pullback.snd H.str iKL) iLLnr :=
    pullbackMapIso M.model.genericIso (Iso.refl _) (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id]; exact M.model.genericIso_over.symm) (by simp)
  let e5 : Limits.pullback (Limits.pullback.snd H.str iKL) iLLnr ≅
      Limits.pullback H.str (iLLnr ≫ iKL) :=
    pullbackLeftPullbackSndIso H.str iKL iLLnr
  let e6 : Limits.pullback H.str (iLLnr ≫ iKL) ≅ curveBaseChange H S.Lnr :=
    Limits.pullback.congrHom rfl (specMap_L_Lnr_comp S)
  e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5 ≪≫ e6

/-- `genericFibreIsoRsh` commutes with the structure projections to `Spec S.Lnr`. -/
lemma genericFibreIsoRsh_hom_snd (S : StrictHenselizationDVR p L) (M : SemistableModel p L H) :
    (genericFibreIsoRsh S M).hom ≫
        Limits.pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr))) =
      Limits.pullback.snd (Limits.pullback.snd M.model.str S.baseMorph)
        (Spec.map (CommRingCat.ofHom (algebraMap S.Rsh S.Lnr))) := by
  dsimp only [genericFibreIsoRsh, pullbackMapIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Limits.pullback.congrHom_hom, Limits.pullback.map_snd,
    pullbackLeftPullbackSndIso_hom_snd, pullbackLeftPullbackSndIso_inv_snd_snd,
    Iso.refl_hom, Category.comp_id]

/-- `genericFibreIsoRsh.inv` commutes with the structure projections to `Spec S.Lnr`. -/
lemma genericFibreIsoRsh_inv_snd (S : StrictHenselizationDVR p L) (M : SemistableModel p L H) :
    (genericFibreIsoRsh S M).inv ≫
        Limits.pullback.snd (Limits.pullback.snd M.model.str S.baseMorph)
          (Spec.map (CommRingCat.ofHom (algebraMap S.Rsh S.Lnr))) =
      Limits.pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr))) := by
  rw [← genericFibreIsoRsh_hom_snd S M, Iso.inv_hom_id_assoc]

/-- Canonical morphism `curveBaseChange H S.Lnr ⟶ S.modelBaseChange M.model.str` identifying
`H_{S.Lnr}` with the open generic fibre of `ℋ_R`. -/
def genericFibreToModelBaseChange (S : StrictHenselizationDVR p L)
    (M : SemistableModel p L H) :
    curveBaseChange H S.Lnr ⟶ S.modelBaseChange M.model.str :=
  (genericFibreIsoRsh S M).inv ≫
    Limits.pullback.fst (Limits.pullback.snd M.model.str S.baseMorph)
      (Spec.map (CommRingCat.ofHom (algebraMap S.Rsh S.Lnr)))

/-- `genericFibreToModelBaseChange` is an open immersion. -/
instance instIsOpenImmersionGenericFibreToModelBaseChange (S : StrictHenselizationDVR p L)
    (M : SemistableModel p L H) :
    IsOpenImmersion (genericFibreToModelBaseChange S M) := by
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap S.Rsh S.Lnr))) :=
    Stacks.Models.genericFiberSpec_isOpenImmersion
  dsimp only [genericFibreToModelBaseChange]
  infer_instance

/-- Base projection formula for `genericFibreToModelBaseChange`. -/
lemma genericFibreToModelBaseChange_snd (S : StrictHenselizationDVR p L)
    (M : SemistableModel p L H) :
    genericFibreToModelBaseChange S M ≫ Limits.pullback.snd M.model.str S.baseMorph =
      Limits.pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S.Rsh S.Lnr)) := by
  rw [genericFibreToModelBaseChange, Category.assoc, Limits.pullback.condition,
    ← Category.assoc, genericFibreIsoRsh_inv_snd]

/-- Canonical projection `curveBaseChange H S.Lnr ⟶ curveBaseChange H L`. -/
def curveBaseChangeLnrToL (S : StrictHenselizationDVR p L) (H : SmoothCurve K) :
    curveBaseChange H S.Lnr ⟶ curveBaseChange H L :=
  Limits.pullback.map H.str _ H.str _ (𝟙 H.toScheme)
    (Spec.map (CommRingCat.ofHom (algebraMap L S.Lnr))) (𝟙 _) (by simp)
    (by rw [Category.comp_id, specMap_L_Lnr_comp])

/-- First projection of `genericFibreToModelBaseChange` into `M.model.ℋ`. -/
lemma genericFibreToModelBaseChange_fst (S : StrictHenselizationDVR p L)
    (M : SemistableModel p L H) :
    genericFibreToModelBaseChange S M ≫ Limits.pullback.fst M.model.str S.baseMorph =
      curveBaseChangeLnrToL S H ≫ M.model.genericIso.inv ≫
        Limits.pullback.fst M.model.str
          (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))) := by
  let iKL := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let iLLnr := Spec.map (CommRingCat.ofHom (algebraMap L S.Lnr))
  dsimp only [genericFibreToModelBaseChange, genericFibreIsoRsh, pullbackMapIso, Iso.trans_inv,
    Iso.symm_inv]
  simp only [Category.assoc, pullbackLeftPullbackSndIso_inv_fst,
    Limits.pullback.congrHom_inv, Limits.pullback.map_fst_assoc, Limits.pullback.map_fst,
    pullbackLeftPullbackSndIso_hom_fst, Category.comp_id]
  have h1 : Limits.pullback.map H.str (Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr)))
        H.str (iLLnr ≫ iKL) (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
        (by simp [iLLnr, iKL, specMap_L_Lnr_comp]) ≫
      (pullbackLeftPullbackSndIso H.str iKL iLLnr).inv ≫
      Limits.pullback.fst (Limits.pullback.snd H.str iKL) iLLnr =
      curveBaseChangeLnrToL S H := by
    apply Limits.pullback.hom_ext
    · dsimp only [iKL, iLLnr, curveBaseChangeLnrToL]
      simp only [Category.assoc, pullbackLeftPullbackSndIso_inv_fst,
        Limits.pullback.map_fst, Category.comp_id]
    · dsimp only [iKL, iLLnr, curveBaseChangeLnrToL]
      simp only [Category.assoc, pullbackLeftPullbackSndIso_inv_fst_snd,
        Limits.pullback.map_snd_assoc, Limits.pullback.map_snd, Category.id_comp]
  simpa only [Category.assoc] using
    congrArg (· ≫ M.model.genericIso.inv ≫ Limits.pullback.fst M.model.str
      (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L)))) h1

/-- Base-change morphism `geomBaseChange H ⟶ curveBaseChange H S.Lnr` along `embedLnrToAlgCl S`. -/
def geomBaseChangeToLnr (S : StrictHenselizationDVR p L) (H : SmoothCurve K) :
    geomBaseChange H ⟶ curveBaseChange H S.Lnr :=
  Limits.pullback.map H.str
    (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    H.str
    (Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr)))
    (𝟙 H.toScheme)
    (Spec.map (CommRingCat.ofHom (embedLnrToAlgCl S).toRingHom)) (𝟙 _) (by simp)
    (by
      rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; ext x; exact ((embedLnrToAlgCl S).commutes x).symm)

/-- `geomBaseChange H` is the pullback of `curveBaseChange H S.Lnr ⟶ Spec S.Lnr` along
`Spec (embedLnrToAlgCl S)`. -/
def geomBaseChangeIsoPullbackLnr (S : StrictHenselizationDVR p L) (H : SmoothCurve K) :
    geomBaseChange H ≅
      Limits.pullback
        (Limits.pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr))))
        (Spec.map (CommRingCat.ofHom (embedLnrToAlgCl S).toRingHom)) :=
  let iKLnr := Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr))
  let iLnrBar := Spec.map (CommRingCat.ofHom (embedLnrToAlgCl S).toRingHom)
  have hcomp : iLnrBar ≫ iKLnr = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext x; exact (embedLnrToAlgCl S).commutes x
  (Limits.pullback.congrHom rfl hcomp.symm) ≪≫ (pullbackLeftPullbackSndIso H.str iKLnr iLnrBar).symm

set_option backward.isDefEq.respectTransparency false in
/-- `geomBaseChangeToLnr` factors through `geomBaseChangeIsoPullbackLnr` and `pullback.fst`. -/
lemma geomBaseChangeToLnr_eq_iso_fst (S : StrictHenselizationDVR p L) (H : SmoothCurve K) :
    geomBaseChangeToLnr S H =
      (geomBaseChangeIsoPullbackLnr S H).hom ≫
        Limits.pullback.fst
          (Limits.pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr))))
          (Spec.map (CommRingCat.ofHom (embedLnrToAlgCl S).toRingHom)) := by
  apply Limits.pullback.hom_ext
  · dsimp only [geomBaseChange, geomBaseChangeToLnr, geomBaseChangeIsoPullbackLnr]
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
      pullbackLeftPullbackSndIso_inv_fst, Limits.pullback.congrHom_hom,
      Limits.pullback.map_fst, Limits.pullback.map_fst, Category.comp_id]
  · dsimp only [geomBaseChange, geomBaseChangeToLnr, geomBaseChangeIsoPullbackLnr]
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
      pullbackLeftPullbackSndIso_inv_fst_snd, Limits.pullback.congrHom_hom,
      Limits.pullback.map_snd_assoc, Limits.pullback.map_snd, Category.id_comp]

/-- Canonical morphism `geomBaseChange H ⟶ S.modelBaseChange M.model.str` from the geometric
generic fibre into the strictly henselian base-changed semistable model. -/
def geomFibreToModelBaseChange (S : StrictHenselizationDVR p L) (M : SemistableModel p L H) :
    geomBaseChange H ⟶ S.modelBaseChange M.model.str :=
  geomBaseChangeToLnr S H ≫ genericFibreToModelBaseChange S M

end BaseChangeGeometry

/-! ## Section 2: Strict-Henselization Lifting of Inertia and Model Automorphism `autModelBaseChange` -/

section StrictHenselizationGaloisLift

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

/-- Every root in `NormedAlgCl K` of a monic polynomial over `normRingOfIntegers (NormedAlgCl K)`
has norm at most `1`. -/
lemma norm_le_one_of_root_monic_int (f : (normRingOfIntegers (NormedAlgCl K))[X])
    (hf : f.Monic) {r : NormedAlgCl K}
    (hr : (f.map (algebraMap (normRingOfIntegers (NormedAlgCl K)) (NormedAlgCl K))).eval r = 0) :
    ‖r‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  let d := f.natDegree
  have hpos : 0 < ‖r‖ := lt_trans zero_lt_one hgt
  have hsum_eq : r ^ d = - ∑ i ∈ Finset.range d,
      ((f.coeff i : normRingOfIntegers (NormedAlgCl K)) : NormedAlgCl K) * r ^ i := by
    have hev : (f.map (algebraMap (normRingOfIntegers (NormedAlgCl K)) (NormedAlgCl K))).eval r =
        ∑ i ∈ Finset.range (d + 1),
          ((f.coeff i : normRingOfIntegers (NormedAlgCl K)) : NormedAlgCl K) * r ^ i := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le
        (Nat.lt_succ_self d))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_map]; rfl
    rw [hev, Finset.sum_range_succ, hf.coeff_natDegree] at hr
    change (∑ i ∈ Finset.range d,
      ((f.coeff i : normRingOfIntegers (NormedAlgCl K)) : NormedAlgCl K) * r ^ i) + 1 * r ^ d = 0 at hr
    rw [one_mul] at hr
    exact eq_neg_of_add_eq_zero_right hr
  have hle_sum : ‖r ^ d‖ ≤ ‖r‖ ^ (d - 1) := by
    rw [hsum_eq, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hpos.le _) fun i hi => ?_
    rw [norm_mul, norm_pow]
    have hi_le : i ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
    have hci : ‖((f.coeff i : normRingOfIntegers (NormedAlgCl K)) : NormedAlgCl K)‖ ≤ 1 :=
      mem_normRingOfIntegers_iff.mp (f.coeff i).2
    calc ‖((f.coeff i : normRingOfIntegers (NormedAlgCl K)) : NormedAlgCl K)‖ * ‖r‖ ^ i
        ≤ 1 * ‖r‖ ^ i := mul_le_mul_of_nonneg_right hci (pow_nonneg hpos.le _)
      _ = ‖r‖ ^ i := one_mul _
      _ ≤ ‖r‖ ^ (d - 1) := pow_le_pow_right₀ hgt.le hi_le
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    rw [hd_eq, Finset.range_zero, Finset.sum_empty, neg_zero, pow_zero] at hsum_eq
    exact one_ne_zero hsum_eq
  rw [norm_pow] at hle_sum
  have hstrict : ‖r‖ ^ (d - 1) < ‖r‖ ^ d := by
    have : ‖r‖ ^ (d - 1) * 1 < ‖r‖ ^ (d - 1) * ‖r‖ :=
      mul_lt_mul_of_pos_left hgt (pow_pos hpos _)
    simpa only [mul_one, ← pow_succ, Nat.sub_add_cancel hd_pos] using this
  exact not_lt.mpr hle_sum hstrict

/-- In a normed field, a multiset product of elements of norm `≥ 1` has norm `≥ 1`. -/
lemma norm_multiset_prod_ge_one {F : Type*} [NormedField F] (s : Multiset F)
    (hs : ∀ x ∈ s, (1 : ℝ) ≤ ‖x‖) : (1 : ℝ) ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (hs a (Multiset.mem_cons_self a t))
      (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))

/-- The valuation ring `normRingOfIntegers (NormedAlgCl K)` is a `HenselianLocalRing`. -/
theorem henselianLocalRing_normRingOfIntegers_algCl :
    HenselianLocalRing (normRingOfIntegers (NormedAlgCl K)) where
  is_henselian f hf a₀ hmem _ := by
    let 𝒪bar := normRingOfIntegers (NormedAlgCl K)
    let ι : 𝒪bar →+* NormedAlgCl K := algebraMap 𝒪bar (NormedAlgCl K)
    let F : (NormedAlgCl K)[X] := f.map ι
    have hF_monic : F.Monic := hf.map ι
    have hroot_int : ∀ r ∈ F.roots, ‖r‖ ≤ 1 := fun r hr =>
      norm_le_one_of_root_monic_int f hf ((Polynomial.mem_roots hF_monic.ne_zero).mp hr)
    have hprod_eval : F.eval (a₀ : NormedAlgCl K) =
        (F.roots.map ((a₀ : NormedAlgCl K) - ·)).prod :=
      (IsAlgClosed.splits F).eval_eq_prod_roots_of_monic hF_monic (a₀ : NormedAlgCl K)
    have heval_lt : ‖F.eval (a₀ : NormedAlgCl K)‖ < 1 := by
      have h1 : F.eval (ι a₀) = ι (f.eval a₀) := Polynomial.eval_map_apply ι a₀
      change ‖F.eval (ι a₀)‖ < 1
      rw [h1]
      exact mem_maximalIdeal_normRingOfIntegers_iff.mp hmem
    have hex : ∃ r ∈ F.roots, ‖(a₀ : NormedAlgCl K) - r‖ < 1 := by
      by_contra hall
      push Not at hall
      have hge : (1 : ℝ) ≤ ‖(F.roots.map ((a₀ : NormedAlgCl K) - ·)).prod‖ :=
        norm_multiset_prod_ge_one _ fun x hx => by
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
          exact hall r hr
      rw [hprod_eval] at heval_lt
      exact not_lt.mpr hge heval_lt
    obtain ⟨r, hr_mem, hr_lt⟩ := hex
    let r' : 𝒪bar := ⟨r, mem_normRingOfIntegers_iff.mpr (hroot_int r hr_mem)⟩
    refine ⟨r', ?_, ?_⟩
    · apply Subtype.ext
      have h1 : F.eval (ι r') = ι (f.eval r') := Polynomial.eval_map_apply ι r'
      change ι (f.eval r') = 0
      rw [← h1]
      exact (Polynomial.mem_roots hF_monic.ne_zero).mp hr_mem
    · rw [mem_maximalIdeal_normRingOfIntegers_iff]
      change ‖r - (a₀ : NormedAlgCl K)‖ < 1
      rwa [norm_sub_rev]

/-- View an element of `Field.absoluteGaloisGroup K` as an automorphism of `NormedAlgCl K`. -/
def absGalToNormed (σ₀ : Field.absoluteGaloisGroup K) : NormedAlgCl K ≃ₐ[K] NormedAlgCl K where
  toRingEquiv := σ₀.toRingEquiv
  commutes' := σ₀.commutes

/-- Every element of `absWildInertia p K` acts trivially modulo `𝔪_{K̄}` on
`normRingOfIntegers (NormedAlgCl K)`. -/
theorem absWildInertia_sub_mem_maximalIdeal (σ₀ : Field.absoluteGaloisGroup K)
    (hσ₀ : σ₀ ∈ absWildInertia p K) (y : normRingOfIntegers (NormedAlgCl K)) :
    galRingEquiv (absGalToNormed σ₀) y - y ∈
      IsLocalRing.maximalIdeal (normRingOfIntegers (NormedAlgCl K)) := by
  have halg : IsAlgebraic K (y : NormedAlgCl K) := Algebra.IsAlgebraic.isAlgebraic _
  have _ : FiniteDimensional K K⟮(y : NormedAlgCl K)⟯ :=
    IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have _ : Normal K (NormedAlgCl K) := ⟨fun _ => IsAlgClosed.splits _⟩
  let M : IntermediateField K (NormedAlgCl K) :=
    IntermediateField.normalClosure K K⟮(y : NormedAlgCl K)⟯ (NormedAlgCl K)
  have _ : FiniteDimensional K M := normalClosure.is_finiteDimensional K K⟮(y : NormedAlgCl K)⟯ (NormedAlgCl K)
  have _ : Normal K M := normalClosure.normal K K⟮(y : NormedAlgCl K)⟯ (NormedAlgCl K)
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have _ : IsGalois K M := IsGalois.mk
  have hwild : absGalRestrictNormed M σ₀ ∈ wildInertiaSubgroup p K M := by
    rw [← (absUpperRamificationGroup_restrict_eq p M).2.2]
    exact Subgroup.mem_map_of_mem _ hσ₀
  have hinert : absGalRestrictNormed M σ₀ ∈ inertiaSubgroup p K M :=
    (wildToInertia ⟨absGalRestrictNormed M σ₀, hwild⟩).2
  have hyM : (y : NormedAlgCl K) ∈ M :=
    IntermediateField.le_normalClosure K⟮(y : NormedAlgCl K)⟯
      (IntermediateField.mem_adjoin_simple_self K (y : NormedAlgCl K))
  let yM : normRingOfIntegers M := ⟨⟨(y : NormedAlgCl K), hyM⟩, mem_normRingOfIntegers_iff.mpr
    (mem_normRingOfIntegers_iff.mp y.2)⟩
  have hres : IsLocalRing.residue (normRingOfIntegers M)
        (galRingEquiv (absGalRestrictNormed M σ₀) yM) =
      IsLocalRing.residue (normRingOfIntegers M) yM :=
    (mem_lowerRamificationGroup_zero_iff (absGalRestrictNormed M σ₀)).mp hinert yM
  have hmem : galRingEquiv (absGalRestrictNormed M σ₀) yM - yM ∈
      IsLocalRing.maximalIdeal (normRingOfIntegers M) :=
    (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, hres, sub_self])
  have hlt : ‖(absGalRestrictNormed M σ₀) yM.1 - yM.1‖ < 1 :=
    mem_maximalIdeal_normRingOfIntegers_iff.mp hmem
  rw [mem_maximalIdeal_normRingOfIntegers_iff]
  have _ : IsScalarTower K M (NormedAlgCl K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hact : ((absGalRestrictNormed M σ₀) yM.1 : NormedAlgCl K) = absGalToNormed σ₀ (y : NormedAlgCl K) :=
    AlgEquiv.restrictNormal_commutes (absGalToNormed σ₀) M yM.1
  change ‖absGalToNormed σ₀ (y : NormedAlgCl K) - (y : NormedAlgCl K)‖ < 1
  rw [← hact]
  exact hlt

/-- Every element of `inertiaSubgroup p K L` acts trivially on the residue field of `𝒪_L`. -/
lemma galRingEquiv_inertia_residue_eq {L : IntermediateField K (NormedAlgCl K)}
    [FiniteDimensional K L] (σ : inertiaSubgroup p K L) (r : normRingOfIntegers L) :
    IsLocalRing.residue (normRingOfIntegers L) (galRingEquiv σ.1 r) =
      IsLocalRing.residue (normRingOfIntegers L) r :=
  (mem_lowerRamificationGroup_zero_iff σ.1).mp σ.2 r

/-- Canonical equivalence `(IsLocalRing.maximalIdeal A).ResidueField →+* IsLocalRing.ResidueField A`. -/
def maximalIdealResidueFieldToResidueField (A : Type u) [CommRing A] [IsLocalRing A] :
    (IsLocalRing.maximalIdeal A).ResidueField →+* IsLocalRing.ResidueField A :=
  Ideal.ResidueField.lift (IsLocalRing.maximalIdeal A) (IsLocalRing.residue A)
    (fun _ hx => (IsLocalRing.residue_eq_zero_iff _).mpr hx)
    (fun _ hx => isUnit_iff_ne_zero.mpr ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr
      (IsLocalRing.notMem_maximalIdeal.mp hx)))

@[simp]
lemma maximalIdealResidueFieldToResidueField_algebraMap (A : Type u) [CommRing A] [IsLocalRing A]
    (a : A) :
    maximalIdealResidueFieldToResidueField A
        (algebraMap A (IsLocalRing.maximalIdeal A).ResidueField a) =
      IsLocalRing.residue A a :=
  Ideal.ResidueField.lift_algebraMap _ _ _ _ a

/-- Existence and uniqueness of a local ring hom `A →+* T` lifting a residue datum along an
ind-étale `𝒪`-algebra `A` into a henselian local ring `T` (wrapping Stacks Tag 08HR without
introducing conflicting `Algebra 𝒪 T` instances at call sites). -/
theorem existsUnique_indEtaleLiftHom {𝒪 A T : Type u} [CommRing 𝒪] [CommRing A] [CommRing T]
    [IsLocalRing 𝒪] [IsLocalRing A] [HenselianLocalRing T]
    [Algebra 𝒪 A] [IsLocalHom (algebraMap 𝒪 A)]
    (hA : (CommAlgCat.etale.{u} 𝒪).ind.{u} (CommAlgCat.of 𝒪 (ULift.{u} A)))
    (φ_base : 𝒪 →+* T) [IsLocalHom φ_base]
    (τ : (IsLocalRing.maximalIdeal A).ResidueField →+* IsLocalRing.ResidueField T)
    (hτ : ∀ r : 𝒪,
      τ (algebraMap A (IsLocalRing.maximalIdeal A).ResidueField (algebraMap 𝒪 A r)) =
        IsLocalRing.residue T (φ_base r)) :
    ∃! f : A →+* T,
      (∀ r : 𝒪, f (algebraMap 𝒪 A r) = φ_base r) ∧
      IsLocalRing.maximalIdeal A = (IsLocalRing.maximalIdeal T).comap f ∧
      (∀ x : A, IsLocalRing.residue T (f x) =
        τ (algebraMap A (IsLocalRing.maximalIdeal A).ResidueField x)) := by
  let _ : Algebra 𝒪 T := φ_base.toAlgebra
  have hp : IsLocalRing.maximalIdeal 𝒪 =
      (IsLocalRing.maximalIdeal T).comap (algebraMap 𝒪 T) :=
    (IsLocalRing.maximalIdeal_comap φ_base).symm
  have hpq : IsLocalRing.maximalIdeal 𝒪 =
      (IsLocalRing.maximalIdeal A).comap (algebraMap 𝒪 A) :=
    (IsLocalRing.maximalIdeal_comap (algebraMap 𝒪 A)).symm
  have hτ_eq : τ.comp (Stacks.Henselian.EtaleLifting.residueFieldMapFib
        (IsLocalRing.maximalIdeal 𝒪) (IsLocalRing.maximalIdeal A) hpq) =
      Stacks.Henselian.EtaleLifting.residueFieldMapBase (IsLocalRing.maximalIdeal 𝒪) hp := by
    apply Ideal.ResidueField.ringHom_ext
    ext r
    simp only [RingHom.comp_apply, Stacks.Henselian.EtaleLifting.residueFieldMapFib_algebraMap,
      Stacks.Henselian.EtaleLifting.residueFieldMapBase_algebraMap]
    exact hτ r
  let g : A →ₐ[𝒪] T :=
    Stacks.Henselian.EtaleLifting.algHom hA (IsLocalRing.maximalIdeal 𝒪) hp
      (IsLocalRing.maximalIdeal A) hpq τ hτ_eq
  have hspec := Stacks.Henselian.EtaleLifting.algHom_spec hA (IsLocalRing.maximalIdeal 𝒪) hp
    (IsLocalRing.maximalIdeal A) hpq τ hτ_eq
  refine ⟨g.toRingHom, ⟨fun r => g.commutes r, hspec.1, fun x => (RingHom.congr_fun hspec.2 x).symm⟩, ?_⟩
  rintro f ⟨hf_base, hf_comap, hf_res⟩
  let fA : A →ₐ[𝒪] T := { toRingHom := f, commutes' := hf_base }
  have hfeq : fA = g := Stacks.Henselian.EtaleLifting.algHom_unique hA
    (IsLocalRing.maximalIdeal 𝒪) hp (IsLocalRing.maximalIdeal A) hpq τ hτ_eq fA
    ⟨hf_comap, RingHom.ext fun x => (hf_res x).symm⟩
  exact congrArg AlgHom.toRingHom hfeq

/-- Chosen lift of an inertia element `σ ∈ I(L/K)` to a ring endomorphism of `S.Rsh` inducing
the identity on `IsLocalRing.ResidueField S.Rsh`. -/
def liftInertiaHom {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    (S : StrictHenselizationDVR p L) (σ : inertiaSubgroup p K L) : S.Rsh →+* S.Rsh :=
  let 𝒪 := normRingOfIntegers L
  let φ_base : 𝒪 →+* S.Rsh := (algebraMap 𝒪 S.Rsh).comp (galRingEquiv σ.1).toRingHom
  have _ : IsLocalHom φ_base := by
    have _ : IsLocalHom (galRingEquiv σ.1).toRingHom :=
      IsLocalHom.of_surjective _ (galRingEquiv σ.1).surjective
    exact RingHom.isLocalHom_comp _ _
  let τ : (IsLocalRing.maximalIdeal S.Rsh).ResidueField →+* IsLocalRing.ResidueField S.Rsh :=
    maximalIdealResidueFieldToResidueField S.Rsh
  (existsUnique_indEtaleLiftHom
    (IsLocalRing.IsHenselization.ind_etale (R := 𝒪) (L := residueAlgCl L) (Rh := S.Rsh))
    φ_base τ fun r => by
      dsimp only [τ]
      rw [maximalIdealResidueFieldToResidueField_algebraMap]
      change IsLocalRing.residue S.Rsh (algebraMap 𝒪 S.Rsh r) =
        IsLocalRing.residue S.Rsh (algebraMap 𝒪 S.Rsh (galRingEquiv σ.1 r))
      apply S.resEquiv.injective
      rw [S.resEquiv_compat r, S.resEquiv_compat (galRingEquiv σ.1 r),
        galRingEquiv_inertia_residue_eq σ r]).exists.choose

/-- Defining properties of `liftInertiaHom S σ`. -/
lemma liftInertiaHom_spec {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    (S : StrictHenselizationDVR p L) (σ : inertiaSubgroup p K L) :
    (∀ r : normRingOfIntegers L,
      liftInertiaHom S σ (algebraMap (normRingOfIntegers L) S.Rsh r) =
        algebraMap (normRingOfIntegers L) S.Rsh (galRingEquiv σ.1 r)) ∧
    IsLocalRing.maximalIdeal S.Rsh = (IsLocalRing.maximalIdeal S.Rsh).comap (liftInertiaHom S σ) ∧
    (∀ x : S.Rsh, IsLocalRing.residue S.Rsh (liftInertiaHom S σ x) = IsLocalRing.residue S.Rsh x) := by
  let 𝒪 := normRingOfIntegers L
  let φ_base : 𝒪 →+* S.Rsh := (algebraMap 𝒪 S.Rsh).comp (galRingEquiv σ.1).toRingHom
  have _ : IsLocalHom φ_base := by
    have _ : IsLocalHom (galRingEquiv σ.1).toRingHom :=
      IsLocalHom.of_surjective _ (galRingEquiv σ.1).surjective
    exact RingHom.isLocalHom_comp _ _
  let τ : (IsLocalRing.maximalIdeal S.Rsh).ResidueField →+* IsLocalRing.ResidueField S.Rsh :=
    maximalIdealResidueFieldToResidueField S.Rsh
  have hspec := (existsUnique_indEtaleLiftHom
    (IsLocalRing.IsHenselization.ind_etale (R := 𝒪) (L := residueAlgCl L) (Rh := S.Rsh))
    φ_base τ fun r => by
      dsimp only [τ]
      rw [maximalIdealResidueFieldToResidueField_algebraMap]
      change IsLocalRing.residue S.Rsh (algebraMap 𝒪 S.Rsh r) =
        IsLocalRing.residue S.Rsh (algebraMap 𝒪 S.Rsh (galRingEquiv σ.1 r))
      apply S.resEquiv.injective
      rw [S.resEquiv_compat r, S.resEquiv_compat (galRingEquiv σ.1 r),
        galRingEquiv_inertia_residue_eq σ r]).exists.choose_spec
  dsimp only [liftInertiaHom]
  refine ⟨hspec.1, hspec.2.1, fun x => ?_⟩
  simpa only [τ, maximalIdealResidueFieldToResidueField_algebraMap] using hspec.2.2 x

/-- Composition of `liftInertiaHom` for `σ` and `σ⁻¹` is the identity on `S.Rsh`. -/
lemma liftInertiaHom_comp_inv {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    (S : StrictHenselizationDVR p L) (σ : inertiaSubgroup p K L) :
    (liftInertiaHom S σ).comp (liftInertiaHom S σ⁻¹) = RingHom.id S.Rsh := by
  let 𝒪 := normRingOfIntegers L
  let τ : (IsLocalRing.maximalIdeal S.Rsh).ResidueField →+* IsLocalRing.ResidueField S.Rsh :=
    maximalIdealResidueFieldToResidueField S.Rsh
  have huniq := existsUnique_indEtaleLiftHom
    (IsLocalRing.IsHenselization.ind_etale (R := 𝒪) (L := residueAlgCl L) (Rh := S.Rsh))
    (algebraMap 𝒪 S.Rsh) τ fun r => by
      dsimp only [τ]; rw [maximalIdealResidueFieldToResidueField_algebraMap]
  have hcomp_ok :
      (∀ r : 𝒪, ((liftInertiaHom S σ).comp (liftInertiaHom S σ⁻¹)) (algebraMap 𝒪 S.Rsh r) =
        algebraMap 𝒪 S.Rsh r) ∧
      IsLocalRing.maximalIdeal S.Rsh =
        (IsLocalRing.maximalIdeal S.Rsh).comap ((liftInertiaHom S σ).comp (liftInertiaHom S σ⁻¹)) ∧
      (∀ x : S.Rsh,
        IsLocalRing.residue S.Rsh (((liftInertiaHom S σ).comp (liftInertiaHom S σ⁻¹)) x) =
          τ (algebraMap S.Rsh (IsLocalRing.maximalIdeal S.Rsh).ResidueField x)) := by
    refine ⟨fun r => ?_, ?_, fun x => ?_⟩
    · rw [RingHom.comp_apply, (liftInertiaHom_spec S σ⁻¹).1, (liftInertiaHom_spec S σ).1]
      congr 1; apply Subtype.ext
      exact σ.1.apply_symm_apply (r : L)
    · rw [← Ideal.comap_comap, ← (liftInertiaHom_spec S σ).2.1, ← (liftInertiaHom_spec S σ⁻¹).2.1]
    · simp only [RingHom.comp_apply, (liftInertiaHom_spec S σ).2.2, (liftInertiaHom_spec S σ⁻¹).2.2,
        τ, maximalIdealResidueFieldToResidueField_algebraMap]
  have hid_ok :
      (∀ r : 𝒪, RingHom.id S.Rsh (algebraMap 𝒪 S.Rsh r) = algebraMap 𝒪 S.Rsh r) ∧
      IsLocalRing.maximalIdeal S.Rsh = (IsLocalRing.maximalIdeal S.Rsh).comap (RingHom.id S.Rsh) ∧
      (∀ x : S.Rsh, IsLocalRing.residue S.Rsh (RingHom.id S.Rsh x) =
        τ (algebraMap S.Rsh (IsLocalRing.maximalIdeal S.Rsh).ResidueField x)) :=
    ⟨fun _ => rfl, by simp, fun x => by simp [τ]⟩
  exact huniq.unique hcomp_ok hid_ok

/-- Unique lift of an inertia element `σ ∈ I(L/K)` to a ring automorphism `S.Rsh ≃+* S.Rsh`
acting trivially on `IsLocalRing.ResidueField S.Rsh`. -/
def liftInertiaToRsh {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    (S : StrictHenselizationDVR p L) (σ : inertiaSubgroup p K L) : S.Rsh ≃+* S.Rsh :=
  RingEquiv.ofRingHom (liftInertiaHom S σ) (liftInertiaHom S σ⁻¹)
    (liftInertiaHom_comp_inv S σ)
    (by simpa only [inv_inv] using liftInertiaHom_comp_inv S σ⁻¹)

/-- Fraction-field automorphism `S.Lnr ≃+* S.Lnr` induced by `liftInertiaToRsh S σ`. -/
def liftInertiaToLnr {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    (S : StrictHenselizationDVR p L) (σ : inertiaSubgroup p K L) : S.Lnr ≃+* S.Lnr :=
  IsFractionRing.ringEquivOfRingEquiv (liftInertiaToRsh S σ)

/-- `S.embedAlgCl` maps `S.Rsh` into `normRingOfIntegers (NormedAlgCl K)`. -/
def embedRshToAlgClInt {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    (S : StrictHenselizationDVR p L) : S.Rsh →+* normRingOfIntegers (NormedAlgCl K) where
  toFun x := ⟨S.embedAlgCl (algebraMap S.Rsh S.Lnr x), by
    rw [mem_normRingOfIntegers_iff]
    obtain ⟨q, hq_monic, hq_eval⟩ := S.isIntegral.isIntegral x
    let ιL : normRingOfIntegers L →+* normRingOfIntegers (NormedAlgCl K) := normRingOfIntegersMap
    refine norm_le_one_of_root_monic_int (q.map ιL) (hq_monic.map ιL) ?_
    rw [Polynomial.map_map]
    have hcomp : ((algebraMap (normRingOfIntegers (NormedAlgCl K)) (NormedAlgCl K)).comp ιL) =
        S.embedAlgCl.toRingHom.comp ((algebraMap S.Rsh S.Lnr).comp
          (algebraMap (normRingOfIntegers L) S.Rsh)) := by
      ext r
      change (r : NormedAlgCl K) = S.embedAlgCl (algebraMap (normRingOfIntegers L) S.Lnr r)
      rw [IsScalarTower.algebraMap_apply (normRingOfIntegers L) L S.Lnr, S.embedAlgCl_algebraMap_L]
      rfl
    have h1 : q.eval₂ ((algebraMap S.Rsh S.Lnr).comp (algebraMap (normRingOfIntegers L) S.Rsh))
        (algebraMap S.Rsh S.Lnr x) = 0 := by
      rw [← Polynomial.hom_eval₂, hq_eval, map_zero]
    rw [hcomp, ← Polynomial.eval₂_eq_eval_map]
    change q.eval₂ (S.embedAlgCl.toRingHom.comp _)
      (S.embedAlgCl.toRingHom (algebraMap S.Rsh S.Lnr x)) = 0
    rw [← Polynomial.hom_eval₂, h1, map_zero]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

/-- Underlying value of `embedRshToAlgClInt S x` in `NormedAlgCl K`. -/
lemma embedRshToAlgClInt_val {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    (S : StrictHenselizationDVR p L) (x : S.Rsh) :
    ((embedRshToAlgClInt S x : normRingOfIntegers (NormedAlgCl K)) : NormedAlgCl K) =
      S.embedAlgCl (algebraMap S.Rsh S.Lnr x) := rfl

/-- Underlying value of `galRingEquiv σ x`. -/
lemma galRingEquiv_val {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
    [NormedAlgebra K F] [Algebra.IsAlgebraic K F] (σ : F ≃ₐ[K] F)
    (x : normRingOfIntegers F) :
    ((galRingEquiv σ x : normRingOfIntegers F) : F) = σ (x : F) := rfl

/-- `embedRshToAlgClInt` is a local ring homomorphism. -/
lemma isLocalHom_embedRshToAlgClInt {L : IntermediateField K (NormedAlgCl K)}
    [FiniteDimensional K L] (S : StrictHenselizationDVR p L) :
    IsLocalHom (embedRshToAlgClInt S) := by
  have _ : IsDiscreteValuationRing (normRingOfIntegers L) :=
    isDiscreteValuationRing_normRingOfIntegers p L
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (R := normRingOfIntegers L)
  have hmax : IsLocalRing.maximalIdeal S.Rsh =
      Ideal.span {algebraMap (normRingOfIntegers L) S.Rsh ϖ} :=
    S.maximalIdeal_eq_span_uniformizer hϖ
  have hϖ_lt : ‖(ϖ : NormedAlgCl K)‖ < 1 := by
    have h1 : ϖ ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) :=
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ) ▸
        Ideal.subset_span (Set.mem_singleton ϖ)
    exact mem_maximalIdeal_normRingOfIntegers_iff.mp h1
  refine ((IsLocalRing.local_hom_TFAE (embedRshToAlgClInt S)).out 3 1).mp ?_
  rw [hmax, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
    mem_maximalIdeal_normRingOfIntegers_iff]
  change ‖S.embedAlgCl (algebraMap S.Rsh S.Lnr (algebraMap (normRingOfIntegers L) S.Rsh ϖ))‖ < 1
  rw [← IsScalarTower.algebraMap_apply (normRingOfIntegers L) S.Rsh S.Lnr,
    IsScalarTower.algebraMap_apply (normRingOfIntegers L) L S.Lnr, S.embedAlgCl_algebraMap_L]
  exact hϖ_lt

/-- Compatibility of `S.embedAlgCl` with `liftInertiaToLnr` for `σ₀ ∈ absWildInertia p K`:
`S.embedAlgCl (liftInertiaToLnr S σ_L x) = σ₀ (S.embedAlgCl x)`. -/
theorem embedAlgCl_liftInertiaToLnr {L : IntermediateField K (NormedAlgCl K)}
    [FiniteDimensional K L] [IsGalois K L]
    (S : StrictHenselizationDVR p L) (σ₀ : Field.absoluteGaloisGroup K)
    (hσ₀ : σ₀ ∈ absWildInertia p K) :
    let hwild : absGalRestrictNormed L σ₀ ∈ wildInertiaSubgroup p K L := by
      rw [← (absUpperRamificationGroup_restrict_eq p L).2.2]
      exact Subgroup.mem_map_of_mem _ hσ₀
    let σ_L : inertiaSubgroup p K L := wildToInertia ⟨absGalRestrictNormed L σ₀, hwild⟩
    ∀ x : S.Lnr, S.embedAlgCl (liftInertiaToLnr S σ_L x) = absGalToNormed σ₀ (S.embedAlgCl x) := by
  intro hwild σ_L
  let 𝒪 := normRingOfIntegers L
  let 𝒪bar := normRingOfIntegers (NormedAlgCl K)
  have _ : HenselianLocalRing 𝒪bar := henselianLocalRing_normRingOfIntegers_algCl (K := K)
  have _ : IsLocalHom (embedRshToAlgClInt S) := isLocalHom_embedRshToAlgClInt S
  let φ_base : 𝒪 →+* 𝒪bar := (embedRshToAlgClInt S).comp
    ((algebraMap 𝒪 S.Rsh).comp (galRingEquiv σ_L.1).toRingHom)
  have _ : IsLocalHom φ_base := by
    have _ : IsLocalHom (galRingEquiv σ_L.1).toRingHom :=
      IsLocalHom.of_surjective _ (galRingEquiv σ_L.1).surjective
    have _ : IsLocalHom ((algebraMap 𝒪 S.Rsh).comp (galRingEquiv σ_L.1).toRingHom) :=
      RingHom.isLocalHom_comp _ _
    exact RingHom.isLocalHom_comp _ _
  let τ : (IsLocalRing.maximalIdeal S.Rsh).ResidueField →+* IsLocalRing.ResidueField 𝒪bar :=
    (IsLocalRing.ResidueField.map (embedRshToAlgClInt S)).comp
      (maximalIdealResidueFieldToResidueField S.Rsh)
  have huniq := existsUnique_indEtaleLiftHom
    (IsLocalRing.IsHenselization.ind_etale (R := 𝒪) (L := residueAlgCl L) (Rh := S.Rsh))
    φ_base τ fun r => by
      dsimp only [τ, φ_base]
      rw [RingHom.comp_apply, maximalIdealResidueFieldToResidueField_algebraMap,
        IsLocalRing.ResidueField.map_residue]
      change IsLocalRing.residue 𝒪bar (embedRshToAlgClInt S (algebraMap 𝒪 S.Rsh r)) =
        IsLocalRing.residue 𝒪bar (embedRshToAlgClInt S (algebraMap 𝒪 S.Rsh (galRingEquiv σ_L.1 r)))
      have hdiff : algebraMap 𝒪 S.Rsh r - algebraMap 𝒪 S.Rsh (galRingEquiv σ_L.1 r) ∈
          IsLocalRing.maximalIdeal S.Rsh := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub]
        apply S.resEquiv.injective
        rw [map_sub, S.resEquiv_compat, S.resEquiv_compat, galRingEquiv_inertia_residue_eq σ_L r,
          sub_self, map_zero]
      rw [← sub_eq_zero, ← map_sub, ← map_sub]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr
        (map_nonunit (embedRshToAlgClInt S) _ hdiff)
  let f₁ : S.Rsh →+* 𝒪bar := (embedRshToAlgClInt S).comp (liftInertiaToRsh S σ_L).toRingHom
  let f₂ : S.Rsh →+* 𝒪bar := (galRingEquiv (absGalToNormed σ₀)).toRingHom.comp (embedRshToAlgClInt S)
  have hf₁_ok :
      (∀ r : 𝒪, f₁ (algebraMap 𝒪 S.Rsh r) = φ_base r) ∧
      IsLocalRing.maximalIdeal S.Rsh = (IsLocalRing.maximalIdeal 𝒪bar).comap f₁ ∧
      (∀ x : S.Rsh, IsLocalRing.residue 𝒪bar (f₁ x) =
        τ (algebraMap S.Rsh (IsLocalRing.maximalIdeal S.Rsh).ResidueField x)) := by
    refine ⟨fun r => ?_, ?_, fun x => ?_⟩
    · change embedRshToAlgClInt S (liftInertiaHom S σ_L (algebraMap 𝒪 S.Rsh r)) = φ_base r
      rw [(liftInertiaHom_spec S σ_L).1]; rfl
    · have _ : IsLocalHom (liftInertiaToRsh S σ_L).toRingHom :=
        IsLocalHom.of_surjective _ (liftInertiaToRsh S σ_L).surjective
      have _ : IsLocalHom f₁ := RingHom.isLocalHom_comp _ _
      exact (IsLocalRing.maximalIdeal_comap f₁).symm
    · dsimp only [f₁, τ]
      simp only [RingHom.comp_apply, maximalIdealResidueFieldToResidueField_algebraMap,
        IsLocalRing.ResidueField.map_residue]
      change IsLocalRing.residue 𝒪bar (embedRshToAlgClInt S (liftInertiaHom S σ_L x)) =
        IsLocalRing.residue 𝒪bar (embedRshToAlgClInt S x)
      rw [← IsLocalRing.ResidueField.map_residue (embedRshToAlgClInt S),
        ← IsLocalRing.ResidueField.map_residue (embedRshToAlgClInt S),
        (liftInertiaHom_spec S σ_L).2.2]
  have hf₂_ok :
      (∀ r : 𝒪, f₂ (algebraMap 𝒪 S.Rsh r) = φ_base r) ∧
      IsLocalRing.maximalIdeal S.Rsh = (IsLocalRing.maximalIdeal 𝒪bar).comap f₂ ∧
      (∀ x : S.Rsh, IsLocalRing.residue 𝒪bar (f₂ x) =
        τ (algebraMap S.Rsh (IsLocalRing.maximalIdeal S.Rsh).ResidueField x)) := by
    refine ⟨fun r => ?_, ?_, fun x => ?_⟩
    · apply Subtype.ext
      dsimp only [f₂, φ_base]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        galRingEquiv_val, embedRshToAlgClInt_val]
      rw [← IsScalarTower.algebraMap_apply 𝒪 S.Rsh S.Lnr,
        ← IsScalarTower.algebraMap_apply 𝒪 S.Rsh S.Lnr,
        IsScalarTower.algebraMap_apply 𝒪 L S.Lnr, IsScalarTower.algebraMap_apply 𝒪 L S.Lnr,
        S.embedAlgCl_algebraMap_L, S.embedAlgCl_algebraMap_L]
      exact (AlgEquiv.restrictNormal_commutes (absGalToNormed σ₀) L (r : L)).symm
    · have _ : IsLocalHom (galRingEquiv (absGalToNormed σ₀)).toRingHom :=
        IsLocalHom.of_surjective _ (galRingEquiv (absGalToNormed σ₀)).surjective
      have _ : IsLocalHom f₂ := RingHom.isLocalHom_comp _ _
      exact (IsLocalRing.maximalIdeal_comap f₂).symm
    · dsimp only [f₂, τ]
      simp only [RingHom.comp_apply, maximalIdealResidueFieldToResidueField_algebraMap,
        IsLocalRing.ResidueField.map_residue]
      change IsLocalRing.residue 𝒪bar (galRingEquiv (absGalToNormed σ₀) (embedRshToAlgClInt S x)) =
        IsLocalRing.residue 𝒪bar (embedRshToAlgClInt S x)
      rw [← sub_eq_zero, ← map_sub]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr
        (absWildInertia_sub_mem_maximalIdeal σ₀ hσ₀ (embedRshToAlgClInt S x))
  have hf_eq : f₁ = f₂ := huniq.unique hf₁_ok hf₂_ok
  have hring : S.embedAlgCl.toRingHom.comp (liftInertiaToLnr S σ_L).toRingHom =
      (absGalToNormed σ₀).toRingHom.comp S.embedAlgCl.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors S.Rsh)
    ext x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.toRingHom_eq_coe, liftInertiaToLnr]
    change S.embedAlgCl (IsFractionRing.ringEquivOfRingEquiv (liftInertiaToRsh S σ_L)
        (algebraMap S.Rsh S.Lnr x)) =
      absGalToNormed σ₀ (S.embedAlgCl (algebraMap S.Rsh S.Lnr x))
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    have hx : f₁ x = f₂ x := RingHom.congr_fun hf_eq x
    dsimp only [f₁, f₂] at hx
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hx
    exact congrArg Subtype.val hx
  intro x
  exact RingHom.congr_fun hring x

/-- Automorphism of the strictly henselian base-changed model `S.modelBaseChange M.model.str`
induced by an inertia element `σ_I ∈ I(L/K)`. -/
def autModelBaseChange {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    {H : SmoothCurve K} (S : StrictHenselizationDVR p L) (M : SemistableModel p L H)
    (σ_I : inertiaSubgroup p K L) :
    S.modelBaseChange M.model.str ≅ S.modelBaseChange M.model.str :=
  have hw : ∀ (τ : inertiaSubgroup p K L),
      Spec.map (CommRingCat.ofHom (liftInertiaToRsh S τ⁻¹).toRingHom) ≫ S.baseMorph =
        S.baseMorph ≫ Spec.map (CommRingCat.ofHom (galRingEquiv τ⁻¹.1).toRingHom) := fun τ => by
    rw [StrictHenselizationDVR.baseMorph, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext r; exact (liftInertiaHom_spec S τ⁻¹).1 r
  have hinv_comp : ∀ (τ : inertiaSubgroup p K L),
      (liftInertiaToRsh S τ⁻¹).toRingHom.comp (liftInertiaToRsh S τ).toRingHom = RingHom.id S.Rsh :=
    fun τ => by
      change (liftInertiaHom S τ⁻¹).comp (liftInertiaHom S τ) = RingHom.id S.Rsh
      simpa only [inv_inv] using liftInertiaHom_comp_inv S τ⁻¹
  let hom : S.modelBaseChange M.model.str ⟶ S.modelBaseChange M.model.str :=
    Limits.pullback.map M.model.str S.baseMorph M.model.str S.baseMorph
      (M.model.autℋ σ_I).hom
      (Spec.map (CommRingCat.ofHom (liftInertiaToRsh S σ_I⁻¹).toRingHom))
      (Spec.map (CommRingCat.ofHom (galRingEquiv σ_I⁻¹.1).toRingHom))
      (M.model.autℋ_over σ_I).symm (hw σ_I).symm
  let inv : S.modelBaseChange M.model.str ⟶ S.modelBaseChange M.model.str :=
    Limits.pullback.map M.model.str S.baseMorph M.model.str S.baseMorph
      (M.model.autℋ σ_I).inv
      (Spec.map (CommRingCat.ofHom (liftInertiaToRsh S σ_I).toRingHom))
      (Spec.map (CommRingCat.ofHom (galRingEquiv σ_I.1).toRingHom))
      (by
        have h := M.model.autℋ_over σ_I
        rw [Iso.eq_inv_comp, ← Category.assoc, h, Category.assoc, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp]
        have hid : (galRingEquiv σ_I⁻¹.1).toRingHom.comp (galRingEquiv σ_I.1).toRingHom =
            RingHom.id (normRingOfIntegers L) := by
          ext r
          simp only [RingHom.comp_apply, RingHom.id_apply, RingEquiv.toRingHom_eq_coe,
            RingHom.coe_coe, galRingEquiv_val]
          exact congrArg Subtype.val (σ_I.1.symm_apply_apply (r : L))
        rw [hid, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id])
      (by simpa only [inv_inv] using (hw σ_I⁻¹).symm)
  { hom := hom
    inv := inv
    hom_inv_id := by
      apply Limits.pullback.hom_ext
      · simp [hom, inv]
      · simp only [hom, inv, Category.assoc, Limits.pullback.map_snd,
          Limits.pullback.map_snd_assoc, Category.id_comp]
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hinv_comp σ_I,
          CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
    inv_hom_id := by
      apply Limits.pullback.hom_ext
      · simp [hom, inv]
      · simp only [hom, inv, Category.assoc, Limits.pullback.map_snd,
          Limits.pullback.map_snd_assoc, Category.id_comp]
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have h2 : (liftInertiaToRsh S σ_I).toRingHom.comp (liftInertiaToRsh S σ_I⁻¹).toRingHom =
            RingHom.id S.Rsh := by simpa only [inv_inv] using hinv_comp σ_I⁻¹
        rw [h2, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id] }

/-- Commutativity of the special-fibre inclusion with `M.action.specialAut σ_I` and
`autModelBaseChange S M σ_I`. -/
theorem specialFibreToBaseChange_comp_autModelBaseChange
    {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L] {H : SmoothCurve K}
    (S : StrictHenselizationDVR p L) (M : SemistableModel p L H)
    (σ_I : inertiaSubgroup p K L) :
    (M.action.specialAut σ_I).hom ≫ S.specialFibreToBaseChange M.model.str =
      S.specialFibreToBaseChange M.model.str ≫ (autModelBaseChange S M σ_I).hom := by
  apply Limits.pullback.hom_ext
  · simp only [Category.assoc, StrictHenselizationDVR.specialFibreToBaseChange,
      Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc, autModelBaseChange]
    exact M.action.specialAut_compat σ_I
  · simp only [Category.assoc, StrictHenselizationDVR.specialFibreToBaseChange,
      Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc, autModelBaseChange]
    rw [← Category.assoc, M.action.specialAut_over σ_I]
    congr 1
    rw [StrictHenselizationDVR.closedPointToRsh, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext x
    change S.resEquiv (IsLocalRing.residue S.Rsh x) =
      S.resEquiv (IsLocalRing.residue S.Rsh (liftInertiaHom S σ_I⁻¹ x))
    rw [(liftInertiaHom_spec S σ_I⁻¹).2.2]

set_option backward.isDefEq.respectTransparency false in
/-- Commutativity of `geomFibreToModelBaseChange S M` with `baseGalIso H σ₀` and
`autModelBaseChange S M σ_I` for `σ₀ ∈ absWildInertia p K`. -/
theorem geomFibreToModelBaseChange_comp_autModelBaseChange
    {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L] [IsGalois K L]
    {H : SmoothCurve K} (S : StrictHenselizationDVR p L) (M : SemistableModel p L H)
    (σ₀ : Field.absoluteGaloisGroup K) (hσ₀ : σ₀ ∈ absWildInertia p K) :
    let hwild : (absGalRestrictNormed L σ₀)⁻¹ ∈ wildInertiaSubgroup p K L := by
      have h1 : absGalRestrictNormed L σ₀ ∈ wildInertiaSubgroup p K L := by
        rw [← (absUpperRamificationGroup_restrict_eq p L).2.2]
        exact Subgroup.mem_map_of_mem _ hσ₀
      exact Subgroup.inv_mem _ h1
    let σ_I : inertiaSubgroup p K L := wildToInertia ⟨(absGalRestrictNormed L σ₀)⁻¹, hwild⟩
    (baseGalIso H σ₀).hom ≫ geomFibreToModelBaseChange S M =
      geomFibreToModelBaseChange S M ≫ (autModelBaseChange S M σ_I).hom := by
  intro hwild σ_I
  have hσ_inv : σ_I⁻¹.1 = absGalRestrictNormed L σ₀ := inv_inv _
  have hcomp_lnr : ∀ x : S.Lnr, S.embedAlgCl (liftInertiaToLnr S σ_I⁻¹ x) =
      absGalToNormed σ₀ (S.embedAlgCl x) := by
    have h := embedAlgCl_liftInertiaToLnr S σ₀ hσ₀
    have heq : σ_I⁻¹ = wildToInertia ⟨absGalRestrictNormed L σ₀, by
        rw [← (absUpperRamificationGroup_restrict_eq p L).2.2]
        exact Subgroup.mem_map_of_mem _ hσ₀⟩ := Subtype.ext hσ_inv
    rw [heq]
    exact h
  apply Limits.pullback.hom_ext
  · let iOL := Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))
    have hgen := M.model.autℋ_generic σ_I
    have hgen_inv : M.model.genericIso.inv ≫
        Limits.pullback.fst M.model.str iOL ≫ (M.model.autℋ σ_I).hom =
      (schemeBaseGalIso H L σ_I⁻¹.1).hom ≫ M.model.genericIso.inv ≫
        Limits.pullback.fst M.model.str iOL := by
      have h1 : (schemeBaseGalIso H L σ_I⁻¹.1).hom ≫ M.model.genericIso.inv =
          M.model.genericIso.inv ≫ Limits.pullback.map M.model.str iOL M.model.str iOL
            (M.model.autℋ σ_I).hom (Spec.map (CommRingCat.ofHom σ_I⁻¹.1.toRingHom))
            (Spec.map (CommRingCat.ofHom (galRingEquiv σ_I⁻¹.1).toRingHom))
            (M.model.autℋ_over σ_I).symm (galRingEquiv_spec_comm L σ_I⁻¹.1) := by
        rw [Iso.comp_inv_eq, Category.assoc, hgen, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (schemeBaseGalIso H L σ_I⁻¹.1).hom, h1, Category.assoc,
        Limits.pullback.map_fst]
    have hfst_r : genericFibreToModelBaseChange S M ≫
        Limits.pullback.fst M.model.str S.baseMorph ≫ (M.model.autℋ σ_I).hom =
      curveBaseChangeLnrToL S H ≫ M.model.genericIso.inv ≫
        Limits.pullback.fst M.model.str iOL ≫ (M.model.autℋ σ_I).hom := by
      rw [← Category.assoc, genericFibreToModelBaseChange_fst, Category.assoc, Category.assoc]
    have hbase : (baseGalIso H σ₀).hom ≫ geomBaseChangeToLnr S H ≫ curveBaseChangeLnrToL S H =
        geomBaseChangeToLnr S H ≫ curveBaseChangeLnrToL S H ≫ (schemeBaseGalIso H L σ_I⁻¹.1).hom := by
      apply Limits.pullback.hom_ext
      · simp [baseGalIso, geomBaseChangeToLnr, curveBaseChangeLnrToL, schemeBaseGalIso]
      · simp only [Category.assoc, baseGalIso, geomBaseChangeToLnr, curveBaseChangeLnrToL,
          schemeBaseGalIso, Limits.pullback.map_snd, Limits.pullback.map_snd_assoc]
        congr 1
        rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
          ← CommRingCat.ofHom_comp]
        congr 2; ext x
        change absGalToNormed σ₀ (S.embedAlgCl (algebraMap L S.Lnr x)) =
          S.embedAlgCl (algebraMap L S.Lnr (σ_I⁻¹.1 x))
        rw [S.embedAlgCl_algebraMap_L, S.embedAlgCl_algebraMap_L, hσ_inv]
        exact (AlgEquiv.restrictNormal_commutes (absGalToNormed σ₀) L x).symm
    simp only [geomFibreToModelBaseChange, autModelBaseChange, Category.assoc,
      Limits.pullback.map_fst, genericFibreToModelBaseChange_fst, hfst_r, hgen_inv]
    simpa only [Category.assoc] using
      congrArg (· ≫ M.model.genericIso.inv ≫ Limits.pullback.fst M.model.str iOL) hbase
  · have hsnd_r : genericFibreToModelBaseChange S M ≫
        Limits.pullback.snd M.model.str S.baseMorph ≫
        Spec.map (CommRingCat.ofHom (liftInertiaToRsh S σ_I⁻¹).toRingHom) =
      Limits.pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K S.Lnr))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S.Rsh S.Lnr)) ≫
        Spec.map (CommRingCat.ofHom (liftInertiaToRsh S σ_I⁻¹).toRingHom) := by
      rw [← Category.assoc, genericFibreToModelBaseChange_snd, Category.assoc]
    simp only [geomFibreToModelBaseChange, autModelBaseChange, Category.assoc,
      Limits.pullback.map_snd, genericFibreToModelBaseChange_snd, hsnd_r,
      baseGalIso, geomBaseChangeToLnr, Limits.pullback.map_snd_assoc]
    congr 1
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    congr 2; ext x
    change absGalToNormed σ₀ (S.embedAlgCl (algebraMap S.Rsh S.Lnr x)) =
      S.embedAlgCl (algebraMap S.Rsh S.Lnr (liftInertiaToRsh S σ_I⁻¹ x))
    have h1 := hcomp_lnr (algebraMap S.Rsh S.Lnr x)
    rw [liftInertiaToLnr, IsFractionRing.ringEquivOfRingEquiv_algebraMap] at h1
    exact h1.symm

end StrictHenselizationGaloisLift

end SimplyBranched.Conductors.DDMM
