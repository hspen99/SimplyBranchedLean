/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.MainTheoremGenericFibreFirstOrderBridge
public import SimplyBranched.Deformation.MainTheoremGenericFibreFirstOrderStalk

/-! # Direct stalk composition `L_u_comp` on `trivSeqComp.X₂`

Defines `L_u_comp` directly on `(stalkTotXΩ π z).obj (trivSeqComp π).X₂` via `descSelfXΩ` and
`canStalkToKaehler`, proves `L_u_comp_eq : (stalkTotXΩ π z).map (trivTensorBaseMap π) ≫ L_u_0 π z = L_u_comp π z`,
and exports `conormalBaseMap_L_u_comp` and `L_u_comp_td_var` so callers avoid kernel timeouts when
instantiating `trivTensorBaseMap π`. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
  SimplyBranched.Deformation SimplyBranched.CurveCover
open AlgebraicGeometry.RingedSpaceThickening (inverseImageBaseRing structureRingMap
  baseInverseImageRingMap baseInverseImageRingMap_comp)
open AlgebraicGeometry.SheafOfModules (stalkMap_germ)
open Stacks.Sites.Conormal (tensorDifferential)
open Stacks.Sites.FreeAlgebra (underlyingPresheaf freeAlgebraSheafVariable)
open Stacks.Sheaves.RingedSpaceDifferentials (inverseImageSheaf inverseImageStructureMap)

universe u

namespace SimplyBranched.Deformation

attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] CategoryTheory.sheafCompose

section FirstOrderComp

variable {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}

private lemma mod_comp_hom_apply {R : Type u} [CommRing R] {A B C : ModuleCat.{u} R}
    (f : A ⟶ B) (g : B ⟶ C) (x : A) : (f ≫ g).hom x = g.hom (f.hom x) := by
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `unitXΩ` with respect to morphisms of stalk modules at `x_K`. -/
lemma unitXΩ_scalar_map (π : CurveCover K C D) (z : ramSupport π)
    {M N : ModuleCat.{u} (stalkR (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z))}
    (f : M ⟶ N) (m : M) :
    ((scalarTransXΩ π z).map f).hom (unitXΩ π z M m) = unitXΩ π z N (f.hom m) := by
  let R₀ := (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm.toRingHom
  let F₀ := ModuleCat.restrictScalars R₀; let f₀ := F₀.map f
  let adj₁ := extAdj ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
  let adj₂ := extAdj ((bcProj C).stalkMap z.1).hom
  dsimp only [unitXΩ, scalarTransXΩ, Functor.comp_map]
  have h₁ : ((extSc ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom).map f₀).hom
      ((adj₁.unit.app (F₀.obj M)).hom m) = (adj₁.unit.app (F₀.obj N)).hom (f.hom m) :=
    (congrArg (fun ψ => ψ.hom m) (adj₁.unit.naturality f₀)).symm
  exact (congrArg (fun ψ => ψ.hom ((adj₁.unit.app (F₀.obj M)).hom m))
    (adj₂.unit.naturality ((extSc ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom).map f₀))).symm.trans
    (congrArg (adj₂.unit.app _).hom h₁)

set_option backward.isDefEq.respectTransparency false in
private lemma scalarTransXΩ_map_comp_descSelfXΩ_eq (π : CurveCover K C D) (z : ramSupport π)
    {M N : ModuleCat.{u} (stalkR (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z))} (f : M ⟶ N)
    {V : ModuleCat.{u} ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1)}
    (g : N →+ V) (hg) (h : M →+ V) (hh) (heq : g.comp f.hom.toAddMonoidHom = h) :
    (scalarTransXΩ π z).map f ≫ descSelfXΩ π z N g hg = descSelfXΩ π z M h hh :=
  extXΩ_of_unit π z fun m =>
    (mod_comp_hom_apply _ _ _).trans <|
      (congrArg (descSelfXΩ π z N g hg).hom (unitXΩ_scalar_map π z f m)).trans <|
        (descSelfXΩ_unit π z N g hg (f.hom m)).trans <|
          (DFunLike.congr_fun heq m).trans (descSelfXΩ_unit π z M h hh m).symm

set_option backward.isDefEq.respectTransparency false in
private lemma stalkMap_tbm_td_var_rs {X Y S : RingedSpace.{u, u}}
    (h₀ : X ⟶ Y) (j₀ : Y ⟶ S) (x : X.carrier)
    (U : Opens X.carrier) (hx : x ∈ U) (s : X.sheaf.obj.obj (op U)) :
    let B_tot := X.sheaf
    let R₂ := inverseImageBaseRing (h₀ ≫ j₀); let a₂ := structureRingMap (h₀ ≫ j₀)
    ((stalkF B_tot x).map (trivTensorBaseMap_rs h₀ j₀)).hom
      (canStalkGermTd R₂ B_tot a₂ x U hx s) =
      canStalkGermTd (inverseImageSheaf h₀) B_tot (inverseImageStructureMap h₀) x U hx s := by
  intro B_tot R₂ a₂
  let J := siteTop X.carrier
  have h1 := stalkMap_germ (tenRing B_tot) x (trivTensorBaseMap_rs h₀ j₀) U hx
    (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot
      (presCoeff R₂ (underlyingPresheaf J B_tot)) (presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)) (op U)
      ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U) s))
  have h2 := trivTensorBaseMapAbs_td_var J R₂ (inverseImageSheaf h₀) B_tot a₂ (inverseImageStructureMap h₀)
    (baseInverseImageRingMap h₀ j₀) (baseInverseImageRingMap_comp h₀ j₀).symm (op U) s
  exact h1.trans (congrArg (modGerm (ringedSpaceCanSeq h₀).X₂ U x hx).hom h2)

set_option backward.isDefEq.respectTransparency false in
private lemma canStalkToKaehler_comp_tbm_rs {X Y S : RingedSpace.{u, u}}
    (h₀ : X ⟶ Y) (j₀ : Y ⟶ S) (x : X.carrier)
    (k R_z : Type u) [CommRing k] [CommRing R_z] [Algebra k R_z]
    (f_XtoRz : ToType (TopCat.Presheaf.stalk X.sheaf.obj x) →+* R_z) :
    (canStalkToKaehler (inverseImageSheaf h₀) X.sheaf (inverseImageStructureMap h₀) x k R_z f_XtoRz).comp
        (((stalkF X.sheaf x).map (trivTensorBaseMap_rs h₀ j₀)).hom.toAddMonoidHom) =
      canStalkToKaehler (inverseImageBaseRing (h₀ ≫ j₀)) X.sheaf (structureRingMap (h₀ ≫ j₀)) x k R_z f_XtoRz := by
  let B_tot := X.sheaf; let B_X := ToType (TopCat.Presheaf.stalk B_tot.obj x)
  let _ : Algebra B_X R_z := f_XtoRz.toAlgebra
  let e_res := RestrictScalars.addEquiv B_X R_z Ω[R_z ⁄ k]
  let lhs := (canStalkToKaehler (inverseImageSheaf h₀) B_tot (inverseImageStructureMap h₀) x k R_z f_XtoRz).comp
    (((stalkF B_tot x).map (trivTensorBaseMap_rs h₀ j₀)).hom.toAddMonoidHom)
  let rhs := canStalkToKaehler (inverseImageBaseRing (h₀ ≫ j₀)) B_tot (structureRingMap (h₀ ≫ j₀)) x k R_z f_XtoRz
  have heq : e_res.symm.toAddMonoidHom.comp lhs = e_res.symm.toAddMonoidHom.comp rhs :=
    canStalk_ext (inverseImageBaseRing (h₀ ≫ j₀)) B_tot (structureRingMap (h₀ ≫ j₀)) x
      (e_res.symm.toAddMonoidHom.comp lhs) (e_res.symm.toAddMonoidHom.comp rhs)
      (fun r ξ => by
        change e_res.symm (canStalkToKaehler _ _ _ _ _ _ _
          (((stalkF B_tot x).map (trivTensorBaseMap_rs h₀ j₀)).hom (r • ξ))) = _
        rw [((stalkF B_tot x).map (trivTensorBaseMap_rs h₀ j₀)).hom.map_smul]
        exact (congrArg e_res.symm (canStalkToKaehler_smul _ _ _ _ _ _ _ r _)).trans
          (RestrictScalars.addEquiv_symm_map_algebraMap_smul B_X R_z Ω[R_z ⁄ k] _ _))
      (fun r ξ => by
        change e_res.symm (canStalkToKaehler _ _ _ _ _ _ _ (stalkModSmul B_tot x r ξ)) = _
        exact (congrArg e_res.symm (canStalkToKaehler_smul _ _ _ _ _ _ _ r ξ)).trans
          (RestrictScalars.addEquiv_symm_map_algebraMap_smul B_X R_z Ω[R_z ⁄ k] _ _))
      (fun U hx s => congrArg e_res.symm <|
        (congrArg (canStalkToKaehler (inverseImageSheaf h₀) B_tot (inverseImageStructureMap h₀) x k R_z f_XtoRz)
          (stalkMap_tbm_td_var_rs h₀ j₀ x U hx s)).trans <|
          (canStalkToKaehler_germ_td (inverseImageSheaf h₀) B_tot (inverseImageStructureMap h₀) x k R_z f_XtoRz U hx s).trans
            (canStalkToKaehler_germ_td (inverseImageBaseRing (h₀ ≫ j₀)) B_tot (structureRingMap (h₀ ≫ j₀)) x k R_z f_XtoRz U hx s).symm)
  exact AddMonoidHom.ext fun ξ => e_res.symm.injective (DFunLike.congr_fun heq ξ)

set_option backward.isDefEq.respectTransparency false in
private lemma canStalkToKaehler_comp_tbm_sch {X : Scheme.{u}} {Y S : RingedSpace.{u, u}}
    (h₀ : X.toRingedSpace ⟶ Y) (j₀ : Y ⟶ S) (x : X)
    (k R_z : Type u) [CommRing k] [CommRing R_z] [Algebra k R_z]
    (f_XtoRz : ToType (TopCat.Presheaf.stalk X.sheaf.obj x) →+* R_z) :
    (canStalkToKaehler (inverseImageSheaf h₀) X.sheaf (inverseImageStructureMap h₀) x k R_z f_XtoRz).comp
        (((stalkF X.sheaf x).map (trivTensorBaseMap_rs h₀ j₀)).hom.toAddMonoidHom) =
      canStalkToKaehler (inverseImageBaseRing (h₀ ≫ j₀)) X.sheaf (structureRingMap (h₀ ≫ j₀)) x k R_z f_XtoRz :=
  @canStalkToKaehler_comp_tbm_rs X.toRingedSpace Y S h₀ j₀ x k R_z _ _ _ f_XtoRz

set_option backward.isDefEq.respectTransparency false in
/-- Semilinearity of `canStalkToKaehler` for `(trivSeqComp π).X₂` at `ptX_K π z`. -/
lemma L_u_comp_direct_smul (π : CurveCover K C D) (z : ramSupport π)
    (r : stalkR (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z))
    (ξ : (stalkF (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z)).obj (trivSeqComp π).X₂) :
    let 𝒟₀ := triv𝒟₀ π; let x_K := ptX_K π z; let B_tot := 𝒟₀.C_A.toScheme.sheaf
    let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D)
    let Ω := algCl K; let R_z_Ω := (C.baseChange Ω).toScheme.presheaf.stalk z.1
    let B_X := ToType (TopCat.Presheaf.stalk B_tot.obj x_K)
    let f_XtoRz : B_X →+* R_z_Ω := ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
    let _ : Algebra Ω R_z_Ω := smoothCurveStalkAlgebra (C.baseChange Ω) z.1
    canStalkToKaehler R₂ B_tot a₂ x_K Ω R_z_Ω f_XtoRz (r • ξ) =
      f_XtoRz (ringStalkRingEquiv 𝒟₀.C_A.toScheme x_K r) •
        canStalkToKaehler R₂ B_tot a₂ x_K Ω R_z_Ω f_XtoRz ξ := by
  let 𝒟₀ := triv𝒟₀ π; let x_K := ptX_K π z; let B_tot := 𝒟₀.C_A.toScheme.sheaf
  let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D)
  let Ω := algCl K; let R_z_Ω := (C.baseChange Ω).toScheme.presheaf.stalk z.1
  let B_X := ToType (TopCat.Presheaf.stalk B_tot.obj x_K)
  let f_XtoRz : B_X →+* R_z_Ω := ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
  let _ : Algebra Ω R_z_Ω := smoothCurveStalkAlgebra (C.baseChange Ω) z.1
  change canStalkToKaehler R₂ B_tot a₂ x_K Ω R_z_Ω f_XtoRz (stalkModSmul B_tot x_K r ξ) =
    f_XtoRz (ringStalkRingEquiv 𝒟₀.C_A.toScheme x_K r) • canStalkToKaehler R₂ B_tot a₂ x_K Ω R_z_Ω f_XtoRz ξ
  rw [ringStalkRingEquiv_eq_commStalkRingEquiv]
  exact (canStalkToKaehler_smul R₂ B_tot a₂ x_K Ω R_z_Ω f_XtoRz r ξ).trans (by dsimp only [stalkRingEquiv]; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Direct composition `(stalkTotXΩ π z).obj (trivSeqComp π).X₂ ⟶ (ramShortComplex π z).X₂`
matching `(stalkTotXΩ π z).map (trivTensorBaseMap π) ≫ L_u_0 π z`. -/
def L_u_comp (π : CurveCover K C D) (z : ramSupport π) :
    (stalkTotXΩ π z).obj (trivSeqComp π).X₂ ⟶ (ramShortComplex π z).X₂ :=
  let 𝒟₀ := triv𝒟₀ π; let x_K := ptX_K π z; let B_tot := 𝒟₀.C_A.toScheme.sheaf
  let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D)
  let Ω := algCl K; let R_z_Ω := (C.baseChange Ω).toScheme.presheaf.stalk z.1
  let B_X := ToType (TopCat.Presheaf.stalk B_tot.obj x_K)
  let f_XtoRz : B_X →+* R_z_Ω := ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
  let _ : Algebra Ω R_z_Ω := smoothCurveStalkAlgebra (C.baseChange Ω) z.1
  descSelfXΩ π z ((stalkF B_tot x_K).obj (trivSeqComp π).X₂) (N := ModuleCat.of R_z_Ω Ω[R_z_Ω ⁄ Ω])
    (canStalkToKaehler R₂ B_tot a₂ x_K Ω R_z_Ω f_XtoRz) (L_u_comp_direct_smul π z)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating `L_u_comp` on `1 ⊗ d([s])` in `(trivSeqComp π).X₂` yields `KaehlerDifferential.D Ω R_z (f_XtoRz s)`. -/
lemma L_u_comp_td_var (π : CurveCover K C D) (z : ramSupport π)
    (U : (triv𝒟₀ π).C_A.toScheme.Opens) (hx : ptX_K π z ∈ U) (s : Γ((triv𝒟₀ π).C_A.toScheme, U)) :
    let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier
    let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf
    let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D)
    let Ω := AlgebraicClosure K; let R_z := (C.baseChange Ω).toScheme.presheaf.stalk z.1
    let _ := smoothCurveStalkAlgebra (C.baseChange Ω) z.1
    let f_XtoRz : ToType (TopCat.Presheaf.stalk B_tot.obj (ptX_K π z)) →+* R_z :=
      ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
    (L_u_comp π z).hom (unitXΩ π z _ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom
      (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot
        (presCoeff R₂ (underlyingPresheaf J B_tot)) (presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)) (op U)
        ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U) s)))) =
      KaehlerDifferential.D Ω R_z (f_XtoRz ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s)) := by
  intro J B_tot R₂ a₂ Ω R_z _ f_XtoRz
  exact (descSelfXΩ_unit π z _ (N := ModuleCat.of R_z Ω[R_z ⁄ Ω]) _ (L_u_comp_direct_smul π z)
    (canStalkGermTd R₂ B_tot a₂ (ptX_K π z) U hx s)).trans
    (canStalkToKaehler_germ_td R₂ B_tot a₂ (ptX_K π z) Ω R_z f_XtoRz U hx s)

set_option backward.isDefEq.respectTransparency false in
/-- Agreement between `(stalkTotXΩ π z).map (trivTensorBaseMap π) ≫ L_u_0 π z` and `L_u_comp π z`. -/
lemma L_u_comp_eq (π : CurveCover K C D) (z : ramSupport π) :
    (stalkTotXΩ π z).map (trivTensorBaseMap π) ≫ L_u_0 π z = L_u_comp π z := by
  dsimp only [L_u_0, L_u_comp]
  let B_tot := (triv𝒟₀ π).C_A.toScheme.sheaf; let Ω := algCl K
  let R_z_Ω := (C.baseChange Ω).toScheme.presheaf.stalk z.1
  let _ : Algebra Ω R_z_Ω := smoothCurveStalkAlgebra (C.baseChange Ω) z.1
  let f_XtoRz : ToType (TopCat.Presheaf.stalk B_tot.obj (ptX_K π z)) →+* R_z_Ω :=
    ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
  exact scalarTransXΩ_map_comp_descSelfXΩ_eq π z ((stalkFunctorX₀ π z).map (trivTensorBaseMap π))
    (V := ModuleCat.of R_z_Ω Ω[R_z_Ω ⁄ Ω]) _ _ _ (L_u_comp_direct_smul π z)
    (@canStalkToKaehler_comp_tbm_sch (triv𝒟₀ π).C_A.toScheme _ _ (trivH₀ π) (trivJ₀ K D) (ptX_K π z) Ω R_z_Ω _ _ _ f_XtoRz)

set_option backward.isDefEq.respectTransparency false in
/-- Commutativity of `conormalBaseMap` and `L_u_negOne` with `(trivSeqComp π).f` and `L_u_comp`. -/
lemma conormalBaseMap_L_u_comp (π : CurveCover K C D) (z : ramSupport π) :
    ((stalkTotXΩ π z).map (conormalBaseMap π) ≫ (L_u_negOne π z : _ ⟶ (ramShortComplex π z).X₁)) ≫
        (ramShortComplex π z).f =
      (stalkTotXΩ π z).map (trivSeqComp π).f ≫ L_u_comp π z :=
  ((conormalBaseMap_L_u_negOne_eq π z).trans (Category.assoc _ _ _)).trans
    (congrArg ((stalkTotXΩ π z).map (trivSeqComp π).f ≫ ·) (L_u_comp_eq π z))

end FirstOrderComp

end SimplyBranched.Deformation
