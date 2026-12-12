/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.ExtBaseChangeStalk

/-!
# Spencer Lemma 2.6: Base Change and Local Factor Compatibility for `Ext¹(Ω_{C/D}, 𝒪_C)`

This module establishes:
1. `SimplyBranched.stalkExtDecomp_extPullbackMap` and `SimplyBranched.stalkExtDecomp_extBaseChangeEquiv`:
   `stalkExtDecomp` intertwines `extPullbackMap` (and `extBaseChangeEquiv`) with
   `stalkExtPullbackMap`.
2. `SimplyBranched.chartQuot_baseChange_pi_artinian`: Artinian splitting of base-changed isolating
   chart quotients into stalks at points of `ramificationSupportFinset (CurveCover.baseChange Ω π)` in the
   fibre (`artinianQuotAlgEquivPiAtPrime`).
3. `SimplyBranched.lemma_2_6`: bundled statement of Spencer Lemma 2.6.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

universe u

open SimplyBranched.Deformation SimplyBranched.CurveCover

namespace SimplyBranched

attribute [local instance] HasDerivedCategory.standard

section CompatibilityAndArtinianSplitting

variable {k : Type u} [Field k] [CharZero k] {C D : SmoothCurve k} (π : CurveCover k C D)
  (Ω : Type u) [Field Ω] [Algebra k Ω]

omit [CharZero k] in
private def stalkExtPullbackNatIso (z' : (C.baseChange Ω).toScheme) :
    RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom ⋙
        stalkExtDecompFunctor (C.baseChange Ω) z' ≅
      stalkExtDecompFunctor C ((baseChangeProj C Ω).base z') ⋙
        ModuleCat.extendScalars.{u, u, u} ((baseChangeProj C Ω).stalkMap z').hom :=
  let p := baseChangeProj C Ω
  let psh := p.toLRSHom.toShHom
  let z_pt := p.base z'
  let eqRx := ringStalkRingEquiv C.toScheme z_pt
  let eqRx' := ringStalkRingEquiv (C.baseChange Ω).toScheme z'
  let fR := (Stacks.RingedSpace.stalkRingMap psh z').hom
  let fS := (p.stalkMap z').hom
  let eER := @extendRestrictNatIso _ _ _ _
    (Stacks.RingedSpace.structureStalkCommRing C.toScheme.toSheafedSpace z_pt) _
    (Stacks.RingedSpace.structureStalkCommRing (C.baseChange Ω).toScheme.toSheafedSpace z') _
    eqRx eqRx' fR fS (ringStalkRingEquiv_stalkRingMap Ω z')
  let iso1 := fun M =>
    (ModuleCat.restrictScalars eqRx'.symm.toRingHom).mapIso
      ((Stacks.RingedSpace.stalkModulePullbackFunctorIso psh z').app M)
  NatIso.ofComponents
    (fun M => iso1 M ≪≫
      eER.app ((AlgebraicGeometry.SheafOfModules.stalkFunctor C.toScheme.ringCatSheaf z_pt).obj M))
    (fun {M N} φ => by
      have h1 : (ModuleCat.restrictScalars eqRx'.symm.toRingHom).map
            ((RingedSpaceModuleAdjunction.modulePullback psh ⋙
              AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing (C.baseChange Ω).toScheme.toSheafedSpace) z').map φ) ≫
            (iso1 N).hom =
          (iso1 M).hom ≫ (ModuleCat.restrictScalars eqRx'.symm.toRingHom).map
            ((Stacks.RingedSpace.stalkBaseChange psh z').map
              ((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing C.toScheme.toSheafedSpace) z_pt).map φ)) := by
        dsimp only [iso1, Functor.mapIso_hom]
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (ModuleCat.restrictScalars eqRx'.symm.toRingHom).map
          ((Stacks.RingedSpace.stalkModulePullbackFunctorIso psh z').hom.naturality φ)
      have h2 := eER.hom.naturality
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing C.toScheme.toSheafedSpace) z_pt).map φ)
      calc _ = ((ModuleCat.restrictScalars eqRx'.symm.toRingHom).map
              ((RingedSpaceModuleAdjunction.modulePullback psh ⋙
                AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing (C.baseChange Ω).toScheme.toSheafedSpace) z').map φ) ≫
              (iso1 N).hom) ≫
              eER.hom.app ((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing C.toScheme.toSheafedSpace) z_pt).obj N) :=
            (Category.assoc _ _ _).symm
        _ = ((iso1 M).hom ≫ (ModuleCat.restrictScalars eqRx'.symm.toRingHom).map
              ((Stacks.RingedSpace.stalkBaseChange psh z').map
                ((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing C.toScheme.toSheafedSpace) z_pt).map φ))) ≫
              eER.hom.app _ := congrArg (· ≫ _) h1
        _ = (iso1 M).hom ≫ ((ModuleCat.restrictScalars eqRx'.symm.toRingHom).map
              ((Stacks.RingedSpace.stalkBaseChange psh z').map
                ((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing C.toScheme.toSheafedSpace) z_pt).map φ)) ≫
              eER.hom.app _) := Category.assoc _ _ _
        _ = (iso1 M).hom ≫ (eER.hom.app _ ≫
              (ModuleCat.extendScalars.{u, u, u} fS).map
                ((ModuleCat.restrictScalars eqRx.symm.toRingHom).map
                  ((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing C.toScheme.toSheafedSpace) z_pt).map φ))) :=
            congrArg ((iso1 M).hom ≫ ·) h2
        _ = _ := (Category.assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
omit [CharZero k] in
private lemma stalkExtPullbackNatIso_inv_app_apply (z' : (C.baseChange Ω).toScheme)
    (M : C.toScheme.Modules)
    (x : ((ModuleCat.extendScalars.{u, u, u} ((baseChangeProj C Ω).stalkMap z').hom).obj
      ((stalkExtDecompFunctor C ((baseChangeProj C Ω).base z')).obj M))) :
    ((stalkExtPullbackNatIso (C := C) Ω z').inv.app M).hom x =
      ((Stacks.RingedSpace.stalkModulePullbackFunctorIso
        (baseChangeProj C Ω).toLRSHom.toShHom z').inv.app M).hom
        (((@extendRestrictNatIso _ _ _ _
          (Stacks.RingedSpace.structureStalkCommRing C.toScheme.toSheafedSpace
            ((baseChangeProj C Ω).base z')) _
          (Stacks.RingedSpace.structureStalkCommRing (C.baseChange Ω).toScheme.toSheafedSpace z') _
          (ringStalkRingEquiv C.toScheme ((baseChangeProj C Ω).base z'))
          (ringStalkRingEquiv (C.baseChange Ω).toScheme z')
          (Stacks.RingedSpace.stalkRingMap (baseChangeProj C Ω).toLRSHom.toShHom z').hom
          ((baseChangeProj C Ω).stalkMap z').hom
          (ringStalkRingEquiv_stalkRingMap Ω z')).inv.app
            ((AlgebraicGeometry.SheafOfModules.stalkFunctor C.toScheme.ringCatSheaf
              ((baseChangeProj C Ω).base z')).obj M)).hom x) := by
  dsimp only [stalkExtPullbackNatIso, NatIso.ofComponents_inv_app, Iso.trans_inv,
    Functor.mapIso_inv, ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [CharZero k] in
private lemma stalkExtPullback_hunit_sq (z' : (C.baseChange Ω).toScheme) :
    let p := baseChangeProj C Ω
    let F_Ω := stalkExtDecompFunctor (C.baseChange Ω) z'
    let E := ModuleCat.extendScalars.{u, u, u} (p.stalkMap z').hom
    (stalkExtPullbackNatIso (C := C) Ω z').inv.app (SheafOfModules.unit C.toScheme.ringCatSheaf) ≫
        F_Ω.map (pullbackUnitIso C Ω).hom ≫ (stalkUnitIso (C.baseChange Ω).toScheme z').hom =
      E.map (stalkUnitIso C.toScheme (p.base z')).hom ≫ (stalkExtPullbackIsoUnit C z').hom := by
  let p := baseChangeProj C Ω
  let psh := p.toLRSHom.toShHom
  let pb := RingedSpaceModuleAdjunction.modulePullback psh
  let z_pt := p.base z'
  let O := C.toScheme.ringCatSheaf
  let O' := (C.baseChange Ω).toScheme.ringCatSheaf
  let Rx := TopCat.Presheaf.stalk (C := RingCat.{u}) O.obj z_pt
  let Rx' := TopCat.Presheaf.stalk (C := RingCat.{u}) O'.obj z'
  let R_z := C.toScheme.presheaf.stalk z_pt
  let R_z' := (C.baseChange Ω).toScheme.presheaf.stalk z'
  let eqRx : Rx ≃+* R_z := ringStalkRingEquiv C.toScheme z_pt
  let eqRx' : Rx' ≃+* R_z' := ringStalkRingEquiv (C.baseChange Ω).toScheme z'
  let fR : Rx →+* Rx' := (Stacks.RingedSpace.stalkRingMap psh z').hom
  let fS : R_z →+* R_z' := (p.stalkMap z').hom
  let F_C := stalkExtDecompFunctor C z_pt
  let F_Ω := stalkExtDecompFunctor (C.baseChange Ω) z'
  let E := ModuleCat.extendScalars.{u, u, u} fS
  let τ := stalkExtPullbackNatIso (C := C) Ω z'
  let adjS := ModuleCat.extendRestrictScalarsAdj.{u, u, u} fS
  let e_unit_C : F_C.obj (SheafOfModules.unit O) ≅ ModuleCat.of R_z R_z :=
    stalkUnitIso C.toScheme z_pt
  let e_unit_Ω : F_Ω.obj (SheafOfModules.unit O') ≅ ModuleCat.of R_z' R_z' :=
    stalkUnitIso (C.baseChange Ω).toScheme z'
  let e_R := stalkExtPullbackIsoUnit C z'
  have hL := adjS.homEquiv_unit (F_C.obj (SheafOfModules.unit O)) (ModuleCat.of R_z' R_z')
    (τ.inv.app (SheafOfModules.unit O) ≫ F_Ω.map (pullbackUnitIso C Ω).hom ≫ e_unit_Ω.hom)
  have hR := adjS.homEquiv_unit (F_C.obj (SheafOfModules.unit O)) (ModuleCat.of R_z' R_z')
    (E.map e_unit_C.hom ≫ e_R.hom)
  have hmid : adjS.unit.app (F_C.obj (SheafOfModules.unit O)) ≫
      (ModuleCat.restrictScalars fS).map
        (τ.inv.app (SheafOfModules.unit O) ≫ F_Ω.map (pullbackUnitIso C Ω).hom ≫ e_unit_Ω.hom) =
      adjS.unit.app (F_C.obj (SheafOfModules.unit O)) ≫
      (ModuleCat.restrictScalars fS).map (E.map e_unit_C.hom ≫ e_R.hom) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq
      (SheafOfModules.unit O).val.presheaf m
    let gs := (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
      (SheafOfModules.unit O).val.presheaf U z_pt hxU).hom s
    have h1 := stalkModulePullbackFunctorIso_inv_app_unit psh z'
      (SheafOfModules.unit O) U hxU s
    have h2 := @extendRestrictNatIso_inv_app_unit _ _ _ _
      (Stacks.RingedSpace.structureStalkCommRing C.toScheme.toSheafedSpace z_pt) _
      (Stacks.RingedSpace.structureStalkCommRing (C.baseChange Ω).toScheme.toSheafedSpace z') _
      eqRx eqRx' fR fS (ringStalkRingEquiv_stalkRingMap Ω z')
      ((AlgebraicGeometry.SheafOfModules.stalkFunctor O z_pt).obj (SheafOfModules.unit O)) gs
    have hpbU := congrArg (fun φ : SheafOfModules.unit O ⟶
          (RingedSpaceModuleAdjunction.modulePushforward psh).obj (SheafOfModules.unit O') =>
        (φ.val.app (op U)).hom s)
      (RingedSpaceModuleAdjunction.unit_app_unit_comp_modulePushforward_map psh)
    have hinv_τ : (τ.inv.app (SheafOfModules.unit O)).hom
          ((adjS.unit.app (F_C.obj (SheafOfModules.unit O))).hom gs) =
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (pb.obj (SheafOfModules.unit O)).val.presheaf
          (p ⁻¹ᵁ U) z' hxU).hom
          (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction psh).unit.app
            (SheafOfModules.unit O)).val.app (op U) s) :=
      (stalkExtPullbackNatIso_inv_app_apply (C := C) Ω z' (SheafOfModules.unit O)
        ((adjS.unit.app (F_C.obj (SheafOfModules.unit O))).hom gs)).trans
        ((congrArg (((Stacks.RingedSpace.stalkModulePullbackFunctorIso psh z').inv.app
          (SheafOfModules.unit O)).hom) h2).trans h1)
    have hstep1 : e_unit_Ω.hom.hom (((AlgebraicGeometry.SheafOfModules.stalkFunctor O' z').map
        (pullbackUnitIso C Ω).hom).hom
        ((τ.inv.app (SheafOfModules.unit O)).hom
          ((adjS.unit.app (F_C.obj (SheafOfModules.unit O))).hom gs))) =
      (stalkUnitIso (C.baseChange Ω).toScheme z').hom.hom
        ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (SheafOfModules.unit O').val.presheaf (p ⁻¹ᵁ U) z' hxU).hom
          (((pullbackUnitIso C Ω).hom.val.app (op (p ⁻¹ᵁ U))).hom
            (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction psh).unit.app
              (SheafOfModules.unit O)).val.app (op U) s))) :=
      (congrArg (fun x => e_unit_Ω.hom.hom (((AlgebraicGeometry.SheafOfModules.stalkFunctor O' z').map
        (pullbackUnitIso C Ω).hom).hom x)) hinv_τ).trans
        (congrArg e_unit_Ω.hom.hom
          (AlgebraicGeometry.SheafOfModules.stalkMap_germ O' z' (pullbackUnitIso C Ω).hom (p ⁻¹ᵁ U) hxU _))
    refine hstep1.trans ?_
    have hsect : ((pullbackUnitIso C Ω).hom.val.app (op (p ⁻¹ᵁ U))).hom
        (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction psh).unit.app
          (SheafOfModules.unit O)).val.app (op U) s) = (p.app U).hom s := hpbU
    refine ((congrArg (fun x => (stalkUnitIso (C.baseChange Ω).toScheme z').hom.hom
        ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (SheafOfModules.unit O').val.presheaf (p ⁻¹ᵁ U) z' hxU).hom x)) hsect).trans
      ((stalkUnitIso_hom_germ (C.baseChange Ω).toScheme z' (p ⁻¹ᵁ U) hxU ((p.app U).hom s)).trans
        (Scheme.Hom.germ_stalkMap_apply p U z' hxU s).symm)).trans ?_
    have hnat_u := congrArg (fun φ : F_C.obj (SheafOfModules.unit O) ⟶
          (ModuleCat.restrictScalars fS).obj (E.obj (ModuleCat.of R_z R_z)) =>
        φ.hom gs)
      (adjS.unit.naturality e_unit_C.hom)
    refine Eq.trans ?_ (congrArg e_R.hom.hom hnat_u)
    have hR1 : e_R.hom.hom ((adjS.unit.app (ModuleCat.of R_z R_z)).hom (e_unit_C.hom.hom gs)) =
        fS ((C.toScheme.presheaf.germ U z_pt hxU).hom s) :=
      (congrArg (fun x => e_R.hom.hom ((adjS.unit.app (ModuleCat.of R_z R_z)).hom x))
        (stalkUnitIso_hom_germ C.toScheme z_pt U hxU s)).trans
        (stalkExtPullbackIsoUnit_hom_unit C z' ((C.toScheme.presheaf.germ U z_pt hxU).hom s))
    exact hR1.symm
  exact (adjS.homEquiv (F_C.obj (SheafOfModules.unit O)) (ModuleCat.of R_z' R_z')).injective
    (hL.trans (hmid.trans hR.symm))

set_option backward.isDefEq.respectTransparency false in
omit [CharZero k] in
private lemma stalkExtPullback_hcot_sq (z' : (C.baseChange Ω).toScheme) :
    let p := baseChangeProj C Ω
    let z_pt := p.base z'
    let F_C := stalkExtDecompFunctor C z_pt
    let F_Ω := stalkExtDecompFunctor (C.baseChange Ω) z'
    let E := ModuleCat.extendScalars.{u, u, u} (p.stalkMap z').hom
    let e_cot_C : F_C.obj (curveCoverCotangentSheaf π) ≅
        ModuleCat.of (C.toScheme.presheaf.stalk z_pt)
          (@KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom.base z_pt))
            (C.toScheme.presheaf.stalk z_pt) _ _ (schemeStalkAlgebra π.toHom z_pt)) :=
      LinearEquiv.toModuleIso (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom z_pt)
    let e_cot_Ω : F_Ω.obj (curveCoverCotangentSheaf (CurveCover.baseChange Ω π)) ≅
        ModuleCat.of ((C.baseChange Ω).toScheme.presheaf.stalk z')
          (@KaehlerDifferential ((D.baseChange Ω).toScheme.presheaf.stalk
            ((CurveCover.baseChange Ω π).toHom.base z')) ((C.baseChange Ω).toScheme.presheaf.stalk z')
            _ _ (schemeStalkAlgebra (CurveCover.baseChange Ω π).toHom z')) :=
      LinearEquiv.toModuleIso (moduleOfDifferentials_stalkLinearEquiv_kaehler
        (CurveCover.baseChange Ω π).toHom z')
    E.map e_cot_C.hom ≫ (stalkExtPullbackIsoCotangent π Ω z').hom =
      (stalkExtPullbackNatIso (C := C) Ω z').inv.app (curveCoverCotangentSheaf π) ≫
        F_Ω.map (pullbackCotangentIso π Ω).hom ≫ e_cot_Ω.hom := by
  let p := baseChangeProj C Ω
  let psh := p.toLRSHom.toShHom
  let pb := RingedSpaceModuleAdjunction.modulePullback psh
  let z_pt := p.base z'
  let O := C.toScheme.ringCatSheaf
  let O' := (C.baseChange Ω).toScheme.ringCatSheaf
  let Rx := TopCat.Presheaf.stalk (C := RingCat.{u}) O.obj z_pt
  let Rx' := TopCat.Presheaf.stalk (C := RingCat.{u}) O'.obj z'
  let R_z := C.toScheme.presheaf.stalk z_pt
  let R_z' := (C.baseChange Ω).toScheme.presheaf.stalk z'
  let eqRx : Rx ≃+* R_z := ringStalkRingEquiv C.toScheme z_pt
  let eqRx' : Rx' ≃+* R_z' := ringStalkRingEquiv (C.baseChange Ω).toScheme z'
  let fR : Rx →+* Rx' := (Stacks.RingedSpace.stalkRingMap psh z').hom
  let fS : R_z →+* R_z' := (p.stalkMap z').hom
  let F_C := stalkExtDecompFunctor C z_pt
  let F_Ω := stalkExtDecompFunctor (C.baseChange Ω) z'
  let E := ModuleCat.extendScalars.{u, u, u} fS
  let τ := stalkExtPullbackNatIso (C := C) Ω z'
  let adjS := ModuleCat.extendRestrictScalarsAdj.{u, u, u} fS
  let e_cot_C : F_C.obj (curveCoverCotangentSheaf π) ≅
      ModuleCat.of R_z (@KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom.base z_pt))
        R_z _ _ (schemeStalkAlgebra π.toHom z_pt)) :=
    LinearEquiv.toModuleIso (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom z_pt)
  let e_cot_Ω : F_Ω.obj (curveCoverCotangentSheaf (CurveCover.baseChange Ω π)) ≅
      ModuleCat.of R_z' (@KaehlerDifferential ((D.baseChange Ω).toScheme.presheaf.stalk
        ((CurveCover.baseChange Ω π).toHom.base z')) R_z' _ _ (schemeStalkAlgebra (CurveCover.baseChange Ω π).toHom z')) :=
    LinearEquiv.toModuleIso (moduleOfDifferentials_stalkLinearEquiv_kaehler (CurveCover.baseChange Ω π).toHom z')
  let e_K := stalkExtPullbackIsoCotangent π Ω z'
  have hL := adjS.homEquiv_unit (F_C.obj (curveCoverCotangentSheaf π))
    (ModuleCat.of R_z' (@KaehlerDifferential _ R_z' _ _
      (schemeStalkAlgebra (CurveCover.baseChange Ω π).toHom z')))
    (E.map e_cot_C.hom ≫ e_K.hom)
  have hR := adjS.homEquiv_unit (F_C.obj (curveCoverCotangentSheaf π))
    (ModuleCat.of R_z' (@KaehlerDifferential _ R_z' _ _
      (schemeStalkAlgebra (CurveCover.baseChange Ω π).toHom z')))
    (τ.inv.app (curveCoverCotangentSheaf π) ≫ F_Ω.map (pullbackCotangentIso π Ω).hom ≫ e_cot_Ω.hom)
  have hmid : adjS.unit.app (F_C.obj (curveCoverCotangentSheaf π)) ≫
      (ModuleCat.restrictScalars fS).map (E.map e_cot_C.hom ≫ e_K.hom) =
      adjS.unit.app (F_C.obj (curveCoverCotangentSheaf π)) ≫
      (ModuleCat.restrictScalars fS).map
        (τ.inv.app (curveCoverCotangentSheaf π) ≫ F_Ω.map (pullbackCotangentIso π Ω).hom ≫ e_cot_Ω.hom) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    have hD : ∀ ω : @KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom.base z_pt))
        R_z _ _ (schemeStalkAlgebra π.toHom z_pt),
        (E.map e_cot_C.hom ≫ e_K.hom).hom
          ((adjS.unit.app (F_C.obj (curveCoverCotangentSheaf π))).hom (e_cot_C.inv.hom ω)) =
        (τ.inv.app (curveCoverCotangentSheaf π) ≫ F_Ω.map (pullbackCotangentIso π Ω).hom ≫
          e_cot_Ω.hom).hom
          ((adjS.unit.app (F_C.obj (curveCoverCotangentSheaf π))).hom (e_cot_C.inv.hom ω)) := by
      intro ω
      have hmem : ω ∈ (⊤ : Submodule R_z
          (@KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom.base z_pt))
            R_z _ _ (schemeStalkAlgebra π.toHom z_pt))) := Submodule.mem_top
      rw [← @KaehlerDifferential.span_range_derivation
        (D.toScheme.presheaf.stalk (π.toHom.base z_pt)) R_z _ _
        (schemeStalkAlgebra π.toHom z_pt)] at hmem
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨r, rfl⟩
        obtain ⟨U, hxU, a, ha⟩ := TopCat.Presheaf.exists_germ_eq C.toScheme.presheaf r
        subst ha
        have hex_germ : (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom z_pt).symm
            (@KaehlerDifferential.D _ _ _ _ (schemeStalkAlgebra π.toHom z_pt)
              ((C.toScheme.presheaf.germ U z_pt hxU).hom a)) =
            (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
              (curveCoverCotangentSheaf π).val.presheaf U z_pt hxU).hom
              ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation
                π.toHom.toLRSHom.toShHom).d a) :=
          (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom z_pt).symm_apply_eq.mpr
            (moduleOfDifferentials_stalkLinearEquiv_kaehler_germ π.toHom z_pt U hxU a).symm
        have hLHS : (E.map e_cot_C.hom ≫ e_K.hom).hom
            ((adjS.unit.app (F_C.obj (curveCoverCotangentSheaf π))).hom
              (e_cot_C.inv.hom (@KaehlerDifferential.D _ _ _ _ (schemeStalkAlgebra π.toHom z_pt)
                ((C.toScheme.presheaf.germ U z_pt hxU).hom a)))) =
            @KaehlerDifferential.D _ _ _ _ (schemeStalkAlgebra (CurveCover.baseChange Ω π).toHom z')
              (fS ((C.toScheme.presheaf.germ U z_pt hxU).hom a)) := by
          change e_K.hom.hom ((E.map e_cot_C.hom).hom
            ((adjS.unit.app (F_C.obj (curveCoverCotangentSheaf π))).hom (e_cot_C.inv.hom
              (@KaehlerDifferential.D _ _ _ _ (schemeStalkAlgebra π.toHom z_pt)
                ((C.toScheme.presheaf.germ U z_pt hxU).hom a))))) = _
          have hnat_u := congrArg (fun φ : F_C.obj (curveCoverCotangentSheaf π) ⟶
                (ModuleCat.restrictScalars fS).obj (E.obj (ModuleCat.of R_z
                  (@KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom.base z_pt))
                    R_z _ _ (schemeStalkAlgebra π.toHom z_pt)))) =>
              φ.hom (e_cot_C.inv.hom (@KaehlerDifferential.D _ _ _ _ (schemeStalkAlgebra π.toHom z_pt)
                ((C.toScheme.presheaf.germ U z_pt hxU).hom a))))
            (adjS.unit.naturality e_cot_C.hom)
          refine (congrArg e_K.hom.hom hnat_u.symm).trans ?_
          change e_K.hom.hom ((adjS.unit.app _).hom (e_cot_C.hom.hom (e_cot_C.inv.hom _))) = _
          rw [e_cot_C.inv_hom_id_apply]
          exact stalkExtPullbackIsoCotangent_hom_D π Ω z'
            ((C.toScheme.presheaf.germ U z_pt hxU).hom a)
        have heinv_eq : e_cot_C.inv.hom (@KaehlerDifferential.D _ _ _ _ (schemeStalkAlgebra π.toHom z_pt)
            ((C.toScheme.presheaf.germ U z_pt hxU).hom a)) =
            (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
              (curveCoverCotangentSheaf π).val.presheaf U z_pt hxU).hom
              ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation
                π.toHom.toLRSHom.toShHom).d a) := hex_germ
        let da := (Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation
          π.toHom.toLRSHom.toShHom).d a
        let gda := (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (curveCoverCotangentSheaf π).val.presheaf U z_pt hxU).hom da
        have h1 := stalkModulePullbackFunctorIso_inv_app_unit psh z'
          (curveCoverCotangentSheaf π) U hxU da
        have h2 := @extendRestrictNatIso_inv_app_unit _ _ _ _
          (Stacks.RingedSpace.structureStalkCommRing C.toScheme.toSheafedSpace z_pt) _
          (Stacks.RingedSpace.structureStalkCommRing (C.baseChange Ω).toScheme.toSheafedSpace z') _
          eqRx eqRx' fR fS (ringStalkRingEquiv_stalkRingMap Ω z')
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor O z_pt).obj (curveCoverCotangentSheaf π))
          gda
        have hinv_τ : (τ.inv.app (curveCoverCotangentSheaf π)).hom
              ((adjS.unit.app (F_C.obj (curveCoverCotangentSheaf π))).hom gda) =
            (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
              (pb.obj (curveCoverCotangentSheaf π)).val.presheaf (p ⁻¹ᵁ U) z' hxU).hom
              (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction psh).unit.app
                (curveCoverCotangentSheaf π)).val.app (op U) da) :=
          (stalkExtPullbackNatIso_inv_app_apply (C := C) Ω z' (curveCoverCotangentSheaf π)
            ((adjS.unit.app (F_C.obj (curveCoverCotangentSheaf π))).hom gda)).trans
            ((congrArg (((Stacks.RingedSpace.stalkModulePullbackFunctorIso psh z').inv.app
              (curveCoverCotangentSheaf π)).hom) h2).trans h1)
        have hdiff := Stacks.Sheaves.RingedSpaceDifferentials.differentialMap_isDifferentialMap
          psh π.toHom.toLRSHom.toShHom (CurveCover.baseChange Ω π).toHom.toLRSHom.toShHom
          (baseChangeProj D Ω).toLRSHom.toShHom
          (by have hw := congrArg Scheme.Hom.toLRSHom (isPullback_baseChangeCover Ω π).w
              exact congrArg LocallyRingedSpace.Hom.toShHom hw)
          U a
        rw [hLHS, heinv_eq]
        have hstep1 := (congrArg (fun x =>
            (moduleOfDifferentials_stalkLinearEquiv_kaehler (CurveCover.baseChange Ω π).toHom z')
              (((AlgebraicGeometry.SheafOfModules.stalkFunctor O' z').map (pullbackCotangentIso π Ω).hom).hom x))
            hinv_τ).trans
          (congrArg (moduleOfDifferentials_stalkLinearEquiv_kaehler (CurveCover.baseChange Ω π).toHom z')
            (AlgebraicGeometry.SheafOfModules.stalkMap_germ O' z' (pullbackCotangentIso π Ω).hom (p ⁻¹ᵁ U) hxU _))
        refine Eq.trans ?_ hstep1.symm
        have hdiff' : ((pullbackCotangentIso π Ω).hom.val.app (op (p ⁻¹ᵁ U))).hom
            (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction psh).unit.app
              (curveCoverCotangentSheaf π)).val.app (op U) da) =
            (Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation
              (CurveCover.baseChange Ω π).toHom.toLRSHom.toShHom).d ((p.app U).hom a) := hdiff
        exact ((congrArg (fun x =>
            (moduleOfDifferentials_stalkLinearEquiv_kaehler (CurveCover.baseChange Ω π).toHom z')
              ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
                (curveCoverCotangentSheaf (CurveCover.baseChange Ω π)).val.presheaf (p ⁻¹ᵁ U) z' hxU).hom x))
            hdiff').trans
          ((moduleOfDifferentials_stalkLinearEquiv_kaehler_germ (CurveCover.baseChange Ω π).toHom z'
              (p ⁻¹ᵁ U) hxU ((p.app U).hom a)).trans
            (congrArg (@KaehlerDifferential.D _ _ _ _ (schemeStalkAlgebra (CurveCover.baseChange Ω π).toHom z')) (Scheme.Hom.germ_stalkMap_apply p U z' hxU a).symm))).symm
      · rw [map_zero e_cot_C.inv.hom,
          map_zero (adjS.unit.app (F_C.obj (curveCoverCotangentSheaf π))).hom]
        exact (map_zero _).trans (map_zero _).symm
      · intro ω₁ ω₂ _ _ h1 h2
        rw [map_add e_cot_C.inv.hom,
          map_add (adjS.unit.app (F_C.obj (curveCoverCotangentSheaf π))).hom,
          map_add (E.map e_cot_C.hom ≫ e_K.hom).hom,
          map_add (τ.inv.app (curveCoverCotangentSheaf π) ≫
            F_Ω.map (pullbackCotangentIso π Ω).hom ≫ e_cot_Ω.hom).hom]
        exact congrArg₂ (· + ·) h1 h2
      · intro r ω _ hω
        have hr : e_cot_C.inv.hom (r • ω) = r • e_cot_C.inv.hom ω := e_cot_C.inv.hom.map_smul r ω
        rw [hr]
        simp only [ModuleCat.hom_comp] at hω ⊢
        let uω : E.obj (F_C.obj (curveCoverCotangentSheaf π)) :=
          (adjS.unit.app (F_C.obj (curveCoverCotangentSheaf π))).hom (e_cot_C.inv.hom ω)
        have hu1 : (adjS.unit.app (F_C.obj (curveCoverCotangentSheaf π))).hom
            (r • e_cot_C.inv.hom ω) = fS r • uω :=
          ((adjS.unit.app (F_C.obj (curveCoverCotangentSheaf π))).hom).map_smul r
            (e_cot_C.inv.hom ω)
        rw [hu1]
        change e_K.hom.hom ((E.map e_cot_C.hom).hom (fS r • uω)) =
          e_cot_Ω.hom.hom ((F_Ω.map (pullbackCotangentIso π Ω).hom).hom
            ((τ.inv.app (curveCoverCotangentSheaf π)).hom (fS r • uω)))
        rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
          LinearMap.map_smul, LinearMap.map_smul]
        exact congrArg (fS r • ·) hω
    have hm := hD (e_cot_C.hom.hom m)
    rw [e_cot_C.hom_inv_id_apply] at hm
    exact hm
  exact (adjS.homEquiv (F_C.obj (curveCoverCotangentSheaf π))
    (ModuleCat.of R_z' (@KaehlerDifferential _ R_z' _ _
      (schemeStalkAlgebra (CurveCover.baseChange Ω π).toHom z')))).injective
    (hL.trans (hmid.trans hR.symm))

set_option backward.isDefEq.respectTransparency false in
/-- Helper: `stalkExtDecomp_extPullbackMap` with explicit exactness instances on `E`, `F_C`, `F_Ω`. -/
theorem stalkExtDecomp_extPullbackMap_of
    (v : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
    (z' : @ramificationSupportFinset Ω _
      (charZero_of_injective_algebraMap (algebraMap k Ω).injective)
      (C.baseChange Ω) (D.baseChange Ω) (CurveCover.baseChange Ω π))
    [(RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom).Additive]
    [PreservesFiniteLimits (RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom)]
    [PreservesFiniteColimits (RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom)]
    [(ModuleCat.extendScalars.{u, u, u} ((baseChangeProj C Ω).stalkMap z'.1).hom).Additive]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} ((baseChangeProj C Ω).stalkMap z'.1).hom)]
    [PreservesFiniteColimits (ModuleCat.extendScalars.{u, u, u} ((baseChangeProj C Ω).stalkMap z'.1).hom)]
    [(stalkExtDecompFunctor C ((baseChangeProj C Ω).base z'.1)).Additive]
    [PreservesFiniteLimits (stalkExtDecompFunctor C ((baseChangeProj C Ω).base z'.1))]
    [PreservesFiniteColimits (stalkExtDecompFunctor C ((baseChangeProj C Ω).base z'.1))]
    [(stalkExtDecompFunctor (C.baseChange Ω) z'.1).Additive]
    [PreservesFiniteLimits (stalkExtDecompFunctor (C.baseChange Ω) z'.1)]
    [PreservesFiniteColimits (stalkExtDecompFunctor (C.baseChange Ω) z'.1)] :
    @stalkExtDecomp Ω _ (charZero_of_injective_algebraMap (algebraMap k Ω).injective) _ _
        (CurveCover.baseChange Ω π) (extPullbackMap π Ω v) z' =
      stalkExtPullbackMap π Ω z'
        (stalkExtDecomp π v
          ⟨(baseChangeProj C Ω).base z'.1,
            (mem_ramificationSupportFinset_baseChange_iff π Ω z'.1).mp z'.2⟩) := by
  let p := baseChangeProj C Ω
  let pb : SheafOfModules C.toScheme.ringCatSheaf ⥤
      SheafOfModules (C.baseChange Ω).toScheme.ringCatSheaf :=
    RingedSpaceModuleAdjunction.modulePullback p.toLRSHom.toShHom
  let z : ramificationSupportFinset π :=
    ⟨p.base z'.1, (mem_ramificationSupportFinset_baseChange_iff π Ω z'.1).mp z'.2⟩
  let O := C.toScheme.ringCatSheaf
  let O' := (C.baseChange Ω).toScheme.ringCatSheaf
  let R_z := C.toScheme.presheaf.stalk z.1
  let R_z' := (C.baseChange Ω).toScheme.presheaf.stalk z'.1
  let fS : R_z →+* R_z' := (p.stalkMap z'.1).hom
  let F_C := stalkExtDecompFunctor C z.1
  let F_Ω := stalkExtDecompFunctor (C.baseChange Ω) z'.1
  let E := ModuleCat.extendScalars.{u, u, u} fS
  have _hpb_add : pb.Additive := inferInstanceAs
    ((RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom).Additive)
  have _hpb_lim : PreservesFiniteLimits pb := inferInstanceAs
    (PreservesFiniteLimits (RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom))
  have _hpb_colim : PreservesFiniteColimits pb := inferInstanceAs
    (PreservesFiniteColimits (RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom))
  have _hE_add : E.Additive := inferInstanceAs
    ((ModuleCat.extendScalars.{u, u, u} ((baseChangeProj C Ω).stalkMap z'.1).hom).Additive)
  have _hE_lim : PreservesFiniteLimits E := inferInstanceAs
    (PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} ((baseChangeProj C Ω).stalkMap z'.1).hom))
  have _hE_colim : PreservesFiniteColimits E := inferInstanceAs
    (PreservesFiniteColimits (ModuleCat.extendScalars.{u, u, u} ((baseChangeProj C Ω).stalkMap z'.1).hom))
  have _hFC_add : F_C.Additive := inferInstanceAs
    ((stalkExtDecompFunctor C ((baseChangeProj C Ω).base z'.1)).Additive)
  have _hFC_lim : PreservesFiniteLimits F_C := inferInstanceAs
    (PreservesFiniteLimits (stalkExtDecompFunctor C ((baseChangeProj C Ω).base z'.1)))
  have _hFC_colim : PreservesFiniteColimits F_C := inferInstanceAs
    (PreservesFiniteColimits (stalkExtDecompFunctor C ((baseChangeProj C Ω).base z'.1)))
  have _hFΩ_add : F_Ω.Additive := inferInstanceAs
    ((stalkExtDecompFunctor (C.baseChange Ω) z'.1).Additive)
  have _hFΩ_lim : PreservesFiniteLimits F_Ω := inferInstanceAs
    (PreservesFiniteLimits (stalkExtDecompFunctor (C.baseChange Ω) z'.1))
  have _hFΩ_colim : PreservesFiniteColimits F_Ω := inferInstanceAs
    (PreservesFiniteColimits (stalkExtDecompFunctor (C.baseChange Ω) z'.1))
  have _hpbF_add : (pb ⋙ F_Ω).Additive := inferInstance
  have _hpbF_lim : PreservesFiniteLimits (pb ⋙ F_Ω) :=
    Limits.comp_preservesFiniteLimits pb F_Ω
  have _hpbF_colim : PreservesFiniteColimits (pb ⋙ F_Ω) :=
    Limits.comp_preservesFiniteColimits pb F_Ω
  have _hFCE_add : (F_C ⋙ E).Additive := inferInstance
  have _hFCE_lim : PreservesFiniteLimits (F_C ⋙ E) :=
    Limits.comp_preservesFiniteLimits F_C E
  have _hFCE_colim : PreservesFiniteColimits (F_C ⋙ E) :=
    Limits.comp_preservesFiniteColimits F_C E
  let τ : pb ⋙ F_Ω ≅ F_C ⋙ E := stalkExtPullbackNatIso (C := C) Ω z'.1
  let e_unit_C : F_C.obj (SheafOfModules.unit O) ≅ ModuleCat.of R_z R_z :=
    stalkUnitIso C.toScheme z.1
  let e_unit_Ω : F_Ω.obj (SheafOfModules.unit O') ≅ ModuleCat.of R_z' R_z' :=
    stalkUnitIso (C.baseChange Ω).toScheme z'.1
  let e_cot_C : F_C.obj (curveCoverCotangentSheaf π) ≅
      ModuleCat.of R_z (@KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom.base z.1))
        R_z _ _ (schemeStalkAlgebra π.toHom z.1)) :=
    LinearEquiv.toModuleIso (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom z.1)
  let e_cot_Ω : F_Ω.obj (curveCoverCotangentSheaf (CurveCover.baseChange Ω π)) ≅
      ModuleCat.of R_z' (@KaehlerDifferential ((D.baseChange Ω).toScheme.presheaf.stalk
        ((CurveCover.baseChange Ω π).toHom.base z'.1)) R_z' _ _ (schemeStalkAlgebra (CurveCover.baseChange Ω π).toHom z'.1)) :=
    LinearEquiv.toModuleIso (moduleOfDifferentials_stalkLinearEquiv_kaehler (CurveCover.baseChange Ω π).toHom z'.1)
  let e_R := stalkExtPullbackIsoUnit C z'.1
  let e_K := stalkExtPullbackIsoCotangent π Ω z'.1
  have hunit_sq : τ.inv.app (SheafOfModules.unit O) ≫
      F_Ω.map (pullbackUnitIso C Ω).hom ≫ e_unit_Ω.hom =
      E.map e_unit_C.hom ≫ e_R.hom :=
    stalkExtPullback_hunit_sq (C := C) Ω z'.1
  have hcot_sq : E.map e_cot_C.hom ≫ e_K.hom =
      τ.inv.app (curveCoverCotangentSheaf π) ≫ F_Ω.map (pullbackCotangentIso π Ω).hom ≫ e_cot_Ω.hom :=
    stalkExtPullback_hcot_sq π Ω z'.1
  have hcot_inv_sq : (e_K.inv ≫ E.map e_cot_C.inv) ≫ τ.inv.app (curveCoverCotangentSheaf π) =
      e_cot_Ω.inv ≫ F_Ω.map (pullbackCotangentIso π Ω).inv := by
    have _hiso_pb0 : IsIso (pullbackCotangentIso π Ω).hom :=
      Iso.isIso_hom (pullbackCotangentIso π Ω)
    have _hiso_pb : IsIso (F_Ω.map (pullbackCotangentIso π Ω).hom) :=
      Functor.map_isIso F_Ω (pullbackCotangentIso π Ω).hom
    have _hiso_comp : IsIso (F_Ω.map (pullbackCotangentIso π Ω).hom ≫ e_cot_Ω.hom) :=
      IsIso.comp_isIso
    apply (cancel_mono (F_Ω.map (pullbackCotangentIso π Ω).hom ≫ e_cot_Ω.hom)).mp
    calc ((e_K.inv ≫ E.map e_cot_C.inv) ≫ τ.inv.app (curveCoverCotangentSheaf π)) ≫
          (F_Ω.map (pullbackCotangentIso π Ω).hom ≫ e_cot_Ω.hom)
        = (e_K.inv ≫ E.map e_cot_C.inv) ≫ (τ.inv.app (curveCoverCotangentSheaf π) ≫
            F_Ω.map (pullbackCotangentIso π Ω).hom ≫ e_cot_Ω.hom) := by simp [Category.assoc]
      _ = (e_K.inv ≫ E.map e_cot_C.inv) ≫ (E.map e_cot_C.hom ≫ e_K.hom) := by rw [hcot_sq]
      _ = 𝟙 _ := by
          rw [Category.assoc, ← Category.assoc (E.map e_cot_C.inv), ← E.map_comp,
            e_cot_C.inv_hom_id, E.map_id, Category.id_comp, e_K.inv_hom_id]
      _ = (e_cot_Ω.inv ≫ F_Ω.map (pullbackCotangentIso π Ω).inv) ≫
            (F_Ω.map (pullbackCotangentIso π Ω).hom ≫ e_cot_Ω.hom) := by
          rw [Category.assoc, ← Category.assoc (F_Ω.map (pullbackCotangentIso π Ω).inv), ← F_Ω.map_comp,
            Iso.inv_hom_id, F_Ω.map_id, Category.id_comp, e_cot_Ω.inv_hom_id]
  have hnat := Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp v τ.inv
  dsimp only [stalkExtDecomp, stalkExtDecomp_of, stalkExtDecompTotal, equivOfBijectiveOn,
    equivOfBijectiveAux, piLinearMapOf, stalkExtDecompCoord, stalkExtDecompFunctor,
    LinearEquiv.ofBijective_apply, LinearMap.pi_apply, LinearMap.coe_mk, AddHom.coe_mk,
    extPullbackMap, extLinearMapOf, extPullbackFun, stalkExtPullbackMap, stalkExtPullbackMap_of]
  change ((Abelian.Ext.mk₀ e_cot_Ω.inv).comp
      (Abelian.Ext.mapExactFunctor F_Ω (((Abelian.Ext.mk₀ (pullbackCotangentIso π Ω).inv).comp
        (Abelian.Ext.mapExactFunctor pb v) (zero_add 1)).comp
        (Abelian.Ext.mk₀ (pullbackUnitIso C Ω).hom) (add_zero 1))) (zero_add 1)).comp
      (Abelian.Ext.mk₀ e_unit_Ω.hom) (add_zero 1) =
    ((Abelian.Ext.mk₀ e_K.inv).comp
      (Abelian.Ext.mapExactFunctor E (((Abelian.Ext.mk₀ e_cot_C.inv).comp
        (Abelian.Ext.mapExactFunctor F_C v) (zero_add 1)).comp
        (Abelian.Ext.mk₀ e_unit_C.hom) (add_zero 1))) (zero_add 1)).comp
      (Abelian.Ext.mk₀ e_R.hom) (add_zero 1)
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_comp,
    Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mapExactFunctor_mk₀,
    Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_comp,
    Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mapExactFunctor_mk₀,
    ← Abelian.Ext.comp_mapExactFunctor v pb F_Ω, ← Abelian.Ext.comp_mapExactFunctor v F_C E,
    Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_third_deg_zero,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
    Abelian.Ext.mk₀_comp_mk₀,
    Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_third_deg_zero,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
    Abelian.Ext.mk₀_comp_mk₀,
    ← hunit_sq, ← Abelian.Ext.mk₀_comp_mk₀ (τ.inv.app (SheafOfModules.unit O)),
    ← Abelian.Ext.comp_assoc_of_second_deg_zero, hnat,
    Abelian.Ext.comp_assoc_of_third_deg_zero,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
    Abelian.Ext.mk₀_comp_mk₀, hcot_inv_sq]

/-- `stalkExtDecomp` intertwines `extPullbackMap` with `stalkExtPullbackMap`. -/
theorem stalkExtDecomp_extPullbackMap (v : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
    (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
    (z' : @ramificationSupportFinset Ω _
      (charZero_of_injective_algebraMap (algebraMap k Ω).injective)
      (C.baseChange Ω) (D.baseChange Ω) (CurveCover.baseChange Ω π)) :
    @stalkExtDecomp Ω _ (charZero_of_injective_algebraMap (algebraMap k Ω).injective) _ _
        (CurveCover.baseChange Ω π) (extPullbackMap π Ω v) z' =
      stalkExtPullbackMap π Ω z'
        (stalkExtDecomp π v
          ⟨(baseChangeProj C Ω).base z'.1,
            (mem_ramificationSupportFinset_baseChange_iff π Ω z'.1).mp z'.2⟩) :=
  @stalkExtDecomp_extPullbackMap_of k _ _ C D π Ω _ _ v z'
    (RingedSpaceModuleAdjunction.modulePullback_additive _) inferInstance inferInstance
    inferInstance (ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (Flat.stalkMap (baseChangeProj C Ω) z'.1)) inferInstance
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance

/-- `stalkExtDecomp` intertwines `extBaseChangeEquiv` on `c ⊗ₜ[k] v` with `c • stalkExtPullbackMap`. -/
theorem stalkExtDecomp_extBaseChangeEquiv (c : Ω)
    (v : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
    (z' : @ramificationSupportFinset Ω _
      (charZero_of_injective_algebraMap (algebraMap k Ω).injective)
      (C.baseChange Ω) (D.baseChange Ω) (CurveCover.baseChange Ω π)) :
    let _instModk := extModuleOfLinear (schemeSectionLinear.{u} C.str)
      (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1
    let _instModΩ := moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra (C.baseChange Ω) z'.1)
      (ModuleCat.of ((C.baseChange Ω).toScheme.presheaf.stalk z'.1)
        (@KaehlerDifferential ((D.baseChange Ω).toScheme.presheaf.stalk ((CurveCover.baseChange Ω π).toHom.base z'.1))
          ((C.baseChange Ω).toScheme.presheaf.stalk z'.1) _ _
          (schemeStalkAlgebra (CurveCover.baseChange Ω π).toHom z'.1)))
      (ModuleCat.of ((C.baseChange Ω).toScheme.presheaf.stalk z'.1)
        ((C.baseChange Ω).toScheme.presheaf.stalk z'.1)) 1
    @stalkExtDecomp Ω _ (charZero_of_injective_algebraMap (algebraMap k Ω).injective) _ _
        (CurveCover.baseChange Ω π) (extBaseChangeEquiv π Ω (c ⊗ₜ[k] v)) z' =
      @HSMul.hSMul Ω _ _ (@instHSMul _ _ _instModΩ.toSMul) c
        (stalkExtPullbackMap π Ω z'
          (stalkExtDecomp π v
            ⟨(baseChangeProj C Ω).base z'.1,
              (mem_ramificationSupportFinset_baseChange_iff π Ω z'.1).mp z'.2⟩)) := by
  intro _instModk _instModΩ
  have h1 := extBaseChangeEquiv_tmul π Ω c v
  dsimp only at h1
  let _instCZ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  let _instModΩ_glob := extModuleOfLinear (schemeSectionLinear.{u} (C.baseChange Ω).str)
    (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
    (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1
  have hsm := (@stalkExtDecomp Ω _ _instCZ _ _ (CurveCover.baseChange Ω π)).map_smul c
    (extPullbackMap π Ω v)
  have hsm_z' : @stalkExtDecomp Ω _ _instCZ _ _ (CurveCover.baseChange Ω π)
      (c • extPullbackMap π Ω v) z' =
      @HSMul.hSMul Ω _ _ (@instHSMul _ _ _instModΩ.toSMul) c
        (@stalkExtDecomp Ω _ _instCZ _ _ (CurveCover.baseChange Ω π) (extPullbackMap π Ω v) z') :=
    congrArg (fun f => f z') hsm
  rw [h1, hsm_z']
  exact congrArg (fun x => @HSMul.hSMul Ω _ _ (@instHSMul _ _ _instModΩ.toSMul) c x)
    (stalkExtDecomp_extPullbackMap π Ω v z')

/-- `Ω`-algebra equivalence between `Ω ⊗[k] (R ⧸ I)` and `Π i, S i ⧸ J i` over explicit
base algebras on `R` and each `S i`. -/
abbrev TensorQuotPiAlgEquiv (k Ω R : Type u) [Field k] [Field Ω] [Algebra k Ω]
    [CommRing R] [_algR : Algebra k R] (I : Ideal R)
    {ι : Type*} (S : ι → Type u) [∀ i, CommRing (S i)] [_algS : ∀ i, Algebra Ω (S i)]
    (J : ∀ i, Ideal (S i)) : Type _ :=
  (Ω ⊗[k] (R ⧸ I)) ≃ₐ[Ω] (∀ i, S i ⧸ J i)

/-- Helper: step 1 of `chartQuot_baseChange_pi_artinian` via affine pushout base change. -/
def chartQuotStep1Equiv
    {A B' R_z : Type u} [CommRing A] [CommRing B'] [CommRing R_z]
    [algkA : Algebra k A] [algΩB' : Algebra Ω B'] [algAB' : Algebra A B'] [algkB' : Algebra k B']
    [hTowerΩ : IsScalarTower k Ω B'] [hTowerA : IsScalarTower k A B']
    [hPush : Algebra.IsPushout k Ω A B'] [algkR : Algebra k R_z]
    (m : A) (m_z : R_z)
    (e_stalk_k : (A ⧸ Ideal.span {m}) ≃ₐ[k] (R_z ⧸ Ideal.span {m_z})) :
    (Ω ⊗[k] (R_z ⧸ Ideal.span {m_z})) ≃ₐ[Ω]
      (B' ⧸ Ideal.span {algebraMap A B' m}) := by
  let e1_k := Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[k] Ω) e_stalk_k.symm
  let e1 : (Ω ⊗[k] (R_z ⧸ Ideal.span {m_z})) ≃ₐ[Ω] (Ω ⊗[k] (A ⧸ Ideal.span {m})) :=
    AlgEquiv.ofRingEquiv (f := e1_k.toRingEquiv) fun c => by
      change e1_k (algebraMap Ω (Ω ⊗[k] _) c) = algebraMap Ω (Ω ⊗[k] _) c
      rw [Algebra.TensorProduct.algebraMap_apply]
      change e1_k (c ⊗ₜ[k] 1) = c ⊗ₜ[k] 1
      simp [e1_k]
  let e2 : (Ω ⊗[k] (A ⧸ Ideal.span {m})) ≃ₐ[Ω] (B' ⧸ Ideal.span {algebraMap A B' m}) :=
    (quotBaseChangeAlgEquiv (k := k) (Ω := Ω) (A := A) (B' := B') (Ideal.span {m})).trans
      (Ideal.quotientEquivAlgOfEq Ω (by rw [Ideal.map_span, Set.image_singleton] :
        Ideal.map (algebraMap A B') (Ideal.span {m}) = Ideal.span {algebraMap A B' m}))
  exact e1.trans e2

omit [CharZero k] in
/-- Helper: finiteness of the base-changed local quotient ring `B' ⧸ Ideal.span {algebraMap A B' m}`. -/
theorem chartQuotStep1Finite
    {A B' : Type u} [CommRing A] [CommRing B']
    [algkA : Algebra k A] [algΩB' : Algebra Ω B'] [algAB' : Algebra A B'] [algkB' : Algebra k B']
    [hTowerΩ : IsScalarTower k Ω B'] [hTowerA : IsScalarTower k A B']
    [hPush : Algebra.IsPushout k Ω A B']
    (m : A) [hfin : Module.Finite k (A ⧸ Ideal.span {m})] :
    FiniteDimensional Ω (B' ⧸ Ideal.span {algebraMap A B' m}) := by
  let e2 : (Ω ⊗[k] (A ⧸ Ideal.span {m})) ≃ₐ[Ω] (B' ⧸ Ideal.span {algebraMap A B' m}) :=
    (quotBaseChangeAlgEquiv (k := k) (Ω := Ω) (A := A) (B' := B') (Ideal.span {m})).trans
      (Ideal.quotientEquivAlgOfEq Ω (by rw [Ideal.map_span, Set.image_singleton] :
        Ideal.map (algebraMap A B') (Ideal.span {m}) = Ideal.span {algebraMap A B' m}))
  have _hfin_tens : Module.Finite Ω (Ω ⊗[k] (A ⧸ Ideal.span {m})) := inferInstance
  exact Module.Finite.equiv e2.toLinearEquiv

omit [CharZero k] in
/-- Helper: Artinianity of the base-changed local quotient ring `B' ⧸ Ideal.span {algebraMap A B' m}`. -/
theorem chartQuotStep1Artinian
    {A B' : Type u} [CommRing A] [CommRing B']
    [algkA : Algebra k A] [algΩB' : Algebra Ω B'] [algAB' : Algebra A B'] [algkB' : Algebra k B']
    [hTowerΩ : IsScalarTower k Ω B'] [hTowerA : IsScalarTower k A B']
    [hPush : Algebra.IsPushout k Ω A B']
    (m : A) [hfin : Module.Finite k (A ⧸ Ideal.span {m})] :
    IsArtinianRing (B' ⧸ Ideal.span {algebraMap A B' m}) := by
  have _hfin := chartQuotStep1Finite (k := k) (Ω := Ω) (A := A) (B' := B')
    (algkA := algkA) (algΩB' := algΩB') (algAB' := algAB') (algkB' := algkB')
    (hTowerΩ := hTowerΩ) (hTowerA := hTowerA) (hPush := hPush) m (hfin := hfin)
  exact isArtinian_of_tower Ω inferInstance

/-- Helper: step 2 of `chartQuot_baseChange_pi_artinian` via Artinian CRT splitting. -/
def chartQuotStep2Equiv
    {B' : Type u} [CommRing B'] [Algebra Ω B'] (mΩ : B')
    [FiniteDimensional Ω (B' ⧸ Ideal.span {mΩ})]
    {ι : Type*} (equivFiber : MaximalSpectrum (B' ⧸ Ideal.span {mΩ}) ≃ ι)
    (S_ι : ι → Type u) [∀ i, CommRing (S_ι i)]
    [∀ i, Algebra Ω (S_ι i)] [∀ i, Algebra B' (S_ι i)] [∀ i, IsScalarTower Ω B' (S_ι i)]
    [∀ M : MaximalSpectrum (B' ⧸ Ideal.span {mΩ}),
      IsLocalization.AtPrime (S_ι (equivFiber M))
        (M.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {mΩ})))]
    (m_ι : ∀ i, S_ι i) (hm_ι : ∀ i, m_ι i = algebraMap B' (S_ι i) mΩ) :
    (B' ⧸ Ideal.span {mΩ}) ≃ₐ[Ω] (∀ i, S_ι i ⧸ Ideal.span {m_ι i}) := by
  let S_loc : MaximalSpectrum (B' ⧸ Ideal.span {mΩ}) → Type u := fun M => S_ι (equivFiber M)
  let e3 := artinianQuotAlgEquivPiAtPrime (Ω := Ω) (Ideal.span {mΩ}) S_loc
  let e4 : (∀ M : MaximalSpectrum (B' ⧸ Ideal.span {mΩ}),
        S_loc M ⧸ (Ideal.span {mΩ}).map (algebraMap B' (S_loc M))) ≃ₐ[Ω]
      (∀ M : MaximalSpectrum (B' ⧸ Ideal.span {mΩ}),
        S_loc M ⧸ Ideal.span {m_ι (equivFiber M)}) :=
    AlgEquiv.piCongrRight fun M =>
      Ideal.quotientEquivAlgOfEq Ω (by rw [Ideal.map_span, Set.image_singleton, ← hm_ι])
  let F_alg : ι → Type u := fun i => S_ι i ⧸ Ideal.span {m_ι i}
  let e5 : (∀ M : MaximalSpectrum (B' ⧸ Ideal.span {mΩ}), F_alg (equivFiber M)) ≃ₐ[Ω]
      (∀ i : ι, F_alg i) :=
    AlgEquiv.piCongrLeft (R := Ω) F_alg equivFiber
  exact e3.trans (e4.trans e5)

/-- Artinian Chinese Remainder splitting of the base-changed local quotient ring over an
isolating chart `(W_z, m_z)` into its stalks at points `z'` of `ramificationSupportFinset (CurveCover.baseChange Ω π)`
lying over `z`. -/
def chartQuot_baseChange_pi_artinian (charts : IsolatingCharts π)
    (z : ramificationSupportFinset π) :
    let p := baseChangeProj C Ω
    let WΩ := p ⁻¹ᵁ charts.W z
    let mΩ := (p.app (charts.W z)).hom (isolatingChartGen π charts z)
    @TensorQuotPiAlgEquiv k Ω (C.toScheme.presheaf.stalk z.1) _ _ _ _
      (smoothCurveStalkAlgebra C z.1) (Ideal.span {isolatingChartStalkGen π charts z})
      {z' : @ramificationSupportFinset Ω _
        (charZero_of_injective_algebraMap (algebraMap k Ω).injective)
        (C.baseChange Ω) (D.baseChange Ω) (CurveCover.baseChange Ω π) // p.base z'.1 = z.1}
      (fun z' => (C.baseChange Ω).toScheme.presheaf.stalk z'.1.1) _
      (fun z' => smoothCurveStalkAlgebra (C.baseChange Ω) z'.1.1)
      (fun z' => Ideal.span (Set.singleton (((C.baseChange Ω).toScheme.presheaf.germ WΩ z'.1.1
        (show p.base z'.1.1 ∈ charts.W z from z'.2.symm ▸ charts.hzW z)).hom mΩ))) := by
  classical
  let p := baseChangeProj C Ω
  let W := charts.W z
  let hW := charts.hW z
  let WΩ := p ⁻¹ᵁ W
  let hWΩ : IsAffineOpen WΩ := hW.preimage p
  let m := isolatingChartGen π charts z
  let mΩ := (p.app W).hom m
  let hspec := (chart_shortExact_jShriek π (charts.hV z) hW (charts.hWV z)
    ⟨⟨z.1, charts.hzW z⟩⟩ (charts.hstdV z) (charts.hstdW z)).choose_spec.choose_spec.choose_spec.choose_spec
  let hm_ne0 : m ≠ 0 := hspec.2.2.1
  let hideal : (ramificationIdealOfHom π.toHom).ideal ⟨W, hW⟩ = Ideal.span {m} := hspec.2.2.2.2
  let algkW : Algebra k Γ(C.toScheme, W) := (schemeSectionScalarHom C.str (op W)).toAlgebra
  let algΩW' : Algebra Ω Γ((C.baseChange Ω).toScheme, WΩ) :=
    (schemeSectionScalarHom (C.baseChange Ω).str (op WΩ)).toAlgebra
  let algWW' : Algebra Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ) :=
    (p.app W).hom.toAlgebra
  let algkW' : Algebra k Γ((C.baseChange Ω).toScheme, WΩ) :=
    (algWW'.algebraMap.comp algkW.algebraMap).toAlgebra
  let _t1 : @IsScalarTower k Ω Γ((C.baseChange Ω).toScheme, WΩ)
      inferInstance algΩW'.toSMul algkW'.toSMul :=
    @IsScalarTower.of_algebraMap_eq k Ω Γ((C.baseChange Ω).toScheme, WΩ)
      _ _ _ _ algΩW' algkW' fun c => schemeSectionScalarHom_baseChangeProj C Ω W c
  let _t2 : @IsScalarTower k Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ)
      algkW.toSMul algWW'.toSMul algkW'.toSMul :=
    @IsScalarTower.of_algebraMap_eq k Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ)
      _ _ _ algkW algWW' algkW' fun _ => rfl
  let _hpush := isPushout_preimage_baseChangeProj C Ω hW
  let e_stalk_k : AlgEquivOn k
      (idealQuotientAlgebraOf algkW (Ideal.span {m}))
      (idealQuotientAlgebraOf (smoothCurveStalkAlgebra C z.1)
        (Ideal.span {isolatingChartStalkGen π charts z})) :=
    chartSectionQuotEquivStalkQuot π z.2 hW (charts.hzW z) (charts.hW_iso z) m hideal
  let e12 := chartQuotStep1Equiv (k := k) (Ω := Ω) (A := Γ(C.toScheme, W))
    (B' := Γ((C.baseChange Ω).toScheme, WΩ)) (R_z := C.toScheme.presheaf.stalk z.1)
    (algkA := algkW) (algΩB' := algΩW') (algAB' := algWW') (algkB' := algkW')
    (hTowerΩ := _t1) (hTowerA := _t2) (hPush := _hpush)
    (algkR := smoothCurveStalkAlgebra C z.1) m (isolatingChartStalkGen π charts z) e_stalk_k
  let _hfin_k := finite_sectionQuot_of_chart π z.2 hW (charts.hzW z) (charts.hW_iso z) m hm_ne0 hideal
  let _instFin : FiniteDimensional Ω (Γ((C.baseChange Ω).toScheme, WΩ) ⧸ Ideal.span {mΩ}) :=
    chartQuotStep1Finite (k := k) (Ω := Ω) (A := Γ(C.toScheme, W))
      (B' := Γ((C.baseChange Ω).toScheme, WΩ)) (algkA := algkW) (algΩB' := algΩW')
      (algAB' := algWW') (algkB' := algkW') (hTowerΩ := _t1) (hTowerA := _t2)
      (hPush := _hpush) m (hfin := _hfin_k)
  let _instArt : IsArtinianRing (Γ((C.baseChange Ω).toScheme, WΩ) ⧸ Ideal.span {mΩ}) :=
    chartQuotStep1Artinian (k := k) (Ω := Ω) (A := Γ(C.toScheme, W))
      (B' := Γ((C.baseChange Ω).toScheme, WΩ)) (algkA := algkW) (algΩB' := algΩW')
      (algAB' := algWW') (algkB' := algkW') (hTowerΩ := _t1) (hTowerA := _t2)
      (hPush := _hpush) m (hfin := _hfin_k)
  let B := Γ((C.baseChange Ω).toScheme, WΩ) ⧸ Ideal.span {mΩ}
  have hm_in_pz : m ∈ (hW.primeIdealOf ⟨z.1, charts.hzW z⟩).asIdeal := by
    have hz_mem : z.1 ∈ (ramificationIdealOfHom π.toHom).supportSet :=
      (mem_ramificationSupportFinset_iff π).mp z.2
    rw [Scheme.IdealSheafData.mem_supportSet_iff_of_mem (U := ⟨W, hW⟩) (charts.hzW z),
      hideal, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff] at hz_mem
    have hbasic : hW.primeIdealOf ⟨z.1, charts.hzW z⟩ ∉
        PrimeSpectrum.basicOpen (m : Γ(C.toScheme, W)) := by
      intro hm_open
      have hm_pre : hW.primeIdealOf ⟨z.1, charts.hzW z⟩ ∈
          hW.fromSpec ⁻¹' (C.toScheme.basicOpen m : Set C.toScheme) :=
        (Set.ext_iff.mp (congrArg SetLike.coe (hW.fromSpec_preimage_basicOpen m)) _).mpr hm_open
      change hW.fromSpec (hW.primeIdealOf ⟨z.1, charts.hzW z⟩) ∈ C.toScheme.basicOpen m at hm_pre
      rw [hW.fromSpec_primeIdealOf] at hm_pre
      exact hz_mem m (Set.mem_singleton m) hm_pre
    simpa [PrimeSpectrum.mem_basicOpen] using hbasic
  have hp_unique : ∀ (q : PrimeSpectrum Γ(C.toScheme, W)), m ∈ q.asIdeal →
      hW.fromSpec q = z.1 := fun q hqm => by
    let x := hW.fromSpec q
    have hxW : x ∈ W := ((hW.isoSpec.inv).base q).2
    have hxS : x ∈ ramificationSupportFinset π := by
      rw [mem_ramificationSupportFinset_iff,
        Scheme.IdealSheafData.mem_supportSet_iff_of_mem (U := ⟨W, hW⟩) hxW,
        hideal, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
      intro f hf hbasic
      obtain rfl := Set.mem_singleton_iff.mp hf
      exact ((Set.ext_iff.mp (congrArg SetLike.coe (hW.fromSpec_preimage_basicOpen m)) q).mp hbasic) hqm
    exact charts.hW_iso z x hxS hxW
  have hp_fromSpec : ∀ (q : PrimeSpectrum Γ((C.baseChange Ω).toScheme, WΩ)),
      hWΩ.primeIdealOf ⟨hWΩ.fromSpec q, ((hWΩ.isoSpec.inv).base q).2⟩ = q := fun q =>
    congrArg (fun f : Spec (.of Γ((C.baseChange Ω).toScheme, WΩ)) ⟶
      Spec (.of Γ((C.baseChange Ω).toScheme, WΩ)) => f.base q) hWΩ.isoSpec.inv_hom_id
  let _instCZ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  let equivFiber : MaximalSpectrum B ≃
      {z' : @ramificationSupportFinset Ω _ _instCZ (C.baseChange Ω) (D.baseChange Ω)
        (CurveCover.baseChange Ω π) // p.base z'.1 = z.1} :=
    { toFun := fun M =>
        let q : PrimeSpectrum Γ((C.baseChange Ω).toScheme, WΩ) :=
          ⟨M.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {mΩ})), M.isMaximal.isPrime.comap _⟩
        let z' := hWΩ.fromSpec q
        have hz'WΩ : z' ∈ WΩ := ((hWΩ.isoSpec.inv).base q).2
        have hcomap : (q.comap (p.app W).hom) = hW.primeIdealOf ⟨p.base z', hz'WΩ⟩ := by
          rw [← hp_fromSpec q, Scheme.Hom.app_eq_appLE p (U := W)]
          exact IsAffineOpen.comap_primeIdealOf_appLE (f := p) W hW WΩ hWΩ le_rfl hz'WΩ
        have hm_in : m ∈ (q.comap (p.app W).hom).asIdeal := by
          change mΩ ∈ M.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {mΩ}))
          rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton mΩ))]
          exact Ideal.zero_mem _
        have hz'_proj : p.base z' = z.1 := by
          have h1 := hW.fromSpec_primeIdealOf ⟨p.base z', hz'WΩ⟩
          exact h1.symm.trans (hcomap ▸ hp_unique (q.comap (p.app W).hom) hm_in)
        have hz'_ram : z' ∈ @ramificationSupportFinset Ω _ _instCZ (C.baseChange Ω) (D.baseChange Ω)
            (CurveCover.baseChange Ω π) :=
          (mem_ramificationSupportFinset_baseChange_iff π Ω z').mpr (hz'_proj ▸ z.2)
        ⟨⟨z', hz'_ram⟩, hz'_proj⟩
      invFun := fun z' =>
        have hz'WΩ : z'.1.1 ∈ WΩ := (show p.base z'.1.1 ∈ charts.W z from z'.2.symm ▸ charts.hzW z)
        let q := hWΩ.primeIdealOf ⟨z'.1.1, hz'WΩ⟩
        have hcomap : (q.comap (p.app W).hom) = hW.primeIdealOf ⟨z.1, charts.hzW z⟩ := by
          rw [Scheme.Hom.app_eq_appLE p (U := W)]
          exact (IsAffineOpen.comap_primeIdealOf_appLE (f := p) W hW WΩ hWΩ le_rfl hz'WΩ).trans
            (congrArg hW.primeIdealOf (Subtype.ext z'.2))
        have hker : Ideal.span {mΩ} ≤ q.asIdeal := by
          rw [Ideal.span_singleton_le_iff_mem]
          change m ∈ (q.comap (p.app W).hom).asIdeal
          rw [hcomap]
          exact hm_in_pz
        have hprime : (q.asIdeal.map (Ideal.Quotient.mk (Ideal.span {mΩ}))).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa using hker)
        ⟨q.asIdeal.map (Ideal.Quotient.mk (Ideal.span {mΩ})),
          IsArtinianRing.isMaximal_of_isPrime _⟩
      left_inv := fun M => by
        ext1
        dsimp only
        rw [hp_fromSpec]
        exact Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective M.asIdeal
      right_inv := fun z' => by
        apply Subtype.ext
        apply Subtype.ext
        dsimp only
        have hz'WΩ : z'.1.1 ∈ WΩ := (show p.base z'.1.1 ∈ charts.W z from z'.2.symm ▸ charts.hzW z)
        let q := hWΩ.primeIdealOf ⟨z'.1.1, hz'WΩ⟩
        have hcomap : (q.comap (p.app W).hom) = hW.primeIdealOf ⟨z.1, charts.hzW z⟩ := by
          rw [Scheme.Hom.app_eq_appLE p (U := W)]
          exact (IsAffineOpen.comap_primeIdealOf_appLE (f := p) W hW WΩ hWΩ le_rfl hz'WΩ).trans
            (congrArg hW.primeIdealOf (Subtype.ext z'.2))
        have hker : Ideal.span {mΩ} ≤ q.asIdeal := by
          rw [Ideal.span_singleton_le_iff_mem]
          change m ∈ (q.comap (p.app W).hom).asIdeal
          rw [hcomap]
          exact hm_in_pz
        have hcomap_mk : (q.asIdeal.map (Ideal.Quotient.mk (Ideal.span {mΩ}))).comap
            (Ideal.Quotient.mk (Ideal.span {mΩ})) = q.asIdeal := by
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
            ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
          exact sup_eq_left.mpr hker
        have hq_eq : ∀ hp, (⟨(q.asIdeal.map (Ideal.Quotient.mk (Ideal.span {mΩ}))).comap
            (Ideal.Quotient.mk (Ideal.span {mΩ})), hp⟩ :
            PrimeSpectrum Γ((C.baseChange Ω).toScheme, WΩ)) = q :=
          fun _ => PrimeSpectrum.ext hcomap_mk
        rw [hq_eq _]
        exact hWΩ.fromSpec_primeIdealOf ⟨z'.1.1, hz'WΩ⟩ }
  let S_ι : {z' : @ramificationSupportFinset Ω _ _instCZ (C.baseChange Ω) (D.baseChange Ω)
      (CurveCover.baseChange Ω π) // p.base z'.1 = z.1} → Type u := fun z' =>
    (C.baseChange Ω).toScheme.presheaf.stalk z'.1.1
  let _instAlgS : ∀ z', Algebra Ω (S_ι z') := fun z' =>
    smoothCurveStalkAlgebra (C.baseChange Ω) z'.1.1
  let _instAlgB'S : ∀ z', Algebra Γ((C.baseChange Ω).toScheme, WΩ) (S_ι z') := fun z' =>
    (C.baseChange Ω).toScheme.presheaf.algebra_section_stalk
      ⟨z'.1.1, (show p.base z'.1.1 ∈ charts.W z from z'.2.symm ▸ charts.hzW z)⟩
  let _instTower : ∀ z', @IsScalarTower Ω Γ((C.baseChange Ω).toScheme, WΩ) (S_ι z')
      algΩW'.toSMul (_instAlgB'S z').toSMul (_instAlgS z').toSMul :=
    fun z' => @IsScalarTower.of_algebraMap_eq Ω Γ((C.baseChange Ω).toScheme, WΩ) (S_ι z') _ _ _
      algΩW' (_instAlgB'S z') (_instAlgS z') fun c => by
      change ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (C.baseChange Ω).str.appLE ⊤ ⊤ le_top ≫
          (C.baseChange Ω).toScheme.presheaf.Γgerm z'.1.1).hom c =
        ((C.baseChange Ω).toScheme.presheaf.germ WΩ z'.1.1
          (show p.base z'.1.1 ∈ charts.W z from z'.2.symm ▸ charts.hzW z)).hom
          ((schemeSectionScalarHom (C.baseChange Ω).str (op WΩ)) c)
      rw [schemeSectionScalarHom_eq_appLE (C.baseChange Ω).str WΩ]
      exact smoothCurve_appLE_top_germ (C.baseChange Ω)
        (show p.base z'.1.1 ∈ charts.W z from z'.2.symm ▸ charts.hzW z) c
  let _instLoc : ∀ M : MaximalSpectrum B, IsLocalization.AtPrime (S_ι (equivFiber M))
      (M.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {mΩ}))) := fun M => by
    let q : PrimeSpectrum Γ((C.baseChange Ω).toScheme, WΩ) :=
      ⟨M.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {mΩ})), M.isMaximal.isPrime.comap _⟩
    exact hWΩ.isLocalization_stalk' q ((hWΩ.isoSpec.inv).base q).2
  let e3456 := @chartQuotStep2Equiv Ω _ Γ((C.baseChange Ω).toScheme, WΩ) _ algΩW' mΩ _instFin
    _ equivFiber S_ι _ _instAlgS _instAlgB'S _instTower _instLoc
    (fun z' => ((C.baseChange Ω).toScheme.presheaf.germ WΩ z'.1.1
      (show p.base z'.1.1 ∈ charts.W z from z'.2.symm ▸ charts.hzW z)).hom mΩ)
    (fun _ => rfl)
  let _instAlgStalk : Algebra k (C.toScheme.presheaf.stalk z.1) := smoothCurveStalkAlgebra C z.1
  exact e12.trans e3456

/-- **Spencer Lemma 2.6**: over any field `k` of characteristic zero and any curve cover
`π : CurveCover k C D`:
1. `Ext¹_{𝒪_C}(Ω_{C/D}, 𝒪_C)` is finite-dimensional over `k`;
2. for every field extension `Ω / k`, `Ω ⊗[k] Ext¹_{𝒪_C}(Ω_{C/D}, 𝒪_C)` is canonically
   `Ω`-linearly isomorphic to `Ext¹_{𝒪_{C_Ω}}(Ω_{C_Ω/D_Ω}, 𝒪_{C_Ω})` extending
   `1 ⊗ₜ v ↦ extPullbackMap π Ω v`;
3. this base-change equivalence intertwines the intrinsic local stalk `Ext¹` decomposition
   `stalkExtDecomp` with `stalkExtPullbackMap`;
4. for every isolating chart system `charts : IsolatingCharts π` and ramification point `z`,
   the base-changed local quotient ring splits Artinian-wise over the points of
   `ramificationSupportFinset (π.baseChange Ω)` in the fibre over `z`. -/
theorem lemma_2_6 :
    let E := Abelian.Ext.{u} (curveCoverCotangentSheaf π)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1
    let _instModk : Module k E := extModuleOfLinear (schemeSectionLinear.{u} C.str)
      (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1
    @Module.Finite k E _ _ _instModk ∧
    (∃ e : LinearEquivOn Ω
        (inferInstance : Module Ω (Ω ⊗[k] E))
        (extModuleOfLinear (schemeSectionLinear.{u} (C.baseChange Ω).str)
          (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
          (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1),
      (∀ (v : E), e ((1 : Ω) ⊗ₜ[k] v) = extPullbackMap π Ω v) ∧
      (∀ (c : Ω) (v : E)
          (z' : @ramificationSupportFinset Ω _
            (charZero_of_injective_algebraMap (algebraMap k Ω).injective)
            (C.baseChange Ω) (D.baseChange Ω) (CurveCover.baseChange Ω π)),
        let _instModΩ : Module Ω (Abelian.Ext.{u}
            (ModuleCat.of ((C.baseChange Ω).toScheme.presheaf.stalk z'.1)
              (@KaehlerDifferential ((D.baseChange Ω).toScheme.presheaf.stalk ((CurveCover.baseChange Ω π).toHom.base z'.1))
                ((C.baseChange Ω).toScheme.presheaf.stalk z'.1) _ _
                (schemeStalkAlgebra (CurveCover.baseChange Ω π).toHom z'.1)))
            (ModuleCat.of ((C.baseChange Ω).toScheme.presheaf.stalk z'.1)
              ((C.baseChange Ω).toScheme.presheaf.stalk z'.1)) 1) :=
          moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra (C.baseChange Ω) z'.1)
            (ModuleCat.of ((C.baseChange Ω).toScheme.presheaf.stalk z'.1)
              (@KaehlerDifferential ((D.baseChange Ω).toScheme.presheaf.stalk ((CurveCover.baseChange Ω π).toHom.base z'.1))
                ((C.baseChange Ω).toScheme.presheaf.stalk z'.1) _ _
                (schemeStalkAlgebra (CurveCover.baseChange Ω π).toHom z'.1)))
            (ModuleCat.of ((C.baseChange Ω).toScheme.presheaf.stalk z'.1)
              ((C.baseChange Ω).toScheme.presheaf.stalk z'.1)) 1
        @stalkExtDecomp Ω _ (charZero_of_injective_algebraMap (algebraMap k Ω).injective) _ _
            (CurveCover.baseChange Ω π) (e (c ⊗ₜ[k] v)) z' =
          @HSMul.hSMul Ω _ _ (@instHSMul _ _ _instModΩ.toSMul) c
            (stalkExtPullbackMap π Ω z'
              (stalkExtDecomp π v
                ⟨(baseChangeProj C Ω).base z'.1,
                  (mem_ramificationSupportFinset_baseChange_iff π Ω z'.1).mp z'.2⟩)))) ∧
    (∀ (charts : IsolatingCharts π) (z : ramificationSupportFinset π),
      Nonempty (@TensorQuotPiAlgEquiv k Ω (C.toScheme.presheaf.stalk z.1) _ _ _ _
        (smoothCurveStalkAlgebra C z.1) (Ideal.span {isolatingChartStalkGen π charts z})
        {z' : @ramificationSupportFinset Ω _
          (charZero_of_injective_algebraMap (algebraMap k Ω).injective)
          (C.baseChange Ω) (D.baseChange Ω) (CurveCover.baseChange Ω π) //
          (baseChangeProj C Ω).base z'.1 = z.1}
        (fun z' => (C.baseChange Ω).toScheme.presheaf.stalk z'.1.1) _
        (fun z' => smoothCurveStalkAlgebra (C.baseChange Ω) z'.1.1)
        (fun z' => Ideal.span (Set.singleton (((C.baseChange Ω).toScheme.presheaf.germ
          ((baseChangeProj C Ω) ⁻¹ᵁ charts.W z) z'.1.1
          (show (baseChangeProj C Ω).base z'.1.1 ∈ charts.W z from
            z'.2.symm ▸ charts.hzW z)).hom
          (((baseChangeProj C Ω).app (charts.W z)).hom (isolatingChartGen π charts z))))))) := by
  refine ⟨finiteDimensional_extOne_cotangent π, ?_,
    fun charts z => ⟨chartQuot_baseChange_pi_artinian π Ω charts z⟩⟩
  refine ⟨extBaseChangeEquiv π Ω, ?_, ?_⟩
  · intro v
    exact extBaseChangeEquiv_tmul_one π Ω v
  · intro c v z'
    exact stalkExtDecomp_extBaseChangeEquiv π Ω c v z'

end CompatibilityAndArtinianSplitting

end SimplyBranched
