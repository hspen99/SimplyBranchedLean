/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.ExtBaseChangeStalkDecomp

/-!
# Stalk Pullback Base-Change Intertwining Maps

This module provides:
1. `SimplyBranched.extendRestrictNatIso`: intertwining `extendScalars` and `restrictScalars`.
2. `SimplyBranched.stalkExtPullbackIsoUnit`, `SimplyBranched.stalkExtPullbackIsoCotangent`,
   and `SimplyBranched.stalkExtPullbackMap`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

universe u

open SimplyBranched.Deformation SimplyBranched.CurveCover

namespace SimplyBranched

attribute [local instance] HasDerivedCategory.standard

section StalkExtDecompAndPullback

variable {k : Type u} [Field k] [CharZero k] {C D : SmoothCurve k} (π : CurveCover k C D)
  (Ω : Type u) [Field Ω] [Algebra k Ω]

/-- Helper: inverse-leg isomorphism for `extendRestrictNatIso`. -/
def extendRestrictR_iso {Rx Sx Rx' Sx' : Type u} [CommRing Rx] [CommRing Sx]
    [CommRing Rx'] [CommRing Sx'] (eqRx : Rx ≃+* Sx) (eqRx' : Rx' ≃+* Sx')
    (fR : Rx →+* Rx') (fS : Sx →+* Sx') (hring : ∀ r : Rx, eqRx' (fR r) = fS (eqRx r)) :
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv eqRx'.symm).inverse ⋙
        ModuleCat.restrictScalars.{u} fR ≅
      ModuleCat.restrictScalars.{u} fS ⋙
        (ModuleCat.restrictScalarsEquivalenceOfRingEquiv eqRx.symm).inverse :=
  have hcomp_ring : eqRx'.symm.symm.toRingHom.comp fR = fS.comp eqRx.symm.symm.toRingHom :=
    RingHom.ext fun r => hring r
  (ModuleCat.restrictScalarsComp' fR eqRx'.symm.symm.toRingHom _ hcomp_ring.symm).symm ≪≫
    ModuleCat.restrictScalarsComp' eqRx.symm.symm.toRingHom fS _ rfl

/-- Natural isomorphism intertwining `extendScalars` and `restrictScalars` along a commutative
square of ring homomorphisms with ring equivalences on the vertical legs. -/
def extendRestrictNatIso {Rx Sx Rx' Sx' : Type u} [CommRing Rx] [CommRing Sx]
    [CommRing Rx'] [CommRing Sx'] (eqRx : Rx ≃+* Sx) (eqRx' : Rx' ≃+* Sx')
    (fR : Rx →+* Rx') (fS : Sx →+* Sx') (hring : ∀ r : Rx, eqRx' (fR r) = fS (eqRx r)) :
    ModuleCat.extendScalars.{u, u, u} fR ⋙ ModuleCat.restrictScalars eqRx'.symm.toRingHom ≅
      ModuleCat.restrictScalars eqRx.symm.toRingHom ⋙ ModuleCat.extendScalars.{u, u, u} fS := by
  let adj₁ := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} fR).comp
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv eqRx'.symm).toAdjunction
  let adj₂ := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv eqRx.symm).toAdjunction.comp
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} fS)
  exact ((conjugateIsoEquiv adj₁ adj₂).symm (extendRestrictR_iso eqRx eqRx' fR fS hring)).symm

/-- `extendRestrictNatIso.inv.app` maps `1 ⊗ m` to `1 ⊗ m`. -/
theorem extendRestrictNatIso_inv_app_unit {Rx Sx Rx' Sx' : Type u} [CommRing Rx] [CommRing Sx]
    [CommRing Rx'] [CommRing Sx'] (eqRx : Rx ≃+* Sx) (eqRx' : Rx' ≃+* Sx')
    (fR : Rx →+* Rx') (fS : Sx →+* Sx') (hring : ∀ r : Rx, eqRx' (fR r) = fS (eqRx r))
    (M : ModuleCat.{u} Rx) (m : M) :
    ((extendRestrictNatIso eqRx eqRx' fR fS hring).inv.app M).hom
        (((ModuleCat.extendRestrictScalarsAdj.{u, u, u} fS).unit.app
          ((ModuleCat.restrictScalars eqRx.symm.toRingHom).obj M)).hom m) =
      ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} fR).unit.app M).hom m := by
  let adj₁ := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} fR).comp
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv eqRx'.symm).toAdjunction
  let adj₂ := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv eqRx.symm).toAdjunction.comp
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} fS)
  have hu := congrArg (fun φ => φ.hom m)
    (CategoryTheory.unit_conjugateEquiv_symm adj₁ adj₂
      (extendRestrictR_iso eqRx eqRx' fR fS hring).hom M)
  exact hu.symm

end StalkExtDecompAndPullback

/-- Canonical unit-module isomorphism `(extendScalars (p.stalkMap z')).obj R_z ≅ R_z'`. -/
def stalkExtPullbackIsoUnit {k : Type u} [Field k] (C : SmoothCurve k)
    {Ω : Type u} [Field Ω] [Algebra k Ω] (z' : (C.baseChange Ω).toScheme) :
    let z := (baseChangeProj C Ω).base z'; let fS := ((baseChangeProj C Ω).stalkMap z').hom
    (ModuleCat.extendScalars.{u, u, u} fS).obj
        (ModuleCat.of (C.toScheme.presheaf.stalk z) (C.toScheme.presheaf.stalk z)) ≅
      ModuleCat.of ((C.baseChange Ω).toScheme.presheaf.stalk z')
        ((C.baseChange Ω).toScheme.presheaf.stalk z') := by
  intro z fS
  let R_z := C.toScheme.presheaf.stalk z; let R_z' := (C.baseChange Ω).toScheme.presheaf.stalk z'
  let adjS := ModuleCat.extendRestrictScalarsAdj.{u, u, u} fS
  let M_resR := (ModuleCat.restrictScalars fS).obj (ModuleCat.of R_z' R_z')
  let _instMod_resR : Module R_z M_resR := M_resR.isModule
  let mR : ModuleCat.of R_z R_z ⟶ M_resR := ModuleCat.ofHom (Y := M_resR)
    { toFun := fS, map_add' := fS.map_add
      map_smul' := fun r x => by change fS (r * x) = fS r * fS x; exact fS.map_mul r x }
  let E_unit := (ModuleCat.extendScalars.{u, u, u} fS).obj (ModuleCat.of R_z R_z)
  let φR : E_unit ⟶ ModuleCat.of R_z' R_z' := (adjS.homEquiv _ _).symm mR
  let u1 : E_unit := (adjS.unit.app (ModuleCat.of R_z R_z)).hom (1 : R_z)
  let invR : ModuleCat.of R_z' R_z' ⟶ E_unit := ModuleCat.ofHom (X := ModuleCat.of R_z' R_z') (Y := E_unit)
    { toFun := fun r' => r' • u1, map_add' := fun a b => add_smul a b u1
      map_smul' := fun a b => by change (a * b) • u1 = a • (b • u1); exact mul_smul a b u1 }
  have hφR_iso : IsIso φR := by
    refine ⟨invR, ?_, ?_⟩
    · apply (adjS.homEquiv (ModuleCat.of R_z R_z) E_unit).injective
      rw [adjS.homEquiv_unit, adjS.homEquiv_unit]
      refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
      have h1 : φR.hom ((adjS.unit.app (ModuleCat.of R_z R_z)).hom r) = fS r := by
        have happ := congrArg (fun ψ => ψ.hom r)
          (Equiv.apply_symm_apply (adjS.homEquiv (ModuleCat.of R_z R_z) (ModuleCat.of R_z' R_z')) mR)
        rw [adjS.homEquiv_unit] at happ; exact happ
      change invR.hom (φR.hom ((adjS.unit.app (ModuleCat.of R_z R_z)).hom r)) =
        (adjS.unit.app (ModuleCat.of R_z R_z)).hom r
      rw [h1]
      change (fS r) • u1 = (adjS.unit.app (ModuleCat.of R_z R_z)).hom r
      have hr1 : r • (1 : R_z) = r := (smul_eq_mul r 1).trans (mul_one r)
      have hm := ((adjS.unit.app (ModuleCat.of R_z R_z)).hom).map_smul r (1 : R_z)
      rw [hr1] at hm; exact hm.symm
    · refine ModuleCat.hom_ext (LinearMap.ext fun r' => ?_)
      have h1 : φR.hom u1 = 1 := by
        have happ := congrArg (fun ψ => ψ.hom (1 : R_z))
          (Equiv.apply_symm_apply (adjS.homEquiv (ModuleCat.of R_z R_z) (ModuleCat.of R_z' R_z')) mR)
        rw [adjS.homEquiv_unit] at happ; exact happ.trans (map_one fS)
      change φR.hom (r' • u1) = r'; rw [φR.hom.map_smul, h1, smul_eq_mul, mul_one]
  exact Deformation.asIso' hφR_iso

@[simp]
theorem stalkExtPullbackIsoUnit_hom_unit {k : Type u} [Field k] (C : SmoothCurve k)
    {Ω : Type u} [Field Ω] [Algebra k Ω] (z' : (C.baseChange Ω).toScheme)
    (r : C.toScheme.presheaf.stalk ((baseChangeProj C Ω).base z')) :
    (stalkExtPullbackIsoUnit C z').hom.hom
        (((ModuleCat.extendRestrictScalarsAdj.{u, u, u} ((baseChangeProj C Ω).stalkMap z').hom).unit.app
          (ModuleCat.of _ _)).hom r) =
      ((baseChangeProj C Ω).stalkMap z').hom r := by
  let R_z := C.toScheme.presheaf.stalk ((baseChangeProj C Ω).base z')
  let R_z' := (C.baseChange Ω).toScheme.presheaf.stalk z'
  let fS := ((baseChangeProj C Ω).stalkMap z').hom
  let adjS := ModuleCat.extendRestrictScalarsAdj.{u, u, u} fS
  dsimp only [stalkExtPullbackIsoUnit, Deformation.asIso']
  exact congrArg (fun ψ => ψ.hom r)
    ((adjS.homEquiv (ModuleCat.of R_z R_z) (ModuleCat.of R_z' R_z')).right_inv _)

section StalkExtPullbackCotangent

variable {k : Type u} [Field k] [CharZero k] {C D : SmoothCurve k} (π : CurveCover k C D)
  (Ω : Type u) [Field Ω] [Algebra k Ω]

/-- Helper: `stalkExtPullbackIsoCotangent` with explicit `[Algebra]` and `[IsScalarTower]` instances. -/
def stalkExtPullbackIsoCotangent_of
    {R_z B_y R_z' B_y' : Type u} [CommRing R_z] [CommRing B_y] [CommRing R_z'] [CommRing B_y']
    (fS : R_z →+* R_z')
    [algx : Algebra B_y R_z] [algx' : Algebra B_y' R_z'] [algp : Algebra R_z R_z']
    [Algebra B_y B_y'] [Algebra B_y R_z']
    [IsScalarTower B_y B_y' R_z'] [IsScalarTower B_y R_z R_z']
    (hfS : fS = algebraMap R_z R_z')
    (ψK_lin : R_z' ⊗[R_z] Ω[R_z ⁄ B_y] →ₗ[R_z'] Ω[R_z' ⁄ B_y'])
    (hψK_bij : Function.Bijective ψK_lin) :
    (ModuleCat.extendScalars.{u, u, u} fS).obj (ModuleCat.of R_z Ω[R_z ⁄ B_y]) ≅
      ModuleCat.of R_z' Ω[R_z' ⁄ B_y'] := by
  let R_res := (ModuleCat.restrictScalars fS).obj (ModuleCat.of R_z' R_z')
  let E_cot := (ModuleCat.extendScalars.{u, u, u} fS).obj (ModuleCat.of R_z Ω[R_z ⁄ B_y])
  let toR' : R_res → R_z' := id
  let toE : R_res ⊗[R_z] Ω[R_z ⁄ B_y] → E_cot := id
  let fromE : E_cot → R_res ⊗[R_z] Ω[R_z ⁄ B_y] := id
  let eR : R_res ≃ₗ[R_z] R_z' :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        change fS r * toR' x = r • toR' x
        rw [Algebra.smul_def, hfS] }
  let eBase : (R_res ⊗[R_z] Ω[R_z ⁄ B_y]) ≃ₗ[R_z] (R_z' ⊗[R_z] Ω[R_z ⁄ B_y]) :=
    TensorProduct.congr eR (LinearEquiv.refl R_z Ω[R_z ⁄ B_y])
  have hsmul : ∀ (a : R_z') (u : R_res ⊗[R_z] Ω[R_z ⁄ B_y]),
      eBase (fromE (a • toE u)) = a • eBase u := by
    intro a u
    induction u using TensorProduct.inductionOn with
    | tmul s' ω =>
      have hsm : a • toE (s' ⊗ₜ[R_z] ω) = toE ((eR.symm (a * toR' s')) ⊗ₜ[R_z] ω) :=
        ModuleCat.ExtendScalars.smul_tmul fS (M := ModuleCat.of R_z Ω[R_z ⁄ B_y]) a (toR' s') ω
      rw [hsm]
      change eBase ((eR.symm (a * toR' s')) ⊗ₜ[R_z] ω) = a • eBase (s' ⊗ₜ[R_z] ω)
      rw [show eBase ((eR.symm (a * toR' s')) ⊗ₜ[R_z] ω) =
          (eR (eR.symm (a * toR' s'))) ⊗ₜ[R_z] ω from TensorProduct.congr_tmul _ _ _ _,
        eR.apply_symm_apply]
      change (a * eR s') ⊗ₜ[R_z] ω = a • eBase (s' ⊗ₜ[R_z] ω)
      dsimp only [eBase]
      rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.smul_tmul', smul_eq_mul]
    | add u₁ u₂ ih₁ ih₂ =>
      have h_toE_add : toE (u₁ + u₂) = toE u₁ + toE u₂ := rfl
      have h_fromE_add : ∀ x y : E_cot, fromE (x + y) = fromE x + fromE y := fun _ _ => rfl
      rw [h_toE_add, smul_add, h_fromE_add, eBase.map_add, ih₁, ih₂, eBase.map_add, smul_add]
  let eET : E_cot ≃ₗ[R_z'] (R_z' ⊗[R_z] Ω[R_z ⁄ B_y]) :=
    { toFun := fun t => eBase (fromE t)
      invFun := fun t => toE (eBase.symm t)
      left_inv := fun t => eBase.symm_apply_apply (fromE t)
      right_inv := fun t => eBase.apply_symm_apply t
      map_add' := fun t₁ t₂ => eBase.map_add (fromE t₁) (fromE t₂)
      map_smul' := fun a t => hsmul a (fromE t) }
  exact LinearEquiv.toModuleIso (X₁ := E_cot) (X₂ := ModuleCat.of R_z' Ω[R_z' ⁄ B_y'])
    (eET.trans (LinearEquiv.ofBijective ψK_lin hψK_bij))

/-- Evaluation of `stalkExtPullbackIsoCotangent_of` on the adjunction unit image of `ω`. -/
theorem stalkExtPullbackIsoCotangent_of_tmul
    {R_z B_y R_z' B_y' : Type u} [CommRing R_z] [CommRing B_y] [CommRing R_z'] [CommRing B_y']
    (fS : R_z →+* R_z')
    {algx : Algebra B_y R_z} {algx' : Algebra B_y' R_z'} {algp : Algebra R_z R_z'}
    {algPx : Algebra B_y B_y'} {algPC' : Algebra B_y R_z'}
    {t1 : @IsScalarTower B_y B_y' R_z' algPx.toSMul algx'.toSMul algPC'.toSMul}
    {t2 : @IsScalarTower B_y R_z R_z' algx.toSMul algp.toSMul algPC'.toSMul}
    (hfS : fS = algebraMap R_z R_z') :
    let _algx := algx; let _algx' := algx'; let _algp := algp
    ∀ (ψK_lin : R_z' ⊗[R_z] Ω[R_z ⁄ B_y] →ₗ[R_z'] Ω[R_z' ⁄ B_y'])
      (hψK_bij : Function.Bijective ψK_lin) (ω : Ω[R_z ⁄ B_y]),
      (@stalkExtPullbackIsoCotangent_of R_z B_y R_z' B_y' _ _ _ _ fS
        algx algx' algp algPx algPC' t1 t2 hfS ψK_lin hψK_bij).hom.hom
          (((ModuleCat.extendRestrictScalarsAdj.{u, u, u} fS).unit.app
            (ModuleCat.of R_z Ω[R_z ⁄ B_y])).hom ω) =
        ψK_lin ((1 : R_z') ⊗ₜ[R_z] ω) := by
  intro _algx _algx' _algp ψK_lin hψK_bij ω
  dsimp [stalkExtPullbackIsoCotangent_of]
  refine congrArg ψK_lin ?_
  exact TensorProduct.congr_tmul _ _ _ _

/-- Canonical stalk Kaehler base-change isomorphism `(extendScalars (p.stalkMap z')).obj Ω_{R_z/B_y} ≅ Ω_{R_z'/B_y'}`. -/
def stalkExtPullbackIsoCotangent (z' : (C.baseChange Ω).toScheme) :
    let z := (baseChangeProj C Ω).base z'; let πΩ := (CurveCover.baseChange Ω π)
    let fS := ((baseChangeProj C Ω).stalkMap z').hom
    (ModuleCat.extendScalars.{u, u, u} fS).obj (StalkCotMod π z) ≅ StalkCotMod πΩ z' := by
  intro z πΩ fS
  let p := baseChangeProj C Ω; let pD := baseChangeProj D Ω
  let R_z := C.toScheme.presheaf.stalk z; let R_z' := (C.baseChange Ω).toScheme.presheaf.stalk z'
  let B_y := D.toScheme.presheaf.stalk (π.toHom.base z)
  let B_y' := (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base z')
  let hb_eq : π.toHom.base z = pD.base (πΩ.toHom.base z') :=
    congrArg (fun f : (C.baseChange Ω).toScheme ⟶ D.toScheme => f.base z') (isPullback_baseChangeCover Ω π).w
  let algx := schemeStalkAlgebra π.toHom z; let algx' := schemeStalkAlgebra πΩ.toHom z'
  let algp := fS.toAlgebra
  let algPx := (CommRingCat.Hom.hom ((D.toScheme.presheaf.stalkCongr (.of_eq hb_eq)).hom ≫
    pD.stalkMap (πΩ.toHom.base z'))).toAlgebra
  let algPC' := (algp.algebraMap.comp algx.algebraMap).toAlgebra
  let t1 : @IsScalarTower B_y B_y' R_z' algPx.toSMul algx'.toSMul algPC'.toSMul :=
    @IsScalarTower.of_algebraMap_eq B_y B_y' R_z' _ _ _ algPx algx' algPC' fun d => by
      have hc := Scheme.Hom.stalkMap_congr_hom (p ≫ π.toHom) (πΩ.toHom ≫ pD) (isPullback_baseChangeCover Ω π).w z'
      rw [Scheme.Hom.stalkMap_comp p π.toHom z', Scheme.Hom.stalkMap_comp πΩ.toHom pD z'] at hc
      change (p.stalkMap z').hom ((π.toHom.stalkMap z).hom d) =
        (πΩ.toHom.stalkMap z').hom (((D.toScheme.presheaf.stalkCongr (.of_eq hb_eq)).hom ≫
          pD.stalkMap (πΩ.toHom.base z')).hom d)
      exact congrArg (fun φ : CommRingCat.of _ ⟶ CommRingCat.of _ => φ.hom d) hc
  let t2 : @IsScalarTower B_y R_z R_z' algx.toSMul algp.toSMul algPC'.toSMul :=
    @IsScalarTower.of_algebraMap_eq B_y R_z R_z' _ _ _ algx algp algPC' fun _ => rfl
  exact @stalkExtPullbackIsoCotangent_of R_z B_y R_z' B_y' _ _ _ _ fS algx algx' algp algPx algPC' t1 t2 rfl
    (stalkKaehlerBaseChangeMap π Ω z') (bijective_stalkKaehlerBaseChangeMap π Ω z')

omit [CharZero k] in
@[simp]
theorem stalkExtPullbackIsoCotangent_hom_D (z' : (C.baseChange Ω).toScheme)
    (r : C.toScheme.presheaf.stalk ((baseChangeProj C Ω).base z')) :
    (stalkExtPullbackIsoCotangent π Ω z').hom.hom
        (((ModuleCat.extendRestrictScalarsAdj.{u, u, u} ((baseChangeProj C Ω).stalkMap z').hom).unit.app
          (ModuleCat.of _ _)).hom
            (@KaehlerDifferential.D _ _ _ _ (schemeStalkAlgebra π.toHom ((baseChangeProj C Ω).base z')) r)) =
      @KaehlerDifferential.D _ _ _ _ (schemeStalkAlgebra (CurveCover.baseChange Ω π).toHom z')
        (((baseChangeProj C Ω).stalkMap z').hom r) := by
  let p := baseChangeProj C Ω; let pD := baseChangeProj D Ω
  let z := p.base z'; let πΩ := CurveCover.baseChange Ω π; let fS := (p.stalkMap z').hom
  let R_z := C.toScheme.presheaf.stalk z; let R_z' := (C.baseChange Ω).toScheme.presheaf.stalk z'
  let B_y := D.toScheme.presheaf.stalk (π.toHom.base z)
  let B_y' := (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base z')
  let hb_eq : π.toHom.base z = pD.base (πΩ.toHom.base z') :=
    congrArg (fun f : (C.baseChange Ω).toScheme ⟶ D.toScheme => f.base z') (isPullback_baseChangeCover Ω π).w
  let _algx := schemeStalkAlgebra π.toHom z; let _algx' := schemeStalkAlgebra πΩ.toHom z'
  let _algp := fS.toAlgebra
  let _algPx := (CommRingCat.Hom.hom ((D.toScheme.presheaf.stalkCongr (.of_eq hb_eq)).hom ≫
    pD.stalkMap (πΩ.toHom.base z'))).toAlgebra
  let _algPC' := (_algp.algebraMap.comp _algx.algebraMap).toAlgebra
  let _t1 : @IsScalarTower B_y B_y' R_z' _algPx.toSMul _algx'.toSMul _algPC'.toSMul :=
    @IsScalarTower.of_algebraMap_eq B_y B_y' R_z' _ _ _ _algPx _algx' _algPC' fun d => by
      have hc := Scheme.Hom.stalkMap_congr_hom (p ≫ π.toHom) (πΩ.toHom ≫ pD) (isPullback_baseChangeCover Ω π).w z'
      rw [Scheme.Hom.stalkMap_comp p π.toHom z', Scheme.Hom.stalkMap_comp πΩ.toHom pD z'] at hc
      change (p.stalkMap z').hom ((π.toHom.stalkMap z).hom d) =
        (πΩ.toHom.stalkMap z').hom (((D.toScheme.presheaf.stalkCongr (.of_eq hb_eq)).hom ≫
          pD.stalkMap (πΩ.toHom.base z')).hom d)
      exact congrArg (fun φ : CommRingCat.of _ ⟶ CommRingCat.of _ => φ.hom d) hc
  let _t2 : @IsScalarTower B_y R_z R_z' _algx.toSMul _algp.toSMul _algPC'.toSMul :=
    @IsScalarTower.of_algebraMap_eq B_y R_z R_z' _ _ _ _algx _algp _algPC' fun _ => rfl
  dsimp only [stalkExtPullbackIsoCotangent]
  rw [stalkExtPullbackIsoCotangent_of_tmul]
  dsimp only [stalkKaehlerBaseChangeMap]
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  exact KaehlerDifferential.map_D _ _ _ _ r

/-- Helper: `stalkExtPullbackMap` with explicit exactness instances on `extendScalars`. -/
def stalkExtPullbackMap_of
    (z' : @ramificationSupportFinset Ω _ (charZero_of_injective_algebraMap (algebraMap k Ω).injective)
      (C.baseChange Ω) (D.baseChange Ω) (CurveCover.baseChange Ω π))
    [(ModuleCat.extendScalars.{u, u, u} ((baseChangeProj C Ω).stalkMap z'.1).hom).Additive]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} ((baseChangeProj C Ω).stalkMap z'.1).hom)]
    [PreservesFiniteColimits (ModuleCat.extendScalars.{u, u, u} ((baseChangeProj C Ω).stalkMap z'.1).hom)] :
    let z := (baseChangeProj C Ω).base z'.1
    @LinearMap k k _ _ (RingHom.id k) (Abelian.Ext.{u} (StalkCotMod π z) (StalkUnitMod C z) 1)
      (Abelian.Ext.{u} (StalkCotMod (CurveCover.baseChange Ω π) z'.1) (StalkUnitMod (C.baseChange Ω) z'.1) 1)
      inferInstance inferInstance
      (moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra C z) (StalkCotMod π z) (StalkUnitMod C z) 1)
      (@Module.compHom Ω k _ _ _ (moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra (C.baseChange Ω) z'.1)
        (StalkCotMod (CurveCover.baseChange Ω π) z'.1) (StalkUnitMod (C.baseChange Ω) z'.1) 1) _
        (algebraMap k Ω)) := by
  intro z
  let p := baseChangeProj C Ω; let R_z := C.toScheme.presheaf.stalk z
  let R_z' := (C.baseChange Ω).toScheme.presheaf.stalk z'.1; let fS : R_z →+* R_z' := (p.stalkMap z'.1).hom
  let E := ModuleCat.extendScalars.{u, u, u} fS; let adjS := ModuleCat.extendRestrictScalarsAdj.{u, u, u} fS
  let e_R := stalkExtPullbackIsoUnit C z'.1; let e_K := stalkExtPullbackIsoCotangent π Ω z'.1
  exact @LinearMap.mk k k _ _ (RingHom.id k) _ _ inferInstance inferInstance
    (moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra C z) (StalkCotMod π z) (StalkUnitMod C z) 1)
    (@Module.compHom Ω k _ _ _ (moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra (C.baseChange Ω) z'.1)
      (StalkCotMod (CurveCover.baseChange Ω π) z'.1) (StalkUnitMod (C.baseChange Ω) z'.1) 1) _ (algebraMap k Ω))
    { toFun := fun ξ => ((Abelian.Ext.mk₀ e_K.inv).comp
        (Abelian.Ext.mapExactFunctor E ξ) (zero_add 1)).comp (Abelian.Ext.mk₀ e_R.hom) (add_zero 1)
      map_add' := fun _ _ => by
        simp only [Abelian.Ext.mapExactFunctor_add, Abelian.Ext.comp_add, Abelian.Ext.add_comp] }
    fun c ξ => by
      dsimp only; rw [RingHom.id_apply]
      let linRz := @ModuleCat.linearOverField k inferInstance R_z inferInstance (smoothCurveStalkAlgebra C z)
      have hc := @Abelian.Ext.smul_eq_comp_mk₀ k _ (ModuleCat.{u} R_z) _ _ linRz _ _ _ 1 ξ c
      have hsm_C : @HSMul.hSMul k _ _ (@instHSMul _ _ (linRz.homModule
            (ModuleCat.of R_z R_z) (ModuleCat.of R_z R_z)).toSMul) c (𝟙 (ModuleCat.of R_z R_z)) =
          (smoothCurveStalkAlgebra C z).algebraMap c • 𝟙 (ModuleCat.of R_z R_z) := by
        let _algC := smoothCurveStalkAlgebra C z
        exact ModuleCat.hom_ext (LinearMap.ext fun r =>
          by change c • r = (algebraMap k R_z c) • r; exact (algebraMap_smul R_z c r).symm)
      have hAlg_c : fS ((smoothCurveStalkAlgebra C z).algebraMap c) =
          (smoothCurveStalkAlgebra (C.baseChange Ω) z'.1).algebraMap (algebraMap k Ω c) := by
        have hsc := schemeSectionScalarHom_baseChangeProj C Ω ⊤ c
        have hz_top : p.base z'.1 ∈ (⊤ : C.toScheme.Opens) := trivial
        have h1 : (C.toScheme.presheaf.germ ⊤ (p.base z'.1) hz_top).hom
            (schemeSectionScalarHom C.str (op ⊤) c) =
            (smoothCurveStalkAlgebra C (p.base z'.1)).algebraMap c := by
          rw [schemeSectionScalarHom_eq_appLE C.str ⊤]
          exact (smoothCurve_appLE_top_germ C (W := ⊤) (x := p.base z'.1) hz_top c).symm
        have h2 : ((C.baseChange Ω).toScheme.presheaf.germ (p ⁻¹ᵁ ⊤) z'.1 hz_top).hom
            (schemeSectionScalarHom (C.baseChange Ω).str (op (p ⁻¹ᵁ ⊤)) (algebraMap k Ω c)) =
            (smoothCurveStalkAlgebra (C.baseChange Ω) z'.1).algebraMap (algebraMap k Ω c) := by
          rw [schemeSectionScalarHom_eq_appLE (C.baseChange Ω).str (p ⁻¹ᵁ ⊤)]
          exact (smoothCurve_appLE_top_germ (C.baseChange Ω) (W := p ⁻¹ᵁ ⊤) (x := z'.1) hz_top
            (algebraMap k Ω c)).symm
        exact (congrArg (p.stalkMap z'.1).hom h1.symm).trans
          ((Scheme.Hom.germ_stalkMap_apply p ⊤ z'.1 hz_top _).trans
            ((congrArg ((C.baseChange Ω).toScheme.presheaf.germ (p ⁻¹ᵁ ⊤) z'.1 hz_top).hom hsc).trans h2))
      have hE_sm : E.map ((smoothCurveStalkAlgebra C z).algebraMap c • 𝟙 (ModuleCat.of R_z R_z)) =
          (smoothCurveStalkAlgebra (C.baseChange Ω) z'.1).algebraMap (algebraMap k Ω c) •
            𝟙 (E.obj (ModuleCat.of R_z R_z)) := by
        apply (adjS.homEquiv (ModuleCat.of R_z R_z) (E.obj (ModuleCat.of R_z R_z))).injective
        have hnat := adjS.unit.naturality ((smoothCurveStalkAlgebra C z).algebraMap c • 𝟙 (ModuleCat.of R_z R_z))
        rw [Functor.comp_map] at hnat; rw [adjS.homEquiv_unit, adjS.homEquiv_unit, ← hnat]
        refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
        let ur : E.obj (ModuleCat.of R_z R_z) := (adjS.unit.app (ModuleCat.of R_z R_z)).hom r
        have hunit : (adjS.unit.app (ModuleCat.of R_z R_z)).hom
            ((smoothCurveStalkAlgebra C z).algebraMap c • r) =
            (smoothCurveStalkAlgebra C z).algebraMap c •
              (adjS.unit.app (ModuleCat.of R_z R_z)).hom r :=
          ((adjS.unit.app (ModuleCat.of R_z R_z)).hom).map_smul _ r
        have hsm_eq : (smoothCurveStalkAlgebra C z).algebraMap c •
            (adjS.unit.app (ModuleCat.of R_z R_z)).hom r =
            (smoothCurveStalkAlgebra (C.baseChange Ω) z'.1).algebraMap (algebraMap k Ω c) • ur := by
          change fS ((smoothCurveStalkAlgebra C z).algebraMap c) • ur =
            (smoothCurveStalkAlgebra (C.baseChange Ω) z'.1).algebraMap (algebraMap k Ω c) • ur
          rw [hAlg_c]
        exact hunit.trans hsm_eq
      let linRz' := @ModuleCat.linearOverField Ω inferInstance R_z' inferInstance
        (smoothCurveStalkAlgebra (C.baseChange Ω) z'.1)
      have hR := @Abelian.Ext.smul_eq_comp_mk₀ Ω _ (ModuleCat.{u} R_z') _ _ linRz' _ _ _ 1
        (((Abelian.Ext.mk₀ e_K.inv).comp (Abelian.Ext.mapExactFunctor E ξ) (zero_add 1)).comp
          (Abelian.Ext.mk₀ e_R.hom) (add_zero 1)) (algebraMap k Ω c)
      have hsm_Ω : @HSMul.hSMul Ω _ _ (@instHSMul _ _ (linRz'.homModule
            (ModuleCat.of R_z' R_z') (ModuleCat.of R_z' R_z')).toSMul) (algebraMap k Ω c)
            (𝟙 (ModuleCat.of R_z' R_z')) =
          (smoothCurveStalkAlgebra (C.baseChange Ω) z'.1).algebraMap (algebraMap k Ω c) •
            𝟙 (ModuleCat.of R_z' R_z') := by
        let _algΩ := smoothCurveStalkAlgebra (C.baseChange Ω) z'.1
        exact ModuleCat.hom_ext (LinearMap.ext fun r => by
          change (algebraMap k Ω c) • r = (algebraMap Ω R_z' (algebraMap k Ω c)) • r
          exact (algebraMap_smul R_z' (algebraMap k Ω c) r).symm)
      have hcomm : ((smoothCurveStalkAlgebra (C.baseChange Ω) z'.1).algebraMap (algebraMap k Ω c) •
          𝟙 (E.obj (ModuleCat.of R_z R_z))) ≫ e_R.hom = e_R.hom ≫
          ((smoothCurveStalkAlgebra (C.baseChange Ω) z'.1).algebraMap (algebraMap k Ω c) •
            𝟙 (ModuleCat.of R_z' R_z')) := by
        rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
      refine Eq.trans ?_ hR.symm
      rw [hc, hsm_C, Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀, hE_sm, hsm_Ω]
      simp only [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]; rw [hcomm]

/-- Canonical base-change pullback map on local stalk `Ext¹` at `z' : ramificationSupportFinset (π.baseChange Ω)`
mapping over `z = (baseChangeProj C Ω).base z'`. -/
def stalkExtPullbackMap
    (z' : @ramificationSupportFinset Ω _ (charZero_of_injective_algebraMap (algebraMap k Ω).injective)
      (C.baseChange Ω) (D.baseChange Ω) (CurveCover.baseChange Ω π)) :
    let z := (baseChangeProj C Ω).base z'.1
    @LinearMap k k _ _ (RingHom.id k) (Abelian.Ext.{u} (StalkCotMod π z) (StalkUnitMod C z) 1)
      (Abelian.Ext.{u} (StalkCotMod (CurveCover.baseChange Ω π) z'.1) (StalkUnitMod (C.baseChange Ω) z'.1) 1)
      inferInstance inferInstance
      (moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra C z) (StalkCotMod π z) (StalkUnitMod C z) 1)
      (@Module.compHom Ω k _ _ _ (moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra (C.baseChange Ω) z'.1)
        (StalkCotMod (CurveCover.baseChange Ω π) z'.1) (StalkUnitMod (C.baseChange Ω) z'.1) 1) _
        (algebraMap k Ω)) :=
  @stalkExtPullbackMap_of k _ _ C D π Ω _ _ z' inferInstance
    (ModuleCat.preservesFiniteLimits_extendScalars_of_flat (Flat.stalkMap (baseChangeProj C Ω) z'.1))
    inferInstance

end StalkExtPullbackCotangent

end SimplyBranched
