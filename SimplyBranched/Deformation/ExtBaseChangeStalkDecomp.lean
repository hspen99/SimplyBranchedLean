/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.ExtBaseChangeIso
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Intrinsic Stalk `Ext¹` Decomposition

This module constructs `SimplyBranched.stalkExtDecomp`: the intrinsic `stalkFunctor` decomposition
of `Ext¹_{𝒪_C}(Ω_{C/D}, 𝒪_C)` over `z ∈ ramificationSupportFinset π`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

universe u

open SimplyBranched.Deformation SimplyBranched.CurveCover

namespace SimplyBranched

attribute [local instance] HasDerivedCategory.standard

/-- Local stalk Kaehler module `Ω[𝒪_{C,z}/𝒪_{D,π(z)}]` as a `ModuleCat (𝒪_{C,z})`. -/
abbrev StalkCotMod {k : Type u} [Field k] {C D : SmoothCurve k} (π : CurveCover k C D)
    (z : C.toScheme) : ModuleCat.{u} (C.toScheme.presheaf.stalk z) :=
  ModuleCat.of (C.toScheme.presheaf.stalk z)
    (@KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom.base z))
      (C.toScheme.presheaf.stalk z) _ _ (schemeStalkAlgebra π.toHom z))

/-- Local stalk structure ring module `𝒪_{C,z}` as a `ModuleCat (𝒪_{C,z})`. -/
abbrev StalkUnitMod {k : Type u} [Field k] (C : SmoothCurve k) (z : C.toScheme) :
    ModuleCat.{u} (C.toScheme.presheaf.stalk z) :=
  ModuleCat.of (C.toScheme.presheaf.stalk z) (C.toScheme.presheaf.stalk z)

section StalkExtDecompAndPullback

variable {k : Type u} [Field k] [CharZero k] {C D : SmoothCurve k} (π : CurveCover k C D)
  (Ω : Type u) [Field Ω] [Algebra k Ω]

/-- Stalk functor at `z` followed by scalar restriction to `C.toScheme.presheaf.stalk z`. -/
def stalkExtDecompFunctor (C : SmoothCurve k) (z : C.toScheme) :
    SheafOfModules.{u} C.toScheme.ringCatSheaf ⥤ ModuleCat.{u} (C.toScheme.presheaf.stalk z) :=
  AlgebraicGeometry.SheafOfModules.stalkFunctor C.toScheme.ringCatSheaf z ⋙
    ModuleCat.restrictScalars (ringStalkRingEquiv C.toScheme z).symm.toRingHom

/-- `stalkExtDecompFunctor C z` is an additive functor. -/
instance stalkExtDecompFunctor_additive (C : SmoothCurve k) (z : C.toScheme) :
    (stalkExtDecompFunctor C z).Additive where
  map_add {X Y f g} := by
    have hst : (AlgebraicGeometry.SheafOfModules.stalkFunctor C.toScheme.ringCatSheaf z).map
        (f + g) =
        (AlgebraicGeometry.SheafOfModules.stalkFunctor C.toScheme.ringCatSheaf z).map f +
          (AlgebraicGeometry.SheafOfModules.stalkFunctor C.toScheme.ringCatSheaf z).map g :=
      (AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
        C.toScheme.ringCatSheaf z).map_add
    change (ModuleCat.restrictScalars (ringStalkRingEquiv C.toScheme z).symm.toRingHom).map
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor C.toScheme.ringCatSheaf z).map
          (f + g)) = _
    rw [hst]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- `stalkExtDecompFunctor C z` preserves finite limits. -/
instance stalkExtDecompFunctor_preservesFiniteLimits (C : SmoothCurve k) (z : C.toScheme) :
    PreservesFiniteLimits (stalkExtDecompFunctor C z) :=
  let f := (ringStalkRingEquiv C.toScheme z).symm.toRingHom
  @Limits.comp_preservesFiniteLimits _ _ _ _ _ _
    (AlgebraicGeometry.SheafOfModules.stalkFunctor C.toScheme.ringCatSheaf z)
    (ModuleCat.restrictScalars f)
    (AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits _ _)
    (inferInstance : PreservesFiniteLimits (ModuleCat.restrictScalars.{u} f))

/-- `stalkExtDecompFunctor C z` preserves finite colimits. -/
instance stalkExtDecompFunctor_preservesFiniteColimits (C : SmoothCurve k) (z : C.toScheme) :
    PreservesFiniteColimits (stalkExtDecompFunctor C z) :=
  let f := (ringStalkRingEquiv C.toScheme z).symm.toRingHom
  @Limits.comp_preservesFiniteColimits _ _ _ _ _ _
    (AlgebraicGeometry.SheafOfModules.stalkFunctor C.toScheme.ringCatSheaf z)
    (ModuleCat.restrictScalars f)
    (AlgebraicGeometry.SheafOfModules.instPreservesFiniteColimitsStalkFunctor _ _)
    (inferInstance : PreservesFiniteColimits (ModuleCat.restrictScalars.{u} f))

/-- Chart `jShriek (jStar Ω_{C/D})` component for isolating charts `charts`. -/
def stalkExtDecompComp (charts : IsolatingCharts π) :
    ramificationSupportFinset π → SheafOfModules.{u} C.toScheme.ringCatSheaf := fun w =>
  (ExtensionByZeroModules.jShriek (charts.W w) C.toScheme.ringCatSheaf).obj
    ((ExtensionByZeroModules.jStar (charts.W w) C.toScheme.ringCatSheaf).obj
      (curveCoverCotangentSheaf π))

/-- Helper: single coordinate `k`-linear map for `stalkExtDecomp`. -/
def stalkExtDecompCoord
    [instLinC : Linear k (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (hlinC : instLinC = schemeSectionLinear.{u} C.str) (z : ramificationSupportFinset π)
    [(stalkExtDecompFunctor C z.1).Additive]
    [PreservesFiniteLimits (stalkExtDecompFunctor C z.1)] [PreservesFiniteColimits (stalkExtDecompFunctor C z.1)]
    (hF_sm : ∀ c : k, (stalkExtDecompFunctor C z.1).map
        (schemeSmul C.str c (SheafOfModules.unit C.toScheme.ringCatSheaf)) =
      (smoothCurveStalkAlgebra C z.1).algebraMap c •
        𝟙 ((stalkExtDecompFunctor C z.1).obj (SheafOfModules.unit C.toScheme.ringCatSheaf)))
    (e_cot : (stalkExtDecompFunctor C z.1).obj (curveCoverCotangentSheaf π) ≅ StalkCotMod π z.1)
    (e_unit : (stalkExtDecompFunctor C z.1).obj (SheafOfModules.unit C.toScheme.ringCatSheaf) ≅ StalkUnitMod C z.1) :
    @LinearMap k k _ _ (RingHom.id k)
      (Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (Abelian.Ext.{u} (StalkCotMod π z.1) (StalkUnitMod C z.1) 1) inferInstance inferInstance
      (extModuleOfLinear instLinC (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra C z.1) (StalkCotMod π z.1) (StalkUnitMod C z.1) 1) :=
  @LinearMap.mk k k _ _ (RingHom.id k) _ _ inferInstance inferInstance
    (extModuleOfLinear instLinC (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
    (moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra C z.1) (StalkCotMod π z.1) (StalkUnitMod C z.1) 1)
    { toFun := fun ξ => ((Abelian.Ext.mk₀ e_cot.inv).comp
        (Abelian.Ext.mapExactFunctor (stalkExtDecompFunctor C z.1) ξ) (zero_add 1)).comp
        (Abelian.Ext.mk₀ e_unit.hom) (add_zero 1)
      map_add' := fun _ _ => by
        simp only [Abelian.Ext.mapExactFunctor_add, Abelian.Ext.comp_add, Abelian.Ext.add_comp] }
    fun c ξ => by
      dsimp only; rw [RingHom.id_apply]; subst hlinC
      have hc := @Abelian.Ext.smul_eq_comp_mk₀ k _ (SheafOfModules.{u} C.toScheme.ringCatSheaf) _ _
        (schemeSectionLinear.{u} C.str) _ _ _ 1 ξ c
      have hsm1 : @HSMul.hSMul _ _ _ (@instHSMul _ _ ((schemeSectionLinear.{u} C.str).homModule
          (SheafOfModules.unit C.toScheme.ringCatSheaf) (SheafOfModules.unit C.toScheme.ringCatSheaf)).toSMul)
          c (𝟙 (SheafOfModules.unit C.toScheme.ringCatSheaf)) =
          schemeSmul C.str c (SheafOfModules.unit C.toScheme.ringCatSheaf) := Category.comp_id _
      let linRz := @ModuleCat.linearOverField k inferInstance (C.toScheme.presheaf.stalk z.1)
        inferInstance (smoothCurveStalkAlgebra C z.1)
      have hR := @Abelian.Ext.smul_eq_comp_mk₀ k _ (ModuleCat.{u} (C.toScheme.presheaf.stalk z.1))
        _ _ linRz _ _ _ 1 (((Abelian.Ext.mk₀ e_cot.inv).comp
          (Abelian.Ext.mapExactFunctor (stalkExtDecompFunctor C z.1) ξ) (zero_add 1)).comp
          (Abelian.Ext.mk₀ e_unit.hom) (add_zero 1)) c
      have hsm_k : @HSMul.hSMul k _ _ (@instHSMul _ _ (linRz.homModule
            (ModuleCat.of (C.toScheme.presheaf.stalk z.1) (C.toScheme.presheaf.stalk z.1))
            (ModuleCat.of (C.toScheme.presheaf.stalk z.1) (C.toScheme.presheaf.stalk z.1))).toSMul)
          c (𝟙 (ModuleCat.of (C.toScheme.presheaf.stalk z.1) (C.toScheme.presheaf.stalk z.1))) =
          (smoothCurveStalkAlgebra C z.1).algebraMap c •
            𝟙 (ModuleCat.of (C.toScheme.presheaf.stalk z.1) (C.toScheme.presheaf.stalk z.1)) := by
        let _algC := smoothCurveStalkAlgebra C z.1
        exact ModuleCat.hom_ext (LinearMap.ext fun r => by
          change c • r = (algebraMap k (C.toScheme.presheaf.stalk z.1) c) • r
          exact (algebraMap_smul (C.toScheme.presheaf.stalk z.1) c r).symm)
      have hcomm_u : ((smoothCurveStalkAlgebra C z.1).algebraMap c •
            𝟙 ((stalkExtDecompFunctor C z.1).obj (SheafOfModules.unit C.toScheme.ringCatSheaf))) ≫ e_unit.hom =
          e_unit.hom ≫ ((smoothCurveStalkAlgebra C z.1).algebraMap c •
            𝟙 (ModuleCat.of (C.toScheme.presheaf.stalk z.1) (C.toScheme.presheaf.stalk z.1))) := by
        rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
      rw [hc, Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀, hsm1, hF_sm c, hR, hsm_k]
      simp only [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]; rw [hcomm_u]

/-- Helper: off-diagonal vanishing on stalk `F z` of chart `w ≠ z`. -/
theorem stalkExtDecompOffDiag (charts : IsolatingCharts π)
    [_instFB_O : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (e_iso_C : curveCoverCotangentSheaf π ≅ ⨁ stalkExtDecompComp π charts)
    {w z : ramificationSupportFinset π} (hwz : w ≠ z)
    [(stalkExtDecompFunctor C z.1).Additive]
    [PreservesFiniteLimits (stalkExtDecompFunctor C z.1)]
    [PreservesFiniteColimits (stalkExtDecompFunctor C z.1)]
    (e_cot : (stalkExtDecompFunctor C z.1).obj (curveCoverCotangentSheaf π) ≅ StalkCotMod π z.1)
    (e_unit : (stalkExtDecompFunctor C z.1).obj (SheafOfModules.unit C.toScheme.ringCatSheaf) ≅
      ModuleCat.of (C.toScheme.presheaf.stalk z.1) (C.toScheme.presheaf.stalk z.1))
    (α : Abelian.Ext.{u} (stalkExtDecompComp π charts w)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    ((Abelian.Ext.mk₀ e_cot.inv).comp
      (Abelian.Ext.mapExactFunctor (stalkExtDecompFunctor C z.1)
        ((Abelian.Ext.mk₀ (e_iso_C.hom ≫ biproduct.π (stalkExtDecompComp π charts) w)).comp
          α (zero_add 1)))
      (zero_add 1)).comp (Abelian.Ext.mk₀ e_unit.hom) (add_zero 1) = 0 := by
  have h0 : IsZero ((stalkExtDecompFunctor C z.1).obj (stalkExtDecompComp π charts w)) := by
    have hnz : z.1 ∉ charts.W w := fun hm => hwz (Subtype.ext (charts.hW_iso w z.1 z.2 hm).symm)
    have hst := ExtensionByZeroModules.isZero_stalk_jShriek (charts.W w) C.toScheme.ringCatSheaf
      ((ExtensionByZeroModules.jStar (charts.W w) C.toScheme.ringCatSheaf).obj
        (curveCoverCotangentSheaf π)) z.1 hnz
    rw [← AlgebraicGeometry.SheafOfModules.isZero_stalkFunctor_obj_iff] at hst
    exact Functor.map_isZero
      (ModuleCat.restrictScalars (ringStalkRingEquiv C.toScheme z.1).symm.toRingHom) hst
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    h0.eq_of_tgt ((stalkExtDecompFunctor C z.1).map
      (e_iso_C.hom ≫ biproduct.π (stalkExtDecompComp π charts) w)) 0,
    Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp, Abelian.Ext.comp_zero, Abelian.Ext.zero_comp]

/-- Helper: unit stalk isomorphism for chart `W z` in `stalkExtDecompDiagBij`. -/
def stalkDiagUnitIsoW (charts : IsolatingCharts π) (z : ramificationSupportFinset π)
    (e_unit : (stalkExtDecompFunctor C z.1).obj (SheafOfModules.unit C.toScheme.ringCatSheaf) ≅
      ModuleCat.of (C.toScheme.presheaf.stalk z.1) (C.toScheme.presheaf.stalk z.1)) :
    (stalkExtDecompFunctor C z.1).obj
        ((ExtensionByZeroModules.jShriek (charts.W z) C.toScheme.ringCatSheaf).obj
          (SheafOfModules.unit (ExtensionByZeroModules.resRing (charts.W z) C.toScheme.ringCatSheaf))) ≅
      ModuleCat.of (C.toScheme.presheaf.stalk z.1) (C.toScheme.presheaf.stalk z.1) := by
  have hst := isIso_stalk_jShriekUnitCounit C.toScheme.ringCatSheaf (U := charts.W z) (x := z.1) (charts.hzW z)
  have hm : IsIso ((AlgebraicGeometry.SheafOfModules.stalkFunctor C.toScheme.ringCatSheaf z.1).map
      (jShriekUnitCounit C.toScheme.ringCatSheaf (charts.W z))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ((ConcreteCategory.isIso_iff_bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z.1).map
        ((ExtensionByZeroModules.toAb C.toScheme.ringCatSheaf).map
          (jShriekUnitCounit C.toScheme.ringCatSheaf (charts.W z))))).mp hst)
  exact Deformation.asIso' (isIso_map'
    (ModuleCat.restrictScalars (ringStalkRingEquiv C.toScheme z.1).symm.toRingHom) hm) ≪≫ e_unit

/-- Helper: multiplication compatibility for `stalkDiagUnitIsoW`. -/
theorem stalkDiagHsmGerm (charts : IsolatingCharts π) (z : ramificationSupportFinset π)
    (e_unit : (stalkExtDecompFunctor C z.1).obj (SheafOfModules.unit C.toScheme.ringCatSheaf) ≅
      ModuleCat.of (C.toScheme.presheaf.stalk z.1) (C.toScheme.presheaf.stalk z.1))
    (a : Γ(C.toScheme, charts.W z)) :
    (stalkDiagUnitIsoW π charts z e_unit).inv ≫
        (stalkExtDecompFunctor C z.1).map ((jShriekUnitHomLinearEquiv C.str (charts.W z)).symm a) ≫
        e_unit.hom =
      ModuleCat.ofHom (LinearMap.lsmul (C.toScheme.presheaf.stalk z.1) (C.toScheme.presheaf.stalk z.1)
        ((C.toScheme.presheaf.germ (charts.W z) z.1 (charts.hzW z)).hom a)) := by
  have hF_a : (stalkExtDecompFunctor C z.1).map ((jShriekUnitHomLinearEquiv C.str (charts.W z)).symm a) =
      ((C.toScheme.presheaf.germ (charts.W z) z.1 (charts.hzW z)).hom a) •
        (stalkExtDecompFunctor C z.1).map (jShriekUnitCounit C.toScheme.ringCatSheaf (charts.W z)) :=
    ModuleCat.hom_ext (LinearMap.ext fun y =>
      stalkFunctor_jShriekUnitHom_symm C.str (charts.W z) a (charts.hzW z) y)
  have hid_W : (stalkDiagUnitIsoW π charts z e_unit).inv ≫
      (stalkExtDecompFunctor C z.1).map (jShriekUnitCounit C.toScheme.ringCatSheaf (charts.W z)) ≫
        e_unit.hom = 𝟙 _ :=
    (stalkDiagUnitIsoW π charts z e_unit).inv_hom_id
  rw [hF_a, Linear.smul_comp, Linear.comp_smul, hid_W]
  refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
  exact smul_eq_mul ((C.toScheme.presheaf.germ (charts.W z) z.1 (charts.hzW z)).hom a) r

/-- Helper: counit stalk isomorphism for chart `W z` in `stalkExtDecompDiagBij`. -/
def stalkDiagCounitIso (charts : IsolatingCharts π)
    [_instFB_O : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (e_iso_C : curveCoverCotangentSheaf π ≅ ⨁ stalkExtDecompComp π charts)
    (z : ramificationSupportFinset π)
    (hdesc_eq : (ExtensionByZeroModules.jShriekAdjunction (charts.W z)
        C.toScheme.ringCatSheaf).counit.app (curveCoverCotangentSheaf π) =
      biproduct.ι (stalkExtDecompComp π charts) z ≫ e_iso_C.inv) :
    (stalkExtDecompFunctor C z.1).obj (stalkExtDecompComp π charts z) ≅
      (stalkExtDecompFunctor C z.1).obj (curveCoverCotangentSheaf π) := by
  let F_z := stalkExtDecompFunctor C z.1
  let M_comp := stalkExtDecompComp π charts
  have hcounit_iso : IsIso (F_z.map ((ExtensionByZeroModules.jShriekAdjunction (charts.W z)
      C.toScheme.ringCatSheaf).counit.app (curveCoverCotangentSheaf π))) := by
    have hι_iso : IsIso (F_z.map (biproduct.ι M_comp z)) := by
      let _instPres_Fz : PreservesBiproduct M_comp F_z := preservesBiproduct_of_additive F_z M_comp
      let inj := biproduct.ι (fun w => F_z.obj (M_comp w)) z
      have hinj_iso : IsIso inj := by
        refine ⟨biproduct.π (fun w => F_z.obj (M_comp w)) z, biproduct.ι_π_self _ z, ?_⟩
        apply Limits.biproduct.hom_ext; intro w
        by_cases hw : w = z
        · subst hw; rw [Category.assoc, Category.id_comp, biproduct.ι_π_self, Category.comp_id]
        · have hnz : z.1 ∉ charts.W w := fun hm => hw (Subtype.ext (charts.hW_iso w z.1 z.2 hm).symm)
          have hst := ExtensionByZeroModules.isZero_stalk_jShriek (charts.W w) C.toScheme.ringCatSheaf
            ((ExtensionByZeroModules.jStar (charts.W w) C.toScheme.ringCatSheaf).obj
              (curveCoverCotangentSheaf π)) z.1 hnz
          rw [← AlgebraicGeometry.SheafOfModules.isZero_stalkFunctor_obj_iff] at hst
          exact (Functor.map_isZero
            (ModuleCat.restrictScalars (ringStalkRingEquiv C.toScheme z.1).symm.toRingHom)
            hst).eq_of_tgt _ _
      have heq_ι : F_z.map (biproduct.ι M_comp z) = inj ≫ (F_z.mapBiproduct M_comp).inv := by
        change _ = biproduct.ι (F_z.obj ∘ M_comp) z ≫ (F_z.mapBiproduct M_comp).inv
        rw [Functor.mapBiproduct_inv, biproduct.ι_desc]
      rw [heq_ι]
      exact isIso_comp' hinj_iso inferInstance
    have hmap : F_z.map ((ExtensionByZeroModules.jShriekAdjunction (charts.W z)
        C.toScheme.ringCatSheaf).counit.app (curveCoverCotangentSheaf π)) =
        F_z.map (biproduct.ι M_comp z) ≫ F_z.map e_iso_C.inv :=
      (congrArg F_z.map hdesc_eq).trans (F_z.map_comp _ _)
    exact hmap.symm ▸ isIso_comp' hι_iso (isIso_map' F_z e_iso_C.isIso_inv)
  exact Deformation.asIso' hcounit_iso

set_option backward.isDefEq.respectTransparency false in
/-- Helper: inverse formula for `stalkDiagCounitIso`. -/
theorem stalkDiagCounitIso_inv (charts : IsolatingCharts π)
    [_instFB_O : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (e_iso_C : curveCoverCotangentSheaf π ≅ ⨁ stalkExtDecompComp π charts)
    (z : ramificationSupportFinset π)
    (hdesc_eq : (ExtensionByZeroModules.jShriekAdjunction (charts.W z)
        C.toScheme.ringCatSheaf).counit.app (curveCoverCotangentSheaf π) =
      biproduct.ι (stalkExtDecompComp π charts) z ≫ e_iso_C.inv) :
    (stalkDiagCounitIso π charts e_iso_C z hdesc_eq).inv =
      (stalkExtDecompFunctor C z.1).map (e_iso_C.hom ≫ biproduct.π (stalkExtDecompComp π charts) z) := by
  let e_M_to_Ω := stalkDiagCounitIso π charts e_iso_C z hdesc_eq
  have hmor : (ExtensionByZeroModules.jShriekAdjunction (charts.W z)
      C.toScheme.ringCatSheaf).counit.app (curveCoverCotangentSheaf π) ≫
      (e_iso_C.hom ≫ biproduct.π (stalkExtDecompComp π charts) z) = 𝟙 _ :=
    (congrArg (· ≫ (e_iso_C.hom ≫ biproduct.π (stalkExtDecompComp π charts) z)) hdesc_eq).trans
      (by rw [Category.assoc, e_iso_C.inv_hom_id_assoc, biproduct.ι_π_self]; rfl)
  have hcomp : e_M_to_Ω.hom ≫ (stalkExtDecompFunctor C z.1).map
      (e_iso_C.hom ≫ biproduct.π (stalkExtDecompComp π charts) z) = 𝟙 _ := by
    dsimp only [e_M_to_Ω, stalkDiagCounitIso, Deformation.asIso']
    rw [asIso_hom, ← (stalkExtDecompFunctor C z.1).map_comp, hmor, (stalkExtDecompFunctor C z.1).map_id]; rfl
  exact (cancel_epi e_M_to_Ω.hom).mp (e_M_to_Ω.hom_inv_id.trans hcomp.symm)

/-- Evaluation of `chartSectionQuotEquivStalkQuot` on `Ideal.Quotient.mk`. -/
theorem chartSectionQuotEquivStalkQuot_mk (π : CurveCover k C D)
    {z : C.toScheme} (hzS : z ∈ ramificationSupportFinset π)
    {W : C.toScheme.Opens} (hW : IsAffineOpen W) (hzW : z ∈ W)
    (hW_iso : ∀ z' ∈ ramificationSupportFinset π, z' ∈ W → z' = z)
    (m : Γ(C.toScheme, W))
    (hideal : (ramificationIdealOfHom π.toHom).ideal ⟨W, hW⟩ = Ideal.span {m})
    (a : Γ(C.toScheme, W)) :
    (chartSectionQuotEquivStalkQuot π hzS hW hzW hW_iso m hideal) (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ ((C.toScheme.presheaf.germ W z hzW).hom a) := by
  let _instAlgW : Algebra k Γ(C.toScheme, W) := (schemeSectionScalarHom C.str (op W)).toAlgebra
  let _instAlgStalk : Algebra k (C.toScheme.presheaf.stalk z) := smoothCurveStalkAlgebra C z
  let _instAlgWS : Algebra Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z) :=
    C.toScheme.presheaf.algebra_section_stalk ⟨z, hzW⟩
  have _tower : IsScalarTower k Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z) :=
    .of_algebraMap_eq fun c => by
      change ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ ⊤ le_top ≫
          C.toScheme.presheaf.Γgerm z).hom c =
        (C.toScheme.presheaf.germ W z hzW).hom ((schemeSectionScalarHom C.str (op W)) c)
      rw [schemeSectionScalarHom_eq_appLE C.str W]; exact smoothCurve_appLE_top_germ C hzW c
  let _locC : IsLocalization.AtPrime (C.toScheme.presheaf.stalk z)
      (hW.primeIdealOf ⟨z, hzW⟩).asIdeal := hW.isLocalization_stalk ⟨z, hzW⟩
  let p := hW.primeIdealOf ⟨z, hzW⟩
  have hz_ne : z ≠ genericPoint C.toScheme := ne_genericPoint_of_mem_ramificationSupportFinset π hzS
  have hp_max : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp (by
    have hpre : hW.fromSpec ⁻¹' ({z} : Set C.toScheme) = {p} := by
      ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hqx => hW.fromSpec.isOpenEmbedding.injective
          (hqx.trans (hW.fromSpec_primeIdealOf ⟨z, hzW⟩).symm),
        by rintro rfl; exact hW.fromSpec_primeIdealOf ⟨z, hzW⟩⟩
    exact hpre ▸ (isClosed_singleton_of_ne_genericPoint C hz_ne).preimage hW.fromSpec.continuous)
  dsimp only [chartSectionQuotEquivStalkQuot, chartSectionQuotEquivStalkQuot_aux]
  exact @quotAlgEquivOfUniquePrime_mk k Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z)
    inferInstance inferInstance inferInstance _instAlgW _instAlgStalk _instAlgWS _tower
    p.asIdeal hp_max _locC m _ a

/-- Helper: bijectivity on the diagonal chart `z` for `stalkExtDecomp_of`. -/
theorem stalkExtDecompDiagBij
    [instLinC : Linear k (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (hlinC : instLinC = schemeSectionLinear.{u} C.str) (charts : IsolatingCharts π)
    [_instFB_O : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (e_iso_C : curveCoverCotangentSheaf π ≅ ⨁ stalkExtDecompComp π charts)
    (z : ramificationSupportFinset π) [(stalkExtDecompFunctor C z.1).Additive]
    [PreservesFiniteLimits (stalkExtDecompFunctor C z.1)]
    [PreservesFiniteColimits (stalkExtDecompFunctor C z.1)]
    (hdesc_eq : (ExtensionByZeroModules.jShriekAdjunction (charts.W z)
        C.toScheme.ringCatSheaf).counit.app (curveCoverCotangentSheaf π) =
      biproduct.ι (stalkExtDecompComp π charts) z ≫ e_iso_C.inv)
    (e_cot : (stalkExtDecompFunctor C z.1).obj (curveCoverCotangentSheaf π) ≅ StalkCotMod π z.1)
    (e_unit : (stalkExtDecompFunctor C z.1).obj (SheafOfModules.unit C.toScheme.ringCatSheaf) ≅
      ModuleCat.of (C.toScheme.presheaf.stalk z.1) (C.toScheme.presheaf.stalk z.1))
    (diag_fn : Abelian.Ext.{u} (stalkExtDecompComp π charts z)
        (SheafOfModules.unit C.toScheme.ringCatSheaf) 1 →
      Abelian.Ext.{u} (StalkCotMod π z.1)
        (ModuleCat.of (C.toScheme.presheaf.stalk z.1) (C.toScheme.presheaf.stalk z.1)) 1)
    (hdiag_fn : ∀ α, diag_fn α =
      ((Abelian.Ext.mk₀ e_cot.inv).comp
        (Abelian.Ext.mapExactFunctor (stalkExtDecompFunctor C z.1)
          ((Abelian.Ext.mk₀ (e_iso_C.hom ≫ biproduct.π (stalkExtDecompComp π charts) z)).comp
            α (zero_add 1)))
        (zero_add 1)).comp (Abelian.Ext.mk₀ e_unit.hom) (add_zero 1)) :
    Function.Bijective diag_fn := by
  classical
  let O := C.toScheme.ringCatSheaf
  let F_z := stalkExtDecompFunctor C z.1
  let M_comp := stalkExtDecompComp π charts
  let m := isolatingChartGen π charts z
  rcases (chart_shortExact_jShriek π (charts.hV z) (charts.hW z) (charts.hWV z)
      ⟨⟨z.1, charts.hzW z⟩⟩ (charts.hstdV z) (charts.hstdW z)).choose_spec with
    ⟨X₃, g₀, hw₀, hXeq, hSX₀, -, -, hideal⟩
  let g_z : (ExtensionByZeroModules.jShriek (charts.W z) O).obj
      (SheafOfModules.unit (ExtensionByZeroModules.resRing (charts.W z) O)) ⟶ M_comp z :=
    g₀ ≫ eqToHom hXeq
  let hw_z : (ExtensionByZeroModules.jShriek (charts.W z) O).map
      (jShriekSmulUnit C.toScheme (charts.W z) m) ≫ g_z = 0 := by
    dsimp only [g_z, m, isolatingChartGen]; rw [← Category.assoc, hw₀, zero_comp]
  let S_z := ShortComplex.mk _ g_z hw_z
  have hSX_z : S_z.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := ShortComplex.mk _ g₀ hw₀) (S₂ := S_z)
      (Iso.refl _) (Iso.refl _) (eqToIso hXeq)
      (by dsimp [S_z, m, isolatingChartGen]; rw [Category.id_comp, Category.comp_id])
      (by dsimp [S_z, g_z]; rw [Category.id_comp]; rfl)) hSX₀
  let e_loc : LinearEquivOn k
      (extModuleOfLinear instLinC (M_comp z) (SheafOfModules.unit O) 1)
      (idealQuotientModuleOf (schemeSectionScalarHom C.str (op (charts.W z))).toAlgebra (Ideal.span {m})) :=
    chartExtOneEquivQuot_aux C (charts.W z) (charts.hW z) m (M_comp z) g_z hw_z hSX_z hlinC
  let e_stalk_quot : LinearEquivOn k
      (idealQuotientModuleOf (schemeSectionScalarHom C.str (op (charts.W z))).toAlgebra (Ideal.span {m}))
      (idealQuotientModuleOf (smoothCurveStalkAlgebra C z.1)
        (Ideal.span {isolatingChartStalkGen π charts z})) :=
    @AlgEquiv.toLinearEquiv k _ _ _ _ _ (idealQuotientAlgebraOf _ _) (idealQuotientAlgebraOf _ _)
      (chartSectionQuotEquivStalkQuot π z.2 (charts.hW z) (charts.hzW z) (charts.hW_iso z)
        m hideal)
  let R_z := C.toScheme.presheaf.stalk z.1
  let m_z := isolatingChartStalkGen π charts z
  let e_unit_W := stalkDiagUnitIsoW π charts z e_unit
  let e_M_to_Ω := stalkDiagCounitIso π charts e_iso_C z hdesc_eq
  have he_M_inv := stalkDiagCounitIso_inv π charts e_iso_C z hdesc_eq
  let e_tot : F_z.obj (M_comp z) ≅ StalkCotMod π z.1 := e_M_to_Ω ≪≫ e_cot
  have hsm_germ := stalkDiagHsmGerm π charts z e_unit
  have hm_eq : S_z.f ≫ jShriekUnitCounit O (charts.W z) =
      (jShriekUnitHomLinearEquiv C.str (charts.W z)).symm m := by
    apply (jShriekUnitHomLinearEquiv C.str (charts.W z)).injective
    rw [jShriekUnitHomLinearEquiv_precomp_smul, jShriekUnitCounit_eq_symm_one C.str (charts.W z),
      (jShriekUnitHomLinearEquiv C.str (charts.W z)).apply_symm_apply,
      (jShriekUnitHomLinearEquiv C.str (charts.W z)).apply_symm_apply, mul_one]
  have heq_Sf : e_unit_W.inv ≫ F_z.map S_z.f ≫ e_unit_W.hom =
      ModuleCat.ofHom (LinearMap.lsmul R_z R_z m_z) := by
    have hhom : e_unit_W.hom = F_z.map (jShriekUnitCounit O (charts.W z)) ≫ e_unit.hom := rfl
    calc e_unit_W.inv ≫ F_z.map S_z.f ≫ e_unit_W.hom
        = e_unit_W.inv ≫ (F_z.map S_z.f ≫ F_z.map (jShriekUnitCounit O (charts.W z))) ≫
            e_unit.hom := by rw [hhom, ← Category.assoc (F_z.map S_z.f)]
      _ = e_unit_W.inv ≫ F_z.map ((jShriekUnitHomLinearEquiv C.str (charts.W z)).symm m) ≫
            e_unit.hom := by rw [← F_z.map_comp, hm_eq]
      _ = ModuleCat.ofHom (LinearMap.lsmul R_z R_z m_z) := hsm_germ m
  let hw_loc : ModuleCat.ofHom (LinearMap.lsmul R_z R_z m_z) ≫
      (e_unit_W.inv ≫ F_z.map S_z.g ≫ e_tot.hom) = 0 := by
    have heq_f : e_unit_W.inv ≫ F_z.map S_z.f =
        ModuleCat.ofHom (LinearMap.lsmul R_z R_z m_z) ≫ e_unit_W.inv := by
      rw [Iso.eq_comp_inv, Category.assoc]; exact heq_Sf
    rw [← Category.assoc, ← Category.assoc, ← heq_f, Category.assoc e_unit_W.inv,
      ← F_z.map_comp, S_z.zero, F_z.map_zero, comp_zero, zero_comp]
  let S_loc_z : ShortComplex (ModuleCat.{u} R_z) :=
    ShortComplex.mk (ModuleCat.ofHom (LinearMap.lsmul R_z R_z m_z))
      (e_unit_W.inv ≫ F_z.map S_z.g ≫ e_tot.hom) hw_loc
  let eSC_z : F_z.mapShortComplex.obj S_z ≅ S_loc_z := ShortComplex.isoMk e_unit_W e_unit_W e_tot
    (by dsimp [S_loc_z]; rw [← heq_Sf, Iso.hom_inv_id_assoc])
    (by dsimp [S_loc_z]; rw [Iso.hom_inv_id_assoc])
  have hS_loc_z : S_loc_z.ShortExact :=
    ShortComplex.shortExact_of_iso eSC_z (hSX_z.map_of_exact F_z)
  let e_loc_stalk : LinearEquivOn k
      (idealQuotientModuleOf (smoothCurveStalkAlgebra C z.1) (Ideal.span {m_z}))
      (moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra C z.1)
        (StalkCotMod π z.1) (ModuleCat.of R_z R_z) 1) :=
    @stalkLocalExtEquiv k _ R_z _ (smoothCurveStalkAlgebra C z.1)
      (@ModuleCat.linearOverField k inferInstance R_z inferInstance (smoothCurveStalkAlgebra C z.1))
      rfl m_z (StalkCotMod π z.1) (e_unit_W.inv ≫ F_z.map S_z.g ≫ e_tot.hom) hw_loc hS_loc_z
  have hcomp_eq : ∀ q, diag_fn (e_loc.symm q) = e_loc_stalk (e_stalk_quot q) := by
    intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    let a_z := (C.toScheme.presheaf.germ (charts.W z) z.1 (charts.hzW z)).hom a
    have hq_quot : e_stalk_quot (Ideal.Quotient.mk (Ideal.span {m}) a) =
        Ideal.Quotient.mk (Ideal.span {m_z}) a_z :=
      chartSectionQuotEquivStalkQuot_mk π z.2 (charts.hW z) (charts.hzW z) (charts.hW_iso z) m
        hideal a
    have hloc_stalk : e_loc_stalk (Ideal.Quotient.mk (Ideal.span {m_z}) a_z) =
        hS_loc_z.extClass.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R_z R_z a_z)))
          (add_zero 1) :=
      @stalkLocalExtEquiv_mk k _ R_z _ (smoothCurveStalkAlgebra C z.1)
        (@ModuleCat.linearOverField k inferInstance R_z inferInstance (smoothCurveStalkAlgebra C z.1))
        rfl m_z (StalkCotMod π z.1) (e_unit_W.inv ≫ F_z.map S_z.g ≫ e_tot.hom) hw_loc hS_loc_z a_z
    have hclass_z := chartExtOneEquivQuot_aux_symm_mk C (charts.W z) (charts.hW z) m
      (M_comp z) g_z hw_z hSX_z hlinC a
    change e_loc.symm (Ideal.Quotient.mk (Ideal.span {m}) a) = _ at hclass_z
    rw [hq_quot, hloc_stalk, hclass_z, hdiag_fn, Abelian.Ext.mapExactFunctor_comp,
      Abelian.Ext.mapExactFunctor_mk₀, ← he_M_inv, Abelian.Ext.mapExactFunctor_comp,
      Abelian.Ext.mapExactFunctor_extClass, Abelian.Ext.mapExactFunctor_mk₀,
      ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
      Abelian.Ext.mk₀_comp_mk₀]
    have hnat := CategoryTheory.ShortComplex.ShortExact.extClass_naturality
      hS_loc_z (hSX_z.map_of_exact F_z) eSC_z.inv
    have heinv_tot : e_cot.inv ≫ e_M_to_Ω.inv = e_tot.inv := rfl
    rw [heinv_tot]
    change ((Abelian.Ext.mk₀ eSC_z.inv.τ₃).comp ((hSX_z.map_of_exact F_z).extClass.comp
        (Abelian.Ext.mk₀ (F_z.map ((jShriekUnitHomLinearEquiv C.str (charts.W z)).symm a))) (add_zero 1))
        (zero_add 1)).comp (Abelian.Ext.mk₀ e_unit.hom) (add_zero 1) = _
    rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (add_zero 1), ← hnat,
      Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (add_zero 1),
      Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (add_zero 1),
      Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_comp_mk₀]
    change hS_loc_z.extClass.comp (Abelian.Ext.mk₀ ((stalkDiagUnitIsoW π charts z e_unit).inv ≫
      (stalkExtDecompFunctor C z.1).map ((jShriekUnitHomLinearEquiv C.str (charts.W z)).symm a) ≫
        e_unit.hom)) (add_zero 1) =
      hS_loc_z.extClass.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R_z R_z a_z))) (add_zero 1)
    rw [hsm_germ a]
  have hbij_comp : Function.Bijective (fun q => diag_fn (e_loc.symm q)) := by
    have hfun : (fun q => diag_fn (e_loc.symm q)) = fun q => e_loc_stalk (e_stalk_quot q) := funext hcomp_eq
    rw [hfun]; exact e_loc_stalk.bijective.comp e_stalk_quot.bijective
  exact (Function.Bijective.of_comp_iff diag_fn e_loc.symm.bijective).mp hbij_comp

/-- Helper: `hF_sm` compatibility for `stalkExtDecompCoord`. -/
theorem stalkExtDecomp_hF_sm (z : ramificationSupportFinset π) (c : k) :
    (stalkExtDecompFunctor C z.1).map
        (schemeSmul C.str c (SheafOfModules.unit C.toScheme.ringCatSheaf)) =
      (smoothCurveStalkAlgebra C z.1).algebraMap c •
        𝟙 ((stalkExtDecompFunctor C z.1).obj (SheafOfModules.unit C.toScheme.ringCatSheaf)) := by
  let O := C.toScheme.ringCatSheaf
  apply ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    (SheafOfModules.unit O).val.presheaf m
  have h1 := AlgebraicGeometry.SheafOfModules.stalkMap_germ O z.1
    (schemeSmul C.str c (SheafOfModules.unit O)) V hxV s
  have hsm : ((schemeSmul C.str c (SheafOfModules.unit O)).val.app (op V)).hom s =
      (schemeSectionScalarHom C.str (op V) c) • s := rfl
  rw [hsm] at h1
  have h2 := stalkObjSchemeModule_smul C.toScheme z.1 (SheafOfModules.unit O) V hxV
    (schemeSectionScalarHom C.str (op V) c) s
  have hgerm_c : (C.toScheme.presheaf.germ V z.1 hxV).hom
      (schemeSectionScalarHom C.str (op V) c) =
      (smoothCurveStalkAlgebra C z.1).algebraMap c := by
    rw [schemeSectionScalarHom_eq_appLE C.str V]
    exact (smoothCurve_appLE_top_germ C hxV c).symm
  change ((stalkExtDecompFunctor C z.1).map (schemeSmul C.str c (SheafOfModules.unit O))).hom
      ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
        (SheafOfModules.unit O).val.presheaf V z.1 hxV).hom s) = _
  exact h1.trans (h2.symm.trans (by rw [hgerm_c]; rfl))

/-- Helper: total `k`-linear map for `stalkExtDecomp_of`. -/
def stalkExtDecompTotal
    [instLinC : Linear k (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (hlinC : instLinC = schemeSectionLinear.{u} C.str) :
    @LinearMap k k _ _ (RingHom.id k)
      (Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (∀ z : ramificationSupportFinset π, Abelian.Ext.{u} (StalkCotMod π z.1) (StalkUnitMod C z.1) 1)
      inferInstance inferInstance
      (extModuleOfLinear instLinC (curveCoverCotangentSheaf π)
        (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (piModuleOf fun z : ramificationSupportFinset π =>
        moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra C z.1)
          (StalkCotMod π z.1) (StalkUnitMod C z.1) 1) :=
  piLinearMapOf
    (extModuleOfLinear instLinC (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
    (fun z : ramificationSupportFinset π =>
      moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra C z.1) (StalkCotMod π z.1) (StalkUnitMod C z.1) 1)
    fun z => @stalkExtDecompCoord k _ _ C D π instLinC hlinC z
      (stalkExtDecompFunctor_additive C z.1) inferInstance inferInstance (stalkExtDecomp_hF_sm π z)
      (LinearEquiv.toModuleIso (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom z.1))
      (stalkUnitIso C.toScheme z.1)

private def stalkExtDecompBipEquiv (charts : IsolatingCharts π)
    [_instFB_O : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (e_iso_C : curveCoverCotangentSheaf π ≅ ⨁ stalkExtDecompComp π charts) :
    Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1 ≃+
      (∀ w : ramificationSupportFinset π,
        Abelian.Ext.{u} (stalkExtDecompComp π charts w) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :=
  let e1 : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1 ≃+
      Abelian.Ext.{u} (⨁ stalkExtDecompComp π charts) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1 :=
    { toFun := fun ξ => (Abelian.Ext.mk₀ e_iso_C.inv).comp ξ (zero_add 1)
      invFun := fun η => (Abelian.Ext.mk₀ e_iso_C.hom).comp η (zero_add 1)
      map_add' := fun _ _ => Abelian.Ext.comp_add _ _ _ _
      left_inv := fun _ => by
        dsimp only
        rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
          Abelian.Ext.mk₀_comp_mk₀, e_iso_C.hom_inv_id, Abelian.Ext.mk₀_id_comp]
      right_inv := fun _ => by
        dsimp only
        rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
          Abelian.Ext.mk₀_comp_mk₀, e_iso_C.inv_hom_id, Abelian.Ext.mk₀_id_comp] }
  e1.trans (Abelian.Ext.biproductAddEquiv (biproduct.isBilimit (stalkExtDecompComp π charts))
    (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)

private def stalkExtDecompBipTerm (charts : IsolatingCharts π)
    [_instFB_O : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (e_iso_C : curveCoverCotangentSheaf π ≅ ⨁ stalkExtDecompComp π charts)
    (w : ramificationSupportFinset π)
    (α : Abelian.Ext.{u} (stalkExtDecompComp π charts w) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1 :=
  (Abelian.Ext.mk₀ (e_iso_C.hom ≫ biproduct.π (stalkExtDecompComp π charts) w)).comp α (zero_add 1)

private theorem stalkExtDecompBipEquiv_symm_eq_sum (charts : IsolatingCharts π)
    [_instFB_O : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (e_iso_C : curveCoverCotangentSheaf π ≅ ⨁ stalkExtDecompComp π charts)
    (v : ∀ w : ramificationSupportFinset π, Abelian.Ext.{u}
      (stalkExtDecompComp π charts w) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    (stalkExtDecompBipEquiv π charts e_iso_C).symm v =
      ∑ w : ramificationSupportFinset π, stalkExtDecompBipTerm π charts e_iso_C w (v w) := by
  change (Abelian.Ext.mk₀ e_iso_C.hom).comp
      (∑ w : ramificationSupportFinset π,
        (Abelian.Ext.mk₀ (biproduct.π (stalkExtDecompComp π charts) w)).comp (v w) (zero_add 1))
      (zero_add 1) = _
  rw [Abelian.Ext.comp_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1), Abelian.Ext.mk₀_comp_mk₀]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def stalkExtDecompCoordAdd (z : ramificationSupportFinset π) :
    Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1 →+
      Abelian.Ext.{u} (StalkCotMod π z.1) (StalkUnitMod C z.1) 1 where
  toFun ξ :=
    ((Abelian.Ext.mk₀ (LinearEquiv.toModuleIso
        (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom z.1)).inv).comp
      (Abelian.Ext.mapExactFunctor (stalkExtDecompFunctor C z.1) ξ) (zero_add 1)).comp
      (Abelian.Ext.mk₀ (stalkUnitIso C.toScheme z.1).hom) (add_zero 1)
  map_zero' := by
    have h0 : Abelian.Ext.mapExactFunctor (stalkExtDecompFunctor C z.1)
        (0 : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
          (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) = 0 :=
      map_zero ((stalkExtDecompFunctor C z.1).mapExtAddHom _ _ 1)
    rw [h0, Abelian.Ext.comp_zero, Abelian.Ext.zero_comp]
  map_add' _ _ := by
    rw [Abelian.Ext.mapExactFunctor_add, Abelian.Ext.comp_add, Abelian.Ext.add_comp]

private theorem stalkExtDecomp_total_eq_diag
    [instLinC : Linear k (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (hlinC : instLinC = schemeSectionLinear.{u} C.str) (charts : IsolatingCharts π)
    [_instFB_O : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (e_iso_C : curveCoverCotangentSheaf π ≅ ⨁ stalkExtDecompComp π charts)
    (v : ∀ w : ramificationSupportFinset π, Abelian.Ext.{u}
      (stalkExtDecompComp π charts w) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
    (z : ramificationSupportFinset π) :
    stalkExtDecompTotal π hlinC ((stalkExtDecompBipEquiv π charts e_iso_C).symm v) z =
      stalkExtDecompCoordAdd π z (stalkExtDecompBipTerm π charts e_iso_C z (v z)) := by
  change stalkExtDecompCoordAdd π z ((stalkExtDecompBipEquiv π charts e_iso_C).symm v) = _
  rw [stalkExtDecompBipEquiv_symm_eq_sum, map_sum]
  exact Finset.sum_eq_single z
    (fun w _ hwz => @stalkExtDecompOffDiag k _ _ C D π charts _instFB_O e_iso_C w z hwz
      (stalkExtDecompFunctor_additive C z.1) inferInstance inferInstance _ _ (v w))
    (fun hz_mem => absurd (Finset.mem_univ z) hz_mem)

/-- Helper: bijectivity of `stalkExtDecompTotal` with explicit `HasFiniteBiproducts`. -/
theorem stalkExtDecomp_hbij_of
    [instLinC : Linear k (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (hlinC : instLinC = schemeSectionLinear.{u} C.str)
    [_instFB_O : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf)] :
    Function.Bijective (stalkExtDecompTotal π hlinC) := by
  let O := C.toScheme.ringCatSheaf
  let e_cot := fun z : ramificationSupportFinset π =>
    LinearEquiv.toModuleIso (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom z.1)
  let e_unit := fun z : ramificationSupportFinset π => stalkUnitIso C.toScheme z.1
  obtain ⟨charts⟩ := nonempty_isolatingCharts π; let M_comp := stalkExtDecompComp π charts
  let desc_C : (⨁ M_comp) ⟶ curveCoverCotangentSheaf π := biproduct.desc fun w =>
    (ExtensionByZeroModules.jShriekAdjunction (charts.W w) O).counit.app (curveCoverCotangentSheaf π)
  have instIso_desc : IsIso desc_C := isIso_biproduct_desc_jShriek π charts.W charts.hzW charts.hW_iso
  let e_iso_C : curveCoverCotangentSheaf π ≅ ⨁ M_comp := (Deformation.asIso' instIso_desc).symm
  let e_biproduct := stalkExtDecompBipEquiv π charts e_iso_C
  let diag_fn : ∀ z : ramificationSupportFinset π, Abelian.Ext.{u} (M_comp z) (SheafOfModules.unit O) 1 →
      Abelian.Ext.{u} (StalkCotMod π z.1) (StalkUnitMod C z.1) 1 :=
    fun z α => stalkExtDecompCoordAdd π z (stalkExtDecompBipTerm π charts e_iso_C z α)
  have hdesc_eq : ∀ w, (ExtensionByZeroModules.jShriekAdjunction (charts.W w) O).counit.app
        (curveCoverCotangentSheaf π) = biproduct.ι M_comp w ≫ e_iso_C.inv := fun w =>
    (biproduct.ι_desc (fun t =>
      (ExtensionByZeroModules.jShriekAdjunction (charts.W t) O).counit.app
        (curveCoverCotangentSheaf π)) w).symm
  have hdiag_bij : ∀ z, Function.Bijective (diag_fn z) := fun z =>
    @stalkExtDecompDiagBij k _ _ C D π instLinC hlinC charts _instFB_O e_iso_C z
      (stalkExtDecompFunctor_additive C z.1) inferInstance inferInstance
      (hdesc_eq z) (e_cot z) (e_unit z) (diag_fn z) fun _ => rfl
  have hdiag_fun_bij : Function.Bijective (fun (v : ∀ w, Abelian.Ext.{u} (M_comp w) (SheafOfModules.unit O) 1)
      (z : ramificationSupportFinset π) => diag_fn z (v z)) :=
    ⟨fun _ _ h => funext fun z => (hdiag_bij z).1 (congrFun h z), fun y =>
      ⟨fun z => ((hdiag_bij z).2 (y z)).choose, funext fun z => ((hdiag_bij z).2 (y z)).choose_spec⟩⟩
  have hcomp_bij : Function.Bijective (fun v => stalkExtDecompTotal π hlinC (e_biproduct.symm v)) := by
    have hfun : (fun v => stalkExtDecompTotal π hlinC (e_biproduct.symm v)) = fun v z => diag_fn z (v z) :=
      funext fun v => funext fun z => stalkExtDecomp_total_eq_diag π hlinC charts e_iso_C v z
    rw [hfun]; exact hdiag_fun_bij
  exact (Function.Bijective.of_comp_iff (stalkExtDecompTotal π hlinC) e_biproduct.symm.bijective).mp hcomp_bij

/-- Helper: intrinsic stalk `Ext¹` decomposition with explicit `[Linear k]` instance. -/
def stalkExtDecomp_of
    [instLinC : Linear k (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (hlinC : instLinC = schemeSectionLinear.{u} C.str)
    [_instFB_O : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf)] :
    LinearEquivOn k
      (extModuleOfLinear instLinC (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (piModuleOf fun z : ramificationSupportFinset π =>
        moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra C z.1) (StalkCotMod π z.1) (StalkUnitMod C z.1) 1) :=
  equivOfBijectiveOn
    (extModuleOfLinear instLinC (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
    (piModuleOf fun z : ramificationSupportFinset π =>
      moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra C z.1) (StalkCotMod π z.1) (StalkUnitMod C z.1) 1)
    (stalkExtDecompTotal π hlinC) (@stalkExtDecomp_hbij_of k _ _ C D π instLinC hlinC _instFB_O)

/-- Helper: intrinsic stalk `Ext¹` decomposition on `C` via `stalkFunctor`. -/
def stalkExtDecomp :
    LinearEquivOn k
      (extModuleOfLinear (schemeSectionLinear.{u} C.str)
        (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (piModuleOf fun z : ramificationSupportFinset π =>
        moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra C z.1) (StalkCotMod π z.1) (StalkUnitMod C z.1) 1) :=
  @stalkExtDecomp_of k _ _ C D π (schemeSectionLinear.{u} C.str) rfl Abelian.hasFiniteBiproducts

end StalkExtDecompAndPullback

end SimplyBranched
