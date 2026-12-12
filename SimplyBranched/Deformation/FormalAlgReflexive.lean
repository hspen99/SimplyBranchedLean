/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgKernel

/-!
# Reflexivity of finite locally free sheaves, dual twists, and kernels of epimorphisms

This module proves:
* `isoDualOfTensorIsoUnit` and `dualTwistAtIso`: `dualMod (twistAt D hproj A m) ≅ twistAt D hproj A (-m)`.
* `isIso_toDoubleDualMod`, `toDoubleDualIso`, and `pullback_toDoubleDualMod`: reflexivity
  `M ≅ dualMod (dualMod M)` compatible with pullback.
* `shortExact_pullback_of_isFiniteLocallyFree_target`,
  `pullback_kernel_iso_of_epi_of_isFiniteLocallyFree_target`, and
  `isFiniteLocallyFree_kernel_of_shortExact`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

section DualTwistAndDoubleDual

/-- Cocone sending sections of the unit `𝒪_X`-module to the stalk of `X.presheaf`. -/
noncomputable def unitStalkToRingStalkCocone (X : Scheme.{u}) (x : X) :
    _root_.CategoryTheory.Limits.Cocone
      ((_root_.TopologicalSpace.OpenNhds.inclusion x).op ⋙
        (SheafOfModules.unit X.ringCatSheaf).val.presheaf) where
  pt := AddCommGrpCat.of (ToType (X.presheaf.stalk x))
  ι :=
    { app := fun U =>
        AddCommGrpCat.ofHom (X.presheaf.germ U.unop.1 x U.unop.2).hom.toAddMonoidHom
      naturality := fun U V f => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro s
        exact ConcreteCategory.congr_hom
          (X.presheaf.germ_res
            ((_root_.TopologicalSpace.OpenNhds.inclusion x).map f.unop) x V.unop.2) s }

/-- Canonical morphism from the stalk of the unit `𝒪_X`-module to the stalk of `X.presheaf`. -/
noncomputable def unitStalkToRingStalkHom (X : Scheme.{u}) (x : X) :
    TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
      (SheafOfModules.unit X.ringCatSheaf).val.presheaf x ⟶
      AddCommGrpCat.of (ToType (X.presheaf.stalk x)) :=
  _root_.CategoryTheory.Limits.colimit.desc _ (unitStalkToRingStalkCocone X x)

/-- Canonical `𝒪_{X, x}`-linear map from the stalk of the unit module to the stalk ring `𝒪_{X, x}`. -/
noncomputable def unitStalkToRingStalk (X : Scheme.{u}) (x : X) :
    ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
      (SheafOfModules.unit X.ringCatSheaf).val.presheaf x) →ₗ[ToType (X.presheaf.stalk x)]
      ToType (X.presheaf.stalk x) where
  toAddHom := (unitStalkToRingStalkHom X x).hom.toAddHom
  map_smul' r a := by
    obtain ⟨U, hxU, s₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq
      (SheafOfModules.unit X.ringCatSheaf).val.presheaf a
    obtain ⟨V, hxV, r₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r
    let W := U ⊓ V
    have hxW : x ∈ W := ⟨hxU, hxV⟩
    have ha : TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf U x hxU s₀ =
        TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf W x hxW
          ((SheafOfModules.unit X.ringCatSheaf).val.presheaf.map (homOfLE inf_le_left).op s₀) :=
      (TopCat.Presheaf.germ_res_apply _ (homOfLE inf_le_left) x hxW s₀).symm
    have hr : X.presheaf.germ V x hxV r₀ =
        X.presheaf.germ W x hxW (X.presheaf.map (homOfLE inf_le_right).op r₀) :=
      (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE inf_le_right) x hxW r₀).symm
    rw [ha, hr]
    let rW : Γ(X, W) := X.presheaf.map (homOfLE inf_le_right).op r₀
    let UMod : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let sW : Γ(UMod, W) :=
      UMod.val.presheaf.map (homOfLE inf_le_left).op s₀
    have hsm : (X.presheaf.germ W x hxW).hom rW •
        TopCat.Presheaf.germ UMod.val.presheaf W x hxW sW =
        TopCat.Presheaf.germ UMod.val.presheaf W x hxW (rW • sW) :=
      (schemeMod_germ_smul UMod x W hxW rW sW).symm
    have hg : ∀ (T : X.Opens) (hxT : x ∈ T) (t : Γ(SheafOfModules.unit X.ringCatSheaf, T)),
        (unitStalkToRingStalkHom X x).hom
          (TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf T x hxT t) =
          (X.presheaf.germ T x hxT).hom t := fun T hxT t =>
      ConcreteCategory.congr_hom
        (_root_.CategoryTheory.Limits.colimit.ι_desc (unitStalkToRingStalkCocone X x)
          (op ⟨T, hxT⟩)) t
    change (unitStalkToRingStalkHom X x).hom _ =
      (X.presheaf.germ W x hxW).hom rW • (unitStalkToRingStalkHom X x).hom _
    erw [hsm]
    dsimp only [UMod]
    erw [hg, hg]
    let sW' : Γ(X, W) := sW
    change (X.presheaf.germ W x hxW).hom (rW * sW') =
      (X.presheaf.germ W x hxW).hom rW • (X.presheaf.germ W x hxW).hom sW'
    rw [smul_eq_mul]
    exact map_mul (X.presheaf.germ W x hxW).hom rW sW'

@[simp]
theorem unitStalkToRingStalk_germ (X : Scheme.{u}) (x : X) (T : X.Opens) (hxT : x ∈ T)
    (t : Γ(SheafOfModules.unit X.ringCatSheaf, T)) :
    unitStalkToRingStalk X x
      (TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf T x hxT t) =
      (X.presheaf.germ T x hxT).hom t :=
  _root_.CategoryTheory.Limits.colimit.ι_desc_apply (unitStalkToRingStalkCocone X x)
    (op (⟨T, hxT⟩ : _root_.TopologicalSpace.OpenNhds x)) t

@[simp]
theorem unitStalkToRingStalk_oneUnit (X : Scheme.{u}) (x : X) :
    unitStalkToRingStalk X x
      (TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf ⊤ x trivial
        (1 : Γ(X, ⊤))) = (1 : ToType (X.presheaf.stalk x)) :=
  (unitStalkToRingStalk_germ X x ⊤ trivial (1 : Γ(X, ⊤))).trans
    (map_one (X.presheaf.germ ⊤ x trivial).hom)

/-- Composition compatibility of `stalkLinearMap`. -/
theorem stalkLinearMap_comp {X : Scheme.{u}} (x : X) {F G H : X.Modules}
    (φ : F ⟶ G) (ψ : G ⟶ H) (m : ToType (TopCat.Presheaf.stalk F.val.presheaf x)) :
    stalkLinearMap x (φ ≫ ψ) m = stalkLinearMap x ψ (stalkLinearMap x φ m) := by
  change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((Scheme.Modules.toPresheaf X).map (φ ≫ ψ))).hom m =
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((Scheme.Modules.toPresheaf X).map ψ)).hom
      (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((Scheme.Modules.toPresheaf X).map φ)).hom m)
  rw [(Scheme.Modules.toPresheaf X).map_comp,
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_comp]
  rfl

/-- Identity compatibility of `stalkLinearMap`. -/
theorem stalkLinearMap_id {X : Scheme.{u}} (x : X) (F : X.Modules)
    (m : ToType (TopCat.Presheaf.stalk F.val.presheaf x)) :
    stalkLinearMap x (𝟙 F) m = m := by
  change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((Scheme.Modules.toPresheaf X).map (𝟙 F))).hom m = m
  rw [(Scheme.Modules.toPresheaf X).map_id,
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_id]
  rfl

/-- If `schemeTensor L M ≅ unit` with `L, M` finite locally free of rank `1`, then `L ≅ dualMod M`. -/
def isoDualOfTensorIsoUnit {X : Scheme.{u}} (L M : X.Modules)
    (hL : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1)
    (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M 1)
    (e : schemeTensor L M ≅ SheafOfModules.unit X.ringCatSheaf) :
    L ≅ dualMod M := by
  have hiso : IsIso (curryToDual e.hom) := by
    refine (AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap (O := X.ringCatSheaf)
      (M := (L : SheafOfModules.{u} X.ringCatSheaf)) (N := dualMod M)
      (curryToDual e.hom)).2 fun x => ?_
    obtain ⟨U, hxU, ⟨eU⟩⟩ := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff L 1).mpr hL x
    obtain ⟨V, hxV, ⟨eV⟩⟩ := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff M 1).mpr hM x
    let W := U ⊓ V
    have hxW : x ∈ W := ⟨hxU, hxV⟩
    obtain ⟨⟨⟨l, _⟩, eLx, _⟩, _, hel, _⟩ :=
      dualBasisStalkEquiv L U 1 hL (eU ≪≫ (biproductUnitIsoFree 1).symm) x hxU
    obtain ⟨⟨⟨m, _⟩, eMx, _⟩, _, hem, _⟩ :=
      dualBasisStalkEquiv M V 1 hM (eV ≪≫ (biproductUnitIsoFree 1).symm) x hxV
    have _ : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (dualMod M) 1 :=
      isFiniteLocallyFreeOfRank_dualMod M 1 hM
    obtain ⟨eQx⟩ := stalkLinearEquivFinOfRank (dualMod M) 1 ‹_› x
    let l₀ := TopCat.Presheaf.germ L.val.presheaf U x hxU (l 0)
    let m₀ := TopCat.Presheaf.germ M.val.presheaf V x hxV (m 0)
    let tIso := Stacks.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso X.toRingedSpace x L M
    have htensor : ∀ t : ToType (TopCat.Presheaf.stalk L.val.presheaf x) ⊗[ToType (X.presheaf.stalk x)]
        ToType (TopCat.Presheaf.stalk M.val.presheaf x),
        ∃ c : ToType (X.presheaf.stalk x), t = c • (l₀ ⊗ₜ[ToType (X.presheaf.stalk x)] m₀) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        have ha : a = (eLx.symm a 0) • l₀ := by
          have ha1 : eLx (fun _ => eLx.symm a 0) = a := by
            have hfun : (fun _ : Fin 1 => eLx.symm a 0) = eLx.symm a := by
              ext k; fin_cases k; rfl
            rw [hfun, LinearEquiv.apply_symm_apply]
          have h1 : eLx (fun _ => (1 : ToType (X.presheaf.stalk x))) = l₀ := by
            have : (fun _ : Fin 1 => (1 : ToType (X.presheaf.stalk x))) = Pi.single 0 1 := by
              ext k; fin_cases k; simp
            rw [this, hel 0]
          calc a = eLx (eLx.symm a 0 • fun _ => 1) := by
                simpa [Pi.smul_def, smul_eq_mul] using ha1.symm
            _ = eLx.symm a 0 • l₀ := by rw [map_smul, h1]
        have hb : b = (eMx.symm b 0) • m₀ := by
          have hb1 : eMx (fun _ => eMx.symm b 0) = b := by
            have hfun : (fun _ : Fin 1 => eMx.symm b 0) = eMx.symm b := by
              ext k; fin_cases k; rfl
            rw [hfun, LinearEquiv.apply_symm_apply]
          have h1 : eMx (fun _ => (1 : ToType (X.presheaf.stalk x))) = m₀ := by
            have : (fun _ : Fin 1 => (1 : ToType (X.presheaf.stalk x))) = Pi.single 0 1 := by
              ext k; fin_cases k; simp
            rw [this, hem 0]
          calc b = eMx (eMx.symm b 0 • fun _ => 1) := by
                simpa [Pi.smul_def, smul_eq_mul] using hb1.symm
            _ = eMx.symm b 0 • m₀ := by rw [map_smul, h1]
        refine ⟨eLx.symm a 0 * eMx.symm b 0, ?_⟩
        conv_lhs => rw [ha, hb]
        rw [TensorProduct.smul_tmul_smul]
      | add _ _ h₁ h₂ =>
        rcases h₁ with ⟨c₁, rfl⟩; rcases h₂ with ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, (add_smul _ _ _).symm⟩
    let oneUnit : ToType (TopCat.Presheaf.stalk (SheafOfModules.unit X.ringCatSheaf).val.presheaf x) :=
      TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf ⊤ x trivial (1 : Γ(X, ⊤))
    obtain ⟨c, hc⟩ := htensor (tIso ((stalkLinearMap x e.inv) oneUnit))
    let lW := L.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op (l 0)
    let mW := M.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op (m 0)
    let u : ToType (X.presheaf.stalk x) :=
      (X.presheaf.germ W x hxW).hom (e.hom.val.app (op W)
        (Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X)
          L M (op W) lW mW))
    have htIso_germ : tIso (TopCat.Presheaf.germ (schemeTensor L M).val.presheaf W x hxW
        (Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X)
          L M (op W) lW mW)) =
        l₀ ⊗ₜ[ToType (X.presheaf.stalk x)] m₀ := by
      have hsec : Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection
          X.toRingedSpace L M (op W) (lW ⊗ₜ[Γ(X, W)] mW) =
          Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X)
            L M (op W) lW mW :=
        Stacks.PullbackTensorIso.toTensorSheafSection_eq_tensorSheafUnit X.toRingedSpace L M (op W) lW mW
      have hg := Stacks.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso_germ
        X.toRingedSpace x L M W hxW lW mW
      rw [hsec] at hg
      have hlW : TopCat.Presheaf.germ L.val.presheaf W x hxW lW = l₀ :=
        TopCat.Presheaf.germ_res_apply L.val.presheaf (homOfLE inf_le_left) x hxW (l 0)
      have hmW : TopCat.Presheaf.germ M.val.presheaf W x hxW mW = m₀ :=
        TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE inf_le_right) x hxW (m 0)
      dsimp only [Stacks.SheafOfModules.TensorStalkRingedSpace.grpGerm] at hg
      erw [hlW, hmW] at hg
      exact hg
    have hcu : c * u = 1 := by
      let comp : ToType (TopCat.Presheaf.stalk L.val.presheaf x) ⊗[ToType (X.presheaf.stalk x)]
          ToType (TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[ToType (X.presheaf.stalk x)]
          ToType (X.presheaf.stalk x) :=
        { toFun := fun t => unitStalkToRingStalk X x (stalkLinearMap x e.hom (tIso.symm t))
          map_add' := fun a b => by
            have ha := LinearEquiv.map_add tIso.symm a b
            erw [ha, (stalkLinearMap x e.hom).map_add, (unitStalkToRingStalk X x).map_add]
          map_smul' := fun r a => by
            have hs := LinearEquiv.map_smul tIso.symm r a
            erw [hs, (stalkLinearMap x e.hom).map_smul, (unitStalkToRingStalk X x).map_smul]
            rfl }
      have h1 : comp (tIso ((stalkLinearMap x e.inv) oneUnit)) =
          (1 : ToType (X.presheaf.stalk x)) := by
        dsimp only [comp, LinearMap.coe_mk, AddHom.coe_mk]
        erw [tIso.symm_apply_apply]
        have hid : (stalkLinearMap x e.hom) ((stalkLinearMap x e.inv) oneUnit) = oneUnit :=
          (stalkLinearMap_comp x e.inv e.hom oneUnit).symm.trans
            ((congrArg (fun f => stalkLinearMap x f oneUnit) e.inv_hom_id).trans
              (stalkLinearMap_id x _ oneUnit))
        rw [hid]
        exact unitStalkToRingStalk_oneUnit X x
      have h2 : comp (l₀ ⊗ₜ[ToType (X.presheaf.stalk x)] m₀) = u := by
        rw [← htIso_germ]
        dsimp only [comp, LinearMap.coe_mk, AddHom.coe_mk]
        erw [tIso.symm_apply_apply]
        have hsg := stalkLinearMap_germ x e.hom W hxW
          (Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X)
            L M (op W) lW mW)
        exact (congrArg (unitStalkToRingStalk X x) hsg).trans (unitStalkToRingStalk_germ X x W hxW _)
      rw [hc, map_smul, h2] at h1
      rw [smul_eq_mul] at h1
      exact h1
    let eScale : (Fin 1 → ToType (X.presheaf.stalk x)) ≃ₗ[ToType (X.presheaf.stalk x)]
        (Fin 1 → ToType (X.presheaf.stalk x)) :=
      { toFun := fun v => u • v
        invFun := fun v => c • v
        left_inv := fun v => by show c • (u • v) = v; rw [smul_smul, hcu, one_smul]
        right_inv := fun v => by show u • (c • v) = v; rw [smul_smul, mul_comm u c, hcu, one_smul]
        map_add' := fun _ _ => smul_add _ _ _
        map_smul' := fun r v => by ext k; dsimp; ring }
    let eP := eLx.symm.trans eScale
    refine linearMap_bijective_of_dual_pairing eP eQx (stalkLinearMap x (curryToDual e.hom))
      (dualStalkEval M V x hxV m) fun i j => ?_
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi hj
    have heP_symm : eP.symm (Pi.single 0 1) = c • l₀ := by
      have hsc : eScale.symm (Pi.single 0 1) = c • Pi.single 0 (1 : ToType (X.presheaf.stalk x)) := rfl
      change eLx (eScale.symm (Pi.single 0 1)) = c • l₀
      rw [hsc, map_smul, hel 0]
    rw [heP_symm, map_smul]
    have hl0 : l₀ = TopCat.Presheaf.germ L.val.presheaf W x hxW lW :=
      (TopCat.Presheaf.germ_res_apply L.val.presheaf (homOfLE inf_le_left) x hxW (l 0)).symm
    rw [hl0]
    have h1 := stalkLinearMap_germ x (curryToDual e.hom) W hxW lW
    have h2 := dualStalkEval_germ M V W x hxV hxW inf_le_right m
      (((curryToDual e.hom).val.app (op W)).hom lW) 0
    have h3 : (M.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op) (m 0) = mW := rfl
    rw [map_smul, Pi.smul_apply, smul_eq_mul, h1, h2, h3, curryToDual_apply]
    dsimp only [unitValToΓ]
    exact hcu
  exact @asIso _ _ _ _ (curryToDual e.hom) hiso

/-- `dualMod (twistAt D hproj A m) ≅ twistAt D hproj A (-m)` for any `k`-algebra `A` and `m : ℤ`. -/
def dualTwistAtIso {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) (A : Type u) [CommRing A] [Algebra k A]
    (m : ℤ) :
    dualMod (twistAt D hproj A m) ≅ twistAt D hproj A (-m) :=
  (isoDualOfTensorIsoUnit (twistAt D hproj A (-m)) (twistAt D hproj A m)
    (isFiniteLocallyFreeOfRank_twistAt D hproj A (-m))
    (isFiniteLocallyFreeOfRank_twistAt D hproj A m)
    (twistAtTensorIso D hproj A (-m) m ≪≫
      (Scheme.Modules.pullback (constCurveToCurve D A)).mapIso
        (eqToIso (by ring_nf : twistBase D hproj (-m + m) = twistBase D hproj 0)) ≪≫
      twistAtZeroIso D hproj A)).symm

/-- `toDoubleDualMod M` is an isomorphism whenever `M` is finite locally free of rank `r`. -/
theorem isIso_toDoubleDualMod {X : Scheme.{u}} (M : X.Modules) (r : ℕ)
    (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r) :
    IsIso (toDoubleDualMod M) := by
  refine (AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap (O := X.ringCatSheaf)
    (M := (M : SheafOfModules.{u} X.ringCatSheaf)) (N := dualMod (dualMod M))
    (toDoubleDualMod M)).2 fun x => ?_
  obtain ⟨V, hxV, ⟨eV⟩⟩ := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff M r).mpr hM x
  let eBip := eV ≪≫ (biproductUnitIsoFree r).symm
  obtain ⟨⟨⟨b, β⟩, eMx, _⟩, hbβ, heb, _⟩ := dualBasisStalkEquiv M V r hM eBip x hxV
  have _ : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (dualMod (dualMod M)) r :=
    isFiniteLocallyFreeOfRank_dualMod (dualMod M) r (isFiniteLocallyFreeOfRank_dualMod M r hM)
  obtain ⟨eQQx⟩ := stalkLinearEquivFinOfRank (dualMod (dualMod M)) r ‹_› x
  refine linearMap_bijective_of_dual_pairing eMx.symm eQQx (stalkLinearMap x (toDoubleDualMod M))
    (dualStalkEval (dualMod M) V x hxV β) fun i j => ?_
  change dualStalkEval (dualMod M) V x hxV β
    (stalkLinearMap x (toDoubleDualMod M) (eMx (Pi.single i 1))) j = if i = j then 1 else 0
  have h1 : eMx (Pi.single i 1) = TopCat.Presheaf.germ M.val.presheaf V x hxV (b i) := heb i
  have h2 := stalkLinearMap_germ x (toDoubleDualMod M) V hxV (b i)
  have h3 := dualStalkEval_germ (dualMod M) V V x hxV hxV le_rfl β
    (((toDoubleDualMod M).val.app (op V)).hom (b i)) j
  have hid : (dualMod M).presheaf.map (homOfLE (le_rfl : V ≤ V)).op (β j) = β j :=
    ConcreteCategory.congr_hom ((dualMod M).presheaf.map_id (op V)) (β j)
  rw [h1, h2, h3, hid, toDoubleDualMod_apply, hbβ j i]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, map_one]
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, map_zero]

/-- Reflexivity isomorphism `M ≅ dualMod (dualMod M)` for finite locally free sheaves of rank `r`. -/
def toDoubleDualIso {X : Scheme.{u}} (M : X.Modules) (r : ℕ)
    (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r) :
    M ≅ dualMod (dualMod M) :=
  @asIso _ _ _ _ (toDoubleDualMod M) (isIso_toDoubleDualMod M r hM)

/-- Stalkwise equality test for morphisms of `𝒪_X`-modules. -/
theorem hom_ext_stalk {X : Scheme.{u}} {F G : X.Modules} {φ ψ : F ⟶ G}
    (h : ∀ x : X, stalkLinearMap x φ = stalkLinearMap x ψ) : φ = ψ := by
  apply SheafOfModules.hom_ext
  refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
  refine TopCat.Presheaf.section_ext ⟨G.val.presheaf, G.isSheaf⟩ U.unop _ _ fun x hx => ?_
  change TopCat.Presheaf.germ G.val.presheaf U.unop x hx ((φ.val.app U).hom s) =
    TopCat.Presheaf.germ G.val.presheaf U.unop x hx ((ψ.val.app U).hom s)
  rw [← stalkLinearMap_germ x φ U.unop hx s, ← stalkLinearMap_germ x ψ U.unop hx s, h x]

/-- Compatibility of `toDoubleDualMod` with `pullbackDualIso`. -/
theorem pullback_toDoubleDualMod {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (r : ℕ) (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r) :
    (Scheme.Modules.pullback f).map (toDoubleDualMod M) ≫
      pullbackDualHom f (dualMod M) ≫
      dualMapMod (pullbackDualIso f M r hM).inv =
      toDoubleDualMod ((Scheme.Modules.pullback f).obj M) := by
  apply hom_ext_stalk
  intro x
  let y : Y := f.toLRSHom.toShHom.hom.base x
  obtain ⟨V, hyV, ⟨eV⟩⟩ := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff M r).mpr hM y
  let eBip := eV ≪≫ (biproductUnitIsoFree r).symm
  obtain ⟨⟨⟨b, β⟩, eMy, _⟩, hbβ, heb, _⟩ :=
    dualBasisStalkEquiv M V r hM eBip y hyV
  let _ : Algebra (ToType (Y.presheaf.stalk y)) (ToType (X.presheaf.stalk x)) :=
    (f.toLRSHom.toShHom.hom.stalkMap x).hom.toAlgebra
  obtain ⟨ePB_M, hePB_M⟩ := RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv
    f.toLRSHom.toShHom M x
  let eBasisXM := (Module.Basis.ofEquivFun eMy.symm).baseChange (ToType (X.presheaf.stalk x))
    |>.map ePB_M.symm
  let pb_β : Fin r → Γ(dualMod ((Scheme.Modules.pullback f).obj M), f ⁻¹ᵁ V) := fun j =>
    (pullbackDualIso f M r hM).hom.val.app (op (f ⁻¹ᵁ V))
      (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom (dualMod M) (op V) (β j))
  have _ : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback f).obj M) r :=
    isFiniteLocallyFreeOfRank_pullback f M r hM
  have _ : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (dualMod (dualMod ((Scheme.Modules.pullback f).obj M))) r :=
    isFiniteLocallyFreeOfRank_dualMod _ r (isFiniteLocallyFreeOfRank_dualMod _ r ‹_›)
  obtain ⟨eQQx⟩ := stalkLinearEquivFinOfRank
    (dualMod (dualMod ((Scheme.Modules.pullback f).obj M))) r ‹_› x
  let ev := dualStalkEval (dualMod ((Scheme.Modules.pullback f).obj M)) (f ⁻¹ᵁ V) x hyV pb_β
  have hRHS_eq (i j : Fin r) :
      ev (stalkLinearMap x (toDoubleDualMod ((Scheme.Modules.pullback f).obj M))
        (TopCat.Presheaf.germ ((Scheme.Modules.pullback f).obj M).val.presheaf (f ⁻¹ᵁ V) x hyV
          (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i)))) j =
      (X.presheaf.germ (f ⁻¹ᵁ V) x hyV).hom
        ((f.app V).hom (if j = i then (1 : Γ(Y, V)) else 0)) := by
    change dualStalkEval (dualMod ((Scheme.Modules.pullback f).obj M)) (f ⁻¹ᵁ V) x hyV pb_β
      (stalkLinearMap x (toDoubleDualMod ((Scheme.Modules.pullback f).obj M))
        (TopCat.Presheaf.germ ((Scheme.Modules.pullback f).obj M).val.presheaf (f ⁻¹ᵁ V) x hyV
          (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i)))) j = _
    have hst := stalkLinearMap_germ x (toDoubleDualMod ((Scheme.Modules.pullback f).obj M))
      (f ⁻¹ᵁ V) hyV (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i))
    have hdg := dualStalkEval_germ (dualMod ((Scheme.Modules.pullback f).obj M))
      (f ⁻¹ᵁ V) (f ⁻¹ᵁ V) x hyV hyV le_rfl pb_β
      (((toDoubleDualMod ((Scheme.Modules.pullback f).obj M)).val.app (op (f ⁻¹ᵁ V))).hom
        (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i))) j
    have hid : (dualMod ((Scheme.Modules.pullback f).obj M)).presheaf.map
        (homOfLE (le_rfl : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ V)).op (pb_β j) = pb_β j :=
      ConcreteCategory.congr_hom
        ((dualMod ((Scheme.Modules.pullback f).obj M)).presheaf.map_id _) (pb_β j)
    have hpb : @unitValToΓ X (f ⁻¹ᵁ V) (((pb_β j).app (op (Over.mk (𝟙 (f ⁻¹ᵁ V))))).hom
          (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i))) =
        (f.app V).hom (@unitValToΓ Y V (((β j).app (op (Over.mk (𝟙 V)))).hom (b i))) :=
      pullbackDualHom_pullbackUnit_eval f M V (β j) (b i)
    rw [hst, hdg, hid]
    erw [toDoubleDualMod_apply]
    rw [hpb, hbβ j i]
  have hev_surj : Function.Surjective ev := by
    refine fun v => ⟨(stalkLinearMap x (toDoubleDualMod ((Scheme.Modules.pullback f).obj M)))
      (∑ i : Fin r, v i • TopCat.Presheaf.germ ((Scheme.Modules.pullback f).obj M).val.presheaf (f ⁻¹ᵁ V) x hyV
        (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i))), ?_⟩
    ext j
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hRHS_eq]
    simp only [apply_ite, map_one, map_zero, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hev_inj : Function.Injective ev := by
    have hbij : Function.Bijective (ev.comp eQQx.symm.toLinearMap) :=
      OrzechProperty.bijective_of_surjective_endomorphism _ (hev_surj.comp eQQx.symm.surjective)
    intro a b hab
    apply eQQx.injective
    apply hbij.1
    change ev (eQQx.symm (eQQx a)) = ev (eQQx.symm (eQQx b))
    rw [eQQx.symm_apply_apply, eQQx.symm_apply_apply, hab]
  apply eBasisXM.ext
  intro i
  apply hev_inj
  have hi_germ : eBasisXM i =
      TopCat.Presheaf.germ ((Scheme.Modules.pullback f).obj M).val.presheaf (f ⁻¹ᵁ V) x hyV
        (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i)) := by
    have hbi : eMy (Pi.single i 1) = TopCat.Presheaf.germ M.val.presheaf V y hyV (b i) := heb i
    have heBY : (Module.Basis.ofEquivFun eMy.symm) i = eMy (Pi.single i 1) :=
      congrFun (Module.Basis.coe_ofEquivFun eMy.symm) i
    have h_eq : ePB_M (TopCat.Presheaf.germ ((Scheme.Modules.pullback f).obj M).val.presheaf (f ⁻¹ᵁ V) x hyV
        (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i))) =
        (1 : ToType (X.presheaf.stalk x)) ⊗ₜ[ToType (Y.presheaf.stalk y)]
          TopCat.Presheaf.germ M.val.presheaf V y hyV (b i) :=
      hePB_M V hyV (b i)
    have h_lhs : eBasisXM i =
        ePB_M.symm ((1 : ToType (X.presheaf.stalk x)) ⊗ₜ[ToType (Y.presheaf.stalk y)]
          TopCat.Presheaf.germ M.val.presheaf V y hyV (b i)) := by
      dsimp only [eBasisXM]
      erw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
      rw [heBY, hbi]
      all_goals rfl
    exact h_lhs.trans ((congrArg ePB_M.symm h_eq).symm.trans (ePB_M.symm_apply_apply _))
  rw [hi_germ]
  ext j
  have hRHS : ev (stalkLinearMap x (toDoubleDualMod ((Scheme.Modules.pullback f).obj M))
      (TopCat.Presheaf.germ ((Scheme.Modules.pullback f).obj M).val.presheaf (f ⁻¹ᵁ V) x hyV
        (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i)))) j =
      if i = j then (1 : ToType (X.presheaf.stalk x)) else 0 := by
    rw [hRHS_eq i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, map_one]
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, map_zero]
  have hunit_nat : (((Scheme.Modules.pullback f).map (toDoubleDualMod M)).val.app (op (f ⁻¹ᵁ V))).hom
      (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i)) =
      Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom (dualMod (dualMod M)) (op V)
        (((toDoubleDualMod M).val.app (op V)).hom (b i)) := by
    have hnat := congrArg (fun φ => (φ.val.app (op V)).hom (b i))
      ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
        f.toLRSHom.toShHom).unit.naturality (toDoubleDualMod M))
    exact hnat.symm
  have hinv_pb : ((pullbackDualIso f M r hM).inv.val.app (op (f ⁻¹ᵁ V))).hom (pb_β j) =
      Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom (dualMod M) (op V) (β j) := by
    have := congrArg (fun φ => (φ.val.app (op (f ⁻¹ᵁ V))).hom
      (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom (dualMod M) (op V) (β j)))
      (pullbackDualIso f M r hM).hom_inv_id
    exact this
  have hLHS : ev (stalkLinearMap x ((Scheme.Modules.pullback f).map (toDoubleDualMod M) ≫
      pullbackDualHom f (dualMod M) ≫ dualMapMod (pullbackDualIso f M r hM).inv)
      (TopCat.Presheaf.germ ((Scheme.Modules.pullback f).obj M).val.presheaf (f ⁻¹ᵁ V) x hyV
        (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i)))) j =
      if i = j then (1 : ToType (X.presheaf.stalk x)) else 0 := by
    change dualStalkEval (dualMod ((Scheme.Modules.pullback f).obj M)) (f ⁻¹ᵁ V) x hyV pb_β
      (stalkLinearMap x ((Scheme.Modules.pullback f).map (toDoubleDualMod M) ≫
        pullbackDualHom f (dualMod M) ≫ dualMapMod (pullbackDualIso f M r hM).inv)
        (TopCat.Presheaf.germ ((Scheme.Modules.pullback f).obj M).val.presheaf (f ⁻¹ᵁ V) x hyV
          (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i)))) j = _
    have hst := stalkLinearMap_germ x ((Scheme.Modules.pullback f).map (toDoubleDualMod M) ≫
        pullbackDualHom f (dualMod M) ≫ dualMapMod (pullbackDualIso f M r hM).inv)
      (f ⁻¹ᵁ V) hyV (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i))
    have hdg := dualStalkEval_germ (dualMod ((Scheme.Modules.pullback f).obj M))
      (f ⁻¹ᵁ V) (f ⁻¹ᵁ V) x hyV hyV le_rfl pb_β
      ((((Scheme.Modules.pullback f).map (toDoubleDualMod M) ≫
        pullbackDualHom f (dualMod M) ≫ dualMapMod (pullbackDualIso f M r hM).inv).val.app
          (op (f ⁻¹ᵁ V))).hom (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i))) j
    have hid : (dualMod ((Scheme.Modules.pullback f).obj M)).presheaf.map
        (homOfLE (le_rfl : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ V)).op (pb_β j) = pb_β j :=
      ConcreteCategory.congr_hom
        ((dualMod ((Scheme.Modules.pullback f).obj M)).presheaf.map_id _) (pb_β j)
    have hstep : (((((Scheme.Modules.pullback f).map (toDoubleDualMod M) ≫
          pullbackDualHom f (dualMod M) ≫ dualMapMod (pullbackDualIso f M r hM).inv).val.app
            (op (f ⁻¹ᵁ V))).hom
          (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i))).app
            (op (Over.mk (𝟙 (f ⁻¹ᵁ V))))).hom (pb_β j) =
        (((pullbackDualHom f (dualMod M)).val.app (op (f ⁻¹ᵁ V))
          (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom (dualMod (dualMod M)) (op V)
            (((toDoubleDualMod M).val.app (op V)).hom (b i)))).app
              (op (Over.mk (𝟙 (f ⁻¹ᵁ V))))).hom
          (((pullbackDualIso f M r hM).inv.val.app (op (f ⁻¹ᵁ V))).hom (pb_β j)) := by
      have h1 : ((((Scheme.Modules.pullback f).map (toDoubleDualMod M) ≫
            pullbackDualHom f (dualMod M) ≫ dualMapMod (pullbackDualIso f M r hM).inv).val.app
              (op (f ⁻¹ᵁ V))).hom
            (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i))) =
          ((dualMapMod (pullbackDualIso f M r hM).inv).val.app (op (f ⁻¹ᵁ V))).hom
            (((pullbackDualHom f (dualMod M)).val.app (op (f ⁻¹ᵁ V))).hom
              ((((Scheme.Modules.pullback f).map (toDoubleDualMod M)).val.app (op (f ⁻¹ᵁ V))).hom
                (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b i)))) := rfl
      rw [h1, hunit_nat]
      rfl
    have hpb := pullbackDualHom_pullbackUnit_eval f (dualMod M) V
      (((toDoubleDualMod M).val.app (op V)).hom (b i)) (β j)
    rw [hst, hdg, hid]
    dsimp only
    rw [hstep, hinv_pb, hpb]
    erw [toDoubleDualMod_apply]
    rw [hbβ j i]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, map_one]
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, map_zero]
  exact hLHS.trans hRHS.symm

end DualTwistAndDoubleDual

section KernelShortExact

lemma modulesStalkFunctor_preservesZeroMorphisms (X : Scheme.{u}) (x : X) :
    (Stacks.ModuleSkyscraper.modulesStalkFunctor X x).PreservesZeroMorphisms :=
  { map_zero := fun M N => ModuleCat.hom_ext (LinearMap.ext fun m => by
      obtain ⟨U, hxU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf m
      exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
        ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (0 : M ⟶ N).val) a).trans
        (map_zero (TopCat.Presheaf.germ N.val.presheaf U x hxU).hom)) }

/-- Characterization of short exactness in `X.Modules` via `Stacks.ModuleSkyscraper.modulesStalkFunctor`. -/
theorem shortExact_iff_modulesStalkFunctor_map_shortExact {X : Scheme.{u}}
    (S : ShortComplex X.Modules) :
    S.ShortExact ↔
      ∀ x : X,
        let _ := modulesStalkFunctor_preservesZeroMorphisms X x
        (S.map (Stacks.ModuleSkyscraper.modulesStalkFunctor X x)).ShortExact := by
  let S' : ShortComplex (SheafOfModules.{u} X.ringCatSheaf) :=
    ShortComplex.mk (S.f : (S.X₁ : SheafOfModules.{u} X.ringCatSheaf) ⟶ S.X₂)
      (S.g : (S.X₂ : SheafOfModules.{u} X.ringCatSheaf) ⟶ S.X₃) S.zero
  have hSS' : S.ShortExact ↔ S'.ShortExact := Iff.rfl
  rw [hSS', AlgebraicGeometry.SheafOfModules.shortExact_iff_stalkFunctor_map_shortExact
    (O := X.ringCatSheaf) S']
  refine forall_congr' fun x => ?_
  have _ := modulesStalkFunctor_preservesZeroMorphisms X x
  have hex : (S'.map (AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x)).Exact ↔
      (S.map (Stacks.ModuleSkyscraper.modulesStalkFunctor X x)).Exact := by
    rw [(S'.map (AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x)).exact_iff_exact_map_forget₂,
      (S.map (Stacks.ModuleSkyscraper.modulesStalkFunctor X x)).exact_iff_exact_map_forget₂]
    rfl
  have hmono : Mono (S'.map (AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x)).f ↔
      Mono (S.map (Stacks.ModuleSkyscraper.modulesStalkFunctor X x)).f := by
    rw [ModuleCat.mono_iff_injective, ModuleCat.mono_iff_injective]
    rfl
  have hepi : Epi (S'.map (AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x)).g ↔
      Epi (S.map (Stacks.ModuleSkyscraper.modulesStalkFunctor X x)).g := by
    rw [ModuleCat.epi_iff_surjective, ModuleCat.epi_iff_surjective]
    rfl
  exact ⟨fun h => ShortComplex.ShortExact.mk' (hex.mp h.exact) (hmono.mp h.mono_f) (hepi.mp h.epi_g),
    fun h => ShortComplex.ShortExact.mk' (hex.mpr h.exact) (hmono.mpr h.mono_f) (hepi.mpr h.epi_g)⟩

/-- Pullback preserves `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree`. -/
theorem isFiniteLocallyFree_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (hM : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback f).obj M) := by
  have hM' := (Scheme.Modules.isFiniteLocallyFree_iff M).mpr hM
  rw [← Scheme.Modules.isFiniteLocallyFree_iff]
  intro x
  obtain ⟨V, hxV, I, hIfin, ⟨eV⟩⟩ := hM' (f.base x)
  let U : X.Opens := f ⁻¹ᵁ V
  have hxU : x ∈ U := hxV
  have eFree : (Scheme.Modules.pullback (f ∣_ V)).obj
      (SheafOfModules.free (R := V.toScheme.ringCatSheaf) I) ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) I :=
    RingedSpaceModuleAdjunction.modulePullbackObjFreeIso (f ∣_ V).toLRSHom.toShHom I
  have eU : ((Scheme.Modules.pullback f).obj M).restrict U.ι ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) I :=
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).app ((Scheme.Modules.pullback f).obj M) ≪≫
      (Scheme.Modules.pullbackComp U.ι f).app M ≪≫
      (Scheme.Modules.pullbackCongr (morphismRestrict_ι f V).symm).app M ≪≫
      (Scheme.Modules.pullbackComp (f ∣_ V) V.ι).symm.app M ≪≫
      (Scheme.Modules.pullback (f ∣_ V)).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback V.ι).symm.app M ≪≫ eV) ≪≫
      eFree
  exact ⟨U, hxU, I, hIfin, ⟨eU⟩⟩

/-- Pulling back a short exact sequence whose third term is finite locally free yields a short
exact sequence (because every stalk sequence splits). -/
theorem shortExact_pullback_of_isFiniteLocallyFree_target {X Y : Scheme.{u}} (f : X ⟶ Y)
    (S : ShortComplex Y.Modules) (hS : S.ShortExact)
    (hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S.X₃) :
    (S.map (Scheme.Modules.pullback f)).ShortExact := by
  rw [shortExact_iff_modulesStalkFunctor_map_shortExact]
  intro x
  have _ : (Scheme.Modules.pullback f).Additive := pullback_additive f
  let y := f.base x
  have _ := modulesStalkFunctor_preservesZeroMorphisms Y y
  have _ := modulesStalkFunctor_preservesZeroMorphisms X x
  have hSy : (S.map (Stacks.ModuleSkyscraper.modulesStalkFunctor Y y)).ShortExact :=
    (shortExact_iff_modulesStalkFunctor_map_shortExact S).mp hS y
  have hfree : Module.Free (ToType (Y.presheaf.stalk y))
      (ToType (TopCat.Presheaf.stalk S.X₃.val.presheaf y)) :=
    (@Stacks.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree Y S.X₃ hG y).1
  have _ : Module.Free (ToType (Y.presheaf.stalk y))
      ((S.map (Stacks.ModuleSkyscraper.modulesStalkFunctor Y y)).X₃) := hfree
  have _ : Module.Projective (ToType (Y.presheaf.stalk y))
      ((S.map (Stacks.ModuleSkyscraper.modulesStalkFunctor Y y)).X₃) :=
    Module.Projective.of_basis (Module.Free.chooseBasis _ _)
  have _ : Projective ((S.map (Stacks.ModuleSkyscraper.modulesStalkFunctor Y y)).X₃) :=
    inferInstance
  let splitY : (S.map (Stacks.ModuleSkyscraper.modulesStalkFunctor Y y)).Splitting :=
    hSy.splittingOfProjective
  have hL : ((S.map (Stacks.ModuleSkyscraper.modulesStalkFunctor Y y)).map
      (ModuleCat.extendScalars (f.stalkMap x).hom)).ShortExact :=
    (splitY.map (ModuleCat.extendScalars (f.stalkMap x).hom)).shortExact
  exact (ShortComplex.shortExact_iff_of_iso
    (ShortComplex.mapNatIso S (Stacks.ModuleSkyscraper.pullbackStalkIso f x))).mp hL

/-- Pullback along any morphism preserves kernels of epimorphisms onto finite locally free modules. -/
def pullback_kernel_iso_of_epi_of_isFiniteLocallyFree_target {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F G : Y.Modules} (β : F ⟶ G) [Epi β]
    (hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G) :
    (Scheme.Modules.pullback f).obj (kernel β) ≅
      kernel ((Scheme.Modules.pullback f).map β) := by
  have _ : (Scheme.Modules.pullback f).Additive := pullback_additive f
  let S : ShortComplex Y.Modules := ShortComplex.mk (kernel.ι β) β (kernel.condition β)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel β)
    inferInstance ‹Epi β›
  have hSf := shortExact_pullback_of_isFiniteLocallyFree_target f S hS hG
  exact (hSf.fIsKernel).conePointUniqueUpToIso (limit.isLimit _)

/-- On a locally Noetherian scheme, the kernel of a short exact sequence whose middle and target
terms are finite locally free is again finite locally free. -/
theorem isFiniteLocallyFree_kernel_of_shortExact {X : Scheme.{u}} [IsLocallyNoetherian X]
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S.X₂)
    (hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S.X₃) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S.X₁ := by
  have _ : Stacks.SheafOfModules.IsCoherent (S.X₂ : SheafOfModules.{u} X.ringCatSheaf) :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent'_of_isCoherent
      (Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X S.X₂)
  have _ : Stacks.SheafOfModules.IsCoherent (S.X₃ : SheafOfModules.{u} X.ringCatSheaf) :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent'_of_isCoherent
      (Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X S.X₃)
  have _ : Stacks.SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf) :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent'_of_isCoherent
      (Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X)
  have hKc : Stacks.SheafOfModules.IsCoherent
      (kernel (S.g : (S.X₂ : SheafOfModules.{u} X.ringCatSheaf) ⟶ S.X₃)) :=
    Stacks.SheafOfModules.isCoherent_kernel
      (S.g : (S.X₂ : SheafOfModules.{u} X.ringCatSheaf) ⟶ S.X₃)
  have hKfp : (kernel S.g).IsFinitePresentation :=
    (Stacks.SheafOfModules.isCoherent_iff_isFinitePresentation X.ringCatSheaf
      (kernel (S.g : (S.X₂ : SheafOfModules.{u} X.ringCatSheaf) ⟶ S.X₃))).mp hKc
  have eK : S.X₁ ≅ kernel S.g := (hS.fIsKernel).conePointUniqueUpToIso (limit.isLimit _)
  have hX1fp : S.X₁.IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso eK.symm hKfp
  rw [← Scheme.Modules.isFiniteLocallyFree_iff]
  intro x
  let U : X.Opens := (X.affineCover.f (X.affineCover.idx x)).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  let x' : U.toScheme := ⟨x, X.affineCover.covers x⟩
  let R := Γ(X, U)
  let e : U.toScheme ≅ Spec R := hU.isoSpec
  let f : Spec R ⟶ X := e.inv ≫ U.ι
  let K'' : (Spec R).Modules := (Scheme.Modules.pullback f).obj S.X₁
  let Sf := S.map (Scheme.Modules.pullback f)
  have hSf : Sf.ShortExact := shortExact_pullback_of_isFiniteLocallyFree_target f S hS hG
  have hF'' : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} Sf.X₂ :=
    isFiniteLocallyFree_pullback f S.X₂ hF
  have hG'' : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} Sf.X₃ :=
    isFiniteLocallyFree_pullback f S.X₃ hG
  have hK''fp : K''.IsFinitePresentation :=
    @Stacks.StalkFiniteType.isFinitePresentation_pullback (Spec R) X f S.X₁ hX1fp
  have hK''qc : K''.IsQuasicoherent := by
    obtain ⟨q, _⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData K''
    exact q.isQuasicoherent
  have _ : IsIso K''.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent K''
  let N : ModuleCat.{u} R := (AlgebraicGeometry.modulesSpecToSheaf.obj K'').presheaf.obj (.op ⊤)
  have eNT : tilde N ≅ K'' := asIso K''.fromTildeΓ
  have hNfp : Module.FinitePresentation R N := (tilde_isFinitePresentation_iff N).mp
    ((SheafOfModules.isFinitePresentation (Spec R).ringCatSheaf).prop_of_iso eNT.symm hK''fp)
  have hFreeLocus : Module.freeLocus R N = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro z
    have _ : z.asIdeal.IsPrime := z.isPrime
    let _ : Algebra R (ToType ((Spec R).presheaf.stalk z)) :=
      StructureSheaf.stalkAlgebra R z
    have _ : IsLocalization.AtPrime (ToType ((Spec R).presheaf.stalk z)) z.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk R z
    have _ := modulesStalkFunctor_preservesZeroMorphisms (Spec R) z
    have hSz : (Sf.map (Stacks.ModuleSkyscraper.modulesStalkFunctor (Spec R) z)).ShortExact :=
      (shortExact_iff_modulesStalkFunctor_map_shortExact Sf).mp hSf z
    let _ : Module (ToType ((Spec R).presheaf.stalk z))
        (ToType (TopCat.Presheaf.stalk Sf.X₃.val.presheaf z)) :=
      Scheme.Modules.moduleStalk Sf.X₃ z
    have hGfree : Module.Free (ToType ((Spec R).presheaf.stalk z))
        (ToType (TopCat.Presheaf.stalk Sf.X₃.val.presheaf z)) :=
      (@Stacks.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree (Spec R) Sf.X₃ hG'' z).1
    have _ : Module.Free (ToType ((Spec R).presheaf.stalk z))
        ((Sf.map (Stacks.ModuleSkyscraper.modulesStalkFunctor (Spec R) z)).X₃) := hGfree
    have _ : Module.Projective (ToType ((Spec R).presheaf.stalk z))
        ((Sf.map (Stacks.ModuleSkyscraper.modulesStalkFunctor (Spec R) z)).X₃) :=
      Module.Projective.of_basis (Module.Free.chooseBasis _ _)
    have _ : Projective ((Sf.map (Stacks.ModuleSkyscraper.modulesStalkFunctor (Spec R) z)).X₃) :=
      inferInstance
    let splitZ := hSz.splittingOfProjective
    let _ : Module (ToType ((Spec R).presheaf.stalk z))
        (ToType (TopCat.Presheaf.stalk Sf.X₂.val.presheaf z)) :=
      Scheme.Modules.moduleStalk Sf.X₂ z
    let _ : Module (ToType ((Spec R).presheaf.stalk z))
        (ToType (TopCat.Presheaf.stalk K''.val.presheaf z)) :=
      Scheme.Modules.moduleStalk K'' z
    have hF_pair :=
      @Stacks.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree (Spec R) Sf.X₂ hF'' z
    have hFfree : Module.Free (ToType ((Spec R).presheaf.stalk z))
        (ToType (TopCat.Presheaf.stalk Sf.X₂.val.presheaf z)) := hF_pair.1
    have _ : Module.Free (ToType ((Spec R).presheaf.stalk z))
        ((Sf.map (Stacks.ModuleSkyscraper.modulesStalkFunctor (Spec R) z)).X₂) := hFfree
    have hFfin : Module.Finite (ToType ((Spec R).presheaf.stalk z))
        (ToType (TopCat.Presheaf.stalk Sf.X₂.val.presheaf z)) := hF_pair.2
    have _ : Module.Finite (ToType ((Spec R).presheaf.stalk z))
        ((Sf.map (Stacks.ModuleSkyscraper.modulesStalkFunctor (Spec R) z)).X₂) := hFfin
    have _ : Module.Projective (ToType ((Spec R).presheaf.stalk z))
        ((Sf.map (Stacks.ModuleSkyscraper.modulesStalkFunctor (Spec R) z)).X₂) :=
      Module.Projective.of_basis (Module.Free.chooseBasis _ _)
    have _ : Module.Projective (ToType ((Spec R).presheaf.stalk z))
        (ToType (TopCat.Presheaf.stalk K''.val.presheaf z)) :=
      Module.Projective.of_split
        ((Sf.map (Stacks.ModuleSkyscraper.modulesStalkFunctor (Spec R) z)).f.hom)
        splitZ.r.hom
        (congrArg ConcreteCategory.hom splitZ.f_r)
    have _ : Module.Flat (ToType ((Spec R).presheaf.stalk z))
        (ToType (TopCat.Presheaf.stalk K''.val.presheaf z)) := inferInstance
    have _ : Module.Finite (ToType ((Spec R).presheaf.stalk z))
        (ToType (TopCat.Presheaf.stalk K''.val.presheaf z)) :=
      Module.Finite.of_surjective splitZ.r.hom
        (Function.RightInverse.surjective (fun a => congrFun
          (congrArg DFunLike.coe (congrArg ConcreteCategory.hom splitZ.f_r)) a))
    have _ : IsLocalRing (ToType ((Spec R).presheaf.stalk z)) :=
      IsLocalization.AtPrime.isLocalRing (ToType ((Spec R).presheaf.stalk z)) z.asIdeal
    have _ : Module.Free (ToType ((Spec R).presheaf.stalk z))
        (ToType (TopCat.Presheaf.stalk K''.val.presheaf z)) :=
      Module.free_of_flat_of_isLocalRing
    let _ : Module (ToType ((Spec R).presheaf.stalk z))
        (ToType (TopCat.Presheaf.stalk (tilde N).val.presheaf z)) :=
      Scheme.Modules.moduleStalk (tilde N) z
    let eStalk : ToType (TopCat.Presheaf.stalk (tilde N).val.presheaf z) ≃ₗ[ToType ((Spec R).presheaf.stalk z)]
        ToType (TopCat.Presheaf.stalk K''.val.presheaf z) :=
      ((Stacks.ModuleSkyscraper.modulesStalkFunctor (Spec R) z).mapIso eNT).toLinearEquiv
    have hTildeFree : Module.Free (ToType ((Spec R).presheaf.stalk z))
        (ToType (TopCat.Presheaf.stalk (tilde N).val.presheaf z)) :=
      Module.Free.of_equiv eStalk.symm
    let _ : Module (ToType ((Spec R).presheaf.stalk z))
        (ToType ((tilde N).presheaf.stalk z)) :=
      Scheme.Modules.moduleStalk (tilde N) z
    have _ : Module.Free (ToType ((Spec R).presheaf.stalk z))
        (ToType ((tilde N).presheaf.stalk z)) := hTildeFree
    have _ : IsScalarTower R (ToType ((Spec R).presheaf.stalk z))
        (ToType ((tilde N).presheaf.stalk z)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let eBase : (ToType ((Spec R).presheaf.stalk z)) ⊗[R] N ≃ₗ[ToType ((Spec R).presheaf.stalk z)]
        ToType ((tilde N).presheaf.stalk z) :=
      ((isLocalizedModule_iff_isBaseChange z.asIdeal.primeCompl
        (ToType ((Spec R).presheaf.stalk z)) (tilde.toStalk N z).hom).mp
        inferInstance).equiv
    have hBaseFree : Module.Free (ToType ((Spec R).presheaf.stalk z))
        ((ToType ((Spec R).presheaf.stalk z)) ⊗[R] N) :=
      Module.Free.of_equiv eBase.symm
    exact (Module.mem_freeLocus_iff_tensor z (ToType ((Spec R).presheaf.stalk z))).mpr hBaseFree
  have hNproj : Module.Projective R N := (Module.freeLocus_eq_univ_iff).mp hFreeLocus
  have hNflat : Module.Flat R N := inferInstance
  have hNlocFree : Module.IsFiniteLocallyFree R N :=
    (Module.isFiniteLocallyFree_iff R N).mpr ⟨hNfp, hNflat⟩
  have hTN_sch : Scheme.Modules.IsFiniteLocallyFree
      (tilde (R := CommRingCat.of (ToType R)) (ModuleCat.of (ToType R) (ToType N))) :=
    (tilde_isFiniteLocallyFree_iff R N).mpr hNlocFree
  have hTN_locFree : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (tilde N) :=
    (Scheme.Modules.isFiniteLocallyFree_iff (tilde N)).mp hTN_sch
  have _ := hTN_locFree
  have hK''_locFree : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} K'' :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso eNT
  have hU_locFree : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback U.ι).obj S.X₁) := by
    have eU : (Scheme.Modules.pullback e.hom).obj K'' ≅ (Scheme.Modules.pullback U.ι).obj S.X₁ :=
      (Scheme.Modules.pullbackComp e.hom f).app S.X₁ ≪≫
        (Scheme.Modules.pullbackCongr (by simp [f])).app S.X₁
    have _ := isFiniteLocallyFree_pullback e.hom K'' hK''_locFree
    exact AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso eU
  obtain ⟨W, hx'W, I, hIfin, ⟨eW⟩⟩ := (Scheme.Modules.isFiniteLocallyFree_iff _).mpr hU_locFree x'
  let W₀ : X.Opens := U.ι ''ᵁ W
  have hxW₀ : x ∈ W₀ := ⟨x', hx'W, rfl⟩
  let isoW₀ : W.toScheme ≅ W₀.toScheme := U.ι.isoImage W
  have hfac : isoW₀.inv ≫ W.ι ≫ U.ι = W₀.ι := U.ι.isoImage_inv_ι W
  have eRes : S.X₁.restrict W₀.ι ≅ SheafOfModules.free (R := W₀.toScheme.ringCatSheaf) I :=
    (Scheme.Modules.restrictFunctorIsoPullback W₀.ι).app S.X₁ ≪≫
      (Scheme.Modules.pullbackCongr hfac.symm).app S.X₁ ≪≫
      (Scheme.Modules.pullbackComp isoW₀.inv (W.ι ≫ U.ι)).symm.app S.X₁ ≪≫
      (Scheme.Modules.pullback isoW₀.inv).mapIso
        ((Scheme.Modules.pullbackComp W.ι U.ι).symm.app S.X₁ ≪≫
          (Scheme.Modules.restrictFunctorIsoPullback W.ι).symm.app
            ((Scheme.Modules.pullback U.ι).obj S.X₁) ≪≫ eW) ≪≫
      RingedSpaceModuleAdjunction.modulePullbackObjFreeIso isoW₀.inv.toLRSHom.toShHom I
  exact ⟨W₀, hxW₀, I, hIfin, ⟨eRes⟩⟩

end KernelShortExact

end SimplyBranched.Deformation
