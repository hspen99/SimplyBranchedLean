/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgTensorAdapters
public import StacksFrontier.Topology.Sheaves.Functors.Module.PullbackComp

/-!
# Generic scheme-level helper lemmas for formal twist sections

This module provides generic scheme-level compatibility and cancellation lemmas (over abstract
`X Y : Scheme.{u}`, independent of `constCurve`/`PowerSeries`/`TruncPoly`) used in
`SimplyBranched.Deformation.FormalAlgTwistSections`:

* `pullback_toDoubleDualMod_compat` and `unitBiprodIso_pullback_naturality`.
* `sectionsEquivTop_comp`: compatibility of `sectionsEquivTop` with postcomposition.
* `formalModule_iota_pullback_aux`, `liftFormalBiprodHom_g_compat_aux`,
  `liftFormalBiprodHom_u_zero_step`, and `liftFormalBiprodHom_compat_aux`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

section GenericSchemeHelpers

set_option backward.isDefEq.respectTransparency false in
/-- Pullback compatibility of `toDoubleDualMod` across a pulled-back module isomorphism `e_proj`. -/
theorem pullback_toDoubleDualMod_compat {X Y : Scheme.{u}} (q : X ⟶ Y)
    (𝒜₁ : Y.Modules) (𝒜₀ : X.Modules) (rk : ℕ)
    (h𝒜₁ : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} 𝒜₁ rk)
    (e_proj : (Scheme.Modules.pullback q).obj 𝒜₁ ≅ 𝒜₀) :
    e_proj.inv ≫
      (Scheme.Modules.pullback q).map (toDoubleDualMod 𝒜₁) ≫
      pullbackDualHom q (dualMod 𝒜₁) ≫
      dualMapMod (dualMapMod e_proj.hom ≫ (pullbackDualIso q 𝒜₁ rk h𝒜₁).inv) =
      toDoubleDualMod 𝒜₀ := by
  rw [dualMapMod_comp,
    ← Category.assoc (pullbackDualHom q (dualMod 𝒜₁)),
    ← Category.assoc ((Scheme.Modules.pullback q).map (toDoubleDualMod 𝒜₁)),
    pullback_toDoubleDualMod q 𝒜₁ rk h𝒜₁,
    ← toDoubleDualMod_naturality e_proj.hom,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Generic scheme-level naturality of `unitBiprodIso` along a pullback isomorphism
`e : q^* M ≅ N`. -/
theorem unitBiprodIso_pullback_naturality {X Y : Scheme.{u}} (q : X ⟶ Y) (M : Y.Modules)
    (N : X.Modules) (e : (Scheme.Modules.pullback q).obj M ≅ N) :
    (pullbackBiprodIso q 1 M ≪≫ biproduct.mapIso (fun _ => e)).inv ≫
      (Scheme.Modules.pullback q).map (unitBiprodIso M).hom =
      (unitBiprodIso N).hom ≫ e.inv := by
  have _ : (Scheme.Modules.pullback q).Additive := pullback_additive q
  apply biproduct.hom_ext'
  intro j
  fin_cases j
  dsimp only [pullbackBiprodIso, unitBiprodIso]
  rw [← Category.assoc, Iso.trans_inv, biproduct.mapIso_inv, Functor.mapBiproduct_inv,
    biproduct.ι_map_assoc, biproduct.ι_desc, Category.assoc, ← CategoryTheory.Functor.map_comp,
    biproduct.ι_desc, CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc,
    biproduct.ι_desc, Category.id_comp]

/-- Compatibility of `sectionsEquivTop` with postcomposition. -/
theorem sectionsEquivTop_comp {X : Scheme.{u}} {M N : X.Modules}
    (f : SheafOfModules.unit X.ringCatSheaf ⟶ M) (φ : M ⟶ N) :
    sectionsEquivTop N (f ≫ φ) = (φ.val.app (op ⊤)).hom (sectionsEquivTop M f) := by
  dsimp only [sectionsEquivTop]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Abstract scheme-level pullback compatibility for dual-kernel inclusions. -/
theorem formalModule_iota_pullback_aux {X Y : Scheme.{u}} (q : X ⟶ Y)
    {B F Z_Y : Y.Modules} {𝒜 F' Z_X : X.Modules} (rk : ℕ)
    (hB : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} B rk)
    (h𝒜 : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} 𝒜 rk)
    (q₁ : F ⟶ B) (p₁ : F' ⟶ dualMod 𝒜)
    (e_B : (Scheme.Modules.pullback q).obj B ≅ dualMod 𝒜)
    (e_F : (Scheme.Modules.pullback q).obj F ≅ F')
    (pbDual_Y : Z_Y ≅ dualMod F) (pbDual_X : Z_X ≅ dualMod F')
    (isoG : (Scheme.Modules.pullback q).obj Z_Y ⟶ Z_X)
    (hp₁ : e_F.inv ≫ (Scheme.Modules.pullback q).map q₁ ≫ e_B.hom = p₁)
    (hpb : (Scheme.Modules.pullback q).map pbDual_Y.inv ≫ isoG =
      pullbackDualHom q F ≫ dualMapMod e_F.inv ≫ pbDual_X.inv) :
    (pullbackDualIso q B rk hB ≪≫ dualIsoMod e_B ≪≫ (toDoubleDualIso 𝒜 rk h𝒜).symm).inv ≫
      (Scheme.Modules.pullback q).map (dualMapMod q₁) ≫
      (Scheme.Modules.pullback q).map pbDual_Y.inv ≫ isoG =
      toDoubleDualMod 𝒜 ≫ dualMapMod p₁ ≫ pbDual_X.inv := by
  have hdd : (toDoubleDualIso 𝒜 rk h𝒜).hom = toDoubleDualMod 𝒜 := rfl
  have hde : (dualIsoMod e_B).inv = dualMapMod e_B.hom := rfl
  have hpbB : (pullbackDualIso q B rk hB).hom = pullbackDualHom q B := rfl
  have hdual_pb : (pullbackDualIso q B rk hB).inv ≫
      (Scheme.Modules.pullback q).map (dualMapMod q₁) ≫ pullbackDualHom q F =
      dualMapMod ((Scheme.Modules.pullback q).map q₁) := by
    rw [pullbackDualHom_naturality q q₁, ← hpbB, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hp1_eq : dualMapMod p₁ =
      dualMapMod e_B.hom ≫ dualMapMod ((Scheme.Modules.pullback q).map q₁) ≫
        dualMapMod e_F.inv := by
    rw [← hp₁, dualMapMod_comp, dualMapMod_comp, Category.assoc]
  rw [Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, hdd, hde]
  simp only [Category.assoc]
  rw [hpb]
  calc toDoubleDualMod 𝒜 ≫ dualMapMod e_B.hom ≫
        (pullbackDualIso q B rk hB).inv ≫ (Scheme.Modules.pullback q).map (dualMapMod q₁) ≫
        pullbackDualHom q F ≫ dualMapMod e_F.inv ≫ pbDual_X.inv
      = toDoubleDualMod 𝒜 ≫ dualMapMod e_B.hom ≫
          ((pullbackDualIso q B rk hB).inv ≫
            (Scheme.Modules.pullback q).map (dualMapMod q₁) ≫ pullbackDualHom q F) ≫
          dualMapMod e_F.inv ≫ pbDual_X.inv := by
          simp only [Category.assoc]
    _ = toDoubleDualMod 𝒜 ≫ (dualMapMod e_B.hom ≫
          dualMapMod ((Scheme.Modules.pullback q).map q₁) ≫ dualMapMod e_F.inv) ≫
          pbDual_X.inv := by
          rw [hdual_pb]
          simp only [Category.assoc]
    _ = toDoubleDualMod 𝒜 ≫ dualMapMod p₁ ≫ pbDual_X.inv := by
          rw [← hp1_eq]

set_option backward.isDefEq.respectTransparency false in
/-- Abstract scheme-level level-transition compatibility for dual-presentation lifts. -/
theorem liftFormalBiprodHom_g_compat_aux {X Y : Scheme.{u}} (q : X ⟶ Y)
    {F_Y F₁_Y 𝒜₁ Z_Y : Y.Modules} {F_X F₁_X 𝒜₀ Z_X : X.Modules} (rk : ℕ)
    (h𝒜₁ : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} 𝒜₁ rk)
    (e_F : (Scheme.Modules.pullback q).obj F_Y ≅ F_X)
    (e_F₁ : (Scheme.Modules.pullback q).obj F₁_Y ≅ F₁_X)
    (e_proj : (Scheme.Modules.pullback q).obj 𝒜₁ ≅ 𝒜₀)
    (f_Y : F_Y ⟶ 𝒜₁) (f_X : F_X ⟶ 𝒜₀)
    (p₁_Y : F₁_Y ⟶ dualMod 𝒜₁) (p₁_X : F₁_X ⟶ dualMod 𝒜₀)
    (pbDual_Y : Z_Y ≅ dualMod F₁_Y) (pbDual_X : Z_X ≅ dualMod F₁_X)
    (isoG : (Scheme.Modules.pullback q).obj Z_Y ⟶ Z_X)
    (hf : e_F.inv ≫ (Scheme.Modules.pullback q).map f_Y ≫ e_proj.hom = f_X)
    (hS : e_F₁.inv ≫ (Scheme.Modules.pullback q).map p₁_Y ≫
      (pullbackDualIso q 𝒜₁ rk h𝒜₁ ≪≫ dualIsoMod e_proj).hom = p₁_X)
    (hpb : (Scheme.Modules.pullback q).map pbDual_Y.inv ≫ isoG =
      pullbackDualHom q F₁_Y ≫ dualMapMod e_F₁.inv ≫ pbDual_X.inv) :
    e_F.inv ≫
      (Scheme.Modules.pullback q).map
        (f_Y ≫ toDoubleDualMod 𝒜₁ ≫ dualMapMod p₁_Y ≫ pbDual_Y.inv) ≫ isoG =
      f_X ≫ toDoubleDualMod 𝒜₀ ≫ dualMapMod p₁_X ≫ pbDual_X.inv := by
  have hinv : (pullbackDualIso q 𝒜₁ rk h𝒜₁ ≪≫ dualIsoMod e_proj).inv =
      dualMapMod e_proj.hom ≫ (pullbackDualIso q 𝒜₁ rk h𝒜₁).inv := by
    rw [Iso.trans_inv]
    rfl
  have hf_nat : e_F.inv ≫ (Scheme.Modules.pullback q).map f_Y = f_X ≫ e_proj.inv := by
    rw [← hf, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hS' : dualMapMod ((Scheme.Modules.pullback q).map p₁_Y) ≫ dualMapMod e_F₁.inv =
      dualMapMod (pullbackDualIso q 𝒜₁ rk h𝒜₁ ≪≫ dualIsoMod e_proj).inv ≫ dualMapMod p₁_X := by
    rw [← dualMapMod_comp, ← dualMapMod_comp]
    congr 1
    rw [← hS, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hDD : e_proj.inv ≫
      (Scheme.Modules.pullback q).map (toDoubleDualMod 𝒜₁) ≫
      pullbackDualHom q (dualMod 𝒜₁) ≫
      dualMapMod (pullbackDualIso q 𝒜₁ rk h𝒜₁ ≪≫ dualIsoMod e_proj).inv =
      toDoubleDualMod 𝒜₀ := by
    rw [hinv]
    exact pullback_toDoubleDualMod_compat q 𝒜₁ 𝒜₀ rk h𝒜₁ e_proj
  simp only [Functor.map_comp, Category.assoc]
  rw [hpb]
  calc e_F.inv ≫ (Scheme.Modules.pullback q).map f_Y ≫
        (Scheme.Modules.pullback q).map (toDoubleDualMod 𝒜₁) ≫
        (Scheme.Modules.pullback q).map (dualMapMod p₁_Y) ≫
        pullbackDualHom q F₁_Y ≫ dualMapMod e_F₁.inv ≫ pbDual_X.inv
      = f_X ≫ e_proj.inv ≫
          (Scheme.Modules.pullback q).map (toDoubleDualMod 𝒜₁) ≫
          pullbackDualHom q (dualMod 𝒜₁) ≫
          dualMapMod ((Scheme.Modules.pullback q).map p₁_Y) ≫
          dualMapMod e_F₁.inv ≫ pbDual_X.inv := by
        rw [← Category.assoc _ ((Scheme.Modules.pullback q).map f_Y) _, hf_nat]
        simp only [Category.assoc]
        rw [← Category.assoc ((Scheme.Modules.pullback q).map (dualMapMod p₁_Y)),
          pullbackDualHom_naturality q p₁_Y]
        simp only [Category.assoc]
    _ = f_X ≫ (e_proj.inv ≫
          (Scheme.Modules.pullback q).map (toDoubleDualMod 𝒜₁) ≫
          pullbackDualHom q (dualMod 𝒜₁) ≫
          dualMapMod (pullbackDualIso q 𝒜₁ rk h𝒜₁ ≪≫ dualIsoMod e_proj).inv) ≫
          dualMapMod p₁_X ≫ pbDual_X.inv := by
        rw [← Category.assoc (dualMapMod ((Scheme.Modules.pullback q).map p₁_Y)), hS']
        simp only [Category.assoc]
    _ = f_X ≫ toDoubleDualMod 𝒜₀ ≫ dualMapMod p₁_X ≫ pbDual_X.inv := by
        rw [hDD]

set_option backward.isDefEq.respectTransparency false in
/-- Abstract scheme-level vanishing step for `liftFormalBiprodHom_u_zero`. -/
theorem liftFormalBiprodHom_u_zero_step {X Y : Scheme.{u}} (q : X ⟶ Y)
    {F_Y F₁_Y F₂_Y Z_Y : Y.Modules} {F_X F₁_X F₂_X 𝒜_X Z_X : X.Modules}
    (e_F : (Scheme.Modules.pullback q).obj F_Y ≅ F_X)
    (e₁ : (Scheme.Modules.pullback q).obj F₁_Y ≅ F₁_X)
    (e₂ : (Scheme.Modules.pullback q).obj F₂_Y ≅ F₂_X)
    (u_inf : F_Y ⟶ dualMod F₁_Y) (pres : F₂_Y ⟶ F₁_Y)
    (d : F₂_X ⟶ F₁_X) (p₁ : F₁_X ⟶ dualMod 𝒜_X) (f_X : F_X ⟶ 𝒜_X)
    (pbDual₂_Y : Z_Y ≅ dualMod F₂_Y) (pbDual₂_X : Z_X ≅ dualMod F₂_X)
    (isoG : (Scheme.Modules.pullback q).obj Z_Y ⟶ Z_X)
    (hpb : (Scheme.Modules.pullback q).map pbDual₂_Y.inv ≫ isoG =
      pullbackDualHom q F₂_Y ≫ dualMapMod e₂.inv ≫ pbDual₂_X.inv)
    (hse : e₂.inv ≫ (Scheme.Modules.pullback q).map pres ≫ e₁.hom = d)
    (huc : e_F.inv ≫ (Scheme.Modules.pullback q).map u_inf ≫
      pullbackDualHom q F₁_Y ≫ dualMapMod e₁.inv =
      f_X ≫ toDoubleDualMod 𝒜_X ≫ dualMapMod p₁)
    (hdp : d ≫ p₁ = 0) :
    e_F.inv ≫
      (Scheme.Modules.pullback q).map ((u_inf ≫ dualMapMod pres) ≫ pbDual₂_Y.inv) ≫ isoG = 0 := by
  have hse' : d ≫ e₁.inv = e₂.inv ≫ (Scheme.Modules.pullback q).map pres := by
    rw [← hse, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hdual_se : dualMapMod ((Scheme.Modules.pullback q).map pres) ≫ dualMapMod e₂.inv =
      dualMapMod e₁.inv ≫ dualMapMod d := by
    rw [← dualMapMod_comp, ← hse', dualMapMod_comp]
  have hdp_dual : dualMapMod p₁ ≫ dualMapMod d = 0 := by
    rw [← dualMapMod_comp, hdp, dualMapMod_zero]
  simp only [Functor.map_comp, Category.assoc]
  rw [hpb]
  calc e_F.inv ≫ (Scheme.Modules.pullback q).map u_inf ≫
        (Scheme.Modules.pullback q).map (dualMapMod pres) ≫
        pullbackDualHom q F₂_Y ≫ dualMapMod e₂.inv ≫ pbDual₂_X.inv
      = (e_F.inv ≫ (Scheme.Modules.pullback q).map u_inf ≫
          pullbackDualHom q F₁_Y ≫ dualMapMod e₁.inv) ≫
          dualMapMod d ≫ pbDual₂_X.inv := by
        rw [← Category.assoc ((Scheme.Modules.pullback q).map (dualMapMod pres)),
          pullbackDualHom_naturality q pres, Category.assoc,
          ← Category.assoc (dualMapMod ((Scheme.Modules.pullback q).map pres)),
          hdual_se]
        simp only [Category.assoc]
    _ = (f_X ≫ toDoubleDualMod 𝒜_X ≫ dualMapMod p₁) ≫ dualMapMod d ≫ pbDual₂_X.inv := by
        rw [huc]
    _ = f_X ≫ toDoubleDualMod 𝒜_X ≫ (dualMapMod p₁ ≫ dualMapMod d) ≫ pbDual₂_X.inv := by
        simp only [Category.assoc]
    _ = 0 := by
        rw [hdp_dual, zero_comp, comp_zero, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Abstract scheme-level pullback compatibility for lifts into dual-kernel modules. -/
theorem liftFormalBiprodHom_compat_aux {X Y : Scheme.{u}} (q : X ⟶ Y)
    {F_Y M_Y F₁_Y Z_Y : Y.Modules} {F_X 𝒜_X F₁_X Z_X : X.Modules} (rk : ℕ)
    (h𝒜 : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} 𝒜_X rk)
    (e_n : (Scheme.Modules.pullback q).obj F_Y ≅ F_X)
    (e_M : (Scheme.Modules.pullback q).obj M_Y ≅ 𝒜_X)
    (pbDual_Y : Z_Y ≅ dualMod F₁_Y) (pbDual_X : Z_X ≅ dualMod F₁_X)
    (isoG : (Scheme.Modules.pullback q).obj Z_Y ⟶ Z_X)
    (iota : M_Y ⟶ dualMod F₁_Y) (p₁ : F₁_X ⟶ dualMod 𝒜_X)
    [Mono (dualMapMod p₁)]
    (f_inf : F_Y ⟶ M_Y) (v_inf : F_Y ⟶ Z_Y) (f_n : F_X ⟶ 𝒜_X)
    (hf_ι : f_inf ≫ iota = v_inf ≫ pbDual_Y.hom)
    (hiota : e_M.inv ≫ (Scheme.Modules.pullback q).map iota ≫
      (Scheme.Modules.pullback q).map pbDual_Y.inv ≫ isoG =
      toDoubleDualMod 𝒜_X ≫ dualMapMod p₁ ≫ pbDual_X.inv)
    (hv : e_n.inv ≫ (Scheme.Modules.pullback q).map v_inf ≫ isoG =
      f_n ≫ toDoubleDualMod 𝒜_X ≫ dualMapMod p₁ ≫ pbDual_X.inv) :
    e_n.inv ≫ (Scheme.Modules.pullback q).map f_inf ≫ e_M.hom = f_n := by
  apply (cancel_mono (toDoubleDualIso 𝒜_X rk h𝒜).hom).mp
  apply (cancel_mono (dualMapMod p₁)).mp
  apply (cancel_mono pbDual_X.inv).mp
  have hdd : (toDoubleDualIso 𝒜_X rk h𝒜).hom = toDoubleDualMod 𝒜_X := rfl
  rw [hdd]
  simp only [Category.assoc]
  calc e_n.inv ≫ (Scheme.Modules.pullback q).map f_inf ≫ e_M.hom ≫
        toDoubleDualMod 𝒜_X ≫ dualMapMod p₁ ≫ pbDual_X.inv
      = e_n.inv ≫ (Scheme.Modules.pullback q).map f_inf ≫
          (e_M.hom ≫ e_M.inv) ≫ (Scheme.Modules.pullback q).map iota ≫
          (Scheme.Modules.pullback q).map pbDual_Y.inv ≫ isoG := by
          simp only [Category.assoc]
          rw [← hiota]
    _ = e_n.inv ≫ (Scheme.Modules.pullback q).map (f_inf ≫ iota) ≫
          (Scheme.Modules.pullback q).map pbDual_Y.inv ≫ isoG := by
          simp only [Iso.hom_inv_id_assoc, Functor.map_comp, Category.assoc]
    _ = e_n.inv ≫ (Scheme.Modules.pullback q).map v_inf ≫ isoG := by
          rw [hf_ι]
          simp only [Functor.map_comp]
          rw [Category.assoc ((Scheme.Modules.pullback q).map v_inf),
            ← Category.assoc ((Scheme.Modules.pullback q).map pbDual_Y.hom),
            ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    _ = f_n ≫ toDoubleDualMod 𝒜_X ≫ dualMapMod p₁ ≫ pbDual_X.inv := hv

set_option backward.isDefEq.respectTransparency false in
/-- Combined evaluation of `sectionsEquivTop` on
`isoU.inv ≫ pullback.map ((sectionsEquivTop G).symm s) ≫ φ`. -/
theorem sectionsEquivTop_pullbackUnit_comp_iso {X Y : Scheme.{u}} (p : Y ⟶ X)
    (G : X.Modules) (H : Y.Modules) (φ : (Scheme.Modules.pullback p).obj G ⟶ H)
    (s : Γ(G, ⊤)) :
    sectionsEquivTop H
        ((RingedSpaceModuleAdjunction.modulePullbackObjUnitIso p.toLRSHom.toShHom).inv ≫
          (Scheme.Modules.pullback p).map ((sectionsEquivTop G).symm s) ≫ φ) =
      (φ.val.app (op ⊤)).hom
        (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackSectionsHom p G ⊤ ⊤
          (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top p ⊤) s) := by
  rw [← Category.assoc, sectionsEquivTop_comp, sectionsEquivTop_pullbackUnit_comp]
  exact congrArg (φ.val.app (op ⊤)).hom (congrArg _ (Equiv.apply_symm_apply _ _))

/-- Heterogeneous congruence for three-step `pullbackDualIso ≪≫ dualIsoMod ≪≫ f`. -/
theorem pullbackDualIso_trans3_congr {X Y : Scheme.{u}} {q₁ q₂ : X ⟶ Y} (hq : q₁ = q₂)
    (B : Y.Modules) (rk : ℕ) (hB : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} B rk)
    {𝒜 : X.Modules} (e₁ : (Scheme.Modules.pullback q₁).obj B ≅ dualMod 𝒜)
    (e₂ : (Scheme.Modules.pullback q₂).obj B ≅ dualMod 𝒜) (he : HEq e₁ e₂)
    (f : dualMod (dualMod 𝒜) ≅ 𝒜) :
    HEq (pullbackDualIso q₁ B rk hB ≪≫ dualIsoMod e₁ ≪≫ f)
        (pullbackDualIso q₂ B rk hB ≪≫ dualIsoMod e₂ ≪≫ f) := by
  subst hq; cases he; rfl

/-- Heterogeneous congruence for two-step `pullbackDualIso ≪≫ dualIsoMod`. -/
theorem pullbackDualIso_trans2_congr {X Y : Scheme.{u}} {q₁ q₂ : X ⟶ Y} (hq : q₁ = q₂)
    (𝒜₁ : Y.Modules) (𝒜₀ : X.Modules) (rk : ℕ)
    (h𝒜₁ : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} 𝒜₁ rk)
    (e₁ : (Scheme.Modules.pullback q₁).obj 𝒜₁ ≅ 𝒜₀)
    (e₂ : (Scheme.Modules.pullback q₂).obj 𝒜₁ ≅ 𝒜₀) (he : HEq e₁ e₂) :
    HEq (pullbackDualIso q₁ 𝒜₁ rk h𝒜₁ ≪≫ dualIsoMod e₁)
        (pullbackDualIso q₂ 𝒜₁ rk h𝒜₁ ≪≫ dualIsoMod e₂) := by
  subst hq; cases he; rfl

/-- Opaque-module wrapper around `formalModule_iota_pullback_aux` avoiding heavy `dualMod`
definitional unification. -/
theorem formalModule_iota_pullback_aux_opaque {X Y : Scheme.{u}} (q : X ⟶ Y)
    {B F M_Y Z_Y : Y.Modules} {𝒜 B' F' Z_X : X.Modules}
    (rk : ℕ) (hB : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} B rk)
    (h𝒜 : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} 𝒜 rk)
    (hM_Y : M_Y = dualMod B) (hB' : B' = dualMod 𝒜)
    (q₁ : F ⟶ B) (p₁ : F' ⟶ B')
    (iota : M_Y ⟶ dualMod F) (hiota : HEq iota (dualMapMod q₁))
    (dd : 𝒜 ⟶ dualMod B') (hdd : HEq dd (toDoubleDualMod 𝒜))
    (e_B : (Scheme.Modules.pullback q).obj B ≅ B')
    (e_F : (Scheme.Modules.pullback q).obj F ≅ F')
    (e_M : (Scheme.Modules.pullback q).obj M_Y ≅ 𝒜)
    (he_M : HEq e_M (pullbackDualIso q B rk hB ≪≫
      dualIsoMod (hB' ▸ e_B) ≪≫ (toDoubleDualIso 𝒜 rk h𝒜).symm))
    (pbDual_Y : Z_Y ≅ dualMod F) (pbDual_X : Z_X ≅ dualMod F')
    (isoG : (Scheme.Modules.pullback q).obj Z_Y ⟶ Z_X)
    (hp₁ : e_F.inv ≫ (Scheme.Modules.pullback q).map q₁ ≫ e_B.hom = p₁)
    (hpb : (Scheme.Modules.pullback q).map pbDual_Y.inv ≫ isoG =
      pullbackDualHom q F ≫ dualMapMod e_F.inv ≫ pbDual_X.inv) :
    e_M.inv ≫ (Scheme.Modules.pullback q).map iota ≫
      (Scheme.Modules.pullback q).map pbDual_Y.inv ≫ isoG =
    dd ≫ dualMapMod p₁ ≫ pbDual_X.inv := by
  subst hM_Y hB'
  cases hiota; cases hdd; cases he_M
  exact formalModule_iota_pullback_aux q rk hB h𝒜 q₁ p₁ e_B e_F pbDual_Y pbDual_X isoG hp₁ hpb

/-- Opaque-dual wrapper around `liftFormalBiprodHom_g_compat_aux`. -/
theorem liftFormalBiprodHom_g_compat_aux_opaque {X Y : Scheme.{u}} (q : X ⟶ Y)
    {F_Y F₁_Y 𝒜₁ ℬ₁ Z_Y : Y.Modules} {F_X F₁_X 𝒜₀ ℬ₀ Z_X : X.Modules}
    (rk : ℕ) (h𝒜₁ : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} 𝒜₁ rk)
    (hℬ₁ : ℬ₁ = dualMod 𝒜₁) (hℬ₀ : ℬ₀ = dualMod 𝒜₀)
    (dd₁ : 𝒜₁ ⟶ dualMod ℬ₁) (hdd₁ : HEq dd₁ (toDoubleDualMod 𝒜₁))
    (dd₀ : 𝒜₀ ⟶ dualMod ℬ₀) (hdd₀ : HEq dd₀ (toDoubleDualMod 𝒜₀))
    (e_F : (Scheme.Modules.pullback q).obj F_Y ≅ F_X)
    (e_F₁ : (Scheme.Modules.pullback q).obj F₁_Y ≅ F₁_X)
    (e_proj : (Scheme.Modules.pullback q).obj 𝒜₁ ≅ 𝒜₀)
    (e_dual : (Scheme.Modules.pullback q).obj ℬ₁ ≅ ℬ₀)
    (he_dual : HEq e_dual (pullbackDualIso q 𝒜₁ rk h𝒜₁ ≪≫ dualIsoMod e_proj))
    (f_Y : F_Y ⟶ 𝒜₁) (f_X : F_X ⟶ 𝒜₀)
    (p₁_Y : F₁_Y ⟶ ℬ₁) (p₁_X : F₁_X ⟶ ℬ₀)
    (pbDual_Y : Z_Y ≅ dualMod F₁_Y) (pbDual_X : Z_X ≅ dualMod F₁_X)
    (isoG : (Scheme.Modules.pullback q).obj Z_Y ⟶ Z_X)
    (hf : e_F.inv ≫ (Scheme.Modules.pullback q).map f_Y ≫ e_proj.hom = f_X)
    (hS : e_F₁.inv ≫ (Scheme.Modules.pullback q).map p₁_Y ≫ e_dual.hom = p₁_X)
    (hpb : (Scheme.Modules.pullback q).map pbDual_Y.inv ≫ isoG =
      pullbackDualHom q F₁_Y ≫ dualMapMod e_F₁.inv ≫ pbDual_X.inv) :
    e_F.inv ≫ (Scheme.Modules.pullback q).map
      (f_Y ≫ dd₁ ≫ dualMapMod p₁_Y ≫ pbDual_Y.inv) ≫ isoG =
    f_X ≫ dd₀ ≫ dualMapMod p₁_X ≫ pbDual_X.inv := by
  subst hℬ₁ hℬ₀
  cases hdd₁; cases hdd₀; cases he_dual
  exact liftFormalBiprodHom_g_compat_aux q rk h𝒜₁ e_F e_F₁ e_proj f_Y f_X p₁_Y p₁_X
    pbDual_Y pbDual_X isoG hf hS hpb

set_option backward.isDefEq.respectTransparency false in
/-- Opaque-dual wrapper around `liftFormalBiprodHom_compat_aux`. -/
theorem liftFormalBiprodHom_compat_aux_opaque {X Y : Scheme.{u}} (q : X ⟶ Y)
    {F_Y M_Y F₁_Y Z_Y : Y.Modules} {F_X 𝒜_X B' F₁_X Z_X : X.Modules} (rk : ℕ)
    (h𝒜 : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} 𝒜_X rk)
    (hB' : B' = dualMod 𝒜_X)
    (dd : 𝒜_X ⟶ dualMod B') (hdd : HEq dd (toDoubleDualMod 𝒜_X))
    (e_n : (Scheme.Modules.pullback q).obj F_Y ≅ F_X)
    (e_M : (Scheme.Modules.pullback q).obj M_Y ≅ 𝒜_X)
    (pbDual_Y : Z_Y ≅ dualMod F₁_Y) (pbDual_X : Z_X ≅ dualMod F₁_X)
    (isoG : (Scheme.Modules.pullback q).obj Z_Y ⟶ Z_X)
    (iota : M_Y ⟶ dualMod F₁_Y) (p₁ : F₁_X ⟶ B')
    [Mono (dualMapMod p₁)]
    (f_inf : F_Y ⟶ M_Y) (v_inf : F_Y ⟶ Z_Y) (f_n : F_X ⟶ 𝒜_X)
    (hf_ι : f_inf ≫ iota = v_inf ≫ pbDual_Y.hom)
    (hiota : e_M.inv ≫ (Scheme.Modules.pullback q).map iota ≫
      (Scheme.Modules.pullback q).map pbDual_Y.inv ≫ isoG =
      dd ≫ dualMapMod p₁ ≫ pbDual_X.inv)
    (hv : e_n.inv ≫ (Scheme.Modules.pullback q).map v_inf ≫ isoG =
      f_n ≫ dd ≫ dualMapMod p₁ ≫ pbDual_X.inv) :
    e_n.inv ≫ (Scheme.Modules.pullback q).map f_inf ≫ e_M.hom = f_n := by
  subst hB'
  cases hdd
  exact liftFormalBiprodHom_compat_aux q rk h𝒜 e_n e_M pbDual_Y pbDual_X isoG
    iota p₁ f_inf v_inf f_n hf_ι hiota hv

/-- Compatibility step for `formalBiprodHom_ext`. -/
theorem formalBiprodHom_ext_step {X Y : Scheme.{u}} (q : X ⟶ Y)
    {F_Y M_Y F₁_Y Z_Y : Y.Modules} {F_X 𝒜_X F₁_X B' Z_X : X.Modules}
    (e_n : (Scheme.Modules.pullback q).obj F_Y ≅ F_X)
    (e_M : (Scheme.Modules.pullback q).obj M_Y ≅ 𝒜_X)
    (pbDual_Y : Z_Y ≅ dualMod F₁_Y) (pbDual_X : Z_X ≅ dualMod F₁_X)
    (isoG : (Scheme.Modules.pullback q).obj Z_Y ⟶ Z_X)
    (iota : M_Y ⟶ dualMod F₁_Y) (dd : 𝒜_X ⟶ dualMod B') (p₁ : F₁_X ⟶ B')
    (g₁ g₂ : F_Y ⟶ M_Y)
    (hiota : e_M.inv ≫ (Scheme.Modules.pullback q).map iota ≫
      (Scheme.Modules.pullback q).map pbDual_Y.inv ≫ isoG =
      dd ≫ dualMapMod p₁ ≫ pbDual_X.inv)
    (hn : e_n.inv ≫ (Scheme.Modules.pullback q).map g₁ ≫ e_M.hom =
      e_n.inv ≫ (Scheme.Modules.pullback q).map g₂ ≫ e_M.hom) :
    e_n.inv ≫ (Scheme.Modules.pullback q).map ((g₁ ≫ iota) ≫ pbDual_Y.inv) ≫ isoG =
    e_n.inv ≫ (Scheme.Modules.pullback q).map ((g₂ ≫ iota) ≫ pbDual_Y.inv) ≫ isoG := by
  have hstep : ∀ g : F_Y ⟶ M_Y,
      e_n.inv ≫ (Scheme.Modules.pullback q).map ((g ≫ iota) ≫ pbDual_Y.inv) ≫ isoG =
      (e_n.inv ≫ (Scheme.Modules.pullback q).map g ≫ e_M.hom) ≫
        (dd ≫ dualMapMod p₁ ≫ pbDual_X.inv) := by
    intro g
    simp only [Functor.map_comp, Category.assoc]
    calc e_n.inv ≫ (Scheme.Modules.pullback q).map g ≫ (Scheme.Modules.pullback q).map iota ≫
          (Scheme.Modules.pullback q).map pbDual_Y.inv ≫ isoG
        = (e_n.inv ≫ (Scheme.Modules.pullback q).map g ≫ e_M.hom) ≫
            (e_M.inv ≫ (Scheme.Modules.pullback q).map iota ≫
              (Scheme.Modules.pullback q).map pbDual_Y.inv ≫ isoG) := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := by rw [hiota]; simp only [Category.assoc]
  rw [hstep g₁, hstep g₂, hn]

end GenericSchemeHelpers

end SimplyBranched.Deformation
