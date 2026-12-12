/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgTensorAdapters

/-!
# Generic scheme-level helper lemmas for formal algebra multiplication lifting

This module provides generic scheme-level compatibility and cancellation lemmas (over abstract
`X Y : Scheme.{u}`, independent of `constCurve`/`PowerSeries`/`TruncPoly`) used in
`SimplyBranched.Deformation.FormalAlgAlgebraLift`:

* `formalMulPresCompat_aux`: level-transition compatibility for pre-lifted multiplications.
* `formalMulPres_pullback_aux`: unwrapping `isoBiprodTensorTwist` in pullback of `formalMulPres`.
* `formalMulPres_comp_pres_left_step` and `formalMulPres_comp_pres_right_step`: level-`n`
  vanishing steps for cokernel descent of `formalMulPres`.
* `formalMul_pullback_aux`: epi cancellation showing `formalMul` pulls back to `μ_Y`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace SimplyBranched.Deformation

section GenericMulHelpers

set_option backward.isDefEq.respectTransparency false in
/-- Pullback tensor naturality for `schemeTensorMap f g`. -/
private theorem schemeTensorMap_pullback_naturality {X Y : Scheme.{u}} (q : Y ⟶ X)
    {M₁ M₂ N₁ N₂ : X.Modules} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    (Scheme.Modules.pullback q).map (schemeTensorMap f g) ≫
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q M₂ N₂).hom =
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q M₁ N₁).hom ≫
        schemeTensorMap ((Scheme.Modules.pullback q).map f) ((Scheme.Modules.pullback q).map g) :=
  (Stacks.RingedSpace.comparisonNatTrans q.toLRSHom.toShHom).naturality
    ((f, g) : (M₁, N₁) ⟶ (M₂, N₂))

set_option backward.isDefEq.respectTransparency false in
/-- Level-transition compatibility for pre-lifted presentation multiplications over an abstract
morphism `q : Y ⟶ X`. -/
theorem formalMulPresCompat_aux {X Y : Scheme.{u}} (q : Y ⟶ X)
    {F₁_X B_X M_X : X.Modules} {F₁_Y B_Y M_Y : Y.Modules}
    (eB : (Scheme.Modules.pullback q).obj B_X ≅ B_Y)
    (eF₁ : (Scheme.Modules.pullback q).obj F₁_X ≅ F₁_Y)
    (eM : (Scheme.Modules.pullback q).obj M_X ≅ M_Y)
    (iso_X : B_X ≅ schemeTensor F₁_X F₁_X) (iso_Y : B_Y ≅ schemeTensor F₁_Y F₁_Y)
    (p₁_X : F₁_X ⟶ M_X) (p₁_Y : F₁_Y ⟶ M_Y)
    (μ_X : schemeTensor M_X M_X ⟶ M_X) (μ_Y : schemeTensor M_Y M_Y ⟶ M_Y)
    (hp₁ : eF₁.inv ≫ (Scheme.Modules.pullback q).map p₁_X ≫ eM.hom = p₁_Y)
    (hμ : (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q M_X M_X).hom ≫
      schemeTensorMap eM.hom eM.hom ≫ μ_Y = (Scheme.Modules.pullback q).map μ_X ≫ eM.hom)
    (hiso : eB.inv ≫ (Scheme.Modules.pullback q).map iso_X.hom ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q F₁_X F₁_X).hom ≫
      schemeTensorMap eF₁.hom eF₁.hom = iso_Y.hom) :
    eB.inv ≫ (Scheme.Modules.pullback q).map
      (iso_X.hom ≫ schemeTensorMap p₁_X p₁_X ≫ μ_X) ≫ eM.hom =
      iso_Y.hom ≫ schemeTensorMap p₁_Y p₁_Y ≫ μ_Y := by
  have hp₁' : (Scheme.Modules.pullback q).map p₁_X ≫ eM.hom = eF₁.hom ≫ p₁_Y := by
    rw [← hp₁, Iso.hom_inv_id_assoc]
  have hiso' := congrArg (· ≫ schemeTensorMap p₁_Y p₁_Y ≫ μ_Y) hiso
  simp only [Category.assoc] at hiso'
  rw [Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [← hμ, ← Category.assoc ((Scheme.Modules.pullback q).map (schemeTensorMap p₁_X p₁_X)),
    schemeTensorMap_pullback_naturality q p₁_X p₁_X]
  simp only [Category.assoc]
  rw [← Category.assoc (schemeTensorMap ((Scheme.Modules.pullback q).map p₁_X) _),
    ← schemeTensorMap_comp, hp₁', schemeTensorMap_comp]
  simp only [Category.assoc]
  exact hiso'

set_option backward.isDefEq.respectTransparency false in
/-- Unwrapping the biproduct-to-tensor adapter iso in the pullback compatibility of
`formalMulPres`. -/
theorem formalMulPres_pullback_aux {X Y : Scheme.{u}} (q : Y ⟶ X)
    {F₁_X B_X M_X : X.Modules} {F₁_Y B_Y M_Y : Y.Modules}
    (eB : (Scheme.Modules.pullback q).obj B_X ≅ B_Y)
    (eF₁ : (Scheme.Modules.pullback q).obj F₁_X ≅ F₁_Y)
    (eM : (Scheme.Modules.pullback q).obj M_X ≅ M_Y)
    (iso_X : B_X ≅ schemeTensor F₁_X F₁_X) (iso_Y : B_Y ≅ schemeTensor F₁_Y F₁_Y)
    (μ_pres : schemeTensor F₁_X F₁_X ⟶ M_X)
    (p₁_Y : F₁_Y ⟶ M_Y) (μ_Y : schemeTensor M_Y M_Y ⟶ M_Y)
    (h_lifted : eB.inv ≫ (Scheme.Modules.pullback q).map (iso_X.hom ≫ μ_pres) ≫ eM.hom =
      iso_Y.hom ≫ schemeTensorMap p₁_Y p₁_Y ≫ μ_Y)
    (hiso : eB.inv ≫ (Scheme.Modules.pullback q).map iso_X.hom ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q F₁_X F₁_X).hom ≫
      schemeTensorMap eF₁.hom eF₁.hom = iso_Y.hom) :
    schemeTensorMap eF₁.inv eF₁.inv ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q F₁_X F₁_X).inv ≫
      (Scheme.Modules.pullback q).map μ_pres ≫ eM.hom =
      schemeTensorMap p₁_Y p₁_Y ≫ μ_Y := by
  have hlhs : iso_Y.hom ≫ schemeTensorMap eF₁.inv eF₁.inv ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q F₁_X F₁_X).inv =
      eB.inv ≫ (Scheme.Modules.pullback q).map iso_X.hom := by
    rw [← hiso]
    simp only [Category.assoc]
    rw [← Category.assoc (schemeTensorMap eF₁.hom eF₁.hom), ← schemeTensorMap_comp,
      Iso.hom_inv_id, schemeTensorMap_id, Category.id_comp, Iso.hom_inv_id,
      Category.comp_id]
  apply (Iso.cancel_iso_hom_left iso_Y _ _).mp
  have hlhs' := congrArg (· ≫ (Scheme.Modules.pullback q).map μ_pres ≫ eM.hom) hlhs
  simp only [Category.assoc] at hlhs'
  rw [Functor.map_comp, Category.assoc] at h_lifted
  exact hlhs'.trans h_lifted

set_option backward.isDefEq.respectTransparency false in
/-- Shared two-variable pullback vanishing helper for `formalMulPres_comp_pres_left_step` and
`formalMulPres_comp_pres_right_step`. -/
private theorem formalMulPres_comp_step_general {X Y : Scheme.{u}} (q : Y ⟶ X)
    {A_X B'_X F₁_X B_X M_X : X.Modules} {A_Y B'_Y F₁_Y B_Y M_Y : Y.Modules}
    (eB : (Scheme.Modules.pullback q).obj B_X ≅ B_Y)
    (eA : (Scheme.Modules.pullback q).obj A_X ≅ A_Y)
    (eB' : (Scheme.Modules.pullback q).obj B'_X ≅ B'_Y)
    (eF₁ : (Scheme.Modules.pullback q).obj F₁_X ≅ F₁_Y)
    (eM : (Scheme.Modules.pullback q).obj M_X ≅ M_Y)
    (iso_X : B_X ≅ schemeTensor A_X B'_X) (iso_Y : B_Y ≅ schemeTensor A_Y B'_Y)
    (f_X : A_X ⟶ F₁_X) (g_X : B'_X ⟶ F₁_X)
    (μ_pres : schemeTensor F₁_X F₁_X ⟶ M_X)
    (p₁_Y : F₁_Y ⟶ M_Y) (μ_Y : schemeTensor M_Y M_Y ⟶ M_Y)
    (f_Y : A_Y ⟶ M_Y) (g_Y : B'_Y ⟶ M_Y)
    (hiso : eB.inv ≫ (Scheme.Modules.pullback q).map iso_X.hom ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q A_X B'_X).hom ≫
      schemeTensorMap eA.hom eB'.hom = iso_Y.hom)
    (hf : eA.inv ≫ (Scheme.Modules.pullback q).map f_X ≫ eF₁.hom ≫ p₁_Y = f_Y)
    (hg : eB'.inv ≫ (Scheme.Modules.pullback q).map g_X ≫ eF₁.hom ≫ p₁_Y = g_Y)
    (hμ_pb : schemeTensorMap eF₁.inv eF₁.inv ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q F₁_X F₁_X).inv ≫
      (Scheme.Modules.pullback q).map μ_pres ≫ eM.hom =
      schemeTensorMap p₁_Y p₁_Y ≫ μ_Y)
    (hfg : schemeTensorMap f_Y g_Y = 0) :
    eB.inv ≫ (Scheme.Modules.pullback q).map
      (iso_X.hom ≫ schemeTensorMap f_X g_X ≫ μ_pres) ≫ eM.hom = 0 := by
  have hf' : (Scheme.Modules.pullback q).map f_X ≫ eF₁.hom ≫ p₁_Y = eA.hom ≫ f_Y := by
    rw [← hf, Iso.hom_inv_id_assoc]
  have hg' : (Scheme.Modules.pullback q).map g_X ≫ eF₁.hom ≫ p₁_Y = eB'.hom ≫ g_Y := by
    rw [← hg, Iso.hom_inv_id_assoc]
  have hm' : (Scheme.Modules.pullback q).map μ_pres ≫ eM.hom =
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q F₁_X F₁_X).hom ≫
        schemeTensorMap (eF₁.hom ≫ p₁_Y) (eF₁.hom ≫ p₁_Y) ≫ μ_Y := by
    rw [schemeTensorMap_comp, Category.assoc, ← hμ_pb,
      ← Category.assoc (schemeTensorMap eF₁.hom eF₁.hom), ← schemeTensorMap_comp,
      Iso.hom_inv_id, schemeTensorMap_id, Category.id_comp, Iso.hom_inv_id_assoc]
  have hiso' := congrArg (· ≫ schemeTensorMap f_Y g_Y ≫ μ_Y) hiso
  simp only [Category.assoc] at hiso'
  rw [Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [hm', ← Category.assoc ((Scheme.Modules.pullback q).map (schemeTensorMap f_X g_X)),
    schemeTensorMap_pullback_naturality q f_X g_X]
  simp only [Category.assoc]
  rw [← Category.assoc (schemeTensorMap ((Scheme.Modules.pullback q).map f_X) _),
    ← schemeTensorMap_comp, hf', hg', schemeTensorMap_comp]
  simp only [Category.assoc]
  rw [hiso', hfg, zero_comp, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Levelwise vanishing step for `formalMulPres_comp_pres_left` over an abstract `q : Y ⟶ X`. -/
theorem formalMulPres_comp_pres_left_step {X Y : Scheme.{u}} (q : Y ⟶ X)
    {F₂_X F₁_X B_X M_X : X.Modules} {F₂_Y F₁_Y B_Y M_Y : Y.Modules}
    (eB : (Scheme.Modules.pullback q).obj B_X ≅ B_Y)
    (eF₂ : (Scheme.Modules.pullback q).obj F₂_X ≅ F₂_Y)
    (eF₁ : (Scheme.Modules.pullback q).obj F₁_X ≅ F₁_Y)
    (eM : (Scheme.Modules.pullback q).obj M_X ≅ M_Y)
    (iso_X : B_X ≅ schemeTensor F₂_X F₁_X) (iso_Y : B_Y ≅ schemeTensor F₂_Y F₁_Y)
    (d_X : F₂_X ⟶ F₁_X) (d_Y : F₂_Y ⟶ F₁_Y)
    (μ_pres : schemeTensor F₁_X F₁_X ⟶ M_X)
    (p₁_Y : F₁_Y ⟶ M_Y) (μ_Y : schemeTensor M_Y M_Y ⟶ M_Y)
    (hiso : eB.inv ≫ (Scheme.Modules.pullback q).map iso_X.hom ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q F₂_X F₁_X).hom ≫
      schemeTensorMap eF₂.hom eF₁.hom = iso_Y.hom)
    (hd_pb : eF₂.inv ≫ (Scheme.Modules.pullback q).map d_X ≫ eF₁.hom = d_Y)
    (hμ_pb : schemeTensorMap eF₁.inv eF₁.inv ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q F₁_X F₁_X).inv ≫
      (Scheme.Modules.pullback q).map μ_pres ≫ eM.hom =
      schemeTensorMap p₁_Y p₁_Y ≫ μ_Y)
    (hdp_zero : d_Y ≫ p₁_Y = 0) :
    eB.inv ≫ (Scheme.Modules.pullback q).map
      (iso_X.hom ≫ schemeTensorMap d_X (𝟙 F₁_X) ≫ μ_pres) ≫ eM.hom = 0 := by
  have hf : eF₂.inv ≫ (Scheme.Modules.pullback q).map d_X ≫ eF₁.hom ≫ p₁_Y = 0 := by
    have h := congrArg (· ≫ p₁_Y) hd_pb
    simp only [Category.assoc] at h
    exact h.trans hdp_zero
  have hg : eF₁.inv ≫ (Scheme.Modules.pullback q).map (𝟙 F₁_X) ≫ eF₁.hom ≫ p₁_Y = p₁_Y := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]
  exact formalMulPres_comp_step_general q eB eF₂ eF₁ eF₁ eM iso_X iso_Y d_X (𝟙 F₁_X)
    μ_pres p₁_Y μ_Y 0 p₁_Y hiso hf hg hμ_pb (schemeTensorMap_zero_left p₁_Y)

set_option backward.isDefEq.respectTransparency false in
/-- Levelwise vanishing step for `formalMulPres_comp_pres_right` over an abstract `q : Y ⟶ X`. -/
theorem formalMulPres_comp_pres_right_step {X Y : Scheme.{u}} (q : Y ⟶ X)
    {F₂_X F₁_X B_X M_X : X.Modules} {F₂_Y F₁_Y B_Y M_Y : Y.Modules}
    (eB : (Scheme.Modules.pullback q).obj B_X ≅ B_Y)
    (eF₁ : (Scheme.Modules.pullback q).obj F₁_X ≅ F₁_Y)
    (eF₂ : (Scheme.Modules.pullback q).obj F₂_X ≅ F₂_Y)
    (eM : (Scheme.Modules.pullback q).obj M_X ≅ M_Y)
    (iso_X : B_X ≅ schemeTensor F₁_X F₂_X) (iso_Y : B_Y ≅ schemeTensor F₁_Y F₂_Y)
    (d_X : F₂_X ⟶ F₁_X) (d_Y : F₂_Y ⟶ F₁_Y)
    (μ_pres : schemeTensor F₁_X F₁_X ⟶ M_X)
    (p₁_Y : F₁_Y ⟶ M_Y) (μ_Y : schemeTensor M_Y M_Y ⟶ M_Y)
    (hiso : eB.inv ≫ (Scheme.Modules.pullback q).map iso_X.hom ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q F₁_X F₂_X).hom ≫
      schemeTensorMap eF₁.hom eF₂.hom = iso_Y.hom)
    (hd_pb : eF₂.inv ≫ (Scheme.Modules.pullback q).map d_X ≫ eF₁.hom = d_Y)
    (hμ_pb : schemeTensorMap eF₁.inv eF₁.inv ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q F₁_X F₁_X).inv ≫
      (Scheme.Modules.pullback q).map μ_pres ≫ eM.hom =
      schemeTensorMap p₁_Y p₁_Y ≫ μ_Y)
    (hdp_zero : d_Y ≫ p₁_Y = 0) :
    eB.inv ≫ (Scheme.Modules.pullback q).map
      (iso_X.hom ≫ schemeTensorMap (𝟙 F₁_X) d_X ≫ μ_pres) ≫ eM.hom = 0 := by
  have hf : eF₁.inv ≫ (Scheme.Modules.pullback q).map (𝟙 F₁_X) ≫ eF₁.hom ≫ p₁_Y = p₁_Y := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]
  have hg : eF₂.inv ≫ (Scheme.Modules.pullback q).map d_X ≫ eF₁.hom ≫ p₁_Y = 0 := by
    have h := congrArg (· ≫ p₁_Y) hd_pb
    simp only [Category.assoc] at h
    exact h.trans hdp_zero
  exact formalMulPres_comp_step_general q eB eF₁ eF₂ eF₁ eM iso_X iso_Y (𝟙 F₁_X) d_X
    μ_pres p₁_Y μ_Y p₁_Y 0 hiso hf hg hμ_pb (schemeTensorMap_zero_right p₁_Y)

set_option backward.isDefEq.respectTransparency false in
/-- Epi-descent pullback compatibility for a multiplication factored through a presentation quotient
over an abstract morphism `q : Y ⟶ X`. -/
theorem formalMul_pullback_aux {X Y : Scheme.{u}} (q : Y ⟶ X)
    {F₁_X C_X M_X : X.Modules} {F₁_Y M_Y : Y.Modules}
    (π_X : F₁_X ⟶ C_X) [Epi π_X] (Φ : C_X ≅ M_X)
    (μ_pres : schemeTensor F₁_X F₁_X ⟶ M_X) (μ_X : schemeTensor M_X M_X ⟶ M_X)
    (hfac : schemeTensorMap (π_X ≫ Φ.hom) (π_X ≫ Φ.hom) ≫ μ_X = μ_pres)
    (eF₁ : (Scheme.Modules.pullback q).obj F₁_X ≅ F₁_Y)
    (eC : (Scheme.Modules.pullback q).obj C_X ≅ M_Y)
    (eM : (Scheme.Modules.pullback q).obj M_X ≅ M_Y)
    (p₁_Y : F₁_Y ⟶ M_Y) (μ_Y : schemeTensor M_Y M_Y ⟶ M_Y)
    (hc : eF₁.inv ≫ (Scheme.Modules.pullback q).map π_X ≫ eC.hom = p₁_Y)
    (hcomp : eC.inv ≫ (Scheme.Modules.pullback q).map Φ.hom ≫ eM.hom = 𝟙 M_Y)
    (hμ_pb : schemeTensorMap eF₁.inv eF₁.inv ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q F₁_X F₁_X).inv ≫
      (Scheme.Modules.pullback q).map μ_pres ≫ eM.hom =
      schemeTensorMap p₁_Y p₁_Y ≫ μ_Y) :
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q M_X M_X).hom ≫
      schemeTensorMap eM.hom eM.hom ≫ μ_Y =
      (Scheme.Modules.pullback q).map μ_X ≫ eM.hom := by
  have _ : Epi (π_X ≫ Φ.hom) := epi_comp π_X Φ.hom
  have _ : Epi (schemeTensorMap (π_X ≫ Φ.hom) (π_X ≫ Φ.hom)) :=
    epi_schemeTensorMap (π_X ≫ Φ.hom) (π_X ≫ Φ.hom)
  have _ : Epi ((Scheme.Modules.pullback q).map (schemeTensorMap (π_X ≫ Φ.hom) (π_X ≫ Φ.hom))) :=
    Functor.map_epi (Scheme.Modules.pullback q) (schemeTensorMap (π_X ≫ Φ.hom) (π_X ≫ Φ.hom))
  apply (cancel_epi ((Scheme.Modules.pullback q).map
    (schemeTensorMap (π_X ≫ Φ.hom) (π_X ≫ Φ.hom)))).mp
  have hpb_πΦ : (Scheme.Modules.pullback q).map (π_X ≫ Φ.hom) ≫ eM.hom = eF₁.hom ≫ p₁_Y := by
    have hc' : (Scheme.Modules.pullback q).map π_X = eF₁.hom ≫ p₁_Y ≫ eC.inv := by
      rw [← hc, ← Category.assoc, Iso.hom_inv_id_assoc, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hcomp' : (Scheme.Modules.pullback q).map Φ.hom ≫ eM.hom = eC.hom := by
      have hs := congrArg (eC.hom ≫ ·) hcomp
      rw [Iso.hom_inv_id_assoc, Category.comp_id] at hs
      exact hs
    rw [Functor.map_comp, Category.assoc, hcomp', hc', Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hnat' := schemeTensorMap_pullback_naturality q (π_X ≫ Φ.hom) (π_X ≫ Φ.hom)
  have hμ_pb' : (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q F₁_X F₁_X).hom ≫
      schemeTensorMap eF₁.hom eF₁.hom ≫ schemeTensorMap p₁_Y p₁_Y ≫ μ_Y =
      (Scheme.Modules.pullback q).map μ_pres ≫ eM.hom := by
    rw [← hμ_pb, ← Category.assoc (schemeTensorMap eF₁.hom eF₁.hom), ← schemeTensorMap_comp,
      Iso.hom_inv_id, schemeTensorMap_id, Category.id_comp, Iso.hom_inv_id_assoc]
  calc (Scheme.Modules.pullback q).map (schemeTensorMap (π_X ≫ Φ.hom) (π_X ≫ Φ.hom)) ≫
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q M_X M_X).hom ≫
        schemeTensorMap eM.hom eM.hom ≫ μ_Y
      = ((Scheme.Modules.pullback q).map (schemeTensorMap (π_X ≫ Φ.hom) (π_X ≫ Φ.hom)) ≫
          (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q M_X M_X).hom) ≫
          schemeTensorMap eM.hom eM.hom ≫ μ_Y := by
          simp only [Category.assoc]
    _ = (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q F₁_X F₁_X).hom ≫
          (schemeTensorMap ((Scheme.Modules.pullback q).map (π_X ≫ Φ.hom))
            ((Scheme.Modules.pullback q).map (π_X ≫ Φ.hom)) ≫
          schemeTensorMap eM.hom eM.hom) ≫ μ_Y := by
          rw [hnat', Category.assoc, ← Category.assoc (schemeTensorMap _ _)]
    _ = (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q F₁_X F₁_X).hom ≫
          schemeTensorMap eF₁.hom eF₁.hom ≫ schemeTensorMap p₁_Y p₁_Y ≫ μ_Y := by
          rw [← schemeTensorMap_comp, hpb_πΦ, schemeTensorMap_comp, Category.assoc]
    _ = (Scheme.Modules.pullback q).map μ_pres ≫ eM.hom := hμ_pb'
    _ = (Scheme.Modules.pullback q).map
          (schemeTensorMap (π_X ≫ Φ.hom) (π_X ≫ Φ.hom) ≫ μ_X) ≫ eM.hom := by
          rw [hfac]
    _ = (Scheme.Modules.pullback q).map (schemeTensorMap (π_X ≫ Φ.hom) (π_X ≫ Φ.hom)) ≫
          (Scheme.Modules.pullback q).map μ_X ≫ eM.hom := by
          rw [Functor.map_comp, Category.assoc]

end GenericMulHelpers

end SimplyBranched.Deformation
