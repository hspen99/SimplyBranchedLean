/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgQuotient
public import SimplyBranched.Deformation.FormalAlgRelativeSpec
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalSheafTensor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafWorldBridge

/-!
# Tensor structure helpers for `FormalAlgAlgebraSheaf`

This helper module provides basic section-level formulas and pullback compatibilities for
`schemeTensor`, `tensorAssocHom`, `swapTensor`, and `unitTensorLeftInv` used in
`SimplyBranched.Deformation.FormalAlgAlgebraSheaf`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.SheafOfModules.TensorStalkRingedSpace Stacks.AlgebraicGeometry.ModuleLimits
open scoped TensorProduct

universe u

namespace SimplyBranched.Deformation

section TensorStructHelpers

section TensorAssoc

variable {X : Scheme.{u}}

attribute [local instance] Stacks.TensorSheafWorld.monoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- Canonical associativity morphism `(F ⊗ G) ⊗ H ⟶ F ⊗ (G ⊗ H)` for `schemeTensor`. -/
def tensorAssocHom (F G H : X.Modules) :
    schemeTensor (schemeTensor F G) H ⟶ schemeTensor F (schemeTensor G H) :=
  (CategoryTheory.MonoidalCategoryStruct.associator (C := SheafOfModules.{u}
    (CategoryTheory.Sheaf.toRingCat (Opens.grothendieckTopology X) X.sheaf)) F G H).hom

/-- Evaluation of `tensorAssocHom` on iterated local pure tensors. -/
theorem tensorAssocHom_tmul (F G H : X.Modules) (U : X.Opensᵒᵖ)
    (x : F.val.obj U) (y : G.val.obj U) (z : H.val.obj U) :
    ((tensorAssocHom F G H).val.app U).hom
        (toTensorSheafSection X.toRingedSpace (schemeTensor F G) H U
          (toTensorSheafSection X.toRingedSpace F G U (x ⊗ₜ[X.presheaf.obj U] y) ⊗ₜ z)) =
      toTensorSheafSection X.toRingedSpace F (schemeTensor G H) U
        (x ⊗ₜ[X.presheaf.obj U]
          toTensorSheafSection X.toRingedSpace G H U (y ⊗ₜ z)) := by
  have h := Stacks.TensorSheafWorld.associator_hom_val_app_tensorSheafUnit X.sheaf
    (CategoryTheory.Sheaf.toRingCat (Opens.grothendieckTopology X) X.sheaf).property F G H U x y z
  exact h

end TensorAssoc

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of `schemeTensorMap` on a local pure tensor. -/
theorem schemeTensorMap_tmul {X : Scheme.{u}} {F₁ F₂ G₁ G₂ : X.Modules}
    (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) (U : X.Opensᵒᵖ) (x : F₁.val.obj U) (y : G₁.val.obj U) :
    ((schemeTensorMap f g).val.app U).hom
        (toTensorSheafSection X.toRingedSpace F₁ G₁ U (x ⊗ₜ[X.presheaf.obj U] y)) =
      toTensorSheafSection X.toRingedSpace F₂ G₂ U
        ((f.val.app U).hom x ⊗ₜ[X.presheaf.obj U] (g.val.app U).hom y) :=
  Stacks.RingedSpace.tensorSheaf_map_unit_tmul X.toRingedSpace f g U x y

/-- Factor `schemeTensorMap (f₁ ≫ f₂) g = schemeTensorMap f₁ g ≫ schemeTensorMap f₂ (𝟙 _)`. -/
theorem schemeTensorMap_comp_id_right {X : Scheme.{u}} {A₁ A₂ A₃ B₁ B₂ : X.Modules}
    (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ A₃) (g : B₁ ⟶ B₂) :
    schemeTensorMap (f₁ ≫ f₂) g =
      schemeTensorMap f₁ g ≫ schemeTensorMap f₂ (𝟙 B₂) := by
  rw [← schemeTensorMap_comp, Category.comp_id]

/-- Three-fold left splitting of `schemeTensorMap` across `(f₁ ≫ f₂ ≫ f₃)` with middle map `e`. -/
theorem schemeTensorMap_split3_left {X : Scheme.{u}} {A₁ A₂ A₃ A₄ B₁ B₂ : X.Modules}
    (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ A₃) (f₃ : A₃ ⟶ A₄) (e : B₁ ⟶ B₂) :
    schemeTensorMap (f₁ ≫ f₂ ≫ f₃) e =
      schemeTensorMap f₁ (𝟙 B₁) ≫ schemeTensorMap f₂ e ≫ schemeTensorMap f₃ (𝟙 B₂) := by
  rw [← schemeTensorMap_comp, ← schemeTensorMap_comp, Category.id_comp, Category.comp_id]

/-- Three-fold right splitting of `schemeTensorMap` across `(f₁ ≫ f₂ ≫ f₃)` with middle map `e`. -/
theorem schemeTensorMap_split3_right {X : Scheme.{u}} {A₁ A₂ B₁ B₂ B₃ B₄ : X.Modules}
    (e : A₁ ⟶ A₂) (f₁ : B₁ ⟶ B₂) (f₂ : B₂ ⟶ B₃) (f₃ : B₃ ⟶ B₄) :
    schemeTensorMap e (f₁ ≫ f₂ ≫ f₃) =
      schemeTensorMap (𝟙 A₁) f₁ ≫ schemeTensorMap e f₂ ≫ schemeTensorMap (𝟙 A₂) f₃ := by
  rw [← schemeTensorMap_comp, ← schemeTensorMap_comp, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Generic naturality of `pullbackTensorIso` under `schemeTensorMap`. -/
theorem pullbackTensorIso_naturality_both {X Y : Scheme.{u}} (g : X ⟶ Y)
    {A₁ A₂ B₁ B₂ : Y.Modules} (u : A₁ ⟶ A₂) (v : B₁ ⟶ B₂) :
    (Scheme.Modules.pullback g).map (schemeTensorMap u v) ≫ (pullbackTensorIso g A₂ B₂).hom =
      (pullbackTensorIso g A₁ B₁).hom ≫
        schemeTensorMap ((Scheme.Modules.pullback g).map u) ((Scheme.Modules.pullback g).map v) :=
  (Stacks.RingedSpace.comparisonNatTrans g.toLRSHom.toShHom).naturality
    ((u, v) : (A₁, B₁) ⟶ (A₂, B₂))

set_option backward.isDefEq.respectTransparency false in
/-- Action of `(pullbackTensorIso g A B).hom` on a pullback-unit image of a pure tensor. -/
theorem pullbackTensorIso_pullbackUnit_tmul {X Y : Scheme.{u}} (g : X ⟶ Y)
    (A B : Y.Modules) (U : Y.Opensᵒᵖ) (x : A.val.obj U) (y : B.val.obj U) :
    ((pullbackTensorIso g A B).hom.val.app (op (g ⁻¹ᵁ U.unop))).hom
        (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom (schemeTensor A B) U
          (toTensorSheafSection Y.toRingedSpace A B U (x ⊗ₜ[Y.presheaf.obj U] y))) =
      toTensorSheafSection X.toRingedSpace ((Scheme.Modules.pullback g).obj A)
        ((Scheme.Modules.pullback g).obj B) (op (g ⁻¹ᵁ U.unop))
        (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom A U x ⊗ₜ
          Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom B U y) :=
  (Stacks.RingedSpace.homEquiv_val_app g.toLRSHom.toShHom (schemeTensor A B) _
      (pullbackTensorIso g A B).hom U _).symm.trans
    (Stacks.RingedSpace.comparison_homEquiv_unit_tmul g.toLRSHom.toShHom A B U x y)

set_option backward.isDefEq.respectTransparency false in
/-- Adjunction `homEquiv` evaluation of `(pullbackTensorIso g A B).hom` on a local pure tensor. -/
theorem pullbackTensorIso_homEquiv_tmul {X Y : Scheme.{u}} (g : X ⟶ Y)
    (A B : Y.Modules) (U : Y.Opensᵒᵖ) (x : A.val.obj U) (y : B.val.obj U) :
    (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv (schemeTensor A B)
        (schemeTensor ((Scheme.Modules.pullback g).obj A) ((Scheme.Modules.pullback g).obj B))
        (pullbackTensorIso g A B).hom).val.app U).hom
        (toTensorSheafSection Y.toRingedSpace A B U (x ⊗ₜ[Y.presheaf.obj U] y)) =
      toTensorSheafSection X.toRingedSpace ((Scheme.Modules.pullback g).obj A)
        ((Scheme.Modules.pullback g).obj B) (op (g ⁻¹ᵁ U.unop))
        (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom A U x ⊗ₜ
          Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom B U y) :=
  Stacks.RingedSpace.comparison_homEquiv_unit_tmul g.toLRSHom.toShHom A B U x y

set_option backward.isDefEq.respectTransparency false in
/-- Canonical symmetry morphism `schemeTensor F G ⟶ schemeTensor G F`. -/
def swapTensor {X : Scheme.{u}} (F G : X.Modules) :
    schemeTensor F G ⟶ schemeTensor G F :=
  PresheafOfModules.tensorSheafDesc (Osharp := X.sheaf)
    (PresheafOfModules.tensorMk (O := X.sheaf.obj)
      (fun U x y => y ⊗ₜ[(X.sheaf.obj ⋙ forget₂ CommRingCat RingCat).obj U] x)
      (fun _ _ _ _ => TensorProduct.tmul_add _ _ _)
      (fun _ (r : (X.sheaf.obj ⋙ forget₂ CommRingCat RingCat).obj _) x y =>
        TensorProduct.tmul_smul r y x)
      (fun _ _ _ _ => TensorProduct.add_tmul _ _ _)
      (fun _ (r : (X.sheaf.obj ⋙ forget₂ CommRingCat RingCat).obj _) x y =>
        (TensorProduct.smul_tmul' r y x).symm)
      (fun {_ _} _ _ _ => rfl) ≫
      PresheafOfModules.tensorSheafUnit (Osharp := X.sheaf) G F)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of `swapTensor` on a local pure tensor. -/
theorem swapTensor_tmul {X : Scheme.{u}} (F G : X.Modules) (U : X.Opensᵒᵖ)
    (x : F.val.obj U) (y : G.val.obj U) :
    ((swapTensor F G).val.app U).hom
        (toTensorSheafSection X.toRingedSpace F G U (x ⊗ₜ[X.presheaf.obj U] y)) =
      toTensorSheafSection X.toRingedSpace G F U (y ⊗ₜ[X.presheaf.obj U] x) := by
  dsimp only [swapTensor]
  refine (PresheafOfModules.tensorSheafDesc_unit (Osharp := X.sheaf) _ U x y).trans ?_
  change ((PresheafOfModules.tensorSheafUnit (Osharp := X.sheaf) G F).app U).hom
      (PresheafOfModules.Hom.app
        (PresheafOfModules.tensorMk (O := X.sheaf.obj) _ _ _ _ _ _) U
          (x ⊗ₜ[(X.sheaf.obj ⋙ forget₂ CommRingCat RingCat).obj U] y)) = _
  rw [PresheafOfModules.tensorMk_tmul]
  rfl

section UnitTensorLeftInv

attribute [local instance] Stacks.TensorSheafWorld.monoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- Canonical map `F ⟶ schemeTensor (unitObj X) F` sending `m ↦ 1 ⊗ₜ m`. -/
def unitTensorLeftInv {X : Scheme.{u}} (F : X.Modules) :
    F ⟶ schemeTensor (unitObj X) F :=
  (CategoryTheory.MonoidalCategoryStruct.leftUnitor (C := SheafOfModules.{u}
    (CategoryTheory.Sheaf.toRingCat (Opens.grothendieckTopology X) X.sheaf)) F).inv

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of `unitTensorLeftInv` on a section `m`. -/
theorem unitTensorLeftInv_apply {X : Scheme.{u}} (F : X.Modules) (U : X.Opensᵒᵖ) (m : F.val.obj U) :
    ((unitTensorLeftInv F).val.app U).hom m =
      toTensorSheafSection X.toRingedSpace (unitObj X) F U
        ((1 : X.presheaf.obj U) ⊗ₜ[X.presheaf.obj U] m) := by
  let e := CategoryTheory.MonoidalCategoryStruct.leftUnitor (C := SheafOfModules.{u}
    (CategoryTheory.Sheaf.toRingCat (Opens.grothendieckTopology X) X.sheaf)) F
  have hhom : (e.hom.val.app U).hom (toTensorSheafSection X.toRingedSpace (unitObj X) F U
      ((1 : X.presheaf.obj U) ⊗ₜ[X.presheaf.obj U] m)) = m := by
    have h := Stacks.TensorSheafWorld.leftUnitor_hom_val_app_tensorSheafUnit X.sheaf
      (CategoryTheory.Sheaf.toRingCat (Opens.grothendieckTopology X) X.sheaf).property F U
      (1 : (CategoryTheory.Sheaf.toRingCat (Opens.grothendieckTopology X) X.sheaf).obj.obj U) m
    exact h.trans (one_smul _ m)
  have hinv : (e.inv.val.app U).hom ((e.hom.val.app U).hom
      (toTensorSheafSection X.toRingedSpace (unitObj X) F U
        ((1 : X.presheaf.obj U) ⊗ₜ[X.presheaf.obj U] m))) =
      toTensorSheafSection X.toRingedSpace (unitObj X) F U
        ((1 : X.presheaf.obj U) ⊗ₜ[X.presheaf.obj U] m) :=
    congrArg (fun f : schemeTensor (unitObj X) F ⟶ schemeTensor (unitObj X) F =>
      (f.val.app U).hom (toTensorSheafSection X.toRingedSpace (unitObj X) F U
        ((1 : X.presheaf.obj U) ⊗ₜ[X.presheaf.obj U] m))) e.hom_inv_id
  exact (congrArg (e.inv.val.app U).hom hhom.symm).trans hinv

end UnitTensorLeftInv

set_option backward.isDefEq.respectTransparency false in
/-- Pullback compatibility of `swapTensor`. -/
theorem swapTensor_pullback {X Y : Scheme.{u}} (g : X ⟶ Y) (A B : Y.Modules) :
    (Scheme.Modules.pullback g).map (swapTensor A B) ≫ (pullbackTensorIso g B A).hom =
      (pullbackTensorIso g A B).hom ≫
        swapTensor ((Scheme.Modules.pullback g).obj A) ((Scheme.Modules.pullback g).obj B) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  apply (adj.homEquiv (schemeTensor A B) _).injective
  refine PresheafOfModules.tensorSheaf_hom_ext (Osharp := Y.sheaf) (F := A) (G := B)
    (Q := (Scheme.Modules.pushforward g).obj
      (schemeTensor ((Scheme.Modules.pullback g).obj B) ((Scheme.Modules.pullback g).obj A)))
    fun U x y => ?_
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  change (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv (schemeTensor B A) _
        (pullbackTensorIso g B A).hom).val.app U).hom
      (((swapTensor A B).val.app U).hom
        (toTensorSheafSection Y.toRingedSpace A B U (x ⊗ₜ[Y.presheaf.obj U] y))) =
    ((swapTensor _ _).val.app (op (g ⁻¹ᵁ U.unop))).hom
      ((((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv (schemeTensor A B) _
          (pullbackTensorIso g A B).hom).val.app U).hom
        (toTensorSheafSection Y.toRingedSpace A B U (x ⊗ₜ[Y.presheaf.obj U] y)))
  have hL : (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv (schemeTensor B A) _
      (pullbackTensorIso g B A).hom).val.app U).hom
      (((swapTensor A B).val.app U).hom
        (toTensorSheafSection Y.toRingedSpace A B U (x ⊗ₜ[Y.presheaf.obj U] y))) =
      toTensorSheafSection X.toRingedSpace ((Scheme.Modules.pullback g).obj B)
        ((Scheme.Modules.pullback g).obj A) (op (g ⁻¹ᵁ U.unop))
        (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom B U y ⊗ₜ
          Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom A U x) :=
    (congrArg _ (swapTensor_tmul A B U x y)).trans
      (pullbackTensorIso_homEquiv_tmul g B A U y x)
  have hR : ((swapTensor _ _).val.app (op (g ⁻¹ᵁ U.unop))).hom
      ((((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv (schemeTensor A B) _
          (pullbackTensorIso g A B).hom).val.app U).hom
        (toTensorSheafSection Y.toRingedSpace A B U (x ⊗ₜ[Y.presheaf.obj U] y))) =
      toTensorSheafSection X.toRingedSpace ((Scheme.Modules.pullback g).obj B)
        ((Scheme.Modules.pullback g).obj A) (op (g ⁻¹ᵁ U.unop))
        (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom B U y ⊗ₜ
          Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom A U x) :=
    (congrArg _ (pullbackTensorIso_homEquiv_tmul g A B U x y)).trans
      (swapTensor_tmul _ _ _ _ _)
  exact hL.trans hR.symm

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `tensorAssocHom` under `schemeTensorMap`. -/
theorem tensorAssocHom_natural {X : Scheme.{u}} {A A' B B' C C' : X.Modules}
    (u : A ⟶ A') (v : B ⟶ B') (w : C ⟶ C') :
    tensorAssocHom A B C ≫ schemeTensorMap u (schemeTensorMap v w) =
      schemeTensorMap (schemeTensorMap u v) w ≫ tensorAssocHom A' B' C' := by
  refine PresheafOfModules.tensorSheaf_hom_ext₂ (Osharp := X.sheaf)
    (F := A) (G := B) (H := C) (Q := schemeTensor A' (schemeTensor B' C')) fun U a b c => ?_
  change ((schemeTensorMap u (schemeTensorMap v w)).val.app U).hom
      (((tensorAssocHom A B C).val.app U).hom
        (toTensorSheafSection X.toRingedSpace (schemeTensor A B) C U
          (toTensorSheafSection X.toRingedSpace A B U (a ⊗ₜ[X.presheaf.obj U] b) ⊗ₜ c))) =
    ((tensorAssocHom A' B' C').val.app U).hom
      (((schemeTensorMap (schemeTensorMap u v) w).val.app U).hom
        (toTensorSheafSection X.toRingedSpace (schemeTensor A B) C U
          (toTensorSheafSection X.toRingedSpace A B U (a ⊗ₜ[X.presheaf.obj U] b) ⊗ₜ c)))
  rw [tensorAssocHom_tmul, schemeTensorMap_tmul, schemeTensorMap_tmul,
    schemeTensorMap_tmul, schemeTensorMap_tmul, tensorAssocHom_tmul]

set_option backward.isDefEq.respectTransparency false in
private lemma tensorAssocHom_pullback_lhs {X Y : Scheme.{u}} (g : X ⟶ Y) (A B C : Y.Modules)
    (U : Y.Opensᵒᵖ) (x : A.val.obj U) (y : B.val.obj U) (z : C.val.obj U) :
    (((tensorAssocHom A B C ≫
        (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
          (pullbackTensorIso g A (schemeTensor B C)).hom ≫
        (Scheme.Modules.pushforward g).map
          (schemeTensorMap (𝟙 ((Scheme.Modules.pullback g).obj A))
            (pullbackTensorIso g B C).hom)).val.app U).hom)
      (toTensorSheafSection Y.toRingedSpace (schemeTensor A B) C U
        (toTensorSheafSection Y.toRingedSpace A B U (x ⊗ₜ[Y.presheaf.obj U] y) ⊗ₜ z)) =
      toTensorSheafSection X.toRingedSpace ((Scheme.Modules.pullback g).obj A)
        (schemeTensor ((Scheme.Modules.pullback g).obj B) ((Scheme.Modules.pullback g).obj C))
        (op (g ⁻¹ᵁ U.unop))
        (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom A U x ⊗ₜ
          toTensorSheafSection X.toRingedSpace ((Scheme.Modules.pullback g).obj B)
            ((Scheme.Modules.pullback g).obj C) (op (g ⁻¹ᵁ U.unop))
            (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom B U y ⊗ₜ
              Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom C U z)) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  let PB := Scheme.Modules.pullback g
  let pu := Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom
  let uAB := toTensorSheafSection Y.toRingedSpace A B U (x ⊗ₜ[Y.presheaf.obj U] y)
  let uBC := toTensorSheafSection Y.toRingedSpace B C U (y ⊗ₜ[Y.presheaf.obj U] z)
  change ((schemeTensorMap (𝟙 (PB.obj A)) (pullbackTensorIso g B C).hom).val.app _).hom
    (((adj.homEquiv _ _ (pullbackTensorIso g A (schemeTensor B C)).hom).val.app U).hom
      (((tensorAssocHom A B C).val.app U).hom
        (toTensorSheafSection Y.toRingedSpace (schemeTensor A B) C U (uAB ⊗ₜ z)))) = _
  dsimp only [adj]
  refine (congrArg ((schemeTensorMap (𝟙 (PB.obj A)) (pullbackTensorIso g B C).hom).val.app _).hom
    ((congrArg _ (tensorAssocHom_tmul A B C U x y z)).trans
      (pullbackTensorIso_homEquiv_tmul g A (schemeTensor B C) U x uBC))).trans ?_
  refine (schemeTensorMap_tmul (𝟙 (PB.obj A)) (pullbackTensorIso g B C).hom (op (g ⁻¹ᵁ U.unop))
    (pu A U x) (pu (schemeTensor B C) U uBC)).trans ?_
  have h1 : (((𝟙 (PB.obj A) : PB.obj A ⟶ PB.obj A).val.app (op (g ⁻¹ᵁ U.unop))).hom
      (pu A U x)) = pu A U x := rfl
  change toTensorSheafSection X.toRingedSpace (PB.obj A) (schemeTensor (PB.obj B) (PB.obj C))
      (op (g ⁻¹ᵁ U.unop))
      ((((𝟙 (PB.obj A) : PB.obj A ⟶ PB.obj A).val.app (op (g ⁻¹ᵁ U.unop))).hom (pu A U x)) ⊗ₜ
        (((pullbackTensorIso g B C).hom.val.app (op (g ⁻¹ᵁ U.unop))).hom
          (pu (schemeTensor B C) U uBC))) = _
  rw [h1, pullbackTensorIso_pullbackUnit_tmul g B C U y z]

set_option backward.isDefEq.respectTransparency false in
private lemma tensorAssocHom_pullback_rhs {X Y : Scheme.{u}} (g : X ⟶ Y) (A B C : Y.Modules)
    (U : Y.Opensᵒᵖ) (x : A.val.obj U) (y : B.val.obj U) (z : C.val.obj U) :
    ((((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
          (pullbackTensorIso g (schemeTensor A B) C).hom ≫
        (Scheme.Modules.pushforward g).map
          (schemeTensorMap (pullbackTensorIso g A B).hom
              (𝟙 ((Scheme.Modules.pullback g).obj C)) ≫
            tensorAssocHom ((Scheme.Modules.pullback g).obj A)
              ((Scheme.Modules.pullback g).obj B) ((Scheme.Modules.pullback g).obj C))).val.app
        U).hom)
      (toTensorSheafSection Y.toRingedSpace (schemeTensor A B) C U
        (toTensorSheafSection Y.toRingedSpace A B U (x ⊗ₜ[Y.presheaf.obj U] y) ⊗ₜ z)) =
      toTensorSheafSection X.toRingedSpace ((Scheme.Modules.pullback g).obj A)
        (schemeTensor ((Scheme.Modules.pullback g).obj B) ((Scheme.Modules.pullback g).obj C))
        (op (g ⁻¹ᵁ U.unop))
        (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom A U x ⊗ₜ
          toTensorSheafSection X.toRingedSpace ((Scheme.Modules.pullback g).obj B)
            ((Scheme.Modules.pullback g).obj C) (op (g ⁻¹ᵁ U.unop))
            (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom B U y ⊗ₜ
              Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom C U z)) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  let PB := Scheme.Modules.pullback g
  let pu := Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom
  let uAB := toTensorSheafSection Y.toRingedSpace A B U (x ⊗ₜ[Y.presheaf.obj U] y)
  change ((tensorAssocHom (PB.obj A) (PB.obj B) (PB.obj C)).val.app _).hom
    (((schemeTensorMap (pullbackTensorIso g A B).hom (𝟙 (PB.obj C))).val.app _).hom
      (((adj.homEquiv _ _ (pullbackTensorIso g (schemeTensor A B) C).hom).val.app U).hom
        (toTensorSheafSection Y.toRingedSpace (schemeTensor A B) C U (uAB ⊗ₜ z)))) = _
  dsimp only [adj]
  refine (congrArg (fun t => ((tensorAssocHom (PB.obj A) (PB.obj B) (PB.obj C)).val.app _).hom
      (((schemeTensorMap (pullbackTensorIso g A B).hom (𝟙 (PB.obj C))).val.app _).hom t))
    (pullbackTensorIso_homEquiv_tmul g (schemeTensor A B) C U uAB z)).trans ?_
  refine (congrArg ((tensorAssocHom (PB.obj A) (PB.obj B) (PB.obj C)).val.app (op (g ⁻¹ᵁ U.unop))).hom
    (schemeTensorMap_tmul (pullbackTensorIso g A B).hom (𝟙 (PB.obj C)) (op (g ⁻¹ᵁ U.unop))
      (pu (schemeTensor A B) U uAB) (pu C U z))).trans ?_
  have h1 : (((𝟙 (PB.obj C) : PB.obj C ⟶ PB.obj C).val.app (op (g ⁻¹ᵁ U.unop))).hom
      (pu C U z)) = pu C U z := rfl
  change ((tensorAssocHom (PB.obj A) (PB.obj B) (PB.obj C)).val.app (op (g ⁻¹ᵁ U.unop))).hom
    (toTensorSheafSection X.toRingedSpace (schemeTensor (PB.obj A) (PB.obj B)) (PB.obj C)
      (op (g ⁻¹ᵁ U.unop))
      ((((pullbackTensorIso g A B).hom.val.app (op (g ⁻¹ᵁ U.unop))).hom
          (pu (schemeTensor A B) U uAB)) ⊗ₜ
        (((𝟙 (PB.obj C) : PB.obj C ⟶ PB.obj C).val.app (op (g ⁻¹ᵁ U.unop))).hom
          (pu C U z)))) = _
  rw [pullbackTensorIso_pullbackUnit_tmul g A B U x y, h1, tensorAssocHom_tmul]

set_option backward.isDefEq.respectTransparency false in
/-- Pullback compatibility of `tensorAssocHom`. -/
theorem tensorAssocHom_pullback {X Y : Scheme.{u}} (g : X ⟶ Y) (A B C : Y.Modules) :
    (Scheme.Modules.pullback g).map (tensorAssocHom A B C) ≫
        (pullbackTensorIso g A (schemeTensor B C)).hom ≫
        schemeTensorMap (𝟙 ((Scheme.Modules.pullback g).obj A)) (pullbackTensorIso g B C).hom =
      (pullbackTensorIso g (schemeTensor A B) C).hom ≫
        schemeTensorMap (pullbackTensorIso g A B).hom (𝟙 ((Scheme.Modules.pullback g).obj C)) ≫
        tensorAssocHom ((Scheme.Modules.pullback g).obj A)
          ((Scheme.Modules.pullback g).obj B) ((Scheme.Modules.pullback g).obj C) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  let PB := Scheme.Modules.pullback g
  apply (adj.homEquiv (schemeTensor (schemeTensor A B) C) _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right, adj.homEquiv_naturality_right]
  refine PresheafOfModules.tensorSheaf_hom_ext₂ (Osharp := Y.sheaf) (F := A) (G := B) (H := C)
    (Q := (Scheme.Modules.pushforward g).obj
      (schemeTensor (PB.obj A) (schemeTensor (PB.obj B) (PB.obj C)))) fun U x y z => ?_
  exact (tensorAssocHom_pullback_lhs g A B C U x y z).trans
    (tensorAssocHom_pullback_rhs g A B C U x y z).symm

set_option backward.isDefEq.respectTransparency false in
/-- Pullback compatibility of `unitTensorLeftInv` composed with `e.hom : pullback g M ≅ M'`. -/
theorem unitTensorLeftInv_pullback {X Y : Scheme.{u}} (g : X ⟶ Y)
    {M : Y.Modules} {M' : X.Modules} (e : (Scheme.Modules.pullback g).obj M ≅ M') :
    (Scheme.Modules.pullback g).map (unitTensorLeftInv M) ≫
        (pullbackTensorIso g (unitObj Y) M).hom ≫ schemeTensorMap (pullbackUnitIso g).hom e.hom =
      e.hom ≫ unitTensorLeftInv M' := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  apply (adj.homEquiv M (schemeTensor (unitObj X) M')).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right, adj.homEquiv_naturality_right]
  ext U m
  change ((schemeTensorMap (pullbackUnitIso g).hom e.hom).val.app (op (g ⁻¹ᵁ U))).hom
      (((adj.homEquiv (schemeTensor (unitObj Y) M) _
        (pullbackTensorIso g (unitObj Y) M).hom).val.app (op U)).hom
        (((unitTensorLeftInv M).val.app (op U)).hom m)) =
    ((unitTensorLeftInv M').val.app (op (g ⁻¹ᵁ U))).hom
      (((adj.homEquiv M M' e.hom).val.app (op U)).hom m)
  dsimp only [adj]
  refine (congrArg ((schemeTensorMap (pullbackUnitIso g).hom e.hom).val.app (op (g ⁻¹ᵁ U))).hom
    ((congrArg _ (unitTensorLeftInv_apply M (op U) m)).trans
      (pullbackTensorIso_homEquiv_tmul g (unitObj Y) M (op U) (1 : Γ(Y, U)) m))).trans ?_
  rw [schemeTensorMap_tmul, unitTensorLeftInv_apply]
  have hm : (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M M' e.hom).val.app (op U)).hom m =
      (e.hom.val.app (op (g ⁻¹ᵁ U))).hom
        (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom M (op U) m) :=
    Stacks.RingedSpace.homEquiv_val_app g.toLRSHom.toShHom M M' e.hom (op U) m
  have h1 : (((pullbackUnitIso g).hom.val.app (op (g ⁻¹ᵁ U))).hom
      (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom (unitObj Y) (op U) (1 : Γ(Y, U)))) =
      (1 : Γ(X, g ⁻¹ᵁ U)) := by
    refine (Stacks.RingedSpace.homEquiv_val_app g.toLRSHom.toShHom
      (unitObj Y) (unitObj X) (pullbackUnitIso g).hom (op U) (1 : Γ(Y, U))).symm.trans ?_
    exact (congrArg (fun φ : unitObj Y ⟶ (Scheme.Modules.pushforward g).obj (unitObj X) =>
      (φ.val.app (op U)).hom (1 : Γ(Y, U))) (homEquiv_pullbackUnitIso g)).trans
      (map_one (g.app U).hom)
  rw [hm]
  exact congrArg (fun a => toTensorSheafSection X.toRingedSpace (unitObj X) M' (op (g ⁻¹ᵁ U))
    (a ⊗ₜ[X.presheaf.obj (op (g ⁻¹ᵁ U))]
      (e.hom.val.app (op (g ⁻¹ᵁ U))).hom
        (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom M (op U) m))) h1

end TensorStructHelpers

end SimplyBranched.Deformation
