/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgAlgebraSheafHelpers
public import SimplyBranched.Deformation.FormalAlgQuotient
public import SimplyBranched.Deformation.FormalAlgRelativeSpec
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Topology.Sheaves.Skyscraper
public import StacksFrontier.AlgebraicGeometry.RelativeSpecBaseChange.Adjunction
public import StacksFrontier.AlgebraicGeometry.SheafifyStalk.StalkMap
public import StacksFrontier.Topology.Sheaves.ClosedImmersion.Pushforward

/-!
# Algebra sheaf structure on `formalModule` and level-`n` reduction

This module equips `formalModule D hproj sys` on `(constCurve D (PowerSeries k)).toScheme`
with its commutative `O_{D_inf}`-algebra structure, packages it as an `AlgebraSheaf`, and
proves the level-`n` pushout square and pullback reduction isomorphism with
`pushforwardAlgebra (sys.defAt n).cover.toHom`. Tensor structure helpers live in
`SimplyBranched.Deformation.FormalAlgAlgebraSheafHelpers`.

## Main definitions and results

* `formalMul_one_left_hom`, `formalMul_comm_hom`, `formalMul_assoc_hom`, plus open-wise laws
  (`oneAt_mulAt`, `mulAt_oneAt`, `mulAt_comm`, `mulAt_assoc`) and affine-chart laws
  (`formalMul_assoc_chart`, `formalMul_comm_chart`, `formalMul_one_left_chart`,
  `formalMul_one_right_chart`) on `W_U`.
* `formalAlgebraSheaf`, `formalAlgebraSheaf_underlyingModuleIso`,
  `isQuasicoherent_formalAlgebraSheaf`, and `isFiniteLocallyFreeOfRank_formalAlgebraSheaf`.
* `formalAlgebraLevelHom`, `formalAlgebraSheaf_isPushout_level`, and
  `formalAlgebraPullbackIso`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.RelativeSpec Stacks.AffineAlgebraEquivalence
open Stacks.SheafOfModules.TensorStalkRingedSpace Stacks.AlgebraicGeometry.ModuleLimits
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

section OpaquePullbackHelpers

set_option backward.isDefEq.respectTransparency false in
private lemma pushforwardStructureSheafMul_one_left {X S : Scheme.{u}} (h : X ⟶ S) :
    unitTensorLeftInv (Stacks.Morphisms.pushforwardStructureSheaf h) ≫
        schemeTensorMap (structureUnitHom h) (𝟙 (Stacks.Morphisms.pushforwardStructureSheaf h)) ≫
        pushforwardStructureSheafMul h = 𝟙 (Stacks.Morphisms.pushforwardStructureSheaf h) := by
  let M_n := Stacks.Morphisms.pushforwardStructureSheaf h; ext U x
  change ((pushforwardStructureSheafMul h).val.app (op U)).hom (((schemeTensorMap
    (structureUnitHom h) (𝟙 M_n)).val.app (op U)).hom (((unitTensorLeftInv M_n).val.app (op U)).hom x)) = x
  rw [unitTensorLeftInv_apply, schemeTensorMap_tmul]
  change ((pushforwardStructureSheafMul h).val.app (op U)).hom
    (toTensorSheafSection S.toRingedSpace M_n M_n (op U)
      (((structureUnitHom h).val.app (op U)).hom (1 : Γ(S, U)) ⊗ₜ x)) = x
  rw [pushforwardStructureSheafMul_tmul]
  let x' : Γ(X, h ⁻¹ᵁ U) := x; change (h.app U).hom 1 * x' = x'; rw [map_one, one_mul]

set_option backward.isDefEq.respectTransparency false in
private lemma pushforwardStructureSheafMul_comm {X S : Scheme.{u}} (h : X ⟶ S) :
    swapTensor (Stacks.Morphisms.pushforwardStructureSheaf h)
        (Stacks.Morphisms.pushforwardStructureSheaf h) ≫
        pushforwardStructureSheafMul h = pushforwardStructureSheafMul h := by
  let M_n := Stacks.Morphisms.pushforwardStructureSheaf h
  refine PresheafOfModules.tensorSheaf_hom_ext (Osharp := S.sheaf)
    (F := M_n) (G := M_n) (Q := M_n) fun U x y => ?_
  change ((pushforwardStructureSheafMul h).val.app U).hom (((swapTensor M_n M_n).val.app U).hom
      (toTensorSheafSection S.toRingedSpace M_n M_n U (x ⊗ₜ y))) =
    ((pushforwardStructureSheafMul h).val.app U).hom
      (toTensorSheafSection S.toRingedSpace M_n M_n U (x ⊗ₜ y))
  rw [swapTensor_tmul, pushforwardStructureSheafMul_tmul, pushforwardStructureSheafMul_tmul]
  let x' : Γ(X, h ⁻¹ᵁ U.unop) := x; let y' : Γ(X, h ⁻¹ᵁ U.unop) := y; exact mul_comm y' x'

set_option backward.isDefEq.respectTransparency false in
private lemma pushforwardStructureSheafMul_assoc {X S : Scheme.{u}} (h : X ⟶ S) :
    schemeTensorMap (pushforwardStructureSheafMul h)
        (𝟙 (Stacks.Morphisms.pushforwardStructureSheaf h)) ≫ pushforwardStructureSheafMul h =
      tensorAssocHom (Stacks.Morphisms.pushforwardStructureSheaf h)
          (Stacks.Morphisms.pushforwardStructureSheaf h) (Stacks.Morphisms.pushforwardStructureSheaf h) ≫
        schemeTensorMap (𝟙 (Stacks.Morphisms.pushforwardStructureSheaf h))
          (pushforwardStructureSheafMul h) ≫ pushforwardStructureSheafMul h := by
  let M_n := Stacks.Morphisms.pushforwardStructureSheaf h
  refine PresheafOfModules.tensorSheaf_hom_ext₂ (Osharp := S.sheaf)
    (F := M_n) (G := M_n) (H := M_n) (Q := M_n) fun U x y z => ?_
  change ((pushforwardStructureSheafMul h).val.app U).hom (((schemeTensorMap
    (pushforwardStructureSheafMul h) (𝟙 M_n)).val.app U).hom (toTensorSheafSection S.toRingedSpace
      (schemeTensor M_n M_n) M_n U (toTensorSheafSection S.toRingedSpace M_n M_n U (x ⊗ₜ y) ⊗ₜ z))) =
    ((pushforwardStructureSheafMul h).val.app U).hom (((schemeTensorMap (𝟙 M_n)
      (pushforwardStructureSheafMul h)).val.app U).hom (((tensorAssocHom M_n M_n M_n).val.app
        U).hom (toTensorSheafSection S.toRingedSpace (schemeTensor M_n M_n) M_n U
          (toTensorSheafSection S.toRingedSpace M_n M_n U (x ⊗ₜ y) ⊗ₜ z))))
  rw [schemeTensorMap_tmul, pushforwardStructureSheafMul_tmul, pushforwardStructureSheafMul_tmul,
    tensorAssocHom_tmul, schemeTensorMap_tmul, pushforwardStructureSheafMul_tmul,
    pushforwardStructureSheafMul_tmul]
  let x' : Γ(X, h ⁻¹ᵁ U.unop) := x; let y' : Γ(X, h ⁻¹ᵁ U.unop) := y
  let z' : Γ(X, h ⁻¹ᵁ U.unop) := z; exact mul_assoc x' y' z'

set_option backward.isDefEq.respectTransparency false in
private lemma swapTensor_natural {X : Scheme.{u}} {A B : X.Modules} (u : A ⟶ B) :
    swapTensor A A ≫ schemeTensorMap u u = schemeTensorMap u u ≫ swapTensor B B := by
  refine PresheafOfModules.tensorSheaf_hom_ext (Osharp := X.sheaf) (F := A) (G := A)
    (Q := schemeTensor B B) fun U a b => ?_
  change ((schemeTensorMap u u).val.app U).hom (((swapTensor A A).val.app U).hom
      (toTensorSheafSection X.toRingedSpace A A U (a ⊗ₜ b))) = ((swapTensor B B).val.app
    U).hom (((schemeTensorMap u u).val.app U).hom (toTensorSheafSection X.toRingedSpace A A U (a ⊗ₜ b)))
  rw [swapTensor_tmul, schemeTensorMap_tmul, schemeTensorMap_tmul]
  change toTensorSheafSection X.toRingedSpace B B U _ = ((swapTensor B B).val.app U).hom
    (toTensorSheafSection X.toRingedSpace B B U _); rw [swapTensor_tmul]

section

variable {X Y : Scheme.{u}} (g : X ⟶ Y) {F : Y.Modules} {G : X.Modules}
  (e : (Scheme.Modules.pullback g).obj F ≅ G)

set_option backward.isDefEq.respectTransparency false in
private lemma mul_one_left_pullback_of_compat (η_F : unitObj Y ⟶ F) (η_G : unitObj X ⟶ G)
    (μ_F : schemeTensor F F ⟶ F) (μ_G : schemeTensor G G ⟶ G)
    (hη : (pullbackUnitIso g).inv ≫ (Scheme.Modules.pullback g).map η_F ≫ e.hom = η_G)
    (hμ : (pullbackTensorIso g F F).hom ≫ schemeTensorMap e.hom e.hom ≫ μ_G =
      (Scheme.Modules.pullback g).map μ_F ≫ e.hom)
    (hl_G : unitTensorLeftInv G ≫ schemeTensorMap η_G (𝟙 G) ≫ μ_G = 𝟙 G) :
    (Scheme.Modules.pullback g).map (unitTensorLeftInv F ≫ schemeTensorMap η_F (𝟙 F) ≫ μ_F) ≫
      e.hom = e.hom := by
  have hη' : (Scheme.Modules.pullback g).map η_F ≫ e.hom = (pullbackUnitIso g).hom ≫ η_G := by
    rw [← hη, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
    Category.assoc, ← hμ, ← Category.assoc ((Scheme.Modules.pullback g).map
      (schemeTensorMap η_F (𝟙 F))), pullbackTensorIso_naturality_both, Category.assoc,
    ← Category.assoc (schemeTensorMap _ _), ← schemeTensorMap_comp, hη', CategoryTheory.Functor.map_id,
    Category.id_comp, schemeTensorMap_comp_id_right]; simp only [Category.assoc]
  rw [← Category.assoc _ (schemeTensorMap (pullbackUnitIso g).hom _), ← Category.assoc
    ((Scheme.Modules.pullback g).map _), unitTensorLeftInv_pullback g e, Category.assoc, hl_G,
    Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private lemma mul_comm_pullback_of_compat (μ_F : schemeTensor F F ⟶ F) (μ_G : schemeTensor G G ⟶ G)
    (hμ : (pullbackTensorIso g F F).hom ≫ schemeTensorMap e.hom e.hom ≫ μ_G =
      (Scheme.Modules.pullback g).map μ_F ≫ e.hom) (hcomm_G : swapTensor G G ≫ μ_G = μ_G) :
    (Scheme.Modules.pullback g).map (swapTensor F F ≫ μ_F) ≫ e.hom =
      (Scheme.Modules.pullback g).map μ_F ≫ e.hom :=
  let PB := Scheme.Modules.pullback g; let pbt := (pullbackTensorIso g F F).hom
  let se := schemeTensorMap e.hom e.hom
  (congrArg (· ≫ e.hom) (PB.map_comp (swapTensor F F) μ_F)).trans ((Category.assoc _ _ _).trans
    ((congrArg (PB.map (swapTensor F F) ≫ ·) hμ.symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (se ≫ μ_G)) (swapTensor_pullback g F F)).trans ((Category.assoc _ _ _).trans
    ((congrArg (pbt ≫ ·) (Category.assoc _ _ _).symm).trans ((congrArg (fun k => pbt ≫ (k ≫ μ_G))
    (swapTensor_natural e.hom)).trans ((congrArg (pbt ≫ ·) (Category.assoc _ _ _)).trans
    ((congrArg (fun k => pbt ≫ (se ≫ k)) hcomm_G).trans hμ)))))))))

set_option backward.isDefEq.respectTransparency false in
private lemma mul_assoc_pullback_lhs_of_compat (μ_F : schemeTensor F F ⟶ F)
    (μ_G : schemeTensor G G ⟶ G) (hμ : (pullbackTensorIso g F F).hom ≫
      schemeTensorMap e.hom e.hom ≫ μ_G = (Scheme.Modules.pullback g).map μ_F ≫ e.hom) :
    (Scheme.Modules.pullback g).map (schemeTensorMap μ_F (𝟙 F) ≫ μ_F) ≫ e.hom =
      (pullbackTensorIso g (schemeTensor F F) F).hom ≫
        schemeTensorMap (pullbackTensorIso g F F).hom (𝟙 ((Scheme.Modules.pullback g).obj F)) ≫
        schemeTensorMap (schemeTensorMap e.hom e.hom) e.hom ≫ schemeTensorMap μ_G (𝟙 G) ≫ μ_G :=
  let PB := Scheme.Modules.pullback g; let p2 := (pullbackTensorIso g F F).hom
  let p3 := (pullbackTensorIso g (schemeTensor F F) F).hom; let se := schemeTensorMap e.hom e.hom
  let hm := (schemeTensorMap_comp (PB.map μ_F) e.hom (PB.map (𝟙 F)) e.hom).symm.trans
    ((congrArg₂ schemeTensorMap hμ.symm ((congrArg (· ≫ e.hom) (PB.map_id F)).trans
      (Category.id_comp e.hom))).trans (schemeTensorMap_split3_left p2 se μ_G e.hom))
  (congrArg (· ≫ e.hom) (PB.map_comp (schemeTensorMap μ_F (𝟙 F)) μ_F)).trans
    ((Category.assoc _ _ _).trans ((congrArg (PB.map (schemeTensorMap μ_F (𝟙 F)) ≫ ·)
    hμ.symm).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (se ≫ μ_G))
    (pullbackTensorIso_naturality_both g μ_F (𝟙 F))).trans ((Category.assoc _ _ _).trans
    (congrArg (p3 ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ μ_G) hm).trans
    ((Category.assoc _ _ _).trans (congrArg (schemeTensorMap p2 (𝟙 (PB.obj F)) ≫ ·)
    (Category.assoc _ _ _)))))))))))

set_option backward.isDefEq.respectTransparency false in
private lemma mul_assoc_pullback_rhs_of_compat (μ_F : schemeTensor F F ⟶ F)
    (μ_G : schemeTensor G G ⟶ G) (hμ : (pullbackTensorIso g F F).hom ≫
      schemeTensorMap e.hom e.hom ≫ μ_G = (Scheme.Modules.pullback g).map μ_F ≫ e.hom) :
    (Scheme.Modules.pullback g).map (tensorAssocHom F F F ≫ schemeTensorMap (𝟙 F) μ_F ≫ μ_F) ≫
        e.hom = (pullbackTensorIso g (schemeTensor F F) F).hom ≫
      schemeTensorMap (pullbackTensorIso g F F).hom (𝟙 ((Scheme.Modules.pullback g).obj F)) ≫
      schemeTensorMap (schemeTensorMap e.hom e.hom) e.hom ≫ tensorAssocHom G G G ≫
      schemeTensorMap (𝟙 G) μ_G ≫ μ_G := by
  let PB := Scheme.Modules.pullback g; let p2 := (pullbackTensorIso g F F).hom
  let p3L := (pullbackTensorIso g (schemeTensor F F) F).hom
  let p3R := (pullbackTensorIso g F (schemeTensor F F)).hom; let se := schemeTensorMap e.hom e.hom
  let hm := (schemeTensorMap_comp (PB.map (𝟙 F)) e.hom (PB.map μ_F) e.hom).symm.trans
    ((congrArg₂ schemeTensorMap ((congrArg (· ≫ e.hom) (PB.map_id F)).trans
      (Category.id_comp e.hom)) hμ.symm).trans (schemeTensorMap_split3_right e.hom p2 se μ_G))
  have hmid : PB.map (schemeTensorMap (𝟙 F) μ_F) ≫ (PB.map μ_F ≫ e.hom) = p3R ≫
      schemeTensorMap (𝟙 (PB.obj F)) p2 ≫ (schemeTensorMap e.hom se ≫ (schemeTensorMap (𝟙 G) μ_G ≫ μ_G)) :=
    (congrArg (PB.map (schemeTensorMap (𝟙 F) μ_F) ≫ ·) hμ.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (se ≫ μ_G)) (pullbackTensorIso_naturality_both g (𝟙 F) μ_F)).trans
      ((Category.assoc _ _ _).trans (congrArg (p3R ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ μ_G) hm).trans ((Category.assoc _ _ _).trans
      (congrArg (schemeTensorMap (𝟙 (PB.obj F)) p2 ≫ ·) (Category.assoc _ _ _)))))))))
  have htail : PB.map (tensorAssocHom F F F) ≫ (p3R ≫ schemeTensorMap (𝟙 (PB.obj F)) p2 ≫
        (schemeTensorMap e.hom se ≫ (schemeTensorMap (𝟙 G) μ_G ≫ μ_G))) =
      p3L ≫ schemeTensorMap p2 (𝟙 (PB.obj F)) ≫ schemeTensorMap se e.hom ≫
        tensorAssocHom G G G ≫ schemeTensorMap (𝟙 G) μ_G ≫ μ_G :=
    (congrArg (PB.map (tensorAssocHom F F F) ≫ ·) ((congrArg (p3R ≫ ·)
      (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (schemeTensorMap e.hom se ≫
      (schemeTensorMap (𝟙 G) μ_G ≫ μ_G))) (tensorAssocHom_pullback g F F F)).trans
      ((Category.assoc _ _ _).trans ((congrArg (p3L ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (schemeTensorMap p2 (𝟙 (PB.obj F)) ≫ ·) (Category.assoc _ _ _).symm))).trans
      ((congrArg (fun k => p3L ≫ schemeTensorMap p2 (𝟙 (PB.obj F)) ≫ (k ≫
        (schemeTensorMap (𝟙 G) μ_G ≫ μ_G))) (tensorAssocHom_natural e.hom e.hom e.hom)).trans
      (congrArg (fun k => p3L ≫ schemeTensorMap p2 (𝟙 (PB.obj F)) ≫ k) (Category.assoc _ _ _)))))))
  exact ((congrArg (· ≫ e.hom) ((PB.map_comp _ _).trans (congrArg
    (PB.map (tensorAssocHom F F F) ≫ ·) (PB.map_comp _ _)))).trans ((Category.assoc _ _ _).trans
    (congrArg (PB.map (tensorAssocHom F F F) ≫ ·) (Category.assoc _ _ _)))).trans
    ((congrArg (PB.map (tensorAssocHom F F F) ≫ ·) hmid).trans htail)

set_option backward.isDefEq.respectTransparency false in
private lemma mul_assoc_pullback_of_compat (μ_F : schemeTensor F F ⟶ F)
    (μ_G : schemeTensor G G ⟶ G) (hμ : (pullbackTensorIso g F F).hom ≫
      schemeTensorMap e.hom e.hom ≫ μ_G = (Scheme.Modules.pullback g).map μ_F ≫ e.hom)
    (hassoc_G : schemeTensorMap μ_G (𝟙 G) ≫ μ_G = tensorAssocHom G G G ≫ schemeTensorMap (𝟙 G) μ_G ≫ μ_G) :
    (Scheme.Modules.pullback g).map (schemeTensorMap μ_F (𝟙 F) ≫ μ_F) ≫ e.hom =
      (Scheme.Modules.pullback g).map (tensorAssocHom F F F ≫ schemeTensorMap (𝟙 F) μ_F ≫ μ_F) ≫
        e.hom := (mul_assoc_pullback_lhs_of_compat g e μ_F μ_G hμ).trans ((congrArg (fun k =>
    (pullbackTensorIso g (schemeTensor F F) F).hom ≫ schemeTensorMap (pullbackTensorIso g F F).hom
      (𝟙 ((Scheme.Modules.pullback g).obj F)) ≫ schemeTensorMap (schemeTensorMap e.hom e.hom)
      e.hom ≫ k) hassoc_G).trans (mul_assoc_pullback_rhs_of_compat g e μ_F μ_G hμ).symm)

set_option backward.isDefEq.respectTransparency false in
private lemma mul_comp_homEquiv_tmul_of_compat (μ_F : schemeTensor F F ⟶ F) (μ_G : schemeTensor G G ⟶ G)
    (hμ : (pullbackTensorIso g F F).hom ≫ schemeTensorMap e.hom e.hom ≫ μ_G =
      (Scheme.Modules.pullback g).map μ_F ≫ e.hom) (O : Y.Opens) (a b : Γ(F, O)) :
    (((μ_F ≫ (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv F G e.hom).val.app (op O)).hom)
      (toTensorSheafSection Y.toRingedSpace F F (op O) (a ⊗ₜ[Y.presheaf.obj (op O)] b)) =
    ((μ_G.val.app (op (g ⁻¹ᵁ O))).hom) (toTensorSheafSection X.toRingedSpace G G (op (g ⁻¹ᵁ O))
        (((((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv F G e.hom).val.app
            (op O)).hom a) ⊗ₜ[X.presheaf.obj (op (g ⁻¹ᵁ O))]
          ((((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv F G e.hom).val.app
            (op O)).hom b))) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  have heq : adj.homEquiv (schemeTensor F F) G ((pullbackTensorIso g F F).hom ≫
      schemeTensorMap e.hom e.hom ≫ μ_G) = μ_F ≫ adj.homEquiv F G e.hom := by
    rw [hμ, Adjunction.homEquiv_naturality_left]
  rw [← heq]; dsimp only [adj]; rw [Adjunction.homEquiv_naturality_right]
  change ((μ_G.val.app (op (g ⁻¹ᵁ O))).hom) (((schemeTensorMap e.hom e.hom).val.app
    (op (g ⁻¹ᵁ O))).hom ((((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv
      (schemeTensor F F) _ (pullbackTensorIso g F F).hom).val.app (op O)).hom
      (toTensorSheafSection Y.toRingedSpace F F (op O) (a ⊗ₜ[Y.presheaf.obj (op O)] b)))) = _
  refine (congrArg (μ_G.val.app (op (g ⁻¹ᵁ O))).hom ((congrArg ((schemeTensorMap e.hom e.hom).val.app
    (op (g ⁻¹ᵁ O))).hom (pullbackTensorIso_homEquiv_tmul g F F (op O) a b)).trans
    (schemeTensorMap_tmul e.hom e.hom (op (g ⁻¹ᵁ O)) _ _))).trans ?_
  exact congrArg (μ_G.val.app (op (g ⁻¹ᵁ O))).hom (congrArg (toTensorSheafSection X.toRingedSpace G G
    (op (g ⁻¹ᵁ O))) (congrArg₂ (· ⊗ₜ[X.presheaf.obj (op (g ⁻¹ᵁ O))] ·)
      (Stacks.RingedSpace.homEquiv_val_app g.toLRSHom.toShHom F G e.hom (op O) a).symm
      (Stacks.RingedSpace.homEquiv_val_app g.toLRSHom.toShHom F G e.hom (op O) b).symm))

end

set_option backward.isDefEq.respectTransparency false in
private lemma unit_comp_homEquiv_structureUnit {X Y Z : Scheme.{u}} (h : Z ⟶ X) (g : X ⟶ Y) {F : Y.Modules}
    (e : (Scheme.Modules.pullback g).obj F ≅ Stacks.Morphisms.pushforwardStructureSheaf h)
    (η_F : unitObj Y ⟶ F) (hη : (pullbackUnitIso g).inv ≫
      (Scheme.Modules.pullback g).map η_F ≫ e.hom = structureUnitHom h) :
    η_F ≫ (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv F
        (Stacks.Morphisms.pushforwardStructureSheaf h) e.hom = structureUnitHom (h ≫ g) := by
  have hη' : (Scheme.Modules.pullback g).map η_F ≫ e.hom =
      (pullbackUnitIso g).hom ≫ structureUnitHom h := by
    rw [← hη, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact ((Adjunction.homEquiv_naturality_left (Scheme.Modules.pullbackPushforwardAdjunction g)
    η_F e.hom).symm.trans (congrArg ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv
      (unitObj Y) (Stacks.Morphisms.pushforwardStructureSheaf h)) hη')).trans
    ((Adjunction.homEquiv_naturality_right (Scheme.Modules.pullbackPushforwardAdjunction g)
      (pullbackUnitIso g).hom (structureUnitHom h)).trans ((congrArg (· ≫
      (Scheme.Modules.pushforward g).map (structureUnitHom h))
      (homEquiv_pullbackUnitIso g)).trans (structureUnitHom_comp h g)))

end OpaquePullbackHelpers

section FormalMulAlgebraAxioms

variable {k : Type u} [Field k] (D : SmoothCurve k)
variable (hproj : Stacks.HProjective.IsHProjective D.str)
variable {C : SmoothCurve k} {π : CurveCover k C D} (sys : CompatibleFormalSystem π)

set_option backward.isDefEq.respectTransparency false in
/-- Unit section `1` of `formalModule D hproj sys` on any open `O`. -/
def oneAt (O : (constCurve D (PowerSeries k)).toScheme.Opens) : Γ(formalModule D hproj sys, O) :=
  ((formalUnit D hproj sys).val.app (op O)).hom (1 : Γ((constCurve D (PowerSeries k)).toScheme, O))

set_option backward.isDefEq.respectTransparency false in
/-- Sectionwise multiplication on `formalModule D hproj sys` over any open `O`. -/
def mulAt (O : (constCurve D (PowerSeries k)).toScheme.Opens)
    (a b : Γ(formalModule D hproj sys, O)) : Γ(formalModule D hproj sys, O) :=
  ((formalMul D hproj sys).val.app (op O)).hom
    (toTensorSheafSection (constCurve D (PowerSeries k)).toScheme.toRingedSpace
      (formalModule D hproj sys) (formalModule D hproj sys) (op O)
      (a ⊗ₜ[Γ((constCurve D (PowerSeries k)).toScheme, O)] b))

set_option backward.isDefEq.respectTransparency false in
theorem oneAt_res {O O' : (constCurve D (PowerSeries k)).toScheme.Opens} (h : O' ≤ O) :
    ((formalModule D hproj sys).val.map (homOfLE h).op).hom (oneAt D hproj sys O) =
      oneAt D hproj sys O' := by
  dsimp only [oneAt]
  rw [← PresheafOfModules.naturality_apply (formalUnit D hproj sys).val (homOfLE h).op]
  exact congrArg ((formalUnit D hproj sys).val.app (op O')).hom
    (map_one ((constCurve D (PowerSeries k)).toScheme.presheaf.map (homOfLE h).op).hom)

set_option backward.isDefEq.respectTransparency false in
theorem mulAt_res {O O' : (constCurve D (PowerSeries k)).toScheme.Opens} (h : O' ≤ O)
    (a b : Γ(formalModule D hproj sys, O)) :
    ((formalModule D hproj sys).val.map (homOfLE h).op).hom (mulAt D hproj sys O a b) =
      mulAt D hproj sys O' (((formalModule D hproj sys).val.map (homOfLE h).op).hom a)
        (((formalModule D hproj sys).val.map (homOfLE h).op).hom b) := by
  dsimp only [mulAt]
  rw [← PresheafOfModules.naturality_apply (formalMul D hproj sys).val (homOfLE h).op]
  change ((formalMul D hproj sys).val.app (op O')).hom (((schemeTensor (formalModule D hproj sys)
      (formalModule D hproj sys)).val.map (homOfLE h).op).hom ((PresheafOfModules.tensorSheafUnit
      (Osharp := (constCurve D (PowerSeries k)).toScheme.sheaf) (formalModule D hproj sys)
      (formalModule D hproj sys)).app (op O) (a ⊗ₜ b))) = _
  refine congrArg ((formalMul D hproj sys).val.app (op O')).hom ((PresheafOfModules.naturality_apply
    (PresheafOfModules.tensorSheafUnit (Osharp := (constCurve D (PowerSeries k)).toScheme.sheaf)
      (formalModule D hproj sys) (formalModule D hproj sys)) (homOfLE h).op (a ⊗ₜ b)).symm.trans ?_)
  exact congrArg ((PresheafOfModules.tensorSheafUnit (Osharp :=
      (constCurve D (PowerSeries k)).toScheme.sheaf) (formalModule D hproj sys)
      (formalModule D hproj sys)).app (op O')).hom (PresheafOfModules.tensorObj_restrictₛₗ_tmul
    (O := (constCurve D (PowerSeries k)).toScheme.sheaf.obj) (F := (formalModule D hproj sys).val)
    (G := (formalModule D hproj sys).val) (homOfLE h).op a b)

set_option backward.isDefEq.respectTransparency false in
theorem mulAt_add_right (O : (constCurve D (PowerSeries k)).toScheme.Opens)
    (a b₁ b₂ : Γ(formalModule D hproj sys, O)) :
    mulAt D hproj sys O a (b₁ + b₂) = mulAt D hproj sys O a b₁ + mulAt D hproj sys O a b₂ := by
  dsimp only [mulAt, toTensorSheafSection]; rw [TensorProduct.tmul_add, map_add, map_add]

set_option backward.isDefEq.respectTransparency false in
theorem mulAt_smul_left (O : (constCurve D (PowerSeries k)).toScheme.Opens)
    (r : Γ((constCurve D (PowerSeries k)).toScheme, O)) (a b : Γ(formalModule D hproj sys, O)) :
    mulAt D hproj sys O (r • a) b = r • mulAt D hproj sys O a b := by
  dsimp only [mulAt, toTensorSheafSection]; rw [← TensorProduct.smul_tmul', map_smul, map_smul]

set_option backward.isDefEq.respectTransparency false in
theorem mulAt_smul_right (O : (constCurve D (PowerSeries k)).toScheme.Opens)
    (r : Γ((constCurve D (PowerSeries k)).toScheme, O)) (a b : Γ(formalModule D hproj sys, O)) :
    mulAt D hproj sys O a (r • b) = r • mulAt D hproj sys O a b := by
  dsimp only [mulAt, toTensorSheafSection]; rw [TensorProduct.tmul_smul, map_smul, map_smul]

set_option backward.isDefEq.respectTransparency false in
/-- Left unitality of `formalMul` with `formalUnit` as a morphism identity on `formalModule`. -/
theorem formalMul_one_left_hom : unitTensorLeftInv (formalModule D hproj sys) ≫
    schemeTensorMap (formalUnit D hproj sys) (𝟙 (formalModule D hproj sys)) ≫
    formalMul D hproj sys = 𝟙 (formalModule D hproj sys) := by
  let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
  let q_M := cokernel.π (formalPresMap D hproj sys) ≫ (formalComparison D hproj sys).hom
  have _ : Epi (formalComparison D hproj sys).hom := IsIso.epi_of_iso _
  have _ : Epi q_M := epi_comp _ _; apply (cancel_epi q_M).mp
  refine formalBiprodHom_ext D hproj sys T.r₁ T.m₁ fun n => ?_
  rw [Category.comp_id q_M,
    CategoryTheory.Functor.map_comp (Scheme.Modules.pullback (powerSeriesToTruncImm D n)) q_M,
    Category.assoc, mul_one_left_pullback_of_compat (powerSeriesToTruncImm D n)
      (formalModulePullbackIso D hproj sys n) (formalUnit D hproj sys)
      (structureUnitHom (sys.defAt n).cover.toHom) (formalMul D hproj sys)
      (pushforwardStructureSheafMul (sys.defAt n).cover.toHom)
      (by rw [pullbackUnitIso_inv]; exact formalUnit_pullback D hproj sys n)
      (formalMul_pullback D hproj sys n) (pushforwardStructureSheafMul_one_left (sys.defAt n).cover.toHom)]

set_option backward.isDefEq.respectTransparency false in
/-- Commutativity of `formalMul` as a morphism identity on `formalModule`. -/
theorem formalMul_comm_hom :
    swapTensor (formalModule D hproj sys) (formalModule D hproj sys) ≫ formalMul D hproj sys =
      formalMul D hproj sys := by
  let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
  let q_M := cokernel.π (formalPresMap D hproj sys) ≫ (formalComparison D hproj sys).hom
  let e_src := isoBiprodTensorTwist D hproj (PowerSeries k) T.r₁ T.r₁ T.m₁ T.m₁
  have _ : Epi (formalComparison D hproj sys).hom := IsIso.epi_of_iso _
  have _ : Epi q_M := epi_comp _ _; have _ : Epi (schemeTensorMap q_M q_M) := epi_schemeTensorMap _ _
  apply (cancel_epi (e_src.hom ≫ schemeTensorMap q_M q_M)).mp
  refine formalBiprodHom_ext D hproj sys (T.r₁ * T.r₁) (T.m₁ + T.m₁) fun n => ?_
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map (swapTensor _ _)),
    ← CategoryTheory.Functor.map_comp, mul_comm_pullback_of_compat (powerSeriesToTruncImm D n)
      (formalModulePullbackIso D hproj sys n) (formalMul D hproj sys)
      (pushforwardStructureSheafMul (sys.defAt n).cover.toHom) (formalMul_pullback D hproj sys n)
      (pushforwardStructureSheafMul_comm (sys.defAt n).cover.toHom)]

set_option backward.isDefEq.respectTransparency false in
/-- Associativity of `formalMul` as a morphism identity on `formalModule`. -/
theorem formalMul_assoc_hom :
    schemeTensorMap (formalMul D hproj sys) (𝟙 (formalModule D hproj sys)) ≫ formalMul D hproj sys =
      tensorAssocHom (formalModule D hproj sys) (formalModule D hproj sys) (formalModule D hproj sys) ≫
        schemeTensorMap (𝟙 (formalModule D hproj sys)) (formalMul D hproj sys) ≫ formalMul D hproj sys := by
  let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
  let q_M := cokernel.π (formalPresMap D hproj sys) ≫ (formalComparison D hproj sys).hom
  let e2 := isoBiprodTensorTwist D hproj (PowerSeries k) T.r₁ T.r₁ T.m₁ T.m₁
  let e3 := isoBiprodTensorTwist D hproj (PowerSeries k) (T.r₁ * T.r₁) T.r₁ (T.m₁ + T.m₁) T.m₁
  have _ : Epi (formalComparison D hproj sys).hom := IsIso.epi_of_iso _
  have _ : Epi q_M := epi_comp _ _; have _ : Epi (schemeTensorMap q_M q_M) := epi_schemeTensorMap _ _
  have _ : Epi (schemeTensorMap (schemeTensorMap q_M q_M) q_M) := epi_schemeTensorMap _ _
  let B1 := biproductMod T.r₁ (twistAt D hproj (PowerSeries k) (-T.m₁))
  let q_3 := e3.hom ≫ schemeTensorMap e2.hom (𝟙 B1) ≫ schemeTensorMap (schemeTensorMap q_M q_M) q_M
  have _ : Epi (schemeTensorMap e2.hom (𝟙 B1)) := epi_schemeTensorMap e2.hom (𝟙 _)
  have _ : Epi (schemeTensorMap e2.hom (𝟙 B1) ≫
      schemeTensorMap (schemeTensorMap q_M q_M) q_M) := epi_comp _ _
  have _ : Epi q_3 := epi_comp _ _; apply (cancel_epi q_3).mp
  refine formalBiprodHom_ext D hproj sys ((T.r₁ * T.r₁) * T.r₁) ((T.m₁ + T.m₁) + T.m₁) fun n => ?_
  let PB := Scheme.Modules.pullback (powerSeriesToTruncImm D n)
  let e_n := twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) ((T.r₁ * T.r₁) * T.r₁)
    (-((T.m₁ + T.m₁) + T.m₁))
  let e_M := (formalModulePullbackIso D hproj sys n).hom
  let hcompat := mul_assoc_pullback_of_compat (powerSeriesToTruncImm D n)
    (formalModulePullbackIso D hproj sys n) (formalMul D hproj sys)
    (pushforwardStructureSheafMul (sys.defAt n).cover.toHom) (formalMul_pullback D hproj sys n)
    (pushforwardStructureSheafMul_assoc (sys.defAt n).cover.toHom)
  exact (congrArg (e_n.inv ≫ ·) ((congrArg (· ≫ e_M) (PB.map_comp q_3 _)).trans
    ((Category.assoc _ _ _).trans (congrArg (PB.map q_3 ≫ ·) hcompat)))).trans
    (congrArg (e_n.inv ≫ ·) ((congrArg (· ≫ e_M) (PB.map_comp q_3 _)).trans (Category.assoc _ _ _)).symm)

set_option backward.isDefEq.respectTransparency false in
theorem oneAt_mulAt (O : (constCurve D (PowerSeries k)).toScheme.Opens)
    (a : Γ(formalModule D hproj sys, O)) : mulAt D hproj sys O (oneAt D hproj sys O) a = a := by
  let M := formalModule D hproj sys
  have h := congrArg (fun f : M ⟶ M => (f.val.app (op O)).hom a) (formalMul_one_left_hom D hproj sys)
  have h1 := (congrArg ((schemeTensorMap (formalUnit D hproj sys) (𝟙 M)).val.app (op O)).hom
      (unitTensorLeftInv_apply M (op O) a)).trans
    (schemeTensorMap_tmul (formalUnit D hproj sys) (𝟙 M) (op O)
      (1 : Γ((constCurve D (PowerSeries k)).toScheme, O)) a)
  exact (congrArg ((formalMul D hproj sys).val.app (op O)).hom h1).symm.trans h

set_option backward.isDefEq.respectTransparency false in
theorem mulAt_comm (O : (constCurve D (PowerSeries k)).toScheme.Opens)
    (a b : Γ(formalModule D hproj sys, O)) : mulAt D hproj sys O a b = mulAt D hproj sys O b a := by
  let M := formalModule D hproj sys
  have h := congrArg (fun f : schemeTensor M M ⟶ M => (f.val.app (op O)).hom (toTensorSheafSection
    (constCurve D (PowerSeries k)).toScheme.toRingedSpace M M (op O) (a ⊗ₜ b)))
    (formalMul_comm_hom D hproj sys)
  change ((formalMul D hproj sys).val.app (op O)).hom (((swapTensor M M).val.app (op O)).hom _) = _ at h
  rw [swapTensor_tmul] at h; exact h.symm

set_option backward.isDefEq.respectTransparency false in
theorem mulAt_oneAt (O : (constCurve D (PowerSeries k)).toScheme.Opens)
    (a : Γ(formalModule D hproj sys, O)) : mulAt D hproj sys O a (oneAt D hproj sys O) = a :=
  (mulAt_comm D hproj sys O a (oneAt D hproj sys O)).trans (oneAt_mulAt D hproj sys O a)

set_option backward.isDefEq.respectTransparency false in
theorem mulAt_assoc (O : (constCurve D (PowerSeries k)).toScheme.Opens)
    (a b c : Γ(formalModule D hproj sys, O)) : mulAt D hproj sys O (mulAt D hproj sys O a b) c =
      mulAt D hproj sys O a (mulAt D hproj sys O b c) := by
  let M := formalModule D hproj sys
  have h := congrArg (fun f : schemeTensor (schemeTensor M M) M ⟶ M => (f.val.app (op O)).hom
    (toTensorSheafSection (constCurve D (PowerSeries k)).toScheme.toRingedSpace (schemeTensor M M) M
      (op O) (toTensorSheafSection (constCurve D (PowerSeries k)).toScheme.toRingedSpace M M (op O)
        (a ⊗ₜ b) ⊗ₜ c))) (formalMul_assoc_hom D hproj sys)
  change ((formalMul D hproj sys).val.app (op O)).hom (((schemeTensorMap (formalMul D hproj sys)
      (𝟙 M)).val.app (op O)).hom _) = ((formalMul D hproj sys).val.app (op O)).hom
    (((schemeTensorMap (𝟙 M) (formalMul D hproj sys)).val.app (op O)).hom
      (((tensorAssocHom M M M).val.app (op O)).hom _)) at h
  rw [schemeTensorMap_tmul, tensorAssocHom_tmul, schemeTensorMap_tmul] at h; exact h

/-- Associativity of `mulAt` on any affine chart `W_U = constCurveToCurve⁻¹ U.1`. -/
theorem formalMul_assoc_chart (U : D.toScheme.affineOpens)
    (a b c : Γ(formalModule D hproj sys, constCurveToCurve D (PowerSeries k) ⁻¹ᵁ U.1)) :
    mulAt D hproj sys _ (mulAt D hproj sys _ a b) c =
      mulAt D hproj sys _ a (mulAt D hproj sys _ b c) := mulAt_assoc D hproj sys _ a b c

/-- Commutativity of `mulAt` on any affine chart `W_U = constCurveToCurve⁻¹ U.1`. -/
theorem formalMul_comm_chart (U : D.toScheme.affineOpens)
    (a b : Γ(formalModule D hproj sys, constCurveToCurve D (PowerSeries k) ⁻¹ᵁ U.1)) :
    mulAt D hproj sys _ a b = mulAt D hproj sys _ b a := mulAt_comm D hproj sys _ a b

/-- Left unitality of `mulAt` with `oneAt` on any affine chart `W_U = constCurveToCurve⁻¹ U.1`. -/
theorem formalMul_one_left_chart (U : D.toScheme.affineOpens)
    (a : Γ(formalModule D hproj sys, constCurveToCurve D (PowerSeries k) ⁻¹ᵁ U.1)) :
    mulAt D hproj sys _ (oneAt D hproj sys _) a = a := oneAt_mulAt D hproj sys _ a

/-- Right unitality of `mulAt` with `oneAt` on any affine chart `W_U = constCurveToCurve⁻¹ U.1`. -/
theorem formalMul_one_right_chart (U : D.toScheme.affineOpens)
    (a : Γ(formalModule D hproj sys, constCurveToCurve D (PowerSeries k) ⁻¹ᵁ U.1)) :
    mulAt D hproj sys _ a (oneAt D hproj sys _) = a := mulAt_oneAt D hproj sys _ a

/-- Section equality on an affine chart `W_U` detected by all level-`n` reductions. -/
theorem formalChart_eq_of_forall_level (U : D.toScheme.affineOpens)
    (a b : Γ(formalModule D hproj sys, constCurveToCurve D (PowerSeries k) ⁻¹ᵁ U.1)) (h : ∀ n : ℕ,
      formalModuleLevelSectionMap D hproj sys n (constCurveToCurve D (PowerSeries k) ⁻¹ᵁ U.1) a =
      formalModuleLevelSectionMap D hproj sys n (constCurveToCurve D (PowerSeries k) ⁻¹ᵁ U.1) b) : a = b :=
  sub_eq_zero.mp (formalModule_sections_eq_zero_of_forall_level D hproj sys U (a - b) fun n => by
    rw [map_sub, h n, sub_self])

end FormalMulAlgebraAxioms

section FormalAlgebraSheafConstruction

variable {k : Type u} [Field k] (D : SmoothCurve k)
variable (hproj : Stacks.HProjective.IsHProjective D.str)
variable {C : SmoothCurve k} {π : CurveCover k C D} (sys : CompatibleFormalSystem π)

set_option warn.classDefReducibility false in
/-- Commutative ring structure on sections `Γ(formalModule D hproj sys, O)` over any open `O`. -/
def formalSectionsCommRing (O : (constCurve D (PowerSeries k)).toScheme.Opens) :
    CommRing Γ(formalModule D hproj sys, O) := @CommRing.ofMinimalAxioms Γ(formalModule D hproj sys, O) _
    ⟨mulAt D hproj sys O⟩ _ _ ⟨oneAt D hproj sys O⟩ add_assoc zero_add neg_add_cancel
    (mulAt_assoc D hproj sys O) (mulAt_comm D hproj sys O) (oneAt_mulAt D hproj sys O)
    (mulAt_add_right D hproj sys O)

/-- Evaluation of `PresheafOfModules.map (𝟙 U)` on sections. -/
theorem presheafOfModules_map_id_apply {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ RingCat.{u}}
    (M : PresheafOfModules.{u} R) (U : Cᵒᵖ) (x : M.obj U) : (M.map (𝟙 U)).hom x = x := by
  rw [M.map_id]; rfl

/-- Box wrapping a sectionwise `CommRing` instance without registering a local typeclass. -/
structure SectionRingBox (α : Type u) where inst : CommRing α

/-- Morphism in `CommRingCat` between `@CommRingCat.of α rα` and `@CommRingCat.of β rβ`. -/
def mkCommRingHom {α β : Type u} (rα : CommRing α) (rβ : CommRing β) (f : α → β)
    (h0 : f rα.toZero.zero = rβ.toZero.zero)
    (ha : ∀ x y, f (rα.toAdd.add x y) = rβ.toAdd.add (f x) (f y))
    (h1 : f rα.toOne.one = rβ.toOne.one) (hm : ∀ x y, f (rα.toMul.mul x y) = rβ.toMul.mul (f x) (f y)) :
    @CommRingCat.of α rα ⟶ @CommRingCat.of β rβ :=
  @CommRingCat.ofHom α β rα rβ { toFun := f, map_zero' := h0, map_add' := ha, map_one' := h1, map_mul' := hm }

/-- Commutative-ring presheaf built from an `𝒪_X`-module equipped with sectionwise ring ops. -/
def commRingPresheafOfSections {X : TopCat.{u}} {R : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    (M : PresheafOfModules.{u} R) (ringBox : ∀ U : (Opens X)ᵒᵖ, SectionRingBox (M.obj U))
    (hzero : ∀ U, (ringBox U).inst.toZero.zero = (0 : M.obj U))
    (hadd : ∀ U (x y : M.obj U), (ringBox U).inst.toAdd.add x y = x + y)
    (hone : ∀ {U V} (i : U ⟶ V), (M.map i).hom (ringBox U).inst.toOne.one = (ringBox V).inst.toOne.one)
    (hmul : ∀ {U V} (i : U ⟶ V) (x y : M.obj U), (M.map i).hom ((ringBox U).inst.toMul.mul x y) =
      (ringBox V).inst.toMul.mul ((M.map i).hom x) ((M.map i).hom y)) : X.Presheaf CommRingCat.{u} where
  obj U := @CommRingCat.of (M.obj U) (ringBox U).inst
  map {U V} i := mkCommRingHom (ringBox U).inst (ringBox V).inst (M.map i).hom
    ((congrArg (M.map i).hom (hzero U)).trans ((map_zero (M.map i).hom).trans (hzero V).symm))
    (fun x y => (congrArg (M.map i).hom (hadd U x y)).trans
      ((map_add (M.map i).hom x y).trans (hadd V _ _).symm)) (hone i) (hmul i)
  map_id U := CommRingCat.hom_ext <| RingHom.ext fun x => presheafOfModules_map_id_apply M U x
  map_comp i j := CommRingCat.hom_ext <| RingHom.ext fun x => PresheafOfModules.map_comp_apply M i j x

/-- The presheaf of commutative rings underlying `formalAlgebraSheaf`. -/
def formalAlgebraRingPresheaf :
    (constCurve D (PowerSeries k)).toScheme.toTopCat.Presheaf CommRingCat.{u} :=
  commRingPresheafOfSections (formalModule D hproj sys).val
    (fun U => ⟨formalSectionsCommRing D hproj sys U.unop⟩) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun i => oneAt_res D hproj sys i.unop.le) (fun i x y => mulAt_res D hproj sys i.unop.le x y)

/-- Commutative ring sheaf `formalAlgebraRingSheaf` on `(constCurve D (PowerSeries k)).toScheme`. -/
def formalAlgebraRingSheaf :
    TopCat.Sheaf CommRingCat.{u} (constCurve D (PowerSeries k)).toScheme.toTopCat where
  obj := formalAlgebraRingPresheaf D hproj sys
  property := (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) _).mpr
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).mp
      (formalModule D hproj sys).isSheaf)

set_option backward.isDefEq.respectTransparency false in
/-- Structure homomorphism `𝒪_{D_inf} ⟶ formalAlgebraRingSheaf` sending `r ↦ r • oneAt`. -/
def formalAlgebraStructureHom :
    (constCurve D (PowerSeries k)).toScheme.sheaf ⟶ formalAlgebraRingSheaf D hproj sys where
  hom := {
    app := fun U =>
      let R_U := Γ((constCurve D (PowerSeries k)).toScheme, U.unop)
      mkCommRingHom (α := R_U) inferInstance (formalSectionsCommRing D hproj sys U.unop)
        (fun (r : R_U) => r • oneAt D hproj sys U.unop)
        (zero_smul R_U _) (fun (r s : R_U) => add_smul r s _) (one_smul R_U _) (fun (r s : R_U) => by
          change (r * s) • oneAt D hproj sys U.unop = mulAt D hproj sys U.unop
            (r • oneAt D hproj sys U.unop) (s • oneAt D hproj sys U.unop)
          rw [mulAt_smul_left, mulAt_smul_right, oneAt_mulAt, mul_smul])
    naturality := fun {U V} i => CommRingCat.hom_ext <| RingHom.ext
        fun (r : Γ((constCurve D (PowerSeries k)).toScheme, U.unop)) => by
      have hm := ((formalModule D hproj sys).val.map i).hom.map_smul r (oneAt D hproj sys U.unop)
      let rV : Γ((constCurve D (PowerSeries k)).toScheme, V.unop) :=
        ((constCurve D (PowerSeries k)).toScheme.presheaf.map i).hom r
      change rV • oneAt D hproj sys V.unop =
        ((formalModule D hproj sys).val.map i).hom (r • oneAt D hproj sys U.unop)
      exact (congrArg (fun x : Γ(formalModule D hproj sys, V.unop) => rV • x)
        (oneAt_res D hproj sys i.unop.le).symm).trans hm.symm }

/-- The formal algebra sheaf `𝒜_inf` on `(constCurve D (PowerSeries k)).toScheme`. -/
def formalAlgebraSheaf : AlgebraSheaf (constCurve D (PowerSeries k)).toScheme :=
  Under.mk (Y := formalAlgebraRingSheaf D hproj sys) (formalAlgebraStructureHom D hproj sys)

theorem smul_oneAt_mulAt (O : (constCurve D (PowerSeries k)).toScheme.Opens)
    (r : Γ((constCurve D (PowerSeries k)).toScheme, O)) (x : Γ(formalModule D hproj sys, O)) :
    mulAt D hproj sys O (r • oneAt D hproj sys O) x = r • x := by rw [mulAt_smul_left, oneAt_mulAt]

set_option backward.isDefEq.respectTransparency false in
/-- Generic `𝒪_X`-module isomorphism identifying `AlgebraSheaf.underlyingModule` of an algebra
sheaf built with `commRingPresheafOfSections` with `M`. -/
def underlyingModuleIsoOfRingPresheaf {X : Scheme.{u}} (M : X.Modules)
    (ringBox : ∀ U : X.Opensᵒᵖ, SectionRingBox (M.val.obj U))
    (hzero : ∀ U, (ringBox U).inst.toZero.zero = (0 : M.val.obj U))
    (hadd : ∀ U (x y : M.val.obj U), (ringBox U).inst.toAdd.add x y = x + y)
    (hone : ∀ {U V} (i : U ⟶ V), (M.val.map i).hom (ringBox U).inst.toOne.one = (ringBox V).inst.toOne.one)
    (hmul : ∀ {U V} (i : U ⟶ V) (x y : M.val.obj U), (M.val.map i).hom ((ringBox U).inst.toMul.mul x y) =
      (ringBox V).inst.toMul.mul ((M.val.map i).hom x) ((M.val.map i).hom y))
    (hsh : TopCat.Presheaf.IsSheaf (commRingPresheafOfSections M.val ringBox hzero hadd hone hmul))
    (strHom : X.sheaf ⟶ ⟨commRingPresheafOfSections M.val ringBox hzero hadd hone hmul, hsh⟩)
    (hsmul : ∀ (U : X.Opensᵒᵖ) (r : Γ(X, U.unop)) (x : Γ(M, U.unop)),
      (ringBox U).inst.toMul.mul ((strHom.hom.app U).hom r) x = r • x) :
    AlgebraSheaf.underlyingModule (Under.mk (Y :=
      ⟨commRingPresheafOfSections M.val ringBox hzero hadd hone hmul, hsh⟩) strHom) ≅ M :=
  let A : AlgebraSheaf X :=
    Under.mk (Y := ⟨commRingPresheafOfSections M.val ringBox hzero hadd hone hmul, hsh⟩) strHom
  { hom := ⟨{
      app := fun U => ModuleCat.ofHom (X := (AlgebraSheaf.underlyingModule A).val.obj U) (Y := M.val.obj U)
        { toFun := fun x => x
          map_add' := fun x y => hadd U x y
          map_smul' := fun r x => hsmul U r x }
      naturality := fun {_ _} _ => ModuleCat.hom_ext <| LinearMap.ext fun _ => rfl }⟩
    inv := ⟨{
      app := fun U => ModuleCat.ofHom (X := M.val.obj U) (Y := (AlgebraSheaf.underlyingModule A).val.obj U)
        { toFun := fun x => x
          map_add' := fun x y => (hadd U x y).symm
          map_smul' := fun r x => (hsmul U r x).symm }
      naturality := fun {_ _} _ => ModuleCat.hom_ext <| LinearMap.ext fun _ => rfl }⟩
    hom_inv_id := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun _ =>
      ModuleCat.hom_ext <| LinearMap.ext fun _ => rfl
    inv_hom_id := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun _ =>
      ModuleCat.hom_ext <| LinearMap.ext fun _ => rfl }

set_option backward.isDefEq.respectTransparency false in
/-- Canonical `𝒪_{D_inf}`-module isomorphism
`AlgebraSheaf.underlyingModule formalAlgebraSheaf ≅ formalModule`. -/
def formalAlgebraSheaf_underlyingModuleIso :
    AlgebraSheaf.underlyingModule (formalAlgebraSheaf D hproj sys) ≅ formalModule D hproj sys :=
  underlyingModuleIsoOfRingPresheaf (formalModule D hproj sys)
    (fun U => ⟨formalSectionsCommRing D hproj sys U.unop⟩) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun i => oneAt_res D hproj sys i.unop.le) (fun i x y => mulAt_res D hproj sys i.unop.le x y)
    (formalAlgebraRingSheaf D hproj sys).property (formalAlgebraStructureHom D hproj sys)
    fun U r x => smul_oneAt_mulAt D hproj sys U.unop r x

/-- `formalAlgebraSheaf` is quasi-coherent on `(constCurve D (PowerSeries k)).toScheme`. -/
instance isQuasicoherent_formalAlgebraSheaf : (formalAlgebraSheaf D hproj sys).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent (constCurve D (PowerSeries k)).toScheme.ringCatSheaf).prop_of_iso
    (formalAlgebraSheaf_underlyingModuleIso D hproj sys).symm (isQuasicoherent_formalModule D hproj sys)

/-- `AlgebraSheaf.underlyingModule (formalAlgebraSheaf ...)` is finite locally free of rank `π.deg`. -/
theorem isFiniteLocallyFreeOfRank_formalAlgebraSheaf : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (AlgebraSheaf.underlyingModule (formalAlgebraSheaf D hproj sys)) π.deg :=
  SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso (formalAlgebraSheaf_underlyingModuleIso D hproj sys).symm
    (isFiniteLocallyFreeOfRank_formalModule D hproj sys)

end FormalAlgebraSheafConstruction

section LevelNReductionAndPushout

variable {k : Type u} [Field k] (D : SmoothCurve k)
variable (hproj : Stacks.HProjective.IsHProjective D.str)
variable {C : SmoothCurve k} {π : CurveCover k C D} (sys : CompatibleFormalSystem π)

set_option backward.isDefEq.respectTransparency false in
private theorem formalUnit_comp_levelSectionHom (n : ℕ) :
    formalUnit D hproj sys ≫ formalModuleLevelSectionHom D hproj sys n =
      structureUnitHom ((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n) :=
  unit_comp_homEquiv_structureUnit (sys.defAt n).cover.toHom (powerSeriesToTruncImm D n)
    (formalModulePullbackIso D hproj sys n) (formalUnit D hproj sys)
    (by rw [pullbackUnitIso_inv]; exact formalUnit_pullback D hproj sys n)

set_option backward.isDefEq.respectTransparency false in
/-- `formalModuleLevelSectionMap` sends `oneAt` to `1`. -/
theorem formalModuleLevelSectionMap_one (n : ℕ) (O : (constCurve D (PowerSeries k)).toScheme.Opens) :
    formalModuleLevelSectionMap D hproj sys n O (oneAt D hproj sys O) =
      (1 : Γ((sys.defAt n).C_A.toScheme,
        (sys.defAt n).cover.toHom ⁻¹ᵁ (powerSeriesToTruncImm D n ⁻¹ᵁ O))) :=
  (congrArg (fun φ => (φ.val.app (op O)).hom (1 : Γ((constCurve D (PowerSeries k)).toScheme, O)))
    (formalUnit_comp_levelSectionHom D hproj sys n)).trans
    (map_one (((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n).app O).hom)

set_option backward.isDefEq.respectTransparency false in
/-- `formalModuleLevelSectionMap` preserves `mulAt`. -/
theorem formalModuleLevelSectionMap_mul (n : ℕ) (O : (constCurve D (PowerSeries k)).toScheme.Opens)
    (a b : Γ(formalModule D hproj sys, O)) :
    formalModuleLevelSectionMap D hproj sys n O (mulAt D hproj sys O a b) =
      (let a' : Γ((sys.defAt n).C_A.toScheme,
          (sys.defAt n).cover.toHom ⁻¹ᵁ (powerSeriesToTruncImm D n ⁻¹ᵁ O)) :=
          formalModuleLevelSectionMap D hproj sys n O a
        let b' : Γ((sys.defAt n).C_A.toScheme,
          (sys.defAt n).cover.toHom ⁻¹ᵁ (powerSeriesToTruncImm D n ⁻¹ᵁ O)) :=
          formalModuleLevelSectionMap D hproj sys n O b
        a' * b') := by
  let p_n := powerSeriesToTruncImm D n
  exact (mul_comp_homEquiv_tmul_of_compat p_n (formalModulePullbackIso D hproj sys n)
    (formalMul D hproj sys) (pushforwardStructureSheafMul (sys.defAt n).cover.toHom)
    (formalMul_pullback D hproj sys n) O a b).trans (pushforwardStructureSheafMul_tmul _
    (op (p_n ⁻¹ᵁ O)) (formalModuleLevelSectionMap D hproj sys n O a)
    (formalModuleLevelSectionMap D hproj sys n O b))

set_option backward.isDefEq.respectTransparency false in
/-- Level-`n` morphism `formalAlgebraSheaf ⟶ pushforwardAlgebra (cover ≫ powerSeriesToTruncImm)`
in `AlgebraSheaf (constCurve D (PowerSeries k)).toScheme`. -/
def formalAlgebraLevelHom (n : ℕ) : formalAlgebraSheaf D hproj sys ⟶
    pushforwardAlgebra ((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n) := Under.homMk
  { hom := {
      app := fun U => mkCommRingHom (formalSectionsCommRing D hproj sys U.unop) inferInstance
        (formalModuleLevelSectionMap D hproj sys n U.unop) (map_zero _) (fun a b => map_add _ a b)
        (formalModuleLevelSectionMap_one D hproj sys n U.unop)
        (fun a b => formalModuleLevelSectionMap_mul D hproj sys n U.unop a b)
      naturality := fun {_ _} i => CommRingCat.hom_ext <| RingHom.ext fun a =>
        PresheafOfModules.naturality_apply (formalModuleLevelSectionHom D hproj sys n).val i a } }
  (CategoryTheory.InducedCategory.hom_ext <| NatTrans.ext <| funext fun U =>
    CommRingCat.hom_ext <| RingHom.ext fun (r : Γ((constCurve D (PowerSeries k)).toScheme, U.unop)) => by
      change formalModuleLevelSectionMap D hproj sys n U.unop (r • oneAt D hproj sys U.unop) =
        (((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n).app U.unop).hom r
      rw [map_smul, formalModuleLevelSectionMap_one D hproj sys n U.unop]
      let y : Γ((sys.defAt n).C_A.toScheme,
          (sys.defAt n).cover.toHom ⁻¹ᵁ (powerSeriesToTruncImm D n ⁻¹ᵁ U.unop)) :=
        (((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n).app U.unop).hom r
      change y * 1 = y; exact mul_one y)

private theorem isPushout_commRingCat_of_surjective {R A R' B : CommRingCat.{u}} (α : R ⟶ A)
    (p : R ⟶ R') (q : A ⟶ B) (β : R' ⟶ B) (hw : α ≫ q = p ≫ β) (hp : Function.Surjective p.hom)
    (hq : Function.Surjective q.hom) (hker : RingHom.ker q.hom ≤ Ideal.map α.hom (RingHom.ker p.hom)) :
    IsPushout α p q β := by
  refine IsPushout.of_isColimit' ⟨hw⟩ (PushoutCocone.isColimitAux' _ fun s => ?_)
  have hwd : ∀ a₁ a₂ : A, q.hom a₁ = q.hom a₂ → s.inl.hom a₁ = s.inl.hom a₂ := fun a₁ a₂ hqeq => by
    have hker_u : Ideal.map α.hom (RingHom.ker p.hom) ≤ RingHom.ker s.inl.hom := by
      rw [Ideal.map_le_iff_le_comap]; intro r hr
      have hs := congrArg (fun k : R ⟶ s.pt => k.hom r) s.condition
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply,
        RingHom.mem_ker.mp hr, map_zero] at hs; exact hs
    exact sub_eq_zero.mp (by rw [← map_sub]; exact RingHom.mem_ker.mp (hker_u (hker
      (RingHom.mem_ker.mpr (by rw [map_sub, hqeq, sub_self])))))
  let f : B →+* s.pt :=
    { toFun := fun b => s.inl.hom (hq b).choose
      map_one' := hwd _ 1 ((hq 1).choose_spec.trans (map_one q.hom).symm) ▸ map_one s.inl.hom
      map_zero' := hwd _ 0 ((hq 0).choose_spec.trans (map_zero q.hom).symm) ▸ map_zero s.inl.hom
      map_add' := fun b₁ b₂ => (hwd _ ((hq b₁).choose + (hq b₂).choose) (by
        rw [(hq (b₁ + b₂)).choose_spec, map_add, (hq b₁).choose_spec, (hq b₂).choose_spec])).trans
        (map_add s.inl.hom _ _)
      map_mul' := fun b₁ b₂ => (hwd _ ((hq b₁).choose * (hq b₂).choose) (by
        rw [(hq (b₁ * b₂)).choose_spec, map_mul, (hq b₁).choose_spec, (hq b₂).choose_spec])).trans
        (map_mul s.inl.hom _ _) }
  refine ⟨CommRingCat.ofHom f,
    CommRingCat.hom_ext <| RingHom.ext fun a => hwd _ a (hq (q.hom a)).choose_spec, ?_, ?_⟩
  · refine CommRingCat.hom_ext <| RingHom.ext fun r' => ?_; obtain ⟨r, rfl⟩ := hp r'
    change s.inl.hom (hq (β.hom (p.hom r))).choose = s.inr.hom (p.hom r)
    have hqeq : q.hom (α.hom r) = β.hom (p.hom r) := congrArg (fun k : R ⟶ B => k.hom r) hw
    exact (hwd _ (α.hom r) ((hq _).choose_spec.trans hqeq.symm)).trans
      (congrArg (fun k : R ⟶ s.pt => k.hom r) s.condition)
  · intro m hm _; refine CommRingCat.hom_ext <| RingHom.ext fun b => ?_; obtain ⟨a, rfl⟩ := hq b
    exact (congrArg (fun k : A ⟶ s.pt => k.hom a) hm).trans (hwd _ a (hq (q.hom a)).choose_spec).symm

private theorem level_kernel_mem_smul (n : ℕ) (W : (constCurve D (PowerSeries k)).toScheme.affineOpens) :
    ((constCurve D (PowerSeries k)).toScheme.presheaf.map
        (homOfLE (le_top : W.1 ≤ ⊤)).op).hom (powerSeriesGlobalVar D 0) ^ (n + 1) ∈
      RingHom.ker ((powerSeriesToTruncImm D n).app W.1).hom := by
  rw [RingHom.mem_ker, mem_ker_powerSeriesToTruncImm_app D n W, ← map_pow,
    powerSeriesGlobalVar_eq_pow D n]; exact Ideal.subset_span rfl

private theorem mem_idealMap_ker_of_smul_induction {R : Type u} [CommRing R] {A : CommRingCat.{u}}
    (f : R →+* A) {M : Type u} [AddCommGroup M] [Module R M]
    (toA : M → A) (hadd : ∀ x y : M, toA (x + y) = toA x + toA y)
    (hsmul : ∀ (r : R) (x : M), f r * toA x = toA (r • x))
    {J K : Ideal R} (hJK : J ≤ K) {a : M} (hmem : a ∈ J • (⊤ : Submodule R M)) :
    toA a ∈ Ideal.map f K :=
  Ideal.map_mono hJK <| Submodule.smul_induction_on (p := fun x : M => toA x ∈ Ideal.map f J) hmem
    (fun r hr x _ => by rw [← hsmul]; exact Ideal.mul_mem_right (toA x) _ (Ideal.mem_map_of_mem f hr))
    (fun x y hx hy => by rw [hadd]; exact Ideal.add_mem _ hx hy)

set_option backward.isDefEq.respectTransparency false in
private theorem mem_idealMap_ker_of_levelSectionMap_eq_zero (n : ℕ)
    (W : (constCurve D (PowerSeries k)).toScheme.affineOpens) {a : Γ(formalModule D hproj sys, W.1)}
    (ha : formalModuleLevelSectionMap D hproj sys n W.1 a = 0) :
    (a : (formalAlgebraSheaf D hproj sys).right.obj.obj (op W.1)) ∈
      Ideal.map ((formalAlgebraSheaf D hproj sys).hom.hom.app (op W.1)).hom
        (RingHom.ker ((powerSeriesToTruncImm D n).app W.1).hom) := by
  have hmem := (ker_formalModuleLevelSectionMap D hproj sys n W a).mp ha
  rw [← Submodule.ideal_span_singleton_smul] at hmem
  exact mem_idealMap_ker_of_smul_induction (R := Γ((constCurve D (PowerSeries k)).toScheme, W.1))
    (A := (formalAlgebraSheaf D hproj sys).right.obj.obj (op W.1))
    (M := Γ(formalModule D hproj sys, W.1))
    ((formalAlgebraSheaf D hproj sys).hom.hom.app (op W.1)).hom (fun y => y) (fun _ _ => rfl)
    (fun r x => by
      change mulAt D hproj sys W.1 (r • oneAt D hproj sys W.1) x = r • x
      exact smul_oneAt_mulAt D hproj sys W.1 r x)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (level_kernel_mem_smul D n W))) hmem

set_option backward.isDefEq.respectTransparency false in
/-- On every affine open `W` of `D_inf`, the level-`n` section square of `formalAlgebraSheaf`
is a pushout square in `CommRingCat`. -/
theorem formalAlgebraSheaf_isPushout_level (n : ℕ)
    (W : (constCurve D (PowerSeries k)).toScheme.affineOpens) :
    IsPushout ((formalAlgebraSheaf D hproj sys).hom.hom.app (op W.1))
      ((powerSeriesToTruncImm D n).app W.1) ((formalAlgebraLevelHom D hproj sys n).right.hom.app (op W.1))
      ((sys.defAt n).cover.toHom.app (powerSeriesToTruncImm D n ⁻¹ᵁ W.1)) := by
  let D_inf := (constCurve D (PowerSeries k)).toScheme; let p_n := powerSeriesToTruncImm D n
  have hw := congrArg (fun φ : D_inf.sheaf ⟶ (pushforwardAlgebra
      ((sys.defAt n).cover.toHom ≫ p_n)).right => φ.hom.app (op W.1))
    (Under.w (formalAlgebraLevelHom D hproj sys n))
  change ((formalAlgebraSheaf D hproj sys).hom.hom.app (op W.1)) ≫
      ((formalAlgebraLevelHom D hproj sys n).right.hom.app (op W.1)) =
    ((sys.defAt n).cover.toHom ≫ p_n).app W.1 at hw
  rw [Scheme.Hom.comp_app] at hw; exact isPushout_commRingCat_of_surjective _ _ _ _ hw
    (fun s => by change ∃ a, (p_n.app W.1).hom a = s; exact Scheme.Hom.app_surjective p_n W.1 W.2 s)
    (formalModule_level_section_surjective D hproj sys n W)
    fun _ ha => mem_idealMap_ker_of_levelSectionMap_eq_zero D hproj sys n W ha

set_option backward.isDefEq.respectTransparency false in
theorem stalkSheafPullbackIso_inv_naturality
    {X Y : TopCat.{u}} (f : X ⟶ Y) {F G : TopCat.Sheaf CommRingCat.{u} Y} (α : F ⟶ G) (x : X) :
    (Stacks.SheafifyStalk.stalkSheafPullbackIso CommRingCat.{u} f F x).inv ≫
        (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map
          ((TopCat.Sheaf.pullback CommRingCat.{u} f).map α).hom =
      (TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f x)).map α.hom ≫
        (Stacks.SheafifyStalk.stalkSheafPullbackIso CommRingCat.{u} f G x).inv := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f
  let S_fx := TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f x)
  let pfG := (TopCat.Sheaf.pullback CommRingCat.{u} f).obj G
  have hadj : adj.homEquiv F pfG ((TopCat.Sheaf.pullback CommRingCat.{u} f).map α) =
      α ≫ adj.unit.app G := (Adjunction.homEquiv_unit adj F pfG _).trans (adj.unit.naturality α).symm
  have hs := congrArg (fun k : F ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} f).obj pfG =>
    S_fx.map k.hom ≫ TopCat.Presheaf.stalkPushforward CommRingCat.{u} f pfG.presheaf x) hadj
  have hunit := congrArg (S_fx.map α.hom ≫ ·)
    (Stacks.SheafifyStalk.stalkSheafPullbackIso_inv_eq CommRingCat.{u} f G x)
  have hcomp : S_fx.map (α ≫ adj.unit.app G).hom ≫
      TopCat.Presheaf.stalkPushforward CommRingCat.{u} f pfG.presheaf x = S_fx.map α.hom ≫
      (S_fx.map (adj.unit.app G).hom ≫
        TopCat.Presheaf.stalkPushforward CommRingCat.{u} f pfG.presheaf x) :=
    (congrArg (· ≫ TopCat.Presheaf.stalkPushforward CommRingCat.{u} f pfG.presheaf x)
      (S_fx.map_comp α.hom (adj.unit.app G).hom)).trans (Category.assoc _ _ _)
  exact (Stacks.SheafifyStalk.stalkSheafPullbackIso_inv_comp CommRingCat.{u} f
    ((TopCat.Sheaf.pullback CommRingCat.{u} f).map α) x).trans (hs.trans (hcomp.trans hunit.symm))

set_option backward.isDefEq.respectTransparency false in
theorem stalkFunctor_pushforward_c_comp_stalkPushforward {X Y : Scheme.{u}} (f : X ⟶ Y) (t : X) :
    let p_c : Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj X.sheaf := ⟨f.c⟩
    (TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base t)).map p_c.hom ≫
        TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base X.sheaf.presheaf t = f.stalkMap t := by
  intro p_c; refine TopCat.Presheaf.stalk_hom_ext _ fun U ht => ?_; dsimp only [p_c]
  rw [← Category.assoc, TopCat.Presheaf.stalkFunctor_map_germ, Category.assoc]
  change f.c.app (op U) ≫ ((TopCat.Presheaf.pushforward CommRingCat.{u} f.base).obj
      X.sheaf.presheaf).germ U (f.base t) ht ≫
      TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base X.sheaf.presheaf t = _
  rw [TopCat.Presheaf.stalkPushforward_germ]; exact (Scheme.Hom.germ_stalkMap f U t ht).symm

private theorem surjective_stalk_of_isBasis {X : TopCat.{u}} {B : Set (Opens X)}
    (hB : Opens.IsBasis B) {F G : X.Presheaf CommRingCat.{u}} (α : F ⟶ G) (y : X)
    (hsurj : ∀ U ∈ B, Function.Surjective (α.app (op U)).hom) :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} y).map α).hom := by
  intro t
  obtain ⟨W₀, hxW, hW₀, s, hs⟩ := TopCat.Presheaf.exists_mem_germ_eq_of_isBasis hB G y t
  obtain ⟨a, ha⟩ := hsurj W₀ hW₀ s; refine ⟨F.germ W₀ y hxW a, ?_⟩
  change ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} y).map α) (F.germ W₀ y hxW a) = t
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]; exact (congrArg (G.germ W₀ y hxW) ha).trans hs

set_option backward.isDefEq.respectTransparency false in
theorem formalLevel_stalk_isPushout (n : ℕ) (t : (constCurve D (TruncPoly k n)).toScheme) :
    let p_n := powerSeriesToTruncImm D n
    let B_n := pushforwardAlgebra (sys.defAt n).cover.toHom
    let θ_n := formalAlgebraLevelHom D hproj sys n
    IsPushout ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (p_n.base t)).map
        (formalAlgebraSheaf D hproj sys).hom.hom) (p_n.stalkMap t)
      ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (p_n.base t)).map θ_n.right.hom ≫
        TopCat.Presheaf.stalkPushforward CommRingCat.{u} p_n.base B_n.right.presheaf t)
      ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} t).map B_n.hom.hom) := by
  let D_inf := (constCurve D (PowerSeries k)).toScheme; let D_n := (constCurve D (TruncPoly k n)).toScheme
  let p_n := powerSeriesToTruncImm D n; let A := formalAlgebraSheaf D hproj sys
  let B_n := pushforwardAlgebra (sys.defAt n).cover.toHom; let θ_n := formalAlgebraLevelHom D hproj sys n
  let S := TopCat.Presheaf.stalkFunctor CommRingCat.{u} (p_n.base t)
  let pf := (TopCat.Sheaf.pushforward CommRingCat.{u} p_n.base).obj
  let p_c : D_inf.sheaf ⟶ pf D_n.sheaf := ⟨p_n.c⟩
  let f_0 := S.map A.hom.hom; let g_0 := S.map p_c.hom; let f_1 := S.map θ_n.right.hom
  let g_1 := S.map ((TopCat.Sheaf.pushforward CommRingCat.{u} p_n.base).map B_n.hom).hom
  have hw_c : f_0 ≫ f_1 = g_0 ≫ g_1 :=
    (S.map_comp _ _).symm.trans ((congrArg (fun k : D_inf.sheaf ⟶ pf B_n.right => S.map k.hom)
      ((Under.w θ_n).trans
        (CategoryTheory.InducedCategory.hom_ext <| NatTrans.ext <| funext fun _ => rfl))).trans
      (S.map_comp _ _))
  have hp_surj := surjective_stalk_of_isBasis D_inf.isBasis_affineOpens p_c.hom (p_n.base t)
    fun W hW s => by change ∃ a, (p_n.app W).hom a = s; exact Scheme.Hom.app_surjective p_n W hW s
  have hq_surj := surjective_stalk_of_isBasis D_inf.isBasis_affineOpens θ_n.right.hom (p_n.base t)
    fun W hW => formalModule_level_section_surjective D hproj sys n ⟨W, hW⟩
  have hker_stalk : RingHom.ker f_1.hom ≤ Ideal.map f_0.hom (RingHom.ker g_0.hom) := by
    intro z hz; obtain ⟨U, hxU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq A.right.presheaf z
    have h0 : (pf B_n.right).presheaf.germ U (p_n.base t) hxU (θ_n.right.hom.app (op U) a) =
        (pf B_n.right).presheaf.germ U (p_n.base t) hxU 0 := by
      have hz' : f_1.hom (A.right.presheaf.germ U (p_n.base t) hxU a) = 0 := hz; rw [map_zero, ← hz']
      exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U (p_n.base t) hxU θ_n.right.hom a).symm
    obtain ⟨W₀, hxW, hW₀, hWU, _, heq⟩ := TopCat.Presheaf.germ_eq_of_isBasis
      D_inf.isBasis_affineOpens (pf B_n.right).presheaf (p_n.base t) hxU hxU h0
    rw [map_zero] at heq
    have ha_W : formalModuleLevelSectionMap D hproj sys n W₀
        ((A.right.obj.map (homOfLE hWU).op).hom a) = 0 :=
      (ConcreteCategory.congr_hom (θ_n.right.hom.naturality (homOfLE hWU).op) a).trans heq
    have ha_map := Ideal.mem_map_of_mem (A.right.presheaf.germ W₀ (p_n.base t) hxW).hom
      (mem_idealMap_ker_of_levelSectionMap_eq_zero D hproj sys n ⟨W₀, hW₀⟩ ha_W)
    have ha_map' : (A.right.presheaf.germ W₀ (p_n.base t) hxW).hom
          ((A.right.obj.map (homOfLE hWU).op).hom a) ∈
        Ideal.map ((A.right.presheaf.germ W₀ (p_n.base t) hxW).hom.comp
          ((formalAlgebraSheaf D hproj sys).hom.hom.app (op W₀)).hom)
          (RingHom.ker ((powerSeriesToTruncImm D n).app W₀).hom) :=
      Eq.mp (congrArg (fun J : Ideal _ => (A.right.presheaf.germ W₀ (p_n.base t) hxW).hom
        ((A.right.obj.map (homOfLE hWU).op).hom a) ∈ J) (Ideal.map_map _ _)) ha_map
    refine Eq.mp (congrArg (· ∈ Ideal.map f_0.hom (RingHom.ker g_0.hom))
      (A.right.presheaf.germ_res_apply (homOfLE hWU) (p_n.base t) hxW a)) ?_
    refine Ideal.map_le_iff_le_comap.mpr (fun r hr => ?_) ha_map'
    exact Eq.mp (congrArg (· ∈ Ideal.map f_0.hom (RingHom.ker g_0.hom))
      (TopCat.Presheaf.stalkFunctor_map_germ_apply W₀ (p_n.base t) hxW A.hom.hom r))
      (Ideal.mem_map_of_mem f_0.hom ((TopCat.Presheaf.stalkFunctor_map_germ_apply
        W₀ (p_n.base t) hxW p_c.hom r).trans ((congrArg ((pf D_n.sheaf).presheaf.germ
          W₀ (p_n.base t) hxW) (RingHom.mem_ker.mp hr)).trans (map_zero _))))
  let s_D := TopCat.Presheaf.stalkPushforward CommRingCat.{u} p_n.base D_n.sheaf.presheaf t
  let s_B := TopCat.Presheaf.stalkPushforward CommRingCat.{u} p_n.base B_n.right.presheaf t
  let _ : IsIso s_D := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    CommRingCat.{u} p_n.isClosedEmbedding.isInducing D_n.sheaf.presheaf t
  let _ : IsIso s_B := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    CommRingCat.{u} p_n.isClosedEmbedding.isInducing B_n.right.presheaf t
  exact (isPushout_commRingCat_of_surjective f_0 g_0 f_1 g_1 hw_c hp_surj hq_surj hker_stalk).of_iso
    (Iso.refl _) (Iso.refl _) (asIso s_D) (asIso s_B)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((stalkFunctor_pushforward_c_comp_stalkPushforward p_n t).trans (Category.id_comp _).symm)
    (Category.id_comp _).symm
    (Stacks.SheafifyStalk.stalkPushforward_naturality CommRingCat.{u} p_n.base B_n.hom.hom t)

def algebraPullbackIso_of_stalk_isPushout {X Y : Scheme.{u}} (p : X ⟶ Y)
    (A : AlgebraSheaf Y) (B : AlgebraSheaf X) (θ : A ⟶ (algebraPushforward p).obj B)
    (hstalk : ∀ t : X, IsPushout
      ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (p.base t)).map A.hom.hom) (p.stalkMap t)
      ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (p.base t)).map θ.right.hom ≫
        TopCat.Presheaf.stalkPushforward CommRingCat.{u} p.base B.right.presheaf t)
      ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} t).map B.hom.hom)) :
    (algebraPullback p).obj A ≅ B := by
  let ψ : (algebraPullback p).obj A ⟶ B := ((algebraPullbackPushforwardAdjunction p).homEquiv A B).symm θ
  have hstalk_iso : ∀ t : X, IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} t).map
      ψ.right.hom) := fun t => by
    let S_t := TopCat.Presheaf.stalkFunctor CommRingCat.{u} t
    let St := TopCat.Sheaf.forget CommRingCat.{u} X.toTopCat ⋙ S_t
    let _ : ∀ U : Opens X.toTopCat, Decidable (t ∈ U) := fun _ => Classical.dec _
    let _ : St.IsLeftAdjoint := (_root_.stalkSkyscraperSheafAdjunction
      (C := CommRingCat.{u}) (X := X.toTopCat) t).isLeftAdjoint
    let e_S := Stacks.SheafifyStalk.stalkSheafPullbackIso CommRingCat.{u} p.base Y.sheaf t
    let e_A := Stacks.SheafifyStalk.stalkSheafPullbackIso CommRingCat.{u} p.base A.right t
    have h_inv_S : e_S.inv ≫ S_t.map (AlgebraicGeometry.inverseImageStructureMap p).hom =
        p.stalkMap t :=
      ((Stacks.SheafifyStalk.stalkSheafPullbackIso_inv_comp CommRingCat.{u} p.base
        (AlgebraicGeometry.inverseImageStructureMap p) t).trans (congrArg (fun k : Y.sheaf ⟶
          (TopCat.Sheaf.pushforward CommRingCat.{u} p.base).obj X.sheaf =>
          (TopCat.Presheaf.stalkFunctor CommRingCat.{u} (p.base t)).map k.hom ≫
            TopCat.Presheaf.stalkPushforward CommRingCat.{u} p.base X.sheaf.presheaf t)
          (Equiv.apply_symm_apply _ _ : (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
            p.base).homEquiv Y.sheaf X.sheaf (AlgebraicGeometry.inverseImageStructureMap p) =
            ⟨p.c⟩))).trans (stalkFunctor_pushforward_c_comp_stalkPushforward p t)
    have h_alg_stalk := ((algebraPullback_isPushout p A).map St).of_iso' e_S.symm e_A.symm
      (Iso.refl _) (Iso.refl _) (stalkSheafPullbackIso_inv_naturality p.base A.hom t)
      (h_inv_S.trans (Category.comp_id _).symm) (Category.comp_id _).symm
      ((Category.id_comp _).trans (Category.comp_id _).symm)
    have h_B_stalk := hstalk t
    have h_inl : (e_A.inv ≫ S_t.map ((algebraPullbackMap p).app A).hom) ≫ S_t.map ψ.right.hom =
        (TopCat.Presheaf.stalkFunctor CommRingCat.{u} (p.base t)).map θ.right.hom ≫
          TopCat.Presheaf.stalkPushforward CommRingCat.{u} p.base B.right.presheaf t := by
      have h1 : (e_A.inv ≫ S_t.map ((algebraPullbackMap p).app A).hom) ≫ S_t.map ψ.right.hom =
          e_A.inv ≫ S_t.map (((algebraPullbackMap p).app A ≫ ψ.right).hom) :=
        (Category.assoc _ _ _).trans (congrArg (e_A.inv ≫ ·)
          (S_t.map_comp ((algebraPullbackMap p).app A).hom ψ.right.hom).symm)
      have h2 := Stacks.SheafifyStalk.stalkSheafPullbackIso_inv_comp CommRingCat.{u} p.base
        ((algebraPullbackMap p).app A ≫ ψ.right) t
      have h3 : (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} p.base).homEquiv
          A.right B.right ((algebraPullbackMap p).app A ≫ ψ.right) = θ.right := by
        change (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} p.base).homEquiv
          A.right B.right (Limits.pushout.inl _ _ ≫ ψ.right) = θ.right
        rw [← homEquiv_right p A B ψ]
        exact congrArg Under.Hom.right
          (((algebraPullbackPushforwardAdjunction p).homEquiv A B).apply_symm_apply θ)
      exact h1.trans (h2.trans (congrArg (fun k : A.right ⟶
        (TopCat.Sheaf.pushforward CommRingCat.{u} p.base).obj B.right =>
        (TopCat.Presheaf.stalkFunctor CommRingCat.{u} (p.base t)).map k.hom ≫
          TopCat.Presheaf.stalkPushforward CommRingCat.{u} p.base B.right.presheaf t) h3))
    have h_inr : (S_t.map ((algebraPullback p).obj A).hom.hom) ≫ S_t.map ψ.right.hom =
        S_t.map B.hom.hom := (S_t.map_comp ((algebraPullback p).obj A).hom.hom
      ψ.right.hom).symm.trans (congrArg (fun k : X.sheaf ⟶ B.right => S_t.map k.hom) (Under.w ψ))
    have heq : S_t.map ψ.right.hom = (h_alg_stalk.isoIsPushout _ _ h_B_stalk).hom :=
      h_alg_stalk.hom_ext (h_inl.trans (h_alg_stalk.inl_isoIsPushout_hom _ _ h_B_stalk).symm)
        (h_inr.trans (h_alg_stalk.inr_isoIsPushout_hom _ _ h_B_stalk).symm)
    exact heq ▸ (h_alg_stalk.isoIsPushout _ _ h_B_stalk).isIso_hom
  have hiso_right : IsIso ψ.right := by
    let _ : ∀ t : X.toTopCat, IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} t).map
      ψ.right.1) := hstalk_iso; exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso ψ.right
  exact Under.isoMk (@asIso _ _ _ _ ψ.right hiso_right) (Under.w ψ)

set_option backward.isDefEq.respectTransparency false in
/-- Level-`n` reduction isomorphism in `AlgebraSheaf (constCurve D (TruncPoly k n)).toScheme`:
`(algebraPullback (powerSeriesToTruncImm D n)).obj (formalAlgebraSheaf D hproj sys) ≅
pushforwardAlgebra (sys.defAt n).cover.toHom`. -/
def formalAlgebraPullbackIso (n : ℕ) :
    (algebraPullback (powerSeriesToTruncImm D n)).obj (formalAlgebraSheaf D hproj sys) ≅
      pushforwardAlgebra (sys.defAt n).cover.toHom :=
  algebraPullbackIso_of_stalk_isPushout (powerSeriesToTruncImm D n)
    (formalAlgebraSheaf D hproj sys) (pushforwardAlgebra (sys.defAt n).cover.toHom)
    (formalAlgebraLevelHom D hproj sys n) (formalLevel_stalk_isPushout D hproj sys n)

end LevelNReductionAndPushout

end SimplyBranched.Deformation
