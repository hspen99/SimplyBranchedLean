/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgDualFree
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalSheafTensor

/-!
# Tensor-product, biproduct, and unit adapters for `twistAt` and `formalModule`

This module provides categorical and base-change compatibility lemmas used to lift module
morphisms, unit maps, and multiplications onto `formalModule D hproj sys`:

* `mono_dualMapMod_of_epi`: `dualMapMod` maps epimorphisms to monomorphisms.
* `schemeTensorMap` and its linearity / functoriality / epimorphism properties.
* `unitBiprodIso`, `biproductModTensorIso`, and `biproductModTensorIso_pullback`.
* `twistAtZeroIso_naturality`, `pullbackTensorIso_comp`, `pullbackTensorIso_congr`, and
  `twistAtTensorIso_naturality`.
* `descTensorCokernel`: two-variable cokernel descent out of `schemeTensor (cokernel d) (cokernel d)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

/-- `dualMod` sends epimorphisms of `𝒪_X`-modules to monomorphisms. -/
theorem mono_dualMapMod_of_epi {X : Scheme.{u}} {F₁ F : X.Modules} (β : F₁ ⟶ F) [Epi β] :
    Mono (dualMapMod β) := by
  have hE : (ComposableArrows.mk₂ (kernel.ι β) β).Exact :=
    (ShortComplex.exact_kernel β).exact_toComposableArrows
  have hD := dualMod_leftExact (kernel.ι β) β hE
  exact (hD.exact 0).mono_g rfl

abbrev tensorMapOf {X : TopCat.{u}} (R : TopCat.Sheaf CommRingCat.{u} X)
    {F₁ F₂ G₁ G₂ : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf R)}
    (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) :
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj F₁).obj G₁ ⟶
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj F₂).obj G₂ :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).map f).app G₁ ≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj F₂).map g

lemma preservesZeroMorphisms_of_preservesInitial {𝒞 𝒟 : Type*} [Category 𝒞]
    [Category 𝒟] [HasZeroObject 𝒞] [HasZeroMorphisms 𝒞] [HasZeroObject 𝒟]
    [HasZeroMorphisms 𝒟] [HasInitial 𝒞] [HasInitial 𝒟] (F : 𝒞 ⥤ 𝒟)
    [PreservesColimit (Functor.empty.{0} 𝒞) F] : F.PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_map_zero_object
    ((F.mapIso (initialIsoIsInitial (isZero_zero (C := 𝒞)).isInitial)).symm ≪≫
      PreservesInitial.iso F ≪≫ initialIsoIsInitial (isZero_zero (C := 𝒟)).isInitial)

lemma sheafTensor_flip_additive {X : TopCat.{u}} (R : TopCat.Sheaf CommRingCat.{u} X)
    (G : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf R)) :
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).flip.obj G).Additive := by
  let F := (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).flip.obj G
  have _ : PreservesColimit (Functor.empty.{0} _) F :=
    SheafOfModules.preservesColimitsOfSize_sheafTensor_flip_obj.{u, u, u, 0, 0}
      (R := R) G (Functor.empty.{0} _)
  have _ : F.PreservesZeroMorphisms := preservesZeroMorphisms_of_preservesInitial F
  have _ : PreservesColimitsOfShape (Discrete WalkingPair) F :=
    ⟨fun {K} => SheafOfModules.preservesColimitsOfSize_sheafTensor_flip_obj.{u, u, u, 0, 0}
      (R := R) G K⟩
  have _ : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact Functor.additive_of_preservesBinaryBiproducts F

lemma sheafTensor_obj_additive {X : TopCat.{u}} (R : TopCat.Sheaf CommRingCat.{u} X)
    (M : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf R)) :
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj M).Additive := by
  let F := (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj M
  have _ : PreservesColimit (Functor.empty.{0} _) F :=
    SheafOfModules.preservesColimitsOfSize_sheafTensor_obj.{u, u, u, 0, 0}
      (R := R) M (Functor.empty.{0} _)
  have _ : F.PreservesZeroMorphisms := preservesZeroMorphisms_of_preservesInitial F
  have _ : PreservesColimitsOfShape (Discrete WalkingPair) F :=
    ⟨fun {K} => SheafOfModules.preservesColimitsOfSize_sheafTensor_obj.{u, u, u, 0, 0}
      (R := R) M K⟩
  have _ : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact Functor.additive_of_preservesBinaryBiproducts F

private theorem tensorMapOf_id {X : TopCat.{u}} (R : TopCat.Sheaf CommRingCat.{u} X)
    (F G : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf R)) :
    tensorMapOf R (𝟙 F) (𝟙 G) =
      𝟙 (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj F).obj G) := by
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R
  change (T.map (𝟙 F)).app G ≫ (T.obj F).map (𝟙 G) = 𝟙 _
  rw [T.map_id, NatTrans.id_app, (T.obj F).map_id, Category.id_comp]

private theorem tensorMapOf_comp {X : TopCat.{u}} (R : TopCat.Sheaf CommRingCat.{u} X)
    {F₁ F₂ F₃ G₁ G₂ G₃ : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf R)}
    (f₁ : F₁ ⟶ F₂) (f₂ : F₂ ⟶ F₃) (g₁ : G₁ ⟶ G₂) (g₂ : G₂ ⟶ G₃) :
    tensorMapOf R (f₁ ≫ f₂) (g₁ ≫ g₂) = tensorMapOf R f₁ g₁ ≫ tensorMapOf R f₂ g₂ := by
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R
  change (T.map (f₁ ≫ f₂)).app G₁ ≫ (T.obj F₃).map (g₁ ≫ g₂) =
    ((T.map f₁).app G₁ ≫ (T.obj F₂).map g₁) ≫ (T.map f₂).app G₂ ≫ (T.obj F₃).map g₂
  rw [T.map_comp, NatTrans.comp_app, (T.obj F₃).map_comp, Category.assoc, Category.assoc]
  congr 1
  rw [← Category.assoc, ← (T.map f₂).naturality g₁, Category.assoc]

private theorem tensorMapOf_add_left {X : TopCat.{u}} (R : TopCat.Sheaf CommRingCat.{u} X)
    {F₁ F₂ G₁ G₂ : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf R)}
    (f₁ f₂ : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) :
    tensorMapOf R (f₁ + f₂) g = tensorMapOf R f₁ g + tensorMapOf R f₂ g := by
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R
  have _ : (T.flip.obj G₁).Additive := sheafTensor_flip_additive R G₁
  have hadd : (T.map (f₁ + f₂)).app G₁ = (T.map f₁).app G₁ + (T.map f₂).app G₁ :=
    (T.flip.obj G₁).map_add
  dsimp only [tensorMapOf]
  rw [hadd, Preadditive.add_comp]

private theorem tensorMapOf_add_right {X : TopCat.{u}} (R : TopCat.Sheaf CommRingCat.{u} X)
    {F₁ F₂ G₁ G₂ : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf R)}
    (f : F₁ ⟶ F₂) (g₁ g₂ : G₁ ⟶ G₂) :
    tensorMapOf R f (g₁ + g₂) = tensorMapOf R f g₁ + tensorMapOf R f g₂ := by
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R
  have _ : (T.obj F₂).Additive := sheafTensor_obj_additive R F₂
  dsimp only [tensorMapOf]
  rw [Functor.map_add, Preadditive.comp_add]

private theorem tensorMapOf_zero_left {X : TopCat.{u}} (R : TopCat.Sheaf CommRingCat.{u} X)
    {F₁ F₂ G₁ G₂ : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf R)} (g : G₁ ⟶ G₂) :
    tensorMapOf R (0 : F₁ ⟶ F₂) g = 0 := by
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R
  have _ : (T.flip.obj G₁).Additive := sheafTensor_flip_additive R G₁
  have hzero : (T.map (0 : F₁ ⟶ F₂)).app G₁ = 0 := (T.flip.obj G₁).map_zero F₁ F₂
  dsimp only [tensorMapOf]
  rw [hzero, zero_comp]

private theorem tensorMapOf_zero_right {X : TopCat.{u}} (R : TopCat.Sheaf CommRingCat.{u} X)
    {F₁ F₂ G₁ G₂ : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf R)} (f : F₁ ⟶ F₂) :
    tensorMapOf R f (0 : G₁ ⟶ G₂) = 0 := by
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R
  have _ : (T.obj F₂).Additive := sheafTensor_obj_additive R F₂
  dsimp only [tensorMapOf]
  rw [Functor.map_zero, comp_zero]

private theorem epi_tensorMapOf {X : TopCat.{u}} (R : TopCat.Sheaf CommRingCat.{u} X)
    {F₁ F₂ G₁ G₂ : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf R)}
    (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) [Epi f] [Epi g] : Epi (tensorMapOf R f g) := by
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R
  have _ : PreservesColimitsOfShape WalkingSpan (T.flip.obj G₁) :=
    ⟨fun {K} => SheafOfModules.preservesColimitsOfSize_sheafTensor_flip_obj.{u, u, u, 0, 0}
      (R := R) G₁ K⟩
  have _ : PreservesColimitsOfShape WalkingSpan (T.obj F₂) :=
    ⟨fun {K} => SheafOfModules.preservesColimitsOfSize_sheafTensor_obj.{u, u, u, 0, 0}
      (R := R) F₂ K⟩
  have _ : Epi ((T.map f).app G₁) := Functor.map_epi (T.flip.obj G₁) f
  have _ : Epi ((T.obj F₂).map g) := Functor.map_epi (T.obj F₂) g
  dsimp only [tensorMapOf]
  exact epi_comp _ _

/-- Tensor product of two morphisms in `X.Modules` with respect to `schemeTensor`. -/
def schemeTensorMap {X : Scheme.{u}} {F₁ F₂ G₁ G₂ : X.Modules}
    (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) : schemeTensor F₁ G₁ ⟶ schemeTensor F₂ G₂ :=
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.toRingedSpace.sheaf
  (T.map f).app G₁ ≫ (T.obj F₂).map g

@[simp]
theorem schemeTensorMap_id {X : Scheme.{u}} (F G : X.Modules) :
    schemeTensorMap (𝟙 F) (𝟙 G) = 𝟙 (schemeTensor F G) :=
  tensorMapOf_id X.toRingedSpace.sheaf F G

theorem schemeTensorMap_comp {X : Scheme.{u}} {F₁ F₂ F₃ G₁ G₂ G₃ : X.Modules}
    (f₁ : F₁ ⟶ F₂) (f₂ : F₂ ⟶ F₃) (g₁ : G₁ ⟶ G₂) (g₂ : G₂ ⟶ G₃) :
    schemeTensorMap (f₁ ≫ f₂) (g₁ ≫ g₂) =
      schemeTensorMap f₁ g₁ ≫ schemeTensorMap f₂ g₂ :=
  tensorMapOf_comp X.toRingedSpace.sheaf f₁ f₂ g₁ g₂

theorem schemeTensorMap_add_left {X : Scheme.{u}} {F₁ F₂ G₁ G₂ : X.Modules}
    (f₁ f₂ : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) :
    schemeTensorMap (f₁ + f₂) g = schemeTensorMap f₁ g + schemeTensorMap f₂ g :=
  tensorMapOf_add_left X.toRingedSpace.sheaf f₁ f₂ g

theorem schemeTensorMap_add_right {X : Scheme.{u}} {F₁ F₂ G₁ G₂ : X.Modules}
    (f : F₁ ⟶ F₂) (g₁ g₂ : G₁ ⟶ G₂) :
    schemeTensorMap f (g₁ + g₂) = schemeTensorMap f g₁ + schemeTensorMap f g₂ :=
  tensorMapOf_add_right X.toRingedSpace.sheaf f g₁ g₂

theorem schemeTensorMap_zero_left {X : Scheme.{u}} {F₁ F₂ G₁ G₂ : X.Modules} (g : G₁ ⟶ G₂) :
    schemeTensorMap (0 : F₁ ⟶ F₂) g = 0 :=
  tensorMapOf_zero_left X.toRingedSpace.sheaf g

theorem schemeTensorMap_zero_right {X : Scheme.{u}} {F₁ F₂ G₁ G₂ : X.Modules} (f : F₁ ⟶ F₂) :
    schemeTensorMap f (0 : G₁ ⟶ G₂) = 0 :=
  tensorMapOf_zero_right X.toRingedSpace.sheaf f

theorem epi_schemeTensorMap {X : Scheme.{u}} {F₁ F₂ G₁ G₂ : X.Modules}
    (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) [Epi f] [Epi g] :
    Epi (schemeTensorMap f g) :=
  @epi_tensorMapOf _ X.toRingedSpace.sheaf F₁ F₂ G₁ G₂ f g ‹Epi f› ‹Epi g›

/-- Functoriality isomorphism `biproductMod 1 M ≅ M`. -/
def unitBiprodIso {X : Scheme.{u}} (M : X.Modules) : biproductMod 1 M ≅ M where
  hom := biproduct.desc fun _ : Fin 1 => 𝟙 M
  inv := biproduct.lift fun _ : Fin 1 => 𝟙 M
  hom_inv_id := by
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    fin_cases i
    fin_cases j
    simp
  inv_hom_id := by simp [biproduct.lift_desc]

set_option backward.isDefEq.respectTransparency false in
/-- Auxiliary lemma: `pullbackCongr` on `pullbackUnit` reduces under `subst` when `f₁ = f₂`. -/
theorem pullbackCongr_hom_app_pullbackUnit_top {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y}
    (h : f₁ = f₂) (N : Y.Modules) (s : Γ(N, ⊤)) :
    ((Scheme.Modules.pullbackCongr h).hom.app N).val.app (op (f₁ ⁻¹ᵁ ⊤))
      (Stacks.RingedSpace.pullbackUnit f₁.toLRSHom.toShHom N (op ⊤) s) =
      ((Scheme.Modules.pullback f₂).obj N).presheaf.map
        (homOfLE (le_top.trans (Scheme.Hom.preimage_top f₂).ge)).op
        (Stacks.RingedSpace.pullbackUnit f₂.toLRSHom.toShHom N (op ⊤) s) := by
  subst h
  dsimp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  change Stacks.RingedSpace.pullbackUnit f₁.toLRSHom.toShHom N (op ⊤) s =
    (((Scheme.Modules.pullback f₁).obj N).presheaf.map (𝟙 (op (f₁ ⁻¹ᵁ ⊤)))).hom
      (Stacks.RingedSpace.pullbackUnit f₁.toLRSHom.toShHom N (op ⊤) s)
  rw [CategoryTheory.Functor.map_id]; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Generic scheme-level naturality of `modulePullbackObjUnitIso` along a factorization
`q ≫ p' = p`. -/
theorem pullbackObjUnitIso_comp_naturality {X Y Z : Scheme.{u}} (q : X ⟶ Y) (p' : Y ⟶ Z)
    (p : X ⟶ Z) (hp : q ≫ p' = p) (T0 : Z.Modules)
    (e₀ : SheafOfModules.unit Z.ringCatSheaf ⟶ T0) :
    (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso q.toLRSHom.toShHom).inv ≫
      (Scheme.Modules.pullback q).map
        ((RingedSpaceModuleAdjunction.modulePullbackObjUnitIso p'.toLRSHom.toShHom).inv ≫
          (Scheme.Modules.pullback p').map e₀) ≫
      ((Scheme.Modules.pullbackComp q p').hom.app T0 ≫
        (Scheme.Modules.pullbackCongr hp).hom.app T0) =
      (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso p.toLRSHom.toShHom).inv ≫
        (Scheme.Modules.pullback p).map e₀ := by
  let s0 : Γ(T0, ⊤) := sectionsEquivTop T0 e₀
  let e' : SheafOfModules.unit Y.ringCatSheaf ⟶ (Scheme.Modules.pullback p').obj T0 :=
    (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso p'.toLRSHom.toShHom).inv ≫
      (Scheme.Modules.pullback p').map e₀
  let m1 : (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback p').obj T0) ⟶
      (Scheme.Modules.pullback p).obj T0 :=
    (Scheme.Modules.pullbackComp q p').hom.app T0 ≫
      (Scheme.Modules.pullbackCongr hp).hom.app T0
  refine (sectionsEquivTop ((Scheme.Modules.pullback p).obj T0)).injective ?_
  have hL : sectionsEquivTop ((Scheme.Modules.pullback p).obj T0)
      ((RingedSpaceModuleAdjunction.modulePullbackObjUnitIso q.toLRSHom.toShHom).inv ≫
        (Scheme.Modules.pullback q).map e' ≫ m1) =
      (m1.val.app (op ⊤)).hom
        (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackSectionsHom q
          ((Scheme.Modules.pullback p').obj T0) ⊤ ⊤
          (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top q ⊤)
          (sectionsEquivTop ((Scheme.Modules.pullback p').obj T0) e')) := by
    rw [← Category.assoc]
    exact congrArg ((m1.val.app (op ⊤)).hom)
      (sectionsEquivTop_pullbackUnit_comp q ((Scheme.Modules.pullback p').obj T0) e')
  have hR' : sectionsEquivTop ((Scheme.Modules.pullback p').obj T0) e' =
      Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackSectionsHom p' T0 ⊤ ⊤
        (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top p' ⊤) s0 :=
    sectionsEquivTop_pullbackUnit_comp p' T0 e₀
  have hR : sectionsEquivTop ((Scheme.Modules.pullback p).obj T0)
      ((RingedSpaceModuleAdjunction.modulePullbackObjUnitIso p.toLRSHom.toShHom).inv ≫
        (Scheme.Modules.pullback p).map e₀) =
      Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackSectionsHom p T0 ⊤ ⊤
        (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top p ⊤) s0 :=
    sectionsEquivTop_pullbackUnit_comp p T0 e₀
  rw [hL, hR', hR]
  dsimp only [Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackSectionsHom]
  have h1 : (m1.val.app (op ⊤)).hom
      (((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback p').obj T0)).presheaf.map
        (homOfLE (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top q ⊤)).op
        (Stacks.RingedSpace.pullbackUnit q.toLRSHom.toShHom
          ((Scheme.Modules.pullback p').obj T0) (op ⊤)
          (((Scheme.Modules.pullback p').obj T0).presheaf.map
            (homOfLE (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top p' ⊤)).op
            (Stacks.RingedSpace.pullbackUnit p'.toLRSHom.toShHom T0 (op ⊤) s0)))) =
      ((Scheme.Modules.pullback p).obj T0).presheaf.map
        (homOfLE (by rw [Scheme.Hom.preimage_top,
          Scheme.Hom.preimage_top] : ⊤ ≤ q ⁻¹ᵁ (p' ⁻¹ᵁ ⊤))).op
        ((m1.val.app (op (q ⁻¹ᵁ (p' ⁻¹ᵁ ⊤)))).hom
          (Stacks.RingedSpace.pullbackUnit q.toLRSHom.toShHom ((Scheme.Modules.pullback p').obj T0)
            (op (p' ⁻¹ᵁ ⊤))
            (Stacks.RingedSpace.pullbackUnit p'.toLRSHom.toShHom T0 (op ⊤) s0))) := by
    have hpu' : ((Scheme.Modules.pullback q).obj
          ((Scheme.Modules.pullback p').obj T0)).presheaf.map
        (homOfLE (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top q ⊤)).op
        (Stacks.RingedSpace.pullbackUnit q.toLRSHom.toShHom
          ((Scheme.Modules.pullback p').obj T0) (op ⊤)
          (((Scheme.Modules.pullback p').obj T0).presheaf.map
            (homOfLE (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top p' ⊤)).op
            (Stacks.RingedSpace.pullbackUnit p'.toLRSHom.toShHom T0 (op ⊤) s0))) =
        ((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback p').obj T0)).presheaf.map
          (homOfLE (by rw [Scheme.Hom.preimage_top,
            Scheme.Hom.preimage_top] : ⊤ ≤ q ⁻¹ᵁ (p' ⁻¹ᵁ ⊤))).op
          (Stacks.RingedSpace.pullbackUnit q.toLRSHom.toShHom ((Scheme.Modules.pullback p').obj T0)
            (op (p' ⁻¹ᵁ ⊤))
            (Stacks.RingedSpace.pullbackUnit p'.toLRSHom.toShHom T0 (op ⊤) s0)) := by
      let uq := (Stacks.RingedSpace.pullbackAdjunction q.toLRSHom.toShHom).unit.app
        ((Scheme.Modules.pullback p').obj T0)
      have hnat := PresheafOfModules.naturality_apply uq.val
        (homOfLE (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top p' ⊤)).op
        (Stacks.RingedSpace.pullbackUnit p'.toLRSHom.toShHom T0 (op ⊤) s0)
      have hpu := congrArg (((Scheme.Modules.pullback q).obj
        ((Scheme.Modules.pullback p').obj T0)).presheaf.map
        (homOfLE (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top q ⊤)).op) hnat
      refine hpu.trans ?_
      change ((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback p').obj T0)).presheaf.map _
          (((Scheme.Modules.pullback q).obj
            ((Scheme.Modules.pullback p').obj T0)).presheaf.map _ _) = _
      rw [← CategoryTheory.Functor.map_comp_apply]
      exact congrArg (fun k =>
        ((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback p').obj T0)).presheaf.map k _)
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    refine (congrArg (m1.val.app (op ⊤)).hom hpu').trans ?_
    exact PresheafOfModules.naturality_apply m1.val
      (homOfLE (by rw [Scheme.Hom.preimage_top,
        Scheme.Hom.preimage_top] : ⊤ ≤ q ⁻¹ᵁ (p' ⁻¹ᵁ ⊤))).op
      (Stacks.RingedSpace.pullbackUnit q.toLRSHom.toShHom ((Scheme.Modules.pullback p').obj T0)
        (op (p' ⁻¹ᵁ ⊤))
        (Stacks.RingedSpace.pullbackUnit p'.toLRSHom.toShHom T0 (op ⊤) s0))
  refine h1.trans ?_
  dsimp only [m1]
  erw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  have hcomp_T0 : (((Scheme.Modules.pullbackComp q p').hom.app T0).val.app
      (op ((q ≫ p') ⁻¹ᵁ ⊤))).hom
      (Stacks.RingedSpace.pullbackUnit q.toLRSHom.toShHom ((Scheme.Modules.pullback p').obj T0)
        (op (p' ⁻¹ᵁ ⊤)) (Stacks.RingedSpace.pullbackUnit p'.toLRSHom.toShHom T0 (op ⊤) s0)) =
      Stacks.RingedSpace.pullbackUnit (q ≫ p').toLRSHom.toShHom T0 (op ⊤) s0 := by
    have h0 := pullbackComp_inv_app_pullbackUnit q p' T0 ⊤ s0
    have h1_c := congrArg (((Scheme.Modules.pullbackComp q p').hom.app T0).val.app
      (op ((q ≫ p') ⁻¹ᵁ ⊤))).hom h0
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← PresheafOfModules.comp_app,
      ← SheafOfModules.comp_val] at h1_c
    have hid : (Scheme.Modules.pullbackComp q p').inv.app T0 ≫
        (Scheme.Modules.pullbackComp q p').hom.app T0 = 𝟙 _ :=
      (Scheme.Modules.pullbackComp q p').inv_hom_id_app T0
    rw [hid] at h1_c
    exact h1_c.symm
  change ((Scheme.Modules.pullback p).obj T0).presheaf.map _
      ((((Scheme.Modules.pullbackCongr hp).hom.app T0).val.app
        (op ((q ≫ p') ⁻¹ᵁ ⊤))).hom
        ((((Scheme.Modules.pullbackComp q p').hom.app T0).val.app (op ((q ≫ p') ⁻¹ᵁ ⊤))).hom
          (Stacks.RingedSpace.pullbackUnit q.toLRSHom.toShHom ((Scheme.Modules.pullback p').obj T0)
            (op (p' ⁻¹ᵁ ⊤))
            (Stacks.RingedSpace.pullbackUnit p'.toLRSHom.toShHom T0 (op ⊤) s0)))) = _
  rw [hcomp_T0]
  erw [pullbackCongr_hom_app_pullbackUnit_top hp T0 s0]
  change ((Scheme.Modules.pullback p).obj T0).presheaf.map _
      (((Scheme.Modules.pullback p).obj T0).presheaf.map _ _) = _
  rw [← CategoryTheory.Functor.map_comp_apply]
  exact congrArg (fun k => ((Scheme.Modules.pullback p).obj T0).presheaf.map k _)
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

set_option backward.isDefEq.respectTransparency false in
/-- Heterogeneous transport wrapper around `pullbackObjUnitIso_comp_naturality`. -/
private theorem pullbackObjUnitIso_comp_naturality_of_heq {X Y Z : Scheme.{u}}
    (q : X ⟶ Y) (p' : Y ⟶ Z) (p : X ⟶ Z) (hp : q ≫ p' = p) (T0 : Z.Modules)
    (e₀ : SheafOfModules.unit Z.ringCatSheaf ⟶ T0)
    (T0' : Y.Modules) (hT0' : T0' = (Scheme.Modules.pullback p').obj T0)
    (T0_out : X.Modules) (hT0 : T0_out = (Scheme.Modules.pullback p).obj T0)
    (p0 : (Scheme.Modules.pullback q).obj T0' ⟶ T0_out)
    (hp0 : HEq p0 ((Scheme.Modules.pullbackComp q p').hom.app T0 ≫
      (Scheme.Modules.pullbackCongr hp).hom.app T0))
    (z' : SheafOfModules.unit Y.ringCatSheaf ⟶ T0')
    (hz' : HEq z' ((RingedSpaceModuleAdjunction.modulePullbackObjUnitIso p'.toLRSHom.toShHom).inv ≫
      (Scheme.Modules.pullback p').map e₀))
    (z : SheafOfModules.unit X.ringCatSheaf ⟶ T0_out)
    (hz : HEq z ((RingedSpaceModuleAdjunction.modulePullbackObjUnitIso p.toLRSHom.toShHom).inv ≫
      (Scheme.Modules.pullback p).map e₀)) :
    (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso q.toLRSHom.toShHom).inv ≫
      (Scheme.Modules.pullback q).map z' ≫ p0 = z := by
  subst hT0' hT0
  rw [eq_of_heq hp0, eq_of_heq hz', eq_of_heq hz]
  exact pullbackObjUnitIso_comp_naturality q p' p hp T0 e₀

/-- Heterogeneous equality for the `.hom` of a vertical composition of two natural
isomorphisms. -/
private lemma natIso_trans_hom_heq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {F G H : 𝒞 ⥤ 𝒟} (e₁ : F ≅ G) (e₂ : G ≅ H) (T : 𝒞)
    {X Z : 𝒟} (hX : X = F.obj T) (hZ : Z = H.obj T)
    (e : X ≅ Z) (he : HEq e (e₁.app T ≪≫ e₂.app T)) :
    HEq e.hom (e₁.hom.app T ≫ e₂.hom.app T) := by
  subst hX hZ; cases he; exact HEq.rfl

/-- Fast heterogeneous equality unpacking `(twistAtPullbackIso D hproj φ m).hom`. -/
private lemma twistAtPullbackIso_hom_heq {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) {A' A : Type u}
    [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] (φ : A' →ₐ[k] A) (m : ℤ) :
    HEq (twistAtPullbackIso D hproj φ m).hom
      ((Scheme.Modules.pullbackComp (CompatibleFormalSystem.constCurveProj D φ)
          (constCurveToCurve D A')).hom.app (twistBase D hproj m) ≫
        (Scheme.Modules.pullbackCongr (constCurveProj_comp_toCurve D φ)).hom.app
          (twistBase D hproj m)) :=
  natIso_trans_hom_heq
    (Scheme.Modules.pullbackComp (CompatibleFormalSystem.constCurveProj D φ)
      (constCurveToCurve D A'))
    (Scheme.Modules.pullbackCongr (constCurveProj_comp_toCurve D φ))
    (twistBase D hproj m) rfl rfl (twistAtPullbackIso D hproj φ m) (heq_of_eq rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Fast equality unpacking `(twistAtZeroIso D hproj A).inv`. -/
private lemma twistAtZeroIso_inv_eq {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) {A : Type u}
    [CommRing A] [Algebra k A] :
    (twistAtZeroIso D hproj A).inv =
      (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso
          (constCurveToCurve D A).toLRSHom.toShHom).inv ≫
        (Scheme.Modules.pullback (constCurveToCurve D A)).map (twistBaseZeroIso D hproj).inv := by
  have h : twistAtZeroIso D hproj A =
      (Scheme.Modules.pullback (constCurveToCurve D A)).mapIso (twistBaseZeroIso D hproj) ≪≫
        RingedSpaceModuleAdjunction.modulePullbackObjUnitIso
          (constCurveToCurve D A).toLRSHom.toShHom := rfl
  rw [h, Iso.trans_inv, Functor.mapIso_inv]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `twistAtZeroIso` under `CompatibleFormalSystem.constCurveProj D φ`. -/
theorem twistAtZeroIso_naturality {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) {A' A : Type u}
    [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] (φ : A' →ₐ[k] A) :
    (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso
        (CompatibleFormalSystem.constCurveProj D φ).toLRSHom.toShHom).inv ≫
      (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D φ)).map
        (twistAtZeroIso D hproj A').inv ≫
      (twistAtPullbackIso D hproj φ 0).hom =
      (twistAtZeroIso D hproj A).inv :=
  pullbackObjUnitIso_comp_naturality_of_heq (CompatibleFormalSystem.constCurveProj D φ)
    (constCurveToCurve D A') (constCurveToCurve D A) (constCurveProj_comp_toCurve D φ)
    (twistBase D hproj 0) (twistBaseZeroIso D hproj).inv
    (twistAt D hproj A' 0) rfl
    (twistAt D hproj A 0) rfl
    (twistAtPullbackIso D hproj φ 0).hom (twistAtPullbackIso_hom_heq D hproj φ 0)
    (twistAtZeroIso D hproj A').inv (heq_of_eq (twistAtZeroIso_inv_eq D hproj))
    (twistAtZeroIso D hproj A).inv (heq_of_eq (twistAtZeroIso_inv_eq D hproj))

set_option backward.isDefEq.respectTransparency false in
/-- Inverse compatibility of `twistAtZeroIso` with `(twistAtPullbackIso D hproj φ 0).inv`. -/
theorem twistAtZeroIso_hom_naturality {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) {A' A : Type u}
    [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] (φ : A' →ₐ[k] A) :
    (twistAtPullbackIso D hproj φ 0).inv ≫
      (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D φ)).map
        (twistAtZeroIso D hproj A').hom ≫
      (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso
        (CompatibleFormalSystem.constCurveProj D φ).toLRSHom.toShHom).hom =
      (twistAtZeroIso D hproj A).hom := by
  let q := CompatibleFormalSystem.constCurveProj D φ
  let u := (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso
    q.toLRSHom.toShHom)
  have h := twistAtZeroIso_naturality D hproj φ
  have h' := congrArg (fun z => (twistAtPullbackIso D hproj φ 0).inv ≫
    (Scheme.Modules.pullback q).map (twistAtZeroIso D hproj A').hom ≫ u.hom ≫ z ≫
    (twistAtZeroIso D hproj A).hom) h
  rw [Iso.inv_hom_id, Category.comp_id] at h'
  have h1 : (twistAtPullbackIso D hproj φ 0).inv ≫
      (Scheme.Modules.pullback q).map (twistAtZeroIso D hproj A').hom ≫ u.hom ≫
      (u.inv ≫ (Scheme.Modules.pullback q).map (twistAtZeroIso D hproj A').inv ≫
        (twistAtPullbackIso D hproj φ 0).hom) ≫ (twistAtZeroIso D hproj A).hom =
      (twistAtZeroIso D hproj A).hom := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc ((Scheme.Modules.pullback q).map (twistAtZeroIso D hproj A').hom),
      ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp, ← Category.assoc (twistAtPullbackIso D hproj φ 0).inv, Iso.inv_hom_id,
      Category.id_comp]
  exact h'.symm.trans h1

set_option backward.isDefEq.respectTransparency false in
/-- Functoriality of `ModuleLimits.pullbackTensorIso` under composition of scheme morphisms. -/
theorem pullbackTensorIso_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (A B : Z.Modules) :
    (Scheme.Modules.pullbackComp f g).hom.app (schemeTensor A B) ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (f ≫ g) A B).hom =
      (Scheme.Modules.pullback f).map
          (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso g A B).hom ≫
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f
          ((Scheme.Modules.pullback g).obj A) ((Scheme.Modules.pullback g).obj B)).hom ≫
        schemeTensorMap ((Scheme.Modules.pullbackComp f g).hom.app A)
          ((Scheme.Modules.pullbackComp f g).hom.app B) := by
  let p := (Scheme.Modules.pullbackComp f g).hom.app (schemeTensor A B)
  let rhs := (Scheme.Modules.pullback f).map
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso g A B).hom ≫
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f
      ((Scheme.Modules.pullback g).obj A) ((Scheme.Modules.pullback g).obj B)).hom ≫
    schemeTensorMap ((Scheme.Modules.pullbackComp f g).hom.app A)
      ((Scheme.Modules.pullbackComp f g).hom.app B)
  have hcomp_eq : p ≫ (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (f ≫ g) A B).hom =
      rhs ↔ (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (f ≫ g) A B).hom =
      (Scheme.Modules.pullbackComp f g).inv.app (schemeTensor A B) ≫ rhs := by
    constructor
    · intro h; dsimp only [p] at h; rw [← h, Iso.inv_hom_id_app_assoc]
    · intro h; dsimp only [p]; rw [h, Iso.hom_inv_id_app_assoc]
  rw [hcomp_eq]
  symm
  refine Stacks.RingedSpace.comparison_unique (f ≫ g).toLRSHom.toShHom A B _ fun U a b => ?_
  let lhs := (Scheme.Modules.pullbackComp f g).inv.app (schemeTensor A B) ≫ rhs
  have hadj_lhs : ((Stacks.RingedSpace.pullbackAdjunction (f ≫ g).toLRSHom.toShHom).homEquiv
      (schemeTensor A B) _ lhs).val.app U
      ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction Z.sheaf).unit.app
        (PresheafOfModules.tensorObj (O := Z.sheaf.obj) A.val B.val)
        |>.app U (a ⊗ₜ b)) =
      (lhs.val.app (op ((f ≫ g) ⁻¹ᵁ U.unop))).hom
        (Stacks.RingedSpace.pullbackUnit (f ≫ g).toLRSHom.toShHom (schemeTensor A B) U
          (((Stacks.SheafOfModules.Tensor.sheafificationAdjunction Z.sheaf).unit.app
            (PresheafOfModules.tensorObj (O := Z.sheaf.obj) A.val B.val)
            |>.app U (a ⊗ₜ b)))) :=
    Stacks.RingedSpace.homEquiv_val_app (f ≫ g).toLRSHom.toShHom _ _ lhs U _
  refine hadj_lhs.trans ?_
  dsimp only [lhs]
  erw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [pullbackComp_inv_app_pullbackUnit f g (schemeTensor A B) U.unop _]
  dsimp only [rhs]
  erw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [Stacks.RingedSpace.pullbackUnit_naturality f.toLRSHom.toShHom
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso g A B).hom
      (op (g ⁻¹ᵁ U.unop)) _]
  have hcg := Stacks.RingedSpace.comparison_homEquiv_unit_tmul g.toLRSHom.toShHom A B U a b
  rw [Stacks.RingedSpace.homEquiv_val_app g.toLRSHom.toShHom] at hcg
  have hcf := Stacks.RingedSpace.comparison_homEquiv_unit_tmul f.toLRSHom.toShHom
    ((Scheme.Modules.pullback g).obj A) ((Scheme.Modules.pullback g).obj B)
    (op (g ⁻¹ᵁ U.unop))
    (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom A U a)
    (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom B U b)
  rw [Stacks.RingedSpace.homEquiv_val_app f.toLRSHom.toShHom] at hcf
  have hstep1 := congrArg
    (fun x => ((schemeTensorMap ((Scheme.Modules.pullbackComp f g).hom.app A)
      ((Scheme.Modules.pullbackComp f g).hom.app B)).val.app
      (op ((f ≫ g) ⁻¹ᵁ U.unop))).hom
      (((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f
        ((Scheme.Modules.pullback g).obj A) ((Scheme.Modules.pullback g).obj B)).hom.val.app
        (op (f ⁻¹ᵁ (g ⁻¹ᵁ U.unop)))).hom
        (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom
          ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩)).obj
            (((Scheme.Modules.pullback g).obj A, (Scheme.Modules.pullback g).obj B) : _ × _))
          ((RingedSpaceModuleAdjunction.opensMap g.toLRSHom.toShHom).op.obj U) x))) hcg
  have hstep2 := congrArg
    (fun x => ((schemeTensorMap ((Scheme.Modules.pullbackComp f g).hom.app A)
      ((Scheme.Modules.pullbackComp f g).hom.app B)).val.app
      ((RingedSpaceModuleAdjunction.opensMap f.toLRSHom.toShHom).op.obj
        (op (g ⁻¹ᵁ U.unop)))).hom x) hcf
  have hstep3 := Stacks.RingedSpace.tensorSheaf_map_unit_tmul X.toRingedSpace
    ((Scheme.Modules.pullbackComp f g).hom.app A)
    ((Scheme.Modules.pullbackComp f g).hom.app B)
    ((RingedSpaceModuleAdjunction.opensMap f.toLRSHom.toShHom).op.obj (op (g ⁻¹ᵁ U.unop)))
    (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom
      ((Scheme.Modules.pullback g).obj A) (op (g ⁻¹ᵁ U.unop))
      (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom A U a))
    (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom
      ((Scheme.Modules.pullback g).obj B) (op (g ⁻¹ᵁ U.unop))
      (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom B U b))
  have h_inv : ∀ (M : Z.Modules) (s : Γ(M, U.unop)),
      ((Scheme.Modules.pullbackComp f g).hom.app M).val.app (op ((f ≫ g) ⁻¹ᵁ U.unop))
        (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom ((Scheme.Modules.pullback g).obj M)
          (op (g ⁻¹ᵁ U.unop)) (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom M U s)) =
        Stacks.RingedSpace.pullbackUnit (f ≫ g).toLRSHom.toShHom M U s := fun M s => by
    have h0 := pullbackComp_inv_app_pullbackUnit f g M U.unop s
    have h1 := congrArg (((Scheme.Modules.pullbackComp f g).hom.app M).val.app
      (op ((f ≫ g) ⁻¹ᵁ U.unop))).hom h0
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← PresheafOfModules.comp_app,
      ← SheafOfModules.comp_val, (Scheme.Modules.pullbackComp f g).inv_hom_id_app M] at h1
    exact h1.symm
  let fUnit := ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction
      X.toRingedSpace.sheaf).unit.app
    (PresheafOfModules.tensorObj (O := X.toRingedSpace.sheaf.obj)
      ((Scheme.Modules.pullback (f ≫ g)).obj A).val
      ((Scheme.Modules.pullback (f ≫ g)).obj B).val)).app
    (op ((f ≫ g) ⁻¹ᵁ U.unop))
  have hstep4 :
      fUnit ((((Scheme.Modules.pullbackComp f g).hom.app A).val.app
          (op ((f ≫ g) ⁻¹ᵁ U.unop))
          (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom
            ((Scheme.Modules.pullback g).obj A) (op (g ⁻¹ᵁ U.unop))
            (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom A U a))) ⊗ₜ
        (((Scheme.Modules.pullbackComp f g).hom.app B).val.app
          (op ((f ≫ g) ⁻¹ᵁ U.unop))
          (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom
            ((Scheme.Modules.pullback g).obj B) (op (g ⁻¹ᵁ U.unop))
            (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom B U b)))) =
        fUnit (Stacks.RingedSpace.pullbackUnit (f ≫ g).toLRSHom.toShHom A U a ⊗ₜ
          Stacks.RingedSpace.pullbackUnit (f ≫ g).toLRSHom.toShHom B U b) := by
    rw [h_inv A a, h_inv B b]
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- Congruence of `pullbackTensorIso` along an equality of scheme morphisms. -/
theorem pullbackTensorIso_congr {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂)
    (A B : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app (schemeTensor A B) ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f₂ A B).hom =
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f₁ A B).hom ≫
        schemeTensorMap ((Scheme.Modules.pullbackCongr h).hom.app A)
          ((Scheme.Modules.pullbackCongr h).hom.app B) := by
  subst h
  dsimp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  exact (Category.id_comp _).trans
    ((Category.comp_id _).symm.trans
      (congrArg ((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f₁ A B).hom ≫ ·)
        (schemeTensorMap_id _ _).symm))

set_option backward.isDefEq.respectTransparency false in
/-- Generic scheme-level naturality of `pullbackTensorIso` along a factorization `q ≫ p' = p`. -/
theorem pullbackTensorIso_naturality_comp {X Y Z : Scheme.{u}} (q : X ⟶ Y) (p' : Y ⟶ Z)
    (p : X ⟶ Z) (hp : q ≫ p' = p) (TA TB TAB : Z.Modules) (eBase : schemeTensor TA TB ⟶ TAB) :
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q
        ((Scheme.Modules.pullback p').obj TA) ((Scheme.Modules.pullback p').obj TB)).hom ≫
      schemeTensorMap
        ((Scheme.Modules.pullbackComp q p').hom.app TA ≫
          (Scheme.Modules.pullbackCongr hp).hom.app TA)
        ((Scheme.Modules.pullbackComp q p').hom.app TB ≫
          (Scheme.Modules.pullbackCongr hp).hom.app TB) ≫
      ((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p TA TB).inv ≫
        (Scheme.Modules.pullback p).map eBase) =
      (Scheme.Modules.pullback q).map
          ((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p' TA TB).inv ≫
            (Scheme.Modules.pullback p').map eBase) ≫
        ((Scheme.Modules.pullbackComp q p').hom.app TAB ≫
          (Scheme.Modules.pullbackCongr hp).hom.app TAB) := by
  rw [CategoryTheory.Functor.map_comp, Category.assoc]
  have h1 := pullbackTensorIso_comp q p' TA TB
  have h1' : (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q
        ((Scheme.Modules.pullback p').obj TA) ((Scheme.Modules.pullback p').obj TB)).hom ≫
      schemeTensorMap ((Scheme.Modules.pullbackComp q p').hom.app TA)
        ((Scheme.Modules.pullbackComp q p').hom.app TB) =
      (Scheme.Modules.pullback q).map
          (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p' TA TB).inv ≫
        (Scheme.Modules.pullbackComp q p').hom.app (schemeTensor TA TB) ≫
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (q ≫ p') TA TB).hom := by
    have hs : (Scheme.Modules.pullback q).map
          (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p' TA TB).inv ≫
        ((Scheme.Modules.pullback q).map
            (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p' TA TB).hom ≫
          (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q
            ((Scheme.Modules.pullback p').obj TA)
            ((Scheme.Modules.pullback p').obj TB)).hom ≫
          schemeTensorMap ((Scheme.Modules.pullbackComp q p').hom.app TA)
            ((Scheme.Modules.pullbackComp q p').hom.app TB)) =
        (Scheme.Modules.pullback q).map
          (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p' TA TB).inv ≫
        ((Scheme.Modules.pullbackComp q p').hom.app (schemeTensor TA TB) ≫
          (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (q ≫ p') TA TB).hom) :=
      congrArg (fun z => (Scheme.Modules.pullback q).map
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p' TA TB).inv ≫ z) h1.symm
    rw [← Category.assoc ((Scheme.Modules.pullback q).map _) ((Scheme.Modules.pullback q).map _),
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp] at hs
    exact hs
  have h2 := pullbackTensorIso_congr hp TA TB
  have hnat_e : (Scheme.Modules.pullbackComp q p').hom.app (schemeTensor TA TB) ≫
      (Scheme.Modules.pullbackCongr hp).hom.app (schemeTensor TA TB) ≫
      (Scheme.Modules.pullback p).map eBase =
      (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback p').map eBase) ≫
      (Scheme.Modules.pullbackComp q p').hom.app TAB ≫
      (Scheme.Modules.pullbackCongr hp).hom.app TAB := by
    have hc1 := (Scheme.Modules.pullbackComp q p').hom.naturality eBase
    have hc2 := ((Scheme.Modules.pullbackCongr hp).hom.naturality eBase).symm
    calc _ = (Scheme.Modules.pullbackComp q p').hom.app (schemeTensor TA TB) ≫
          (Scheme.Modules.pullback (q ≫ p')).map eBase ≫
          (Scheme.Modules.pullbackCongr hp).hom.app TAB := by rw [hc2]
      _ = _ := by rw [← Category.assoc, ← hc1, Category.assoc]; rfl
  calc _ = ((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q _ _).hom ≫
        schemeTensorMap ((Scheme.Modules.pullbackComp q p').hom.app TA)
          ((Scheme.Modules.pullbackComp q p').hom.app TB)) ≫
        schemeTensorMap ((Scheme.Modules.pullbackCongr hp).hom.app TA)
          ((Scheme.Modules.pullbackCongr hp).hom.app TB) ≫
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p TA TB).inv ≫
        (Scheme.Modules.pullback p).map eBase := by
          rw [schemeTensorMap_comp]
          simp only [Category.assoc]
    _ = ((Scheme.Modules.pullback q).map
          (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p' TA TB).inv ≫
        (Scheme.Modules.pullbackComp q p').hom.app (schemeTensor TA TB) ≫
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (q ≫ p') TA TB).hom) ≫
        schemeTensorMap ((Scheme.Modules.pullbackCongr hp).hom.app TA)
          ((Scheme.Modules.pullbackCongr hp).hom.app TB) ≫
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p TA TB).inv ≫
        (Scheme.Modules.pullback p).map eBase := by rw [h1']
    _ = (Scheme.Modules.pullback q).map
          (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p' TA TB).inv ≫
        (Scheme.Modules.pullbackComp q p').hom.app (schemeTensor TA TB) ≫
        ((Scheme.Modules.pullbackCongr hp).hom.app (schemeTensor TA TB) ≫
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p TA TB).hom) ≫
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p TA TB).inv ≫
        (Scheme.Modules.pullback p).map eBase := by
          simp only [Category.assoc]
          rw [← Category.assoc
            (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (q ≫ p') TA TB).hom,
            h2.symm, Category.assoc]
    _ = (Scheme.Modules.pullback q).map
          (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p' TA TB).inv ≫
        (Scheme.Modules.pullbackComp q p').hom.app (schemeTensor TA TB) ≫
        (Scheme.Modules.pullbackCongr hp).hom.app (schemeTensor TA TB) ≫
        (Scheme.Modules.pullback p).map eBase := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = (Scheme.Modules.pullback q).map
          (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p' TA TB).inv ≫
        (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback p').map eBase) ≫
        (Scheme.Modules.pullbackComp q p').hom.app TAB ≫
        (Scheme.Modules.pullbackCongr hp).hom.app TAB := by
          rw [hnat_e]

set_option backward.isDefEq.respectTransparency false in
/-- Heterogeneous transport wrapper around `pullbackTensorIso_naturality_comp`. -/
private theorem pullbackTensorIso_naturality_comp_of_heq {X Y Z : Scheme.{u}}
    (q : X ⟶ Y) (p' : Y ⟶ Z) (p : X ⟶ Z) (hp : q ≫ p' = p) (TA TB TAB : Z.Modules)
    (eBase : schemeTensor TA TB ⟶ TAB)
    (TA' : Y.Modules) (hTA' : TA' = (Scheme.Modules.pullback p').obj TA)
    (TB' : Y.Modules) (hTB' : TB' = (Scheme.Modules.pullback p').obj TB)
    (TAB' : Y.Modules) (hTAB' : TAB' = (Scheme.Modules.pullback p').obj TAB)
    (TA_out : X.Modules) (hTA : TA_out = (Scheme.Modules.pullback p).obj TA)
    (TB_out : X.Modules) (hTB : TB_out = (Scheme.Modules.pullback p).obj TB)
    (TAB_out : X.Modules) (hTAB : TAB_out = (Scheme.Modules.pullback p).obj TAB)
    (pa : (Scheme.Modules.pullback q).obj TA' ⟶ TA_out)
    (hpa : HEq pa ((Scheme.Modules.pullbackComp q p').hom.app TA ≫
      (Scheme.Modules.pullbackCongr hp).hom.app TA))
    (pb : (Scheme.Modules.pullback q).obj TB' ⟶ TB_out)
    (hpb : HEq pb ((Scheme.Modules.pullbackComp q p').hom.app TB ≫
      (Scheme.Modules.pullbackCongr hp).hom.app TB))
    (pab : (Scheme.Modules.pullback q).obj TAB' ⟶ TAB_out)
    (hpab : HEq pab ((Scheme.Modules.pullbackComp q p').hom.app TAB ≫
      (Scheme.Modules.pullbackCongr hp).hom.app TAB))
    (t' : schemeTensor TA' TB' ⟶ TAB')
    (ht' : HEq t' ((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p' TA TB).inv ≫
      (Scheme.Modules.pullback p').map eBase))
    (t : schemeTensor TA_out TB_out ⟶ TAB_out)
    (ht : HEq t ((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p TA TB).inv ≫
      (Scheme.Modules.pullback p).map eBase)) :
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q TA' TB').hom ≫
      schemeTensorMap pa pb ≫ t =
      (Scheme.Modules.pullback q).map t' ≫ pab := by
  subst hTA' hTB' hTAB' hTA hTB hTAB
  rw [eq_of_heq hpa, eq_of_heq hpb, eq_of_heq hpab, eq_of_heq ht', eq_of_heq ht]
  exact pullbackTensorIso_naturality_comp q p' p hp TA TB TAB eBase

set_option backward.isDefEq.respectTransparency false in
/-- Fast equality unpacking `(twistAtTensorIso D hproj A a b).hom`. -/
private lemma twistAtTensorIso_hom_eq {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) {A : Type u}
    [CommRing A] [Algebra k A] (a b : ℤ) :
    (twistAtTensorIso D hproj A a b).hom =
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (constCurveToCurve D A)
          (twistBase D hproj a) (twistBase D hproj b)).inv ≫
        (Scheme.Modules.pullback (constCurveToCurve D A)).map
          (twistBaseTensorIso D hproj a b).hom := by
  have h : twistAtTensorIso D hproj A a b =
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (constCurveToCurve D A)
          (twistBase D hproj a) (twistBase D hproj b)).symm ≪≫
        (Scheme.Modules.pullback (constCurveToCurve D A)).mapIso
          (twistBaseTensorIso D hproj a b) := rfl
  rw [h, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `twistAtTensorIso` under `CompatibleFormalSystem.constCurveProj D φ`. -/
theorem twistAtTensorIso_naturality {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) {A' A : Type u}
    [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] (φ : A' →ₐ[k] A) (a b : ℤ) :
    let q := CompatibleFormalSystem.constCurveProj D φ
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q
        (twistAt D hproj A' a) (twistAt D hproj A' b)).hom ≫
      schemeTensorMap (twistAtPullbackIso D hproj φ a).hom (twistAtPullbackIso D hproj φ b).hom ≫
      (twistAtTensorIso D hproj A a b).hom =
      (Scheme.Modules.pullback q).map (twistAtTensorIso D hproj A' a b).hom ≫
        (twistAtPullbackIso D hproj φ (a + b)).hom :=
  pullbackTensorIso_naturality_comp_of_heq (CompatibleFormalSystem.constCurveProj D φ)
    (constCurveToCurve D A') (constCurveToCurve D A) (constCurveProj_comp_toCurve D φ)
    (twistBase D hproj a) (twistBase D hproj b) (twistBase D hproj (a + b))
    (twistBaseTensorIso D hproj a b).hom
    (twistAt D hproj A' a) rfl
    (twistAt D hproj A' b) rfl
    (twistAt D hproj A' (a + b)) rfl
    (twistAt D hproj A a) rfl
    (twistAt D hproj A b) rfl
    (twistAt D hproj A (a + b)) rfl
    (twistAtPullbackIso D hproj φ a).hom (twistAtPullbackIso_hom_heq D hproj φ a)
    (twistAtPullbackIso D hproj φ b).hom (twistAtPullbackIso_hom_heq D hproj φ b)
    (twistAtPullbackIso D hproj φ (a + b)).hom (twistAtPullbackIso_hom_heq D hproj φ (a + b))
    (twistAtTensorIso D hproj A' a b).hom (heq_of_eq (twistAtTensorIso_hom_eq D hproj a b))
    (twistAtTensorIso D hproj A a b).hom (heq_of_eq (twistAtTensorIso_hom_eq D hproj a b))

/-- Decomposition of `schemeTensor (biproductMod r₁ M) (biproductMod r₂ N)` into a biproduct
indexed by `Fin (r₁ * r₂)`. -/
def biproductModTensorIso {X : Scheme.{u}} (r₁ r₂ : ℕ) (M N : X.Modules) :
    schemeTensor (biproductMod r₁ M) (biproductMod r₂ N) ≅
      biproductMod (r₁ * r₂) (schemeTensor M N) where
  hom := biproduct.lift fun k =>
    let ij := finProdFinEquiv.symm k
    schemeTensorMap (biproduct.π (fun _ : Fin r₁ => M) ij.1)
      (biproduct.π (fun _ : Fin r₂ => N) ij.2)
  inv := biproduct.desc fun k =>
    let ij := finProdFinEquiv.symm k
    schemeTensorMap (biproduct.ι (fun _ : Fin r₁ => M) ij.1)
      (biproduct.ι (fun _ : Fin r₂ => N) ij.2)
  hom_inv_id := by
    have hsum1 : ∑ i : Fin r₁, biproduct.π (fun _ : Fin r₁ => M) i ≫
        biproduct.ι (fun _ : Fin r₁ => M) i = 𝟙 (biproductMod r₁ M) :=
      biproduct.total
    have hsum2 : ∑ j : Fin r₂, biproduct.π (fun _ : Fin r₂ => N) j ≫
        biproduct.ι (fun _ : Fin r₂ => N) j = 𝟙 (biproductMod r₂ N) :=
      biproduct.total
    calc (biproduct.lift fun k => schemeTensorMap (biproduct.π _ (finProdFinEquiv.symm k).1)
          (biproduct.π _ (finProdFinEquiv.symm k).2)) ≫
        (biproduct.desc fun k => schemeTensorMap (biproduct.ι _ (finProdFinEquiv.symm k).1)
          (biproduct.ι _ (finProdFinEquiv.symm k).2))
        = ∑ k : Fin (r₁ * r₂),
            schemeTensorMap (biproduct.π _ (finProdFinEquiv.symm k).1)
              (biproduct.π _ (finProdFinEquiv.symm k).2) ≫
            schemeTensorMap (biproduct.ι _ (finProdFinEquiv.symm k).1)
              (biproduct.ι _ (finProdFinEquiv.symm k).2) :=
            biproduct.lift_desc
      _ = ∑ k : Fin (r₁ * r₂),
            schemeTensorMap
              (biproduct.π (fun _ : Fin r₁ => M) (finProdFinEquiv.symm k).1 ≫
                biproduct.ι (fun _ : Fin r₁ => M) (finProdFinEquiv.symm k).1)
              (biproduct.π (fun _ : Fin r₂ => N) (finProdFinEquiv.symm k).2 ≫
                biproduct.ι (fun _ : Fin r₂ => N) (finProdFinEquiv.symm k).2) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            exact (schemeTensorMap_comp _ _ _ _).symm
      _ = ∑ ij : Fin r₁ × Fin r₂,
            schemeTensorMap
              (biproduct.π (fun _ : Fin r₁ => M) ij.1 ≫ biproduct.ι (fun _ : Fin r₁ => M) ij.1)
              (biproduct.π (fun _ : Fin r₂ => N) ij.2 ≫ biproduct.ι (fun _ : Fin r₂ => N) ij.2) :=
            Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
      _ = ∑ i : Fin r₁, ∑ j : Fin r₂,
            schemeTensorMap
              (biproduct.π (fun _ : Fin r₁ => M) i ≫ biproduct.ι (fun _ : Fin r₁ => M) i)
              (biproduct.π (fun _ : Fin r₂ => N) j ≫ biproduct.ι (fun _ : Fin r₂ => N) j) :=
            Fintype.sum_prod_type _
      _ = schemeTensorMap (∑ i : Fin r₁, biproduct.π (fun _ : Fin r₁ => M) i ≫
              biproduct.ι (fun _ : Fin r₁ => M) i)
            (∑ j : Fin r₂, biproduct.π (fun _ : Fin r₂ => N) j ≫
              biproduct.ι (fun _ : Fin r₂ => N) j) := by
            have hl : ∀ (s : Finset (Fin r₁))
                (f : Fin r₁ → (biproductMod r₁ M ⟶ biproductMod r₁ M))
                (g : biproductMod r₂ N ⟶ biproductMod r₂ N),
                (∑ i ∈ s, schemeTensorMap (f i) g) =
                  schemeTensorMap (∑ i ∈ s, f i) g := by
              intro s f g
              induction s using Finset.induction_on with
              | empty => simp [schemeTensorMap_zero_left]
              | @insert a t ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, schemeTensorMap_add_left]
            have hr : ∀ (s : Finset (Fin r₂))
                (f : biproductMod r₁ M ⟶ biproductMod r₁ M)
                (g : Fin r₂ → (biproductMod r₂ N ⟶ biproductMod r₂ N)),
                (∑ j ∈ s, schemeTensorMap f (g j)) =
                  schemeTensorMap f (∑ j ∈ s, g j) := by
              intro s f g
              induction s using Finset.induction_on with
              | empty => simp [schemeTensorMap_zero_right]
              | @insert a t ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, schemeTensorMap_add_right]
            rw [← hl Finset.univ]
            refine Finset.sum_congr rfl fun i _ => ?_
            exact hr Finset.univ _ _
      _ = 𝟙 (schemeTensor (biproductMod r₁ M) (biproductMod r₂ N)) := by
            rw [hsum1, hsum2, schemeTensorMap_id]
  inv_hom_id := by
    apply biproduct.hom_ext
    intro k₁
    apply biproduct.hom_ext'
    intro k₂
    rw [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, ← schemeTensorMap_comp,
      Category.id_comp]
    by_cases h : k₁ = k₂
    · subst h
      rw [biproduct.ι_π_self, biproduct.ι_π_self, biproduct.ι_π_self, schemeTensorMap_id]
    · have hneq : (finProdFinEquiv.symm k₁).1 ≠ (finProdFinEquiv.symm k₂).1 ∨
          (finProdFinEquiv.symm k₁).2 ≠ (finProdFinEquiv.symm k₂).2 := by
        by_contra hcon
        push Not at hcon
        exact h (finProdFinEquiv.symm.injective (Prod.ext hcon.1 hcon.2))
      rw [biproduct.ι_π_ne _ (Ne.symm h)]
      rcases hneq with h1 | h2
      · rw [biproduct.ι_π_ne _ (Ne.symm h1), schemeTensorMap_zero_left]
      · rw [biproduct.ι_π_ne _ (Ne.symm h2), schemeTensorMap_zero_right]

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of `biproductModTensorIso` with `Scheme.Modules.pullback q`. -/
theorem biproductModTensorIso_pullback {X Y : Scheme.{u}} (q : X ⟶ Y) (r₁ r₂ : ℕ)
    (M N : Y.Modules) :
    (Scheme.Modules.pullback q).map (biproductModTensorIso r₁ r₂ M N).hom ≫
      (pullbackBiprodIso q (r₁ * r₂) (schemeTensor M N)).hom ≫
      biproduct.map
        (f := fun _ : Fin (r₁ * r₂) => (Scheme.Modules.pullback q).obj (schemeTensor M N))
        (g := fun _ : Fin (r₁ * r₂) =>
          schemeTensor ((Scheme.Modules.pullback q).obj M) ((Scheme.Modules.pullback q).obj N))
        (fun _ : Fin (r₁ * r₂) =>
          (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q M N).hom) =
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q
          (biproductMod r₁ M) (biproductMod r₂ N)).hom ≫
        schemeTensorMap (pullbackBiprodIso q r₁ M).hom (pullbackBiprodIso q r₂ N).hom ≫
        (biproductModTensorIso r₁ r₂ ((Scheme.Modules.pullback q).obj M)
          ((Scheme.Modules.pullback q).obj N)).hom := by
  apply biproduct.hom_ext
  intro k
  simp only [biproductModTensorIso, Category.assoc, biproduct.map_π, biproduct.lift_π]
  have hpi : (pullbackBiprodIso q (r₁ * r₂) (schemeTensor M N)).hom ≫ biproduct.π _ k =
      (Scheme.Modules.pullback q).map (biproduct.π (fun _ : Fin (r₁ * r₂) => schemeTensor M N) k) := by
    dsimp only [pullbackBiprodIso]
    rw [Functor.mapBiproduct_hom, biproduct.lift_π]
  rw [← Category.assoc (pullbackBiprodIso q (r₁ * r₂) (schemeTensor M N)).hom (biproduct.π _ k),
    ← Category.assoc ((Scheme.Modules.pullback q).map _), hpi, ← CategoryTheory.Functor.map_comp,
    biproduct.lift_π]
  have hnat := (Stacks.RingedSpace.comparisonNatTrans q.toLRSHom.toShHom).naturality
    ((biproduct.π (fun _ : Fin r₁ => M) (finProdFinEquiv.symm k).1,
      biproduct.π (fun _ : Fin r₂ => N) (finProdFinEquiv.symm k).2) :
        (biproductMod r₁ M, biproductMod r₂ N) ⟶ (M, N))
  have hnat' : (Scheme.Modules.pullback q).map
        (schemeTensorMap (biproduct.π (fun _ : Fin r₁ => M) (finProdFinEquiv.symm k).1)
          (biproduct.π (fun _ : Fin r₂ => N) (finProdFinEquiv.symm k).2)) ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q M N).hom =
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q (biproductMod r₁ M)
        (biproductMod r₂ N)).hom ≫
      schemeTensorMap ((Scheme.Modules.pullback q).map
          (biproduct.π (fun _ : Fin r₁ => M) (finProdFinEquiv.symm k).1))
        ((Scheme.Modules.pullback q).map
          (biproduct.π (fun _ : Fin r₂ => N) (finProdFinEquiv.symm k).2)) := hnat
  rw [hnat']
  congr 1
  rw [← schemeTensorMap_comp]
  have h1 : (pullbackBiprodIso q r₁ M).hom ≫ biproduct.π _ (finProdFinEquiv.symm k).1 =
      (Scheme.Modules.pullback q).map (biproduct.π _ (finProdFinEquiv.symm k).1) := by
    dsimp only [pullbackBiprodIso]; rw [Functor.mapBiproduct_hom, biproduct.lift_π]
  have h2 : (pullbackBiprodIso q r₂ N).hom ≫ biproduct.π _ (finProdFinEquiv.symm k).2 =
      (Scheme.Modules.pullback q).map (biproduct.π _ (finProdFinEquiv.symm k).2) := by
    dsimp only [pullbackBiprodIso]; rw [Functor.mapBiproduct_hom, biproduct.lift_π]
  rw [h1, h2]

/-- Two-variable cokernel descent over an arbitrary sheaf of commutative rings `R` on a
topological space `X`. -/
def descTensorCokernelOf {X : TopCat.{u}} (R : TopCat.Sheaf CommRingCat.{u} X)
    {F₂ F₁ Q M : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf R)} (d : F₂ ⟶ F₁)
    (p : F₁ ⟶ Q) (hp : d ≫ p = 0) (hc : IsColimit (CokernelCofork.ofπ p hp)) [Epi p]
    (φ : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj F₁).obj F₁ ⟶ M)
    (hL : tensorMapOf R d (𝟙 F₁) ≫ φ = 0)
    (hR : tensorMapOf R (𝟙 F₁) d ≫ φ = 0) :
    { ψ : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj Q).obj Q ⟶ M //
      tensorMapOf R p p ≫ ψ = φ } := by
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R
  have _ : PreservesColimit (parallelPair d 0) (T.flip.obj F₁) :=
    SheafOfModules.preservesColimitsOfSize_sheafTensor_flip_obj.{u, u, u, 0, 0}
      (R := R) F₁ (parallelPair d 0)
  have _ : (T.flip.obj F₁).Additive := sheafTensor_flip_additive R F₁
  let hcR := isColimitCoforkMapOfIsColimit' (T.flip.obj F₁) hp hc
  have hL' : ((T.flip.obj F₁).map d) ≫ φ = 0 := by
    calc ((T.flip.obj F₁).map d) ≫ φ
        = ((T.map d).app F₁ ≫ (T.obj F₁).map (𝟙 F₁)) ≫ φ := by
            rw [(T.obj F₁).map_id, Category.comp_id]; rfl
      _ = tensorMapOf R d (𝟙 F₁) ≫ φ := rfl
      _ = 0 := hL
  let φL_sub := CokernelCofork.IsColimit.desc' hcR φ hL'
  let φL : (T.obj Q).obj F₁ ⟶ M := φL_sub.1
  have hφL : (T.map p).app F₁ ≫ φL = φ := φL_sub.2
  have _ : PreservesColimitsOfShape WalkingSpan (T.flip.obj F₂) :=
    ⟨fun {K} => SheafOfModules.preservesColimitsOfSize_sheafTensor_flip_obj.{u, u, u, 0, 0}
      (R := R) F₂ K⟩
  have hepi : Epi ((T.map p).app F₂) := Functor.map_epi (T.flip.obj F₂) p
  have hR_φL : (T.obj Q).map d ≫ φL = 0 := by
    apply (cancel_epi ((T.map p).app F₂)).mp
    rw [comp_zero, ← Category.assoc, ← (T.map p).naturality d, Category.assoc, hφL]
    calc (T.obj F₁).map d ≫ φ
        = ((T.map (𝟙 F₁)).app F₂ ≫ (T.obj F₁).map d) ≫ φ := by
            rw [T.map_id, NatTrans.id_app, Category.id_comp]
      _ = tensorMapOf R (𝟙 F₁) d ≫ φ := rfl
      _ = 0 := hR
  have _ : PreservesColimit (parallelPair d 0) (T.obj Q) :=
    SheafOfModules.preservesColimitsOfSize_sheafTensor_obj.{u, u, u, 0, 0}
      (R := R) Q (parallelPair d 0)
  have _ : (T.obj Q).Additive := sheafTensor_obj_additive R Q
  let hcL := isColimitCoforkMapOfIsColimit' (T.obj Q) hp hc
  let ψ_sub := CokernelCofork.IsColimit.desc' hcL φL hR_φL
  let ψ : (T.obj Q).obj Q ⟶ M := ψ_sub.1
  refine ⟨ψ, ?_⟩
  have hψ : (T.obj Q).map p ≫ ψ = φL := ψ_sub.2
  calc tensorMapOf R p p ≫ ψ
      = (T.map p).app F₁ ≫ (T.obj Q).map p ≫ ψ := Category.assoc _ _ _
    _ = (T.map p).app F₁ ≫ φL := by rw [hψ]
    _ = φ := hφL

/-- Two-variable cokernel descent out of `schemeTensor (cokernel d) (cokernel d)` via right
exactness of `sheafTensor`. -/
def descTensorCokernel {X : Scheme.{u}} {F₂ F₁ M : X.Modules} (d : F₂ ⟶ F₁)
    (φ : schemeTensor F₁ F₁ ⟶ M)
    (hL : schemeTensorMap d (𝟙 F₁) ≫ φ = 0)
    (hR : schemeTensorMap (𝟙 F₁) d ≫ φ = 0) :
    { ψ : schemeTensor (cokernel d) (cokernel d) ⟶ M //
      schemeTensorMap (cokernel.π d) (cokernel.π d) ≫ ψ = φ } :=
  @descTensorCokernelOf _ X.toRingedSpace.sheaf F₂ F₁ (cokernel d) M d
    (cokernel.π d) (cokernel.condition d) (cokernelIsCokernel d)
    (inferInstance : Epi (cokernel.π d)) φ hL hR

end SimplyBranched.Deformation
