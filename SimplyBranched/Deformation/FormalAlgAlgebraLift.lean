/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgAlgebraLiftHelpers
public import SimplyBranched.Deformation.FormalAlgTwistSections

/-!
# Lifting the unit and multiplication morphisms to `formalModule`

This module equips the cover pushforwards `𝒜_n := pushforwardStructureSheaf (sys.defAt n).cover.toHom`
with their canonical unit and multiplication morphisms and lifts them across all levels `n : ℕ`
to `formalModule D hproj sys`:

* `pushforwardStructureSheafMul` and its base-change compatibility `pushforwardStructureSheafMul_naturality`.
* `isoBiprodTensorTwist` and `isoBiprodTensorTwist_naturality`: unified adapter identifying
  `schemeTensor (biproductMod s₁ (twistAt B (-a))) (biproductMod s₂ (twistAt B (-b)))` with
  `biproductMod (s₁ * s₂) (twistAt B (-(a + b)))` naturally in `B`.
* `formalUnit` (`η_∞`) and `formalUnit_pullback`.
* `formalMul` (`μ_∞`) and `formalMul_pullback`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.AffineBaseChange Stacks.SheafOfModules.TensorStalkRingedSpace
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

section PushforwardStructureSheafAlgebra

/-- Presheaf-level bilinear multiplication out of `M.val ⊗ M.val` into `M.val` for
`M := pushforwardStructureSheaf f`. -/
def pushforwardStructureSheafMulPre {X S : Scheme.{u}} (f : X ⟶ S) :
    PresheafOfModules.tensorObj (O := S.toRingedSpace.presheaf)
        (Stacks.Morphisms.pushforwardStructureSheaf f).val
        (Stacks.Morphisms.pushforwardStructureSheaf f).val ⟶
      (Stacks.Morphisms.pushforwardStructureSheaf f).val :=
  PresheafOfModules.tensorMk
    (fun U (x y : Γ(X, f ⁻¹ᵁ U.unop)) => x * y)
    (fun U (x x' y : Γ(X, f ⁻¹ᵁ U.unop)) => add_mul x x' y)
    (fun U r (x y : Γ(X, f ⁻¹ᵁ U.unop)) => by
      change ((f.app U.unop).hom r * x) * y = (f.app U.unop).hom r * (x * y)
      exact mul_assoc _ _ _)
    (fun U (x y y' : Γ(X, f ⁻¹ᵁ U.unop)) => mul_add x y y')
    (fun U r (x y : Γ(X, f ⁻¹ᵁ U.unop)) => by
      change x * ((f.app U.unop).hom r * y) = (f.app U.unop).hom r * (x * y)
      exact mul_left_comm _ _ _)
    (fun {U V} i (x y : Γ(X, f ⁻¹ᵁ U.unop)) =>
      map_mul (X.presheaf.map ((Opens.map f.base).op.map i)).hom x y)

/-- Canonical multiplication `schemeTensor (f_* 𝒪_X) (f_* 𝒪_X) ⟶ f_* 𝒪_X` on the pushforward
structure sheaf of a scheme morphism `f : X ⟶ S`. -/
def pushforwardStructureSheafMul {X S : Scheme.{u}} (f : X ⟶ S) :
    schemeTensor (Stacks.Morphisms.pushforwardStructureSheaf f)
        (Stacks.Morphisms.pushforwardStructureSheaf f) ⟶
      Stacks.Morphisms.pushforwardStructureSheaf f :=
  ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
      (⟨S.toRingedSpace.presheaf, S.toRingedSpace.IsSheaf⟩ :
        TopCat.Sheaf CommRingCat.{u} S)).homEquiv
    (PresheafOfModules.tensorObj (O := S.toRingedSpace.presheaf)
      (Stacks.Morphisms.pushforwardStructureSheaf f).val
      (Stacks.Morphisms.pushforwardStructureSheaf f).val)
    (Stacks.Morphisms.pushforwardStructureSheaf f)).symm
    (pushforwardStructureSheafMulPre f)

/-- On pure tensors of local sections, `pushforwardStructureSheafMul f` is section multiplication. -/
theorem pushforwardStructureSheafMul_tmul {X S : Scheme.{u}} (f : X ⟶ S)
    (U : S.Opensᵒᵖ) (x y : Γ(X, f ⁻¹ᵁ U.unop)) :
    ((pushforwardStructureSheafMul f).val.app U).hom
        (toTensorSheafSection S.toRingedSpace
          (Stacks.Morphisms.pushforwardStructureSheaf f)
          (Stacks.Morphisms.pushforwardStructureSheaf f) U (x ⊗ₜ[S.presheaf.obj U] y)) =
      x * y := by
  let M := Stacks.Morphisms.pushforwardStructureSheaf f
  let R : TopCat.Sheaf CommRingCat.{u} S := ⟨S.toRingedSpace.presheaf, S.toRingedSpace.IsSheaf⟩
  let adj := Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction R
  let P := PresheafOfModules.tensorObj (O := S.toRingedSpace.presheaf) M.val M.val
  have heq : adj.unit.app P ≫
      (SheafOfModules.forget (Stacks.SheafOfModules.Tensor.ringSheaf R)).map
        (pushforwardStructureSheafMul f) = pushforwardStructureSheafMulPre f :=
    (adj.homEquiv_unit (f := pushforwardStructureSheafMul f)).symm.trans
      ((adj.homEquiv P M).apply_symm_apply (pushforwardStructureSheafMulPre f))
  have h1 : ((pushforwardStructureSheafMul f).val.app U).hom
      (toTensorSheafSection S.toRingedSpace M M U (x ⊗ₜ[S.presheaf.obj U] y)) =
      ((pushforwardStructureSheafMulPre f).app U).hom (x ⊗ₜ[S.presheaf.obj U] y) := by
    have hcon : ((pushforwardStructureSheafMul f).val.app U)
        (PresheafOfModules.Hom.app (adj.unit.app P) U (x ⊗ₜ[S.presheaf.obj U] y)) =
        (pushforwardStructureSheafMulPre f).app U (x ⊗ₜ[S.presheaf.obj U] y) :=
      congrArg (fun k : P ⟶ M.val => k.app U (x ⊗ₜ[S.presheaf.obj U] y)) heq
    have hunit : toTensorSheafSection S.toRingedSpace M M U (x ⊗ₜ[S.presheaf.obj U] y) =
        PresheafOfModules.Hom.app (adj.unit.app P) U (x ⊗ₜ[S.presheaf.obj U] y) := by
      change PresheafOfModules.Hom.app
          ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction R).unit.app P) U
          (x ⊗ₜ[S.presheaf.obj U] y) =
        PresheafOfModules.Hom.app (adj.unit.app P) U (x ⊗ₜ[S.presheaf.obj U] y)
      exact (Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app_app_apply
        R P U (x ⊗ₜ[S.presheaf.obj U] y)).symm
    change ((pushforwardStructureSheafMul f).val.app U)
        (toTensorSheafSection S.toRingedSpace M M U (x ⊗ₜ[S.presheaf.obj U] y)) =
      (pushforwardStructureSheafMulPre f).app U (x ⊗ₜ[S.presheaf.obj U] y)
    rw [hunit]
    exact hcon
  let x' : M.val.obj U := x
  let y' : M.val.obj U := y
  refine h1.trans ?_
  change PresheafOfModules.Hom.app (pushforwardStructureSheafMulPre f) U (x' ⊗ₜ y') =
    (x * y : Γ(X, f ⁻¹ᵁ U.unop))
  dsimp only [pushforwardStructureSheafMulPre]
  exact PresheafOfModules.tensorMk_tmul _ _ _ _ _ _ U x' y'

/-- Open-preimage containment `f' ⁻¹ᵁ (g ⁻¹ᵁ U) ≤ g' ⁻¹ᵁ (f ⁻¹ᵁ U)` from `sq.w`. -/
lemma preimage_le_of_sq_w {X S X' S' : Scheme.{u}}
    {f : X ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S}
    (sq : IsPullback g' f' f g) (U : S.Opens) :
    f' ⁻¹ᵁ (g ⁻¹ᵁ U) ≤ g' ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, ← sq.w, Scheme.Hom.comp_preimage]

/-- Two morphisms out of `schemeTensor F G` on a scheme `X` are equal if they agree on
`toTensorSheafSection X.toRingedSpace F G U (x ⊗ₜ y)`. -/
lemma schemeTensor_hom_ext {X : Scheme.{u}} (F G H : X.Modules)
    {φ ψ : schemeTensor F G ⟶ H}
    (h : ∀ (U : X.Opensᵒᵖ) (x : F.val.obj U) (y : G.val.obj U),
      (φ.val.app U).hom (toTensorSheafSection X.toRingedSpace F G U (x ⊗ₜ[X.presheaf.obj U] y)) =
      (ψ.val.app U).hom (toTensorSheafSection X.toRingedSpace F G U (x ⊗ₜ[X.presheaf.obj U] y))) :
    φ = ψ := by
  let R : TopCat.Sheaf CommRingCat.{u} X := ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩
  let adj := Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction R
  let P := PresheafOfModules.tensorObj (O := X.toRingedSpace.presheaf) F.val G.val
  apply (adj.homEquiv P H).injective
  refine (adj.homEquiv_unit (f := φ)).trans (Eq.trans ?_ (adj.homEquiv_unit (f := ψ)).symm)
  refine PresheafOfModules.hom_ext fun U => ModuleCat.tensor_ext fun x y => ?_
  have hunit : PresheafOfModules.Hom.app (adj.unit.app P) U (x ⊗ₜ[X.presheaf.obj U] y) =
      toTensorSheafSection X.toRingedSpace F G U (x ⊗ₜ[X.presheaf.obj U] y) := by
    change PresheafOfModules.Hom.app (adj.unit.app P) U (x ⊗ₜ[X.presheaf.obj U] y) =
      PresheafOfModules.Hom.app
        ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction R).unit.app P) U
        (x ⊗ₜ[X.presheaf.obj U] y)
    exact Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app_app_apply
      R P U (x ⊗ₜ[X.presheaf.obj U] y)
  change (φ.val.app U).hom (PresheafOfModules.Hom.app (adj.unit.app P) U (x ⊗ₜ[X.presheaf.obj U] y)) =
    (ψ.val.app U).hom (PresheafOfModules.Hom.app (adj.unit.app P) U (x ⊗ₜ[X.presheaf.obj U] y))
  rw [hunit]
  exact h U x y

/-- Evaluation of the adjoint transpose of `(pullbackPushforwardStructureSheafIso sq).hom` on a
section over an open `U : S.Opens`. -/
theorem homEquiv_pullbackPushforwardStructureSheafIso_apply
    {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S}
    (sq : IsPullback g' f' f g) [IsAffineHom f] (U : S.Opensᵒᵖ)
    (x : Γ(X, f ⁻¹ᵁ U.unop)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        (pullbackPushforwardStructureSheafIso sq).hom).val.app U).hom x =
      (X'.presheaf.map (homOfLE (preimage_le_of_sq_w sq U.unop)).op).hom
        ((g'.app (f ⁻¹ᵁ U.unop)).hom x) := by
  let e := pullbackPushforwardStructureSheafIso sq
  have he_adj : (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ e.hom =
      (Scheme.Modules.pushforward f).map (structureUnitHom g') ≫
        (Stacks.AlgebraicGeometry.AffinePushforward.pushforwardSquareIso sq.w).hom.app
          (unitObj X') := by
    dsimp only [e, pullbackPushforwardStructureSheafIso, Iso.trans_hom, Iso.symm_hom]
    change (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      ((Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans sq.w).app (unitObj X) ≫
        (Scheme.Modules.pushforward f').map (pullbackUnitIso g').hom) = _
    rw [Adjunction.homEquiv_naturality_right, homEquiv_baseChangeNatTrans sq.w (unitObj X),
      Category.assoc]
    have hnat : (Stacks.AlgebraicGeometry.AffinePushforward.pushforwardSquareIso sq.w).hom.app
            ((Scheme.Modules.pullback g').obj (unitObj X)) ≫
          (Scheme.Modules.pushforward g).map
            ((Scheme.Modules.pushforward f').map (pullbackUnitIso g').hom) =
        (Scheme.Modules.pushforward f).map
            ((Scheme.Modules.pushforward g').map (pullbackUnitIso g').hom) ≫
          (Stacks.AlgebraicGeometry.AffinePushforward.pushforwardSquareIso sq.w).hom.app
            (unitObj X') :=
      ((Stacks.AlgebraicGeometry.AffinePushforward.pushforwardSquareIso sq.w).hom.naturality
        (pullbackUnitIso g').hom).symm
    exact (congrArg
      (fun z => (Scheme.Modules.pushforward f).map
        ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app (unitObj X)) ≫ z)
      hnat).trans (map_unit_comp_map_map_pullbackUnitIso sq.w)
  rw [he_adj]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `pushforwardStructureSheafMul` under Cartesian pullback along `sq`. -/
theorem pushforwardStructureSheafMul_naturality
    {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S}
    (sq : IsPullback g' f' f g) [IsAffineHom f] :
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso g
        (Stacks.Morphisms.pushforwardStructureSheaf f)
        (Stacks.Morphisms.pushforwardStructureSheaf f)).hom ≫
      schemeTensorMap (pullbackPushforwardStructureSheafIso sq).hom
        (pullbackPushforwardStructureSheafIso sq).hom ≫
      pushforwardStructureSheafMul f' =
      (Scheme.Modules.pullback g).map (pushforwardStructureSheafMul f) ≫
        (pullbackPushforwardStructureSheafIso sq).hom := by
  let M := Stacks.Morphisms.pushforwardStructureSheaf f
  let M' := Stacks.Morphisms.pushforwardStructureSheaf f'
  let e := pullbackPushforwardStructureSheafIso sq
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  apply (adj.homEquiv (schemeTensor M M) M').injective
  refine schemeTensor_hom_ext M M _ fun U x y => ?_
  let x' : Γ(X, f ⁻¹ᵁ U.unop) := x
  let y' : Γ(X, f ⁻¹ᵁ U.unop) := y
  have hcomp_eq : (adj.homEquiv (schemeTensor M M) M'
      ((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso g M M).hom ≫
        schemeTensorMap e.hom e.hom ≫ pushforwardStructureSheafMul f')) =
      (adj.homEquiv (schemeTensor M M) (schemeTensor ((Scheme.Modules.pullback g).obj M)
        ((Scheme.Modules.pullback g).obj M))
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso g M M).hom) ≫
      (Scheme.Modules.pushforward g).map
        (schemeTensorMap e.hom e.hom ≫ pushforwardStructureSheafMul f') := by
    rw [← Category.assoc]
    exact adj.homEquiv_naturality_right _ _
  have hrhs_eq : adj.homEquiv (schemeTensor M M) M'
      ((Scheme.Modules.pullback g).map (pushforwardStructureSheafMul f) ≫ e.hom) =
      pushforwardStructureSheafMul f ≫ adj.homEquiv M M' e.hom := by
    change adj.homEquiv _ _ ((Scheme.Modules.pullback g).map (pushforwardStructureSheafMul f) ≫
      e.hom) = _
    exact Adjunction.homEquiv_naturality_left _ _ _
  have hL : (((adj.homEquiv (schemeTensor M M) M'
      ((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso g M M).hom ≫
        schemeTensorMap e.hom e.hom ≫ pushforwardStructureSheafMul f')).val.app U).hom)
      (toTensorSheafSection S.toRingedSpace M M U (x ⊗ₜ[S.presheaf.obj U] y)) =
      (X'.presheaf.map (homOfLE (preimage_le_of_sq_w sq U.unop)).op).hom
        ((g'.app (f ⁻¹ᵁ U.unop)).hom x') *
      (X'.presheaf.map (homOfLE (preimage_le_of_sq_w sq U.unop)).op).hom
        ((g'.app (f ⁻¹ᵁ U.unop)).hom y') := by
    rw [hcomp_eq]
    have hcg : (((adj.homEquiv (schemeTensor M M) _
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso g M M).hom).val.app U).hom)
        (toTensorSheafSection S.toRingedSpace M M U (x ⊗ₜ[S.presheaf.obj U] y)) =
        toTensorSheafSection S'.toRingedSpace ((Scheme.Modules.pullback g).obj M)
          ((Scheme.Modules.pullback g).obj M) (op (g ⁻¹ᵁ U.unop))
          (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom M U x ⊗ₜ[S'.presheaf.obj (op (g ⁻¹ᵁ U.unop))]
            Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom M U y) :=
      Stacks.RingedSpace.comparison_homEquiv_unit_tmul g.toLRSHom.toShHom M M U x y
    change (((Scheme.Modules.pushforward g).map
        (schemeTensorMap e.hom e.hom ≫ pushforwardStructureSheafMul f')).val.app U).hom
        (((adj.homEquiv (schemeTensor M M) _
          (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso g M M).hom).val.app U).hom
          (toTensorSheafSection S.toRingedSpace M M U (x ⊗ₜ[S.presheaf.obj U] y))) = _
    rw [hcg]
    let u1 := Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom M U x
    let u2 := Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom M U y
    let ax : Γ(X', f' ⁻¹ᵁ (g ⁻¹ᵁ U.unop)) := (e.hom.val.app (op (g ⁻¹ᵁ U.unop))).hom u1
    let ay : Γ(X', f' ⁻¹ᵁ (g ⁻¹ᵁ U.unop)) := (e.hom.val.app (op (g ⁻¹ᵁ U.unop))).hom u2
    have htm : ((schemeTensorMap e.hom e.hom).val.app (op (g ⁻¹ᵁ U.unop))).hom
        (toTensorSheafSection S'.toRingedSpace ((Scheme.Modules.pullback g).obj M)
          ((Scheme.Modules.pullback g).obj M) (op (g ⁻¹ᵁ U.unop))
          (u1 ⊗ₜ[S'.presheaf.obj (op (g ⁻¹ᵁ U.unop))] u2)) =
        toTensorSheafSection S'.toRingedSpace M' M' (op (g ⁻¹ᵁ U.unop))
          (ax ⊗ₜ[S'.presheaf.obj (op (g ⁻¹ᵁ U.unop))] ay) :=
      Stacks.RingedSpace.tensorSheaf_map_unit_tmul S'.toRingedSpace e.hom e.hom
        (op (g ⁻¹ᵁ U.unop)) u1 u2
    change ((pushforwardStructureSheafMul f').val.app (op (g ⁻¹ᵁ U.unop))).hom
      (((schemeTensorMap e.hom e.hom).val.app (op (g ⁻¹ᵁ U.unop))).hom
        (toTensorSheafSection S'.toRingedSpace ((Scheme.Modules.pullback g).obj M)
          ((Scheme.Modules.pullback g).obj M) (op (g ⁻¹ᵁ U.unop))
          (u1 ⊗ₜ[S'.presheaf.obj (op (g ⁻¹ᵁ U.unop))] u2))) = _
    rw [htm, pushforwardStructureSheafMul_tmul f' (op (g ⁻¹ᵁ U.unop)) ax ay]
    have hx : ax = (((adj.homEquiv M M' e.hom).val.app U).hom x) :=
      (Stacks.RingedSpace.homEquiv_val_app g.toLRSHom.toShHom M M' e.hom U x).symm
    have hy : ay = (((adj.homEquiv M M' e.hom).val.app U).hom y) :=
      (Stacks.RingedSpace.homEquiv_val_app g.toLRSHom.toShHom M M' e.hom U y).symm
    rw [hx, hy, homEquiv_pullbackPushforwardStructureSheafIso_apply sq U x',
      homEquiv_pullbackPushforwardStructureSheafIso_apply sq U y']
  have hR : (((adj.homEquiv (schemeTensor M M) M'
      ((Scheme.Modules.pullback g).map (pushforwardStructureSheafMul f) ≫ e.hom)).val.app U).hom)
      (toTensorSheafSection S.toRingedSpace M M U (x ⊗ₜ[S.presheaf.obj U] y)) =
      (X'.presheaf.map (homOfLE (preimage_le_of_sq_w sq U.unop)).op).hom
        ((g'.app (f ⁻¹ᵁ U.unop)).hom (x' * y')) := by
    rw [hrhs_eq]
    change ((adj.homEquiv M M' e.hom).val.app U).hom
      (((pushforwardStructureSheafMul f).val.app U).hom
        (toTensorSheafSection S.toRingedSpace M M U (x' ⊗ₜ[S.presheaf.obj U] y'))) = _
    rw [pushforwardStructureSheafMul_tmul f U x' y',
      homEquiv_pullbackPushforwardStructureSheafIso_apply sq U (x' * y')]
  rw [hL, hR, map_mul, map_mul]

end PushforwardStructureSheafAlgebra

/-- Composition compatibility for `biproduct.map`. -/
lemma biproduct_map_comp {𝒞 : Type*} [Category 𝒞] [HasZeroMorphisms 𝒞]
    {ι : Type*} {F G H : ι → 𝒞} [HasBiproduct F] [HasBiproduct G] [HasBiproduct H]
    (f : ∀ i, F i ⟶ G i) (g : ∀ i, G i ⟶ H i) :
    biproduct.map (fun i => f i ≫ g i) = biproduct.map f ≫ biproduct.map g := by
  apply biproduct.hom_ext'
  intro j
  simp only [biproduct.ι_map_assoc, biproduct.ι_map, Category.assoc]

section BiprodTensorTwistAdapter

variable {k : Type u} [Field k] (D : SmoothCurve k)
variable (hproj : Stacks.HProjective.IsHProjective D.str)

/-- Canonical identification `biproductMod (s₁ * s₂) (twistAt B (-(a + b))) ≅
schemeTensor (biproductMod s₁ (twistAt B (-a))) (biproductMod s₂ (twistAt B (-b)))`. -/
def isoBiprodTensorTwist (B : Type u) [CommRing B] [Algebra k B]
    (s₁ s₂ : ℕ) (a b : ℤ) :
    biproductMod (s₁ * s₂) (twistAt D hproj B (-(a + b))) ≅
      schemeTensor (biproductMod s₁ (twistAt D hproj B (-a)))
        (biproductMod s₂ (twistAt D hproj B (-b))) :=
  biproduct.mapIso (fun _ : Fin (s₁ * s₂) =>
      eqToIso (congrArg (twistAt D hproj B) (Int.neg_add (a := a) (b := b))) ≪≫
        (twistAtTensorIso D hproj B (-a) (-b)).symm) ≪≫
    (biproductModTensorIso s₁ s₂ (twistAt D hproj B (-a)) (twistAt D hproj B (-b))).symm

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `isoBiprodTensorTwist` under pullback along `CompatibleFormalSystem.constCurveProj D φ`. -/
theorem isoBiprodTensorTwist_naturality
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
    (φ : A' →ₐ[k] A) (s₁ s₂ : ℕ) (a b : ℤ) :
    let q := CompatibleFormalSystem.constCurveProj D φ
    (twistAtBiprodPullbackIso D hproj φ (s₁ * s₂) (-(a + b))).inv ≫
      (Scheme.Modules.pullback q).map (isoBiprodTensorTwist D hproj A' s₁ s₂ a b).hom ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q
        (biproductMod s₁ (twistAt D hproj A' (-a)))
        (biproductMod s₂ (twistAt D hproj A' (-b)))).hom ≫
      schemeTensorMap (twistAtBiprodPullbackIso D hproj φ s₁ (-a)).hom
        (twistAtBiprodPullbackIso D hproj φ s₂ (-b)).hom =
      (isoBiprodTensorTwist D hproj A s₁ s₂ a b).hom := by
  intro q
  let e_eq (B : Type u) [CommRing B] [Algebra k B] :=
    eqToIso (congrArg (twistAt D hproj B) (Int.neg_add (a := a) (b := b)))
  have he_eq_nat : (twistAtPullbackIso D hproj φ (-(a + b))).inv ≫
      (Scheme.Modules.pullback q).map (e_eq A').hom =
      (e_eq A).hom ≫ (twistAtPullbackIso D hproj φ (-a + -b)).inv := by
    have hdeg : -(a + b) = -a + -b := Int.neg_add (a := a) (b := b)
    have hgen : ∀ (d₁ d₂ : ℤ) (hd : d₁ = d₂),
        (twistAtPullbackIso D hproj φ d₁).inv ≫
          (Scheme.Modules.pullback q).map (eqToIso (congrArg (twistAt D hproj A') hd)).hom =
          (eqToIso (congrArg (twistAt D hproj A) hd)).hom ≫
            (twistAtPullbackIso D hproj φ d₂).inv := by
      intro d₁ d₂ hd
      subst hd
      change _ ≫ (Scheme.Modules.pullback q).map (𝟙 _) = 𝟙 _ ≫ _
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    exact hgen (-(a + b)) (-a + -b) hdeg
  have htw_nat : (twistAtPullbackIso D hproj φ (-a + -b)).inv ≫
      (Scheme.Modules.pullback q).map (twistAtTensorIso D hproj A' (-a) (-b)).inv ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q
        (twistAt D hproj A' (-a)) (twistAt D hproj A' (-b))).hom ≫
      schemeTensorMap (twistAtPullbackIso D hproj φ (-a)).hom
        (twistAtPullbackIso D hproj φ (-b)).hom =
      (twistAtTensorIso D hproj A (-a) (-b)).inv := by
    have ht := twistAtTensorIso_naturality D hproj φ (-a) (-b)
    have ht' := congrArg (fun z =>
      (twistAtPullbackIso D hproj φ (-a + -b)).inv ≫
        (Scheme.Modules.pullback q).map (twistAtTensorIso D hproj A' (-a) (-b)).inv ≫
        z ≫ (twistAtTensorIso D hproj A (-a) (-b)).inv) ht
    dsimp only [q] at ht' ⊢
    simp only [Category.assoc] at ht'
    rw [Iso.hom_inv_id, Category.comp_id, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc] at ht'
    exact ht'
  have hbip := biproductModTensorIso_pullback q s₁ s₂ (twistAt D hproj A' (-a))
    (twistAt D hproj A' (-b))
  have hbip' : (pullbackBiprodIso q (s₁ * s₂) (schemeTensor (twistAt D hproj A' (-a))
        (twistAt D hproj A' (-b)))).inv ≫
      (Scheme.Modules.pullback q).map (biproductModTensorIso s₁ s₂ (twistAt D hproj A' (-a))
        (twistAt D hproj A' (-b))).inv ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q
        (biproductMod s₁ (twistAt D hproj A' (-a)))
        (biproductMod s₂ (twistAt D hproj A' (-b)))).hom ≫
      schemeTensorMap (pullbackBiprodIso q s₁ (twistAt D hproj A' (-a))).hom
        (pullbackBiprodIso q s₂ (twistAt D hproj A' (-b))).hom =
      biproduct.map (fun _ : Fin (s₁ * s₂) =>
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q
          (twistAt D hproj A' (-a)) (twistAt D hproj A' (-b))).hom) ≫
        (biproductModTensorIso s₁ s₂ ((Scheme.Modules.pullback q).obj (twistAt D hproj A' (-a)))
          ((Scheme.Modules.pullback q).obj (twistAt D hproj A' (-b)))).inv := by
    have hs := congrArg (fun z =>
      (pullbackBiprodIso q (s₁ * s₂) _).inv ≫
        (Scheme.Modules.pullback q).map (biproductModTensorIso s₁ s₂ _ _).inv ≫
        z ≫ (biproductModTensorIso s₁ s₂ _ _).inv) hbip
    simp only [Category.assoc] at hs
    rw [Iso.hom_inv_id, Category.comp_id,
      ← Category.assoc ((Scheme.Modules.pullback q).map
        (biproductModTensorIso s₁ s₂ (twistAt D hproj A' (-a)) (twistAt D hproj A' (-b))).inv),
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.inv_hom_id_assoc] at hs
    exact hs.symm
  dsimp only [isoBiprodTensorTwist]
  simp only [biproduct.mapIso_hom, Iso.trans_hom, Iso.symm_hom]
  rw [Functor.map_comp, Category.assoc]
  have hstep2 : (twistAtBiprodPullbackIso D hproj φ (s₁ * s₂) (-(a + b))).inv ≫
      (Scheme.Modules.pullback q).map
        (biproduct.map (fun _ : Fin (s₁ * s₂) =>
          (eqToIso (congrArg (twistAt D hproj A') (Int.neg_add (a := a) (b := b)))).hom ≫
            (twistAtTensorIso D hproj A' (-a) (-b)).inv)) =
      biproduct.map (fun _ : Fin (s₁ * s₂) =>
        (e_eq A).hom ≫ (twistAtPullbackIso D hproj φ (-a + -b)).inv ≫
          (Scheme.Modules.pullback q).map (twistAtTensorIso D hproj A' (-a) (-b)).inv) ≫
      (pullbackBiprodIso q (s₁ * s₂) _).inv := by
    apply biproduct.hom_ext'
    intro i
    dsimp only [q, e_eq, twistAtBiprodPullbackIso, pullbackBiprodIso]
    have he := he_eq_nat
    dsimp only [q, e_eq] at he
    simp only [Iso.trans_inv, biproduct.mapIso_inv, Functor.mapBiproduct_inv, Category.assoc,
      biproduct.ι_map_assoc, biproduct.ι_desc_assoc, biproduct.ι_desc]
    rw [← Functor.map_comp, biproduct.ι_map, Functor.map_comp, Functor.map_comp,
      ← Category.assoc, ← Category.assoc, he]
    simp only [Category.assoc]
  rw [← Category.assoc _ ((Scheme.Modules.pullback q).map (biproduct.map _)), hstep2]
  rw [Category.assoc _ (pullbackBiprodIso q (s₁ * s₂) _).inv]
  have hcomp_tens : (pullbackBiprodIso q (s₁ * s₂) _).inv ≫
      (Scheme.Modules.pullback q).map (biproductModTensorIso s₁ s₂ (twistAt D hproj A' (-a))
        (twistAt D hproj A' (-b))).inv ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q
        (biproductMod s₁ (twistAt D hproj A' (-a)))
        (biproductMod s₂ (twistAt D hproj A' (-b)))).hom ≫
      schemeTensorMap (twistAtBiprodPullbackIso D hproj φ s₁ (-a)).hom
        (twistAtBiprodPullbackIso D hproj φ s₂ (-b)).hom =
      biproduct.map (fun _ : Fin (s₁ * s₂) =>
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q
          (twistAt D hproj A' (-a)) (twistAt D hproj A' (-b))).hom ≫
        schemeTensorMap (twistAtPullbackIso D hproj φ (-a)).hom
          (twistAtPullbackIso D hproj φ (-b)).hom) ≫
      (biproductModTensorIso s₁ s₂ (twistAt D hproj A (-a)) (twistAt D hproj A (-b))).inv := by
    dsimp only [q, twistAtBiprodPullbackIso, Iso.trans_hom]
    simp only [biproduct.mapIso_hom]
    have hnat_bm : schemeTensorMap
        ((pullbackBiprodIso (CompatibleFormalSystem.constCurveProj D φ) s₁ _).hom ≫
          biproduct.map (fun _ => (twistAtPullbackIso D hproj φ (-a)).hom))
        ((pullbackBiprodIso (CompatibleFormalSystem.constCurveProj D φ) s₂ _).hom ≫
          biproduct.map (fun _ => (twistAtPullbackIso D hproj φ (-b)).hom)) =
        schemeTensorMap (pullbackBiprodIso (CompatibleFormalSystem.constCurveProj D φ) s₁ _).hom
          (pullbackBiprodIso (CompatibleFormalSystem.constCurveProj D φ) s₂ _).hom ≫
        schemeTensorMap (biproduct.map (fun _ => (twistAtPullbackIso D hproj φ (-a)).hom))
          (biproduct.map (fun _ => (twistAtPullbackIso D hproj φ (-b)).hom)) :=
      schemeTensorMap_comp _ _ _ _
    have hbm_swap : (biproductModTensorIso s₁ s₂ _ _).inv ≫
        schemeTensorMap (biproduct.map (fun _ => (twistAtPullbackIso D hproj φ (-a)).hom))
          (biproduct.map (fun _ => (twistAtPullbackIso D hproj φ (-b)).hom)) =
        biproduct.map (fun _ : Fin (s₁ * s₂) =>
          schemeTensorMap (twistAtPullbackIso D hproj φ (-a)).hom
            (twistAtPullbackIso D hproj φ (-b)).hom) ≫
        (biproductModTensorIso s₁ s₂ _ _).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      apply biproduct.hom_ext
      intro k
      simp only [biproductModTensorIso, Category.assoc, biproduct.lift_π, biproduct.map_π]
      rw [← Category.assoc (biproduct.lift _), biproduct.lift_π]
      rw [← schemeTensorMap_comp, ← schemeTensorMap_comp, biproduct.map_π, biproduct.map_π]
    have hbip'' := hbip'
    dsimp only [q] at hbip''
    rw [hnat_bm, ← Category.assoc (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso _ _ _).hom,
      ← Category.assoc ((Scheme.Modules.pullback _).map _),
      ← Category.assoc (pullbackBiprodIso _ (s₁ * s₂) _).inv]
    rw [hbip'', Category.assoc, hbm_swap]
    rw [← Category.assoc (biproduct.map _), ← biproduct_map_comp]
  rw [hcomp_tens, ← Category.assoc, ← biproduct_map_comp]
  refine congrArg (· ≫
    (biproductModTensorIso s₁ s₂ (twistAt D hproj A (-a)) (twistAt D hproj A (-b))).inv) ?_
  apply biproduct.hom_ext'
  intro i
  rw [biproduct.ι_map, biproduct.ι_map]
  refine congrArg (· ≫ biproduct.ι (fun _ : Fin (s₁ * s₂) =>
    schemeTensor (twistAt D hproj A (-a)) (twistAt D hproj A (-b))) i) ?_
  simp only [Category.assoc]
  dsimp only [e_eq]
  exact congrArg ((eqToIso (congrArg (twistAt D hproj A) (Int.neg_add (a := a) (b := b)))).hom ≫ ·)
    htw_nat

end BiprodTensorTwistAdapter

section UnitAndMultiplicationLift

variable {k : Type u} [Field k] (D : SmoothCurve k)
variable (hproj : Stacks.HProjective.IsHProjective D.str)
variable {C : SmoothCurve k} {π : CurveCover k C D} (sys : CompatibleFormalSystem π)

set_option backward.isDefEq.respectTransparency false in
/-- Levelwise pullback compatibility of `structureUnitHom (sys.defAt n).cover.toHom`. -/
theorem structureUnitHom_compat (n : ℕ) :
    (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso
        (truncProjImm D n).toLRSHom.toShHom).inv ≫
      (Scheme.Modules.pullback (truncProjImm D n)).map
        (structureUnitHom (sys.defAt (n + 1)).cover.toHom) ≫
      ((coverModuleSeq sys).projIso n).hom =
      structureUnitHom (sys.defAt n).cover.toHom := by
  have h := baseChangeNatTrans_structureUnitHom (isPullback_cover_truncProj sys n).w
  have h' := congrArg ((pullbackUnitIso (truncProjImm D n)).inv ≫ ·) h
  rw [Iso.inv_hom_id_assoc] at h'
  exact h'

set_option backward.isDefEq.respectTransparency false in
/-- Canonical unit morphism `η_∞ : 𝒪_{D_∞} ⟶ formalModule D hproj sys`. -/
def formalUnit :
    SheafOfModules.unit (constCurve D (PowerSeries k)).toScheme.ringCatSheaf ⟶
      formalModule D hproj sys :=
  (liftFormalUnitHom D hproj sys
    (fun n => structureUnitHom (sys.defAt n).cover.toHom)
    (structureUnitHom_compat D sys)).1

set_option backward.isDefEq.respectTransparency false in
/-- At every level `n`, `formalUnit` pulls back to `structureUnitHom (sys.defAt n).cover.toHom`. -/
theorem formalUnit_pullback (n : ℕ) :
    (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso
        (powerSeriesToTruncImm D n).toLRSHom.toShHom).inv ≫
      (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map
        (formalUnit D hproj sys) ≫
      (formalModulePullbackIso D hproj sys n).hom =
      structureUnitHom (sys.defAt n).cover.toHom :=
  (liftFormalUnitHom D hproj sys
    (fun n => structureUnitHom (sys.defAt n).cover.toHom)
    (structureUnitHom_compat D sys)).2 n

set_option backward.isDefEq.respectTransparency false in
/-- Level-`n` multiplication morphism on the presentation generator. -/
def formalMulPresLevel (n : ℕ) :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    biproductMod (T.r₁ * T.r₁) (twistAt D hproj (TruncPoly k n) (-(T.m₁ + T.m₁))) ⟶
      (coverModuleSeq sys).atLevel n :=
  let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
  (isoBiprodTensorTwist D hproj (TruncPoly k n) T.r₁ T.r₁ T.m₁ T.m₁).hom ≫
    schemeTensorMap (T.p₁ n) (T.p₁ n) ≫ pushforwardStructureSheafMul (sys.defAt n).cover.toHom

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of `formalMulPresLevel` across level transitions `n + 1 ⟶ n`. -/
theorem formalMulPresCompat (n : ℕ) :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) (T.r₁ * T.r₁)
        (-(T.m₁ + T.m₁))).inv ≫
      (Scheme.Modules.pullback (truncProjImm D n)).map
        (formalMulPresLevel D hproj sys (n + 1)) ≫
      ((coverModuleSeq sys).projIso n).hom =
      formalMulPresLevel D hproj sys n := by
  intro T
  have hp₁ := T.p₁_compat n
  have hμ := pushforwardStructureSheafMul_naturality (isPullback_cover_truncProj sys n)
  dsimp only [truncProjImm, formalMulPresLevel] at hp₁ hμ ⊢
  exact formalMulPresCompat_aux
    (CompatibleFormalSystem.constCurveProj D (TruncPoly.proj (k := k) (Nat.le_succ n)))
    (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) (T.r₁ * T.r₁)
      (-(T.m₁ + T.m₁)))
    (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) T.r₁ (-T.m₁))
    ((coverModuleSeq sys).projIso n)
    (isoBiprodTensorTwist D hproj (TruncPoly k (n + 1)) T.r₁ T.r₁ T.m₁ T.m₁)
    (isoBiprodTensorTwist D hproj (TruncPoly k n) T.r₁ T.r₁ T.m₁ T.m₁)
    (T.p₁ (n + 1)) (T.p₁ n)
    (pushforwardStructureSheafMul (sys.defAt (n + 1)).cover.toHom)
    (pushforwardStructureSheafMul (sys.defAt n).cover.toHom)
    hp₁ hμ
    (isoBiprodTensorTwist_naturality D hproj (TruncPoly.proj (Nat.le_succ n)) T.r₁ T.r₁ T.m₁ T.m₁)

/-- Pre-lifted multiplication `schemeTensor F₁_∞ F₁_∞ ⟶ formalModule` on the presentation
generator `F₁_∞`. -/
def formalMulPres :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    schemeTensor (biproductMod T.r₁ (twistAt D hproj (PowerSeries k) (-T.m₁)))
        (biproductMod T.r₁ (twistAt D hproj (PowerSeries k) (-T.m₁))) ⟶
      formalModule D hproj sys :=
  let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
  (isoBiprodTensorTwist D hproj (PowerSeries k) T.r₁ T.r₁ T.m₁ T.m₁).inv ≫
    (liftFormalBiprodHom D hproj sys (T.r₁ * T.r₁) (T.m₁ + T.m₁)
      (formalMulPresLevel D hproj sys) (formalMulPresCompat D hproj sys)).1

set_option backward.isDefEq.respectTransparency false in
/-- Pullback compatibility of `formalMulPres`. -/
theorem formalMulPres_pullback (n : ℕ) :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    let p_n := powerSeriesToTruncImm D n
    schemeTensorMap (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₁ (-T.m₁)).inv
        (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₁ (-T.m₁)).inv ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p_n _ _).inv ≫
      (Scheme.Modules.pullback p_n).map (formalMulPres D hproj sys) ≫
      (formalModulePullbackIso D hproj sys n).hom =
      schemeTensorMap (T.p₁ n) (T.p₁ n) ≫ pushforwardStructureSheafMul (sys.defAt n).cover.toHom := by
  intro T
  dsimp only [powerSeriesToTruncImm]
  have h2 := (liftFormalBiprodHom D hproj sys (T.r₁ * T.r₁) (T.m₁ + T.m₁)
    (formalMulPresLevel D hproj sys) (formalMulPresCompat D hproj sys)).2 n
  dsimp only [powerSeriesToTruncImm, formalMulPresLevel] at h2
  have h_lifted : (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) (T.r₁ * T.r₁)
      (-(T.m₁ + T.m₁))).inv ≫
      (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n))).map
        ((isoBiprodTensorTwist D hproj (PowerSeries k) T.r₁ T.r₁ T.m₁ T.m₁).hom ≫
          formalMulPres D hproj sys) ≫
      (formalModulePullbackIso D hproj sys n).hom =
      (isoBiprodTensorTwist D hproj (TruncPoly k n) T.r₁ T.r₁ T.m₁ T.m₁).hom ≫
      schemeTensorMap (T.p₁ n) (T.p₁ n) ≫
      pushforwardStructureSheafMul (sys.defAt n).cover.toHom := by
    dsimp only [formalMulPres]
    rw [← Category.assoc (isoBiprodTensorTwist D hproj (PowerSeries k) T.r₁ T.r₁ T.m₁ T.m₁).hom,
      Iso.hom_inv_id, Category.id_comp]
    exact h2
  exact formalMulPres_pullback_aux
    (CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n))
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) (T.r₁ * T.r₁) (-(T.m₁ + T.m₁)))
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₁ (-T.m₁))
    (formalModulePullbackIso D hproj sys n)
    (isoBiprodTensorTwist D hproj (PowerSeries k) T.r₁ T.r₁ T.m₁ T.m₁)
    (isoBiprodTensorTwist D hproj (TruncPoly k n) T.r₁ T.r₁ T.m₁ T.m₁)
    (formalMulPres D hproj sys) (T.p₁ n)
    (pushforwardStructureSheafMul (sys.defAt n).cover.toHom)
    h_lifted
    (isoBiprodTensorTwist_naturality D hproj (truncToTruncPoly k n) T.r₁ T.r₁ T.m₁ T.m₁)

set_option backward.isDefEq.respectTransparency false in
/-- Left compatibility `schemeTensorMap (formalPresMap) (𝟙 _) ≫ formalMulPres = 0`. -/
theorem formalMulPres_comp_pres_left :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    schemeTensorMap (formalPresMap D hproj sys)
        (𝟙 (biproductMod T.r₁ (twistAt D hproj (PowerSeries k) (-T.m₁)))) ≫
      formalMulPres D hproj sys = 0 := by
  intro T
  apply (cancel_epi (isoBiprodTensorTwist D hproj (PowerSeries k) T.r₂ T.r₁ T.m₂ T.m₁).hom).mp
  rw [comp_zero]
  refine formalBiprodHom_ext D hproj sys (T.r₂ * T.r₁) (T.m₂ + T.m₁) fun n => ?_
  rw [Functor.map_zero, zero_comp, comp_zero]
  dsimp only [powerSeriesToTruncImm]
  have hd_pb := formalPresMap_pullback D hproj sys n
  have hmul_pb := formalMulPres_pullback D hproj sys n
  dsimp only [powerSeriesToTruncImm] at hd_pb hmul_pb
  have hdp_zero : T.d n ≫ T.p₁ n = 0 := by
    dsimp only [TwistPresentationSeq.d]
    rw [Category.assoc, kernel.condition, comp_zero]
  exact formalMulPres_comp_pres_left_step
    (CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n))
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) (T.r₂ * T.r₁) (-(T.m₂ + T.m₁)))
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₂ (-T.m₂))
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₁ (-T.m₁))
    (formalModulePullbackIso D hproj sys n)
    (isoBiprodTensorTwist D hproj (PowerSeries k) T.r₂ T.r₁ T.m₂ T.m₁)
    (isoBiprodTensorTwist D hproj (TruncPoly k n) T.r₂ T.r₁ T.m₂ T.m₁)
    (formalPresMap D hproj sys) (T.d n)
    (formalMulPres D hproj sys) (T.p₁ n)
    (pushforwardStructureSheafMul (sys.defAt n).cover.toHom)
    (isoBiprodTensorTwist_naturality D hproj (truncToTruncPoly k n) T.r₂ T.r₁ T.m₂ T.m₁)
    hd_pb hmul_pb hdp_zero

set_option backward.isDefEq.respectTransparency false in
/-- Right compatibility `schemeTensorMap (𝟙 _) (formalPresMap) ≫ formalMulPres = 0`. -/
theorem formalMulPres_comp_pres_right :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    schemeTensorMap (𝟙 (biproductMod T.r₁ (twistAt D hproj (PowerSeries k) (-T.m₁))))
        (formalPresMap D hproj sys) ≫
      formalMulPres D hproj sys = 0 := by
  intro T
  apply (cancel_epi (isoBiprodTensorTwist D hproj (PowerSeries k) T.r₁ T.r₂ T.m₁ T.m₂).hom).mp
  rw [comp_zero]
  refine formalBiprodHom_ext D hproj sys (T.r₁ * T.r₂) (T.m₁ + T.m₂) fun n => ?_
  rw [Functor.map_zero, zero_comp, comp_zero]
  dsimp only [powerSeriesToTruncImm]
  have hd_pb := formalPresMap_pullback D hproj sys n
  have hmul_pb := formalMulPres_pullback D hproj sys n
  dsimp only [powerSeriesToTruncImm] at hd_pb hmul_pb
  have hdp_zero : T.d n ≫ T.p₁ n = 0 := by
    dsimp only [TwistPresentationSeq.d]
    rw [Category.assoc, kernel.condition, comp_zero]
  exact formalMulPres_comp_pres_right_step
    (CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n))
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) (T.r₁ * T.r₂) (-(T.m₁ + T.m₂)))
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₁ (-T.m₁))
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₂ (-T.m₂))
    (formalModulePullbackIso D hproj sys n)
    (isoBiprodTensorTwist D hproj (PowerSeries k) T.r₁ T.r₂ T.m₁ T.m₂)
    (isoBiprodTensorTwist D hproj (TruncPoly k n) T.r₁ T.r₂ T.m₁ T.m₂)
    (formalPresMap D hproj sys) (T.d n)
    (formalMulPres D hproj sys) (T.p₁ n)
    (pushforwardStructureSheafMul (sys.defAt n).cover.toHom)
    (isoBiprodTensorTwist_naturality D hproj (truncToTruncPoly k n) T.r₁ T.r₂ T.m₁ T.m₂)
    hd_pb hmul_pb hdp_zero

set_option backward.isDefEq.respectTransparency false in
/-- Canonical multiplication `μ_∞ : schemeTensor (formalModule D hproj sys) (formalModule D hproj sys)
⟶ formalModule D hproj sys`. -/
def formalMul :
    schemeTensor (formalModule D hproj sys) (formalModule D hproj sys) ⟶
      formalModule D hproj sys :=
  schemeTensorMap (formalComparison D hproj sys).inv (formalComparison D hproj sys).inv ≫
    (descTensorCokernel (formalPresMap D hproj sys) (formalMulPres D hproj sys)
      (formalMulPres_comp_pres_left D hproj sys)
      (formalMulPres_comp_pres_right D hproj sys)).1

set_option backward.isDefEq.respectTransparency false in
/-- At every level `n`, `formalMul` pulls back to `pushforwardStructureSheafMul (sys.defAt n).cover.toHom`. -/
theorem formalMul_pullback (n : ℕ) :
    let p_n := powerSeriesToTruncImm D n
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p_n
        (formalModule D hproj sys) (formalModule D hproj sys)).hom ≫
      schemeTensorMap (formalModulePullbackIso D hproj sys n).hom
        (formalModulePullbackIso D hproj sys n).hom ≫
      pushforwardStructureSheafMul (sys.defAt n).cover.toHom =
      (Scheme.Modules.pullback p_n).map (formalMul D hproj sys) ≫
        (formalModulePullbackIso D hproj sys n).hom := by
  dsimp only [powerSeriesToTruncImm]
  let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
  let Φ := formalComparison D hproj sys
  let q_pi := cokernel.π (formalPresMap D hproj sys)
  have hψ : schemeTensorMap q_pi q_pi ≫
      (descTensorCokernel (formalPresMap D hproj sys) (formalMulPres D hproj sys)
        (formalMulPres_comp_pres_left D hproj sys)
        (formalMulPres_comp_pres_right D hproj sys)).1 =
      formalMulPres D hproj sys :=
    (descTensorCokernel (formalPresMap D hproj sys) (formalMulPres D hproj sys)
      (formalMulPres_comp_pres_left D hproj sys)
      (formalMulPres_comp_pres_right D hproj sys)).2
  have hfac : schemeTensorMap (q_pi ≫ Φ.hom) (q_pi ≫ Φ.hom) ≫ formalMul D hproj sys =
      formalMulPres D hproj sys := by
    dsimp only [formalMul]
    rw [schemeTensorMap_comp, Category.assoc,
      ← Category.assoc (schemeTensorMap Φ.hom Φ.hom), ← schemeTensorMap_comp,
      Iso.hom_inv_id, schemeTensorMap_id, Category.id_comp]
    exact hψ
  have hc := formalCokernelPullbackIso_hom_comp D hproj sys n
  have hcomp := formalComparison_pullback D hproj sys n
  have hmul_pb := formalMulPres_pullback D hproj sys n
  dsimp only [powerSeriesToTruncImm] at hc hcomp hmul_pb
  have hcomp' : (formalCokernelPullbackIso D hproj sys n).inv ≫
      (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n))).map
        Φ.hom ≫
      (formalModulePullbackIso D hproj sys n).hom =
      𝟙 ((coverModuleSeq sys).atLevel n) := by
    have hs := congrArg (· ≫ (formalModulePullbackIso D hproj sys n).hom) hcomp
    simp only [Category.assoc, Iso.inv_hom_id] at hs
    exact hs
  exact formalMul_pullback_aux
    (CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n))
    q_pi Φ (formalMulPres D hproj sys) (formalMul D hproj sys) hfac
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₁ (-T.m₁))
    (formalCokernelPullbackIso D hproj sys n)
    (formalModulePullbackIso D hproj sys n)
    (T.p₁ n) (pushforwardStructureSheafMul (sys.defAt n).cover.toHom)
    hc hcomp' hmul_pb

end UnitAndMultiplicationLift

end SimplyBranched.Deformation
