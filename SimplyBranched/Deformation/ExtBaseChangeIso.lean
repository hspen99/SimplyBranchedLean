/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.ExtBaseChangeJShriek

/-!
# `Ext¹` Base-Change Equivalence and Stalk Unit Identification

This module provides:
1. `SimplyBranched.extOneEquivHomQuotient_mk` and `SimplyBranched.chartExtOneEquivQuot_aux_symm_mk`:
   explicit `extClass` formulas for quotient identifications.
2. `SimplyBranched.quotBaseChangeAlgEquiv`: `Ω`-algebra base-change isomorphism
   `Ω ⊗[k] (A ⧸ I) ≃ₐ[Ω] B' ⧸ I.map (algebraMap A B')` for affine pushouts.
3. `SimplyBranched.extBaseChangeEquiv`: the `Ω`-linear equivalence
   `Ω ⊗[k] Ext¹_C(Ω_{C/D}, 𝒪_C) ≃ₗ[Ω] Ext¹_{C_Ω}(Ω_{C_Ω/D_Ω}, 𝒪_{C_Ω})`.
4. `SimplyBranched.mem_ramificationSupportFinset_baseChange_iff` and
   `SimplyBranched.stalkUnitIso`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

universe u

open SimplyBranched.Deformation SimplyBranched.CurveCover

namespace SimplyBranched

attribute [local instance] HasDerivedCategory.standard

/-! ### Section 1: Explicit `extClass` formulas and affine quotient base change -/

section ExtQuotientHelpers

/-- Applying `extOneEquivHomQuotient` to the quotient class of `φ : S.X₁ ⟶ Y` gives
`hS.extClass.comp (Abelian.Ext.mk₀ φ) (add_zero 1)`. -/
theorem extOneEquivHomQuotient_mk {R : Type*} [CommRing R] {𝒞 : Type*} [Category.{u} 𝒞]
    [Abelian 𝒞] [Linear R 𝒞] [HasExt.{u} 𝒞] {S : ShortComplex 𝒞} (hS : S.ShortExact) (Y : 𝒞)
    (hExt1_X2 : ∀ ζ : Abelian.Ext.{u} S.X₂ Y 1, ζ = 0) (φ : S.X₁ ⟶ Y) :
    extOneEquivHomQuotient (R := R) hS Y hExt1_X2 (Submodule.Quotient.mk φ) =
      hS.extClass.comp (Abelian.Ext.mk₀ φ) (add_zero 1) := by
  change ((Abelian.Ext.bilinearCompOfLinear R S.X₃ S.X₁ Y 1 0 1 (add_zero 1) hS.extClass).comp
      (Abelian.Ext.linearEquiv₀ (R := R) (X := S.X₁) (Y := Y)).symm.toLinearMap) φ =
    hS.extClass.comp (Abelian.Ext.mk₀ φ) (add_zero 1)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    Abelian.Ext.bilinearCompOfLinear_apply_apply, Abelian.Ext.linearEquiv₀_symm_apply]

/-- Explicit evaluation of `idealQuotientSubmoduleEquiv.symm` on `Ideal.Quotient.mk`. -/
theorem idealQuotientSubmoduleEquiv_symm_mk {k R : Type*} [Field k] [CommRing R]
    [_instAlg : Algebra k R] (I : Ideal R) (a : R) :
    (@idealQuotientSubmoduleEquiv k R _ _ _instAlg I).symm (Ideal.Quotient.mk I a) =
      @Submodule.Quotient.mk k R _ _ _instAlg.toModule (I.restrictScalars k) a :=
  rfl

/-- Explicit evaluation of `quotEquivExtOneOfShortExact` on submodule quotient classes. -/
theorem quotEquivExtOneOfShortExact_mk {k : Type u} [Field k]
    {𝒞 : Type*} [Category.{u} 𝒞] [Abelian 𝒞] [HasExt.{u} 𝒞] [_instLin : Linear k 𝒞]
    {S : ShortComplex 𝒞} (hS : S.ShortExact) (Y : 𝒞)
    (hExt : ∀ ζ : Abelian.Ext.{u} S.X₂ Y 1, ζ = 0)
    {N : Type*} [AddCommGroup N] [mN : Module k N]
    (eHom : LinearEquivOn k (@Linear.homModule k _ 𝒞 _ _ _instLin S.X₁ Y) mN)
    (Q : Submodule k N)
    (hrng : ∀ r : N, (∃ φ : S.X₂ ⟶ Y, eHom (S.f ≫ φ) = r) ↔ r ∈ Q)
    (r : N) :
    quotEquivExtOneOfShortExact hS Y hExt eHom Q hrng
        (@Submodule.Quotient.mk k N _ _ mN Q r) =
      hS.extClass.comp (Abelian.Ext.mk₀ (eHom.symm r)) (add_zero 1) := by
  dsimp only [quotEquivExtOneOfShortExact]
  rw [LinearEquiv.trans_apply, Submodule.Quotient.equiv_symm,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  exact extOneEquivHomQuotient_mk hS Y hExt (eHom.symm r)

/-- Explicit inverse evaluation of `chartExtOneEquivQuot_aux` on quotient classes. -/
theorem chartExtOneEquivQuot_aux_symm_mk {k : Type u} [Field k] (C : SmoothCurve k)
    (W : C.toScheme.Opens) (hW : IsAffineOpen W) (m : Γ(C.toScheme, W))
    (X₃ : SheafOfModules.{u} C.toScheme.ringCatSheaf)
    (g : (ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).obj
        (SheafOfModules.unit (ExtensionByZeroModules.resRing W C.toScheme.ringCatSheaf)) ⟶ X₃)
    (hw : (ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).map
        (jShriekSmulUnit C.toScheme W m) ≫ g = 0)
    (hSX : (ShortComplex.mk
        ((ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).map
          (jShriekSmulUnit C.toScheme W m)) g hw).ShortExact)
    [_instLin : Linear k (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (h_lin : _instLin = schemeSectionLinear.{u} C.str)
    (a : Γ(C.toScheme, W)) :
    (chartExtOneEquivQuot_aux C W hW m X₃ g hw hSX h_lin).symm
        (Ideal.Quotient.mk (Ideal.span {m}) a) =
      hSX.extClass.comp (Abelian.Ext.mk₀ ((jShriekUnitHomLinearEquiv C.str W).symm a))
        (add_zero 1) := by
  let algW : Algebra k Γ(C.toScheme, W) := (schemeSectionScalarHom C.str (op W)).toAlgebra
  have hid := @idealQuotientSubmoduleEquiv_symm_mk k Γ(C.toScheme, W) _ _ algW (Ideal.span {m}) a
  dsimp only [chartExtOneEquivQuot_aux, quotEquivExtOneOfShortExact,
    LinearEquiv.symm_trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
  rw [hid, Submodule.Quotient.equiv_symm, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  exact extOneEquivHomQuotient_mk hSX (SheafOfModules.unit C.toScheme.ringCatSheaf) _ _

/-- Base-change `Ω`-algebra isomorphism `Ω ⊗[k] (A ⧸ I) ≃ₐ[Ω] B' ⧸ I.map (algebraMap A B')`
for an affine pushout `Algebra.IsPushout k Ω A B'`. -/
def quotBaseChangeAlgEquiv {k Ω A B' : Type u} [Field k] [Field Ω] [Algebra k Ω]
    [CommRing A] [Algebra k A] [CommRing B'] [Algebra Ω B'] [Algebra k B'] [Algebra A B']
    [IsScalarTower k Ω B'] [IsScalarTower k A B'] [Algebra.IsPushout k Ω A B'] (I : Ideal A) :
    (Ω ⊗[k] (A ⧸ I)) ≃ₐ[Ω] (B' ⧸ Ideal.map (algebraMap A B') I) := by
  let ePush := Algebra.IsPushout.equiv k Ω A B'
  let J := Ideal.map (algebraMap A B') I
  let toB' : A →ₐ[k] B' ⧸ J := (Ideal.Quotient.mkₐ k J).comp (IsScalarTower.toAlgHom k A B')
  have hkerI : ∀ a : A, a ∈ I → toB' a = 0 := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  let fwd : (Ω ⊗[k] (A ⧸ I)) →ₐ[Ω] (B' ⧸ J) :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId Ω (B' ⧸ J))
      (Ideal.Quotient.liftₐ I toB' hkerI)
  let ψ₀ : (Ω ⊗[k] A) →ₐ[Ω] (Ω ⊗[k] (A ⧸ I)) :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId Ω _)
      ((Algebra.TensorProduct.includeRight (R := k)).comp (Ideal.Quotient.mkₐ k I))
  let ψ : B' →ₐ[Ω] (Ω ⊗[k] (A ⧸ I)) := ψ₀.comp ePush.symm.toAlgHom
  have hkerJ : ∀ b : B', b ∈ J → ψ b = 0 := by
    intro b hb
    change b ∈ Submodule.span B' (algebraMap A B' '' (I : Set A)) at hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      have he : ePush.symm (algebraMap A B' a) = (1 : Ω) ⊗ₜ[k] a :=
        Algebra.IsPushout.equiv_symm_algebraMap_right k Ω A B' a
      change ψ₀ (ePush.symm (algebraMap A B' a)) = 0
      rw [he]
      dsimp only [ψ₀, Algebra.TensorProduct.productLeftAlgHom]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    | zero => exact map_zero _
    | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
    | smul r _ _ h => rw [smul_eq_mul, map_mul, h, mul_zero]
  let bwd : (B' ⧸ J) →ₐ[Ω] (Ω ⊗[k] (A ⧸ I)) := Ideal.Quotient.liftₐ J ψ hkerJ
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply AlgHom.ext
    intro b
    obtain ⟨w, rfl⟩ := ePush.surjective b
    induction w using TensorProduct.inductionOn with
    | tmul c a =>
      have hψe : bwd (Ideal.Quotient.mk J (ePush (c ⊗ₜ[k] a))) = ψ (ePush (c ⊗ₜ[k] a)) := rfl
      change fwd (bwd (Ideal.Quotient.mk J (ePush (c ⊗ₜ[k] a)))) = _
      rw [hψe]
      change fwd (ψ₀ (ePush.symm (ePush (c ⊗ₜ[k] a)))) = _
      rw [ePush.symm_apply_apply]
      dsimp only [ψ₀, Algebra.TensorProduct.productLeftAlgHom]
      rw [Algebra.TensorProduct.lift_tmul, map_mul]
      have hid1 : fwd (Algebra.ofId Ω (Ω ⊗[k] (A ⧸ I)) c) = algebraMap Ω (B' ⧸ J) c :=
        AlgHom.commutes fwd c
      have hid2 : fwd ((Algebra.TensorProduct.includeRight (R := k)).comp
          (Ideal.Quotient.mkₐ k I) a) = Ideal.Quotient.mk J (algebraMap A B' a) := by
        dsimp only [fwd, Algebra.TensorProduct.productLeftAlgHom]
        rw [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply, Ideal.Quotient.mkₐ_eq_mk,
          Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        rfl
      rw [hid1, hid2, Algebra.IsPushout.equiv_tmul]
      rw [AlgHom.comp_apply, AlgHom.id_apply, map_mul, Ideal.Quotient.mkₐ_eq_mk]
      rfl
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
  · apply AlgHom.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c q =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      dsimp only [AlgHom.comp_apply, AlgHom.id_apply]
      change bwd (fwd (c ⊗ₜ[k] Ideal.Quotient.mk I a)) = c ⊗ₜ[k] Ideal.Quotient.mk I a
      dsimp only [fwd, Algebra.TensorProduct.productLeftAlgHom]
      rw [Algebra.TensorProduct.lift_tmul, map_mul]
      have hcomm : bwd (Algebra.ofId Ω (B' ⧸ J) c) = Algebra.ofId Ω (Ω ⊗[k] (A ⧸ I)) c :=
        AlgHom.commutes _ c
      rw [hcomm]
      have hlift : Ideal.Quotient.liftₐ I toB' hkerI (Ideal.Quotient.mk I a) =
          Ideal.Quotient.mk J (algebraMap A B' a) := rfl
      rw [hlift]
      have hba : bwd (Ideal.Quotient.mk J (algebraMap A B' a)) = ψ (algebraMap A B' a) := rfl
      rw [hba]
      change _ * ψ₀ (ePush.symm (algebraMap A B' a)) = _
      rw [Algebra.IsPushout.equiv_symm_algebraMap_right k Ω A B' a]
      dsimp only [ψ₀, Algebra.TensorProduct.productLeftAlgHom]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply,
        Algebra.TensorProduct.includeRight_apply, Ideal.Quotient.mkₐ_eq_mk,
        Algebra.ofId_apply, Algebra.TensorProduct.algebraMap_apply]
      change (c ⊗ₜ[k] (1 : A ⧸ I)) * ((1 : Ω) ⊗ₜ[k] Ideal.Quotient.mk I a) =
        c ⊗ₜ[k] Ideal.Quotient.mk I a
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at hx hy ⊢
      rw [map_add, map_add, hx, hy]

@[simp]
theorem quotBaseChangeAlgEquiv_tmul {k Ω A B' : Type u} [Field k] [Field Ω] [Algebra k Ω]
    [CommRing A] [Algebra k A] [CommRing B'] [Algebra Ω B'] [Algebra k B'] [Algebra A B']
    [IsScalarTower k Ω B'] [IsScalarTower k A B'] [Algebra.IsPushout k Ω A B'] (I : Ideal A)
    (c : Ω) (a : A) :
    quotBaseChangeAlgEquiv (k := k) (Ω := Ω) (A := A) (B' := B') I
        (c ⊗ₜ[k] Ideal.Quotient.mk I a) =
      c • Ideal.Quotient.mk (Ideal.map (algebraMap A B') I) (algebraMap A B' a) := by
  let J := Ideal.map (algebraMap A B') I
  let toB' : A →ₐ[k] B' ⧸ J := (Ideal.Quotient.mkₐ k J).comp (IsScalarTower.toAlgHom k A B')
  have hkerI : ∀ x : A, x ∈ I → toB' x = 0 := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  have h1 := Algebra.TensorProduct.lift_tmul (Algebra.ofId Ω (B' ⧸ J))
    (Ideal.Quotient.liftₐ I toB' hkerI) (fun _ _ => mul_comm _ _) c (Ideal.Quotient.mk I a)
  exact h1.trans (Algebra.smul_def c (Ideal.Quotient.mk J (algebraMap A B' a))).symm

end ExtQuotientHelpers

/-! ### Section 2: `Ext¹` base-change isomorphism (`extBaseChangeEquiv`) -/

section ExtBaseChangeIso

variable {k : Type u} [Field k] [CharZero k] {C D : SmoothCurve k} (π : CurveCover k C D)
  (Ω : Type u) [Field Ω] [Algebra k Ω]

/-- `Ω`-linear equivalence `Ω ⊗[k] (A ⧸ (m)) ≃ₗ[Ω] B' ⧸ (mΩ)` for affine pushouts. -/
def chartQuotBaseChangeEquiv {k Ω A B' : Type u} [Field k] [Field Ω] [Algebra k Ω]
    [CommRing A] [Algebra k A] [CommRing B'] [Algebra Ω B'] [Algebra k B'] [Algebra A B']
    [IsScalarTower k Ω B'] [IsScalarTower k A B'] [Algebra.IsPushout k Ω A B']
    (m : A) (mΩ : B') (hm : mΩ = algebraMap A B' m) :
    (Ω ⊗[k] (A ⧸ Ideal.span {m})) ≃ₗ[Ω] (B' ⧸ Ideal.span {mΩ}) :=
  let eBase := quotBaseChangeAlgEquiv (k := k) (Ω := Ω) (A := A) (B' := B') (Ideal.span {m})
  let eqSpan := Ideal.quotientEquivAlgOfEq Ω (by
    rw [Ideal.map_span, Set.image_singleton, ← hm] :
    Ideal.map (algebraMap A B') (Ideal.span {m}) = Ideal.span {mΩ})
  (eBase.trans eqSpan).toLinearEquiv

theorem chartQuotBaseChangeEquiv_tmul {k Ω A B' : Type u} [Field k] [Field Ω] [Algebra k Ω]
    [CommRing A] [Algebra k A] [CommRing B'] [Algebra Ω B'] [Algebra k B'] [Algebra A B']
    [IsScalarTower k Ω B'] [IsScalarTower k A B'] [Algebra.IsPushout k Ω A B']
    (m : A) (mΩ : B') (hm : mΩ = algebraMap A B' m) (a : A) :
    chartQuotBaseChangeEquiv (k := k) (Ω := Ω) m mΩ hm
        ((1 : Ω) ⊗ₜ[k] Ideal.Quotient.mk (Ideal.span {m}) a) =
      Ideal.Quotient.mk (Ideal.span {mΩ}) (algebraMap A B' a) := by
  dsimp only [chartQuotBaseChangeEquiv]
  rw [AlgEquiv.toLinearEquiv_apply, AlgEquiv.trans_apply, quotBaseChangeAlgEquiv_tmul,
    one_smul, Ideal.quotientEquivAlgOfEq_mk]

/-- Any additive functor between preadditive categories preserves finite biproducts of any universe
index type. -/
theorem preservesBiproduct_of_additive {𝒞 𝒟 : Type*} [Category.{u} 𝒞] [Category.{u} 𝒟]
    [Preadditive 𝒞] [Preadditive 𝒟] (F : 𝒞 ⥤ 𝒟) [F.Additive]
    {J : Type u} [Finite J] (f : J → 𝒞) :
    PreservesBiproduct f F :=
  let ⟨_⟩ := nonempty_fintype J
  { preserves := fun {b} hb =>
      ⟨CategoryTheory.Limits.isBilimitOfTotal (F.mapBicone b) <|
        (Finset.sum_congr rfl fun j _ => (F.map_comp (b.π j) (b.ι j)).symm).trans
          ((F.map_sum (fun j => b.π j ≫ b.ι j) Finset.univ).symm.trans
            ((congrArg F.map (Limits.IsBilimit.total hb)).trans (F.map_id b.pt)))⟩ }

/-- Pullback functor along `baseChangeProj C Ω` typed over `Scheme.ringCatSheaf`. -/
def baseChangePB {k : Type u} [Field k] (C : SmoothCurve k) (Ω : Type u) [Field Ω] [Algebra k Ω] :
    SheafOfModules.{u} C.toScheme.ringCatSheaf ⥤
      SheafOfModules.{u} (C.baseChange Ω).toScheme.ringCatSheaf :=
  RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom

/-- Chart-localized `jShriek (jStar Ω_{C/D})` summand for `IsolatingCharts`. -/
def chartComp (charts : IsolatingCharts π) :
    ramificationSupportFinset π → SheafOfModules.{u} C.toScheme.ringCatSheaf := fun z =>
  (ExtensionByZeroModules.jShriek (charts.W z) C.toScheme.ringCatSheaf).obj
    ((ExtensionByZeroModules.jStar (charts.W z) C.toScheme.ringCatSheaf).obj
      (curveCoverCotangentSheaf π))

/-- Biproduct splitting `Ω_{C/D} ≅ ⨁ z, chartComp π charts z`. -/
def chartBiprodIsoC (charts : IsolatingCharts π)
    [_instFB_O : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf)] :
    curveCoverCotangentSheaf π ≅ ⨁ chartComp π charts :=
  (asIso' (isIso_biproduct_desc_jShriek π charts.W charts.hzW charts.hW_iso)).symm

/-- Base-changed biproduct splitting `Ω_{C_Ω/D_Ω} ≅ ⨁ z, (baseChangePB C Ω).obj (chartComp π charts z)`. -/
def chartPullbackBiprodIso (charts : IsolatingCharts π)
    [_instFB_O : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    [_instFB_O' : HasFiniteBiproducts (SheafOfModules.{u} (C.baseChange Ω).toScheme.ringCatSheaf)] :
    curveCoverCotangentSheaf (CurveCover.baseChange Ω π) ≅
      ⨁ ((baseChangePB C Ω).obj ∘ chartComp π charts) :=
  let pb := baseChangePB C Ω
  let _instAdd : pb.Additive :=
    RingedSpaceModuleAdjunction.modulePullback_additive (baseChangeProj C Ω).toLRSHom.toShHom
  let _instPZ : pb.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive pb
  let _instPres : PreservesBiproduct (chartComp π charts) pb :=
    preservesBiproduct_of_additive pb (chartComp π charts)
  (pullbackCotangentIso π Ω).symm ≪≫ pb.mapIso (chartBiprodIsoC π charts) ≪≫
    pb.mapBiproduct (chartComp π charts)

theorem chartPullbackBiprodIso_ι_inv (charts : IsolatingCharts π) (z : ramificationSupportFinset π)
    [_instFB_O : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    [_instFB_O' : HasFiniteBiproducts (SheafOfModules.{u} (C.baseChange Ω).toScheme.ringCatSheaf)] :
    biproduct.ι ((baseChangePB C Ω).obj ∘ chartComp π charts) z ≫
        (chartPullbackBiprodIso π Ω charts).inv =
      (baseChangePB C Ω).map (biproduct.ι (chartComp π charts) z ≫ (chartBiprodIsoC π charts).inv) ≫
        (pullbackCotangentIso π Ω).hom := by
  let pb := baseChangePB C Ω
  let _instAdd : pb.Additive :=
    RingedSpaceModuleAdjunction.modulePullback_additive (baseChangeProj C Ω).toLRSHom.toShHom
  let _instPZ : pb.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive pb
  let _instPres : PreservesBiproduct (chartComp π charts) pb :=
    preservesBiproduct_of_additive pb (chartComp π charts)
  let e1 := pullbackCotangentIso π Ω
  let e2 := pb.mapIso (chartBiprodIsoC π charts)
  let e3 := pb.mapBiproduct (chartComp π charts)
  have hinv : (chartPullbackBiprodIso π Ω charts).inv = (e3.inv ≫ e2.inv) ≫ e1.hom := rfl
  have h1 : biproduct.ι (pb.obj ∘ chartComp π charts) z ≫ (chartPullbackBiprodIso π Ω charts).inv =
      ((biproduct.ι (pb.obj ∘ chartComp π charts) z ≫ e3.inv) ≫ e2.inv) ≫ e1.hom :=
    (congrArg (biproduct.ι (pb.obj ∘ chartComp π charts) z ≫ ·) hinv).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ e1.hom) (Category.assoc _ e3.inv e2.inv).symm))
  have hι : biproduct.ι (pb.obj ∘ chartComp π charts) z ≫ e3.inv =
      pb.map (biproduct.ι (chartComp π charts) z) :=
    biproduct.ι_desc (fun j => pb.map (biproduct.ι (chartComp π charts) j)) z
  have hmap : (pb.map (biproduct.ι (chartComp π charts) z) ≫ e2.inv) ≫ e1.hom =
      pb.map (biproduct.ι (chartComp π charts) z ≫ (chartBiprodIsoC π charts).inv) ≫ e1.hom :=
    congrArg (· ≫ e1.hom) (pb.map_comp _ _).symm
  exact h1.trans ((congrArg (fun u => (u ≫ e2.inv) ≫ e1.hom) hι).trans hmap)

/-- Surjection `j_{W_z!} 𝒪_{W_z} ⟶ chartComp π charts z` from `chart_shortExact_jShriek`. -/
def chartShortExactG_C (charts : IsolatingCharts π) (z : ramificationSupportFinset π) :
    (ExtensionByZeroModules.jShriek (charts.W z) C.toScheme.ringCatSheaf).obj
        (SheafOfModules.unit (ExtensionByZeroModules.resRing (charts.W z) C.toScheme.ringCatSheaf)) ⟶
      chartComp π charts z :=
  let hS_spec := (chart_shortExact_jShriek π (charts.hV z) (charts.hW z) (charts.hWV z)
    ⟨⟨z.1, charts.hzW z⟩⟩ (charts.hstdV z) (charts.hstdW z)).choose_spec
  hS_spec.choose_spec.choose ≫ eqToHom hS_spec.choose_spec.choose_spec.choose_spec.1

theorem chartShortExactHW_C (charts : IsolatingCharts π) (z : ramificationSupportFinset π) :
    (ExtensionByZeroModules.jShriek (charts.W z) C.toScheme.ringCatSheaf).map
        (jShriekSmulUnit C.toScheme (charts.W z) (isolatingChartGen π charts z)) ≫
      chartShortExactG_C π charts z = 0 := by
  let hS_spec := (chart_shortExact_jShriek π (charts.hV z) (charts.hW z) (charts.hWV z)
    ⟨⟨z.1, charts.hzW z⟩⟩ (charts.hstdV z) (charts.hstdW z)).choose_spec
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ eqToHom hS_spec.choose_spec.choose_spec.choose_spec.1)
      hS_spec.choose_spec.choose_spec.choose).trans Limits.zero_comp)

theorem chartShortExact_C (charts : IsolatingCharts π) (z : ramificationSupportFinset π) :
    (ShortComplex.mk
      ((ExtensionByZeroModules.jShriek (charts.W z) C.toScheme.ringCatSheaf).map
        (jShriekSmulUnit C.toScheme (charts.W z) (isolatingChartGen π charts z)))
      (chartShortExactG_C π charts z) (chartShortExactHW_C π charts z)).ShortExact := by
  let hS_spec := (chart_shortExact_jShriek π (charts.hV z) (charts.hW z) (charts.hWV z)
    ⟨⟨z.1, charts.hzW z⟩⟩ (charts.hstdV z) (charts.hstdW z)).choose_spec
  let S0 := ShortComplex.mk
    ((ExtensionByZeroModules.jShriek (charts.W z) C.toScheme.ringCatSheaf).map
      (jShriekSmulUnit C.toScheme (charts.W z) (isolatingChartGen π charts z)))
    hS_spec.choose_spec.choose hS_spec.choose_spec.choose_spec.choose
  let hS0 : S0.ShortExact := hS_spec.choose_spec.choose_spec.choose_spec.2.1
  let eS : S0 ≅ ShortComplex.mk _ (chartShortExactG_C π charts z) (chartShortExactHW_C π charts z) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      (eqToIso hS_spec.choose_spec.choose_spec.choose_spec.1)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      (Category.id_comp _)
  exact ShortComplex.shortExact_of_iso eS hS0

/-- Pulled-back chart surjection on `C_Ω`. -/
def chartShortExactG_Omega (charts : IsolatingCharts π) (z : ramificationSupportFinset π) :
    let WΩ := baseChangeProj C Ω ⁻¹ᵁ charts.W z
    let O' := (C.baseChange Ω).toScheme.ringCatSheaf
    (ExtensionByZeroModules.jShriek WΩ O').obj
        (SheafOfModules.unit (ExtensionByZeroModules.resRing WΩ O')) ⟶
      (baseChangePB C Ω).obj (chartComp π charts z) :=
  (pullbackJShriekUnitIso C Ω (charts.W z)).inv ≫
    (baseChangePB C Ω).map (chartShortExactG_C π charts z)

theorem chartShortExactHW_Omega (charts : IsolatingCharts π) (z : ramificationSupportFinset π) :
    let p := baseChangeProj C Ω
    let WΩ := p ⁻¹ᵁ charts.W z
    let O' := (C.baseChange Ω).toScheme.ringCatSheaf
    let mΩ := (p.app (charts.W z)).hom (isolatingChartGen π charts z)
    (ExtensionByZeroModules.jShriek WΩ O').map
        (jShriekSmulUnit (C.baseChange Ω).toScheme WΩ mΩ) ≫
      chartShortExactG_Omega π Ω charts z = 0 := by
  let _instAdd : (baseChangePB C Ω).Additive :=
    RingedSpaceModuleAdjunction.modulePullback_additive (baseChangeProj C Ω).toLRSHom.toShHom
  let _instPZ : (baseChangePB C Ω).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive (baseChangePB C Ω)
  let m := isolatingChartGen π charts z
  let e := pullbackJShriekUnitIso C Ω (charts.W z)
  have hsm := (pullbackJShriekUnitIso_map_smul C Ω (charts.W z) m).symm
  have h1 := congrArg (· ≫ chartShortExactG_Omega π Ω charts z) hsm
  have h2 : (e.inv ≫ (baseChangePB C Ω).map ((ExtensionByZeroModules.jShriek (charts.W z)
        C.toScheme.ringCatSheaf).map (jShriekSmulUnit C.toScheme (charts.W z) m)) ≫ e.hom) ≫
      e.inv ≫ (baseChangePB C Ω).map (chartShortExactG_C π charts z) =
      e.inv ≫ (baseChangePB C Ω).map (((ExtensionByZeroModules.jShriek (charts.W z)
        C.toScheme.ringCatSheaf).map (jShriekSmulUnit C.toScheme (charts.W z) m)) ≫
        chartShortExactG_C π charts z) := by
    refine (Category.assoc _ _ _).trans ?_
    refine congrArg (e.inv ≫ ·) ?_
    refine (Category.assoc _ e.hom _).trans ?_
    refine (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc e _)).trans ?_
    exact ((baseChangePB C Ω).map_comp _ _).symm
  exact h1.trans (h2.trans ((congrArg (e.inv ≫ (baseChangePB C Ω).map ·) (chartShortExactHW_C π charts z)).trans
    ((congrArg (e.inv ≫ ·) ((baseChangePB C Ω).map_zero _ _)).trans Limits.comp_zero)))

theorem chartShortExact_Omega (charts : IsolatingCharts π) (z : ramificationSupportFinset π)
    [_instPFL : PreservesFiniteLimits (baseChangePB C Ω)]
    [_instPFC : PreservesFiniteColimits (baseChangePB C Ω)] :
    let p := baseChangeProj C Ω
    let WΩ := p ⁻¹ᵁ charts.W z
    let O' := (C.baseChange Ω).toScheme.ringCatSheaf
    let mΩ := (p.app (charts.W z)).hom (isolatingChartGen π charts z)
    (ShortComplex.mk
      ((ExtensionByZeroModules.jShriek WΩ O').map
        (jShriekSmulUnit (C.baseChange Ω).toScheme WΩ mΩ))
      (chartShortExactG_Omega π Ω charts z) (chartShortExactHW_Omega π Ω charts z)).ShortExact := by
  let _instAdd : (baseChangePB C Ω).Additive :=
    RingedSpaceModuleAdjunction.modulePullback_additive (baseChangeProj C Ω).toLRSHom.toShHom
  let _instPZ : (baseChangePB C Ω).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive (baseChangePB C Ω)
  let S0 := (ShortComplex.mk _ (chartShortExactG_C π charts z)
    (chartShortExactHW_C π charts z)).map (baseChangePB C Ω)
  have hS0 : S0.ShortExact := (chartShortExact_C π charts z).map_of_exact (baseChangePB C Ω)
  let e := pullbackJShriekUnitIso C Ω (charts.W z)
  let eS : S0 ≅ ShortComplex.mk _ (chartShortExactG_Omega π Ω charts z)
      (chartShortExactHW_Omega π Ω charts z) :=
    ShortComplex.isoMk e e (Iso.refl _)
      ((congrArg (e.hom ≫ ·) (pullbackJShriekUnitIso_map_smul C Ω (charts.W z)
        (isolatingChartGen π charts z)).symm).trans
        (Iso.hom_inv_id_assoc e _))
      ((Iso.hom_inv_id_assoc e _).trans (Category.comp_id _).symm)
  exact ShortComplex.shortExact_of_iso eS hS0

private theorem extPullbackChartPoint_generic
    {𝒞 𝒟 : Type*} [Category.{u} 𝒞] [Category.{u} 𝒟]
    [Abelian 𝒞] [Abelian 𝒟] [HasExt.{u} 𝒞] [HasExt.{u} 𝒟]
    (pb : 𝒞 ⥤ 𝒟) [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    {ΩC U_C : 𝒞} {ΩD U_D : 𝒟}
    (eCot : pb.obj ΩC ≅ ΩD) (eU : pb.obj U_C ≅ U_D)
    {S_C : ShortComplex 𝒞} (hS_C : S_C.ShortExact)
    {S_Ω : ShortComplex 𝒟} (hS_Ω : S_Ω.ShortExact)
    (hS_Ω3 : S_Ω.X₃ = pb.obj S_C.X₃)
    (hSquare : S_Ω ⟶ S_C.map pb) (hSq3 : hSquare.τ₃ = eqToHom hS_Ω3)
    {f0 : S_C.X₃ ⟶ ΩC} {f0D : S_Ω.X₃ ⟶ ΩD}
    (hf0 : f0D = eqToHom hS_Ω3 ≫ pb.map f0 ≫ eCot.hom)
    (φa : S_C.X₁ ⟶ U_C) (φaΩ : S_Ω.X₁ ⟶ U_D)
    (hφ : φaΩ = hSquare.τ₁ ≫ pb.map φa ≫ eU.hom)
    (v : Abelian.Ext.{u} ΩC U_C 1)
    (hvz : hS_C.extClass.comp (Abelian.Ext.mk₀ φa) (add_zero 1) =
      (Abelian.Ext.mk₀ f0).comp v (zero_add 1)) :
    let vD := ((Abelian.Ext.mk₀ eCot.inv).comp (Abelian.Ext.mapExactFunctor pb v) (zero_add 1)).comp
      (Abelian.Ext.mk₀ eU.hom) (add_zero 1)
    hS_Ω.extClass.comp (Abelian.Ext.mk₀ φaΩ) (add_zero 1) =
      (Abelian.Ext.mk₀ f0D).comp vD (zero_add 1) := by
  intro vD
  have hnat : hS_Ω.extClass.comp (Abelian.Ext.mk₀ hSquare.τ₁) (add_zero 1) =
      (Abelian.Ext.mk₀ hSquare.τ₃).comp (hS_C.map_of_exact pb).extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality hS_Ω (hS_C.map_of_exact pb) hSquare
  have hLHS : hS_Ω.extClass.comp (Abelian.Ext.mk₀ φaΩ) (add_zero 1) =
      (Abelian.Ext.mk₀ hSquare.τ₃).comp
        (((hS_C.map_of_exact pb).extClass.comp (Abelian.Ext.mk₀ (pb.map φa)) (add_zero 1)).comp
          (Abelian.Ext.mk₀ eU.hom) (add_zero 1)) (zero_add 1) := by
    rw [hφ, ← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.mk₀_comp_mk₀,
      ← Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ (add_zero 1), hnat,
      Abelian.Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (add_zero 1),
      ← Abelian.Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero 1)]
  have hmid : (hS_C.map_of_exact pb).extClass.comp (Abelian.Ext.mk₀ (pb.map φa)) (add_zero 1) =
      (Abelian.Ext.mk₀ (pb.map f0)).comp (Abelian.Ext.mapExactFunctor pb v) (zero_add 1) := by
    rw [← Abelian.Ext.mapExactFunctor_extClass pb hS_C, ← Abelian.Ext.mapExactFunctor_mk₀,
      ← Abelian.Ext.mapExactFunctor_comp, hvz, Abelian.Ext.mapExactFunctor_comp,
      Abelian.Ext.mapExactFunctor_mk₀]
  have hRHS : (Abelian.Ext.mk₀ f0D).comp vD (zero_add 1) =
      (Abelian.Ext.mk₀ (eqToHom hS_Ω3 ≫ pb.map f0)).comp
        ((Abelian.Ext.mapExactFunctor pb v).comp (Abelian.Ext.mk₀ eU.hom) (add_zero 1)) (zero_add 1) := by
    dsimp only [vD]
    rw [hf0, ← Category.assoc,
      ← Abelian.Ext.mk₀_comp_mk₀ (eqToHom hS_Ω3 ≫ pb.map f0) eCot.hom,
      Abelian.Ext.comp_assoc_of_third_deg_zero (Abelian.Ext.mk₀ eCot.inv) _ _ (zero_add 1),
      Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ (eqToHom hS_Ω3 ≫ pb.map f0)) (Abelian.Ext.mk₀ eCot.hom) _
        (zero_add 0) (zero_add 1) (zero_add 1),
      ← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ eCot.hom) (Abelian.Ext.mk₀ eCot.inv) _
        (zero_add 0) (zero_add 1) (zero_add 1),
      Abelian.Ext.mk₀_comp_mk₀, eCot.hom_inv_id, Abelian.Ext.mk₀_id_comp]
  rw [hLHS, hmid, hRHS, ← Abelian.Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add 1),
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
    Abelian.Ext.mk₀_comp_mk₀, hSq3, Abelian.Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add 1)]

/-- Chartwise compatibility of `extPullbackMap` with `chartExtOneEquivQuot_aux`. -/
theorem extPullbackChartPoint
    [instLinC : Linear k (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    [instLinCΩ : Linear Ω (SheafOfModules.{u} (C.baseChange Ω).toScheme.ringCatSheaf)]
    (hlinC : instLinC = schemeSectionLinear.{u} C.str)
    (hlinCΩ : instLinCΩ = schemeSectionLinear.{u} (C.baseChange Ω).str)
    (charts : IsolatingCharts π) (z : ramificationSupportFinset π)
    [_instFB_O : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    [_instFB_O' : HasFiniteBiproducts (SheafOfModules.{u} (C.baseChange Ω).toScheme.ringCatSheaf)]
    [_instPFL : PreservesFiniteLimits (baseChangePB C Ω)]
    [_instPFC : PreservesFiniteColimits (baseChangePB C Ω)]
    (v : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
    (a : Γ(C.toScheme, charts.W z))
    (hvz : (chartExtOneEquivQuot_aux C (charts.W z) (charts.hW z) (isolatingChartGen π charts z)
        (chartComp π charts z) (chartShortExactG_C π charts z) (chartShortExactHW_C π charts z)
        (chartShortExact_C π charts z) hlinC).symm
          (Ideal.Quotient.mk (Ideal.span {isolatingChartGen π charts z}) a) =
        (Abelian.Ext.mk₀ (biproduct.ι (chartComp π charts) z ≫
          (chartBiprodIsoC π charts).inv)).comp v (zero_add 1)) :
    let p := baseChangeProj C Ω
    let WΩ := p ⁻¹ᵁ charts.W z
    let mΩ := (p.app (charts.W z)).hom (isolatingChartGen π charts z)
    (chartExtOneEquivQuot_aux (C.baseChange Ω) WΩ ((charts.hW z).preimage p) mΩ
        ((baseChangePB C Ω).obj (chartComp π charts z)) (chartShortExactG_Omega π Ω charts z)
        (chartShortExactHW_Omega π Ω charts z) (chartShortExact_Omega π Ω charts z) hlinCΩ).symm
          (Ideal.Quotient.mk (Ideal.span {mΩ}) ((p.app (charts.W z)).hom a)) =
      (Abelian.Ext.mk₀ (biproduct.ι ((baseChangePB C Ω).obj ∘ chartComp π charts) z ≫
        (chartPullbackBiprodIso π Ω charts).inv)).comp (extPullbackMap π Ω v) (zero_add 1) := by
  let p := baseChangeProj C Ω; let pb := baseChangePB C Ω
  let _instAdd : pb.Additive := RingedSpaceModuleAdjunction.modulePullback_additive p.toLRSHom.toShHom
  let _instPZ : pb.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive pb
  let WΩ := p ⁻¹ᵁ charts.W z; let m := isolatingChartGen π charts z
  let mΩ := (p.app (charts.W z)).hom m
  let X_C := chartShortExact_C π charts z; let X_Ω := chartShortExact_Omega π Ω charts z
  let φa := (jShriekUnitHomLinearEquiv C.str (charts.W z)).symm a
  let φaΩ := (jShriekUnitHomLinearEquiv (C.baseChange Ω).str WΩ).symm ((p.app (charts.W z)).hom a)
  let eJ := pullbackJShriekUnitIso C Ω (charts.W z); let eU := pullbackUnitIso C Ω
  let eCot := pullbackCotangentIso π Ω
  let f0 := biproduct.ι (chartComp π charts) z ≫ (chartBiprodIsoC π charts).inv
  let f0D := biproduct.ι (pb.obj ∘ chartComp π charts) z ≫ (chartPullbackBiprodIso π Ω charts).inv
  have hclass_C := chartExtOneEquivQuot_aux_symm_mk C (charts.W z) (charts.hW z) m
    (chartComp π charts z) (chartShortExactG_C π charts z) (chartShortExactHW_C π charts z) X_C hlinC a
  have hclass_Ω := chartExtOneEquivQuot_aux_symm_mk (C.baseChange Ω) WΩ ((charts.hW z).preimage p)
    mΩ (pb.obj (chartComp π charts z)) (chartShortExactG_Omega π Ω charts z)
    (chartShortExactHW_Omega π Ω charts z) X_Ω hlinCΩ ((p.app (charts.W z)).hom a)
  let hSquare : ShortComplex.mk _ (chartShortExactG_Omega π Ω charts z)
      (chartShortExactHW_Omega π Ω charts z) ⟶
      (ShortComplex.mk _ (chartShortExactG_C π charts z) (chartShortExactHW_C π charts z)).map pb :=
    ShortComplex.homMk eJ.inv eJ.inv (𝟙 _)
      (by
        have h1 := congrArg (· ≫ eJ.inv) (pullbackJShriekUnitIso_map_smul C Ω (charts.W z) m).symm
        exact (h1.trans ((Category.assoc eJ.inv _ eJ.inv).trans
          (congrArg (eJ.inv ≫ ·) ((Category.assoc _ eJ.hom eJ.inv).trans
            ((congrArg (_ ≫ ·) eJ.hom_inv_id).trans (Category.comp_id _)))))).symm)
      (Category.comp_id (chartShortExactG_Omega π Ω charts z)).symm
  have hgen := extPullbackChartPoint_generic pb eCot eU X_C X_Ω rfl hSquare rfl
    ((chartPullbackBiprodIso_ι_inv π Ω charts z).trans (Category.id_comp _).symm)
    φa φaΩ (pullbackJShriekUnitIso_inv_comp_symm C Ω (charts.W z) a).symm v (hclass_C.symm.trans hvz)
  exact hclass_Ω.trans hgen

/-- Direct `Ω`-linear equivalence `Ω ⊗[k] E ≃ₗ[Ω] E'` assembled from chart decompositions
`eC`, `eΩ`, and chartwise base-change equivalences `eQ`. -/
def equivOfChartsGeneric {k : Type u} (Ω : Type u)
    {E E' : Type u} [Field k] [Field Ω] [Algebra k Ω]
    [AddCommGroup E] [AddCommGroup E']
    {mE : Module k E} {mE' : Module Ω E'}
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {Q Q' : ι → Type u} [∀ z, AddCommGroup (Q z)] [∀ z, AddCommGroup (Q' z)]
    {mQ : ∀ z, Module k (Q z)} {mQ' : ∀ z, Module Ω (Q' z)}
    (eC : LinearEquivOn k mE (piModuleOf mQ))
    (eΩ : LinearEquivOn Ω mE' (piModuleOf mQ'))
    (eQ : ∀ z, let _ := mQ z; LinearEquivOn Ω (inferInstance : Module Ω (Ω ⊗[k] Q z)) (mQ' z)) :
    let _ := mE
    LinearEquivOn Ω (inferInstance : Module Ω (Ω ⊗[k] E)) mE' := by
  let _ := mE; let _ := mE'; let _ := mQ; let _ := mQ'
  exact (((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Ω Ω) eC).restrictScalars Ω).trans
    ((TensorProduct.piRight k Ω Ω Q).trans (LinearEquiv.piCongrRight eQ))).trans eΩ.symm

theorem equivOfChartsGeneric_tmul_one {k : Type u} (Ω : Type u)
    {E E' : Type u} [Field k] [Field Ω] [Algebra k Ω]
    [AddCommGroup E] [AddCommGroup E']
    {mE : Module k E} {mE' : Module Ω E'}
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {Q Q' : ι → Type u} [∀ z, AddCommGroup (Q z)] [∀ z, AddCommGroup (Q' z)]
    {mQ : ∀ z, Module k (Q z)} {mQ' : ∀ z, Module Ω (Q' z)}
    (eC : LinearEquivOn k mE (piModuleOf mQ))
    (eΩ : LinearEquivOn Ω mE' (piModuleOf mQ'))
    (eQ : ∀ z, let _ := mQ z; LinearEquivOn Ω (inferInstance : Module Ω (Ω ⊗[k] Q z)) (mQ' z))
    (v : E) (w : E')
    (hw : ∀ z, eΩ w z = eQ z ((1 : Ω) ⊗ₜ[k] eC v z)) :
    let _ := mE
    equivOfChartsGeneric Ω eC eΩ eQ ((1 : Ω) ⊗ₜ[k] v) = w := by
  let _ := mE; let _ := mE'; let _ := mQ; let _ := mQ'
  dsimp only [equivOfChartsGeneric, LinearEquiv.trans_apply]
  apply eΩ.injective
  rw [eΩ.apply_symm_apply]
  ext z
  exact (by simp [TensorProduct.piRight_apply] : _ = eQ z ((1 : Ω) ⊗ₜ[k] eC v z)).trans (hw z).symm

/-- Coordinate evaluation of `extEquivPiChartsGeneric`. -/
theorem extEquivPiChartsGeneric_apply {k : Type u} [Field k] {𝒞 : Type*} [Category.{u} 𝒞]
    [Abelian 𝒞] [HasExt.{u} 𝒞] [_instLin : Linear k 𝒞] [HasFiniteBiproducts 𝒞]
    {ι : Type u} [Fintype ι] [DecidableEq ι] (Ω_π Y : 𝒞) (M_comp : ι → 𝒞)
    (e_iso : Ω_π ≅ ⨁ M_comp) {Q : ι → Type u} [∀ z, AddCommMonoid (Q z)] {mQ : ∀ z, Module k (Q z)}
    (e_charts : ∀ z, LinearEquivOn k (extModuleOfLinear _instLin (M_comp z) Y 1) (mQ z))
    (v : Abelian.Ext.{u} Ω_π Y 1) (z : ι) :
    extEquivPiChartsGeneric Ω_π Y M_comp e_iso e_charts v z =
      e_charts z ((Abelian.Ext.mk₀ (biproduct.ι M_comp z ≫ e_iso.inv)).comp v (zero_add 1)) := by
  dsimp only [extEquivPiChartsGeneric, LinearEquiv.trans_apply, piLinearEquivCongrRight,
    biproductExtLinearEquiv, extIsoLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Equiv.coe_fn_mk, LinearEquiv.piCongrRight_apply]
  congr 1
  change (Abelian.Ext.mk₀ (biproduct.ι M_comp z)).comp
    ((Abelian.Ext.mk₀ e_iso.inv).comp v (zero_add 1)) (zero_add 1) = _
  rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1), Abelian.Ext.mk₀_comp_mk₀]

/-- Chartwise quotient decomposition of `Ext¹` on an arbitrary `SmoothCurve Ω`. -/
def chartQuotEquivOf {Ω : Type u} [Field Ω] (C' : SmoothCurve Ω)
    {ι : Type u} [Fintype ι] [DecidableEq ι] (W : ι → C'.toScheme.Opens)
    (hW : ∀ z, IsAffineOpen (W z)) (m : ∀ z, Γ(C'.toScheme, W z))
    (Ω_sh : SheafOfModules.{u} C'.toScheme.ringCatSheaf) (M : ι → SheafOfModules.{u} C'.toScheme.ringCatSheaf)
    [_instFB : HasFiniteBiproducts (SheafOfModules.{u} C'.toScheme.ringCatSheaf)] (e_iso : Ω_sh ≅ ⨁ M)
    (g : ∀ z, (ExtensionByZeroModules.jShriek (W z) C'.toScheme.ringCatSheaf).obj
      (SheafOfModules.unit (ExtensionByZeroModules.resRing (W z) C'.toScheme.ringCatSheaf)) ⟶ M z)
    (hw : ∀ z, (ExtensionByZeroModules.jShriek (W z) C'.toScheme.ringCatSheaf).map
      (jShriekSmulUnit C'.toScheme (W z) (m z)) ≫ g z = 0)
    (hSX : ∀ z, (ShortComplex.mk ((ExtensionByZeroModules.jShriek (W z) C'.toScheme.ringCatSheaf).map
      (jShriekSmulUnit C'.toScheme (W z) (m z))) (g z) (hw z)).ShortExact) :
    LinearEquivOn Ω (extModuleOfLinear (schemeSectionLinear.{u} C'.str) Ω_sh
        (SheafOfModules.unit C'.toScheme.ringCatSheaf) 1)
      (piModuleOf fun z : ι => idealQuotientModuleOf
        (schemeSectionScalarHom C'.str (op (W z))).toAlgebra (Ideal.span {m z})) :=
  extEquivPiChartsGeneric (𝒞 := SheafOfModules.{u} C'.toScheme.ringCatSheaf)
    (_instLin := schemeSectionLinear.{u} C'.str) Ω_sh (SheafOfModules.unit C'.toScheme.ringCatSheaf) M e_iso
    (fun z => chartExtOneEquivQuot_aux C' (W z) (hW z) (m z) (M z) (g z) (hw z) (hSX z)
      (_instLin := schemeSectionLinear.{u} C'.str) rfl)

theorem chartQuotEquivOf_apply {Ω : Type u} [Field Ω] (C' : SmoothCurve Ω)
    {ι : Type u} [Fintype ι] [DecidableEq ι] (W : ι → C'.toScheme.Opens)
    (hW : ∀ z, IsAffineOpen (W z)) (m : ∀ z, Γ(C'.toScheme, W z))
    (Ω_sh : SheafOfModules.{u} C'.toScheme.ringCatSheaf) (M : ι → SheafOfModules.{u} C'.toScheme.ringCatSheaf)
    [_instFB : HasFiniteBiproducts (SheafOfModules.{u} C'.toScheme.ringCatSheaf)] (e_iso : Ω_sh ≅ ⨁ M)
    (g : ∀ z, (ExtensionByZeroModules.jShriek (W z) C'.toScheme.ringCatSheaf).obj
      (SheafOfModules.unit (ExtensionByZeroModules.resRing (W z) C'.toScheme.ringCatSheaf)) ⟶ M z)
    (hw : ∀ z, (ExtensionByZeroModules.jShriek (W z) C'.toScheme.ringCatSheaf).map
      (jShriekSmulUnit C'.toScheme (W z) (m z)) ≫ g z = 0)
    (hSX : ∀ z, (ShortComplex.mk ((ExtensionByZeroModules.jShriek (W z) C'.toScheme.ringCatSheaf).map
      (jShriekSmulUnit C'.toScheme (W z) (m z))) (g z) (hw z)).ShortExact)
    (v : Abelian.Ext.{u} Ω_sh (SheafOfModules.unit C'.toScheme.ringCatSheaf) 1) (z : ι) :
    chartQuotEquivOf C' W hW m Ω_sh M e_iso g hw hSX v z =
      chartExtOneEquivQuot_aux C' (W z) (hW z) (m z) (M z) (g z) (hw z) (hSX z)
        (_instLin := schemeSectionLinear.{u} C'.str) rfl
        ((Abelian.Ext.mk₀ (biproduct.ι M z ≫ e_iso.inv)).comp v (zero_add 1)) := by
  dsimp only [chartQuotEquivOf]
  exact extEquivPiChartsGeneric_apply (𝒞 := SheafOfModules.{u} C'.toScheme.ringCatSheaf)
    (_instLin := schemeSectionLinear.{u} C'.str) Ω_sh (SheafOfModules.unit C'.toScheme.ringCatSheaf) M e_iso
    (fun z => chartExtOneEquivQuot_aux C' (W z) (hW z) (m z) (M z) (g z) (hw z) (hSX z)
      (_instLin := schemeSectionLinear.{u} C'.str) rfl) v z

/-- Chartwise quotient decomposition of `Ext¹_C(Ω_{C/D}, 𝒪_C)` for a chosen `IsolatingCharts`. -/
def chartQuotEquivC (charts : IsolatingCharts π) :=
  let _instDec : DecidableEq (ramificationSupportFinset π) := Classical.decEq _
  let _ : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf) := Abelian.hasFiniteBiproducts
  chartQuotEquivOf C charts.W charts.hW (isolatingChartGen π charts)
    (curveCoverCotangentSheaf π) (chartComp π charts) (chartBiprodIsoC π charts)
    (chartShortExactG_C π charts) (chartShortExactHW_C π charts) (chartShortExact_C π charts)

/-- Chartwise quotient decomposition of `Ext¹_{C_Ω}(Ω_{C_Ω/D_Ω}, 𝒪_{C_Ω})`. -/
def chartQuotEquivΩ (charts : IsolatingCharts π) :=
  let _instDec : DecidableEq (ramificationSupportFinset π) := Classical.decEq _
  let _ : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf) := Abelian.hasFiniteBiproducts
  let _ : HasFiniteBiproducts (SheafOfModules.{u} (C.baseChange Ω).toScheme.ringCatSheaf) := Abelian.hasFiniteBiproducts
  let _ : PreservesFiniteLimits (baseChangePB C Ω) := instPreservesFiniteLimitsModulePullbackBaseChangeProj C Ω
  let _ : PreservesFiniteColimits (baseChangePB C Ω) := instPreservesFiniteColimitsModulePullbackBaseChangeProj C Ω
  chartQuotEquivOf (C.baseChange Ω) (fun z => baseChangeProj C Ω ⁻¹ᵁ charts.W z)
    (fun z => (charts.hW z).preimage (baseChangeProj C Ω))
    (fun z => ((baseChangeProj C Ω).app (charts.W z)).hom (isolatingChartGen π charts z))
    (curveCoverCotangentSheaf (CurveCover.baseChange Ω π)) ((baseChangePB C Ω).obj ∘ chartComp π charts)
    (chartPullbackBiprodIso π Ω charts) (chartShortExactG_Omega π Ω charts)
    (chartShortExactHW_Omega π Ω charts) (fun z => chartShortExact_Omega π Ω charts z)

/-- Chartwise `Ω`-linear quotient base-change equivalence for `IsolatingCharts`. -/
def chartQuotTensorEquiv (charts : IsolatingCharts π) (z : ramificationSupportFinset π) :
    let W := charts.W z
    let m := isolatingChartGen π charts z
    let WΩ := baseChangeProj C Ω ⁻¹ᵁ W
    let mΩ := ((baseChangeProj C Ω).app W).hom m
    let _ := idealQuotientModuleOf (schemeSectionScalarHom C.str (op W)).toAlgebra (Ideal.span {m})
    LinearEquivOn Ω
      (inferInstance : Module Ω (Ω ⊗[k] (Γ(C.toScheme, W) ⧸ Ideal.span {m})))
      (idealQuotientModuleOf (schemeSectionScalarHom (C.baseChange Ω).str (op WΩ)).toAlgebra
        (Ideal.span {mΩ})) :=
  let p := baseChangeProj C Ω
  let W := charts.W z; let m := isolatingChartGen π charts z
  let WΩ := p ⁻¹ᵁ W; let mΩ := (p.app W).hom m
  let algkW : Algebra k Γ(C.toScheme, W) := (schemeSectionScalarHom C.str (op W)).toAlgebra
  let algΩW' : Algebra Ω Γ((C.baseChange Ω).toScheme, WΩ) := (schemeSectionScalarHom (C.baseChange Ω).str (op WΩ)).toAlgebra
  let algWW' : Algebra Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ) := (p.app W).hom.toAlgebra
  let algkW' : Algebra k Γ((C.baseChange Ω).toScheme, WΩ) := (algWW'.algebraMap.comp algkW.algebraMap).toAlgebra
  let t1 : IsScalarTower k Ω Γ((C.baseChange Ω).toScheme, WΩ) :=
    IsScalarTower.of_algebraMap_eq fun c => schemeSectionScalarHom_baseChangeProj C Ω W c
  let t2 : IsScalarTower k Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let hpush := isPushout_preimage_baseChangeProj C Ω (charts.hW z)
  @chartQuotBaseChangeEquiv k Ω Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ)
    _ _ _ _ algkW _ algΩW' algkW' algWW' t1 t2 hpush m mΩ rfl

private theorem chartQuotTensorEquiv_tmul (charts : IsolatingCharts π)
    (z : ramificationSupportFinset π) (a : Γ(C.toScheme, charts.W z)) :
    let W := charts.W z; let m := isolatingChartGen π charts z
    let mΩ := ((baseChangeProj C Ω).app W).hom m
    let _ := idealQuotientModuleOf (schemeSectionScalarHom C.str (op W)).toAlgebra (Ideal.span {m})
    chartQuotTensorEquiv π Ω charts z ((1 : Ω) ⊗ₜ[k] Ideal.Quotient.mk (Ideal.span {m}) a) =
      Ideal.Quotient.mk (Ideal.span {mΩ}) (((baseChangeProj C Ω).app W).hom a) := by
  intro W m mΩ _
  let WΩ := baseChangeProj C Ω ⁻¹ᵁ W
  let algkW : Algebra k Γ(C.toScheme, W) := (schemeSectionScalarHom C.str (op W)).toAlgebra
  let algΩW' : Algebra Ω Γ((C.baseChange Ω).toScheme, WΩ) := (schemeSectionScalarHom (C.baseChange Ω).str (op WΩ)).toAlgebra
  let algWW' : Algebra Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ) := ((baseChangeProj C Ω).app W).hom.toAlgebra
  let algkW' : Algebra k Γ((C.baseChange Ω).toScheme, WΩ) := (algWW'.algebraMap.comp algkW.algebraMap).toAlgebra
  let t1 : IsScalarTower k Ω Γ((C.baseChange Ω).toScheme, WΩ) := IsScalarTower.of_algebraMap_eq fun c => schemeSectionScalarHom_baseChangeProj C Ω W c
  let t2 : IsScalarTower k Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact @chartQuotBaseChangeEquiv_tmul k Ω Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ)
    _ _ _ _ algkW _ algΩW' algkW' algWW' t1 t2 (isPushout_preimage_baseChangeProj C Ω (charts.hW z)) m mΩ rfl a

theorem chartQuotEquiv_compat (charts : IsolatingCharts π)
    (v : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
    (z : ramificationSupportFinset π) :
    let _ := idealQuotientModuleOf (schemeSectionScalarHom C.str (op (charts.W z))).toAlgebra
      (Ideal.span {isolatingChartGen π charts z})
    chartQuotEquivΩ π Ω charts (extPullbackMap π Ω v) z =
      chartQuotTensorEquiv π Ω charts z ((1 : Ω) ⊗ₜ[k] chartQuotEquivC π charts v z) := by
  intro _
  let p := baseChangeProj C Ω; let pb := baseChangePB C Ω
  let _instDec_ram : DecidableEq (ramificationSupportFinset π) := Classical.decEq _
  let _ : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf) := Abelian.hasFiniteBiproducts
  let _ : HasFiniteBiproducts (SheafOfModules.{u} (C.baseChange Ω).toScheme.ringCatSheaf) := Abelian.hasFiniteBiproducts
  let _ : PreservesFiniteLimits pb := instPreservesFiniteLimitsModulePullbackBaseChangeProj C Ω
  let _ : PreservesFiniteColimits pb := instPreservesFiniteColimitsModulePullbackBaseChangeProj C Ω
  let m := isolatingChartGen π charts z; let WΩ := p ⁻¹ᵁ charts.W z; let mΩ := (p.app (charts.W z)).hom m
  let e_loc_C := chartExtOneEquivQuot_aux C (charts.W z) (charts.hW z) m
    (chartComp π charts z) (chartShortExactG_C π charts z) (chartShortExactHW_C π charts z)
    (chartShortExact_C π charts z) (_instLin := schemeSectionLinear.{u} C.str) rfl
  let e_loc_Ω := chartExtOneEquivQuot_aux (C.baseChange Ω) WΩ ((charts.hW z).preimage p) mΩ
    (pb.obj (chartComp π charts z)) (chartShortExactG_Omega π Ω charts z)
    (chartShortExactHW_Omega π Ω charts z) (chartShortExact_Omega π Ω charts z)
    (_instLin := schemeSectionLinear.{u} (C.baseChange Ω).str) rfl
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (chartQuotEquivC π charts v z)
  have htm := chartQuotTensorEquiv_tmul π Ω charts z a
  have hvz : e_loc_C.symm (Ideal.Quotient.mk (Ideal.span {m}) a) =
      (Abelian.Ext.mk₀ (biproduct.ι (chartComp π charts) z ≫ (chartBiprodIsoC π charts).inv)).comp v (zero_add 1) := by
    have hce : chartQuotEquivC π charts v z = e_loc_C ((Abelian.Ext.mk₀ (biproduct.ι (chartComp π charts) z ≫
          (chartBiprodIsoC π charts).inv)).comp v (zero_add 1)) :=
      chartQuotEquivOf_apply C charts.W charts.hW (isolatingChartGen π charts)
        (curveCoverCotangentSheaf π) (chartComp π charts) (chartBiprodIsoC π charts)
        (chartShortExactG_C π charts) (chartShortExactHW_C π charts) (chartShortExact_C π charts) v z
    rw [ha, hce]; exact e_loc_C.symm_apply_apply _
  have hvz_pb := extPullbackChartPoint π Ω
    (instLinC := schemeSectionLinear.{u} C.str) (instLinCΩ := schemeSectionLinear.{u} (C.baseChange Ω).str) rfl rfl charts z v a hvz
  have hceΩ : chartQuotEquivΩ π Ω charts (extPullbackMap π Ω v) z =
      e_loc_Ω ((Abelian.Ext.mk₀ (biproduct.ι ((baseChangePB C Ω).obj ∘ chartComp π charts) z ≫
        (chartPullbackBiprodIso π Ω charts).inv)).comp (extPullbackMap π Ω v) (zero_add 1)) :=
    chartQuotEquivOf_apply (C.baseChange Ω) (fun z => baseChangeProj C Ω ⁻¹ᵁ charts.W z)
      (fun z => (charts.hW z).preimage (baseChangeProj C Ω))
      (fun z => ((baseChangeProj C Ω).app (charts.W z)).hom (isolatingChartGen π charts z))
      (curveCoverCotangentSheaf (CurveCover.baseChange Ω π)) ((baseChangePB C Ω).obj ∘ chartComp π charts)
      (chartPullbackBiprodIso π Ω charts) (chartShortExactG_Omega π Ω charts)
      (chartShortExactHW_Omega π Ω charts) (fun z => chartShortExact_Omega π Ω charts z) (extPullbackMap π Ω v) z
  rw [← ha, htm, hceΩ, ← hvz_pb, e_loc_Ω.apply_symm_apply]

def equivOfChartsGeneric_pair {k : Type u} (Ω : Type u)
    {E E' : Type u} [Field k] [Field Ω] [Algebra k Ω]
    [AddCommGroup E] [AddCommGroup E']
    {mE : Module k E} {mE' : Module Ω E'}
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {Q Q' : ι → Type u} [∀ z, AddCommGroup (Q z)] [∀ z, AddCommGroup (Q' z)]
    {mQ : ∀ z, Module k (Q z)} {mQ' : ∀ z, Module Ω (Q' z)}
    (eC : LinearEquivOn k mE (piModuleOf mQ))
    (eΩ : LinearEquivOn Ω mE' (piModuleOf mQ'))
    (eQ : ∀ z, let _ := mQ z; LinearEquivOn Ω (inferInstance : Module Ω (Ω ⊗[k] Q z)) (mQ' z))
    (f : E → E')
    (hf : ∀ v z, let _ := mQ z; eΩ (f v) z = eQ z ((1 : Ω) ⊗ₜ[k] eC v z)) :
    let _ := mE
    { e : LinearEquivOn Ω (inferInstance : Module Ω (Ω ⊗[k] E)) mE' //
      ∀ v, e ((1 : Ω) ⊗ₜ[k] v) = f v } :=
  ⟨equivOfChartsGeneric Ω eC eΩ eQ,
    fun v => equivOfChartsGeneric_tmul_one Ω eC eΩ eQ v (f v) (hf v)⟩

def extBaseChangeEquiv_pair :=
  let _instDec : DecidableEq (ramificationSupportFinset π) := Classical.decEq _
  let charts := (nonempty_isolatingCharts π).some
  equivOfChartsGeneric_pair Ω (chartQuotEquivC π charts) (chartQuotEquivΩ π Ω charts)
    (chartQuotTensorEquiv π Ω charts) (extPullbackMap π Ω) (chartQuotEquiv_compat π Ω charts)

/-- The `Ω`-linear base-change equivalence
`Ω ⊗[k] Ext¹_C(Ω_{C/D}, 𝒪_C) ≃ₗ[Ω] Ext¹_{C_Ω}(Ω_{C_Ω/D_Ω}, 𝒪_{C_Ω})`. -/
def extBaseChangeEquiv :
    let _instModk := extModuleOfLinear (schemeSectionLinear.{u} C.str)
      (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1
    LinearEquivOn Ω
      (inferInstance : Module Ω (Ω ⊗[k] Abelian.Ext.{u} (curveCoverCotangentSheaf π)
        (SheafOfModules.unit C.toScheme.ringCatSheaf) 1))
      (extModuleOfLinear (schemeSectionLinear.{u} (C.baseChange Ω).str)
        (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
        (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1) :=
  (extBaseChangeEquiv_pair π Ω).1

@[simp]
theorem extBaseChangeEquiv_tmul_one (v : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
    (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    let _instModk := extModuleOfLinear (schemeSectionLinear.{u} C.str)
      (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1
    extBaseChangeEquiv π Ω ((1 : Ω) ⊗ₜ[k] v) = extPullbackMap π Ω v :=
  (extBaseChangeEquiv_pair π Ω).2 v

@[simp]
theorem extBaseChangeEquiv_tmul (c : Ω) (v : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
    (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    let _instModk := extModuleOfLinear (schemeSectionLinear.{u} C.str)
      (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1
    let _instModΩ := extModuleOfLinear (schemeSectionLinear.{u} (C.baseChange Ω).str)
      (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
      (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1
    extBaseChangeEquiv π Ω (c ⊗ₜ[k] v) = c • extPullbackMap π Ω v := by
  intro _instModk _instModΩ
  have hc : c ⊗ₜ[k] v = c • ((1 : Ω) ⊗ₜ[k] v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hc, (extBaseChangeEquiv π Ω).map_smul, extBaseChangeEquiv_tmul_one]

/-- `z' ∈ ramificationSupportFinset (π.baseChange Ω)` iff its projection lies in
`ramificationSupportFinset π`. -/
theorem mem_ramificationSupportFinset_baseChange_iff (z' : (C.baseChange Ω).toScheme) :
    let _instCZ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
    z' ∈ ramificationSupportFinset (CurveCover.baseChange Ω π) ↔
      (baseChangeProj C Ω).base z' ∈ ramificationSupportFinset π := by
  intro _instCZ
  have hcomap : (ramificationIdealOfHom π.toHom).comap (baseChangeProj C Ω) =
      ramificationIdealOfHom (CurveCover.baseChange Ω π).toHom :=
    ramificationIdealOfHom_comap_of_isPullback (baseChangeProj C Ω) (CurveCover.baseChange Ω π).toHom
      π.toHom (baseChangeProj D Ω) (isPullback_baseChangeCover Ω π)
  rw [mem_ramificationSupportFinset_iff, mem_ramificationSupportFinset_iff,
    Scheme.IdealSheafData.mem_supportSet_iff_mem_support,
    Scheme.IdealSheafData.mem_supportSet_iff_mem_support, ← hcomap,
    Scheme.IdealSheafData.support_comap]
  rfl

/-- Additive isomorphism from `(SheafOfModules.unit O)_x` to `O_x`. -/
def unitStalkRingAddEquiv {X : TopCat.{u}} (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (x : X) :
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X) (_root_.SheafOfModules.unit O).val.presheaf x) ≃+
      (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x) :=
  (preservesColimitIso (forget₂ RingCat.{u} AddCommGrpCat.{u}) ((OpenNhds.inclusion x).op ⋙ O.obj)).symm.addCommGroupIsoToAddEquiv

theorem unitStalkRingAddEquiv_germ {X : TopCat.{u}} (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (x : X) (U : Opens X) (hx : x ∈ U) (r : O.obj.obj (op U)) :
    unitStalkRingAddEquiv O x ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
          (_root_.SheafOfModules.unit O).val.presheaf U x hx).hom r) =
      (TopCat.Presheaf.germ (C := RingCat.{u}) (X := X) O.obj U x hx).hom r :=
  congrArg (fun q => q.hom r) (ι_preservesColimitIso_inv (forget₂ RingCat.{u} AddCommGrpCat.{u})
      ((OpenNhds.inclusion x).op ⋙ O.obj) (op ⟨U, hx⟩))

/-- Canonical `AddEquiv` from the stalk of `𝒪_X` as a module to `X.presheaf.stalk x`. -/
def stalkUnitAddEquiv (X : Scheme.{u}) (x : X) :
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (SheafOfModules.unit (structureSheafRing X.toRingedSpace)).val.presheaf x) ≃+
      (X.presheaf.stalk x) :=
  (unitStalkRingAddEquiv (structureSheafRing X.toRingedSpace) x).trans (ringStalkRingEquiv X x).toAddEquiv

theorem stalkUnitAddEquiv_germ (X : Scheme.{u}) (x : X) (U : X.Opens) (hxU : x ∈ U) (s : Γ(X, U)) :
    stalkUnitAddEquiv X x ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
        (SheafOfModules.unit (structureSheafRing X.toRingedSpace)).val.presheaf U x hxU).hom s) =
      (X.presheaf.germ U x hxU).hom s := by
  dsimp only [stalkUnitAddEquiv, AddEquiv.trans_apply]
  rw [unitStalkRingAddEquiv_germ (structureSheafRing X.toRingedSpace) x U hxU s]; exact ringStalkRingEquiv_germ X x U hxU s

/-- Canonical isomorphism identifying `(stalkFunctor x).obj (SheafOfModules.unit 𝒪_X)` (with
scalars restricted along `ringStalkRingEquiv`) with `ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)`. -/
def stalkUnitIso (X : Scheme.{u}) (x : X) :
    (ModuleCat.restrictScalars (ringStalkRingEquiv X x).symm.toRingHom).obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing X.toRingedSpace) x).obj
          (SheafOfModules.unit (structureSheafRing X.toRingedSpace))) ≅
      ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x) :=
  let O := structureSheafRing X.toRingedSpace
  let M₁ := (ModuleCat.restrictScalars (ringStalkRingEquiv X x).symm.toRingHom).obj
    ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).obj (SheafOfModules.unit O))
  let e : @LinearEquiv (X.presheaf.stalk x) (X.presheaf.stalk x) _ _
      (RingHom.id _) (RingHom.id _) _ _ M₁ (X.presheaf.stalk x) _ inferInstance M₁.isModule inferInstance :=
    { __ := stalkUnitAddEquiv X x
      map_smul' := fun c m => by
        rw [RingHom.id_apply]
        obtain ⟨U, hxU, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf c
        obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (SheafOfModules.unit O).val.presheaf m
        let W := U ⊓ V; have hxW : x ∈ W := ⟨hxU, hxV⟩
        let rW : Γ(X, W) := X.presheaf.map (homOfLE inf_le_left).op r
        let sW : Γ(X, W) := X.presheaf.map (homOfLE inf_le_right).op s
        have hrW : (X.presheaf.germ W x hxW).hom rW = (X.presheaf.germ U x hxU).hom r :=
          TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE inf_le_left) x hxW r
        have hsW : (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (SheafOfModules.unit O).val.presheaf W x hxW).hom sW =
            (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (SheafOfModules.unit O).val.presheaf V x hxV).hom s :=
          TopCat.Presheaf.germ_res_apply (SheafOfModules.unit O).val.presheaf (homOfLE inf_le_right) x hxW s
        rw [← hrW, ← hsW]
        have hsm : @HSMul.hSMul _ _ _ (@instHSMul _ _ (stalkObjSchemeModule X x (SheafOfModules.unit O)).toSMul)
            ((X.presheaf.germ W x hxW).hom rW)
            ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (SheafOfModules.unit O).val.presheaf W x hxW).hom sW) =
            (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (SheafOfModules.unit O).val.presheaf W x hxW).hom (rW * sW) :=
          stalkObjSchemeModule_smul X x (SheafOfModules.unit O) W hxW rW sW
        exact (congrArg (stalkUnitAddEquiv X x) hsm).trans ((stalkUnitAddEquiv_germ X x W hxW (rW * sW)).trans
          ((map_mul (X.presheaf.germ W x hxW).hom rW sW).trans
            (congrArg (((X.presheaf.germ W x hxW).hom rW) * ·) (stalkUnitAddEquiv_germ X x W hxW sW).symm))) }
  { hom := @ModuleCat.ofHom (X.presheaf.stalk x) _ M₁ (X.presheaf.stalk x) M₁.isAddCommGroup M₁.isModule inferInstance inferInstance e.toLinearMap
    inv := @ModuleCat.ofHom (X.presheaf.stalk x) _ (X.presheaf.stalk x) M₁ inferInstance inferInstance M₁.isAddCommGroup M₁.isModule e.symm.toLinearMap
    hom_inv_id := ModuleCat.hom_ext (DFunLike.ext _ _ fun m => e.symm_apply_apply m)
    inv_hom_id := ModuleCat.hom_ext (DFunLike.ext _ _ fun m => e.apply_symm_apply m) }

@[simp]
theorem stalkUnitIso_hom_germ (X : Scheme.{u}) (x : X) (U : X.Opens) (hxU : x ∈ U) (s : Γ(X, U)) :
    (stalkUnitIso X x).hom.hom ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
        (SheafOfModules.unit (structureSheafRing X.toRingedSpace)).val.presheaf U x hxU).hom s) =
      (X.presheaf.germ U x hxU).hom s := stalkUnitAddEquiv_germ X x U hxU s

/-- Helper: `LinearMap.comp` with explicit `Module` instances. -/
def linearCompOf {R M₁ M₂ M₃ : Type*} [Semiring R] [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
    (m₁ : Module R M₁) (m₂ : Module R M₂) (m₃ : Module R M₃)
    (g : @LinearMap R R _ _ (RingHom.id R) M₂ M₃ _ _ m₂ m₃) (f : @LinearMap R R _ _ (RingHom.id R) M₁ M₂ _ _ m₁ m₂) :
    @LinearMap R R _ _ (RingHom.id R) M₁ M₃ _ _ m₁ m₃ :=
  @LinearMap.mk R R _ _ (RingHom.id R) M₁ M₃ _ _ m₁ m₃
    { toFun := fun x => g (f x), map_add' := fun x y => by rw [f.map_add, g.map_add] }
    fun r x => by dsimp only; rw [f.map_smul, g.map_smul, RingHom.id_apply]

/-- Helper: `LinearMap.pi` with explicit `Module` instances. -/
def piLinearMapOf {R M : Type*} {ι : Type*} {N : ι → Type*} [Semiring R] [AddCommMonoid M] [∀ i, AddCommMonoid (N i)]
    (mM : Module R M) (mN : ∀ i, Module R (N i)) (f : ∀ i, @LinearMap R R _ _ (RingHom.id R) M (N i) _ _ mM (mN i)) :
    @LinearMap R R _ _ (RingHom.id R) M (∀ i, N i) _ _ mM (@Pi.module ι N R _ _ mN) :=
  @LinearMap.mk R R _ _ (RingHom.id R) M (∀ i, N i) _ _ mM (@Pi.module ι N R _ _ mN)
    { toFun := fun x i => f i x, map_add' := fun x y => funext fun i => (f i).map_add x y }
    fun r x => funext fun i => by rw [RingHom.id_apply]; exact (f i).map_smul r x

/-- Helper: `LinearMap.proj` with explicit `Module` instances. -/
def projLinearMapOf {R : Type*} {ι : Type*} {N : ι → Type*} [Semiring R]
    [∀ i, AddCommMonoid (N i)] (mN : ∀ i, Module R (N i)) (i : ι) :
    @LinearMap R R _ _ (RingHom.id R) (∀ j, N j) (N i) _ _ (@Pi.module ι N R _ _ mN) (mN i) :=
  @LinearMap.mk R R _ _ (RingHom.id R) (∀ j, N j) (N i) _ _ (@Pi.module ι N R _ _ mN) (mN i)
    { toFun := fun v => v i
      map_add' := fun _ _ => rfl }
    fun _ _ => rfl

/-- Helper: `LinearEquiv.ofBijective` with TC `Module` instances. -/
def equivOfBijectiveAux {k M₁ M₂ : Type*} [Field k] [AddCommMonoid M₁] [AddCommMonoid M₂]
    [Module k M₁] [Module k M₂] (f : M₁ →ₗ[k] M₂) (hf : Function.Bijective f) :
    M₁ ≃ₗ[k] M₂ :=
  LinearEquiv.ofBijective f hf

/-- Helper: `LinearEquiv.ofBijective` with explicit `Module` instances. -/
def equivOfBijectiveOn {k M₁ M₂ : Type*} [Field k] [AddCommMonoid M₁] [AddCommMonoid M₂]
    (m₁ : Module k M₁) (m₂ : Module k M₂)
    (f : @LinearMap k k _ _ (RingHom.id k) M₁ M₂ _ _ m₁ m₂) (hf : Function.Bijective f) :
    LinearEquivOn k m₁ m₂ :=
  @equivOfBijectiveAux k M₁ M₂ _ _ _ m₁ m₂ f hf

/-- Helper: local `k`-linear equivalence between `R_z ⧸ (m_z)` and stalk `Ext¹` from a
short exact sequence `0 → R_z →[·m_z] R_z → X₃ → 0`. -/
def stalkLocalExtEquiv {k : Type u} [Field k] {R_z : Type u} [CommRing R_z]
    [algRz : Algebra k R_z] [linRz : Linear k (ModuleCat.{u} R_z)]
    (hlinRz : linRz = @ModuleCat.linearOverField k inferInstance R_z inferInstance algRz)
    (m_z : R_z) (X₃ : ModuleCat.{u} R_z) (g : ModuleCat.of R_z R_z ⟶ X₃)
    (hw : ModuleCat.ofHom (LinearMap.lsmul R_z R_z m_z) ≫ g = 0)
    (hSX : (ShortComplex.mk (ModuleCat.ofHom (LinearMap.lsmul R_z R_z m_z)) g hw).ShortExact) :
    LinearEquivOn k (idealQuotientModuleOf algRz (Ideal.span {m_z}))
      (extModuleOfLinear linRz X₃ (ModuleCat.of R_z R_z) 1) := by
  let S_loc := ShortComplex.mk (ModuleCat.ofHom (LinearMap.lsmul R_z R_z m_z)) g hw
  have hExt_proj : ∀ ζ : Abelian.Ext.{u} S_loc.X₂ (ModuleCat.of R_z R_z) 1, ζ = 0 := fun _ => Abelian.Ext.eq_zero_of_projective _
  let eHomFun : @LinearMap k k _ _ (RingHom.id k) (S_loc.X₁ ⟶ ModuleCat.of R_z R_z) R_z _ _
      (@Linear.homModule k _ (ModuleCat.{u} R_z) _ _ linRz S_loc.X₁ (ModuleCat.of R_z R_z)) algRz.toModule :=
    @LinearMap.mk k k _ _ (RingHom.id k) (S_loc.X₁ ⟶ ModuleCat.of R_z R_z) R_z _ _
      (@Linear.homModule k _ (ModuleCat.{u} R_z) _ _ linRz S_loc.X₁ (ModuleCat.of R_z R_z)) algRz.toModule
      { toFun := fun φ => φ.hom 1, map_add' := fun _ _ => rfl }
      (fun c φ => by
        rw [RingHom.id_apply]
        have hsm : (@HSMul.hSMul k (S_loc.X₁ ⟶ ModuleCat.of R_z R_z) _
            (@instHSMul _ _ (@Linear.homModule k _ (ModuleCat.{u} R_z) _ _ linRz
              S_loc.X₁ (ModuleCat.of R_z R_z)).toSMul) c φ).hom 1 = (algRz.algebraMap c) • (φ.hom 1) := by rw [hlinRz]; rfl
        exact hsm.trans (by rw [smul_eq_mul, ← Algebra.smul_def]))
  let eHom : LinearEquivOn k (@Linear.homModule k _ (ModuleCat.{u} R_z) _ _ linRz S_loc.X₁ (ModuleCat.of R_z R_z)) algRz.toModule :=
    @LinearEquiv.mk k k _ _ (RingHom.id k) (RingHom.id k) _ _ (S_loc.X₁ ⟶ ModuleCat.of R_z R_z) R_z _ _
      (@Linear.homModule k _ (ModuleCat.{u} R_z) _ _ linRz S_loc.X₁ (ModuleCat.of R_z R_z)) algRz.toModule
      eHomFun (fun r => ModuleCat.ofHom (LinearMap.lsmul R_z R_z r))
      (fun φ => ModuleCat.hom_ext (LinearMap.ext fun r => by
        change (φ.hom 1) * r = φ.hom r; rw [mul_comm, ← smul_eq_mul, ← φ.hom.map_smul, smul_eq_mul, mul_one]))
      (fun r => mul_one r)
  have hrng_eq : ∀ r : R_z, (∃ φ : S_loc.X₂ ⟶ ModuleCat.of R_z R_z, eHom (S_loc.f ≫ φ) = r) ↔ r ∈ (Ideal.span {m_z}).restrictScalars k := by
    intro r; change _ ↔ r ∈ Ideal.span {m_z}; rw [Ideal.mem_span_singleton]; constructor
    · rintro ⟨φ, rfl⟩; refine ⟨φ.hom 1, ?_⟩
      change φ.hom (m_z * 1) = m_z * φ.hom 1; rw [← smul_eq_mul m_z 1, φ.hom.map_smul, smul_eq_mul]
    · rintro ⟨c, rfl⟩; refine ⟨ModuleCat.ofHom (LinearMap.lsmul R_z R_z c), ?_⟩
      change c * (m_z * 1) = m_z * c; rw [mul_one, mul_comm]
  exact (@idealQuotientSubmoduleEquiv k R_z _ _ algRz (Ideal.span {m_z})).symm.trans
    (quotEquivExtOneOfShortExact hSX (ModuleCat.of R_z R_z) hExt_proj eHom ((Ideal.span {m_z}).restrictScalars k) hrng_eq)

theorem stalkLocalExtEquiv_mk {k : Type u} [Field k] {R_z : Type u} [CommRing R_z]
    [algRz : Algebra k R_z] [linRz : Linear k (ModuleCat.{u} R_z)]
    (hlinRz : linRz = @ModuleCat.linearOverField k inferInstance R_z inferInstance algRz)
    (m_z : R_z) (X₃ : ModuleCat.{u} R_z) (g : ModuleCat.of R_z R_z ⟶ X₃)
    (hw : ModuleCat.ofHom (LinearMap.lsmul R_z R_z m_z) ≫ g = 0)
    (hSX : (ShortComplex.mk (ModuleCat.ofHom (LinearMap.lsmul R_z R_z m_z)) g hw).ShortExact) (a_z : R_z) :
    stalkLocalExtEquiv hlinRz m_z X₃ g hw hSX (Ideal.Quotient.mk (Ideal.span {m_z}) a_z) =
      hSX.extClass.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R_z R_z a_z))) (add_zero 1) := by
  have hid := @idealQuotientSubmoduleEquiv_symm_mk k R_z _ _ algRz (Ideal.span {m_z}) a_z
  dsimp only [stalkLocalExtEquiv, LinearEquiv.trans_apply]; rw [hid]
  exact quotEquivExtOneOfShortExact_mk hSX (ModuleCat.of R_z R_z) _ _ _ _ a_z

end ExtBaseChangeIso

end SimplyBranched
