/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterModelGenCharts

/-!
# Generic Fibre Isomorphism and Galois Equivariance of `ℳ`

Constructs `p1ToClusterModelGenHom`, `clusterModelGenToP1`, and the main
generic-fibre isomorphism `clusterModelGenericIso` with `clusterModelGenericIso_over`
and `clusterModelAut_generic`!
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField TensorProduct

universe u

section ClusterModelGeneric

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)}
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])

/-! ### Abstract Algebraic, Gluing, and Equivariance Helpers -/

private lemma sub_sub_sub_algebraMap {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (x : A) (r r₀ : R) :
    (x - algebraMap R A r) - (x - algebraMap R A r₀) = algebraMap R A (r₀ - r) := by
  rw [map_sub]; ring

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
private lemma one_sub_ratC_mul_inv_ne_zero (r : L) :
    1 - ratC r * (ratX L)⁻¹ ≠ 0 := by
  have hEq : 1 - ratC r * (ratX L)⁻¹ = (ratX L - ratC r) / ratX L := by
    field_simp [ratX_ne_zero L]
  rw [hEq]; exact div_ne_zero (ratX_sub_ratC_ne_zero r) (ratX_ne_zero L)

private lemma field_inv_eq_mul_mul_inv {F : Type*} [Field F] {a b : F} (hb : b ≠ 0) :
    a⁻¹ = b * (a * b)⁻¹ := by
  rw [mul_inv, mul_comm a⁻¹ b⁻¹, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]

private lemma field_inv_eq_mul_mul_inv' {F : Type*} [Field F] {a b : F} (ha : a ≠ 0) :
    b⁻¹ = a * (a * b)⁻¹ := by
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

private lemma p1InfRing_finsetProd_coe {F : Type*} [Field F] (S : Finset F) :
    ((∏ r ∈ S, (1 - algebraMap F (p1InfRing F) r *
        ⟨(ratX F)⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩) : p1InfRing F) : RatFunc F) =
      ∏ r ∈ S, (1 - ratC r * (ratX F)⁻¹) := by
  rw [SubmonoidClass.coe_finsetProd]
  exact Finset.prod_congr rfl fun _ _ => by
    rw [Subalgebra.coe_sub, Subalgebra.coe_one, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]; rfl

lemma subringGlueData_isReduced {R F : Type u} [CommRing R] [CommRing F] [IsDomain F]
    [Algebra R F] (D : SubringGlueData R F) : IsReduced D.glued := by
  have _ : ∀ i : D.toSchemeGlueData.openCover.I₀, IsReduced (D.toSchemeGlueData.openCover.X i) := by
    intro i; change IsReduced (Spec (.of (D.A i))); infer_instance
  exact IsReduced.of_openCover _ D.toSchemeGlueData.openCover

lemma subringGlueData_ι_isDominant {R F : Type u} [CommRing R] [CommRing F] [IsDomain F]
    [Algebra R F] (D : SubringGlueData R F) [IrreducibleSpace D.glued] (i : D.J) :
    IsDominant (D.ι i) := by
  have _ : IsOpenImmersion (D.ι i) := D.toSchemeGlueData.ι_isOpenImmersion i
  have _ : Nonempty (Spec (.of (D.A i))) := ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (D.A i))⟩
  exact isDominant_of_openImmersion_irreducible (D.ι i)

private def subalgAutHom {R F : Type u} [CommRing R] [CommRing F] [Algebra R F]
    {A B : Subalgebra R F} (τ : F ≃+* F) (hτ : ∀ x : F, x ∈ A → τ x ∈ B) : A →+* B where
  toFun x := ⟨τ x.1, hτ x.1 x.2⟩
  map_one' := Subtype.ext (map_one τ)
  map_mul' _ _ := Subtype.ext (map_mul τ _ _)
  map_zero' := Subtype.ext (map_zero τ)
  map_add' _ _ := Subtype.ext (map_add τ _ _)

private lemma pullback_comp_str_eq_gen {C : Type*} [Category C] {X₁ X₂ Y Z S : C}
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) [HasPullback f₁ f₂]
    (g₁ : X₁ ⟶ Z) (g₂ : X₂ ⟶ Z) (sZ : Z ⟶ S) (sY : Y ⟶ S)
    (h₁ : g₁ ≫ sZ = f₁ ≫ sY) (h₂ : g₂ ≫ sZ = f₂ ≫ sY) :
    (pullback.fst f₁ f₂ ≫ g₁) ≫ sZ = (pullback.snd f₁ f₂ ≫ g₂) ≫ sZ := by
  rw [Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc, ← Category.assoc, pullback.condition]

private lemma glue_compat_symm_gen {C : Type*} [Category C] {V₁ V₂ U₁ U₂ X : C}
    (t₁₂ : V₁ ⟶ V₂) (t₂₁ : V₂ ⟶ V₁) (f₁₂ : V₁ ⟶ U₁) (f₂₁ : V₂ ⟶ U₂)
    (g₁ : U₁ ⟶ X) (g₂ : U₂ ⟶ X)
    (ht : t₁₂ ≫ t₂₁ = 𝟙 V₁) (h : f₂₁ ≫ g₂ = (t₂₁ ≫ f₁₂) ≫ g₁) :
    f₁₂ ≫ g₁ = (t₁₂ ≫ f₂₁) ≫ g₂ := by
  rw [Category.assoc, h, ← Category.assoc, ← Category.assoc, ht, Category.id_comp]

private lemma specOpenCover_toGlueData_overlap {L' F : Type u} [Field L'] [Field F] [Algebra L' F]
    (D : SubringGlueData L' F) [IsSeparated D.str]
    {A0 : Subalgebra L' F} {ι : Type u} (idx : ι → D.J)
    (hA0 : ∀ s : ι, A0 ≤ D.A (idx s)) (h : ι → A0)
    (hloc : ∀ s : ι,
      let _ : Algebra A0 (D.A (idx s)) := (Subalgebra.inclusion (hA0 s)).toAlgebra
      IsLocalization.Away (h s) (D.A (idx s)))
    (hcov : ∀ P : PrimeSpectrum A0, ∃ s : ι, h s ∉ P.asIdeal)
    (G : Subalgebra L' F) (hG : ∀ s : ι, D.A (idx s) ≤ G) (gElem : ∀ s : ι, D.A (idx s))
    (hG_loc : ∀ s : ι,
      let _ : Algebra (D.A (idx s)) G := (Subalgebra.inclusion (hG s)).toAlgebra
      IsLocalization.Away (gElem s) G) (s₁ s₂ : ι) :
    let 𝒲 := specOpenCoverOfLocalizations (R := L') (F := F) (A := A0) (ι := ι)
      (fun s => D.A (idx s)) hA0 h hloc hcov
    pullback.fst (𝒲.f s₁) (𝒲.f s₂) ≫ D.ι (idx s₁) =
      pullback.snd (𝒲.f s₁) (𝒲.f s₂) ≫ D.ι (idx s₂) := by
  intro 𝒲
  let P := pullback (𝒲.f s₁) (𝒲.f s₂)
  let j : Spec (.of G) ⟶ P :=
    pullback.lift
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hG s₁)).toRingHom))
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hG s₂)).toRingHom))
      (spec_map_comp2_eq_comp2 (Subalgebra.inclusion (hA0 s₁)).toRingHom
        (Subalgebra.inclusion (hG s₁)).toRingHom (Subalgebra.inclusion (hA0 s₂)).toRingHom
        (Subalgebra.inclusion (hG s₂)).toRingHom fun _ => Subtype.ext rfl)
  have hj_fst : j ≫ pullback.fst (𝒲.f s₁) (𝒲.f s₂) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hG s₁)).toRingHom) := pullback.lift_fst _ _ _
  have hj_snd : j ≫ pullback.snd (𝒲.f s₁) (𝒲.f s₂) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hG s₂)).toRingHom) := pullback.lift_snd _ _ _
  have _ : IsOpenImmersion (𝒲.f s₁) := 𝒲.map_prop s₁
  have _ : IsOpenImmersion (𝒲.f s₂) := 𝒲.map_prop s₂
  have _ : IsOpenImmersion j := by
    have _ : IsOpenImmersion (j ≫ pullback.fst (𝒲.f s₁) (𝒲.f s₂)) := by
      rw [hj_fst]
      let _ : Algebra (D.A (idx s₁)) G := (Subalgebra.inclusion (hG s₁)).toAlgebra
      have _ : IsLocalization.Away (gElem s₁) G := hG_loc s₁
      exact IsOpenImmersion.of_isLocalization (gElem s₁)
    exact IsOpenImmersion.of_comp _ (pullback.fst (𝒲.f s₁) (𝒲.f s₂))
  have _ : Nonempty (Spec (.of G)) := ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum G)⟩
  have _ : Nonempty P := ⟨j.base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum G)⟩
  have _ : IrreducibleSpace P :=
    irreducibleSpace_of_isOpenEmbedding (pullback.fst (𝒲.f s₁) (𝒲.f s₂) ≫ 𝒲.f s₁).isOpenEmbedding
  have _ : IsDominant j := isDominant_of_openImmersion_irreducible j
  have _ : IsReduced P := isReduced_of_isOpenImmersion (pullback.fst (𝒲.f s₁) (𝒲.f s₂) ≫ 𝒲.f s₁)
  refine ext_of_isDominant_of_isSeparated D.str ?_ j ?_
  · have h1 : D.ι (idx s₁) ≫ D.str = 𝒲.f s₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap L' A0)) :=
      (D.ι_str (idx s₁)).trans (spec_map_comp2_eq_one (algebraMap L' A0)
        (Subalgebra.inclusion (hA0 s₁)).toRingHom (algebraMap L' (D.A (idx s₁))) fun _ => Subtype.ext rfl).symm
    have h2 : D.ι (idx s₂) ≫ D.str = 𝒲.f s₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap L' A0)) :=
      (D.ι_str (idx s₂)).trans (spec_map_comp2_eq_one (algebraMap L' A0)
        (Subalgebra.inclusion (hA0 s₂)).toRingHom (algebraMap L' (D.A (idx s₂))) fun _ => Subtype.ext rfl).symm
    exact pullback_comp_str_eq_gen (𝒲.f s₁) (𝒲.f s₂) _ _ D.str _ h1 h2
  · have hsup : (D.A (idx s₁) ⊔ D.A (idx s₂) : Subalgebra L' F) ≤ G := sup_le (hG s₁) (hG s₂)
    have hL0 : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hG s₁)).toRingHom) =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hsup).toRingHom) ≫
          D.toSchemeGlueData.f (idx s₁) (idx s₂) :=
      (spec_map_comp2_eq_one (Subalgebra.inclusion (le_sup_left : D.A (idx s₁) ≤ D.A (idx s₁) ⊔ D.A (idx s₂))).toRingHom
        (Subalgebra.inclusion hsup).toRingHom (Subalgebra.inclusion (hG s₁)).toRingHom fun _ => Subtype.ext rfl).symm
    have hR0 : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hG s₂)).toRingHom) =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hsup).toRingHom) ≫
          D.toSchemeGlueData.t (idx s₁) (idx s₂) ≫ D.toSchemeGlueData.f (idx s₂) (idx s₁) :=
      (spec_map_comp3_eq_one (Subalgebra.inclusion (le_sup_left : D.A (idx s₂) ≤ D.A (idx s₂) ⊔ D.A (idx s₁))).toRingHom
        (Subalgebra.inclusion (le_of_eq (sup_comm (D.A (idx s₂)) (D.A (idx s₁))))).toRingHom
        (Subalgebra.inclusion hsup).toRingHom (Subalgebra.inclusion (hG s₂)).toRingHom fun _ => Subtype.ext rfl).symm
    have hL : j ≫ pullback.fst (𝒲.f s₁) (𝒲.f s₂) ≫ D.ι (idx s₁) =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hsup).toRingHom) ≫
          D.toSchemeGlueData.f (idx s₁) (idx s₂) ≫ D.ι (idx s₁) :=
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ D.ι (idx s₁)) (hj_fst.trans hL0)).trans (Category.assoc _ _ _)
    have hR : j ≫ pullback.snd (𝒲.f s₁) (𝒲.f s₂) ≫ D.ι (idx s₂) =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hsup).toRingHom) ≫
          D.toSchemeGlueData.t (idx s₁) (idx s₂) ≫ D.toSchemeGlueData.f (idx s₂) (idx s₁) ≫ D.ι (idx s₂) :=
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ D.ι (idx s₂)) (hj_snd.trans hR0)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
    exact hL.trans ((congrArg (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hsup).toRingHom) ≫ ·)
      (D.toSchemeGlueData.glue_condition (idx s₁) (idx s₂)).symm).trans hR.symm)

private lemma specOpenCover_glue_str {L' F : Type u} [Field L'] [Field F] [Algebra L' F]
    (D : SubringGlueData L' F) {A0 : Subalgebra L' F} {ι : Type u} (idx : ι → D.J)
    (hA0 : ∀ s : ι, A0 ≤ D.A (idx s)) (h : ι → A0)
    (hloc : ∀ s : ι,
      let _ : Algebra A0 (D.A (idx s)) := (Subalgebra.inclusion (hA0 s)).toAlgebra
      IsLocalization.Away (h s) (D.A (idx s)))
    (hcov : ∀ P : PrimeSpectrum A0, ∃ s : ι, h s ∉ P.asIdeal)
    (hcompat : ∀ s₁ s₂ : ι,
      let 𝒲 := specOpenCoverOfLocalizations (R := L') (F := F) (A := A0) (ι := ι)
        (fun s => D.A (idx s)) hA0 h hloc hcov
      pullback.fst (𝒲.f s₁) (𝒲.f s₂) ≫ D.ι (idx s₁) =
        pullback.snd (𝒲.f s₁) (𝒲.f s₂) ≫ D.ι (idx s₂)) :
    (specOpenCoverOfLocalizations (R := L') (F := F) (A := A0) (ι := ι)
        (fun s => D.A (idx s)) hA0 h hloc hcov).glueMorphisms
      (fun s => D.ι (idx s)) hcompat ≫ D.str =
      Spec.map (CommRingCat.ofHom (algebraMap L' A0)) := by
  let 𝒲 := specOpenCoverOfLocalizations (R := L') (F := F) (A := A0) (ι := ι)
    (fun s => D.A (idx s)) hA0 h hloc hcov
  refine 𝒲.hom_ext _ _ fun s => ?_
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ D.str) (𝒲.ι_glueMorphisms _ _ s)).trans <|
      (D.ι_str (idx s)).trans <|
        (spec_map_comp2_eq_one (algebraMap L' A0) (Subalgebra.inclusion (hA0 s)).toRingHom
          (algebraMap L' (D.A (idx s))) fun _ => Subtype.ext rfl).symm

private lemma p1InfCover_toGlueData_overlap {L' F : Type u} [Field L'] [Field F] [Algebra L' F]
    (D : SubringGlueData L' F) [IsSeparated D.str] (iR0 iInf : D.J)
    {A0 AInf C1 C2 G : Subalgebra L' F}
    (hAInf_C1 : AInf ≤ C1) (hA0_C1 : A0 ≤ C1) (hAInf_C2 : AInf ≤ C2)
    (hDInf_C2 : D.A iInf ≤ C2) (hA0_DR0 : A0 ≤ D.A iR0) (hDR0_G : D.A iR0 ≤ G)
    (hC1_C12 : C1 ≤ (G ⊔ C2 : Subalgebra L' F))
    (u d : AInf)
    (hlocC1 : let _ : Algebra AInf C1 := (Subalgebra.inclusion hAInf_C1).toAlgebra; IsLocalization.Away u C1)
    (hlocC2 : let _ : Algebra AInf C2 := (Subalgebra.inclusion hAInf_C2).toAlgebra; IsLocalization.Away d C2)
    (hcov : ∀ P : PrimeSpectrum AInf,
      ∃ b : ULift.{u} Bool, (match b with | ⟨false⟩ => u | ⟨true⟩ => d) ∉ P.asIdeal)
    (uC2 : C2)
    (hlocC12 : let _ : Algebra C2 (G ⊔ C2 : Subalgebra L' F) := (Subalgebra.inclusion le_sup_right).toAlgebra
      IsLocalization.Away uC2 (G ⊔ C2 : Subalgebra L' F))
    (gA1 : Spec (.of A0) ⟶ D.glued)
    (hgA1_str : gA1 ≫ D.str = Spec.map (CommRingCat.ofHom (algebraMap L' A0)))
    (hgA1_R0 : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA0_DR0).toRingHom) ≫ gA1 = D.ι iR0) :
    let 𝒱 := specOpenCoverOfLocalizations (R := L') (F := F) (A := AInf) (ι := ULift.{u} Bool)
      (fun b => match b with | ⟨false⟩ => C1 | ⟨true⟩ => C2)
      (fun b => match b with | ⟨false⟩ => hAInf_C1 | ⟨true⟩ => hAInf_C2)
      (fun b => match b with | ⟨false⟩ => u | ⟨true⟩ => d)
      (fun b => match b with | ⟨false⟩ => hlocC1 | ⟨true⟩ => hlocC2)
      hcov
    pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA0_C1).toRingHom) ≫ gA1) =
      pullback.snd (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hDInf_C2).toRingHom) ≫ D.ι iInf) := by
  intro 𝒱
  let C12 : Subalgebra L' F := G ⊔ C2
  let P := pullback (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩)
  let j : Spec (.of C12) ⟶ P :=
    pullback.lift
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hC1_C12).toRingHom))
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_right : C2 ≤ C12)).toRingHom))
      (spec_map_comp2_eq_comp2 (Subalgebra.inclusion hAInf_C1).toRingHom
        (Subalgebra.inclusion hC1_C12).toRingHom (Subalgebra.inclusion hAInf_C2).toRingHom
        (Subalgebra.inclusion (le_sup_right : C2 ≤ C12)).toRingHom fun _ => Subtype.ext rfl)
  have hj_fst : j ≫ pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hC1_C12).toRingHom) := pullback.lift_fst _ _ _
  have hj_snd : j ≫ pullback.snd (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_right : C2 ≤ C12)).toRingHom) := pullback.lift_snd _ _ _
  have _ : IsOpenImmersion (𝒱.f ⟨false⟩) := 𝒱.map_prop ⟨false⟩
  have _ : IsOpenImmersion (𝒱.f ⟨true⟩) := 𝒱.map_prop ⟨true⟩
  have _ : IsOpenImmersion j := by
    have _ : IsOpenImmersion (j ≫ pullback.snd (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩)) := by
      rw [hj_snd]
      let _ : Algebra C2 C12 := (Subalgebra.inclusion (le_sup_right : C2 ≤ C12)).toAlgebra
      have _ : IsLocalization.Away uC2 C12 := hlocC12
      exact IsOpenImmersion.of_isLocalization uC2
    exact IsOpenImmersion.of_comp _ (pullback.snd (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩))
  have _ : Nonempty (Spec (.of C12)) := ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum C12)⟩
  have _ : Nonempty P := ⟨j.base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum C12)⟩
  have _ : IrreducibleSpace P :=
    irreducibleSpace_of_isOpenEmbedding (pullback.snd (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫ 𝒱.f ⟨true⟩).isOpenEmbedding
  have _ : IsDominant j := isDominant_of_openImmersion_irreducible j
  have _ : IsReduced P := isReduced_of_isOpenImmersion (pullback.snd (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫ 𝒱.f ⟨true⟩)
  refine ext_of_isDominant_of_isSeparated D.str ?_ j ?_
  · have h1 : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA0_C1).toRingHom) ≫ gA1) ≫ D.str =
        𝒱.f ⟨false⟩ ≫ Spec.map (CommRingCat.ofHom (algebraMap L' AInf)) :=
      (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hgA1_str).trans <|
        spec_map_comp2_eq_comp2 (algebraMap L' A0) (Subalgebra.inclusion hA0_C1).toRingHom
          (algebraMap L' AInf) (Subalgebra.inclusion hAInf_C1).toRingHom fun _ => Subtype.ext rfl
    have h2 : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hDInf_C2).toRingHom) ≫ D.ι iInf) ≫ D.str =
        𝒱.f ⟨true⟩ ≫ Spec.map (CommRingCat.ofHom (algebraMap L' AInf)) :=
      (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (D.ι_str iInf)).trans <|
        spec_map_comp2_eq_comp2 (algebraMap L' (D.A iInf)) (Subalgebra.inclusion hDInf_C2).toRingHom
          (algebraMap L' AInf) (Subalgebra.inclusion hAInf_C2).toRingHom fun _ => Subtype.ext rfl
    exact pullback_comp_str_eq_gen (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) _ _ D.str _ h1 h2
  · have hsup_C12 : (D.A iR0 ⊔ D.A iInf : Subalgebra L' F) ≤ C12 :=
      sup_le (hDR0_G.trans le_sup_left) (hDInf_C2.trans le_sup_right)
    have hL0 : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hC1_C12).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA0_C1).toRingHom) =
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hsup_C12).toRingHom) ≫
          D.toSchemeGlueData.f iR0 iInf) ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA0_DR0).toRingHom) :=
      spec_map_comp2_eq_comp3 (Subalgebra.inclusion hA0_C1).toRingHom (Subalgebra.inclusion hC1_C12).toRingHom
        (Subalgebra.inclusion hA0_DR0).toRingHom
        (Subalgebra.inclusion (le_sup_left : D.A iR0 ≤ D.A iR0 ⊔ D.A iInf)).toRingHom
        (Subalgebra.inclusion hsup_C12).toRingHom fun _ => Subtype.ext rfl
    have hR0 : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_right : C2 ≤ C12)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hDInf_C2).toRingHom) =
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hsup_C12).toRingHom) ≫
          D.toSchemeGlueData.t iR0 iInf) ≫ D.toSchemeGlueData.f iInf iR0 :=
      spec_map_comp2_eq_comp3 (Subalgebra.inclusion hDInf_C2).toRingHom
        (Subalgebra.inclusion (le_sup_right : C2 ≤ C12)).toRingHom
        (Subalgebra.inclusion (le_sup_left : D.A iInf ≤ D.A iInf ⊔ D.A iR0)).toRingHom
        (Subalgebra.inclusion (le_of_eq (sup_comm (D.A iInf) (D.A iR0)))).toRingHom
        (Subalgebra.inclusion hsup_C12).toRingHom fun _ => Subtype.ext rfl
    have hL : j ≫ pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA0_C1).toRingHom) ≫ gA1) =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hsup_C12).toRingHom) ≫
          D.toSchemeGlueData.f iR0 iInf ≫ D.ι iR0 :=
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hj_fst).trans <|
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ gA1) hL0).trans <|
          (Category.assoc _ _ gA1).trans <| (congrArg (_ ≫ ·) hgA1_R0).trans (Category.assoc _ _ _)
    have hR : j ≫ pullback.snd (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hDInf_C2).toRingHom) ≫ D.ι iInf) =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hsup_C12).toRingHom) ≫
          D.toSchemeGlueData.t iR0 iInf ≫ D.toSchemeGlueData.f iInf iR0 ≫ D.ι iInf :=
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hj_snd).trans <|
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ D.ι iInf) hR0).trans
          ((Category.assoc _ _ _).trans (Category.assoc _ _ _))
    exact hL.trans ((congrArg (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hsup_C12).toRingHom) ≫ ·)
      (D.toSchemeGlueData.glue_condition iR0 iInf).symm).trans hR.symm)

private lemma subringGlueData_pullbackLocIso_gluedAut {R L' F : Type u}
    [CommRing R] [Field L'] [Field F] [Algebra R L'] [Algebra R F] [Algebra L' F] [IsScalarTower R L' F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L') (D0 : SubringGlueData R F)
    (τ : F ≃+* F) (π : D0.J ≃ D0.J)
    (h0 : ∀ (i : D0.J) (x : F), x ∈ D0.A (π i) ↔ τ x ∈ D0.A i)
    (hL : ∀ (i : D0.J) (x : F), x ∈ (D0.baseChangeLoc hlocL).A (π i) ↔ τ x ∈ (D0.baseChangeLoc hlocL).A i)
    (αR : R ≃+* R) (αL : L' ≃+* L') (hαL : ∀ c : L', τ (algebraMap L' F c) = algebraMap L' F (αL c))
    (hcommD : (D0.gluedAut τ π h0).hom ≫ D0.str = D0.str ≫ Spec.map (CommRingCat.ofHom αR.toRingHom))
    (hcommL : Spec.map (CommRingCat.ofHom (algebraMap R L')) ≫ Spec.map (CommRingCat.ofHom αR.toRingHom) =
      Spec.map (CommRingCat.ofHom αL.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R L'))) :
    pullback.map D0.str (Spec.map (CommRingCat.ofHom (algebraMap R L')))
        D0.str (Spec.map (CommRingCat.ofHom (algebraMap R L')))
        (D0.gluedAut τ π h0).hom (Spec.map (CommRingCat.ofHom αL.toRingHom))
        (Spec.map (CommRingCat.ofHom αR.toRingHom)) hcommD.symm hcommL ≫ (D0.pullbackLocIso hlocL).hom =
      (D0.pullbackLocIso hlocL).hom ≫ ((D0.baseChangeLoc hlocL).gluedAut τ π hL).hom := by
  let DL := D0.baseChangeLoc hlocL
  let pbIso := D0.pullbackLocIso hlocL
  let autDL := DL.gluedAut τ π hL
  have hinv : pbIso.inv ≫
      pullback.map D0.str (Spec.map (CommRingCat.ofHom (algebraMap R L')))
        D0.str (Spec.map (CommRingCat.ofHom (algebraMap R L')))
        (D0.gluedAut τ π h0).hom (Spec.map (CommRingCat.ofHom αL.toRingHom))
        (Spec.map (CommRingCat.ofHom αR.toRingHom)) hcommD.symm hcommL =
      autDL.hom ≫ pbIso.inv := by
    refine DL.glued_hom_ext fun i => ?_
    apply pullback.hom_ext
    · have hL1 : (DL.ι i ≫ pbIso.inv ≫
          pullback.map D0.str _ D0.str _ (D0.gluedAut τ π h0).hom
            (Spec.map (CommRingCat.ofHom αL.toRingHom)) (Spec.map (CommRingCat.ofHom αR.toRingHom))
            hcommD.symm hcommL) ≫ pullback.fst _ _ =
          (Spec.map (CommRingCat.ofHom (subalgebraBaseChangeLocIncl (L := L') (D0.A i))) ≫
            Spec.map (CommRingCat.ofHom (subalgAutHom τ fun x hx => (h0 i x).mp hx))) ≫ D0.ι (π i) := by
        rw [Category.assoc, Category.assoc, pullback.map_fst, ← Category.assoc (DL.ι i),
          D0.ι_pullbackLocIso_inv hlocL i, ← Category.assoc, pullback.lift_fst,
          Category.assoc, D0.ι_gluedAut_hom τ π h0 i, ← Category.assoc]; rfl
      have hR1 : (DL.ι i ≫ autDL.hom ≫ pbIso.inv) ≫ pullback.fst _ _ =
          (Spec.map (CommRingCat.ofHom (subalgAutHom τ fun x hx => (hL i x).mp hx)) ≫
            Spec.map (CommRingCat.ofHom (subalgebraBaseChangeLocIncl (L := L') (D0.A (π i))))) ≫ D0.ι (π i) := by
        rw [← Category.assoc (DL.ι i), DL.ι_gluedAut_hom τ π hL i, Category.assoc (Spec.map _),
          D0.ι_pullbackLocIso_inv hlocL (π i), Category.assoc, pullback.lift_fst, ← Category.assoc]; rfl
      exact hL1.trans ((congrArg (· ≫ D0.ι (π i))
        (spec_map_comp2_eq_comp2
          (subalgAutHom τ fun x hx => (h0 i x).mp hx)
          (subalgebraBaseChangeLocIncl (L := L') (D0.A i))
          (subalgebraBaseChangeLocIncl (L := L') (D0.A (π i)))
          (subalgAutHom τ fun x hx => (hL i x).mp hx)
          fun _ => Subtype.ext rfl)).trans hR1.symm)
    · have hL2 : (DL.ι i ≫ pbIso.inv ≫
          pullback.map D0.str _ D0.str _ (D0.gluedAut τ π h0).hom
            (Spec.map (CommRingCat.ofHom αL.toRingHom)) (Spec.map (CommRingCat.ofHom αR.toRingHom))
            hcommD.symm hcommL) ≫ pullback.snd _ _ =
          Spec.map (CommRingCat.ofHom (algebraMap L' (DL.A i))) ≫
            Spec.map (CommRingCat.ofHom αL.toRingHom) := by
        rw [Category.assoc, Category.assoc, pullback.map_snd, ← Category.assoc (DL.ι i),
          D0.ι_pullbackLocIso_inv hlocL i, ← Category.assoc, pullback.lift_snd]
      have hR2 : (DL.ι i ≫ autDL.hom ≫ pbIso.inv) ≫ pullback.snd _ _ =
          Spec.map (CommRingCat.ofHom (subalgAutHom τ fun x hx => (hL i x).mp hx)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap L' (DL.A (π i)))) := by
        rw [← Category.assoc (DL.ι i), DL.ι_gluedAut_hom τ π hL i, Category.assoc (Spec.map _),
          D0.ι_pullbackLocIso_inv hlocL (π i), Category.assoc, pullback.lift_snd]; rfl
      exact hL2.trans ((spec_map_comp2_eq_comp2 _ _ _ _ fun c => Subtype.ext (hαL c).symm).trans hR2.symm)
  rw [← cancel_epi pbIso.inv, ← Category.assoc, hinv, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

private lemma subringGlueData_gluedAut_comm {L' F : Type u} [Field L'] [Field F] [Algebra L' F]
    (DL P1 : SubringGlueData L' F) [IrreducibleSpace DL.glued] [IsSeparated P1.str]
    (φ : DL.glued ⟶ P1.glued) (hφ_over : φ ≫ P1.str = DL.str)
    (τ : F ≃+* F) (α : L' ≃+* L') (hα : ∀ c : L', τ (algebraMap L' F c) = algebraMap L' F (α c))
    (π : DL.J ≃ DL.J)
    (hDL : ∀ (i : DL.J) (x : F), x ∈ DL.A (π i) ↔ τ x ∈ DL.A i)
    (hP1 : ∀ (b : P1.J) (x : F), x ∈ P1.A ((Equiv.refl _) b) ↔ τ x ∈ P1.A b)
    (i0 : DL.J) (b0 : P1.J) (hinc1 : P1.A b0 ≤ DL.A i0) (hinc2 : P1.A b0 ≤ DL.A (π i0))
    (hφ1 : DL.ι i0 ≫ φ = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hinc1).toRingHom) ≫ P1.ι b0)
    (hφ2 : DL.ι (π i0) ≫ φ = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hinc2).toRingHom) ≫ P1.ι b0) :
    (DL.gluedAut τ π hDL).hom ≫ φ = φ ≫ (P1.gluedAut τ (Equiv.refl _) hP1).hom := by
  have _ : IsReduced DL.glued := subringGlueData_isReduced DL
  have _ : IsDominant (DL.ι i0) := subringGlueData_ι_isDominant DL i0
  refine ext_of_isDominant_of_isSeparated P1.str ?_ (DL.ι i0) ?_
  · rw [Category.assoc, Category.assoc, hφ_over, DL.gluedAut_str _ _ _ α hα,
      P1.gluedAut_str _ _ _ α hα, ← Category.assoc, hφ_over]
  · have hL : DL.ι i0 ≫ (DL.gluedAut τ π hDL).hom ≫ φ =
        (Spec.map (CommRingCat.ofHom (subalgAutHom τ fun x hx => (hDL i0 x).mp hx)) ≫
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hinc2).toRingHom)) ≫ P1.ι b0 :=
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ φ) (DL.ι_gluedAut_hom τ π hDL i0)).trans <|
          (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hφ2).trans (Category.assoc _ _ _).symm
    have hR : DL.ι i0 ≫ φ ≫ (P1.gluedAut τ (Equiv.refl _) hP1).hom =
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hinc1).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (subalgAutHom τ fun x hx => (hP1 b0 x).mp hx))) ≫ P1.ι b0 :=
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) hφ1).trans <|
          (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) (P1.ι_gluedAut_hom τ (Equiv.refl _) hP1 b0)).trans (Category.assoc _ _ _).symm
    exact hL.trans ((congrArg (· ≫ P1.ι b0)
      (spec_map_comp2_eq_comp2
        (Subalgebra.inclusion hinc2).toRingHom
        (subalgAutHom τ fun x hx => (hDL i0 x).mp hx)
        (subalgAutHom τ fun x hx => (hP1 b0 x).mp hx)
        (Subalgebra.inclusion hinc1).toRingHom
        fun _ => Subtype.ext rfl)).trans hR.symm)

/-! ### Backward Morphism `ℙ¹_L ⟶ ℳ_L` -/

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
def p1A1CoverElem (s : ProperCluster L f) : p1A1Ring L :=
  ∏ r ∈ (polyRootSetIn L f) \ singChildRoots f s,
    (⟨ratX L, Algebra.subset_adjoin (Set.mem_singleton _)⟩ - algebraMap L (p1A1Ring L) r)

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma p1A1Cover_cov (hR2 : 2 ≤ (polyRootSetIn L f).card) (P : PrimeSpectrum (p1A1Ring L)) :
    ∃ s : ProperCluster L f, p1A1CoverElem (L := L) f s ∉ P.asIdeal := by
  by_cases hex : ∃ r₀ ∈ polyRootSetIn L f,
      (⟨ratX L, Algebra.subset_adjoin (Set.mem_singleton _)⟩ - algebraMap L (p1A1Ring L) r₀ : p1A1Ring L) ∈
        P.asIdeal
  · obtain ⟨r₀, hr₀, hr₀P⟩ := hex
    have hneR : ({r₀} : Finset L) ≠ polyRootSetIn L f := fun h => by
      have := congrArg Finset.card h; rw [Finset.card_singleton] at this; omega
    have hcl : IsCluster (polyRootSetIn L f) {r₀} := isCluster_singleton hr₀
    let s₀ : ProperCluster L f :=
      ⟨clusterParent (polyRootSetIn L f) {r₀},
        (isChildCluster_clusterParent hcl hneR).1,
        clusterParent_card_ge_two hcl hneR⟩
    refine ⟨s₀, fun hmem => ?_⟩
    obtain ⟨r, hr, hrP⟩ := (P.isPrime.prod_mem_iff).mp hmem
    have hr_ne : r ≠ r₀ := fun h =>
      (Finset.mem_sdiff.mp hr).2 ((mem_singChildRoots_iff f s₀).mpr (h ▸ isChildCluster_clusterParent hcl hneR))
    have hdiff : algebraMap L (p1A1Ring L) (r₀ - r) ∈ P.asIdeal := by
      have hsub := sub_mem hrP hr₀P
      rwa [sub_sub_sub_algebraMap _ r r₀] at hsub
    exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hdiff
      ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hr_ne.symm)).map (algebraMap L (p1A1Ring L))))
  · push Not at hex
    refine ⟨rootProper f hR2, fun hmem => ?_⟩
    obtain ⟨r, hr, hrP⟩ := (P.isPrime.prod_mem_iff).mp hmem
    exact hex r (Finset.mem_sdiff.mp hr).1 hrP

def p1A1Cover (hR2 : 2 ≤ (polyRootSetIn L f).card) : (Spec (.of (p1A1Ring L))).OpenCover :=
  specOpenCoverOfLocalizations (R := L) (F := RatFunc L) (A := p1A1Ring L) (ι := ProperCluster L f)
    (fun s => chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s))) (fun s => p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s)
    (p1A1CoverElem (L := L) f) (fun s => chartRingL_sm_isLoc_p1A1Ring ϖ hϖ f hR2 s) (p1A1Cover_cov (L := L) f hR2)

lemma p1A1Cover_overlap (hR2 : 2 ≤ (polyRootSetIn L f).card) (s₁ s₂ : ProperCluster L f) :
    pullback.fst ((p1A1Cover ϖ hϖ f hR2).f s₁) ((p1A1Cover ϖ hϖ f hR2).f s₂) ≫
        (clusterModelGenGlueData ϖ hϖ f hR2).ι (Sum.inr (Sum.inl s₁)) =
      pullback.snd ((p1A1Cover ϖ hϖ f hR2).f s₁) ((p1A1Cover ϖ hϖ f hR2).f s₂) ≫
        (clusterModelGenGlueData ϖ hϖ f hR2).ι (Sum.inr (Sum.inl s₂)) := by
  dsimp only [p1A1Cover]
  exact specOpenCover_toGlueData_overlap (clusterModelGenGlueData ϖ hϖ f hR2)
    (fun s : ProperCluster L f => Sum.inr (Sum.inl s)) (fun s => p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s)
    (p1A1CoverElem (L := L) f) (fun s => chartRingL_sm_isLoc_p1A1Ring ϖ hϖ f hR2 s)
    (p1A1Cover_cov (L := L) f hR2) (ringGenL (L := L) f)
    (fun s => chartRingL_le_ringGenL ϖ hϖ f hR2 (Sum.inr (Sum.inl s)))
    (fun s => ⟨(genLocElem ϖ hϖ f hR2 (Sum.inr (Sum.inl s)) : RatFunc L),
      mem_chartRingL_of_mem_chartRing ϖ hϖ f (genLocElem ϖ hϖ f hR2 (Sum.inr (Sum.inl s))).2⟩)
    (fun s => ringGenL_isLoc_chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s))) s₁ s₂

def p1A1ToClusterModelGen (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    Spec (.of (p1A1Ring L)) ⟶ (clusterModelGenGlueData ϖ hϖ f hR2).glued :=
  Scheme.Cover.glueMorphisms (p1A1Cover ϖ hϖ f hR2)
    (fun s => (clusterModelGenGlueData ϖ hϖ f hR2).ι (Sum.inr (Sum.inl s)))
    (fun s₁ s₂ => p1A1Cover_overlap ϖ hϖ f hR2 s₁ s₂)

lemma p1A1ToClusterModelGen_sm (hR2 : 2 ≤ (polyRootSetIn L f).card) (s : ProperCluster L f) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s)).toRingHom) ≫
        p1A1ToClusterModelGen ϖ hϖ f hR2 = (clusterModelGenGlueData ϖ hϖ f hR2).ι (Sum.inr (Sum.inl s)) := by
  dsimp only [p1A1ToClusterModelGen]; exact Scheme.Cover.ι_glueMorphisms (p1A1Cover ϖ hϖ f hR2) _ _ s

lemma p1A1ToClusterModelGen_str (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    p1A1ToClusterModelGen ϖ hϖ f hR2 ≫ (clusterModelGenGlueData ϖ hϖ f hR2).str =
      Spec.map (CommRingCat.ofHom (algebraMap L (p1A1Ring L))) := by
  dsimp only [p1A1ToClusterModelGen, p1A1Cover]
  exact specOpenCover_glue_str (clusterModelGenGlueData ϖ hϖ f hR2)
    (fun s : ProperCluster L f => Sum.inr (Sum.inl s)) (fun s => p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s)
    (p1A1CoverElem (L := L) f) (fun s => chartRingL_sm_isLoc_p1A1Ring ϖ hϖ f hR2 s)
    (p1A1Cover_cov (L := L) f hR2) _

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
def p1InfU : p1InfRing L := ⟨(ratX L)⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
def p1InfD (hR2 : 2 ≤ (polyRootSetIn L f).card) : p1InfRing L :=
  (1 - algebraMap L (p1InfRing L) (finsetCenter (rootProper f hR2).1) * p1InfU (L := L)) *
    ∏ r ∈ polyRootSetIn L f, (1 - algebraMap L (p1InfRing L) r * p1InfU (L := L))

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
private lemma p1InfD_val (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (p1InfD (L := L) f hR2 : RatFunc L) =
      (1 - ratC (finsetCenter (rootProper f hR2).1) * (ratX L)⁻¹) *
        ∏ r ∈ polyRootSetIn L f, (1 - ratC r * (ratX L)⁻¹) := by
  dsimp only [p1InfD, p1InfU]
  rw [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_one, Subalgebra.coe_mul,
    Subalgebra.coe_algebraMap, p1InfRing_finsetProd_coe]; rfl

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
private lemma p1InfD_ne (hR2 : 2 ≤ (polyRootSetIn L f).card) : (p1InfD (L := L) f hR2 : RatFunc L) ≠ 0 := by
  rw [p1InfD_val]
  exact mul_ne_zero (one_sub_ratC_mul_inv_ne_zero (L := L) _)
    (Finset.prod_ne_zero_iff.mpr fun r _ => one_sub_ratC_mul_inv_ne_zero (L := L) r)

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
def p1InfC1 : Subalgebra L (RatFunc L) := p1InfRing L ⊔ p1A1Ring L

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
def p1InfC2 (hR2 : 2 ≤ (polyRootSetIn L f).card) : Subalgebra L (RatFunc L) :=
  Algebra.adjoin L {(ratX L)⁻¹, (p1InfD (L := L) f hR2 : RatFunc L)⁻¹}

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma p1InfRing_le_C1 : p1InfRing L ≤ p1InfC1 (L := L) := le_sup_left

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma p1A1Ring_le_C1 : p1A1Ring L ≤ p1InfC1 (L := L) := le_sup_right

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma p1InfRing_le_C2 (hR2 : 2 ≤ (polyRootSetIn L f).card) : p1InfRing L ≤ p1InfC2 (L := L) f hR2 :=
  Algebra.adjoin_le fun _ hy => by rw [Set.mem_singleton_iff.mp hy]; exact Algebra.subset_adjoin (Set.mem_insert _ _)

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma p1InfC1_isLoc :
    let _ : Algebra (p1InfRing L) (p1InfC1 (L := L)) := (Subalgebra.inclusion (p1InfRing_le_C1 (L := L))).toAlgebra
    IsLocalization.Away (p1InfU (L := L)) (p1InfC1 (L := L)) :=
  isLocalization_away_of_adjoin_inv (p1InfRing_le_C1 (L := L)) (p1InfU (L := L)) (inv_ne_zero (ratX_ne_zero L))
    (by rw [show (p1InfU (L := L) : RatFunc L)⁻¹ = ratX L from inv_inv _]
        exact (le_sup_right : p1A1Ring L ≤ p1InfC1 (L := L)) (Algebra.subset_adjoin (Set.mem_singleton _)))
    (sup_le (fun x hx => (Algebra.adjoin (p1InfRing L) {(p1InfU (L := L) : RatFunc L)⁻¹}).algebraMap_mem ⟨x, hx⟩)
      (Algebra.adjoin_le fun _ hy => by
        rw [Set.mem_singleton_iff.mp hy, ← inv_inv (ratX L)]
        exact Algebra.subset_adjoin (R := p1InfRing L) (Set.mem_singleton _)))

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma p1InfC2_isLoc (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let _ : Algebra (p1InfRing L) (p1InfC2 (L := L) f hR2) :=
      (Subalgebra.inclusion (p1InfRing_le_C2 (L := L) f hR2)).toAlgebra
    IsLocalization.Away (p1InfD (L := L) f hR2) (p1InfC2 (L := L) f hR2) :=
  isLocalization_away_of_adjoin_inv (p1InfRing_le_C2 (L := L) f hR2) (p1InfD (L := L) f hR2)
    (p1InfD_ne (L := L) f hR2) (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (Algebra.adjoin_le fun _ hy => by
      rcases hy with rfl | rfl
      · exact (Algebra.adjoin (p1InfRing L) {(p1InfD (L := L) f hR2 : RatFunc L)⁻¹}).algebraMap_mem
          (p1InfU (L := L))
      · exact Algebra.subset_adjoin (R := p1InfRing L) (Set.mem_singleton _))

lemma chartRingL_inf_le_C2 (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩) ≤ p1InfC2 (L := L) f hR2 := by
  let R0 := rootProper f hR2
  let rR := finsetCenter R0.1
  let dR := clusterDepth ϖ hϖ f R0
  let C2 := p1InfC2 (L := L) f hR2
  have hprod_ne : (∏ r ∈ polyRootSetIn L f, (1 - ratC r * (ratX L)⁻¹)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => one_sub_ratC_mul_inv_ne_zero (L := L) r
  have h1_rR_inv : (1 - ratC rR * (ratX L)⁻¹)⁻¹ ∈ C2 := by
    have hEq : (1 - ratC rR * (ratX L)⁻¹)⁻¹ =
        (∏ r ∈ polyRootSetIn L f, (1 - ratC r * (ratX L)⁻¹)) * (p1InfD (L := L) f hR2 : RatFunc L)⁻¹ := by
      rw [p1InfD_val]; exact field_inv_eq_mul_mul_inv hprod_ne
    rw [hEq]
    exact mul_mem (prod_mem fun r _ => sub_mem (one_mem C2)
        (mul_mem (C2.algebraMap_mem r) (Algebra.subset_adjoin (Set.mem_insert _ _))))
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hprod_inv : (∏ r ∈ polyRootSetIn L f, (1 - ratC r * (ratX L)⁻¹))⁻¹ ∈ C2 := by
    have hEq : (∏ r ∈ polyRootSetIn L f, (1 - ratC r * (ratX L)⁻¹))⁻¹ =
        (1 - ratC rR * (ratX L)⁻¹) * (p1InfD (L := L) f hR2 : RatFunc L)⁻¹ := by
      rw [p1InfD_val]; exact field_inv_eq_mul_mul_inv' (one_sub_ratC_mul_inv_ne_zero (L := L) rR)
    rw [hEq]
    exact mul_mem (sub_mem (one_mem C2) (mul_mem (C2.algebraMap_mem rR) (Algebra.subset_adjoin (Set.mem_insert _ _))))
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  refine Algebra.adjoin_le fun x hx => Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · intro _ hy
    rcases hy with rfl | rfl
    · have hEq : zInfCoord ϖ hϖ f hR2 = ratC ((ϖ : L) ^ dR) * (ratX L)⁻¹ * (1 - ratC rR * (ratX L)⁻¹)⁻¹ := by
        dsimp only [zInfCoord, xCoord, rR, dR, R0]; rw [inv_div]
        field_simp [ratX_sub_ratC_ne_zero _, one_sub_ratC_mul_inv_ne_zero (L := L) _, ratX_ne_zero L]
      rw [hEq]
      exact mul_mem (mul_mem (C2.algebraMap_mem _) (Algebra.subset_adjoin (Set.mem_insert _ _))) h1_rR_inv
    · have hEq : (denomInf ϖ hϖ f hR2)⁻¹ =
          (1 - ratC rR * (ratX L)⁻¹) ^ (polyRootSetIn L f).card *
            (∏ r ∈ polyRootSetIn L f, (1 - ratC r * (ratX L)⁻¹))⁻¹ := by
        dsimp only [denomInf, rR, R0]
        rw [Finset.prod_congr rfl (fun r _ => one_sub_rootOffset_mul_zInf ϖ hϖ f hR2 r),
          Finset.prod_div_distrib, Finset.prod_const, inv_div]
        have h1 : ∀ r : L, ratX L - ratC r = ratX L * (1 - ratC r * (ratX L)⁻¹) := fun r => by
          field_simp [ratX_ne_zero L]
        rw [h1 _, mul_pow, Finset.prod_congr rfl (fun r _ => h1 r), Finset.prod_mul_distrib, Finset.prod_const]
        field_simp [pow_ne_zero _ (ratX_ne_zero L), hprod_ne]
      rw [hEq]
      exact mul_mem (pow_mem (sub_mem (one_mem C2)
        (mul_mem (C2.algebraMap_mem rR) (Algebra.subset_adjoin (Set.mem_insert _ _)))) _) hprod_inv
  · intro c; exact C2.algebraMap_mem (c : L)
  · intro _ _ _ _ h1 h2; exact add_mem h1 h2
  · intro _ _ _ _ h1 h2; exact mul_mem h1 h2

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
private lemma p1InfC12_isLoc (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let C2 := p1InfC2 (L := L) f hR2
    let uC2 : C2 := ⟨(ratX L)⁻¹, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    let _ : Algebra C2 (ringGenL (L := L) f ⊔ C2 : Subalgebra L (RatFunc L)) :=
      (Subalgebra.inclusion le_sup_right).toAlgebra
    IsLocalization.Away uC2 (ringGenL (L := L) f ⊔ C2 : Subalgebra L (RatFunc L)) := by
  intro C2 uC2 _
  let rR := finsetCenter (rootProper f hR2).1
  refine isLocalization_away_of_adjoin_inv le_sup_right uC2 (inv_ne_zero (ratX_ne_zero L))
    (by rw [show (uC2 : RatFunc L)⁻¹ = ratX L from inv_inv _]
        exact (le_sup_left : ringGenL (L := L) f ≤ ringGenL (L := L) f ⊔ C2)
          (Algebra.subset_adjoin (Set.mem_insert _ _))) ?_
  refine sup_le (Algebra.adjoin_le fun _ hy => ?_)
    (fun x hx => (Algebra.adjoin C2 {(uC2 : RatFunc L)⁻¹}).algebraMap_mem ⟨x, hx⟩)
  rcases hy with rfl | rfl
  · rw [show ratX L = (uC2 : RatFunc L)⁻¹ from (inv_inv _).symm]
    exact Algebra.subset_adjoin (R := C2) (Set.mem_singleton _)
  · have hEq : (denomGen (L := L) f)⁻¹ = ((ratX L)⁻¹) ^ (polyRootSetIn L f).card *
        ((1 - ratC rR * (ratX L)⁻¹) * (p1InfD (L := L) f hR2 : RatFunc L)⁻¹) := by
      have h1 : denomGen (L := L) f = (ratX L) ^ (polyRootSetIn L f).card *
          ∏ r ∈ polyRootSetIn L f, (1 - ratC r * (ratX L)⁻¹) := by
        dsimp only [denomGen]
        rw [Finset.prod_congr rfl (fun r _ => show ratX L - ratC r = ratX L * (1 - ratC r * (ratX L)⁻¹) by
          field_simp [ratX_ne_zero L]), Finset.prod_mul_distrib, Finset.prod_const]
      rw [h1, mul_inv, inv_pow, p1InfD_val]
      exact congrArg ((ratX L ^ (polyRootSetIn L f).card)⁻¹ * ·)
        (field_inv_eq_mul_mul_inv' (one_sub_ratC_mul_inv_ne_zero (L := L) rR))
    rw [hEq]
    exact mul_mem
      (pow_mem ((Algebra.adjoin C2 {(uC2 : RatFunc L)⁻¹}).algebraMap_mem uC2) _)
      ((Algebra.adjoin C2 {(uC2 : RatFunc L)⁻¹}).algebraMap_mem
        ⟨_, mul_mem (sub_mem (one_mem C2)
          (mul_mem (C2.algebraMap_mem rR) (Algebra.subset_adjoin (Set.mem_insert _ _))))
          (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩)

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma p1InfCover_cov (hR2 : 2 ≤ (polyRootSetIn L f).card) (P : PrimeSpectrum (p1InfRing L)) :
    ∃ b : ULift.{u} Bool,
      (match b with | ⟨false⟩ => p1InfU (L := L) | ⟨true⟩ => p1InfD (L := L) f hR2) ∉ P.asIdeal := by
  by_cases huP : p1InfU (L := L) ∈ P.asIdeal
  · refine ⟨⟨true⟩, fun hdP => ?_⟩
    have hnot1 : ∀ r : L, (1 - algebraMap L (p1InfRing L) r * p1InfU (L := L) : p1InfRing L) ∉ P.asIdeal :=
      fun r hr => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr <| by
        have h1 := add_mem hr (Ideal.mul_mem_left _ (algebraMap L (p1InfRing L) r) huP)
        rwa [sub_add_cancel 1 _] at h1)
    dsimp only [p1InfD] at hdP
    rcases P.isPrime.mem_or_mem hdP with h1 | h2
    · exact hnot1 (finsetCenter (rootProper f hR2).1) h1
    · obtain ⟨r, _, hrP⟩ := (P.isPrime.prod_mem_iff).mp h2
      exact hnot1 r hrP
  · exact ⟨⟨false⟩, huP⟩

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
def p1InfCover (hR2 : 2 ≤ (polyRootSetIn L f).card) : (Spec (.of (p1InfRing L))).OpenCover :=
  specOpenCoverOfLocalizations (R := L) (F := RatFunc L) (A := p1InfRing L) (ι := ULift.{u} Bool)
    (fun b => match b with | ⟨false⟩ => p1InfC1 (L := L) | ⟨true⟩ => p1InfC2 (L := L) f hR2)
    (fun b => match b with | ⟨false⟩ => p1InfRing_le_C1 (L := L) | ⟨true⟩ => p1InfRing_le_C2 (L := L) f hR2)
    (fun b => match b with | ⟨false⟩ => p1InfU (L := L) | ⟨true⟩ => p1InfD (L := L) f hR2)
    (fun b => match b with | ⟨false⟩ => p1InfC1_isLoc (L := L) | ⟨true⟩ => p1InfC2_isLoc (L := L) f hR2)
    (p1InfCover_cov (L := L) f hR2)

def p1InfMap (hR2 : 2 ≤ (polyRootSetIn L f).card) (b : ULift.{u} Bool) :
    (p1InfCover (L := L) f hR2).X b ⟶ (clusterModelGenGlueData ϖ hϖ f hR2).glued :=
  match b with
  | ⟨false⟩ => Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (p1A1Ring_le_C1 (L := L))).toRingHom) ≫
      p1A1ToClusterModelGen ϖ hϖ f hR2
  | ⟨true⟩ => Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (chartRingL_inf_le_C2 ϖ hϖ f hR2)).toRingHom) ≫
      (clusterModelGenGlueData ϖ hϖ f hR2).ι (Sum.inl ⟨()⟩)

lemma p1Inf_overlap (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    pullback.fst ((p1InfCover (L := L) f hR2).f ⟨false⟩) ((p1InfCover (L := L) f hR2).f ⟨true⟩) ≫
        p1InfMap ϖ hϖ f hR2 ⟨false⟩ =
      pullback.snd ((p1InfCover (L := L) f hR2).f ⟨false⟩) ((p1InfCover (L := L) f hR2).f ⟨true⟩) ≫
        p1InfMap ϖ hϖ f hR2 ⟨true⟩ := by
  dsimp only [p1InfCover, p1InfMap]
  exact p1InfCover_toGlueData_overlap (clusterModelGenGlueData ϖ hϖ f hR2)
    (Sum.inr (Sum.inl (rootProper f hR2))) (Sum.inl ⟨()⟩) (p1InfRing_le_C1 (L := L)) (p1A1Ring_le_C1 (L := L))
    (p1InfRing_le_C2 (L := L) f hR2) (chartRingL_inf_le_C2 ϖ hϖ f hR2)
    (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 (rootProper f hR2))
    (chartRingL_le_ringGenL ϖ hϖ f hR2 (Sum.inr (Sum.inl (rootProper f hR2))))
    (sup_le ((p1InfRing_le_C2 (L := L) f hR2).trans le_sup_right)
      ((p1A1Ring_le_ringGenL (L := L) f).trans le_sup_left))
    (p1InfU (L := L)) (p1InfD (L := L) f hR2) (p1InfC1_isLoc (L := L)) (p1InfC2_isLoc (L := L) f hR2)
    (p1InfCover_cov (L := L) f hR2) ⟨(ratX L)⁻¹, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    (p1InfC12_isLoc (L := L) f hR2) (p1A1ToClusterModelGen ϖ hϖ f hR2) (p1A1ToClusterModelGen_str ϖ hϖ f hR2)
    (p1A1ToClusterModelGen_sm ϖ hϖ f hR2 (rootProper f hR2))

def p1InfToClusterModelGen (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    Spec (.of (p1InfRing L)) ⟶ (clusterModelGenGlueData ϖ hϖ f hR2).glued :=
  Scheme.Cover.glueMorphisms (p1InfCover (L := L) f hR2) (fun b => p1InfMap ϖ hϖ f hR2 b) (by
    intro b₁ b₂; rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩
    · have _ : IsOpenImmersion ((p1InfCover (L := L) f hR2).f ⟨false⟩) :=
        (p1InfCover (L := L) f hR2).map_prop ⟨false⟩
      exact congrArg (· ≫ p1InfMap ϖ hϖ f hR2 ⟨false⟩)
        ((cancel_mono ((p1InfCover (L := L) f hR2).f ⟨false⟩)).mp pullback.condition)
    · exact p1Inf_overlap ϖ hϖ f hR2
    · exact (cancel_epi (pullbackSymmetry ((p1InfCover (L := L) f hR2).f ⟨false⟩)
          ((p1InfCover (L := L) f hR2).f ⟨true⟩)).hom).mp <|
        (pullbackSymmetry_hom_comp_fst_assoc _ _ _).trans <|
          (p1Inf_overlap ϖ hϖ f hR2).symm.trans (pullbackSymmetry_hom_comp_snd_assoc _ _ _).symm
    · have _ : IsOpenImmersion ((p1InfCover (L := L) f hR2).f ⟨true⟩) :=
        (p1InfCover (L := L) f hR2).map_prop ⟨true⟩
      exact congrArg (· ≫ p1InfMap ϖ hϖ f hR2 ⟨true⟩)
        ((cancel_mono ((p1InfCover (L := L) f hR2).f ⟨true⟩)).mp pullback.condition))

lemma p1InfToClusterModelGen_false (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (p1GlueData L).toSchemeGlueData.f ⟨true⟩ ⟨false⟩ ≫ p1InfToClusterModelGen ϖ hϖ f hR2 =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (p1A1Ring_le_C1 (L := L))).toRingHom) ≫
        p1A1ToClusterModelGen ϖ hϖ f hR2 := by
  dsimp only [p1InfToClusterModelGen]; exact Scheme.Cover.ι_glueMorphisms (p1InfCover (L := L) f hR2) _ _ ⟨false⟩

lemma p1ToClusterModelGenHom_compat (hR2 : 2 ≤ (polyRootSetIn L f).card) (b₁ b₂ : ULift.{u} Bool) :
    let P1 := p1GlueData L
    let g : ∀ b : ULift.{u} Bool, Spec (.of (P1.A b)) ⟶ (clusterModelGenGlueData ϖ hϖ f hR2).glued :=
      fun b => match b with | ⟨false⟩ => p1A1ToClusterModelGen ϖ hϖ f hR2 | ⟨true⟩ => p1InfToClusterModelGen ϖ hϖ f hR2
    P1.toSchemeGlueData.f b₁ b₂ ≫ g b₁ = (P1.toSchemeGlueData.t b₁ b₂ ≫ P1.toSchemeGlueData.f b₂ b₁) ≫ g b₂ := by
  intro P1 g
  have htf : P1.toSchemeGlueData.f ⟨true⟩ ⟨false⟩ ≫ p1InfToClusterModelGen ϖ hϖ f hR2 =
      (P1.toSchemeGlueData.t ⟨true⟩ ⟨false⟩ ≫ P1.toSchemeGlueData.f ⟨false⟩ ⟨true⟩) ≫
        p1A1ToClusterModelGen ϖ hϖ f hR2 :=
    (p1InfToClusterModelGen_false ϖ hϖ f hR2).trans <|
      congrArg (· ≫ p1A1ToClusterModelGen ϖ hϖ f hR2) (spec_map_comp2_eq_one
        (Subalgebra.inclusion (le_sup_left : p1A1Ring L ≤ p1A1Ring L ⊔ p1InfRing L)).toRingHom
        (Subalgebra.inclusion (le_of_eq (sup_comm (p1A1Ring L) (p1InfRing L)))).toRingHom
        (Subalgebra.inclusion (p1A1Ring_le_C1 (L := L))).toRingHom fun _ => Subtype.ext rfl).symm
  rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩
  · exact ((congrArg (· ≫ p1A1ToClusterModelGen ϖ hϖ f hR2)
      ((congrArg (· ≫ P1.toSchemeGlueData.f ⟨false⟩ ⟨false⟩) (P1.toSchemeGlueData.t_id ⟨false⟩)).trans
        (Category.id_comp _)))).symm
  · exact glue_compat_symm_gen (P1.toSchemeGlueData.t ⟨false⟩ ⟨true⟩) (P1.toSchemeGlueData.t ⟨true⟩ ⟨false⟩)
      (P1.toSchemeGlueData.f ⟨false⟩ ⟨true⟩) (P1.toSchemeGlueData.f ⟨true⟩ ⟨false⟩)
      (p1A1ToClusterModelGen ϖ hϖ f hR2) (p1InfToClusterModelGen ϖ hϖ f hR2)
      (P1.toSchemeGlueData.t_inv ⟨false⟩ ⟨true⟩) htf
  · exact htf
  · exact ((congrArg (· ≫ p1InfToClusterModelGen ϖ hϖ f hR2)
      ((congrArg (· ≫ P1.toSchemeGlueData.f ⟨true⟩ ⟨true⟩) (P1.toSchemeGlueData.t_id ⟨true⟩)).trans
        (Category.id_comp _)))).symm

/-- Backward morphism `(p1GlueData L).glued ⟶ (clusterModelGenGlueData ϖ hϖ f hR2).glued` over `Spec L`. -/
def p1ToClusterModelGenHom (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (p1GlueData L).glued ⟶ (clusterModelGenGlueData ϖ hϖ f hR2).glued :=
  Multicoequalizer.desc (p1GlueData L).toSchemeGlueData.diagram _
    (fun b : ULift.{u} Bool => match b with
      | ⟨false⟩ => p1A1ToClusterModelGen ϖ hϖ f hR2 | ⟨true⟩ => p1InfToClusterModelGen ϖ hϖ f hR2)
    (fun (p : ULift.{u} Bool × ULift.{u} Bool) => p1ToClusterModelGenHom_compat ϖ hϖ f hR2 p.1 p.2)

/-! ### Structure-Map Compatibility and Generic-Fibre Isomorphism -/

private lemma ι_inf_clusterModelGenToP1Hom (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (clusterModelGenGlueData ϖ hϖ f hR2).ι (Sum.inl ⟨()⟩) ≫ clusterModelGenToP1Hom ϖ hϖ f hR2 =
      infChartToP1Hom ϖ hϖ f hR2 := by
  dsimp only [clusterModelGenToP1Hom]
  exact Multicoequalizer.π_desc (clusterModelGenGlueData ϖ hϖ f hR2).toSchemeGlueData.diagram _ _ _ (Sum.inl ⟨()⟩)

lemma ι_sm_clusterModelGenToP1Hom (hR2 : 2 ≤ (polyRootSetIn L f).card) (s : ProperCluster L f) :
    (clusterModelGenGlueData ϖ hϖ f hR2).ι (Sum.inr (Sum.inl s)) ≫ clusterModelGenToP1Hom ϖ hϖ f hR2 =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s)).toRingHom) ≫
        (p1GlueData L).ι ⟨false⟩ := by
  dsimp only [clusterModelGenToP1Hom]
  exact Multicoequalizer.π_desc (clusterModelGenGlueData ϖ hϖ f hR2).toSchemeGlueData.diagram _ _ _ (Sum.inr (Sum.inl s))

private lemma ι_an_clusterModelGenToP1Hom (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (clusterModelGenGlueData ϖ hϖ f hR2).ι (Sum.inr (Sum.inr t)) ≫ clusterModelGenToP1Hom ϖ hϖ f hR2 =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (p1A1Ring_le_chartRingL_an ϖ hϖ f hR2 t)).toRingHom) ≫
        (p1GlueData L).ι ⟨false⟩ := by
  dsimp only [clusterModelGenToP1Hom]
  exact Multicoequalizer.π_desc (clusterModelGenGlueData ϖ hϖ f hR2).toSchemeGlueData.diagram _ _ _ (Sum.inr (Sum.inr t))

lemma ι_false_p1ToClusterModelGenHom (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (p1GlueData L).ι ⟨false⟩ ≫ p1ToClusterModelGenHom ϖ hϖ f hR2 = p1A1ToClusterModelGen ϖ hϖ f hR2 := by
  dsimp only [p1ToClusterModelGenHom]
  exact Multicoequalizer.π_desc (p1GlueData L).toSchemeGlueData.diagram _ _ _ ⟨false⟩

private lemma ι_true_p1ToClusterModelGenHom (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (p1GlueData L).ι ⟨true⟩ ≫ p1ToClusterModelGenHom ϖ hϖ f hR2 = p1InfToClusterModelGen ϖ hϖ f hR2 := by
  dsimp only [p1ToClusterModelGenHom]
  exact Multicoequalizer.π_desc (p1GlueData L).toSchemeGlueData.diagram _ _ _ ⟨true⟩

private lemma p1InfToClusterModelGen_true (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (p1InfCover (L := L) f hR2).f ⟨true⟩ ≫ p1InfToClusterModelGen ϖ hϖ f hR2 =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (chartRingL_inf_le_C2 ϖ hϖ f hR2)).toRingHom) ≫
        (clusterModelGenGlueData ϖ hϖ f hR2).ι (Sum.inl ⟨()⟩) := by
  dsimp only [p1InfToClusterModelGen]
  exact Scheme.Cover.ι_glueMorphisms (p1InfCover (L := L) f hR2) _ _ ⟨true⟩

lemma p1_sm_chart_isDominant (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let R0 := rootProper f hR2
    IsDominant (Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 R0)).toRingHom) ≫
      (p1GlueData L).ι ⟨false⟩) := by
  intro R0
  let _ : Algebra (p1A1Ring L) (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl R0))) :=
    (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 R0)).toAlgebra
  have _ : IsLocalization.Away (p1A1CoverElem (L := L) f R0)
      (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl R0))) := chartRingL_sm_isLoc_p1A1Ring ϖ hϖ f hR2 R0
  have hf : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 R0)).toRingHom)) :=
    IsOpenImmersion.of_isLocalization (p1A1CoverElem (L := L) f R0)
  have hg : IsOpenImmersion ((p1GlueData L).ι ⟨false⟩) :=
    (p1GlueData L).toSchemeGlueData.ι_isOpenImmersion ⟨false⟩
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 R0)).toRingHom) ≫
      (p1GlueData L).ι ⟨false⟩) := @IsOpenImmersion.comp _ _ _ _ _ hf hg
  have _ : Nonempty (Spec (.of (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl R0))))) :=
    ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl R0))))⟩
  exact isDominant_of_openImmersion_irreducible _

lemma clusterModelGenToP1Hom_over (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    clusterModelGenToP1Hom ϖ hϖ f hR2 ≫ (p1GlueData L).str =
      (clusterModelGenGlueData ϖ hϖ f hR2).str := by
  let D := clusterModelGenGlueData ϖ hϖ f hR2
  let P1 := p1GlueData L
  refine D.glued_hom_ext fun i => ?_
  rcases i with ⟨u⟩ | s | t
  · cases u
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ P1.str) (ι_inf_clusterModelGenToP1Hom ϖ hϖ f hR2)).trans <|
        (infChartToP1Hom_str ϖ hϖ f hR2).trans (D.ι_str (Sum.inl ⟨()⟩)).symm
  · exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ P1.str) (ι_sm_clusterModelGenToP1Hom ϖ hϖ f hR2 s)).trans <|
        (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (P1.ι_str ⟨false⟩)).trans <|
          (spec_map_comp2_eq_one (algebraMap L (p1A1Ring L))
            (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s)).toRingHom
            (algebraMap L (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s)))) fun _ => Subtype.ext rfl).trans
            (D.ι_str (Sum.inr (Sum.inl s))).symm
  · exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ P1.str) (ι_an_clusterModelGenToP1Hom ϖ hϖ f hR2 t)).trans <|
        (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (P1.ι_str ⟨false⟩)).trans <|
          (spec_map_comp2_eq_one (algebraMap L (p1A1Ring L))
            (Subalgebra.inclusion (p1A1Ring_le_chartRingL_an ϖ hϖ f hR2 t)).toRingHom
            (algebraMap L (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inr t)))) fun _ => Subtype.ext rfl).trans
            (D.ι_str (Sum.inr (Sum.inr t))).symm

lemma p1ToClusterModelGenHom_over (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    p1ToClusterModelGenHom ϖ hϖ f hR2 ≫ (clusterModelGenGlueData ϖ hϖ f hR2).str =
      (p1GlueData L).str := by
  let D := clusterModelGenGlueData ϖ hϖ f hR2
  let P1 := p1GlueData L
  refine P1.glued_hom_ext fun b => ?_
  rcases b with ⟨_ | _⟩
  · exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ D.str) (ι_false_p1ToClusterModelGenHom ϖ hϖ f hR2)).trans <|
        (p1A1ToClusterModelGen_str ϖ hϖ f hR2).trans (P1.ι_str ⟨false⟩).symm
  · refine (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ D.str) (ι_true_p1ToClusterModelGenHom ϖ hϖ f hR2)).trans <|
        Eq.trans ?_ (P1.ι_str ⟨true⟩).symm
    refine (p1InfCover (L := L) f hR2).hom_ext _ _ fun c => ?_
    rcases c with ⟨_ | _⟩
    · exact (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ D.str) (p1InfToClusterModelGen_false ϖ hϖ f hR2)).trans <|
          (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (p1A1ToClusterModelGen_str ϖ hϖ f hR2)).trans <|
            spec_map_comp2_eq_comp2 (algebraMap L (p1A1Ring L))
              (Subalgebra.inclusion (p1A1Ring_le_C1 (L := L))).toRingHom
              (algebraMap L (p1InfRing L)) (Subalgebra.inclusion (p1InfRing_le_C1 (L := L))).toRingHom
              fun _ => Subtype.ext rfl
    · exact (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ D.str) (p1InfToClusterModelGen_true ϖ hϖ f hR2)).trans <|
          (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (D.ι_str (Sum.inl ⟨()⟩))).trans <|
            spec_map_comp2_eq_comp2 (algebraMap L (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)))
              (Subalgebra.inclusion (chartRingL_inf_le_C2 ϖ hϖ f hR2)).toRingHom
              (algebraMap L (p1InfRing L)) (Subalgebra.inclusion (p1InfRing_le_C2 (L := L) f hR2)).toRingHom
              fun _ => Subtype.ext rfl

/-- Isomorphism `(clusterModelGenGlueData ϖ hϖ f hR2).glued ≅ (p1GlueData L).glued` over `Spec L`. -/
def clusterModelGenToP1 (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (clusterModelGenGlueData ϖ hϖ f hR2).glued ≅ (p1GlueData L).glued where
  hom := clusterModelGenToP1Hom ϖ hϖ f hR2
  inv := p1ToClusterModelGenHom ϖ hϖ f hR2
  hom_inv_id := by
    let D := clusterModelGenGlueData ϖ hϖ f hR2
    let R0 := rootProper f hR2
    let i0 : D.J := Sum.inr (Sum.inl R0)
    have _ : IsReduced D.glued := subringGlueData_isReduced D
    have _ : IsDominant (D.ι i0) := subringGlueData_ι_isDominant D i0
    refine ext_of_isDominant_of_isSeparated D.str
      (by rw [Category.assoc, p1ToClusterModelGenHom_over, clusterModelGenToP1Hom_over, Category.id_comp])
      (D.ι i0) ?_
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ p1ToClusterModelGenHom ϖ hϖ f hR2) (ι_sm_clusterModelGenToP1Hom ϖ hϖ f hR2 R0)).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) (ι_false_p1ToClusterModelGenHom ϖ hϖ f hR2)).trans <|
            (p1A1ToClusterModelGen_sm ϖ hϖ f hR2 R0).trans (Category.comp_id _).symm
  inv_hom_id := by
    let P1 := p1GlueData L
    let R0 := rootProper f hR2
    have _ : IsReduced P1.glued := subringGlueData_isReduced P1
    let j0 : Spec (.of (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl R0)))) ⟶ P1.glued :=
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 R0)).toRingHom) ≫
        P1.ι ⟨false⟩
    have _ : IsDominant j0 := p1_sm_chart_isDominant ϖ hϖ f hR2
    refine ext_of_isDominant_of_isSeparated P1.str
      (by rw [Category.assoc, clusterModelGenToP1Hom_over, p1ToClusterModelGenHom_over, Category.id_comp])
      j0 ?_
    have hj : j0 ≫ p1ToClusterModelGenHom ϖ hϖ f hR2 =
        (clusterModelGenGlueData ϖ hϖ f hR2).ι (Sum.inr (Sum.inl R0)) :=
      (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (ι_false_p1ToClusterModelGenHom ϖ hϖ f hR2)).trans
          (p1A1ToClusterModelGen_sm ϖ hϖ f hR2 R0)
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ clusterModelGenToP1Hom ϖ hϖ f hR2) hj).trans <|
        (ι_sm_clusterModelGenToP1Hom ϖ hϖ f hR2 R0).trans (Category.comp_id _).symm

/-- Main generic-fibre isomorphism for the cluster-tree model `ℳ` of `ℙ¹_L`:
`ℳ ×_{Spec 𝒪_L} Spec L ≅ curveBaseChange (projectiveLine K) L` over `Spec L`. -/
def clusterModelGenericIso (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    pullback (clusterModelStr ϖ hϖ f hR2)
        (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))) ≅
      curveBaseChange (projectiveLine K) L :=
  (clusterModelGlueData ϖ hϖ f hR2).pullbackLocIso
      (isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ) ≪≫
    clusterModelGenToP1 ϖ hϖ f hR2 ≪≫
    p1GlueIsoBaseChange (K := K) (L := L)

lemma clusterModelGenericIso_over (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (clusterModelGenericIso ϖ hϖ f hR2).hom ≫
        pullback.snd (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      pullback.snd (clusterModelStr ϖ hϖ f hR2)
        (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))) :=
  (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (p1GlueIsoBaseChange_over (K := K) (L := L))).trans
        (clusterModelGenToP1Hom_over ϖ hϖ f hR2)))).trans <|
      SubringGlueData.pullbackLocIso_over
        (isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ)
        (clusterModelGlueData ϖ hϖ f hR2)

/-- Galois equivariance of `clusterModelGenericIso` with `clusterModelAut` and `schemeBaseGalIso`. -/
lemma clusterModelAut_generic [FiniteDimensional K L] (hR2 : 2 ≤ (polyRootSetIn L f).card) (σ : L ≃ₐ[K] L) :
    pullback.map (clusterModelStr ϖ hϖ f hR2) _ (clusterModelStr ϖ hϖ f hR2) _
        (clusterModelAut ϖ hϖ f hR2 σ).hom
        (Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom))
        (Spec.map (CommRingCat.ofHom (galRingEquiv σ⁻¹).toRingHom))
        (clusterModelAut_str ϖ hϖ f hR2 σ).symm (galRingEquiv_spec_comm L σ⁻¹) ≫
      (clusterModelGenericIso ϖ hϖ f hR2).hom =
      (clusterModelGenericIso ϖ hϖ f hR2).hom ≫
        (schemeBaseGalIso (projectiveLine K) L σ⁻¹).hom := by
  let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
  let D0 := clusterModelGlueData ϖ hϖ f hR2
  let DL := clusterModelGenGlueData ϖ hϖ f hR2
  let P1 := p1GlueData L
  let pbIso := D0.pullbackLocIso hlocL
  have hA_iff : ∀ (i : D0.J) (x : RatFunc L),
      x ∈ DL.A (chartIdxEquiv f σ i) ↔ galRatFunc σ⁻¹ x ∈ DL.A i := fun i x => by
    have hfwd : ∀ (τ : L ≃ₐ[K] L) (j : ChartIdx L f) y,
        y ∈ chartRingL ϖ hϖ f hR2 (chartIdxEquiv f τ j) → galRatFunc τ⁻¹ y ∈ chartRingL ϖ hϖ f hR2 j :=
      fun τ j y hy => Algebra.adjoin_induction
        (fun z hz => mem_chartRingL_of_mem_chartRing ϖ hϖ f ((chartRing_galois_iff ϖ hϖ f hR2 τ j z).mp hz))
        (fun c => by
          change galRatFunc τ⁻¹ (ratC c) ∈ chartRingL ϖ hϖ f hR2 j
          rw [galRatFunc_ratC]; exact (chartRingL ϖ hϖ f hR2 j).algebraMap_mem _)
        (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
        (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact mul_mem h1 h2) hy
    refine ⟨hfwd σ i x, fun hx => ?_⟩
    have h := hfwd σ⁻¹ (chartIdxEquiv f σ i) (galRatFunc σ⁻¹ x)
      (((chartIdxEquiv f σ).symm_apply_apply i).symm ▸ (hx : galRatFunc σ⁻¹ x ∈ chartRingL ϖ hϖ f hR2 i))
    have hinv : galRatFunc (σ⁻¹)⁻¹ (galRatFunc σ⁻¹ x) = x := by
      rw [inv_inv]; change ((galRatFunc σ⁻¹).trans (galRatFunc σ)) x = x
      rw [← galRatFunc_mul, mul_inv_cancel, galRatFunc_one]; rfl
    rwa [hinv] at h
  let autDL := DL.gluedAut (galRatFunc σ⁻¹) (chartIdxEquiv f σ) hA_iff
  have hpb_aut : pullback.map (clusterModelStr ϖ hϖ f hR2) _ (clusterModelStr ϖ hϖ f hR2) _
      (clusterModelAut ϖ hϖ f hR2 σ).hom
      (Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom))
      (Spec.map (CommRingCat.ofHom (galRingEquiv σ⁻¹).toRingHom))
      (clusterModelAut_str ϖ hϖ f hR2 σ).symm (galRingEquiv_spec_comm L σ⁻¹) ≫ pbIso.hom =
      pbIso.hom ≫ autDL.hom :=
    subringGlueData_pullbackLocIso_gluedAut hlocL D0 (galRatFunc σ⁻¹) (chartIdxEquiv f σ)
      (chartRing_galois_iff ϖ hϖ f hR2 σ) hA_iff (galRingEquiv σ⁻¹) σ⁻¹.toRingEquiv
      (galRatFunc_ratC σ⁻¹) (clusterModelAut_str ϖ hϖ f hR2 σ) (galRingEquiv_spec_comm L σ⁻¹)
  let autP1 := P1.gluedAut (galRatFunc σ⁻¹) (Equiv.refl _) (p1GlueData_galRatFunc_mem σ)
  have hgen_aut : autDL.hom ≫ (clusterModelGenToP1 ϖ hϖ f hR2).hom =
      (clusterModelGenToP1 ϖ hϖ f hR2).hom ≫ autP1.hom :=
    subringGlueData_gluedAut_comm DL P1 (clusterModelGenToP1Hom ϖ hϖ f hR2)
      (clusterModelGenToP1Hom_over ϖ hϖ f hR2) (galRatFunc σ⁻¹) σ⁻¹.toRingEquiv (galRatFunc_ratC σ⁻¹)
      (chartIdxEquiv f σ) hA_iff (p1GlueData_galRatFunc_mem σ)
      (Sum.inr (Sum.inl (rootProper f hR2))) ⟨false⟩
      (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 (rootProper f hR2))
      (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 (properClusterAction σ (rootProper f hR2)))
      (ι_sm_clusterModelGenToP1Hom ϖ hϖ f hR2 (rootProper f hR2))
      (ι_sm_clusterModelGenToP1Hom ϖ hϖ f hR2 (properClusterAction σ (rootProper f hR2)))
  exact (Category.assoc _ pbIso.hom _).symm.trans <|
    (congrArg (· ≫ _) hpb_aut).trans <|
      (Category.assoc pbIso.hom autDL.hom _).trans <|
        (congrArg (pbIso.hom ≫ ·) <|
          (Category.assoc autDL.hom _ _).symm.trans <|
            (congrArg (· ≫ (p1GlueIsoBaseChange (K := K) (L := L)).hom) hgen_aut).trans <|
              (Category.assoc _ autP1.hom _).trans <|
                (congrArg ((clusterModelGenToP1 ϖ hϖ f hR2).hom ≫ ·)
                  (p1GlueIsoBaseChange_galois (K := K) (L := L) σ)).trans
                  (Category.assoc _ _ _).symm).trans
          (Category.assoc pbIso.hom _ _).symm

end ClusterModelGeneric

end SimplyBranched.Conductors.DDMM
