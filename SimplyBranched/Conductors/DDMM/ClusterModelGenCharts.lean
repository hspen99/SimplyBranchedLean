/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterModelP1BaseChange
public import SimplyBranched.Conductors.DDMM.ClusterModelValuative
public import SimplyBranched.Conductors.DDMM.SubringGlueLoc

/-!
# Generic-Fibre Charts and Forward Map of the Cluster-Tree Model `ℳ`

Defines the localized chart rings `chartRingL ϖ hϖ f hR2 i`, the generic-fibre
`SubringGlueData` `clusterModelGenGlueData`, proves `chartRingL_sm_isLoc_p1A1Ring`,
and constructs the forward morphism `clusterModelGenToP1Hom` over `Spec L`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField TensorProduct

universe u

section ClusterModelGeneric

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)} [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])

/-! ### Abstract Subalgebra Localization and Irreducibility Helpers -/

private lemma mul_mul_inv_cancel_gen {F : Type*} [Field F] {x a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    x = x * (a * b) * a⁻¹ * b⁻¹ := by
  rw [mul_comm a b, ← mul_assoc, mul_inv_cancel_right₀ ha, mul_inv_cancel_right₀ hb]

private lemma p1A1Ring_finsetProd_coe {F : Type*} [Field F] (S : Finset F) :
    ((∏ r ∈ S, (⟨ratX F, Algebra.subset_adjoin (Set.mem_singleton _)⟩ -
        algebraMap F (p1A1Ring F) r) : p1A1Ring F) : RatFunc F) =
      ∏ r ∈ S, (ratX F - ratC r) := by
  rw [SubmonoidClass.coe_finsetProd]
  exact Finset.prod_congr rfl fun _ _ => by rw [Subalgebra.coe_sub, Subalgebra.coe_algebraMap]; rfl

private lemma field_one_add_inv_div {F : Type*} [Field F] {x c d : F} (hxc : x - c ≠ 0) (hd : d ≠ 0) :
    1 + (c * d⁻¹) * ((x - c) / d)⁻¹ = x / (x - c) := by
  rw [inv_div]; field_simp [hxc, hd]; ring

private lemma field_inv_eq_div_mul {F : Type*} [Field F] {x c d : F} (hx : x ≠ 0) (hxc : x - c ≠ 0) (hd : d ≠ 0) :
    x⁻¹ = d⁻¹ * ((x - c) / d)⁻¹ * (x / (x - c))⁻¹ := by
  rw [inv_div, inv_div]; field_simp [hx, hxc, hd]

private lemma isLoc_away_baseChangeLoc_of_gen {R L' F : Type u} [CommRing R] [Field L'] [Field F]
    [Algebra R L'] [Algebra R F] [Algebra L' F] [IsScalarTower R L' F]
    {A G : Subalgebra R F} (hAG : A ≤ G) (h : A)
    (hloc : let _ : Algebra A G := (Subalgebra.inclusion hAG).toAlgebra; IsLocalization.Away h G)
    {G' : Subalgebra L' F} (hAL_G' : subalgebraBaseChangeLoc (L := L') A ≤ G')
    (hG_G' : (G : Set F) ⊆ (G' : Set F))
    (hG'_gen : G' ≤ Algebra.adjoin L' (G : Set F)) :
    let _ : Algebra (subalgebraBaseChangeLoc (L := L') A) G' := (Subalgebra.inclusion hAL_G').toAlgebra
    IsLocalization.Away
      (⟨h.1, Algebra.subset_adjoin h.2⟩ : subalgebraBaseChangeLoc (L := L') A) G' := by
  let _ : Algebra A G := (Subalgebra.inclusion hAG).toAlgebra
  have _ : IsLocalization.Away h G := hloc
  obtain ⟨v, hv⟩ := IsLocalization.Away.algebraMap_isUnit (S := G) h
  have hmul : (h : F) * ((v⁻¹ : Gˣ) : F) = 1 := by
    have := congrArg (fun z : G => (z : F)) v.mul_inv
    rwa [Subalgebra.coe_mul, Subalgebra.coe_one, hv] at this
  have hne : (h : F) ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hv_inv : ((v⁻¹ : Gˣ) : F) = (h : F)⁻¹ := eq_inv_of_mul_eq_one_right hmul
  have hinv_mem : (h : F)⁻¹ ∈ G' := by rw [← hv_inv]; exact hG_G' ((v⁻¹ : Gˣ) : G).2
  refine isLocalization_away_of_adjoin_inv hAL_G'
    ⟨h.1, Algebra.subset_adjoin h.2⟩ hne hinv_mem (hG'_gen.trans (Algebra.adjoin_le fun y hy => ?_))
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := G) h ⟨y, hy⟩
  have ha' : y * (h : F) ^ n = (a : F) := by
    have := congrArg Subtype.val ha
    rwa [Subalgebra.coe_mul, Subalgebra.coe_pow] at this
  have hy_eq : y = (a : F) * ((h : F)⁻¹) ^ n := by
    rw [← ha', mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, mul_one]
  rw [hy_eq]
  exact mul_mem
    ((Algebra.adjoin (subalgebraBaseChangeLoc (L := L') A) {(h : F)⁻¹}).algebraMap_mem
      ⟨a.1, Algebra.subset_adjoin a.2⟩)
    (pow_mem (Algebra.subset_adjoin (R := subalgebraBaseChangeLoc (L := L') A) (Set.mem_singleton _)) n)

lemma spec_map_comp2_eq_one {A B E : Type u} [CommRing A] [CommRing B] [CommRing E]
    (f : A →+* B) (g : B →+* E) (h : A →+* E) (heq : ∀ x, g (f x) = h x) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom h) := by
  rw [← Spec.map_comp]; exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext heq))

lemma spec_map_comp3_eq_one {A B C E : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    (f : A →+* B) (g : B →+* C) (h : C →+* E) (k : A →+* E) (heq : ∀ x, h (g (f x)) = k x) :
    Spec.map (CommRingCat.ofHom h) ≫ Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom k) := by
  rw [← Spec.map_comp, ← Spec.map_comp]; exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext heq))

private lemma pullback_comp_str_eq {C : Type*} [Category C] {X₁ X₂ Y Z S : C}
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) [HasPullback f₁ f₂]
    (g₁ : X₁ ⟶ Z) (g₂ : X₂ ⟶ Z) (sZ : Z ⟶ S) (sY : Y ⟶ S)
    (h₁ : g₁ ≫ sZ = f₁ ≫ sY) (h₂ : g₂ ≫ sZ = f₂ ≫ sY) :
    (pullback.fst f₁ f₂ ≫ g₁) ≫ sZ = (pullback.snd f₁ f₂ ≫ g₂) ≫ sZ := by
  rw [Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc, ← Category.assoc, pullback.condition]

lemma subalgebra_inclusion_injective {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]
    {A B : Subalgebra R F} (hAB : A ≤ B) :
    Function.Injective (Subalgebra.inclusion hAB).toRingHom :=
  fun _ _ h => Subtype.ext (congrArg (Subtype.val : B → F) h)

private lemma isLoc_away_of_mul_unit_scalar {L' F : Type u} [Field L'] [Field F] [Algebra L' F]
    {A B : Subalgebra L' F} (hAB : A ≤ B) (u : L') (hu : u ≠ 0) (z : A) (hz : (z : F) ≠ 0)
    (hinv_z : (z : F)⁻¹ ∈ B)
    (hloc : let _ : Algebra A B := (Subalgebra.inclusion hAB).toAlgebra
      IsLocalization.Away (algebraMap L' A u * z) B) :
    let _ : Algebra A B := (Subalgebra.inclusion hAB).toAlgebra
    IsLocalization.Away z B := by
  let _ : Algebra A B := (Subalgebra.inclusion hAB).toAlgebra
  have _ : IsLocalization.Away (algebraMap L' A u * z) B := hloc
  refine isLocalization_away_of_adjoin_inv hAB z hz hinv_z fun x hx => ?_
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := B) (algebraMap L' A u * z) ⟨x, hx⟩
  have ha' : x * (algebraMap L' F u * (z : F)) ^ n = (a : F) := by
    have h1 := congrArg Subtype.val ha
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow] at h1
    change x * ((algebraMap L' A u * z : A) : F) ^ n = (a : F) at h1
    rwa [Subalgebra.coe_mul, Subalgebra.coe_algebraMap] at h1
  have hx_eq : x = (a : F) * algebraMap L' F ((u ^ n)⁻¹) * ((z : F)⁻¹) ^ n := by
    rw [← ha', mul_pow, ← map_pow, map_inv₀, inv_pow]
    exact mul_mul_inv_cancel_gen ((map_ne_zero _).mpr (pow_ne_zero n hu)) (pow_ne_zero n hz)
  rw [hx_eq]
  exact mul_mem (mul_mem ((Algebra.adjoin A {(z : F)⁻¹}).algebraMap_mem a)
    ((Algebra.adjoin A {(z : F)⁻¹}).algebraMap_mem (algebraMap L' A ((u ^ n)⁻¹))))
    (pow_mem (Algebra.subset_adjoin (R := A) (Set.mem_singleton _)) n)

lemma isLoc_away_adjoin_inv_union_gen {L' F : Type u} [Field L'] [Field F] [Algebra L' F]
    (A : Subalgebra L' F) (d : A) (hd : (d : F) ≠ 0) :
    let B : Subalgebra L' F := Algebra.adjoin L' ((A : Set F) ∪ {(d : F)⁻¹})
    let hAB : A ≤ B := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
    let _ : Algebra A B := (Subalgebra.inclusion hAB).toAlgebra
    IsLocalization.Away d B := by
  intro B hAB _
  refine isLocalization_away_of_adjoin_inv hAB d hd (Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))) ?_
  refine Algebra.adjoin_le fun y hy => ?_
  rcases hy with h | h
  · exact (Algebra.adjoin A {(d : F)⁻¹}).algebraMap_mem ⟨y, h⟩
  · rw [Set.mem_singleton_iff.mp h]; exact Algebra.subset_adjoin (R := A) (Set.mem_singleton _)

private lemma isLoc_away_sup_adjoin_inv_gen {L' F : Type u} [Field L'] [Field F] [Algebra L' F]
    {A B1 : Subalgebra L' F} (hAB1 : A ≤ B1) (d : A) (hd : (d : F) ≠ 0) :
    let B2 : Subalgebra L' F := Algebra.adjoin L' ((A : Set F) ∪ {(d : F)⁻¹})
    let _ : Algebra B1 (B1 ⊔ B2 : Subalgebra L' F) := (Subalgebra.inclusion le_sup_left).toAlgebra
    IsLocalization.Away (⟨(d : F), hAB1 d.2⟩ : B1) (B1 ⊔ B2 : Subalgebra L' F) := by
  intro B2 _
  refine isLocalization_away_of_adjoin_inv le_sup_left ⟨(d : F), hAB1 d.2⟩ hd
    ((le_sup_right : B2 ≤ B1 ⊔ B2) (Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))))
    (sup_le (fun x hx => (Algebra.adjoin B1 {(d : F)⁻¹}).algebraMap_mem ⟨x, hx⟩)
      (Algebra.adjoin_le fun y hy => by
        rcases hy with h | h
        · exact (Algebra.adjoin B1 {(d : F)⁻¹}).algebraMap_mem ⟨y, hAB1 h⟩
        · rw [Set.mem_singleton_iff.mp h]; exact Algebra.subset_adjoin (R := B1) (Set.mem_singleton _)))

private lemma subringGlueData_irreducibleSpace {R F : Type u} [CommRing R] [CommRing F] [IsDomain F]
    [Algebra R F] (D : SubringGlueData R F) (i0 : D.J) : IrreducibleSpace D.glued := by
  have _ : IsOpenImmersion (D.ι i0) := D.toSchemeGlueData.ι_isOpenImmersion i0
  let U0 : D.glued.Opens := (D.ι i0).opensRange
  have h0_irr : IsIrreducible (U0 : Set D.glued) := by
    have hEq : (U0 : Set D.glued) = (D.ι i0).base '' Set.univ := Set.image_univ.symm
    rw [hEq]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (D.ι i0).continuous.continuousOn
  have hdense : ∀ (V : Set D.glued), IsOpen V → V.Nonempty → (V ∩ U0).Nonempty := fun V hV ⟨x, hx⟩ => by
    obtain ⟨(j : D.J), y, rfl⟩ := D.toSchemeGlueData.ι_jointly_surjective x
    have _ : IsOpenImmersion (D.ι j) := D.toSchemeGlueData.ι_isOpenImmersion j
    let Uj : D.glued.Opens := (D.ι j).opensRange
    have hj_irr : IsIrreducible (Uj : Set D.glued) := by
      have hEq : (Uj : Set D.glued) = (D.ι j).base '' Set.univ := Set.image_univ.symm
      rw [hEq]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ (D.ι j).continuous.continuousOn
    have hij_ne : ((Uj : Set D.glued) ∩ U0).Nonempty := by
      let p : PrimeSpectrum (D.A j ⊔ D.A i0 : Subalgebra R F) := ⟨⊥, Ideal.isPrime_bot⟩
      refine ⟨(D.toSchemeGlueData.f j i0 ≫ D.ι j).base p, ⟨(D.toSchemeGlueData.f j i0).base p, rfl⟩, ?_⟩
      change (D.toSchemeGlueData.f j i0 ≫ D.ι j).base p ∈ Set.range (D.ι i0).base
      rw [← D.toSchemeGlueData.glue_condition j i0]
      exact ⟨(D.toSchemeGlueData.f i0 j).base ((D.toSchemeGlueData.t j i0).base p), rfl⟩
    obtain ⟨z, _, hzV, hz0⟩ := hj_irr.2 V U0 hV U0.isOpen ⟨(D.ι j).base y, ⟨y, rfl⟩, hx⟩ hij_ne
    exact ⟨z, hzV, hz0⟩
  exact {
    isPreirreducible_univ := fun U V hU hV ⟨a0, _, ha0⟩ ⟨b0, _, hb0⟩ => by
      obtain ⟨a, haU, haU0⟩ := hdense U hU ⟨a0, ha0⟩
      obtain ⟨b, hbV, hbU0⟩ := hdense V hV ⟨b0, hb0⟩
      obtain ⟨z, _, hzU, hzV⟩ := h0_irr.2 U V hU hV ⟨a, haU0, haU⟩ ⟨b, hbU0, hbV⟩
      exact ⟨z, Set.mem_univ z, hzU, hzV⟩
    toNonempty := ⟨(D.ι i0).base ⟨⊥, Ideal.isPrime_bot⟩⟩ }

private lemma specOpenCover_twoChart_overlap_eq {L' F : Type u} [Field L'] [Field F] [Algebra L' F]
    {Ainf B1 B2 : Subalgebra L' F} (hA1 : Ainf ≤ B1) (hA2 : Ainf ≤ B2)
    (zInf dInf : Ainf)
    (hloc1 : let _ : Algebra Ainf B1 := (Subalgebra.inclusion hA1).toAlgebra; IsLocalization.Away zInf B1)
    (hloc2 : let _ : Algebra Ainf B2 := (Subalgebra.inclusion hA2).toAlgebra; IsLocalization.Away dInf B2)
    (hloc12 : let _ : Algebra B1 (B1 ⊔ B2 : Subalgebra L' F) := (Subalgebra.inclusion le_sup_left).toAlgebra
      IsLocalization.Away (⟨(dInf : F), hA1 dInf.2⟩ : B1) (B1 ⊔ B2 : Subalgebra L' F))
    (hcov : ∀ P : PrimeSpectrum Ainf,
      ∃ b : ULift.{u} Bool, (match b with | ⟨false⟩ => zInf | ⟨true⟩ => dInf) ∉ P.asIdeal)
    (P1 : SubringGlueData L' F) [IsSeparated P1.str] (b1 b2 : P1.J)
    (hP1_1 : P1.A b1 ≤ B1) (hP1_2 : P1.A b2 ≤ B2) :
    let 𝒱 := specOpenCoverOfLocalizations (R := L') (F := F) (A := Ainf) (ι := ULift.{u} Bool)
      (fun b => match b with | ⟨false⟩ => B1 | ⟨true⟩ => B2)
      (fun b => match b with | ⟨false⟩ => hA1 | ⟨true⟩ => hA2)
      (fun b => match b with | ⟨false⟩ => zInf | ⟨true⟩ => dInf)
      (fun b => match b with | ⟨false⟩ => hloc1 | ⟨true⟩ => hloc2)
      hcov
    pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hP1_1).toRingHom) ≫ P1.ι b1) =
      pullback.snd (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hP1_2).toRingHom) ≫ P1.ι b2) := by
  intro 𝒱
  let B12 : Subalgebra L' F := B1 ⊔ B2
  let P := pullback (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩)
  let j : Spec (.of B12) ⟶ P :=
    pullback.lift
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : B1 ≤ B12)).toRingHom))
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_right : B2 ≤ B12)).toRingHom))
      (spec_map_comp2_eq_comp2
        (Subalgebra.inclusion hA1).toRingHom
        (Subalgebra.inclusion (le_sup_left : B1 ≤ B12)).toRingHom
        (Subalgebra.inclusion hA2).toRingHom
        (Subalgebra.inclusion (le_sup_right : B2 ≤ B12)).toRingHom
        fun _ => Subtype.ext rfl)
  have hj_fst : j ≫ pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : B1 ≤ B12)).toRingHom) :=
    pullback.lift_fst _ _ _
  have hj_snd : j ≫ pullback.snd (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_right : B2 ≤ B12)).toRingHom) :=
    pullback.lift_snd _ _ _
  have _ : IsOpenImmersion (𝒱.f ⟨false⟩) := 𝒱.map_prop ⟨false⟩
  have _ : IsOpenImmersion (𝒱.f ⟨true⟩) := 𝒱.map_prop ⟨true⟩
  have _ : IsOpenImmersion j := by
    have _ : IsOpenImmersion (j ≫ pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩)) := by
      rw [hj_fst]
      let _ : Algebra B1 B12 := (Subalgebra.inclusion (le_sup_left : B1 ≤ B12)).toAlgebra
      have _ : IsLocalization.Away (⟨(dInf : F), hA1 dInf.2⟩ : B1) B12 := hloc12
      exact IsOpenImmersion.of_isLocalization (⟨(dInf : F), hA1 dInf.2⟩ : B1)
    exact IsOpenImmersion.of_comp _ (pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩))
  have _ : Nonempty (Spec (.of B12)) := ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B12)⟩
  have _ : Nonempty P := ⟨j.base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B12)⟩
  have _ : IrreducibleSpace P :=
    irreducibleSpace_of_isOpenEmbedding (pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫ 𝒱.f ⟨false⟩).isOpenEmbedding
  have _ : IsDominant j := isDominant_of_openImmersion_irreducible j
  have _ : IsReduced P :=
    isReduced_of_isOpenImmersion (pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫ 𝒱.f ⟨false⟩)
  refine ext_of_isDominant_of_isSeparated P1.str ?_ j ?_
  · have h1 : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hP1_1).toRingHom) ≫ P1.ι b1) ≫ P1.str =
        𝒱.f ⟨false⟩ ≫ Spec.map (CommRingCat.ofHom (algebraMap L' Ainf)) :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (P1.ι_str b1)).trans
        (spec_map_comp2_eq_comp2
          (algebraMap L' (P1.A b1)) (Subalgebra.inclusion hP1_1).toRingHom
          (algebraMap L' Ainf) (Subalgebra.inclusion hA1).toRingHom
          fun _ => Subtype.ext rfl))
    have h2 : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hP1_2).toRingHom) ≫ P1.ι b2) ≫ P1.str =
        𝒱.f ⟨true⟩ ≫ Spec.map (CommRingCat.ofHom (algebraMap L' Ainf)) :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (P1.ι_str b2)).trans
        (spec_map_comp2_eq_comp2
          (algebraMap L' (P1.A b2)) (Subalgebra.inclusion hP1_2).toRingHom
          (algebraMap L' Ainf) (Subalgebra.inclusion hA2).toRingHom
          fun _ => Subtype.ext rfl))
    exact pullback_comp_str_eq (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) _ _ P1.str _ h1 h2
  · have hle12 : (P1.A b1 ⊔ P1.A b2 : Subalgebra L' F) ≤ B12 :=
      sup_le (hP1_1.trans le_sup_left) (hP1_2.trans le_sup_right)
    have hL0 : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : B1 ≤ B12)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hP1_1).toRingHom) =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle12).toRingHom) ≫
          P1.toSchemeGlueData.f b1 b2 :=
      spec_map_comp2_eq_comp2
        (Subalgebra.inclusion hP1_1).toRingHom
        (Subalgebra.inclusion (le_sup_left : B1 ≤ B12)).toRingHom
        (Subalgebra.inclusion (le_sup_left : P1.A b1 ≤ P1.A b1 ⊔ P1.A b2)).toRingHom
        (Subalgebra.inclusion hle12).toRingHom
        fun _ => Subtype.ext rfl
    have hR0 : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_right : B2 ≤ B12)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hP1_2).toRingHom) =
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle12).toRingHom) ≫
          P1.toSchemeGlueData.t b1 b2) ≫ P1.toSchemeGlueData.f b2 b1 :=
      spec_map_comp2_eq_comp3
        (Subalgebra.inclusion hP1_2).toRingHom
        (Subalgebra.inclusion (le_sup_right : B2 ≤ B12)).toRingHom
        (Subalgebra.inclusion (le_sup_left : P1.A b2 ≤ P1.A b2 ⊔ P1.A b1)).toRingHom
        (Subalgebra.inclusion (le_of_eq (sup_comm (P1.A b2) (P1.A b1)))).toRingHom
        (Subalgebra.inclusion hle12).toRingHom
        fun _ => Subtype.ext rfl
    have hL : j ≫ pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hP1_1).toRingHom) ≫ P1.ι b1) =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle12).toRingHom) ≫
          P1.toSchemeGlueData.f b1 b2 ≫ P1.ι b1 :=
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) hj_fst).trans <|
          (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ P1.ι b1) hL0).trans (Category.assoc _ _ _)
    have hR : j ≫ pullback.snd (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hP1_2).toRingHom) ≫ P1.ι b2) =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle12).toRingHom) ≫
          P1.toSchemeGlueData.t b1 b2 ≫ P1.toSchemeGlueData.f b2 b1 ≫ P1.ι b2 :=
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) hj_snd).trans <|
          (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ P1.ι b2) hR0).trans
              ((Category.assoc _ _ _).trans (Category.assoc _ _ _))
    exact hL.trans ((congrArg (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle12).toRingHom) ≫ ·)
      (P1.toSchemeGlueData.glue_condition b1 b2).symm).trans hR.symm)

private lemma subringGlueData_chartMap_compat {L' F : Type u} [Field L'] [Field F] [Algebra L' F]
    (D : SubringGlueData L' F) {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of L')) [IsSeparated sY]
    (G : Subalgebra L' F) (hG : ∀ k : D.J, D.A k ≤ G)
    (chartMap : ∀ k : D.J, Spec (.of (D.A k)) ⟶ Y)
    (gGen : Spec (.of G) ⟶ Y)
    (hchart_gen : ∀ k : D.J,
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hG k)).toRingHom) ≫ chartMap k = gGen)
    (hchart_str : ∀ k : D.J,
      chartMap k ≫ sY = Spec.map (CommRingCat.ofHom (algebraMap L' (D.A k))))
    (i j : D.J) :
    D.toSchemeGlueData.f i j ≫ chartMap i =
      (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) ≫ chartMap j := by
  have hsup_gen : (D.A i ⊔ D.A j : Subalgebra L' F) ≤ G := sup_le (hG i) (hG j)
  let jgen : Spec (.of G) ⟶ D.toSchemeGlueData.V (i, j) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hsup_gen).toRingHom)
  have _ : IsDominant jgen :=
    isDominant_specMap_of_injective (Subalgebra.inclusion hsup_gen).toRingHom
      (subalgebra_inclusion_injective hsup_gen)
  have _ : IsReduced (D.toSchemeGlueData.V (i, j)) :=
    (inferInstance : IsReduced (Spec (.of (D.A i ⊔ D.A j : Subalgebra L' F))))
  refine ext_of_isDominant_of_isSeparated sY ?_ jgen ?_
  · have hL_str : (D.toSchemeGlueData.f i j ≫ chartMap i) ≫ sY =
        D.toSchemeGlueData.f i j ≫ Spec.map (CommRingCat.ofHom (algebraMap L' (D.A i))) :=
      (Category.assoc _ _ _).trans (congrArg (D.toSchemeGlueData.f i j ≫ ·) (hchart_str i))
    have hR_str : ((D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) ≫ chartMap j) ≫ sY =
        (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) ≫
          Spec.map (CommRingCat.ofHom (algebraMap L' (D.A j))) :=
      (Category.assoc _ _ _).trans
        (congrArg ((D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) ≫ ·) (hchart_str j))
    have hMid : D.toSchemeGlueData.f i j ≫ Spec.map (CommRingCat.ofHom (algebraMap L' (D.A i))) =
        (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) ≫
          Spec.map (CommRingCat.ofHom (algebraMap L' (D.A j))) :=
      spec_map_comp2_eq_comp3
        (algebraMap L' (D.A i))
        (Subalgebra.inclusion (le_sup_left : D.A i ≤ D.A i ⊔ D.A j)).toRingHom
        (algebraMap L' (D.A j))
        (Subalgebra.inclusion (le_sup_left : D.A j ≤ D.A j ⊔ D.A i)).toRingHom
        (Subalgebra.inclusion (le_of_eq (sup_comm (D.A j) (D.A i)))).toRingHom
        fun _ => Subtype.ext rfl
    exact hL_str.trans (hMid.trans hR_str.symm)
  · have h1 : jgen ≫ D.toSchemeGlueData.f i j =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hG i)).toRingHom) :=
      spec_map_comp2_eq_one
        (Subalgebra.inclusion (le_sup_left : D.A i ≤ D.A i ⊔ D.A j)).toRingHom
        (Subalgebra.inclusion hsup_gen).toRingHom
        (Subalgebra.inclusion (hG i)).toRingHom
        fun _ => Subtype.ext rfl
    have h2 : jgen ≫ D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hG j)).toRingHom) :=
      spec_map_comp3_eq_one
        (Subalgebra.inclusion (le_sup_left : D.A j ≤ D.A j ⊔ D.A i)).toRingHom
        (Subalgebra.inclusion (le_of_eq (sup_comm (D.A j) (D.A i)))).toRingHom
        (Subalgebra.inclusion hsup_gen).toRingHom
        (Subalgebra.inclusion (hG j)).toRingHom
        fun _ => Subtype.ext rfl
    have hLHS : jgen ≫ D.toSchemeGlueData.f i j ≫ chartMap i = gGen :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ chartMap i) h1).trans (hchart_gen i))
    have hRHS : jgen ≫ (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) ≫ chartMap j = gGen :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ chartMap j) h2).trans (hchart_gen j))
    exact hLHS.trans hRHS.symm

/-! ### Generic-Fibre Chart Rings and Localization Properties -/

/-- Generic-fibre chart ring `A_i ⊗_{𝒪_L} L ≤ RatFunc L`. -/
abbrev chartRingL (hR2 : 2 ≤ (polyRootSetIn L f).card) (i : ChartIdx L f) :
    Subalgebra L (RatFunc L) :=
  subalgebraBaseChangeLoc (L := L) (chartRing ϖ hϖ f hR2 i)

/-- Generic-fibre `SubringGlueData L (RatFunc L)` obtained by inverting `ϖ` on `clusterModelGlueData`. -/
abbrev clusterModelGenGlueData (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    SubringGlueData L (RatFunc L) :=
  (clusterModelGlueData ϖ hϖ f hR2).baseChangeLoc
    (isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ)

/-- Generic overlap `L`-subalgebra `L[x, (∏_{r ∈ R} (x - r))⁻¹] ≤ RatFunc L`. -/
def ringGenL : Subalgebra L (RatFunc L) :=
  Algebra.adjoin L {ratX L, (denomGen (L := L) f)⁻¹}

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
private lemma ringGen_subset_ringGenL :
    (ringGen ϖ f : Set (RatFunc L)) ⊆ (ringGenL (L := L) f : Set (RatFunc L)) := fun _ hx =>
  Algebra.adjoin_induction
    (fun _ hy => by
      rcases hy with rfl | rfl | rfl
      · exact (ringGenL (L := L) f).algebraMap_mem ((ϖ : L)⁻¹)
      · exact Algebra.subset_adjoin (Set.mem_insert _ _)
      · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (fun c => (ringGenL (L := L) f).algebraMap_mem (c : L))
    (fun _ _ _ _ h1 h2 => add_mem h1 h2)
    (fun _ _ _ _ h1 h2 => mul_mem h1 h2) hx

lemma chartRingL_le_ringGenL (hR2 : 2 ≤ (polyRootSetIn L f).card) (i : ChartIdx L f) :
    chartRingL ϖ hϖ f hR2 i ≤ ringGenL (L := L) f :=
  Algebra.adjoin_le fun _ hx => ringGen_subset_ringGenL ϖ f (chartRing_le_ringGen ϖ hϖ f hR2 i hx)

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma p1A1Ring_le_ringGenL : p1A1Ring L ≤ ringGenL (L := L) f :=
  Algebra.adjoin_le fun _ hy => by
    rw [Set.mem_singleton_iff.mp hy]; exact Algebra.subset_adjoin (Set.mem_insert _ _)

lemma mem_chartRingL_of_mem_chartRing {hR2 : 2 ≤ (polyRootSetIn L f).card} {i : ChartIdx L f}
    {x : RatFunc L} (hx : x ∈ chartRing ϖ hϖ f hR2 i) : x ∈ chartRingL ϖ hϖ f hR2 i :=
  Algebra.subset_adjoin hx

lemma ringGenL_isLoc_chartRingL (hR2 : 2 ≤ (polyRootSetIn L f).card) (i : ChartIdx L f) :
    let _ : Algebra (chartRingL ϖ hϖ f hR2 i) (ringGenL (L := L) f) :=
      (Subalgebra.inclusion (chartRingL_le_ringGenL ϖ hϖ f hR2 i)).toAlgebra
    IsLocalization.Away
      (⟨(genLocElem ϖ hϖ f hR2 i : RatFunc L),
        mem_chartRingL_of_mem_chartRing ϖ hϖ f (genLocElem ϖ hϖ f hR2 i).2⟩ :
        chartRingL ϖ hϖ f hR2 i)
      (ringGenL (L := L) f) :=
  isLoc_away_baseChangeLoc_of_gen (chartRing_le_ringGen ϖ hϖ f hR2 i) (genLocElem ϖ hϖ f hR2 i)
    (ringGen_isLoc_chartRing ϖ hϖ f hR2 i) (chartRingL_le_ringGenL ϖ hϖ f hR2 i)
    (ringGen_subset_ringGenL ϖ f) (Algebra.adjoin_le fun _ hy => by
      rcases hy with rfl | rfl
      · exact Algebra.subset_adjoin (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · exact Algebra.subset_adjoin
          (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))

lemma p1A1Ring_le_chartRingL_sm (hR2 : 2 ≤ (polyRootSetIn L f).card) (s : ProperCluster L f) :
    p1A1Ring L ≤ chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s)) := by
  refine Algebra.adjoin_le fun _ hy => ?_
  rw [Set.mem_singleton_iff.mp hy]
  have hEq : ratX L = ratC (finsetCenter s.1) +
      ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) * xCoord ϖ hϖ f s := by
    have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    have hne : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
    dsimp only [xCoord]; field_simp [hne]; ring
  rw [hEq]
  exact add_mem ((chartRingL ϖ hϖ f hR2 _).algebraMap_mem _)
    (mul_mem ((chartRingL ϖ hϖ f hR2 _).algebraMap_mem _)
      (mem_chartRingL_of_mem_chartRing ϖ hϖ f (i := Sum.inr (Sum.inl s))
        (Algebra.subset_adjoin (Set.mem_insert _ _))))

lemma p1A1Ring_le_chartRingL_an (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    p1A1Ring L ≤ chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inr t)) := by
  refine Algebra.adjoin_le fun _ hy => ?_
  rw [Set.mem_singleton_iff.mp hy]
  have hEq : ratX L = ratC (finsetCenter t.1.1) +
      ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) * uCoord ϖ hϖ f t := by
    have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    have hne : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) ≠ 0 :=
      (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
    dsimp only [uCoord]; field_simp [hne]; ring
  rw [hEq]
  exact add_mem ((chartRingL ϖ hϖ f hR2 _).algebraMap_mem _)
    (mul_mem ((chartRingL ϖ hϖ f hR2 _).algebraMap_mem _)
      (mem_chartRingL_of_mem_chartRing ϖ hϖ f (i := Sum.inr (Sum.inr t))
        (Algebra.subset_adjoin (Set.mem_insert _ _))))

/-- On `s^{sm}`, `chartRingL (s^{sm})` is `IsLocalization.Away` of `p1A1Ring L` at
`∏_{r ∈ R \ singChildRoots s} (x - r)`. -/
lemma chartRingL_sm_isLoc_p1A1Ring (hR2 : 2 ≤ (polyRootSetIn L f).card) (s : ProperCluster L f) :
    let h_s : p1A1Ring L := ∏ r ∈ (polyRootSetIn L f) \ singChildRoots f s,
      (⟨ratX L, Algebra.subset_adjoin (Set.mem_singleton _)⟩ - algebraMap L (p1A1Ring L) r)
    let _ : Algebra (p1A1Ring L) (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s))) :=
      (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s)).toAlgebra
    IsLocalization.Away h_s (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s))) := by
  intro h_s _
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hsub_union : (polyRootSetIn L f) \ singChildRoots f s =
      properChildRoots f s ∪ ((polyRootSetIn L f) \ s.1) := by
    ext r
    simp only [Finset.mem_sdiff, Finset.mem_union, singChildRoots]
    by_cases hrs : r ∈ s.1
    · simp [hrs, s.2.1.1 hrs]
    · have hnot : r ∉ properChildRoots f s := fun hrp => by
        obtain ⟨t, ht, hrt⟩ := Finset.mem_biUnion.mp hrp
        have ht_cl := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
        exact hrs ((Finset.ssubset_iff_subset_ne.mp ht_cl.2.2.1).1 hrt)
      simp [hrs, hnot]
  have hdisj : Disjoint (properChildRoots f s) ((polyRootSetIn L f) \ s.1) := by
    rw [Finset.disjoint_left]
    intro r hrp hrs
    obtain ⟨t, ht, hrt⟩ := Finset.mem_biUnion.mp hrp
    have ht_cl := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    exact (Finset.mem_sdiff.mp hrs).2 ((Finset.ssubset_iff_subset_ne.mp ht_cl.2.2.1).1 hrt)
  let u_s : L := ((ϖ : L) ^ clusterDepth ϖ hϖ f s)⁻¹ ^ (properChildRoots f s).card *
    ∏ r ∈ (polyRootSetIn L f) \ s.1, (finsetCenter s.1 - r)⁻¹
  have hu_ne : u_s ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero (zpow_ne_zero _ hϖ_ne)))
    (Finset.prod_ne_zero_iff.mpr fun r hr => inv_ne_zero (sub_ne_zero.mpr fun h =>
      (Finset.mem_sdiff.mp hr).2 (h ▸ finsetCenter_mem s.2.1.2.1)))
  have hdenom_eq : denomSm ϖ hϖ f s = ratC u_s * (h_s : RatFunc L) := by
    dsimp only [denomSm, h_s, u_s]
    rw [p1A1Ring_finsetProd_coe, hsub_union, Finset.prod_union hdisj, map_mul, map_pow, map_inv₀,
      Finset.prod_congr rfl (fun r _ => xCoord_sub_rootOffset ϖ hϖ f s r),
      Finset.prod_congr rfl (fun r hr => one_add_ext_mul_xCoord ϖ hϖ f s (Finset.mem_sdiff.mp hr).2)]
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, map_prod, map_inv₀]
    ring
  have h_s_ne : (h_s : RatFunc L) ≠ 0 := by
    dsimp only [h_s]; rw [p1A1Ring_finsetProd_coe]
    exact Finset.prod_ne_zero_iff.mpr fun r _ => ratX_sub_ratC_ne_zero r
  have hinv_mem : (h_s : RatFunc L)⁻¹ ∈ chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s)) := by
    have hEq : (h_s : RatFunc L)⁻¹ = ratC u_s * (denomSm ϖ hϖ f s)⁻¹ := by
      rw [hdenom_eq, mul_inv, ← mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).mpr hu_ne), one_mul]
    rw [hEq]
    exact mul_mem ((chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s))).algebraMap_mem u_s)
      (mem_chartRingL_of_mem_chartRing ϖ hϖ f (i := Sum.inr (Sum.inl s))
        (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  refine isLocalization_away_of_adjoin_inv (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s) h_s h_s_ne hinv_mem ?_
  let B : Subalgebra L (RatFunc L) := (Algebra.adjoin (p1A1Ring L) {(h_s : RatFunc L)⁻¹}).restrictScalars L
  have hA_B : p1A1Ring L ≤ B := fun x hx => (Algebra.adjoin (p1A1Ring L) {(h_s : RatFunc L)⁻¹}).algebraMap_mem ⟨x, hx⟩
  have hinv_B : (h_s : RatFunc L)⁻¹ ∈ B := Algebra.subset_adjoin (R := p1A1Ring L) (Set.mem_singleton _)
  refine Algebra.adjoin_le fun _ hy => Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
  · intro _ hz
    rcases hz with rfl | rfl
    · have hEq : xCoord ϖ hϖ f s = ratC (((ϖ : L) ^ clusterDepth ϖ hϖ f s)⁻¹) *
          (ratX L - ratC (finsetCenter s.1)) := by
        dsimp only [xCoord]; rw [div_eq_mul_inv, map_inv₀]; ring
      rw [hEq]
      exact mul_mem (B.algebraMap_mem _)
        (sub_mem (hA_B (Algebra.subset_adjoin (Set.mem_singleton _))) (B.algebraMap_mem _))
    · rw [hdenom_eq, mul_inv, ← map_inv₀]
      exact mul_mem (B.algebraMap_mem u_s⁻¹) hinv_B
  · intro c; exact B.algebraMap_mem (c : L)
  · intro _ _ _ _ h1 h2; exact add_mem h1 h2
  · intro _ _ _ _ h1 h2; exact mul_mem h1 h2

instance clusterModelGen_irreducible (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    IrreducibleSpace (clusterModelGenGlueData ϖ hϖ f hR2).glued :=
  subringGlueData_irreducibleSpace (clusterModelGenGlueData ϖ hϖ f hR2) (Sum.inr (Sum.inl (rootProper f hR2)))

/-! ### Forward Morphism to `ℙ¹_L` -/

def infZ (hR2 : 2 ≤ (polyRootSetIn L f).card) : chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩) :=
  ⟨zInfCoord ϖ hϖ f hR2,
    mem_chartRingL_of_mem_chartRing ϖ hϖ f (i := Sum.inl ⟨()⟩) (Algebra.subset_adjoin (Set.mem_insert _ _))⟩

def infD (hR2 : 2 ≤ (polyRootSetIn L f).card) : chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩) :=
  1 + algebraMap L (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩))
    (finsetCenter (rootProper f hR2).1 * ((ϖ : L) ^ clusterDepth ϖ hϖ f (rootProper f hR2))⁻¹) *
    infZ ϖ hϖ f hR2

def infB2 (hR2 : 2 ≤ (polyRootSetIn L f).card) : Subalgebra L (RatFunc L) :=
  Algebra.adjoin L ((chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩) : Set (RatFunc L)) ∪ {(infD ϖ hϖ f hR2 : RatFunc L)⁻¹})

lemma chartRingL_inf_le_infB2 (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩) ≤ infB2 ϖ hϖ f hR2 :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

lemma infChart_loc1 (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let _ : Algebra (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)) (ringGenL (L := L) f) :=
      (Subalgebra.inclusion (chartRingL_le_ringGenL ϖ hϖ f hR2 (Sum.inl ⟨()⟩))).toAlgebra
    IsLocalization.Away (infZ ϖ hϖ f hR2) (ringGenL (L := L) f) := by
  intro _
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hz_ne : (infZ ϖ hϖ f hR2 : RatFunc L) ≠ 0 :=
    inv_ne_zero (div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)))
  have hinv_z : (infZ ϖ hϖ f hR2 : RatFunc L)⁻¹ ∈ ringGenL (L := L) f := by
    rw [show (infZ ϖ hϖ f hR2 : RatFunc L)⁻¹ = xCoord ϖ hϖ f (rootProper f hR2) from inv_inv _]
    dsimp only [xCoord]; rw [div_eq_mul_inv, ← map_inv₀]
    exact mul_mem (sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) ((ringGenL (L := L) f).algebraMap_mem _))
      ((ringGenL (L := L) f).algebraMap_mem _)
  have h_eq : (⟨(genLocElem ϖ hϖ f hR2 (Sum.inl ⟨()⟩) : RatFunc L),
      mem_chartRingL_of_mem_chartRing ϖ hϖ f (genLocElem ϖ hϖ f hR2 (Sum.inl ⟨()⟩)).2⟩ :
      chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)) =
      algebraMap L (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)) (ϖ : L) * infZ ϖ hϖ f hR2 := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]; rfl
  exact isLoc_away_of_mul_unit_scalar (chartRingL_le_ringGenL ϖ hϖ f hR2 (Sum.inl ⟨()⟩))
    (ϖ : L) hϖ_ne (infZ ϖ hϖ f hR2) hz_ne hinv_z
    (h_eq ▸ ringGenL_isLoc_chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩))

lemma infChart_dInf_val (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (infD ϖ hϖ f hR2 : RatFunc L) = ratX L / (ratX L - ratC (finsetCenter (rootProper f hR2).1)) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  dsimp only [infD, infZ]
  rw [Subalgebra.coe_add, Subalgebra.coe_one, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
  dsimp only [zInfCoord, xCoord]
  rw [map_mul, map_inv₀]
  exact field_one_add_inv_div (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))

lemma infChart_dInf_ne (hR2 : 2 ≤ (polyRootSetIn L f).card) : (infD ϖ hϖ f hR2 : RatFunc L) ≠ 0 := by
  rw [infChart_dInf_val]; exact div_ne_zero (ratX_ne_zero L) (ratX_sub_ratC_ne_zero _)

lemma p1InfRing_le_infB2 (hR2 : 2 ≤ (polyRootSetIn L f).card) : p1InfRing L ≤ infB2 ϖ hϖ f hR2 := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  refine Algebra.adjoin_le fun _ hy => ?_
  rw [Set.mem_singleton_iff.mp hy]
  have hEq : (ratX L)⁻¹ = ratC (((ϖ : L) ^ clusterDepth ϖ hϖ f (rootProper f hR2))⁻¹) *
      (infZ ϖ hϖ f hR2 : RatFunc L) * (infD ϖ hϖ f hR2 : RatFunc L)⁻¹ := by
    rw [infChart_dInf_val]; dsimp only [infZ, zInfCoord, xCoord]; rw [map_inv₀]
    exact field_inv_eq_div_mul (ratX_ne_zero L) (ratX_sub_ratC_ne_zero _)
      ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  rw [hEq]
  exact mul_mem (mul_mem ((infB2 ϖ hϖ f hR2).algebraMap_mem _)
      (Algebra.subset_adjoin (R := L) (Or.inl (infZ ϖ hϖ f hR2).2)))
    (Algebra.subset_adjoin (R := L) (Or.inr (Set.mem_singleton _)))

lemma infB2_isLoc (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let _ : Algebra (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)) (infB2 ϖ hϖ f hR2) :=
      (Subalgebra.inclusion (chartRingL_inf_le_infB2 ϖ hϖ f hR2)).toAlgebra
    IsLocalization.Away (infD ϖ hϖ f hR2) (infB2 ϖ hϖ f hR2) :=
  isLoc_away_adjoin_inv_union_gen (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩))
    (infD ϖ hϖ f hR2) (infChart_dInf_ne ϖ hϖ f hR2)

private lemma infB12_isLoc (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let _ : Algebra (ringGenL (L := L) f) (ringGenL (L := L) f ⊔ infB2 ϖ hϖ f hR2 : Subalgebra L (RatFunc L)) :=
      (Subalgebra.inclusion le_sup_left).toAlgebra
    IsLocalization.Away
      (⟨(infD ϖ hϖ f hR2 : RatFunc L), chartRingL_le_ringGenL ϖ hϖ f hR2 (Sum.inl ⟨()⟩) (infD ϖ hϖ f hR2).2⟩ :
        ringGenL (L := L) f)
      (ringGenL (L := L) f ⊔ infB2 ϖ hϖ f hR2 : Subalgebra L (RatFunc L)) :=
  isLoc_away_sup_adjoin_inv_gen (chartRingL_le_ringGenL ϖ hϖ f hR2 (Sum.inl ⟨()⟩))
    (infD ϖ hϖ f hR2) (infChart_dInf_ne ϖ hϖ f hR2)

lemma infChart_cov (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (P : PrimeSpectrum (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩))) :
    ∃ b : ULift.{u} Bool,
      (match b with | ⟨false⟩ => infZ ϖ hϖ f hR2 | ⟨true⟩ => infD ϖ hϖ f hR2) ∉ P.asIdeal := by
  by_cases hzP : infZ ϖ hϖ f hR2 ∈ P.asIdeal
  · exact ⟨⟨true⟩, fun hdP => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr <| by
      have h1 : infD ϖ hϖ f hR2 -
          algebraMap L (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩))
            (finsetCenter (rootProper f hR2).1 * ((ϖ : L) ^ clusterDepth ϖ hϖ f (rootProper f hR2))⁻¹) *
            infZ ϖ hϖ f hR2 ∈ P.asIdeal := sub_mem hdP (Ideal.mul_mem_left _ _ hzP)
      rwa [show infD ϖ hϖ f hR2 -
          algebraMap L (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩))
            (finsetCenter (rootProper f hR2).1 * ((ϖ : L) ^ clusterDepth ϖ hϖ f (rootProper f hR2))⁻¹) *
            infZ ϖ hϖ f hR2 = 1 from add_sub_cancel_right 1 _] at h1)⟩
  · exact ⟨⟨false⟩, hzP⟩

def infChartCover (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (Spec (.of (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)))).OpenCover :=
  specOpenCoverOfLocalizations (R := L) (F := RatFunc L) (A := chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩))
    (ι := ULift.{u} Bool)
    (fun b => match b with | ⟨false⟩ => ringGenL (L := L) f | ⟨true⟩ => infB2 ϖ hϖ f hR2)
    (fun b => match b with
      | ⟨false⟩ => chartRingL_le_ringGenL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)
      | ⟨true⟩ => chartRingL_inf_le_infB2 ϖ hϖ f hR2)
    (fun b => match b with | ⟨false⟩ => infZ ϖ hϖ f hR2 | ⟨true⟩ => infD ϖ hϖ f hR2)
    (fun b => match b with
      | ⟨false⟩ => infChart_loc1 ϖ hϖ f hR2
      | ⟨true⟩ => infB2_isLoc ϖ hϖ f hR2)
    (infChart_cov ϖ hϖ f hR2)

def infChartMap (hR2 : 2 ≤ (polyRootSetIn L f).card) (b : ULift.{u} Bool) :
    (infChartCover ϖ hϖ f hR2).X b ⟶ (p1GlueData L).glued :=
  match b with
  | ⟨false⟩ =>
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (p1A1Ring_le_ringGenL (L := L) f)).toRingHom) ≫
        (p1GlueData L).ι ⟨false⟩
  | ⟨true⟩ =>
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (p1InfRing_le_infB2 ϖ hϖ f hR2)).toRingHom) ≫
        (p1GlueData L).ι ⟨true⟩

lemma infChart_overlap_eq (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    pullback.fst ((infChartCover ϖ hϖ f hR2).f ⟨false⟩) ((infChartCover ϖ hϖ f hR2).f ⟨true⟩) ≫
        infChartMap ϖ hϖ f hR2 ⟨false⟩ =
      pullback.snd ((infChartCover ϖ hϖ f hR2).f ⟨false⟩) ((infChartCover ϖ hϖ f hR2).f ⟨true⟩) ≫
        infChartMap ϖ hϖ f hR2 ⟨true⟩ := by
  dsimp only [infChartCover, infChartMap]
  exact specOpenCover_twoChart_overlap_eq
    (chartRingL_le_ringGenL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)) (chartRingL_inf_le_infB2 ϖ hϖ f hR2)
    (infZ ϖ hϖ f hR2) (infD ϖ hϖ f hR2)
    (infChart_loc1 ϖ hϖ f hR2) (infB2_isLoc ϖ hϖ f hR2) (infB12_isLoc ϖ hϖ f hR2)
    (infChart_cov ϖ hϖ f hR2) (p1GlueData L) ⟨false⟩ ⟨true⟩
    (p1A1Ring_le_ringGenL (L := L) f) (p1InfRing_le_infB2 ϖ hϖ f hR2)

def infChartToP1Hom (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    Spec (.of (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩))) ⟶ (p1GlueData L).glued :=
  Scheme.Cover.glueMorphisms (infChartCover ϖ hϖ f hR2) (fun b => infChartMap ϖ hϖ f hR2 b) (by
    intro b₁ b₂
    rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩
    · have _ : IsOpenImmersion ((infChartCover ϖ hϖ f hR2).f ⟨false⟩) :=
        (infChartCover ϖ hϖ f hR2).map_prop ⟨false⟩
      exact congrArg (· ≫ infChartMap ϖ hϖ f hR2 ⟨false⟩)
        ((cancel_mono ((infChartCover ϖ hϖ f hR2).f ⟨false⟩)).mp pullback.condition)
    · exact infChart_overlap_eq ϖ hϖ f hR2
    · exact (cancel_epi (pullbackSymmetry ((infChartCover ϖ hϖ f hR2).f ⟨false⟩)
          ((infChartCover ϖ hϖ f hR2).f ⟨true⟩)).hom).mp <|
        (pullbackSymmetry_hom_comp_fst_assoc _ _ _).trans <|
          (infChart_overlap_eq ϖ hϖ f hR2).symm.trans
            (pullbackSymmetry_hom_comp_snd_assoc _ _ _).symm
    · have _ : IsOpenImmersion ((infChartCover ϖ hϖ f hR2).f ⟨true⟩) :=
        (infChartCover ϖ hϖ f hR2).map_prop ⟨true⟩
      exact congrArg (· ≫ infChartMap ϖ hϖ f hR2 ⟨true⟩)
        ((cancel_mono ((infChartCover ϖ hϖ f hR2).f ⟨true⟩)).mp pullback.condition))

lemma infChartToP1Hom_false (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (infChartCover ϖ hϖ f hR2).f ⟨false⟩ ≫ infChartToP1Hom ϖ hϖ f hR2 =
      infChartMap ϖ hϖ f hR2 ⟨false⟩ := by
  dsimp only [infChartToP1Hom]
  exact Scheme.Cover.ι_glueMorphisms (infChartCover ϖ hϖ f hR2) _ _ ⟨false⟩

lemma infChartToP1Hom_true (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (infChartCover ϖ hϖ f hR2).f ⟨true⟩ ≫ infChartToP1Hom ϖ hϖ f hR2 =
      infChartMap ϖ hϖ f hR2 ⟨true⟩ := by
  dsimp only [infChartToP1Hom]
  exact Scheme.Cover.ι_glueMorphisms (infChartCover ϖ hϖ f hR2) _ _ ⟨true⟩

lemma infChartToP1Hom_gen (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (chartRingL_le_ringGenL ϖ hϖ f hR2 (Sum.inl ⟨()⟩))).toRingHom) ≫
        infChartToP1Hom ϖ hϖ f hR2 =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (p1A1Ring_le_ringGenL (L := L) f)).toRingHom) ≫
        (p1GlueData L).ι ⟨false⟩ :=
  infChartToP1Hom_false ϖ hϖ f hR2

lemma infChartToP1Hom_str (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    infChartToP1Hom ϖ hϖ f hR2 ≫ (p1GlueData L).str =
      Spec.map (CommRingCat.ofHom (algebraMap L (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)))) := by
  refine (infChartCover ϖ hϖ f hR2).hom_ext _ _ fun b => ?_
  rcases b with ⟨_ | _⟩
  · exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ (p1GlueData L).str) (infChartToP1Hom_false ϖ hϖ f hR2)).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) ((p1GlueData L).ι_str ⟨false⟩)).trans <|
            spec_map_comp2_eq_comp2
              (algebraMap L (p1A1Ring L))
              (Subalgebra.inclusion (p1A1Ring_le_ringGenL (L := L) f)).toRingHom
              (algebraMap L (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)))
              (Subalgebra.inclusion (chartRingL_le_ringGenL ϖ hϖ f hR2 (Sum.inl ⟨()⟩))).toRingHom
              fun _ => Subtype.ext rfl
  · exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ (p1GlueData L).str) (infChartToP1Hom_true ϖ hϖ f hR2)).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) ((p1GlueData L).ι_str ⟨true⟩)).trans <|
            spec_map_comp2_eq_comp2
              (algebraMap L (p1InfRing L))
              (Subalgebra.inclusion (p1InfRing_le_infB2 ϖ hϖ f hR2)).toRingHom
              (algebraMap L (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)))
              (Subalgebra.inclusion (chartRingL_inf_le_infB2 ϖ hϖ f hR2)).toRingHom
              fun _ => Subtype.ext rfl

lemma clusterModelGenToP1Hom_compat (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i j : ChartIdx L f) :
    let D := clusterModelGenGlueData ϖ hϖ f hR2
    let P1 := p1GlueData L
    let chartMap : ∀ k : ChartIdx L f, Spec (.of (chartRingL ϖ hϖ f hR2 k)) ⟶ P1.glued := fun k =>
      match k with
      | Sum.inl _ => infChartToP1Hom ϖ hϖ f hR2
      | Sum.inr (Sum.inl s) =>
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s)).toRingHom) ≫
            P1.ι ⟨false⟩
      | Sum.inr (Sum.inr t) =>
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (p1A1Ring_le_chartRingL_an ϖ hϖ f hR2 t)).toRingHom) ≫
            P1.ι ⟨false⟩
    D.toSchemeGlueData.f i j ≫ chartMap i =
      (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) ≫ chartMap j := by
  intro D P1 chartMap
  have hchart_gen : ∀ k : ChartIdx L f,
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (chartRingL_le_ringGenL ϖ hϖ f hR2 k)).toRingHom) ≫
          chartMap k =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (p1A1Ring_le_ringGenL (L := L) f)).toRingHom) ≫
          P1.ι ⟨false⟩ := by
    intro k; rcases k with ⟨u⟩ | s | t
    · cases u; exact infChartToP1Hom_gen ϖ hϖ f hR2
    · exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ P1.ι ⟨false⟩) (spec_map_comp2_eq_one
          (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s)).toRingHom
          (Subalgebra.inclusion (chartRingL_le_ringGenL ϖ hϖ f hR2 (Sum.inr (Sum.inl s)))).toRingHom
          (Subalgebra.inclusion (p1A1Ring_le_ringGenL (L := L) f)).toRingHom
          fun _ => Subtype.ext rfl))
    · exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ P1.ι ⟨false⟩) (spec_map_comp2_eq_one
          (Subalgebra.inclusion (p1A1Ring_le_chartRingL_an ϖ hϖ f hR2 t)).toRingHom
          (Subalgebra.inclusion (chartRingL_le_ringGenL ϖ hϖ f hR2 (Sum.inr (Sum.inr t)))).toRingHom
          (Subalgebra.inclusion (p1A1Ring_le_ringGenL (L := L) f)).toRingHom
          fun _ => Subtype.ext rfl))
  have hchart_str : ∀ k : ChartIdx L f,
      chartMap k ≫ P1.str = Spec.map (CommRingCat.ofHom (algebraMap L (chartRingL ϖ hϖ f hR2 k))) := by
    intro k; rcases k with ⟨u⟩ | s | t
    · cases u; exact infChartToP1Hom_str ϖ hϖ f hR2
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (P1.ι_str ⟨false⟩)).trans (spec_map_comp2_eq_one
          (algebraMap L (p1A1Ring L))
          (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s)).toRingHom
          (algebraMap L (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s))))
          fun _ => Subtype.ext rfl))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (P1.ι_str ⟨false⟩)).trans (spec_map_comp2_eq_one
          (algebraMap L (p1A1Ring L))
          (Subalgebra.inclusion (p1A1Ring_le_chartRingL_an ϖ hϖ f hR2 t)).toRingHom
          (algebraMap L (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inr t))))
          fun _ => Subtype.ext rfl))
  exact subringGlueData_chartMap_compat D P1.str (ringGenL (L := L) f)
    (chartRingL_le_ringGenL ϖ hϖ f hR2) chartMap _ hchart_gen hchart_str i j

/-- Forward morphism `(clusterModelGenGlueData ϖ hϖ f hR2).glued ⟶ (p1GlueData L).glued` over `Spec L`. -/
def clusterModelGenToP1Hom (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (clusterModelGenGlueData ϖ hϖ f hR2).glued ⟶ (p1GlueData L).glued :=
  let D := clusterModelGenGlueData ϖ hϖ f hR2
  let P1 := p1GlueData L
  Multicoequalizer.desc D.toSchemeGlueData.diagram _
    (fun i : ChartIdx L f => match i with
      | Sum.inl _ => infChartToP1Hom ϖ hϖ f hR2
      | Sum.inr (Sum.inl s) =>
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s)).toRingHom) ≫
            P1.ι ⟨false⟩
      | Sum.inr (Sum.inr t) =>
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (p1A1Ring_le_chartRingL_an ϖ hϖ f hR2 t)).toRingHom) ≫
            P1.ι ⟨false⟩)
    (fun (p : ChartIdx L f × ChartIdx L f) => clusterModelGenToP1Hom_compat ϖ hϖ f hR2 p.1 p.2)

end ClusterModelGeneric

end SimplyBranched.Conductors.DDMM
