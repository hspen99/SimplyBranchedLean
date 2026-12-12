/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterChartLoc

/-!
# Pairwise Overlaps and Gluing of the Cluster-Tree Model `ℳ` of `ℙ¹_L`

Proves `exists_chartRing_sup_isLoc` for all pairs of chart rings and glues the flat separated
finite-type `𝒪_L`-model `clusterModel` (`ℳ`) of `ℙ¹_L` together with its contravariant
`Gal(L/K)`-action `clusterModelAut`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u

section PairwiseOverlaps

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)} [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])

private lemma mem_sup_left {R F : Type*} [CommRing R] [Ring F] [Algebra R F]
    {A B : Subalgebra R F} {x : F} (hx : x ∈ A) : x ∈ A ⊔ B :=
  (le_sup_left : A ≤ A ⊔ B) hx

private lemma mem_sup_right {R F : Type*} [CommRing R] [Ring F] [Algebra R F]
    {A B : Subalgebra R F} {x : F} (hx : x ∈ B) : x ∈ A ⊔ B :=
  (le_sup_right : B ≤ A ⊔ B) hx

include hϖ in
private lemma varpi_inv_of_quot_pair {B : Subalgebra (normRingOfIntegers L) (RatFunc L)}
    {r c d : L} (hc : c ≠ 0) (hlt : ‖c‖ < ‖d‖)
    (h1 : (ratX L - ratC r) / ratC c ∈ B) (h2 : ratC d / (ratX L - ratC r) ∈ B) :
    ratC ((ϖ : L)⁻¹) ∈ B := by
  have hgt : 1 < ‖d / c‖ := by rw [norm_div]; exact (one_lt_div (norm_pos_iff.mpr hc)).mpr hlt
  have hprod : ratC (d / c) = ((ratX L - ratC r) / ratC c) * (ratC d / (ratX L - ratC r)) := by
    rw [map_div₀]; field_simp [ratX_sub_ratC_ne_zero r, (map_ne_zero _).mpr hc]
  exact varpi_inv_mem_of_norm_gt_one ϖ hϖ hgt (hprod ▸ mul_mem h1 h2)

private lemma norm_varpi_zpow_clusterDepth_lt {s₁ s₂ : ProperCluster L f} (hsub : s₂.1 ⊂ s₁.1) :
    ‖(ϖ : L) ^ clusterDepth ϖ hϖ f s₂‖ < ‖(ϖ : L) ^ clusterDepth ϖ hϖ f s₁‖ := by
  rw [norm_zpow, norm_zpow]
  exact zpow_lt_zpow_right_of_lt_one₀ (norm_varpi_pos ϖ hϖ) (norm_varpi_lt_one ϖ hϖ)
    (clusterDepth_lt_of_ssubset ϖ hϖ f hsub)

/-- Helper: `(ratX - r) / c ∈ chartRing k` and `d / (ratX - r) ∈ chartRing k` for each chart type. -/
private lemma quot_in_ringInf (hR2 : 2 ≤ (polyRootSetIn L f).card) {r : L} (hr : r ∈ polyRootSetIn L f) :
    ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (rootProper f hR2)) / (ratX L - ratC r) ∈ ringInf ϖ hϖ f hR2 := by
  have hEq : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (rootProper f hR2)) / (ratX L - ratC r) =
      zInfCoord ϖ hϖ f hR2 * (1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) r) * zInfCoord ϖ hϖ f hR2)⁻¹ := by
    rw [one_sub_rootOffset_mul_zInf, inv_div]; dsimp only [zInfCoord, xCoord]; rw [inv_div]
    field_simp [ratX_sub_ratC_ne_zero r, ratX_sub_ratC_ne_zero (finsetCenter (rootProper f hR2).1)]
  rw [hEq]
  exact mul_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) (inv_infFactor_mem_ringInf ϖ hϖ f hR2 hr)

private lemma quot_in_ringSm_ext (s : ProperCluster L f) {r : L} (hr : r ∈ (polyRootSetIn L f) \ s.1) :
    ratC (finsetCenter s.1 - r) / (ratX L - ratC r) ∈ ringSm ϖ hϖ f s := by
  have hEq : ratC (finsetCenter s.1 - r) / (ratX L - ratC r) =
      (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s)⁻¹ := by
    rw [one_add_ext_mul_xCoord ϖ hϖ f s (Finset.mem_sdiff.mp hr).2, inv_div]
  rw [hEq]; exact (inv_smFactors_mem_ringSm ϖ hϖ f s).2 r hr

private lemma quot_in_ringSm_prop (s : ProperCluster L f) {r : L} (hr : r ∈ properChildRoots f s) :
    ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) / (ratX L - ratC r) ∈ ringSm ϖ hϖ f s := by
  have hEq : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) / (ratX L - ratC r) =
      (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))⁻¹ := by
    rw [xCoord_sub_rootOffset, inv_div]
  rw [hEq]; exact (inv_smFactors_mem_ringSm ϖ hϖ f s).1 r hr

private lemma quot_in_ringSm_self (s : ProperCluster L f) {r : L} (hr : r ∈ s.1) :
    (ratX L - ratC r) / ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ∈ ringSm ϖ hϖ f s := by
  rw [← xCoord_sub_rootOffset]
  exact sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
    (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f s hr) _)

private lemma quot_in_ringAn_t (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) {r : L} (hr : r ∈ t.1.1) :
    ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1) / (ratX L - ratC r) ∈ ringAn ϖ hϖ f t := by
  have hEq : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1) / (ratX L - ratC r) =
      vCoord ϖ hϖ f t * (1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t)⁻¹ := by
    rw [one_sub_rootOffset_mul_vCoord, inv_div]; dsimp only [vCoord]
    field_simp [ratX_sub_ratC_ne_zero r, ratX_sub_ratC_ne_zero (finsetCenter t.1.1)]
  rw [hEq]
  exact mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    ((inv_anFactors_mem_ringAn ϖ hϖ f t).1 r hr)

private lemma quot_in_ringAn_st (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {r : L} (hr : r ∈ (parentProper f t).1 \ t.1.1) :
    ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) / (ratX L - ratC r) ∈ ringAn ϖ hϖ f t := by
  have hEq : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) / (ratX L - ratC r) =
      (uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)))⁻¹ := by
    rw [uCoord_sub_offset, inv_div]
  rw [hEq]; exact (inv_anFactors_mem_ringAn ϖ hϖ f t).2.1 r hr

private lemma quot_in_ringAn_ext (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {r : L} (hr : r ∈ (polyRootSetIn L f) \ (parentProper f t).1) :
    ratC (finsetCenter t.1.1 - r) / (ratX L - ratC r) ∈ ringAn ϖ hϖ f t := by
  have hEq : ratC (finsetCenter t.1.1 - r) / (ratX L - ratC r) =
      (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t) / (finsetCenter t.1.1 - r)) *
        uCoord ϖ hϖ f t)⁻¹ := by
    rw [one_add_ext_mul_uCoord ϖ hϖ f t (Finset.mem_sdiff.mp hr).2, inv_div]
  rw [hEq]; exact (inv_anFactors_mem_ringAn ϖ hϖ f t).2.2 r hr

private lemma quot_in_ringAn_u (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (ratX L - ratC (finsetCenter t.1.1)) / ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) ∈
      ringAn ϖ hϖ f t :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
private lemma properChildRoots_of_ssubset {s₁ s₂ : ProperCluster L f} (hsub : s₂.1 ⊂ s₁.1)
    {r : L} (hr : r ∈ s₂.1) : r ∈ properChildRoots f s₁ := by
  obtain ⟨t, ht, hrt⟩ := exists_childCluster_mem s₁.2.1 s₁.2.2 ((Finset.ssubset_iff_subset_ne.mp hsub).1 hr)
  have hs2_le_t : s₂.1 ⊆ t := by
    rcases isCluster_dichotomy s₂.2.1 ht.2.1 with h1 | h2 | hdisj
    · exact h1
    · exact (ht.2.2.2 s₂.1 s₂.2.1 h2 hsub).symm ▸ Finset.Subset.refl _
    · exact absurd hdisj (Finset.not_disjoint_iff.mpr ⟨r, hr, hrt⟩)
  exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht.2.1.1, ht⟩,
      s₂.2.2.trans (Finset.card_le_card hs2_le_t)⟩, hrt⟩

/-- Helper: given `A ≤ P`, `B ≤ P`, `IsLocalization.Away h P`, and `(h : F)⁻¹ ∈ A ⊔ B`,
concludes `IsLocalization.Away h (A ⊔ B)`. -/
private lemma sup_isLoc_of_le_and_inv {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    {A B P : Subalgebra R F}
    (hAP : A ≤ P) (hBP : B ≤ P) (h : A) (hne : (h : F) ≠ 0)
    (hloc : let _ : Algebra A P := (Subalgebra.inclusion hAP).toAlgebra; IsLocalization.Away h P)
    (hinv : (h : F)⁻¹ ∈ (A ⊔ B : Subalgebra R F)) :
    let _ : Algebra A (A ⊔ B : Subalgebra R F) := (Subalgebra.inclusion le_sup_left).toAlgebra
    IsLocalization.Away h (A ⊔ B : Subalgebra R F) := by
  refine isLocalization_away_of_adjoin_inv le_sup_left h hne hinv ?_
  let B₀ : Subalgebra A F := Algebra.adjoin A {(h : F)⁻¹}
  let _ : Algebra A P := (Subalgebra.inclusion hAP).toAlgebra
  have hloc' : IsLocalization (Submonoid.powers h) P := hloc
  intro z hz
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := ((isLocalization_iff (Submonoid.powers h) P).mp hloc').2.1 ⟨z, sup_le hAP hBP hz⟩
  have ha' : z * (h : F) ^ n = (a : F) := by
    have h1 := congrArg (Subtype.val : P → F) ha
    rw [Subalgebra.coe_mul] at h1
    change z * ((h ^ n : A) : F) = (a : F) at h1
    rwa [Subalgebra.coe_pow] at h1
  have hEq : z = (a : F) * ((h : F)⁻¹) ^ n := by
    rw [← ha', mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, mul_one]
  change z ∈ B₀
  rw [hEq]
  exact mul_mem (B₀.algebraMap_mem a) (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) n)

/-- Helper for the `ringGen` case of `chartRing_sup_isLoc`. -/
private lemma sup_isLoc_ringGen (hR2 : 2 ≤ (polyRootSetIn L f).card)
    {i j : ChartIdx L f} (hne : i ≠ j)
    (hϖ_inv : ratC ((ϖ : L)⁻¹) ∈ (chartRing ϖ hϖ f hR2 i ⊔ chartRing ϖ hϖ f hR2 j :
      Subalgebra (normRingOfIntegers L) (RatFunc L))) :
    let _ : Algebra (chartRing ϖ hϖ f hR2 i) (chartRing ϖ hϖ f hR2 i ⊔ chartRing ϖ hϖ f hR2 j :
        Subalgebra (normRingOfIntegers L) (RatFunc L)) :=
      (Subalgebra.inclusion le_sup_left).toAlgebra
    IsLocalization.Away (genLocElem ϖ hϖ f hR2 i)
      (chartRing ϖ hϖ f hR2 i ⊔ chartRing ϖ hϖ f hR2 j : Subalgebra (normRingOfIntegers L) (RatFunc L)) := by
  have heq := sup_eq_ringGen_of_varpi_inv_mem ϖ hϖ f hR2 hne hϖ_inv
  have hloc := ringGen_isLoc_chartRing ϖ hϖ f hR2 i
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hne_g : (genLocElem ϖ hϖ f hR2 i : RatFunc L) ≠ 0 := by
    rcases i with _ | s | t
    · exact mul_ne_zero ((map_ne_zero _).mpr hϖ_ne) (inv_ne_zero (div_ne_zero (ratX_sub_ratC_ne_zero _)
        ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))))
    · exact mul_ne_zero ((map_ne_zero _).mpr hϖ_ne) (singFactorSm_ne_zero ϖ hϖ f s)
    · exact (map_ne_zero _).mpr hϖ_ne
  refine sup_isLoc_of_le_and_inv (chartRing_le_ringGen ϖ hϖ f hR2 i)
    (chartRing_le_ringGen ϖ hϖ f hR2 j) (genLocElem ϖ hϖ f hR2 i) hne_g hloc ?_
  rw [heq]
  let _ : Algebra (chartRing ϖ hϖ f hR2 i) (ringGen ϖ f) :=
    (Subalgebra.inclusion (chartRing_le_ringGen ϖ hϖ f hR2 i)).toAlgebra
  have hloc' : IsLocalization (Submonoid.powers (genLocElem ϖ hϖ f hR2 i)) (ringGen ϖ f) := hloc
  obtain ⟨u, hu⟩ := (((isLocalization_iff (Submonoid.powers (genLocElem ϖ hϖ f hR2 i)) (ringGen ϖ f)).mp hloc').1
    ⟨genLocElem ϖ hϖ f hR2 i, Submonoid.mem_powers _⟩).exists_right_inv
  have hu' : (genLocElem ϖ hϖ f hR2 i : RatFunc L) * (u : RatFunc L) = 1 := by
    have h1 := congrArg (Subtype.val : ringGen ϖ f → RatFunc L) hu
    rw [Subalgebra.coe_mul, Subalgebra.coe_one] at h1
    exact h1
  exact inv_eq_of_mul_eq_one_right hu' ▸ u.2

private lemma exists_sup_isLoc_inf (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (j : ChartIdx L f) (hij : (Sum.inl ⟨()⟩ : ChartIdx L f) ≠ j) :
    ∃ h : chartRing ϖ hϖ f hR2 (Sum.inl ⟨()⟩),
      let _ : Algebra (chartRing ϖ hϖ f hR2 (Sum.inl ⟨()⟩))
          (chartRing ϖ hϖ f hR2 (Sum.inl ⟨()⟩) ⊔ chartRing ϖ hϖ f hR2 j :
            Subalgebra (normRingOfIntegers L) (RatFunc L)) :=
        (Subalgebra.inclusion le_sup_left).toAlgebra
      IsLocalization.Away h
        (chartRing ϖ hϖ f hR2 (Sum.inl ⟨()⟩) ⊔ chartRing ϖ hϖ f hR2 j :
          Subalgebra (normRingOfIntegers L) (RatFunc L)) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  rcases j with ⟨⟨⟩⟩ | s₂ | t₂
  · exact absurd rfl hij
  · by_cases hsR : s₂.1 = polyRootSetIn L f
    · have hs_eq : s₂ = rootProper f hR2 := Subtype.ext hsR
      dsimp only [chartRing]
      refine ⟨⟨zInfCoord ϖ hϖ f hR2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩,
        sup_isLoc_of_le_and_inv (ringInf_le_ringPunct ϖ hϖ f hR2)
          (by rw [← hs_eq]; exact ringSm_le_ringPunct ϖ hϖ f s₂) _
          (inv_ne_zero (div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))))
          (ringPunct_isLoc_ringInf ϖ hϖ f hR2) ?_⟩
      change (zInfCoord ϖ hϖ f hR2)⁻¹ ∈ ringInf ϖ hϖ f hR2 ⊔ ringSm ϖ hϖ f s₂
      rw [show (zInfCoord ϖ hϖ f hR2)⁻¹ = xCoord ϖ hϖ f (rootProper f hR2) from inv_inv _, ← hs_eq]
      exact mem_sup_right (Algebra.subset_adjoin (Set.mem_insert _ _))
    · refine ⟨genLocElem ϖ hϖ f hR2 _, sup_isLoc_ringGen ϖ hϖ f hR2 hij ?_⟩
      exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne)
        (norm_varpi_zpow_clusterDepth_lt ϖ hϖ f (s₁ := rootProper f hR2)
          (Finset.ssubset_iff_subset_ne.mpr ⟨s₂.2.1.1, hsR⟩))
        (mem_sup_right (quot_in_ringSm_self ϖ hϖ f s₂ (finsetCenter_mem s₂.2.1.2.1)))
        (mem_sup_left (quot_in_ringInf ϖ hϖ f hR2 (s₂.2.1.1 (finsetCenter_mem s₂.2.1.2.1))))
  · by_cases hpR : (parentProper f t₂).1 = polyRootSetIn L f
    · have hp_eq : parentProper f t₂ = rootProper f hR2 := Subtype.ext hpR
      dsimp only [chartRing]
      refine ⟨⟨zInfCoord ϖ hϖ f hR2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩,
        sup_isLoc_of_le_and_inv (ringInf_le_ringPunct ϖ hϖ f hR2)
          (by rw [← hp_eq]; exact ringAn_le_ringPunct_parent ϖ hϖ f t₂) _
          (inv_ne_zero (div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))))
          (ringPunct_isLoc_ringInf ϖ hϖ f hR2) ?_⟩
      change (zInfCoord ϖ hϖ f hR2)⁻¹ ∈ ringInf ϖ hϖ f hR2 ⊔ ringAn ϖ hϖ f t₂
      have hEq : (zInfCoord ϖ hϖ f hR2)⁻¹ = uCoord ϖ hϖ f t₂ +
          ratC (rootOffset ϖ hϖ f (rootProper f hR2) (finsetCenter t₂.1.1)) := by
        rw [show (zInfCoord ϖ hϖ f hR2)⁻¹ = xCoord ϖ hϖ f (rootProper f hR2) from inv_inv _, ← hp_eq]
        have : uCoord ϖ hϖ f t₂ = xCoord ϖ hϖ f (parentProper f t₂) -
            ratC (rootOffset ϖ hϖ f (parentProper f t₂) (finsetCenter t₂.1.1)) := by
          rw [xCoord_sub_rootOffset]; rfl
        rw [this]; ring
      rw [hEq]
      exact add_mem (mem_sup_right (Algebra.subset_adjoin (Set.mem_insert _ _)))
        (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f (rootProper f hR2)
          (t₂.1.2.1.1 (finsetCenter_mem t₂.1.2.1.2.1))) _)
    · refine ⟨genLocElem ϖ hϖ f hR2 _, sup_isLoc_ringGen ϖ hϖ f hR2 hij ?_⟩
      exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne)
        (norm_varpi_zpow_clusterDepth_lt ϖ hϖ f (s₁ := rootProper f hR2)
          (Finset.ssubset_iff_subset_ne.mpr ⟨(parentProper f t₂).2.1.1, hpR⟩))
        (mem_sup_right (quot_in_ringAn_u ϖ hϖ f t₂))
        (mem_sup_left (quot_in_ringInf ϖ hϖ f hR2 (t₂.1.2.1.1 (finsetCenter_mem t₂.1.2.1.2.1))))

private lemma exists_sup_isLoc_sm (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (s₁ : ProperCluster L f) (j : ChartIdx L f) (hij : (Sum.inr (Sum.inl s₁) : ChartIdx L f) ≠ j) :
    ∃ h : chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inl s₁)),
      let _ : Algebra (chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inl s₁)))
          (chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inl s₁)) ⊔ chartRing ϖ hϖ f hR2 j :
            Subalgebra (normRingOfIntegers L) (RatFunc L)) :=
        (Subalgebra.inclusion le_sup_left).toAlgebra
      IsLocalization.Away h
        (chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inl s₁)) ⊔ chartRing ϖ hϖ f hR2 j :
          Subalgebra (normRingOfIntegers L) (RatFunc L)) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  rcases j with ⟨⟨⟩⟩ | s₂ | t₂
  · by_cases hsR : s₁.1 = polyRootSetIn L f
    · have hs_eq : s₁ = rootProper f hR2 := Subtype.ext hsR
      dsimp only [chartRing]
      refine ⟨singFactorSm ϖ hϖ f s₁,
        sup_isLoc_of_le_and_inv (ringSm_le_ringPunct ϖ hϖ f s₁)
          (by rw [hs_eq]; exact ringInf_le_ringPunct ϖ hϖ f hR2) _
          (singFactorSm_ne_zero ϖ hϖ f s₁) (ringPunct_isLoc_ringSm ϖ hϖ f s₁) ?_⟩
      change (singFactorSm ϖ hϖ f s₁ : RatFunc L)⁻¹ ∈ ringSm ϖ hϖ f s₁ ⊔ ringInf ϖ hϖ f hR2
      dsimp only [singFactorSm]; rw [← Finset.prod_inv_distrib]
      refine prod_mem fun r hr => ?_
      have hEq : (xCoord ϖ hϖ f s₁ - ratC (rootOffset ϖ hϖ f s₁ r))⁻¹ =
          ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (rootProper f hR2)) / (ratX L - ratC r) := by
        rw [hs_eq, xCoord_sub_rootOffset, inv_div]
      rw [hEq]; exact mem_sup_right (quot_in_ringInf ϖ hϖ f hR2 (s₁.2.1.1 (Finset.mem_sdiff.mp hr).1))
    · refine ⟨genLocElem ϖ hϖ f hR2 _, sup_isLoc_ringGen ϖ hϖ f hR2 hij ?_⟩
      exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne)
        (norm_varpi_zpow_clusterDepth_lt ϖ hϖ f (s₁ := rootProper f hR2)
          (Finset.ssubset_iff_subset_ne.mpr ⟨s₁.2.1.1, hsR⟩))
        (mem_sup_left (quot_in_ringSm_self ϖ hϖ f s₁ (finsetCenter_mem s₁.2.1.2.1)))
        (mem_sup_right (quot_in_ringInf ϖ hϖ f hR2 (s₁.2.1.1 (finsetCenter_mem s₁.2.1.2.1))))
  · refine ⟨genLocElem ϖ hϖ f hR2 _, sup_isLoc_ringGen ϖ hϖ f hR2 hij ?_⟩
    have hs_ne : s₁.1 ≠ s₂.1 :=
      fun h => hij (congrArg (fun s => (Sum.inr (Sum.inl s) : ChartIdx L f)) (Subtype.ext h))
    rcases isCluster_dichotomy s₁.2.1 s₂.2.1 with h12 | h21 | hdisj
    · have hss : s₁.1 ⊂ s₂.1 := Finset.ssubset_iff_subset_ne.mpr ⟨h12, hs_ne⟩
      exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne) (norm_varpi_zpow_clusterDepth_lt ϖ hϖ f hss)
        (mem_sup_left (quot_in_ringSm_self ϖ hϖ f s₁ (finsetCenter_mem s₁.2.1.2.1)))
        (mem_sup_right (quot_in_ringSm_prop ϖ hϖ f s₂ (properChildRoots_of_ssubset f hss (finsetCenter_mem s₁.2.1.2.1))))
    · have hss : s₂.1 ⊂ s₁.1 := Finset.ssubset_iff_subset_ne.mpr ⟨h21, hs_ne.symm⟩
      exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne) (norm_varpi_zpow_clusterDepth_lt ϖ hϖ f hss)
        (mem_sup_right (quot_in_ringSm_self ϖ hϖ f s₂ (finsetCenter_mem s₂.2.1.2.1)))
        (mem_sup_left (quot_in_ringSm_prop ϖ hϖ f s₁ (properChildRoots_of_ssubset f hss (finsetCenter_mem s₂.2.1.2.1))))
    · have hr2_not : finsetCenter s₂.1 ∉ s₁.1 :=
        Finset.disjoint_right.mp hdisj (finsetCenter_mem s₂.2.1.2.1)
      have hr1_not : finsetCenter s₁.1 ∉ s₂.1 :=
        Finset.disjoint_left.mp hdisj (finsetCenter_mem s₁.2.1.2.1)
      have hlt : ‖(ϖ : L) ^ clusterDepth ϖ hϖ f s₂‖ < ‖finsetCenter s₁.1 - finsetCenter s₂.1‖ := by
        rw [norm_zpow, norm_varpi_zpow_clusterDepth, norm_sub_rev]
        exact clusterDiam_lt_norm_sub_ext f s₂ (finsetCenter_mem s₂.2.1.2.1)
          (s₁.2.1.1 (finsetCenter_mem s₁.2.1.2.1)) hr1_not
      exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne) hlt
        (mem_sup_right (quot_in_ringSm_self ϖ hϖ f s₂ (finsetCenter_mem s₂.2.1.2.1)))
        (mem_sup_left (quot_in_ringSm_ext ϖ hϖ f s₁ (Finset.mem_sdiff.mpr
          ⟨s₂.2.1.1 (finsetCenter_mem s₂.2.1.2.1), hr2_not⟩)))
  · by_cases hpar : s₁ = parentProper f t₂
    · dsimp only [chartRing]
      refine ⟨singFactorSm ϖ hϖ f s₁,
        sup_isLoc_of_le_and_inv (ringSm_le_ringPunct ϖ hϖ f s₁)
          (by rw [hpar]; exact ringAn_le_ringPunct_parent ϖ hϖ f t₂) _
          (singFactorSm_ne_zero ϖ hϖ f s₁) (ringPunct_isLoc_ringSm ϖ hϖ f s₁) ?_⟩
      change (singFactorSm ϖ hϖ f s₁ : RatFunc L)⁻¹ ∈ ringSm ϖ hϖ f s₁ ⊔ ringAn ϖ hϖ f t₂
      dsimp only [singFactorSm]; rw [← Finset.prod_inv_distrib]
      refine prod_mem fun r hr => ?_
      have hr_not_t2 : r ∉ t₂.1.1 := by
        intro hrt2
        have hch := (mem_singChildRoots_iff f s₁).mp hr
        have hch2 := isChildCluster_clusterParent t₂.1.2.1 t₂.2
        have hpar_eq : s₁.1 = clusterParent (polyRootSetIn L f) t₂.1.1 := congrArg Subtype.val hpar
        rw [hpar_eq] at hch
        have hdisj := clusterChildren_pairwiseDisjoint (polyRootSetIn L f) (clusterParent (polyRootSetIn L f) t₂.1.1)
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch.2.1.1, hch⟩))
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch2.2.1.1, hch2⟩))
          (fun heq => by have := t₂.1.2.2; rw [← heq, Finset.card_singleton] at this; omega)
        exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self r) hrt2
      have hEq : (xCoord ϖ hϖ f s₁ - ratC (rootOffset ϖ hϖ f s₁ r))⁻¹ =
          ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t₂)) / (ratX L - ratC r) := by
        rw [hpar, xCoord_sub_rootOffset, inv_div]
      rw [hEq]
      exact mem_sup_right (quot_in_ringAn_st ϖ hϖ f t₂ (Finset.mem_sdiff.mpr
        ⟨by rw [← hpar]; exact (Finset.mem_sdiff.mp hr).1, hr_not_t2⟩))
    · by_cases hself : s₁ = t₂.1
      · dsimp only [chartRing]
        refine ⟨singFactorSm ϖ hϖ f s₁,
          sup_isLoc_of_le_and_inv (ringSm_le_ringPunct ϖ hϖ f s₁)
            (by rw [hself]; exact ringAn_le_ringPunct_self ϖ hϖ f t₂) _
            (singFactorSm_ne_zero ϖ hϖ f s₁) (ringPunct_isLoc_ringSm ϖ hϖ f s₁) ?_⟩
        change (singFactorSm ϖ hϖ f s₁ : RatFunc L)⁻¹ ∈ ringSm ϖ hϖ f s₁ ⊔ ringAn ϖ hϖ f t₂
        dsimp only [singFactorSm]; rw [← Finset.prod_inv_distrib]
        refine prod_mem fun r hr => ?_
        have hEq : (xCoord ϖ hϖ f s₁ - ratC (rootOffset ϖ hϖ f s₁ r))⁻¹ =
            ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t₂.1) / (ratX L - ratC r) := by
          rw [hself, xCoord_sub_rootOffset, inv_div]
        rw [hEq]
        exact mem_sup_right (quot_in_ringAn_t ϖ hϖ f t₂ (by rw [← hself]; exact (Finset.mem_sdiff.mp hr).1))
      · refine ⟨genLocElem ϖ hϖ f hR2 _, sup_isLoc_ringGen ϖ hϖ f hR2 hij ?_⟩
        let s₂ := parentProper f t₂
        have hs1_ne_t2 : s₁.1 ≠ t₂.1.1 := fun h => hself (Subtype.ext h)
        have hs1_ne_s2 : s₁.1 ≠ s₂.1 := fun h => hpar (Subtype.ext h)
        rcases isCluster_dichotomy s₁.2.1 t₂.1.2.1 with h12 | h21 | hdisj
        · have hss : s₁.1 ⊂ t₂.1.1 := Finset.ssubset_iff_subset_ne.mpr ⟨h12, hs1_ne_t2⟩
          exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne) (norm_varpi_zpow_clusterDepth_lt ϖ hϖ f hss)
            (mem_sup_left (quot_in_ringSm_self ϖ hϖ f s₁ (finsetCenter_mem s₁.2.1.2.1)))
            (mem_sup_right (quot_in_ringAn_t ϖ hϖ f t₂ (h12 (finsetCenter_mem s₁.2.1.2.1))))
        · have hss_s2 : s₂.1 ⊂ s₁.1 := by
            have hch := isChildCluster_clusterParent t₂.1.2.1 t₂.2
            rcases isCluster_dichotomy s₂.2.1 s₁.2.1 with ha | hb | hd
            · exact Finset.ssubset_iff_subset_ne.mpr ⟨ha, hs1_ne_s2.symm⟩
            · exact absurd (hch.2.2.2 s₁.1 s₁.2.1 h21 (Finset.ssubset_iff_subset_ne.mpr ⟨hb, hs1_ne_s2⟩)) hs1_ne_t2
            · exact absurd hd (Finset.not_disjoint_iff.mpr ⟨finsetCenter t₂.1.1,
                (Finset.ssubset_iff_subset_ne.mp hch.2.2.1).1 (finsetCenter_mem t₂.1.2.1.2.1),
                h21 (finsetCenter_mem t₂.1.2.1.2.1)⟩)
          exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne) (norm_varpi_zpow_clusterDepth_lt ϖ hϖ f hss_s2)
            (mem_sup_right (quot_in_ringAn_u ϖ hϖ f t₂))
            (mem_sup_left (quot_in_ringSm_prop ϖ hϖ f s₁
              (properChildRoots_of_ssubset f hss_s2
                ((Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t₂.1.2.1 t₂.2).2.2.1).1
                  (finsetCenter_mem t₂.1.2.1.2.1)))))
        · rcases isCluster_dichotomy s₁.2.1 s₂.2.1 with h1s | hs1 | hdisj_s
          · have hss : s₁.1 ⊂ s₂.1 := Finset.ssubset_iff_subset_ne.mpr ⟨h1s, hs1_ne_s2⟩
            exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne) (norm_varpi_zpow_clusterDepth_lt ϖ hϖ f hss)
              (mem_sup_left (quot_in_ringSm_self ϖ hϖ f s₁ (finsetCenter_mem s₁.2.1.2.1)))
              (mem_sup_right (quot_in_ringAn_st ϖ hϖ f t₂ (Finset.mem_sdiff.mpr
                ⟨h1s (finsetCenter_mem s₁.2.1.2.1),
                  Finset.disjoint_left.mp hdisj (finsetCenter_mem s₁.2.1.2.1)⟩)))
          · exact absurd hdisj (Finset.not_disjoint_iff.mpr ⟨finsetCenter t₂.1.1,
              hs1 ((Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t₂.1.2.1 t₂.2).2.2.1).1
                (finsetCenter_mem t₂.1.2.1.2.1)), finsetCenter_mem t₂.1.2.1.2.1⟩)
          · have hr1_not_s2 : finsetCenter s₁.1 ∉ s₂.1 :=
              Finset.disjoint_left.mp hdisj_s (finsetCenter_mem s₁.2.1.2.1)
            have hrt2_not_s1 : finsetCenter t₂.1.1 ∉ s₁.1 :=
              Finset.disjoint_right.mp hdisj (finsetCenter_mem t₂.1.2.1.2.1)
            have hlt : ‖(ϖ : L) ^ clusterDepth ϖ hϖ f s₁‖ < ‖finsetCenter t₂.1.1 - finsetCenter s₁.1‖ := by
              rw [norm_zpow, norm_varpi_zpow_clusterDepth, norm_sub_rev]
              exact clusterDiam_lt_norm_sub_ext f s₁ (finsetCenter_mem s₁.2.1.2.1)
                (t₂.1.2.1.1 (finsetCenter_mem t₂.1.2.1.2.1)) hrt2_not_s1
            exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne) hlt
              (mem_sup_left (quot_in_ringSm_self ϖ hϖ f s₁ (finsetCenter_mem s₁.2.1.2.1)))
              (mem_sup_right (quot_in_ringAn_ext ϖ hϖ f t₂ (Finset.mem_sdiff.mpr
                ⟨s₁.2.1.1 (finsetCenter_mem s₁.2.1.2.1), hr1_not_s2⟩)))

private lemma exists_sup_isLoc_an_inf (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t₁ : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    ∃ h : chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t₁)),
      let _ : Algebra (chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t₁)))
          (chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t₁)) ⊔ chartRing ϖ hϖ f hR2 (Sum.inl ⟨()⟩) :
            Subalgebra (normRingOfIntegers L) (RatFunc L)) :=
        (Subalgebra.inclusion le_sup_left).toAlgebra
      IsLocalization.Away h
        (chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t₁)) ⊔ chartRing ϖ hϖ f hR2 (Sum.inl ⟨()⟩) :
          Subalgebra (normRingOfIntegers L) (RatFunc L)) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  by_cases hpR : (parentProper f t₁).1 = polyRootSetIn L f
  · have hp_eq : parentProper f t₁ = rootProper f hR2 := Subtype.ext hpR
    dsimp only [chartRing]
    refine ⟨⟨uCoord ϖ hϖ f t₁, Algebra.subset_adjoin (Set.mem_insert _ _)⟩,
      sup_isLoc_of_le_and_inv (ringAn_le_ringPunct_parent ϖ hϖ f t₁)
        (by rw [hp_eq]; exact ringInf_le_ringPunct ϖ hϖ f hR2) _
        (div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)))
        (ringPunct_parent_isLoc_ringAn ϖ hϖ f t₁) ?_⟩
    change (uCoord ϖ hϖ f t₁)⁻¹ ∈ ringAn ϖ hϖ f t₁ ⊔ ringInf ϖ hϖ f hR2
    have hEq : (uCoord ϖ hϖ f t₁)⁻¹ =
        ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (rootProper f hR2)) / (ratX L - ratC (finsetCenter t₁.1.1)) := by
      dsimp only [uCoord]; rw [hp_eq, inv_div]
    rw [hEq]; exact mem_sup_right (quot_in_ringInf ϖ hϖ f hR2 (t₁.1.2.1.1 (finsetCenter_mem t₁.1.2.1.2.1)))
  · refine ⟨genLocElem ϖ hϖ f hR2 _, sup_isLoc_ringGen ϖ hϖ f hR2 (by simp) ?_⟩
    exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne)
      (norm_varpi_zpow_clusterDepth_lt ϖ hϖ f (s₁ := rootProper f hR2)
        (Finset.ssubset_iff_subset_ne.mpr ⟨(parentProper f t₁).2.1.1, hpR⟩))
      (mem_sup_left (quot_in_ringAn_u ϖ hϖ f t₁))
      (mem_sup_right (quot_in_ringInf ϖ hϖ f hR2 (t₁.1.2.1.1 (finsetCenter_mem t₁.1.2.1.2.1))))

private lemma exists_sup_isLoc_an_sm (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t₁ : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (s₂ : ProperCluster L f) :
    ∃ h : chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t₁)),
      let _ : Algebra (chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t₁)))
          (chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t₁)) ⊔ chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inl s₂)) :
            Subalgebra (normRingOfIntegers L) (RatFunc L)) :=
        (Subalgebra.inclusion le_sup_left).toAlgebra
      IsLocalization.Away h
        (chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t₁)) ⊔ chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inl s₂)) :
          Subalgebra (normRingOfIntegers L) (RatFunc L)) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  by_cases hpar : s₂ = parentProper f t₁
  · dsimp only [chartRing]
    refine ⟨⟨uCoord ϖ hϖ f t₁, Algebra.subset_adjoin (Set.mem_insert _ _)⟩,
      sup_isLoc_of_le_and_inv (ringAn_le_ringPunct_parent ϖ hϖ f t₁)
        (by rw [← hpar]; exact ringSm_le_ringPunct ϖ hϖ f s₂) _
        (div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)))
        (ringPunct_parent_isLoc_ringAn ϖ hϖ f t₁) ?_⟩
    change (uCoord ϖ hϖ f t₁)⁻¹ ∈ ringAn ϖ hϖ f t₁ ⊔ ringSm ϖ hϖ f s₂
    have hEq : (uCoord ϖ hϖ f t₁)⁻¹ =
        ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s₂) / (ratX L - ratC (finsetCenter t₁.1.1)) := by
      dsimp only [uCoord]; rw [hpar, inv_div]
    rw [hEq]
    have hss : t₁.1.1 ⊂ s₂.1 := by rw [hpar]; exact (isChildCluster_clusterParent t₁.1.2.1 t₁.2).2.2.1
    exact mem_sup_right (quot_in_ringSm_prop ϖ hϖ f s₂
      (properChildRoots_of_ssubset f hss (finsetCenter_mem t₁.1.2.1.2.1)))
  · by_cases hself : s₂ = t₁.1
    · dsimp only [chartRing]
      refine ⟨⟨vCoord ϖ hϖ f t₁, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩,
        sup_isLoc_of_le_and_inv (ringAn_le_ringPunct_self ϖ hϖ f t₁)
          (by rw [← hself]; exact ringSm_le_ringPunct ϖ hϖ f s₂) _
          (div_ne_zero ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)) (ratX_sub_ratC_ne_zero _))
          (ringPunct_self_isLoc_ringAn ϖ hϖ f t₁) ?_⟩
      change (vCoord ϖ hϖ f t₁)⁻¹ ∈ ringAn ϖ hϖ f t₁ ⊔ ringSm ϖ hϖ f s₂
      have hEq : (vCoord ϖ hϖ f t₁)⁻¹ = xCoord ϖ hϖ f s₂ := by
        dsimp only [vCoord, xCoord]; rw [hself, inv_div]
      rw [hEq]; exact mem_sup_right (Algebra.subset_adjoin (Set.mem_insert _ _))
    · refine ⟨genLocElem ϖ hϖ f hR2 _, sup_isLoc_ringGen ϖ hϖ f hR2 (by simp) ?_⟩
      let s₁ := parentProper f t₁
      have hs2_ne_t1 : s₂.1 ≠ t₁.1.1 := fun h => hself (Subtype.ext h)
      have hs2_ne_s1 : s₂.1 ≠ s₁.1 := fun h => hpar (Subtype.ext h)
      rcases isCluster_dichotomy s₂.2.1 t₁.1.2.1 with h21 | h12 | hdisj
      · have hss : s₂.1 ⊂ t₁.1.1 := Finset.ssubset_iff_subset_ne.mpr ⟨h21, hs2_ne_t1⟩
        exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne) (norm_varpi_zpow_clusterDepth_lt ϖ hϖ f hss)
          (mem_sup_right (quot_in_ringSm_self ϖ hϖ f s₂ (finsetCenter_mem s₂.2.1.2.1)))
          (mem_sup_left (quot_in_ringAn_t ϖ hϖ f t₁ (h21 (finsetCenter_mem s₂.2.1.2.1))))
      · have hss_s1 : s₁.1 ⊂ s₂.1 := by
          have hch := isChildCluster_clusterParent t₁.1.2.1 t₁.2
          rcases isCluster_dichotomy s₁.2.1 s₂.2.1 with ha | hb | hd
          · exact Finset.ssubset_iff_subset_ne.mpr ⟨ha, hs2_ne_s1.symm⟩
          · exact absurd (hch.2.2.2 s₂.1 s₂.2.1 h12 (Finset.ssubset_iff_subset_ne.mpr ⟨hb, hs2_ne_s1⟩)) hs2_ne_t1
          · exact absurd hd (Finset.not_disjoint_iff.mpr ⟨finsetCenter t₁.1.1,
              (Finset.ssubset_iff_subset_ne.mp hch.2.2.1).1 (finsetCenter_mem t₁.1.2.1.2.1),
              h12 (finsetCenter_mem t₁.1.2.1.2.1)⟩)
        exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne) (norm_varpi_zpow_clusterDepth_lt ϖ hϖ f hss_s1)
          (mem_sup_left (quot_in_ringAn_u ϖ hϖ f t₁))
          (mem_sup_right (quot_in_ringSm_prop ϖ hϖ f s₂
            (properChildRoots_of_ssubset f hss_s1
              ((Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t₁.1.2.1 t₁.2).2.2.1).1
                (finsetCenter_mem t₁.1.2.1.2.1)))))
      · rcases isCluster_dichotomy s₂.2.1 s₁.2.1 with h2s | hs2 | hdisj_s
        · have hss : s₂.1 ⊂ s₁.1 := Finset.ssubset_iff_subset_ne.mpr ⟨h2s, hs2_ne_s1⟩
          exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne) (norm_varpi_zpow_clusterDepth_lt ϖ hϖ f hss)
            (mem_sup_right (quot_in_ringSm_self ϖ hϖ f s₂ (finsetCenter_mem s₂.2.1.2.1)))
            (mem_sup_left (quot_in_ringAn_st ϖ hϖ f t₁ (Finset.mem_sdiff.mpr
              ⟨h2s (finsetCenter_mem s₂.2.1.2.1),
                Finset.disjoint_left.mp hdisj (finsetCenter_mem s₂.2.1.2.1)⟩)))
        · exact absurd hdisj (Finset.not_disjoint_iff.mpr ⟨finsetCenter t₁.1.1,
            hs2 ((Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t₁.1.2.1 t₁.2).2.2.1).1
              (finsetCenter_mem t₁.1.2.1.2.1)), finsetCenter_mem t₁.1.2.1.2.1⟩)
        · have hr2_not_s1 : finsetCenter s₂.1 ∉ s₁.1 :=
            Finset.disjoint_left.mp hdisj_s (finsetCenter_mem s₂.2.1.2.1)
          have hrt1_not_s2 : finsetCenter t₁.1.1 ∉ s₂.1 :=
            Finset.disjoint_right.mp hdisj (finsetCenter_mem t₁.1.2.1.2.1)
          have hlt : ‖(ϖ : L) ^ clusterDepth ϖ hϖ f s₂‖ < ‖finsetCenter t₁.1.1 - finsetCenter s₂.1‖ := by
            rw [norm_zpow, norm_varpi_zpow_clusterDepth, norm_sub_rev]
            exact clusterDiam_lt_norm_sub_ext f s₂ (finsetCenter_mem s₂.2.1.2.1)
              (t₁.1.2.1.1 (finsetCenter_mem t₁.1.2.1.2.1)) hrt1_not_s2
          exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne) hlt
            (mem_sup_right (quot_in_ringSm_self ϖ hϖ f s₂ (finsetCenter_mem s₂.2.1.2.1)))
            (mem_sup_left (quot_in_ringAn_ext ϖ hϖ f t₁ (Finset.mem_sdiff.mpr
              ⟨s₂.2.1.1 (finsetCenter_mem s₂.2.1.2.1), hr2_not_s1⟩)))

private lemma exists_sup_isLoc_an_an (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t₁ t₂ : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (hij : (Sum.inr (Sum.inr t₁) : ChartIdx L f) ≠ Sum.inr (Sum.inr t₂)) :
    ∃ h : chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t₁)),
      let _ : Algebra (chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t₁)))
          (chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t₁)) ⊔ chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t₂)) :
            Subalgebra (normRingOfIntegers L) (RatFunc L)) :=
        (Subalgebra.inclusion le_sup_left).toAlgebra
      IsLocalization.Away h
        (chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t₁)) ⊔ chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t₂)) :
          Subalgebra (normRingOfIntegers L) (RatFunc L)) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have ht_ne : t₁.1.1 ≠ t₂.1.1 :=
    fun h => hij (congrArg (fun t => (Sum.inr (Sum.inr t) : ChartIdx L f)) (Subtype.ext (Subtype.ext h)))
  by_cases hsib : parentProper f t₁ = parentProper f t₂
  · dsimp only [chartRing]
    refine ⟨⟨uCoord ϖ hϖ f t₁, Algebra.subset_adjoin (Set.mem_insert _ _)⟩,
      sup_isLoc_of_le_and_inv (ringAn_le_ringPunct_parent ϖ hϖ f t₁)
        (by rw [hsib]; exact ringAn_le_ringPunct_parent ϖ hϖ f t₂) _
        (div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)))
        (ringPunct_parent_isLoc_ringAn ϖ hϖ f t₁) ?_⟩
    change (uCoord ϖ hϖ f t₁)⁻¹ ∈ ringAn ϖ hϖ f t₁ ⊔ ringAn ϖ hϖ f t₂
    have hdisj := clusterChildren_pairwiseDisjoint (polyRootSetIn L f) (parentProper f t₁).1
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr t₁.1.2.1.1, isChildCluster_clusterParent t₁.1.2.1 t₁.2⟩))
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr t₂.1.2.1.1,
        by rw [hsib]; exact isChildCluster_clusterParent t₂.1.2.1 t₂.2⟩))
      ht_ne
    have hEq : (uCoord ϖ hϖ f t₁)⁻¹ =
        ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t₂)) / (ratX L - ratC (finsetCenter t₁.1.1)) := by
      dsimp only [uCoord]; rw [hsib, inv_div]
    rw [hEq]
    have hmem_t1 : finsetCenter t₁.1.1 ∈ (parentProper f t₂).1 := by
      rw [← hsib]
      exact (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t₁.1.2.1 t₁.2).2.2.1).1
        (finsetCenter_mem t₁.1.2.1.2.1)
    exact mem_sup_right (quot_in_ringAn_st ϖ hϖ f t₂ (Finset.mem_sdiff.mpr
      ⟨hmem_t1, Finset.disjoint_left.mp hdisj (finsetCenter_mem t₁.1.2.1.2.1)⟩))
  · by_cases hpc12 : parentProper f t₂ = t₁.1
    · dsimp only [chartRing]
      refine ⟨⟨vCoord ϖ hϖ f t₁, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩,
        sup_isLoc_of_le_and_inv (ringAn_le_ringPunct_self ϖ hϖ f t₁)
          (by rw [← hpc12]; exact ringAn_le_ringPunct_parent ϖ hϖ f t₂) _
          (div_ne_zero ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)) (ratX_sub_ratC_ne_zero _))
          (ringPunct_self_isLoc_ringAn ϖ hϖ f t₁) ?_⟩
      change (vCoord ϖ hϖ f t₁)⁻¹ ∈ ringAn ϖ hϖ f t₁ ⊔ ringAn ϖ hϖ f t₂
      have hEq : (vCoord ϖ hϖ f t₁)⁻¹ = uCoord ϖ hϖ f t₂ +
          ratC (rootOffset ϖ hϖ f t₁.1 (finsetCenter t₂.1.1)) := by
        dsimp only [vCoord, uCoord, rootOffset]
        rw [hpc12, inv_div, map_div₀, map_sub, ← add_div]
        congr 1; ring
      rw [hEq]
      have hmem_t2 : finsetCenter t₂.1.1 ∈ t₁.1.1 := by
        rw [← hpc12]
        exact (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t₂.1.2.1 t₂.2).2.2.1).1
          (finsetCenter_mem t₂.1.2.1.2.1)
      exact add_mem (mem_sup_right (Algebra.subset_adjoin (Set.mem_insert _ _)))
        (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f t₁.1 hmem_t2) _)
    · by_cases hpc21 : parentProper f t₁ = t₂.1
      · dsimp only [chartRing]
        refine ⟨⟨uCoord ϖ hϖ f t₁, Algebra.subset_adjoin (Set.mem_insert _ _)⟩,
          sup_isLoc_of_le_and_inv (ringAn_le_ringPunct_parent ϖ hϖ f t₁)
            (by rw [hpc21]; exact ringAn_le_ringPunct_self ϖ hϖ f t₂) _
            (div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)))
            (ringPunct_parent_isLoc_ringAn ϖ hϖ f t₁) ?_⟩
        change (uCoord ϖ hϖ f t₁)⁻¹ ∈ ringAn ϖ hϖ f t₁ ⊔ ringAn ϖ hϖ f t₂
        have hEq : (uCoord ϖ hϖ f t₁)⁻¹ =
            ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t₂.1) / (ratX L - ratC (finsetCenter t₁.1.1)) := by
          dsimp only [uCoord]; rw [hpc21, inv_div]
        rw [hEq]
        have hmem_t1' : finsetCenter t₁.1.1 ∈ t₂.1.1 := by
          rw [← hpc21]
          exact (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t₁.1.2.1 t₁.2).2.2.1).1
            (finsetCenter_mem t₁.1.2.1.2.1)
        exact mem_sup_right (quot_in_ringAn_t ϖ hϖ f t₂ hmem_t1')
      · refine ⟨genLocElem ϖ hϖ f hR2 _, sup_isLoc_ringGen ϖ hϖ f hR2 hij ?_⟩
        let s₁ := parentProper f t₁
        let s₂ := parentProper f t₂
        have hs12_ne : s₁.1 ≠ s₂.1 := fun h => hsib (Subtype.ext h)
        have hs2_ne_t1 : s₂.1 ≠ t₁.1.1 := fun h => hpc12 (Subtype.ext h)
        have hs1_ne_t2 : s₁.1 ≠ t₂.1.1 := fun h => hpc21 (Subtype.ext h)
        rcases isCluster_dichotomy t₁.1.2.1 t₂.1.2.1 with h12 | h21 | hdisj
        · have hss : s₁.1 ⊂ t₂.1.1 := by
            have hch := isChildCluster_clusterParent t₁.1.2.1 t₁.2
            rcases isCluster_dichotomy s₁.2.1 t₂.1.2.1 with ha | hb | hd
            · exact Finset.ssubset_iff_subset_ne.mpr ⟨ha, hs1_ne_t2⟩
            · exact absurd (hch.2.2.2 t₂.1.1 t₂.1.2.1 h12 (Finset.ssubset_iff_subset_ne.mpr ⟨hb, hs1_ne_t2.symm⟩)) ht_ne.symm
            · exact absurd hd (Finset.not_disjoint_iff.mpr ⟨finsetCenter t₁.1.1,
                (Finset.ssubset_iff_subset_ne.mp hch.2.2.1).1 (finsetCenter_mem t₁.1.2.1.2.1),
                h12 (finsetCenter_mem t₁.1.2.1.2.1)⟩)
          exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne) (norm_varpi_zpow_clusterDepth_lt ϖ hϖ f hss)
            (mem_sup_left (quot_in_ringAn_u ϖ hϖ f t₁))
            (mem_sup_right (quot_in_ringAn_t ϖ hϖ f t₂ (h12 (finsetCenter_mem t₁.1.2.1.2.1))))
        · have hss : s₂.1 ⊂ t₁.1.1 := by
            have hch := isChildCluster_clusterParent t₂.1.2.1 t₂.2
            rcases isCluster_dichotomy s₂.2.1 t₁.1.2.1 with ha | hb | hd
            · exact Finset.ssubset_iff_subset_ne.mpr ⟨ha, hs2_ne_t1⟩
            · exact absurd (hch.2.2.2 t₁.1.1 t₁.1.2.1 h21 (Finset.ssubset_iff_subset_ne.mpr ⟨hb, hs2_ne_t1.symm⟩)) ht_ne
            · exact absurd hd (Finset.not_disjoint_iff.mpr ⟨finsetCenter t₂.1.1,
                (Finset.ssubset_iff_subset_ne.mp hch.2.2.1).1 (finsetCenter_mem t₂.1.2.1.2.1),
                h21 (finsetCenter_mem t₂.1.2.1.2.1)⟩)
          exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne) (norm_varpi_zpow_clusterDepth_lt ϖ hϖ f hss)
            (mem_sup_right (quot_in_ringAn_u ϖ hϖ f t₂))
            (mem_sup_left (quot_in_ringAn_t ϖ hϖ f t₁ (h21 (finsetCenter_mem t₂.1.2.1.2.1))))
        · rcases isCluster_dichotomy s₁.2.1 s₂.2.1 with h1s | h2s | hdisj_s
          · have hss : s₁.1 ⊂ s₂.1 := Finset.ssubset_iff_subset_ne.mpr ⟨h1s, hs12_ne⟩
            exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne) (norm_varpi_zpow_clusterDepth_lt ϖ hϖ f hss)
              (mem_sup_left (quot_in_ringAn_u ϖ hϖ f t₁))
              (mem_sup_right (quot_in_ringAn_st ϖ hϖ f t₂ (Finset.mem_sdiff.mpr
                ⟨h1s ((Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t₁.1.2.1 t₁.2).2.2.1).1
                  (finsetCenter_mem t₁.1.2.1.2.1)),
                  Finset.disjoint_left.mp hdisj (finsetCenter_mem t₁.1.2.1.2.1)⟩)))
          · have hss : s₂.1 ⊂ s₁.1 := Finset.ssubset_iff_subset_ne.mpr ⟨h2s, hs12_ne.symm⟩
            exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne) (norm_varpi_zpow_clusterDepth_lt ϖ hϖ f hss)
              (mem_sup_right (quot_in_ringAn_u ϖ hϖ f t₂))
              (mem_sup_left (quot_in_ringAn_st ϖ hϖ f t₁ (Finset.mem_sdiff.mpr
                ⟨h2s ((Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t₂.1.2.1 t₂.2).2.2.1).1
                  (finsetCenter_mem t₂.1.2.1.2.1)),
                  Finset.disjoint_right.mp hdisj (finsetCenter_mem t₂.1.2.1.2.1)⟩)))
          · have hrt1_s1 : finsetCenter t₁.1.1 ∈ s₁.1 :=
              (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t₁.1.2.1 t₁.2).2.2.1).1
                (finsetCenter_mem t₁.1.2.1.2.1)
            have hrt2_s2 : finsetCenter t₂.1.1 ∈ s₂.1 :=
              (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t₂.1.2.1 t₂.2).2.2.1).1
                (finsetCenter_mem t₂.1.2.1.2.1)
            have hlt : ‖(ϖ : L) ^ clusterDepth ϖ hϖ f s₁‖ < ‖finsetCenter t₂.1.1 - finsetCenter t₁.1.1‖ := by
              rw [norm_zpow, norm_varpi_zpow_clusterDepth, norm_sub_rev]
              exact clusterDiam_lt_norm_sub_ext f s₁ hrt1_s1 (s₂.2.1.1 hrt2_s2)
                (Finset.disjoint_right.mp hdisj_s hrt2_s2)
            exact varpi_inv_of_quot_pair ϖ hϖ (zpow_ne_zero _ hϖ_ne) hlt
              (mem_sup_left (quot_in_ringAn_u ϖ hϖ f t₁))
              (mem_sup_right (quot_in_ringAn_ext ϖ hϖ f t₂ (Finset.mem_sdiff.mpr
                ⟨s₁.2.1.1 hrt1_s1, Finset.disjoint_left.mp hdisj_s hrt1_s1⟩)))

/-- **Pairwise overlap theorem**: for ALL `i j : ChartIdx L f`, `chartRing i ⊔ chartRing j` is
a principal localization of `chartRing i`. -/
theorem exists_chartRing_sup_isLoc (hR2 : 2 ≤ (polyRootSetIn L f).card) (i j : ChartIdx L f) :
    ∃ h : chartRing ϖ hϖ f hR2 i,
      let _ : Algebra (chartRing ϖ hϖ f hR2 i) (chartRing ϖ hϖ f hR2 i ⊔ chartRing ϖ hϖ f hR2 j :
          Subalgebra (normRingOfIntegers L) (RatFunc L)) :=
        (Subalgebra.inclusion le_sup_left).toAlgebra
      IsLocalization.Away h (chartRing ϖ hϖ f hR2 i ⊔ chartRing ϖ hϖ f hR2 j :
        Subalgebra (normRingOfIntegers L) (RatFunc L)) := by
  by_cases hij : i = j
  · subst hij
    refine ⟨1, ?_⟩
    refine isLocalization_away_of_adjoin_inv le_sup_left 1 one_ne_zero (by simp) ?_
    let B₀ : Subalgebra (chartRing ϖ hϖ f hR2 i) (RatFunc L) :=
      Algebra.adjoin (chartRing ϖ hϖ f hR2 i) {((1 : chartRing ϖ hϖ f hR2 i) : RatFunc L)⁻¹}
    intro x hx
    rw [sup_idem] at hx
    exact (B₀.algebraMap_mem ⟨x, hx⟩ : x ∈ B₀)
  rcases i with ⟨⟨⟩⟩ | s₁ | t₁
  · exact exists_sup_isLoc_inf ϖ hϖ f hR2 j hij
  · exact exists_sup_isLoc_sm ϖ hϖ f hR2 s₁ j hij
  · rcases j with ⟨⟨⟩⟩ | s₂ | t₂
    · exact exists_sup_isLoc_an_inf ϖ hϖ f hR2 t₁
    · exact exists_sup_isLoc_an_sm ϖ hϖ f hR2 t₁ s₂
    · exact exists_sup_isLoc_an_an ϖ hϖ f hR2 t₁ t₂ hij

/-! ### Gluing the Cluster-Tree Model `ℳ` of `ℙ¹_L` -/

/-- `SubringGlueData` for the cluster-tree model `ℳ` of `ℙ¹_L`. -/
def clusterModelGlueData (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    SubringGlueData (normRingOfIntegers L) (RatFunc L) where
  J := ChartIdx L f
  A := chartRing ϖ hϖ f hR2
  loc i j := (exists_chartRing_sup_isLoc ϖ hϖ f hR2 i j).choose
  isLoc i j := (exists_chartRing_sup_isLoc ϖ hϖ f hR2 i j).choose_spec

/-- The glued cluster-tree model `ℳ → Spec 𝒪_L` of `ℙ¹_L`. -/
abbrev clusterModel (hR2 : 2 ≤ (polyRootSetIn L f).card) : Scheme.{u} :=
  (clusterModelGlueData ϖ hϖ f hR2).glued

/-- Structure morphism `ℳ ⟶ Spec 𝒪_L`. -/
abbrev clusterModelStr (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    clusterModel ϖ hϖ f hR2 ⟶ Spec (.of (normRingOfIntegers L)) :=
  (clusterModelGlueData ϖ hϖ f hR2).str

instance clusterModelStr_isSeparated (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    IsSeparated (clusterModelStr ϖ hϖ f hR2) :=
  (clusterModelGlueData ϖ hϖ f hR2).isSeparated_str

instance clusterModelStr_quasiCompact (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    QuasiCompact (clusterModelStr ϖ hϖ f hR2) := by
  have _ : Finite (clusterModelGlueData ϖ hϖ f hR2).J := inferInstanceAs (Finite (ChartIdx L f))
  exact (clusterModelGlueData ϖ hϖ f hR2).quasiCompact_str

instance clusterModelStr_locallyOfFiniteType (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    LocallyOfFiniteType (clusterModelStr ϖ hϖ f hR2) :=
  (clusterModelGlueData ϖ hϖ f hR2).locallyOfFiniteType_str (chartRing_finiteType ϖ hϖ f hR2)

instance clusterModelStr_flat (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    Flat (clusterModelStr ϖ hϖ f hR2) :=
  (clusterModelGlueData ϖ hϖ f hR2).flat_str (fun a b hab => Subtype.ext <| by
    have : ratC (a : L) = ratC (b : L) := hab
    exact RatFunc.C_injective this)

end PairwiseOverlaps

section GaloisAction

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])

private lemma gluedAut_congr {R F : Type u} [CommRing R] [CommRing F] [Algebra R F]
    (D : SubringGlueData R F) {τ₁ τ₂ : F ≃+* F} {π₁ π₂ : D.J ≃ D.J}
    (hτ : τ₁ = τ₂) (hπ : π₁ = π₂)
    (h₁ : ∀ i : D.J, ∀ x : F, x ∈ D.A (π₁ i) ↔ τ₁ x ∈ D.A i)
    (h₂ : ∀ i : D.J, ∀ x : F, x ∈ D.A (π₂ i) ↔ τ₂ x ∈ D.A i) :
    D.gluedAut τ₁ π₁ h₁ = D.gluedAut τ₂ π₂ h₂ := by
  subst hτ; subst hπ; rfl

/-- Contravariant Galois automorphism `clusterModelAut σ : ℳ ≅ ℳ`. -/
def clusterModelAut (hR2 : 2 ≤ (polyRootSetIn L f).card) (σ : L ≃ₐ[K] L) :
    clusterModel ϖ hϖ f hR2 ≅ clusterModel ϖ hϖ f hR2 :=
  (clusterModelGlueData ϖ hϖ f hR2).gluedAut (galRatFunc σ⁻¹) (chartIdxEquiv f σ)
    (chartRing_galois_iff ϖ hϖ f hR2 σ)

lemma clusterModelAut_one (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    clusterModelAut ϖ hϖ f hR2 1 = Iso.refl _ := by
  dsimp only [clusterModelAut]
  have h1 : galRatFunc (1⁻¹ : L ≃ₐ[K] L) = RingEquiv.refl (RatFunc L) := by
    rw [inv_one]; exact galRatFunc_one
  have h2 : chartIdxEquiv (L := L) f 1 = Equiv.refl _ := chartIdxEquiv_one f
  exact (gluedAut_congr (clusterModelGlueData ϖ hϖ f hR2) h1 h2 _ (fun _ _ => Iff.rfl)).trans
    (clusterModelGlueData ϖ hϖ f hR2).gluedAut_one

lemma clusterModelAut_mul (hR2 : 2 ≤ (polyRootSetIn L f).card) (σ τ : L ≃ₐ[K] L) :
    clusterModelAut ϖ hϖ f hR2 (σ * τ) =
      clusterModelAut ϖ hϖ f hR2 τ ≪≫ clusterModelAut ϖ hϖ f hR2 σ := by
  dsimp only [clusterModelAut]
  have h1 : galRatFunc (σ * τ)⁻¹ = (galRatFunc σ⁻¹).trans (galRatFunc τ⁻¹) := by
    rw [mul_inv_rev, galRatFunc_mul]
  have h2 : chartIdxEquiv (L := L) f (σ * τ) = (chartIdxEquiv f τ).trans (chartIdxEquiv f σ) :=
    chartIdxEquiv_mul f σ τ
  have h12 : ∀ (i : ChartIdx L f) (x : RatFunc L),
      x ∈ chartRing ϖ hϖ f hR2 (((chartIdxEquiv f τ).trans (chartIdxEquiv f σ)) i) ↔
        ((galRatFunc σ⁻¹).trans (galRatFunc τ⁻¹)) x ∈ chartRing ϖ hϖ f hR2 i := by
    intro i x
    have := chartRing_galois_iff ϖ hϖ f hR2 (σ * τ) i x
    rwa [h2, h1] at this
  exact (gluedAut_congr (clusterModelGlueData ϖ hϖ f hR2) h1 h2 _ h12).trans
    ((clusterModelGlueData ϖ hϖ f hR2).gluedAut_mul (galRatFunc σ⁻¹) (galRatFunc τ⁻¹)
      (chartIdxEquiv f σ) (chartIdxEquiv f τ)
      (chartRing_galois_iff ϖ hϖ f hR2 σ) (chartRing_galois_iff ϖ hϖ f hR2 τ) h12)

lemma clusterModelAut_str (hR2 : 2 ≤ (polyRootSetIn L f).card) (σ : L ≃ₐ[K] L) :
    (clusterModelAut ϖ hϖ f hR2 σ).hom ≫ clusterModelStr ϖ hϖ f hR2 =
      clusterModelStr ϖ hϖ f hR2 ≫ Spec.map (CommRingCat.ofHom (galRingEquiv σ⁻¹).toRingHom) :=
  (clusterModelGlueData ϖ hϖ f hR2).gluedAut_str _ _ _ (galRingEquiv σ⁻¹)
    (galRatFunc_algebraMap_int σ⁻¹)

end GaloisAction

end SimplyBranched.Conductors.DDMM
