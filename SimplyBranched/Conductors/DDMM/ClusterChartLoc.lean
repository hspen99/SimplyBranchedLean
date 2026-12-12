/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterChartRings

/-!
# Base Localizations of Cluster-Tree Chart Rings

Proves:
1. Base localizations of `ringInf`, `ringSm s`, `ringAn t` onto `ringPunct s` and `ringGen`.
2. Pairwise overlap theorem: for every `i j : ChartIdx L f`, `chartRing i ⊔ chartRing j` is a
   principal localization of `chartRing i` (equal to `chartRing i`, some `ringPunct s`, or `ringGen`).
3. Constructs `clusterModelGlueData`, `clusterModel` (`ℳ`), `clusterModelStr`, and contravariant
   contravariant Galois automorphisms `clusterModelAut σ : ℳ ≅ ℳ`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u

section Overlaps

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)}
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])

include hϖ in
lemma ratC_mem_ringGen (a : L) : ratC a ∈ ringGen ϖ f := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  by_cases ha : a = 0
  · rw [ha, map_zero]; exact zero_mem _
  · by_cases hle : ‖a‖ ≤ 1
    · exact ratC_mem_of_norm_le_one hle _
    · let n := idealValDVR (normRingOfIntegers L)
        (Ideal.span {(⟨a⁻¹, mem_normRingOfIntegers_iff.mpr (by
          rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hle)))⟩ : normRingOfIntegers L)})
        (Ideal.span_singleton_eq_bot.not.mpr fun h0 => inv_ne_zero ha (congrArg Subtype.val h0))
      have ha_norm : ‖a * (ϖ : L) ^ n‖ = 1 := by
        have h1 := norm_eq_norm_varpi_zpow ϖ hϖ ha
        dsimp only [valOfNonzero] at h1
        rw [dite_eq_right hle, zpow_neg, zpow_natCast] at h1
        rw [norm_mul, h1, norm_pow, inv_mul_cancel₀ (pow_ne_zero n (norm_ne_zero_iff.mpr hϖ_ne))]
      have hmem1 : ratC (a * (ϖ : L) ^ n) ∈ ringGen ϖ f := ratC_mem_of_norm_le_one ha_norm.le _
      have hmem2 : ratC ((ϖ : L)⁻¹) ^ n ∈ ringGen ϖ f :=
        pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) n
      have hEq : ratC a = ratC (a * (ϖ : L) ^ n) * ratC ((ϖ : L)⁻¹) ^ n := by
        rw [← map_pow, ← map_mul]; congr 1
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hϖ_ne, one_pow, mul_one]
      rw [hEq]; exact mul_mem hmem1 hmem2

include hϖ in
lemma inv_ratX_sub_mem_ringGen {r : L} (hr : r ∈ polyRootSetIn L f) :
    (ratX L - ratC r)⁻¹ ∈ ringGen ϖ f := by
  have hdinv : (denomGen (L := L) f)⁻¹ ∈ ringGen ϖ f :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hprod : denomGen (L := L) f =
      (ratX L - ratC r) * ∏ r' ∈ (polyRootSetIn L f).erase r, (ratX L - ratC r') :=
    (Finset.mul_prod_erase (polyRootSetIn L f) (fun r' => ratX L - ratC r') hr).symm
  have hrest_ne : ∏ r' ∈ (polyRootSetIn L f).erase r, (ratX L - ratC r') ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r' _ => ratX_sub_ratC_ne_zero r'
  have hEq : (ratX L - ratC r)⁻¹ =
      (∏ r' ∈ (polyRootSetIn L f).erase r, (ratX L - ratC r')) * (denomGen (L := L) f)⁻¹ := by
    rw [hprod, mul_inv, mul_left_comm, mul_inv_cancel₀ hrest_ne, mul_one]
  rw [hEq]
  exact mul_mem (prod_mem fun r' _ =>
    sub_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (ratC_mem_ringGen ϖ hϖ f r')) hdinv

include hϖ in
lemma ratC_mem_of_varpi_inv_mem {B : Subalgebra (normRingOfIntegers L) (RatFunc L)}
    (hinv : ratC ((ϖ : L)⁻¹) ∈ B) (a : L) : ratC a ∈ B := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  by_cases ha : a = 0
  · rw [ha, map_zero]; exact zero_mem _
  · by_cases hle : ‖a‖ ≤ 1
    · exact ratC_mem_of_norm_le_one hle _
    · let n := idealValDVR (normRingOfIntegers L)
        (Ideal.span {(⟨a⁻¹, mem_normRingOfIntegers_iff.mpr (by
          rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hle)))⟩ : normRingOfIntegers L)})
        (Ideal.span_singleton_eq_bot.not.mpr fun h0 => inv_ne_zero ha (congrArg Subtype.val h0))
      have ha_norm : ‖a * (ϖ : L) ^ n‖ = 1 := by
        have h1 := norm_eq_norm_varpi_zpow ϖ hϖ ha
        dsimp only [valOfNonzero] at h1
        rw [dite_eq_right hle, zpow_neg, zpow_natCast] at h1
        rw [norm_mul, h1, norm_pow, inv_mul_cancel₀ (pow_ne_zero n (norm_ne_zero_iff.mpr hϖ_ne))]
      have hEq : ratC a = ratC (a * (ϖ : L) ^ n) * ratC ((ϖ : L)⁻¹) ^ n := by
        rw [← map_pow, ← map_mul]; congr 1
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hϖ_ne, one_pow, mul_one]
      rw [hEq]; exact mul_mem (ratC_mem_of_norm_le_one ha_norm.le _) (pow_mem hinv n)

include hϖ in
lemma varpi_inv_mem_of_norm_gt_one {B : Subalgebra (normRingOfIntegers L) (RatFunc L)}
    {a : L} (ha : 1 < ‖a‖) (hmem : ratC a ∈ B) : ratC ((ϖ : L)⁻¹) ∈ B := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have ha_ne : a ≠ 0 := by intro h0; rw [h0, norm_zero] at ha; linarith
  have hval_lt : valOfNonzero ϖ hϖ a ha_ne < 0 := by
    have h1 := norm_eq_norm_varpi_zpow ϖ hϖ ha_ne
    by_contra hge; push Not at hge
    have hle : ‖(ϖ : L)‖ ^ valOfNonzero ϖ hϖ a ha_ne ≤ 1 :=
      zpow_le_one₀ (norm_varpi_pos ϖ hϖ) (norm_varpi_lt_one ϖ hϖ).le hge
    linarith
  have hnorm_le : ‖(a * (ϖ : L))⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, norm_eq_norm_varpi_zpow ϖ hϖ ha_ne,
      ← zpow_add_one₀ (norm_ne_zero_iff.mpr hϖ_ne)]
    have hge1 : 1 ≤ ‖(ϖ : L)‖ ^ (valOfNonzero ϖ hϖ a ha_ne + 1) := by
      have hle0 : valOfNonzero ϖ hϖ a ha_ne + 1 ≤ 0 := by omega
      exact one_le_zpow_of_nonpos₀ (norm_varpi_pos ϖ hϖ) (norm_varpi_lt_one ϖ hϖ).le hle0
    exact inv_le_one_of_one_le₀ hge1
  have hEq : ratC ((ϖ : L)⁻¹) = ratC a * ratC ((a * (ϖ : L))⁻¹) := by
    rw [← map_mul]; congr 1; field_simp [ha_ne, hϖ_ne]
  rw [hEq]; exact mul_mem hmem (ratC_mem_of_norm_le_one hnorm_le _)

lemma inv_punctFactors_mem_ringPunct (s : ProperCluster L f) :
    (∀ r ∈ s.1, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))⁻¹ ∈ ringPunct ϖ hϖ f s) ∧
    (∀ r ∈ (polyRootSetIn L f) \ s.1,
      (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s)⁻¹ ∈
        ringPunct ϖ hϖ f s) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have h1m : ∀ r ∈ s.1, xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r) ∈ ringPunct ϖ hϖ f s :=
    fun r hr => sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
      (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f s hr) _)
  have h2m : ∀ r ∈ (polyRootSetIn L f) \ s.1,
      1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s ∈ ringPunct ϖ hϖ f s :=
    fun r hr => add_mem (one_mem _) (mul_mem
      (ratC_mem_of_norm_le_one (norm_extCoeff_lt_one ϖ hϖ f s (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2).le _)
      (Algebra.subset_adjoin (Set.mem_insert _ _)))
  let P1 : RatFunc L := ∏ r ∈ s.1, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))
  let P2 : RatFunc L := ∏ r ∈ (polyRootSetIn L f) \ s.1,
    (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s)
  have hdinv : (P1 * P2)⁻¹ ∈ ringPunct ϖ hϖ f s :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hp1_ne : P1 ≠ 0 := left_ne_zero_of_mul (denomPunct_ne_zero ϖ hϖ f s)
  have hp2_ne : P2 ≠ 0 := right_ne_zero_of_mul (denomPunct_ne_zero ϖ hϖ f s)
  have hp1_inv : P1⁻¹ ∈ ringPunct ϖ hϖ f s := by
    have hEq : P1⁻¹ = P2 * (P1 * P2)⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hp2_ne, mul_one]
    rw [hEq]; exact mul_mem (prod_mem h2m) hdinv
  have hp2_inv : P2⁻¹ ∈ ringPunct ϖ hϖ f s := by
    have hEq : P2⁻¹ = P1 * (P1 * P2)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hp1_ne, one_mul]
    rw [hEq]; exact mul_mem (prod_mem h1m) hdinv
  exact ⟨fun r hr => inv_mem_of_prod_inv_mem' _ h1m (fun r' _ => by
      rw [xCoord_sub_rootOffset]; exact div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))) hp1_inv hr,
    fun r hr => inv_mem_of_prod_inv_mem' _ h2m (fun r' hr' => by
      rw [one_add_ext_mul_xCoord ϖ hϖ f s (Finset.mem_sdiff.mp hr').2]
      exact div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr
        (sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr').2 (h ▸ finsetCenter_mem s.2.1.2.1)))) hp2_inv hr⟩

/-! ### Base inclusions and localizations onto `ringPunct` and `ringGen` -/

lemma ringInf_le_ringPunct (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    ringInf ϖ hϖ f hR2 ≤ ringPunct ϖ hϖ f (rootProper f hR2) := by
  let R0 := rootProper f hR2
  have hp := inv_punctFactors_mem_ringPunct ϖ hϖ f R0
  have hz_mem : zInfCoord ϖ hϖ f hR2 ∈ ringPunct ϖ hϖ f R0 := by
    have h1 := hp.1 (finsetCenter R0.1) (finsetCenter_mem R0.2.1.2.1)
    have h0 : rootOffset ϖ hϖ f R0 (finsetCenter R0.1) = 0 := by simp [rootOffset]
    rw [h0, map_zero, sub_zero] at h1; exact h1
  refine Algebra.adjoin_le ?_
  rintro y (rfl | rfl)
  · exact hz_mem
  · dsimp only [denomInf]
    rw [← Finset.prod_inv_distrib]
    refine prod_mem fun r hr => ?_
    have hEq : (1 - ratC (rootOffset ϖ hϖ f R0 r) * zInfCoord ϖ hϖ f hR2)⁻¹ =
        xCoord ϖ hϖ f R0 * (xCoord ϖ hϖ f R0 - ratC (rootOffset ϖ hϖ f R0 r))⁻¹ := by
      have hne : xCoord ϖ hϖ f R0 ≠ 0 := by
        dsimp only [xCoord]; exact div_ne_zero (ratX_sub_ratC_ne_zero _)
          ((map_ne_zero _).mpr (zpow_ne_zero _ fun h0 => hϖ.ne_zero (Subtype.ext h0)))
      have hne2 : xCoord ϖ hϖ f R0 - ratC (rootOffset ϖ hϖ f R0 r) ≠ 0 := by
        rw [xCoord_sub_rootOffset]; exact div_ne_zero (ratX_sub_ratC_ne_zero _)
          ((map_ne_zero _).mpr (zpow_ne_zero _ fun h0 => hϖ.ne_zero (Subtype.ext h0)))
      dsimp only [zInfCoord, R0] at hne hne2 ⊢; field_simp [hne, hne2]
    rw [hEq]; exact mul_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) (hp.1 r hr)

lemma ringPunct_isLoc_ringInf (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let h : ringInf ϖ hϖ f hR2 := ⟨zInfCoord ϖ hϖ f hR2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    let _ : Algebra (ringInf ϖ hϖ f hR2) (ringPunct ϖ hϖ f (rootProper f hR2)) :=
      (Subalgebra.inclusion (ringInf_le_ringPunct ϖ hϖ f hR2)).toAlgebra
    IsLocalization.Away h (ringPunct ϖ hϖ f (rootProper f hR2)) := by
  let R0 := rootProper f hR2
  let h : ringInf ϖ hϖ f hR2 := ⟨zInfCoord ϖ hϖ f hR2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hne : (h : RatFunc L) ≠ 0 := inv_ne_zero (div_ne_zero (ratX_sub_ratC_ne_zero _)
    ((map_ne_zero _).mpr (zpow_ne_zero _ fun h0 => hϖ.ne_zero (Subtype.ext h0))))
  have hinv_eq : (h : RatFunc L)⁻¹ = xCoord ϖ hϖ f R0 := inv_inv _
  refine isLocalization_away_of_adjoin_inv (ringInf_le_ringPunct ϖ hϖ f hR2) h hne
    (hinv_eq ▸ Algebra.subset_adjoin (Set.mem_insert _ _)) ?_
  let B₀ : Subalgebra (ringInf ϖ hϖ f hR2) (RatFunc L) :=
    Algebra.adjoin (ringInf ϖ hϖ f hR2) {(h : RatFunc L)⁻¹}
  refine Algebra.adjoin_le ?_
  rintro y (rfl | rfl)
  · change xCoord ϖ hϖ f R0 ∈ B₀
    rw [← hinv_eq]; exact Algebra.subset_adjoin (Set.mem_singleton _)
  · have hd_eq : (denomPunct ϖ hϖ f R0)⁻¹ =
        (zInfCoord ϖ hϖ f hR2) ^ (polyRootSetIn L f).card * (denomInf ϖ hϖ f hR2)⁻¹ := by
      have hsdiff : (polyRootSetIn L f) \ R0.1 = ∅ := Finset.sdiff_self _
      dsimp only [denomPunct, denomInf]
      rw [hsdiff, Finset.prod_empty, mul_one]
      dsimp only [R0]
      rw [← Finset.prod_const, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hne1 : xCoord ϖ hϖ f (rootProper f hR2) ≠ 0 := hinv_eq ▸ inv_ne_zero hne
      have hfac : xCoord ϖ hϖ f (rootProper f hR2) - ratC (rootOffset ϖ hϖ f (rootProper f hR2) r) =
          xCoord ϖ hϖ f (rootProper f hR2) *
            (1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) r) * zInfCoord ϖ hϖ f hR2) := by
        dsimp only [zInfCoord]
        rw [mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ hne1, mul_one]
      rw [hfac, mul_inv]; rfl
    change (denomPunct ϖ hϖ f R0)⁻¹ ∈ B₀
    rw [hd_eq]
    have hmem : (zInfCoord ϖ hϖ f hR2) ^ (polyRootSetIn L f).card * (denomInf ϖ hϖ f hR2)⁻¹ ∈ ringInf ϖ hϖ f hR2 :=
      mul_mem (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
        (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact B₀.algebraMap_mem ⟨_, hmem⟩

lemma ringSm_le_ringPunct (s : ProperCluster L f) :
    ringSm ϖ hϖ f s ≤ ringPunct ϖ hϖ f s := by
  have hp := inv_punctFactors_mem_ringPunct ϖ hϖ f s
  refine Algebra.adjoin_le ?_
  rintro y (rfl | rfl)
  · exact Algebra.subset_adjoin (Set.mem_insert _ _)
  · dsimp only [denomSm]
    rw [mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
    refine mul_mem (prod_mem fun r hr => hp.1 r ?_) (prod_mem fun r hr => hp.2 r hr)
    obtain ⟨t, ht, hrt⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.ssubset_iff_subset_ne.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.2.2.1).1 hrt

/-- Element of `ringSm s` inverted to get `ringPunct s`: product over singleton children of `s`. -/
def singFactorSm (s : ProperCluster L f) : ringSm ϖ hϖ f s :=
  ⟨∏ r ∈ singChildRoots f s, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)),
    prod_mem fun _ hr => sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
      (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f s (Finset.mem_sdiff.mp hr).1) _)⟩

lemma singFactorSm_ne_zero (s : ProperCluster L f) : (singFactorSm ϖ hϖ f s : RatFunc L) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun r _ => by
    rw [xCoord_sub_rootOffset]
    exact div_ne_zero (ratX_sub_ratC_ne_zero r)
      ((map_ne_zero _).mpr (zpow_ne_zero _ fun h0 => hϖ.ne_zero (Subtype.ext h0)))

lemma ringPunct_isLoc_ringSm (s : ProperCluster L f) :
    let _ : Algebra (ringSm ϖ hϖ f s) (ringPunct ϖ hϖ f s) :=
      (Subalgebra.inclusion (ringSm_le_ringPunct ϖ hϖ f s)).toAlgebra
    IsLocalization.Away (singFactorSm ϖ hϖ f s) (ringPunct ϖ hϖ f s) := by
  have hp := inv_punctFactors_mem_ringPunct ϖ hϖ f s
  refine isLocalization_away_of_adjoin_inv (ringSm_le_ringPunct ϖ hϖ f s) (singFactorSm ϖ hϖ f s)
    (singFactorSm_ne_zero ϖ hϖ f s)
    (by
      dsimp only [singFactorSm]; rw [← Finset.prod_inv_distrib]
      exact prod_mem fun r hr => hp.1 r (Finset.mem_sdiff.mp hr).1) ?_
  refine Algebra.adjoin_le ?_
  rintro y (rfl | rfl)
  · exact (Algebra.adjoin (ringSm ϖ hϖ f s) _).algebraMap_mem
      ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  · have hpart : s.1 = properChildRoots f s ∪ singChildRoots f s := by
      dsimp only [singChildRoots]
      rw [Finset.union_sdiff_of_subset]
      intro r hr; obtain ⟨t, ht, hrt⟩ := Finset.mem_biUnion.mp hr
      exact (Finset.ssubset_iff_subset_ne.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.2.2.1).1 hrt
    have hdisj : Disjoint (properChildRoots f s) (singChildRoots f s) := Finset.disjoint_sdiff
    have hEq : (denomPunct ϖ hϖ f s)⁻¹ =
        (denomSm ϖ hϖ f s)⁻¹ * (singFactorSm ϖ hϖ f s : RatFunc L)⁻¹ := by
      dsimp only [denomPunct, denomSm, singFactorSm]
      rw [hpart, Finset.prod_union hdisj, mul_right_comm, mul_inv]
    change (denomPunct ϖ hϖ f s)⁻¹ ∈ Algebra.adjoin (ringSm ϖ hϖ f s) _
    rw [hEq]
    exact mul_mem
      ((Algebra.adjoin (ringSm ϖ hϖ f s) _).algebraMap_mem
        ⟨(denomSm ϖ hϖ f s)⁻¹, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩)
      (Algebra.subset_adjoin (Set.mem_singleton _))

lemma ringAn_le_ringPunct_parent (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    ringAn ϖ hϖ f t ≤ ringPunct ϖ hϖ f (parentProper f t) := by
  let s := parentProper f t
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hts : t.1.1 ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1).1
  have hrt_s : finsetCenter t.1.1 ∈ s.1 := hts (finsetCenter_mem t.1.2.1.2.1)
  have hp := inv_punctFactors_mem_ringPunct ϖ hϖ f s
  have hu_eq : uCoord ϖ hϖ f t = xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s (finsetCenter t.1.1)) := by
    rw [xCoord_sub_rootOffset]; rfl
  have hu_mem : uCoord ϖ hϖ f t ∈ ringPunct ϖ hϖ f s :=
    hu_eq ▸ sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
      (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f s hrt_s) _)
  have hu_inv : (uCoord ϖ hϖ f t)⁻¹ ∈ ringPunct ϖ hϖ f s := hu_eq ▸ hp.1 _ hrt_s
  have hδ_pos : 0 < clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f s :=
    sub_pos.mpr (clusterDepth_lt_of_ssubset ϖ hϖ f (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1)
  have hv_mem : vCoord ϖ hϖ f t ∈ ringPunct ϖ hϖ f s := by
    have hv_eq : vCoord ϖ hϖ f t =
        ratC ((ϖ : L) ^ (clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f s)) * (uCoord ϖ hϖ f t)⁻¹ := by
      have hu_ne : uCoord ϖ hϖ f t ≠ 0 :=
        div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
      rw [← uCoord_mul_vCoord]; field_simp [hu_ne]
    rw [hv_eq]
    exact mul_mem (ratC_mem_of_norm_le_one (by
      rw [norm_zpow]; exact zpow_le_one₀ (norm_varpi_pos ϖ hϖ) (norm_varpi_lt_one ϖ hϖ).le hδ_pos.le) _) hu_inv
  refine Algebra.adjoin_le ?_
  rintro y (rfl | rfl | rfl)
  · exact hu_mem
  · exact hv_mem
  · dsimp only [denomAn]
    rw [mul_inv, mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
    refine mul_mem (mul_mem (prod_mem fun r hr => ?_) (prod_mem fun r hr => ?_)) (prod_mem fun r hr => ?_)
    · have hEq : (1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t)⁻¹ =
          uCoord ϖ hϖ f t * (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))⁻¹ := by
        rw [one_sub_rootOffset_mul_vCoord, inv_div, xCoord_sub_rootOffset, inv_div]
        have h1 := ratX_sub_ratC_ne_zero r
        have h2 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
        dsimp only [uCoord, s] at h2 ⊢
        field_simp [h1, h2]
      rw [hEq]; exact mul_mem hu_mem (hp.1 r (hts hr))
    · have hEq : uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s) =
          xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r) := by
        rw [uCoord_sub_offset, xCoord_sub_rootOffset]
      rw [hEq]; exact hp.1 r (Finset.mem_sdiff.mp hr).1
    · have hrat_norm : ‖(finsetCenter t.1.1 - r) / (finsetCenter s.1 - r)‖ = 1 :=
        norm_eq_one_of_norm_sub_lt_one norm_one
          (cluster_ext_diff_ratio_lt_one f s hrt_s (finsetCenter_mem s.2.1.2.1)
            (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2)
      have hEq : (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t)⁻¹ =
          ratC ((finsetCenter t.1.1 - r) / (finsetCenter s.1 - r)) *
          (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s)⁻¹ := by
        rw [one_add_ext_mul_uCoord ϖ hϖ f t (Finset.mem_sdiff.mp hr).2,
          one_add_ext_mul_xCoord ϖ hϖ f s (Finset.mem_sdiff.mp hr).2, inv_div, inv_div, map_div₀]
        have h1 := ratX_sub_ratC_ne_zero r
        have h2 : ratC (finsetCenter s.1 - r) ≠ 0 := (map_ne_zero _).mpr
          (sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ finsetCenter_mem s.2.1.2.1))
        field_simp [h1, h2]
      rw [hEq]; exact mul_mem (ratC_mem_of_norm_le_one hrat_norm.le _) (hp.2 r hr)

lemma ringPunct_parent_isLoc_ringAn (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let h : ringAn ϖ hϖ f t := ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    let _ : Algebra (ringAn ϖ hϖ f t) (ringPunct ϖ hϖ f (parentProper f t)) :=
      (Subalgebra.inclusion (ringAn_le_ringPunct_parent ϖ hϖ f t)).toAlgebra
    IsLocalization.Away h (ringPunct ϖ hϖ f (parentProper f t)) := by
  let s := parentProper f t
  let h : ringAn ϖ hϖ f t := ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hts : t.1.1 ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1).1
  have hrt_s : finsetCenter t.1.1 ∈ s.1 := hts (finsetCenter_mem t.1.2.1.2.1)
  have hu_eq : uCoord ϖ hϖ f t = xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s (finsetCenter t.1.1)) := by
    rw [xCoord_sub_rootOffset]; rfl
  have hne : (h : RatFunc L) ≠ 0 :=
    div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  refine isLocalization_away_of_adjoin_inv (ringAn_le_ringPunct_parent ϖ hϖ f t) h hne
    (by
      change (uCoord ϖ hϖ f t)⁻¹ ∈ ringPunct ϖ hϖ f s
      rw [hu_eq]
      exact (inv_punctFactors_mem_ringPunct ϖ hϖ f s).1 _ hrt_s) ?_
  have han := inv_anFactors_mem_ringAn ϖ hϖ f t
  let B := Algebra.adjoin (ringAn ϖ hϖ f t) ({(h : RatFunc L)⁻¹} : Set (RatFunc L))
  have hmA : ∀ x : RatFunc L, x ∈ ringAn ϖ hϖ f t → x ∈ B := fun x hx => B.algebraMap_mem ⟨x, hx⟩
  have hu_inv_B : (uCoord ϖ hϖ f t)⁻¹ ∈ B := Algebra.subset_adjoin (Set.mem_singleton _)
  refine Algebra.adjoin_le ?_
  rintro y (rfl | rfl)
  · have hx_eq : xCoord ϖ hϖ f s = uCoord ϖ hϖ f t + ratC (rootOffset ϖ hϖ f s (finsetCenter t.1.1)) := by
      rw [hu_eq]; ring
    change xCoord ϖ hϖ f s ∈ B
    rw [hx_eq]
    exact add_mem (hmA _ (Algebra.subset_adjoin (Set.mem_insert _ _)))
      (hmA _ (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f s hrt_s) _))
  · change (denomPunct ϖ hϖ f s)⁻¹ ∈ B
    have hs_part : s.1 = t.1.1 ∪ (s.1 \ t.1.1) := (Finset.union_sdiff_of_subset hts).symm
    have hprod_s : ∏ r ∈ s.1, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)) =
        (∏ r ∈ t.1.1, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))) *
        (∏ r ∈ s.1 \ t.1.1, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff]
      exact Finset.prod_congr hs_part fun _ _ => rfl
    dsimp only [denomPunct]
    rw [hprod_s, mul_inv, mul_inv,
      ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
    refine mul_mem (mul_mem (prod_mem fun r hr => ?_) (prod_mem fun r hr => ?_)) (prod_mem fun r hr => ?_)
    · have hEq : (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))⁻¹ =
          (uCoord ϖ hϖ f t)⁻¹ * (1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t)⁻¹ := by
        rw [xCoord_sub_rootOffset, one_sub_rootOffset_mul_vCoord, inv_div, inv_div]
        have h1 := ratX_sub_ratC_ne_zero r
        have h2 := ratX_sub_ratC_ne_zero (finsetCenter t.1.1)
        have h3 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
        dsimp only [uCoord, s] at h3 ⊢
        field_simp [h1, h2, h3]
      rw [hEq]; exact mul_mem hu_inv_B (hmA _ (han.1 r hr))
    · have hEq : xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r) =
          uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s) := by
        rw [xCoord_sub_rootOffset, uCoord_sub_offset]
      rw [hEq]; exact hmA _ (han.2.1 r hr)
    · have hrat_norm : ‖(finsetCenter s.1 - r) / (finsetCenter t.1.1 - r)‖ = 1 :=
        norm_eq_one_of_norm_sub_lt_one norm_one
          (cluster_ext_diff_ratio_lt_one f s (finsetCenter_mem s.2.1.2.1) hrt_s
            (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2)
      have hEq : (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s)⁻¹ =
          ratC ((finsetCenter s.1 - r) / (finsetCenter t.1.1 - r)) *
          (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t)⁻¹ := by
        rw [one_add_ext_mul_xCoord ϖ hϖ f s (Finset.mem_sdiff.mp hr).2,
          one_add_ext_mul_uCoord ϖ hϖ f t (Finset.mem_sdiff.mp hr).2, inv_div, inv_div, map_div₀]
        have h1 := ratX_sub_ratC_ne_zero r
        have h2 : ratC (finsetCenter t.1.1 - r) ≠ 0 := (map_ne_zero _).mpr
          (sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr).2 (hts (h ▸ finsetCenter_mem t.1.2.1.2.1)))
        field_simp [h1, h2]
      rw [hEq]; exact mul_mem (hmA _ (ratC_mem_of_norm_le_one hrat_norm.le _)) (hmA _ (han.2.2 r hr))

lemma ringAn_le_ringPunct_self (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    ringAn ϖ hϖ f t ≤ ringPunct ϖ hϖ f t.1 := by
  let s := parentProper f t
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hch : IsChildCluster (polyRootSetIn L f) s.1 t.1.1 := isChildCluster_clusterParent t.1.2.1 t.2
  have hts : t.1.1 ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp hch.2.2.1).1
  have hp := inv_punctFactors_mem_ringPunct ϖ hϖ f t.1
  have hδ_pos : 0 < clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f s :=
    sub_pos.mpr (clusterDepth_lt_of_ssubset ϖ hϖ f hch.2.2.1)
  have hv_eq : vCoord ϖ hϖ f t = (xCoord ϖ hϖ f t.1)⁻¹ := by dsimp only [vCoord, xCoord]; rw [inv_div]
  have hv_mem : vCoord ϖ hϖ f t ∈ ringPunct ϖ hϖ f t.1 := by
    have h1 := hp.1 (finsetCenter t.1.1) (finsetCenter_mem t.1.2.1.2.1)
    have h0 : rootOffset ϖ hϖ f t.1 (finsetCenter t.1.1) = 0 := by simp [rootOffset]
    rw [h0, map_zero, sub_zero] at h1; exact hv_eq.symm ▸ h1
  have hu_eq : uCoord ϖ hϖ f t =
      ratC ((ϖ : L) ^ (clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f s)) * xCoord ϖ hϖ f t.1 := by
    rw [zpow_sub₀ hϖ_ne, map_div₀]
    have h1 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
    have h2 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
    dsimp only [uCoord, xCoord, s] at h2 ⊢
    field_simp [h1, h2]
  have hu_mem : uCoord ϖ hϖ f t ∈ ringPunct ϖ hϖ f t.1 :=
    hu_eq ▸ mul_mem (ratC_mem_of_norm_le_one (by
      rw [norm_zpow]; exact zpow_le_one₀ (norm_varpi_pos ϖ hϖ) (norm_varpi_lt_one ϖ hϖ).le hδ_pos.le) _)
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  refine Algebra.adjoin_le ?_
  rintro y (rfl | rfl | rfl)
  · exact hu_mem
  · exact hv_mem
  · dsimp only [denomAn]
    rw [mul_inv, mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
    refine mul_mem (mul_mem (prod_mem fun r hr => ?_) (prod_mem fun r hr => ?_)) (prod_mem fun r hr => ?_)
    · have hEq : (1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t)⁻¹ =
          xCoord ϖ hϖ f t.1 * (xCoord ϖ hϖ f t.1 - ratC (rootOffset ϖ hϖ f t.1 r))⁻¹ := by
        rw [one_sub_rootOffset_mul_vCoord, inv_div, xCoord_sub_rootOffset, inv_div]
        dsimp only [xCoord]
        have h1 := ratX_sub_ratC_ne_zero r
        have h2 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
        field_simp [h1, h2]
      rw [hEq]; exact mul_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) (hp.1 r hr)
    · have hrt_diff : ‖(ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter t.1.1 - r)‖ = 1 := by
        obtain ⟨w, hw, hrw⟩ := exists_childCluster_mem s.2.1 s.2.2 (Finset.mem_sdiff.mp hr).1
        have hne_w : t.1.1 ≠ w := fun heq => (Finset.mem_sdiff.mp hr).2 (heq ▸ hrw)
        rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth,
          norm_sub_eq_clusterDiam_of_diff_child f s hch hw hne_w (finsetCenter_mem t.1.2.1.2.1) hrw,
          div_self (ne_of_gt (clusterDiam_pos f s))]
      have hr_mem : r ∈ (polyRootSetIn L f) \ t.1.1 :=
        Finset.mem_sdiff.mpr ⟨s.2.1.1 (Finset.mem_sdiff.mp hr).1, (Finset.mem_sdiff.mp hr).2⟩
      have hEq : (uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s))⁻¹ =
          ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter t.1.1 - r)) *
          (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1 / (finsetCenter t.1.1 - r)) * xCoord ϖ hϖ f t.1)⁻¹ := by
        rw [uCoord_sub_offset, one_add_ext_mul_xCoord ϖ hϖ f t.1 (Finset.mem_sdiff.mp hr).2,
          inv_div, inv_div, map_div₀]
        have h1 := ratX_sub_ratC_ne_zero r
        have h2 : ratC (finsetCenter t.1.1 - r) ≠ 0 := (map_ne_zero _).mpr
          (sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ finsetCenter_mem t.1.2.1.2.1))
        dsimp only [s]
        field_simp [h1, h2]
      rw [hEq]; exact mul_mem (ratC_mem_of_norm_le_one hrt_diff.le _) (hp.2 r hr_mem)
    · have hr_mem : r ∈ (polyRootSetIn L f) \ t.1.1 :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hr).1, fun ht => (Finset.mem_sdiff.mp hr).2 (hts ht)⟩
      have hEq : 1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t =
          1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1 / (finsetCenter t.1.1 - r)) * xCoord ϖ hϖ f t.1 := by
        rw [one_add_ext_mul_uCoord ϖ hϖ f t (Finset.mem_sdiff.mp hr).2,
          one_add_ext_mul_xCoord ϖ hϖ f t.1 (Finset.mem_sdiff.mp hr_mem).2]
      rw [hEq]; exact hp.2 r hr_mem

lemma ringPunct_self_isLoc_ringAn (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let h : ringAn ϖ hϖ f t := ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
    let _ : Algebra (ringAn ϖ hϖ f t) (ringPunct ϖ hϖ f t.1) :=
      (Subalgebra.inclusion (ringAn_le_ringPunct_self ϖ hϖ f t)).toAlgebra
    IsLocalization.Away h (ringPunct ϖ hϖ f t.1) := by
  let s := parentProper f t
  let h : ringAn ϖ hϖ f t := ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hch : IsChildCluster (polyRootSetIn L f) s.1 t.1.1 := isChildCluster_clusterParent t.1.2.1 t.2
  have hts : t.1.1 ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp hch.2.2.1).1
  have hv_inv : (h : RatFunc L)⁻¹ = xCoord ϖ hϖ f t.1 := by dsimp only [h, vCoord, xCoord]; rw [inv_div]
  have hne : (h : RatFunc L) ≠ 0 :=
    div_ne_zero ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)) (ratX_sub_ratC_ne_zero _)
  refine isLocalization_away_of_adjoin_inv (ringAn_le_ringPunct_self ϖ hϖ f t) h hne
    (hv_inv ▸ Algebra.subset_adjoin (Set.mem_insert _ _)) ?_
  have han := inv_anFactors_mem_ringAn ϖ hϖ f t
  let B := Algebra.adjoin (ringAn ϖ hϖ f t) ({(h : RatFunc L)⁻¹} : Set (RatFunc L))
  have hmA : ∀ x : RatFunc L, x ∈ ringAn ϖ hϖ f t → x ∈ B := fun x hx => B.algebraMap_mem ⟨x, hx⟩
  refine Algebra.adjoin_le ?_
  rintro y (rfl | rfl)
  · change xCoord ϖ hϖ f t.1 ∈ B
    rw [← hv_inv]; exact Algebra.subset_adjoin (Set.mem_singleton _)
  · change (denomPunct ϖ hϖ f t.1)⁻¹ ∈ B
    have hsplit : (polyRootSetIn L f) \ t.1.1 = (s.1 \ t.1.1) ∪ ((polyRootSetIn L f) \ s.1) := by
      ext r; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hR, hnt⟩ => by by_cases hs' : r ∈ s.1; exact Or.inl ⟨hs', hnt⟩; exact Or.inr ⟨hR, hs'⟩,
        fun h' => h'.elim (fun ⟨hs', hnt⟩ => ⟨s.2.1.1 hs', hnt⟩) (fun ⟨hR, hns⟩ => ⟨hR, fun ht' => hns (hts ht')⟩)⟩
    have hdisj : Disjoint (s.1 \ t.1.1) ((polyRootSetIn L f) \ s.1) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    dsimp only [denomPunct]
    rw [hsplit, Finset.prod_union hdisj, mul_inv, mul_inv,
      ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
    refine mul_mem (prod_mem fun r hr => ?_) (mul_mem (prod_mem fun r hr => ?_) (prod_mem fun r hr => ?_))
    · have hEq : (xCoord ϖ hϖ f t.1 - ratC (rootOffset ϖ hϖ f t.1 r))⁻¹ =
          vCoord ϖ hϖ f t * (1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t)⁻¹ := by
        rw [xCoord_sub_rootOffset, one_sub_rootOffset_mul_vCoord, inv_div, inv_div]
        dsimp only [vCoord]
        have h1 := ratX_sub_ratC_ne_zero r
        have h2 := ratX_sub_ratC_ne_zero (finsetCenter t.1.1)
        field_simp [h1, h2]
      rw [hEq]; exact mul_mem (hmA _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
        (hmA _ (han.1 r hr))
    · have hrt_diff : ‖(finsetCenter t.1.1 - r) / (ϖ : L) ^ clusterDepth ϖ hϖ f s‖ = 1 := by
        obtain ⟨w, hw, hrw⟩ := exists_childCluster_mem s.2.1 s.2.2 (Finset.mem_sdiff.mp hr).1
        have hne_w : t.1.1 ≠ w := fun heq => (Finset.mem_sdiff.mp hr).2 (heq ▸ hrw)
        rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth,
          norm_sub_eq_clusterDiam_of_diff_child f s hch hw hne_w (finsetCenter_mem t.1.2.1.2.1) hrw,
          div_self (ne_of_gt (clusterDiam_pos f s))]
      have hEq : (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1 / (finsetCenter t.1.1 - r)) * xCoord ϖ hϖ f t.1)⁻¹ =
          ratC ((finsetCenter t.1.1 - r) / (ϖ : L) ^ clusterDepth ϖ hϖ f s) *
          (uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s))⁻¹ := by
        rw [one_add_ext_mul_xCoord ϖ hϖ f t.1 (Finset.mem_sdiff.mp hr).2, uCoord_sub_offset,
          inv_div, inv_div, map_div₀]
        have h1 := ratX_sub_ratC_ne_zero r
        have h2 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
        dsimp only [s] at h2 ⊢
        field_simp [h1, h2]
      rw [hEq]; exact mul_mem (hmA _ (ratC_mem_of_norm_le_one hrt_diff.le _)) (hmA _ (han.2.1 r hr))
    · have hEq : 1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1 / (finsetCenter t.1.1 - r)) * xCoord ϖ hϖ f t.1 =
          1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t := by
        rw [one_add_ext_mul_uCoord ϖ hϖ f t (Finset.mem_sdiff.mp hr).2,
          one_add_ext_mul_xCoord ϖ hϖ f t.1 (fun ht => (Finset.mem_sdiff.mp hr).2 (hts ht))]
      rw [hEq]; exact hmA _ (han.2.2 r hr)

/-! ### Localization of every chart onto `ringGen` -/

lemma ringPunct_le_ringGen (s : ProperCluster L f) : ringPunct ϖ hϖ f s ≤ ringGen ϖ f := by
  refine Algebra.adjoin_le ?_
  rintro y (rfl | rfl)
  · dsimp only [xCoord]
    rw [div_eq_mul_inv, ← map_inv₀]
    exact mul_mem (sub_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (ratC_mem_ringGen ϖ hϖ f _)) (ratC_mem_ringGen ϖ hϖ f _)
  · dsimp only [denomPunct]
    rw [mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
    refine mul_mem (prod_mem fun r hr => ?_) (prod_mem fun r hr => ?_)
    · rw [xCoord_sub_rootOffset, inv_div, div_eq_mul_inv]
      exact mul_mem (ratC_mem_ringGen ϖ hϖ f _) (inv_ratX_sub_mem_ringGen ϖ hϖ f (s.2.1.1 hr))
    · rw [one_add_ext_mul_xCoord ϖ hϖ f s (Finset.mem_sdiff.mp hr).2, inv_div, div_eq_mul_inv]
      exact mul_mem (ratC_mem_ringGen ϖ hϖ f _) (inv_ratX_sub_mem_ringGen ϖ hϖ f (Finset.mem_sdiff.mp hr).1)

lemma chartRing_le_ringGen (hR2 : 2 ≤ (polyRootSetIn L f).card) (i : ChartIdx L f) :
    chartRing ϖ hϖ f hR2 i ≤ ringGen ϖ f := by
  rcases i with _ | s | t
  · exact (ringInf_le_ringPunct ϖ hϖ f hR2).trans (ringPunct_le_ringGen ϖ hϖ f _)
  · exact (ringSm_le_ringPunct ϖ hϖ f s).trans (ringPunct_le_ringGen ϖ hϖ f s)
  · exact (ringAn_le_ringPunct_self ϖ hϖ f t).trans (ringPunct_le_ringGen ϖ hϖ f t.1)

lemma ringGen_le_of_ringPunct_and_varpi_inv (s : ProperCluster L f)
    {B : Subalgebra (normRingOfIntegers L) (RatFunc L)}
    (hP : ringPunct ϖ hϖ f s ≤ B) (hϖ_inv : ratC ((ϖ : L)⁻¹) ∈ B) :
    ringGen ϖ f ≤ B := by
  have hp := inv_punctFactors_mem_ringPunct ϖ hϖ f s
  have hC : ∀ a : L, ratC a ∈ B := ratC_mem_of_varpi_inv_mem ϖ hϖ hϖ_inv
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hx_mem : ratX L ∈ B := by
    have hEq : ratX L = xCoord ϖ hϖ f s * ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) + ratC (finsetCenter s.1) := by
      dsimp only [xCoord]
      rw [div_mul_cancel₀ _ ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))]; ring
    rw [hEq]; exact add_mem (mul_mem (hP (Algebra.subset_adjoin (Set.mem_insert _ _))) (hC _)) (hC _)
  refine Algebra.adjoin_le ?_
  rintro y (rfl | rfl | rfl)
  · exact hϖ_inv
  · exact hx_mem
  · dsimp only [denomGen]
    rw [← Finset.prod_inv_distrib]
    refine prod_mem fun r hr => ?_
    by_cases hrs : r ∈ s.1
    · have hEq : (ratX L - ratC r)⁻¹ =
          ratC (((ϖ : L) ^ clusterDepth ϖ hϖ f s)⁻¹) * (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))⁻¹ := by
        rw [xCoord_sub_rootOffset, inv_div, map_inv₀]
        have h1 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
        field_simp [h1, ratX_sub_ratC_ne_zero r]
      rw [hEq]; exact mul_mem (hC _) (hP (hp.1 r hrs))
    · have hEq : (ratX L - ratC r)⁻¹ =
          ratC ((finsetCenter s.1 - r)⁻¹) *
          (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s)⁻¹ := by
        rw [one_add_ext_mul_xCoord ϖ hϖ f s hrs, inv_div, map_inv₀]
        have h1 : ratC (finsetCenter s.1 - r) ≠ 0 := (map_ne_zero _).mpr
          (sub_ne_zero.mpr fun h => hrs (h ▸ finsetCenter_mem s.2.1.2.1))
        field_simp [h1, ratX_sub_ratC_ne_zero r]
      rw [hEq]; exact mul_mem (hC _) (hP (hp.2 r (Finset.mem_sdiff.mpr ⟨hr, hrs⟩)))

/-- Principal element of `chartRing i` whose localization equals `ringGen`. -/
def genLocElem (hR2 : 2 ≤ (polyRootSetIn L f).card) : ∀ i : ChartIdx L f, chartRing ϖ hϖ f hR2 i
  | Sum.inl _ =>
    ⟨ratC (ϖ : L) * zInfCoord ϖ hϖ f hR2,
      mul_mem ((ringInf ϖ hϖ f hR2).algebraMap_mem ϖ) (Algebra.subset_adjoin (Set.mem_insert _ _))⟩
  | Sum.inr (Sum.inl s) =>
    ⟨ratC (ϖ : L) * (singFactorSm ϖ hϖ f s : RatFunc L),
      mul_mem ((ringSm ϖ hϖ f s).algebraMap_mem ϖ) (singFactorSm ϖ hϖ f s).2⟩
  | Sum.inr (Sum.inr t) =>
    ⟨ratC (ϖ : L), (ringAn ϖ hϖ f t).algebraMap_mem ϖ⟩

private lemma le_of_isLocalization_away {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    {A P B : Subalgebra R F} (hAP : A ≤ P) (h : A) (hne : (h : F) ≠ 0)
    (hloc : let _ : Algebra A P := (Subalgebra.inclusion hAP).toAlgebra; IsLocalization.Away h P)
    (hAB : A ≤ B) (hinv : (h : F)⁻¹ ∈ B) : P ≤ B := by
  let _ : Algebra A P := (Subalgebra.inclusion hAP).toAlgebra
  have hloc' : IsLocalization (Submonoid.powers h) P := hloc
  intro z hz
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := ((isLocalization_iff (Submonoid.powers h) P).mp hloc').2.1 ⟨z, hz⟩
  have ha' : z * (h : F) ^ n = (a : F) := by
    have h1 := congrArg (Subtype.val : P → F) ha
    rw [Subalgebra.coe_mul] at h1
    change z * ((h ^ n : A) : F) = (a : F) at h1
    rwa [Subalgebra.coe_pow] at h1
  have hEq : z = (a : F) * ((h : F)⁻¹) ^ n := by
    rw [← ha', mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, mul_one]
  rw [hEq]
  exact mul_mem (hAB a.2) (pow_mem hinv n)

private lemma ringGen_isLoc_ringInf (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let _ : Algebra (chartRing ϖ hϖ f hR2 (Sum.inl ⟨()⟩)) (ringGen ϖ f) :=
      (Subalgebra.inclusion (chartRing_le_ringGen ϖ hϖ f hR2 (Sum.inl ⟨()⟩))).toAlgebra
    IsLocalization.Away (genLocElem ϖ hϖ f hR2 (Sum.inl ⟨()⟩)) (ringGen ϖ f) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hϖ_rat_ne : ratC (ϖ : L) ≠ 0 := (map_ne_zero _).mpr hϖ_ne
  let h := genLocElem ϖ hϖ f hR2 (Sum.inl ⟨()⟩)
  have hz_ne : zInfCoord ϖ hϖ f hR2 ≠ 0 :=
    inv_ne_zero (div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)))
  have hinv_gen : (h : RatFunc L)⁻¹ ∈ ringGen ϖ f := by
    dsimp only [h, genLocElem]; rw [mul_inv, ← map_inv₀]
    exact mul_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
      (ringPunct_le_ringGen ϖ hϖ f (rootProper f hR2) (by
        rw [show (zInfCoord ϖ hϖ f hR2)⁻¹ = xCoord ϖ hϖ f (rootProper f hR2) from inv_inv _]
        exact Algebra.subset_adjoin (Set.mem_insert _ _)))
  refine isLocalization_away_of_adjoin_inv (chartRing_le_ringGen ϖ hϖ f hR2 _) h
    (mul_ne_zero hϖ_rat_ne hz_ne) hinv_gen ?_
  dsimp only [chartRing]
  let B₀ : Subalgebra (ringInf ϖ hϖ f hR2) (RatFunc L) :=
    Algebra.adjoin (ringInf ϖ hϖ f hR2) {(h : RatFunc L)⁻¹}
  let B := B₀.restrictScalars (normRingOfIntegers L)
  have hAB : ringInf ϖ hϖ f hR2 ≤ B := fun x hx => (B₀.algebraMap_mem ⟨x, hx⟩ : x ∈ B₀)
  have hinv_B₀ : (h : RatFunc L)⁻¹ ∈ B₀ := Algebra.subset_adjoin (Set.mem_singleton _)
  have hinv_B : (h : RatFunc L)⁻¹ ∈ B := hinv_B₀
  have hϖ_B : ratC ((ϖ : L)⁻¹) ∈ B := by
    have hEq : ratC ((ϖ : L)⁻¹) = zInfCoord ϖ hϖ f hR2 * (h : RatFunc L)⁻¹ := by
      dsimp only [h, genLocElem]
      rw [map_inv₀, mul_inv, mul_left_comm, mul_inv_cancel₀ hz_ne, mul_one]
    rw [hEq]
    exact mul_mem (hAB (Algebra.subset_adjoin (Set.mem_insert _ _))) hinv_B
  have hz_inv_B : (zInfCoord ϖ hϖ f hR2)⁻¹ ∈ B := by
    have hEq : (zInfCoord ϖ hϖ f hR2)⁻¹ = ratC (ϖ : L) * (h : RatFunc L)⁻¹ := by
      dsimp only [h, genLocElem]
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hϖ_rat_ne, one_mul]
    rw [hEq]
    exact mul_mem (hAB ((ringInf ϖ hϖ f hR2).algebraMap_mem ϖ)) hinv_B
  have hP_B : ringPunct ϖ hϖ f (rootProper f hR2) ≤ B :=
    le_of_isLocalization_away (ringInf_le_ringPunct ϖ hϖ f hR2)
      ⟨zInfCoord ϖ hϖ f hR2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ hz_ne
      (ringPunct_isLoc_ringInf ϖ hϖ f hR2) hAB hz_inv_B
  exact ringGen_le_of_ringPunct_and_varpi_inv ϖ hϖ f (rootProper f hR2) hP_B hϖ_B

private lemma ringGen_isLoc_ringSm (hR2 : 2 ≤ (polyRootSetIn L f).card) (s : ProperCluster L f) :
    let _ : Algebra (chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inl s))) (ringGen ϖ f) :=
      (Subalgebra.inclusion (chartRing_le_ringGen ϖ hϖ f hR2 (Sum.inr (Sum.inl s)))).toAlgebra
    IsLocalization.Away (genLocElem ϖ hϖ f hR2 (Sum.inr (Sum.inl s))) (ringGen ϖ f) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hϖ_rat_ne : ratC (ϖ : L) ≠ 0 := (map_ne_zero _).mpr hϖ_ne
  let h := genLocElem ϖ hϖ f hR2 (Sum.inr (Sum.inl s))
  have hsf_ne := singFactorSm_ne_zero ϖ hϖ f s
  have hinv_gen : (h : RatFunc L)⁻¹ ∈ ringGen ϖ f := by
    dsimp only [h, genLocElem, singFactorSm]; rw [mul_inv, ← map_inv₀, ← Finset.prod_inv_distrib]
    exact mul_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
      (prod_mem fun r hr => ringPunct_le_ringGen ϖ hϖ f s
        ((inv_punctFactors_mem_ringPunct ϖ hϖ f s).1 r (Finset.mem_sdiff.mp hr).1))
  refine isLocalization_away_of_adjoin_inv (chartRing_le_ringGen ϖ hϖ f hR2 _) h
    (mul_ne_zero hϖ_rat_ne hsf_ne) hinv_gen ?_
  dsimp only [chartRing]
  let B₀ : Subalgebra (ringSm ϖ hϖ f s) (RatFunc L) :=
    Algebra.adjoin (ringSm ϖ hϖ f s) {(h : RatFunc L)⁻¹}
  let B := B₀.restrictScalars (normRingOfIntegers L)
  have hAB : ringSm ϖ hϖ f s ≤ B := fun x hx => (B₀.algebraMap_mem ⟨x, hx⟩ : x ∈ B₀)
  have hinv_B₀ : (h : RatFunc L)⁻¹ ∈ B₀ := Algebra.subset_adjoin (Set.mem_singleton _)
  have hinv_B : (h : RatFunc L)⁻¹ ∈ B := hinv_B₀
  have hϖ_B : ratC ((ϖ : L)⁻¹) ∈ B := by
    have hEq : ratC ((ϖ : L)⁻¹) = (singFactorSm ϖ hϖ f s : RatFunc L) * (h : RatFunc L)⁻¹ := by
      dsimp only [h, genLocElem]
      rw [map_inv₀, mul_inv, mul_left_comm, mul_inv_cancel₀ hsf_ne, mul_one]
    rw [hEq]; exact mul_mem (hAB (singFactorSm ϖ hϖ f s).2) hinv_B
  have hsf_inv_B : (singFactorSm ϖ hϖ f s : RatFunc L)⁻¹ ∈ B := by
    have hEq : (singFactorSm ϖ hϖ f s : RatFunc L)⁻¹ = ratC (ϖ : L) * (h : RatFunc L)⁻¹ := by
      dsimp only [h, genLocElem]
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hϖ_rat_ne, one_mul]
    rw [hEq]
    exact mul_mem (hAB ((ringSm ϖ hϖ f s).algebraMap_mem ϖ)) hinv_B
  have hP_B : ringPunct ϖ hϖ f s ≤ B :=
    le_of_isLocalization_away (ringSm_le_ringPunct ϖ hϖ f s)
      (singFactorSm ϖ hϖ f s) hsf_ne (ringPunct_isLoc_ringSm ϖ hϖ f s) hAB hsf_inv_B
  exact ringGen_le_of_ringPunct_and_varpi_inv ϖ hϖ f s hP_B hϖ_B

private lemma ringGen_isLoc_ringAn (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let _ : Algebra (chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t))) (ringGen ϖ f) :=
      (Subalgebra.inclusion (chartRing_le_ringGen ϖ hϖ f hR2 (Sum.inr (Sum.inr t)))).toAlgebra
    IsLocalization.Away (genLocElem ϖ hϖ f hR2 (Sum.inr (Sum.inr t))) (ringGen ϖ f) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hϖ_rat_ne : ratC (ϖ : L) ≠ 0 := (map_ne_zero _).mpr hϖ_ne
  let h := genLocElem ϖ hϖ f hR2 (Sum.inr (Sum.inr t))
  refine isLocalization_away_of_adjoin_inv (chartRing_le_ringGen ϖ hϖ f hR2 _) h hϖ_rat_ne
    (by dsimp only [h, genLocElem]; rw [← map_inv₀]; exact Algebra.subset_adjoin (Set.mem_insert _ _)) ?_
  dsimp only [chartRing]
  let B₀ : Subalgebra (ringAn ϖ hϖ f t) (RatFunc L) :=
    Algebra.adjoin (ringAn ϖ hϖ f t) {(h : RatFunc L)⁻¹}
  let B := B₀.restrictScalars (normRingOfIntegers L)
  have hAB : ringAn ϖ hϖ f t ≤ B := fun x hx => (B₀.algebraMap_mem ⟨x, hx⟩ : x ∈ B₀)
  have hinv_B₀ : (h : RatFunc L)⁻¹ ∈ B₀ := Algebra.subset_adjoin (Set.mem_singleton _)
  have hinv_B : (h : RatFunc L)⁻¹ ∈ B := hinv_B₀
  have hϖ_B : ratC ((ϖ : L)⁻¹) ∈ B := by
    have hEq : ratC ((ϖ : L)⁻¹) = (h : RatFunc L)⁻¹ := by dsimp only [h, genLocElem]; rw [map_inv₀]
    rw [hEq]; exact hinv_B
  have hu_ne : uCoord ϖ hϖ f t ≠ 0 :=
    div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  have hv_ne : vCoord ϖ hϖ f t ≠ 0 :=
    div_ne_zero ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)) (ratX_sub_ratC_ne_zero _)
  have hv_inv_B : (vCoord ϖ hϖ f t)⁻¹ ∈ B := by
    have hδ : uCoord ϖ hϖ f t * vCoord ϖ hϖ f t =
        ratC ((ϖ : L) ^ (clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t))) :=
      uCoord_mul_vCoord ϖ hϖ f t
    have hEq : (vCoord ϖ hϖ f t)⁻¹ =
        ratC (((ϖ : L) ^ (clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)))⁻¹) *
        uCoord ϖ hϖ f t := by
      rw [map_inv₀, ← hδ, mul_inv, mul_comm (uCoord ϖ hϖ f t)⁻¹, mul_assoc,
        inv_mul_cancel₀ hu_ne, mul_one]
    rw [hEq]
    exact mul_mem (ratC_mem_of_varpi_inv_mem ϖ hϖ hϖ_B _)
      (hAB (Algebra.subset_adjoin (Set.mem_insert _ _)))
  have hP_B : ringPunct ϖ hϖ f t.1 ≤ B :=
    le_of_isLocalization_away (ringAn_le_ringPunct_self ϖ hϖ f t)
      ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ hv_ne
      (ringPunct_self_isLoc_ringAn ϖ hϖ f t) hAB hv_inv_B
  exact ringGen_le_of_ringPunct_and_varpi_inv ϖ hϖ f t.1 hP_B hϖ_B

lemma ringGen_isLoc_chartRing (hR2 : 2 ≤ (polyRootSetIn L f).card) (i : ChartIdx L f) :
    let _ : Algebra (chartRing ϖ hϖ f hR2 i) (ringGen ϖ f) :=
      (Subalgebra.inclusion (chartRing_le_ringGen ϖ hϖ f hR2 i)).toAlgebra
    IsLocalization.Away (genLocElem ϖ hϖ f hR2 i) (ringGen ϖ f) := by
  rcases i with ⟨⟨⟩⟩ | s | t
  · exact ringGen_isLoc_ringInf ϖ hϖ f hR2
  · exact ringGen_isLoc_ringSm ϖ hϖ f hR2 s
  · exact ringGen_isLoc_ringAn ϖ hϖ f hR2 t

/-- Key lemma: for ANY two distinct charts `i ≠ j`, if `ϖ⁻¹ ∈ chartRing i ⊔ chartRing j`,
then `chartRing i ⊔ chartRing j = ringGen`. -/
lemma sup_eq_ringGen_of_varpi_inv_mem (hR2 : 2 ≤ (polyRootSetIn L f).card)
    {i j : ChartIdx L f} (hne : i ≠ j)
    (hϖ_inv : ratC ((ϖ : L)⁻¹) ∈ (chartRing ϖ hϖ f hR2 i ⊔ chartRing ϖ hϖ f hR2 j : Subalgebra (normRingOfIntegers L) (RatFunc L))) :
    chartRing ϖ hϖ f hR2 i ⊔ chartRing ϖ hϖ f hR2 j = ringGen ϖ f := by
  let B := chartRing ϖ hϖ f hR2 i ⊔ chartRing ϖ hϖ f hR2 j
  refine le_antisymm (sup_le (chartRing_le_ringGen ϖ hϖ f hR2 i) (chartRing_le_ringGen ϖ hϖ f hR2 j)) ?_
  have hC : ∀ a : L, ratC a ∈ B := ratC_mem_of_varpi_inv_mem ϖ hϖ hϖ_inv
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  -- Helper: every `chartRing k` contains `(x - r)⁻¹` for every `r` not a singleton child of `k`.
  have hinv_root : ∀ (k : ChartIdx L f), chartRing ϖ hϖ f hR2 k ≤ B →
      ∀ r ∈ polyRootSetIn L f,
        (match k with | Sum.inr (Sum.inl s) => r ∉ singChildRoots f s | _ => True) →
        (ratX L - ratC r)⁻¹ ∈ B := by
    intro k hk r hr hcond
    rcases k with _ | s | t
    · have h1 := hk (inv_infFactor_mem_ringInf ϖ hϖ f hR2 hr)
      have hz := hk (Algebra.subset_adjoin (Set.mem_insert _ _))
      have hEq : (ratX L - ratC r)⁻¹ =
          ratC (((ϖ : L) ^ clusterDepth ϖ hϖ f (rootProper f hR2))⁻¹) *
          zInfCoord ϖ hϖ f hR2 * (1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) r) * zInfCoord ϖ hϖ f hR2)⁻¹ := by
        rw [one_sub_rootOffset_mul_zInf, inv_div, map_inv₀]
        dsimp only [zInfCoord, xCoord]; rw [inv_div]
        have h1' : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (rootProper f hR2)) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
        field_simp [h1', ratX_sub_ratC_ne_zero r, ratX_sub_ratC_ne_zero (finsetCenter (rootProper f hR2).1)]
      rw [hEq]; exact mul_mem (mul_mem (hC _) hz) h1
    · have hsm := inv_smFactors_mem_ringSm ϖ hϖ f s
      by_cases hrs : r ∈ s.1
      · have hrp : r ∈ properChildRoots f s := by
          by_contra hnot; exact hcond (Finset.mem_sdiff.mpr ⟨hrs, hnot⟩)
        have hEq : (ratX L - ratC r)⁻¹ =
            ratC (((ϖ : L) ^ clusterDepth ϖ hϖ f s)⁻¹) * (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))⁻¹ := by
          rw [xCoord_sub_rootOffset, inv_div, map_inv₀]
          have h1' : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
          field_simp [h1', ratX_sub_ratC_ne_zero r]
        rw [hEq]; exact mul_mem (hC _) (hk (hsm.1 r hrp))
      · have hEq : (ratX L - ratC r)⁻¹ =
            ratC ((finsetCenter s.1 - r)⁻¹) *
            (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s)⁻¹ := by
          rw [one_add_ext_mul_xCoord ϖ hϖ f s hrs, inv_div, map_inv₀]
          have h1' : ratC (finsetCenter s.1 - r) ≠ 0 := (map_ne_zero _).mpr
            (sub_ne_zero.mpr fun h => hrs (h ▸ finsetCenter_mem s.2.1.2.1))
          field_simp [h1', ratX_sub_ratC_ne_zero r]
        rw [hEq]; exact mul_mem (hC _) (hk (hsm.2 r (Finset.mem_sdiff.mpr ⟨hr, hrs⟩)))
    · have han := inv_anFactors_mem_ringAn ϖ hϖ f t
      let s := parentProper f t
      by_cases hrt : r ∈ t.1.1
      · have hv := hk (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        have hEq : (ratX L - ratC r)⁻¹ =
            ratC (((ϖ : L) ^ clusterDepth ϖ hϖ f t.1)⁻¹) * vCoord ϖ hϖ f t *
            (1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t)⁻¹ := by
          rw [one_sub_rootOffset_mul_vCoord, inv_div, map_inv₀]
          dsimp only [vCoord]
          have h1' : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
          field_simp [h1', ratX_sub_ratC_ne_zero r, ratX_sub_ratC_ne_zero (finsetCenter t.1.1)]
        rw [hEq]; exact mul_mem (mul_mem (hC _) hv) (hk (han.1 r hrt))
      · by_cases hrs : r ∈ s.1
        · have hEq : (ratX L - ratC r)⁻¹ =
              ratC (((ϖ : L) ^ clusterDepth ϖ hϖ f s)⁻¹) *
              (uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s))⁻¹ := by
            dsimp only [s]
            rw [uCoord_sub_offset, inv_div, map_inv₀]
            have h1' : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) ≠ 0 :=
              (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
            field_simp [h1', ratX_sub_ratC_ne_zero r]
          rw [hEq]; exact mul_mem (hC _) (hk (han.2.1 r (Finset.mem_sdiff.mpr ⟨hrs, hrt⟩)))
        · have hts : t.1.1 ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1).1
          have hEq : (ratX L - ratC r)⁻¹ =
              ratC ((finsetCenter t.1.1 - r)⁻¹) *
              (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t)⁻¹ := by
            dsimp only [s]
            rw [one_add_ext_mul_uCoord ϖ hϖ f t hrs, inv_div, map_inv₀]
            have h1' : ratC (finsetCenter t.1.1 - r) ≠ 0 := (map_ne_zero _).mpr
              (sub_ne_zero.mpr fun h => hrs (hts (h ▸ finsetCenter_mem t.1.2.1.2.1)))
            field_simp [h1', ratX_sub_ratC_ne_zero r]
          rw [hEq]; exact mul_mem (hC _) (hk (han.2.2 r (Finset.mem_sdiff.mpr ⟨hr, hrs⟩)))
  have hx_mem : ratX L ∈ B := by
    have hx_of_noninf : ∀ (k : ChartIdx L f), chartRing ϖ hϖ f hR2 k ≤ B →
        (∀ u, k ≠ Sum.inl u) → ratX L ∈ B := fun k hk hne_inf => by
      rcases k with u | s | t
      · exact absurd rfl (hne_inf u)
      · have hEq : ratX L = xCoord ϖ hϖ f s * ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) + ratC (finsetCenter s.1) := by
          dsimp only [xCoord]; rw [div_mul_cancel₀ _ ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))]; ring
        rw [hEq]; exact add_mem (mul_mem (hk (Algebra.subset_adjoin (Set.mem_insert _ _))) (hC _)) (hC _)
      · have hEq : ratX L = uCoord ϖ hϖ f t * ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) +
            ratC (finsetCenter t.1.1) := by
          dsimp only [uCoord]; rw [div_mul_cancel₀ _ ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))]; ring
        rw [hEq]; exact add_mem (mul_mem (hk (Algebra.subset_adjoin (Set.mem_insert _ _))) (hC _)) (hC _)
    by_cases hi : ∃ u, i = Sum.inl u
    · obtain ⟨u, rfl⟩ := hi
      exact hx_of_noninf j le_sup_right (fun u' hj => hne (by rw [hj, Subsingleton.elim u u']))
    · exact hx_of_noninf i le_sup_left (fun u hu => hi ⟨u, hu⟩)
  refine Algebra.adjoin_le ?_
  rintro y (rfl | rfl | rfl)
  · exact hϖ_inv
  · exact hx_mem
  · dsimp only [denomGen]; rw [← Finset.prod_inv_distrib]
    refine prod_mem fun r hr => ?_
    rcases i with u | s₁ | t₁
    · exact hinv_root (Sum.inl u) le_sup_left r hr trivial
    · by_cases h1 : r ∈ singChildRoots f s₁
      · refine hinv_root j le_sup_right r hr ?_
        rcases j with _ | s₂ | t₂
        · trivial
        · intro h2
          have hch1 := (mem_singChildRoots_iff f s₁).mp h1
          have hch2 := (mem_singChildRoots_iff f s₂).mp h2
          have hs_eq : s₁ = s₂ := (existsUnique_parent_singleton L f hR2 hr).unique hch1 hch2
          exact hne (congrArg (fun s => (Sum.inr (Sum.inl s) : ChartIdx L f)) hs_eq)
        · trivial
      · exact hinv_root (Sum.inr (Sum.inl s₁)) le_sup_left r hr h1
    · exact hinv_root (Sum.inr (Sum.inr t₁)) le_sup_left r hr trivial

/-! ### Pairwise overlap classification -/

end Overlaps

end SimplyBranched.Conductors.DDMM
