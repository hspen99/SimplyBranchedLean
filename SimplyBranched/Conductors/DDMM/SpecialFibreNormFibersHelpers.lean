/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreNormFibersAbstract

/-!
# Foundational Preimage & Pullback Helpers for `SpecialFibreNormFibers`

Contains:
1. `compChartToChartIdx_injective`, `compChartRingHom_finite`, and
   `clusterNormComp_preimage_specChartX₀`: exact chart preimages of `ν_v : C_v ⟶ X₀`.
2. `ChartPreimageIdx`, `chartPreimageRing`, `chartPreimageFactorHom`, `chartPreimageRingHom`,
   `chartPreimageIso`, `chartPreimageIso_snd`, and `chartPreimageIso_factor_fst`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial TensorProduct IntermediateField

universe u

section SpecialFibreNormFibersHelpers

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])

/-! ## Section 1: Chart Disjointness & Exact Preimage Theorem `clusterNormComp_preimage_specChartX₀` -/

omit [FiniteDimensional K L] [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma compChartToChartIdx_injective (hR2 : 2 ≤ (polyRootSetIn L f).card) (v : ClusterVertex L f) :
    Function.Injective (compChartToChartIdx f hR2 v) := by
  have hnot_eq : ∀ (t : ProperChildOf f (vertexCluster f v)), t.1.1 ≠ vertexCluster f v := fun t ht => by
    have hcard := Finset.card_lt_card (isChildCluster_clusterParent t.1.1.2.1 t.1.2).2.2.1
    have hp_eq : clusterParent (polyRootSetIn L f) t.1.1.1 = (parentProper f t.1).1 := rfl
    rw [hp_eq, parentProper_of_mem_properChildren f t] at hcard
    have hce := congrArg (fun u : ProperCluster L f => u.1.card) ht
    omega
  intro α β hab
  rcases α with _ | (_ | t₁) <;> rcases β with _ | (_ | t₂)
  · rfl
  · dsimp only [compChartToChartIdx] at hab
    by_cases hR : (vertexCluster f v).1 = polyRootSetIn L f <;>
      [(rw [dite_eq_left hR] at hab; cases hab); (rw [dite_eq_right hR] at hab; cases hab)]
  · cases hab
  · dsimp only [compChartToChartIdx] at hab
    by_cases hR : (vertexCluster f v).1 = polyRootSetIn L f <;>
      [(rw [dite_eq_left hR] at hab; cases hab); (rw [dite_eq_right hR] at hab; cases hab)]
  · rfl
  · dsimp only [compChartToChartIdx] at hab
    by_cases hR : (vertexCluster f v).1 = polyRootSetIn L f
    · rw [dite_eq_left hR] at hab; cases hab
    · rw [dite_eq_right hR] at hab
      exact absurd (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj hab)).symm) (hnot_eq t₂)
  · cases hab
  · dsimp only [compChartToChartIdx] at hab
    by_cases hR : (vertexCluster f v).1 = polyRootSetIn L f
    · rw [dite_eq_left hR] at hab; cases hab
    · rw [dite_eq_right hR] at hab
      exact absurd (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj hab))) (hnot_eq t₁)
  · exact congrArg (some ∘ some) (Subtype.ext (Sum.inr.inj (Sum.inr.inj hab)))

omit [FiniteDimensional K L] in
/-- If no chart of `v` maps to `i`, then `ϖ⁻¹ ∈ ringSm (vertexCluster v) ⊔ chartRing i`. -/
private lemma varpi_inv_mem_ringSm_sup_chartRing (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (i : ChartIdx L f)
    (hne : ¬ ∃ α : CompChartIdx f v, compChartToChartIdx f hR2 v α = i) :
    ratC ((ϖ : L)⁻¹) ∈ (ringSm ϖ hϖ f (vertexCluster f v) ⊔ chartRing ϖ hϖ f hR2 i :
      Subalgebra (normRingOfIntegers L) (RatFunc L)) := by
  let s := vertexCluster f v
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hL : ∀ {A B : Subalgebra (normRingOfIntegers L) (RatFunc L)} {x}, x ∈ A → x ∈ A ⊔ B :=
    fun {A B _} hx => (le_sup_left : A ≤ A ⊔ B) hx
  have hR' : ∀ {A B : Subalgebra (normRingOfIntegers L) (RatFunc L)} {x}, x ∈ B → x ∈ A ⊔ B :=
    fun {A B _} hx => (le_sup_right : B ≤ A ⊔ B) hx
  have hvarpi : ∀ {B : Subalgebra (normRingOfIntegers L) (RatFunc L)} {r c0 d0 : L},
      c0 ≠ 0 → ‖c0‖ < ‖d0‖ → (ratX L - ratC r) / ratC c0 ∈ B → ratC d0 / (ratX L - ratC r) ∈ B →
      ratC ((ϖ : L)⁻¹) ∈ B := fun {B r c0 d0} hc0 hlt h1 h2 => by
    have hgt : 1 < ‖d0 / c0‖ := by rw [norm_div]; exact (one_lt_div (norm_pos_iff.mpr hc0)).mpr hlt
    have hprod : ratC (d0 / c0) = ((ratX L - ratC r) / ratC c0) * (ratC d0 / (ratX L - ratC r)) := by
      rw [map_div₀]; field_simp [ratX_sub_ratC_ne_zero r, (map_ne_zero _).mpr hc0]
    exact varpi_inv_mem_of_norm_gt_one ϖ hϖ hgt (hprod ▸ mul_mem h1 h2)
  have hdiam_lt : ∀ {s₁ s₂ : ProperCluster L f}, s₁.1 ⊂ s₂.1 →
      ‖(ϖ : L) ^ clusterDepth ϖ hϖ f s₁‖ < ‖(ϖ : L) ^ clusterDepth ϖ hϖ f s₂‖ := fun {s₁ s₂} hss => by
    rw [norm_zpow, norm_zpow]
    exact zpow_lt_zpow_right_of_lt_one₀ (norm_varpi_pos ϖ hϖ) (norm_varpi_lt_one ϖ hϖ)
      (clusterDepth_lt_of_ssubset ϖ hϖ f hss)
  have hq_sm_self : ∀ (u : ProperCluster L f) {r : L}, r ∈ u.1 →
      (ratX L - ratC r) / ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f u) ∈ ringSm ϖ hϖ f u := fun u {r} hr => by
    rw [← xCoord_sub_rootOffset]
    exact sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f u hr) _)
  have hq_sm_prop : ∀ (u : ProperCluster L f) {r : L}, r ∈ properChildRoots f u →
      ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f u) / (ratX L - ratC r) ∈ ringSm ϖ hϖ f u := fun u {r} hr => by
    rw [show ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f u) / (ratX L - ratC r) = (xCoord ϖ hϖ f u - ratC (rootOffset ϖ hϖ f u r))⁻¹ by rw [xCoord_sub_rootOffset, inv_div]]
    exact (inv_smFactors_mem_ringSm ϖ hϖ f u).1 r hr
  have hq_sm_ext : ∀ (u : ProperCluster L f) {r : L}, r ∈ (polyRootSetIn L f) \ u.1 →
      ratC (finsetCenter u.1 - r) / (ratX L - ratC r) ∈ ringSm ϖ hϖ f u := fun u {r} hr => by
    rw [show ratC (finsetCenter u.1 - r) / (ratX L - ratC r) = (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f u / (finsetCenter u.1 - r)) * xCoord ϖ hϖ f u)⁻¹ by
      rw [one_add_ext_mul_xCoord ϖ hϖ f u (Finset.mem_sdiff.mp hr).2, inv_div]]
    exact (inv_smFactors_mem_ringSm ϖ hϖ f u).2 r hr
  have hprop_sub : ∀ {s₁ s₂ : ProperCluster L f}, s₂.1 ⊂ s₁.1 → ∀ {r : L}, r ∈ s₂.1 → r ∈ properChildRoots f s₁ := fun {s₁ s₂} hss {r} hr => by
    obtain ⟨w, hw, hrw⟩ := exists_childCluster_mem s₁.2.1 s₁.2.2 ((Finset.ssubset_iff_subset_ne.mp hss).1 hr)
    have hle : s₂.1 ⊆ w := by
      rcases isCluster_dichotomy s₂.2.1 hw.2.1 with h1 | h2 | hd
      · exact h1
      · exact (hw.2.2.2 s₂.1 s₂.2.1 h2 hss).symm ▸ Finset.Subset.refl _
      · exact absurd hd (Finset.not_disjoint_iff.mpr ⟨r, hr, hrw⟩)
    exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hw.2.1.1, hw⟩, s₂.2.2.trans (Finset.card_le_card hle)⟩, hrw⟩
  rcases i with ⟨⟨⟩⟩ | s₂ | t
  · -- `i = ∞`
    have hs_ne : s.1 ≠ polyRootSetIn L f := fun hR => hne ⟨some none, by dsimp [compChartToChartIdx]; rw [dite_eq_left hR]⟩
    have hq_inf : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (rootProper f hR2)) / (ratX L - ratC (finsetCenter s.1)) ∈ ringInf ϖ hϖ f hR2 := by
      rw [show ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (rootProper f hR2)) / (ratX L - ratC (finsetCenter s.1)) =
        zInfCoord ϖ hϖ f hR2 * (1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) (finsetCenter s.1)) * zInfCoord ϖ hϖ f hR2)⁻¹ by
        rw [one_sub_rootOffset_mul_zInf, inv_div]; dsimp only [zInfCoord, xCoord]; rw [inv_div]
        field_simp [ratX_sub_ratC_ne_zero (finsetCenter s.1), ratX_sub_ratC_ne_zero (finsetCenter (rootProper f hR2).1)]]
      exact mul_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) (inv_infFactor_mem_ringInf ϖ hϖ f hR2 (s.2.1.1 (finsetCenter_mem s.2.1.2.1)))
    exact hvarpi (zpow_ne_zero _ hϖ_ne) (hdiam_lt (s₁ := s) (s₂ := rootProper f hR2) (Finset.ssubset_iff_subset_ne.mpr ⟨s.2.1.1, hs_ne⟩))
      (hL (hq_sm_self s (finsetCenter_mem s.2.1.2.1))) (hR' hq_inf)
  · -- `i = s₂^{sm}`
    have hs_ne : s.1 ≠ s₂.1 := fun heq => hne ⟨none, congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext heq)⟩
    rcases isCluster_dichotomy s.2.1 s₂.2.1 with h12 | h21 | hdisj
    · have hss : s.1 ⊂ s₂.1 := Finset.ssubset_iff_subset_ne.mpr ⟨h12, hs_ne⟩
      exact hvarpi (zpow_ne_zero _ hϖ_ne) (hdiam_lt hss) (hL (hq_sm_self s (finsetCenter_mem s.2.1.2.1)))
        (hR' (hq_sm_prop s₂ (hprop_sub hss (finsetCenter_mem s.2.1.2.1))))
    · have hss : s₂.1 ⊂ s.1 := Finset.ssubset_iff_subset_ne.mpr ⟨h21, hs_ne.symm⟩
      exact hvarpi (zpow_ne_zero _ hϖ_ne) (hdiam_lt hss) (hR' (hq_sm_self s₂ (finsetCenter_mem s₂.2.1.2.1)))
        (hL (hq_sm_prop s (hprop_sub hss (finsetCenter_mem s₂.2.1.2.1))))
    · have hlt : ‖(ϖ : L) ^ clusterDepth ϖ hϖ f s‖ < ‖finsetCenter s₂.1 - finsetCenter s.1‖ := by
        rw [norm_zpow, norm_varpi_zpow_clusterDepth, norm_sub_rev]
        exact clusterDiam_lt_norm_sub_ext f s (finsetCenter_mem s.2.1.2.1) (s₂.2.1.1 (finsetCenter_mem s₂.2.1.2.1))
          (Finset.disjoint_right.mp hdisj (finsetCenter_mem s₂.2.1.2.1))
      exact hvarpi (zpow_ne_zero _ hϖ_ne) hlt (hL (hq_sm_self s (finsetCenter_mem s.2.1.2.1)))
        (hR' (hq_sm_ext s₂ (Finset.mem_sdiff.mpr ⟨s.2.1.1 (finsetCenter_mem s.2.1.2.1), Finset.disjoint_left.mp hdisj (finsetCenter_mem s.2.1.2.1)⟩)))
  · -- `i = t^{an}`
    let s₂ := parentProper f t
    have hch_t := isChildCluster_clusterParent t.1.2.1 t.2
    have hs_ne_t : s.1 ≠ t.1.1 := fun heq => hne ⟨some none, by
      dsimp only [compChartToChartIdx]; rw [dite_eq_right (heq ▸ t.2)]; exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Subtype.ext heq))⟩
    have hs_ne_s₂ : s.1 ≠ s₂.1 := fun heq => hne ⟨some (some ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr t.1.2.1.1, by rw [heq]; exact hch_t⟩, t.1.2.2⟩⟩), rfl⟩
    have hq_an_t : ∀ {r : L}, r ∈ t.1.1 → ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1) / (ratX L - ratC r) ∈ ringAn ϖ hϖ f t := fun {r} hr => by
      rw [show ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1) / (ratX L - ratC r) = vCoord ϖ hϖ f t * (1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t)⁻¹ by
        rw [one_sub_rootOffset_mul_vCoord, inv_div]; dsimp only [vCoord]; field_simp [ratX_sub_ratC_ne_zero r, ratX_sub_ratC_ne_zero (finsetCenter t.1.1)]]
      exact mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) ((inv_anFactors_mem_ringAn ϖ hϖ f t).1 r hr)
    have hq_an_st : ∀ {r : L}, r ∈ s₂.1 \ t.1.1 → ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s₂) / (ratX L - ratC r) ∈ ringAn ϖ hϖ f t := fun {r} hr => by
      rw [show ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s₂) / (ratX L - ratC r) = (uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s₂))⁻¹ by
        rw [uCoord_sub_offset, inv_div]]
      exact (inv_anFactors_mem_ringAn ϖ hϖ f t).2.1 r hr
    have hq_an_ext : ∀ {r : L}, r ∈ (polyRootSetIn L f) \ s₂.1 → ratC (finsetCenter t.1.1 - r) / (ratX L - ratC r) ∈ ringAn ϖ hϖ f t := fun {r} hr => by
      rw [show ratC (finsetCenter t.1.1 - r) / (ratX L - ratC r) = (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s₂ / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t)⁻¹ by
        rw [one_add_ext_mul_uCoord ϖ hϖ f t (Finset.mem_sdiff.mp hr).2, inv_div]]
      exact (inv_anFactors_mem_ringAn ϖ hϖ f t).2.2 r hr
    rcases isCluster_dichotomy s.2.1 t.1.2.1 with hst | hts | hdisj
    · exact hvarpi (zpow_ne_zero _ hϖ_ne) (hdiam_lt (Finset.ssubset_iff_subset_ne.mpr ⟨hst, hs_ne_t⟩))
        (hL (hq_sm_self s (finsetCenter_mem s.2.1.2.1))) (hR' (hq_an_t (hst (finsetCenter_mem s.2.1.2.1))))
    · have hss : s₂.1 ⊂ s.1 := by
        rcases isCluster_dichotomy s₂.2.1 s.2.1 with ha | hb | hd
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨ha, hs_ne_s₂.symm⟩
        · exact absurd (hch_t.2.2.2 s.1 s.2.1 hts (Finset.ssubset_iff_subset_ne.mpr ⟨hb, hs_ne_s₂⟩)) hs_ne_t
        · exact absurd hd (Finset.not_disjoint_iff.mpr ⟨finsetCenter t.1.1,
            (Finset.ssubset_iff_subset_ne.mp hch_t.2.2.1).1 (finsetCenter_mem t.1.2.1.2.1), hts (finsetCenter_mem t.1.2.1.2.1)⟩)
      exact hvarpi (zpow_ne_zero _ hϖ_ne) (hdiam_lt hss)
        (hR' (show uCoord ϖ hϖ f t ∈ ringAn ϖ hϖ f t from Algebra.subset_adjoin (Set.mem_insert _ _)))
        (hL (hq_sm_prop s (hprop_sub hss ((Finset.ssubset_iff_subset_ne.mp hch_t.2.2.1).1 (finsetCenter_mem t.1.2.1.2.1)))))
    · rcases isCluster_dichotomy s.2.1 s₂.2.1 with h1 | h2 | hd
      · exact hvarpi (zpow_ne_zero _ hϖ_ne) (hdiam_lt (Finset.ssubset_iff_subset_ne.mpr ⟨h1, hs_ne_s₂⟩))
          (hL (hq_sm_self s (finsetCenter_mem s.2.1.2.1)))
          (hR' (hq_an_st (Finset.mem_sdiff.mpr ⟨h1 (finsetCenter_mem s.2.1.2.1), Finset.disjoint_left.mp hdisj (finsetCenter_mem s.2.1.2.1)⟩)))
      · exact absurd hdisj (Finset.not_disjoint_iff.mpr ⟨finsetCenter t.1.1,
          h2 ((Finset.ssubset_iff_subset_ne.mp hch_t.2.2.1).1 (finsetCenter_mem t.1.2.1.2.1)), finsetCenter_mem t.1.2.1.2.1⟩)
      · have hrt_s₂ := (Finset.ssubset_iff_subset_ne.mp hch_t.2.2.1).1 (finsetCenter_mem t.1.2.1.2.1)
        have hlt : ‖(ϖ : L) ^ clusterDepth ϖ hϖ f s‖ < ‖finsetCenter t.1.1 - finsetCenter s.1‖ := by
          rw [norm_zpow, norm_varpi_zpow_clusterDepth, norm_sub_rev]
          exact clusterDiam_lt_norm_sub_ext f s (finsetCenter_mem s.2.1.2.1) (s₂.2.1.1 hrt_s₂) (Finset.disjoint_right.mp hd hrt_s₂)
        exact hvarpi (zpow_ne_zero _ hϖ_ne) hlt (hL (hq_sm_self s (finsetCenter_mem s.2.1.2.1)))
          (hR' (hq_an_ext (Finset.mem_sdiff.mpr ⟨s.2.1.1 (finsetCenter_mem s.2.1.2.1), Finset.disjoint_left.mp hd (finsetCenter_mem s.2.1.2.1)⟩)))

private lemma compChartToQuad_anParent_even_finite (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (v : ClusterVertex L f) (t : ProperChildOf f (vertexCluster f v)) (hev : Even t.1.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let d := denomAnUxBar ϖ hϖ f t.1
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L)
        (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] _ (compPoly ϖ hϖ f (vertexCluster f v)))) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
    TensorAlgHomFinite
      (compChartToQuad_anParent (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v t) := by
  intro _ d _ _
  dsimp only [compChartToQuad_anParent]
  refine tensorAlgHomFinite_dite_left hev ?_
  exact tensorAlgHomFinite_equiv_fst_val_equiv _
    (algFiberProd_module_finite
      (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t.1 hev) (evAnEvenChild ϖ hϖ f t.1 hev)
      (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t.1 hev)
      (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t.1 hev)) _ _

private lemma compChartToQuad_anParent_odd_finite (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (v : ClusterVertex L f) (t : ProperChildOf f (vertexCluster f v)) (hev : ¬ Even t.1.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let d := denomAnUxBar ϖ hϖ f t.1
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L)
        (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] _ (compPoly ϖ hϖ f (vertexCluster f v)))) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
    TensorAlgHomFinite
      (compChartToQuad_anParent (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v t) := by
  intro _ d _ _
  dsimp only [compChartToQuad_anParent]
  refine tensorAlgHomFinite_dite_right hev ?_
  let hodd := Nat.not_even_iff_odd.mp hev
  exact tensorAlgHomFinite_equiv_fst_val_equiv _
    (algFiberProd_module_finite
      (evAnOddParent ϖ hϖ f t.1 hodd) (evAnOddChild ϖ hϖ f t.1 hodd)
      (evAnOddParent_surjective ϖ hϖ f t.1 hodd)
      (evAnOddChild_surjective ϖ hϖ f t.1 hodd)) _ _

private lemma compChartToQuad_anParent_finite (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (v : ClusterVertex L f) (t : ProperChildOf f (vertexCluster f v)) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let d := denomAnUxBar ϖ hϖ f t.1
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L)
        (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] _ (compPoly ϖ hϖ f (vertexCluster f v)))) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
    TensorAlgHomFinite
      (compChartToQuad_anParent (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v t) := by
  intro _ d _ _
  by_cases hev : Even t.1.1.1.card
  · exact compChartToQuad_anParent_even_finite (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v t hev
  · exact compChartToQuad_anParent_odd_finite (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v t hev

private lemma compChartToQuad_anChild_even_finite (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let d := denomAnVBar ϖ hϖ f t
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L)
        (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] _ (hyperellipticInfPoly (compPoly ϖ hϖ f t.1)))) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
    TensorAlgHomFinite
      (compChartToQuad_anChild (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t) := by
  intro _ d _ _
  dsimp only [compChartToQuad_anChild]
  refine tensorAlgHomFinite_dite_left hev ?_
  exact tensorAlgHomFinite_snd_val_equiv _
    (algFiberProd_module_finite
      (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev) (evAnEvenChild ϖ hϖ f t hev)
      (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t hev)
      (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t hev))
    (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev)

private lemma compChartToQuad_anChild_odd_finite (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : ¬ Even t.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let d := denomAnVBar ϖ hϖ f t
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L)
        (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] _ (hyperellipticInfPoly (compPoly ϖ hϖ f t.1)))) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
    TensorAlgHomFinite
      (compChartToQuad_anChild (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t) := by
  intro _ d _ _
  dsimp only [compChartToQuad_anChild]
  refine tensorAlgHomFinite_dite_right hev ?_
  let hodd := Nat.not_even_iff_odd.mp hev
  exact tensorAlgHomFinite_snd_val_equiv _
    (algFiberProd_module_finite
      (evAnOddParent ϖ hϖ f t hodd) (evAnOddChild ϖ hϖ f t hodd)
      (evAnOddParent_surjective ϖ hϖ f t hodd) (evAnOddChild_surjective ϖ hϖ f t hodd))
    (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd)

private lemma compChartToQuad_anChild_finite (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let d := denomAnVBar ϖ hϖ f t
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L)
        (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] _ (hyperellipticInfPoly (compPoly ϖ hϖ f t.1)))) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
    TensorAlgHomFinite
      (compChartToQuad_anChild (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t) := by
  intro _ d _ _
  by_cases hev : Even t.1.1.card
  · exact compChartToQuad_anChild_even_finite (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev
  · exact compChartToQuad_anChild_odd_finite (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev

private lemma compChartToQuad_some_none_true_finite (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hR : (vertexCluster f v).1 = polyRootSetIn L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let d := compChartDenom ϖ hϖ f hR2 v (some none)
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L)
        (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] _ (compChartPoly ϖ hϖ f v (some none)))) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
    TensorAlgHomFinite
      (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)) := by
  intro _ d _ _
  dsimp only [compChartToQuad, compChartToChartIdx, compChartDenom, compChartPoly]
  let Q : ∀ (a : Decidable ((vertexCluster f v).1 = polyRootSetIn L f)),
      (let _ : Algebra (residueAlgCl L)
          (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
            (@dite _ ((vertexCluster f v).1 = polyRootSetIn L f) a
              (fun _ => Sum.inl ⟨()⟩) (fun hne => Sum.inr (Sum.inr ⟨vertexCluster f v, hne⟩)))
            ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
       let da := @dite _ ((vertexCluster f v).1 = polyRootSetIn L f) a
         (fun _ => denomInfBar ϖ hϖ f hR2) (fun hne => denomAnVBar ϖ hϖ f ⟨vertexCluster f v, hne⟩)
       let _ : Algebra (residueAlgCl L) (Localization.Away da) :=
         ((algebraMap (residueAlgCl L)[X] (Localization.Away da)).comp Polynomial.C).toAlgebra
       let _ : Algebra (residueAlgCl L)
           (QuadExt (Localization.Away da) (algebraMap (residueAlgCl L)[X] (Localization.Away da)
             (hyperellipticInfPoly (compPoly ϖ hϖ f (vertexCluster f v))))) :=
         ((algebraMap (Localization.Away da) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
       (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
           (@dite _ ((vertexCluster f v).1 = polyRootSetIn L f) a
             (fun _ => Sum.inl ⟨()⟩) (fun hne => Sum.inr (Sum.inr ⟨vertexCluster f v, hne⟩)))
           ⊗[normRingOfIntegers L] residueAlgCl L) →ₐ[residueAlgCl L]
         QuadExt (Localization.Away da) (algebraMap (residueAlgCl L)[X] (Localization.Away da)
           (hyperellipticInfPoly (compPoly ϖ hϖ f (vertexCluster f v))))) → Prop :=
    fun a φ =>
      let da := @dite _ ((vertexCluster f v).1 = polyRootSetIn L f) a
        (fun _ => denomInfBar ϖ hϖ f hR2) (fun hne => denomAnVBar ϖ hϖ f ⟨vertexCluster f v, hne⟩)
      let _ : Algebra (residueAlgCl L) (Localization.Away da) :=
        ((algebraMap (residueAlgCl L)[X] (Localization.Away da)).comp Polynomial.C).toAlgebra
      let _ : Algebra (residueAlgCl L)
          (QuadExt (Localization.Away da) (algebraMap (residueAlgCl L)[X] (Localization.Away da)
            (hyperellipticInfPoly (compPoly ϖ hϖ f (vertexCluster f v))))) :=
        ((algebraMap (Localization.Away da) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
      TensorAlgHomFinite φ
  exact id_decidable_falseTrueCases_isTrue_prop (Q _) _ _ hR
    (fun _ hd => eq_rec_prop Q hd.symm _ (tensorAlgHomFinite_equiv_comp_equiv _ _))

private lemma compChartToQuad_some_none_false_finite (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hR : (vertexCluster f v).1 ≠ polyRootSetIn L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let d := compChartDenom ϖ hϖ f hR2 v (some none)
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L)
        (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] _ (compChartPoly ϖ hϖ f v (some none)))) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
    TensorAlgHomFinite
      (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)) := by
  intro _ d _ _
  dsimp only [compChartToQuad, compChartToChartIdx, compChartDenom, compChartPoly]
  let Q : ∀ (a : Decidable ((vertexCluster f v).1 = polyRootSetIn L f)),
      (let _ : Algebra (residueAlgCl L)
          (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
            (@dite _ ((vertexCluster f v).1 = polyRootSetIn L f) a
              (fun _ => Sum.inl ⟨()⟩) (fun hne => Sum.inr (Sum.inr ⟨vertexCluster f v, hne⟩)))
            ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
       let da := @dite _ ((vertexCluster f v).1 = polyRootSetIn L f) a
         (fun _ => denomInfBar ϖ hϖ f hR2) (fun hne => denomAnVBar ϖ hϖ f ⟨vertexCluster f v, hne⟩)
       let _ : Algebra (residueAlgCl L) (Localization.Away da) :=
         ((algebraMap (residueAlgCl L)[X] (Localization.Away da)).comp Polynomial.C).toAlgebra
       let _ : Algebra (residueAlgCl L)
           (QuadExt (Localization.Away da) (algebraMap (residueAlgCl L)[X] (Localization.Away da)
             (hyperellipticInfPoly (compPoly ϖ hϖ f (vertexCluster f v))))) :=
         ((algebraMap (Localization.Away da) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
       (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
           (@dite _ ((vertexCluster f v).1 = polyRootSetIn L f) a
             (fun _ => Sum.inl ⟨()⟩) (fun hne => Sum.inr (Sum.inr ⟨vertexCluster f v, hne⟩)))
           ⊗[normRingOfIntegers L] residueAlgCl L) →ₐ[residueAlgCl L]
         QuadExt (Localization.Away da) (algebraMap (residueAlgCl L)[X] (Localization.Away da)
           (hyperellipticInfPoly (compPoly ϖ hϖ f (vertexCluster f v))))) → Prop :=
    fun a φ =>
      let da := @dite _ ((vertexCluster f v).1 = polyRootSetIn L f) a
        (fun _ => denomInfBar ϖ hϖ f hR2) (fun hne => denomAnVBar ϖ hϖ f ⟨vertexCluster f v, hne⟩)
      let _ : Algebra (residueAlgCl L) (Localization.Away da) :=
        ((algebraMap (residueAlgCl L)[X] (Localization.Away da)).comp Polynomial.C).toAlgebra
      let _ : Algebra (residueAlgCl L)
          (QuadExt (Localization.Away da) (algebraMap (residueAlgCl L)[X] (Localization.Away da)
            (hyperellipticInfPoly (compPoly ϖ hϖ f (vertexCluster f v))))) :=
        ((algebraMap (Localization.Away da) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
      TensorAlgHomFinite φ
  exact id_decidable_falseTrueCases_isFalse_prop (Q _) _ _ hR
    (fun hR' hd => eq_rec_prop Q hd.symm _
      (compChartToQuad_anChild_finite (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits ⟨vertexCluster f v, hR'⟩))

private lemma compChartToQuad_some_none_finite (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let d := compChartDenom ϖ hϖ f hR2 v (some none)
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L)
        (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] _ (compChartPoly ϖ hϖ f v (some none)))) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
    TensorAlgHomFinite
      (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)) := by
  intro _ d _ _
  by_cases hR : (vertexCluster f v).1 = polyRootSetIn L f
  · exact compChartToQuad_some_none_true_finite (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v hR
  · exact compChartToQuad_some_none_false_finite (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v hR

/-- Every chart ring homomorphism `compChartRingHom v α` is finite. -/
lemma compChartRingHom_finite (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    TensorAlgHomFinite
      (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α) := by
  intro _
  let dα := compChartDenom ϖ hϖ f hR2 v α
  let _ : Algebra (residueAlgCl L) (Localization.Away dα) :=
    ((algebraMap (residueAlgCl L)[X] (Localization.Away dα)).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L)
      (QuadExt (Localization.Away dα) (algebraMap (residueAlgCl L)[X] _ (compChartPoly ϖ hϖ f v α))) :=
    ((algebraMap (Localization.Away dα) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
  have hproj_surj : Function.Surjective (compChartQuadProj ϖ hϖ f hR2 v α).toRingHom := by
    cases v with
    | inl s => exact Function.surjective_id
    | inr sb =>
      rcases sb with ⟨s, b⟩
      intro a; refine ⟨⟨a, 0⟩, ?_⟩
      cases b
      · exact add_zero a
      · exact sub_zero a
  have hproj_fin : (compChartQuadProj ϖ hϖ f hR2 v α).toRingHom.Finite :=
    RingHom.Finite.of_surjective _ hproj_surj
  have hto_fin : TensorAlgHomFinite
      (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α) := by
    rcases α with _ | (_ | t)
    · exact subalg_quadExt_finite_of_heq (hS := rfl) (hd := rfl) (hq := rfl)
        (by dsimp only [compChartToQuad]; exact HEq.rfl)
        (tensorAlgHomFinite_equiv (coverChartSmEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v)))
    · exact compChartToQuad_some_none_finite (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v
    · exact subalg_quadExt_finite_of_heq (hS := rfl) (hd := rfl) (hq := rfl)
        (by dsimp only [compChartToQuad]; exact HEq.rfl)
        (compChartToQuad_anParent_finite (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v t)
  exact TensorAlgHomFinite.comp (compChartQuadProj ϖ hϖ f hR2 v α)
    (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α) hproj_fin hto_fin

/-- Exact preimage of `(specChartX₀ i).opensRange` under `clusterNormComp v`. -/
lemma clusterNormComp_preimage_specChartX₀ (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (i : ChartIdx L f) :
    let _ := specChartX₀_isOpenImmersion (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
    (∀ α : CompChartIdx f v, compChartToChartIdx f hR2 v α = i →
      let _ := compChartOpen_isOpenImmersion ϖ hϖ f hp hR2 v α
      (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v) ⁻¹ᵁ
        (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).opensRange =
      (compChartOpen ϖ hϖ f hp hR2 v α).opensRange) ∧
    ((¬ ∃ α : CompChartIdx f v, compChartToChartIdx f hR2 v α = i) →
      (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v) ⁻¹ᵁ
        (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).opensRange = ⊥) := by
  intro _
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  let νv := clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v
  let σi := specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  have _ : IsIntegral (clusterCompCurve ϖ hϖ f hp v).toScheme := SimplyBranched.smoothCurve_isIntegral _
  constructor
  · intro α hα _
    subst hα
    have _ : IsProper (clusterCompCurve ϖ hϖ f hp v).str := (clusterCompCurve ϖ hϖ f hp v).proper
    exact preimage_opensRange_eq_of_tensorAlgHomFinite νv
      (pullback.snd DH.str (closedPointMorph L)) (clusterCompCurve ϖ hϖ f hp v).str
      (clusterNormComp_over (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v)
      σi (compChartOpen ϖ hϖ f hp hR2 v α)
      (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α)
      (compChartRingHom_finite (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α)
      (compChartOpen_clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α)
      ⟨(Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v α).toRingHom)).base ⟨⊥, Ideal.isPrime_bot⟩⟩
  · intro hne
    let i₀ : ChartIdx L f := compChartToChartIdx f hR2 v none
    have hinv_base : ratC ((ϖ : L)⁻¹) ∈ (chartRing ϖ hϖ f hR2 i₀ ⊔ chartRing ϖ hϖ f hR2 i :
        Subalgebra (normRingOfIntegers L) (RatFunc L)) :=
      varpi_inv_mem_ringSm_sup_chartRing ϖ hϖ f hR2 v i hne
    have hbase_le : (chartRing ϖ hϖ f hR2 i₀ ⊔ chartRing ϖ hϖ f hR2 i).map
        ((Algebra.ofId (RatFunc L) (CoverAmbientField L c f)).restrictScalars (normRingOfIntegers L)) ≤
        DH.A i₀ ⊔ DH.A i := by
      rw [Subalgebra.map_le, sup_le_iff]
      exact ⟨fun a ha => (le_sup_left : DH.A i₀ ≤ DH.A i₀ ⊔ DH.A i)
               (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i₀ ⟨a, ha⟩).2,
             fun a ha => (le_sup_right : DH.A i ≤ DH.A i₀ ⊔ DH.A i)
               (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⟨a, ha⟩).2⟩
    have hinv_sup : (⟨ratC ((ϖ : L)⁻¹), 0⟩ : CoverAmbientField L c f) ∈ (DH.A i₀ ⊔ DH.A i : Subalgebra _ _) :=
      hbase_le ⟨ratC ((ϖ : L)⁻¹), hinv_base, rfl⟩
    have hϖ_val : ((algebraMap (normRingOfIntegers L) (DH.A i₀) ϖ : DH.A i₀) : CoverAmbientField L c f) =
        ⟨ratC (ϖ : L), 0⟩ :=
      (IsScalarTower.algebraMap_apply (normRingOfIntegers L) (RatFunc L) (CoverAmbientField L c f) ϖ).trans
        (QuadExt.ext rfl rfl)
    have hmul1 : (⟨⟨ratC ((ϖ : L)⁻¹), 0⟩, hinv_sup⟩ : (DH.A i₀ ⊔ DH.A i : Subalgebra _ _)) *
        ⟨(algebraMap (normRingOfIntegers L) (DH.A i₀) ϖ).1,
          mem_sup_left_subalg ((algebraMap (normRingOfIntegers L) (DH.A i₀) ϖ).2)⟩ = 1 := by
      apply Subtype.ext
      change (⟨ratC ((ϖ : L)⁻¹), 0⟩ : CoverAmbientField L c f) *
          ((algebraMap (normRingOfIntegers L) (DH.A i₀) ϖ : DH.A i₀) : CoverAmbientField L c f) = 1
      rw [hϖ_val]
      apply QuadExt.ext
      · simp only [quadExt_one_fst, quadExt_mul_fst, mul_zero, add_zero]
        rw [← map_mul, inv_mul_cancel₀ (fun h0 => hϖ.ne_zero (Subtype.ext h0)), map_one]
      · simp
    have _ := subringGlueBaseChart_isOpenImmersion (k := residueAlgCl L) DH i
    exact subringGlue_preimage_eq_bot_of_inv (k := residueAlgCl L) DH i₀ i νv
      (compChartOpen ϖ hϖ f hp hR2 v none) (compChartToFuncField ϖ hϖ f hR2 v none)
      (compChartToFuncField_open_dominant ϖ hϖ f hp hR2 v).denseRange
      (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none)
      (compChartOpen_clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none)
      ((resBar_eq_zero_iff ϖ).mpr (norm_varpi_lt_one ϖ hϖ)) ⟨⟨ratC ((ϖ : L)⁻¹), 0⟩, hinv_sup⟩ hmul1

/-! ## Section 2: Affine Pullback Isomorphism `chartPreimageIso` -/

/-- Vertices of `ClusterVertex L f` possessing a chart mapping to `i : ChartIdx L f`. -/
abbrev ChartPreimageIdx (hR2 : 2 ≤ (polyRootSetIn L f).card) (i : ChartIdx L f) : Type u :=
  { v : ClusterVertex L f // ∃ α : CompChartIdx f v, compChartToChartIdx f hR2 v α = i }

/-- Total coordinate ring of the pullback of `clusterNorm` over `specChartX₀ i`. -/
abbrev chartPreimageRing (hR2 : 2 ≤ (polyRootSetIn L f).card) (i : ChartIdx L f) : Type u :=
  ∀ s : ChartPreimageIdx f hR2 i, compChartRing ϖ hϖ f hR2 s.1 s.2.choose

instance instAlgebraChartPreimageRing (hR2 : 2 ≤ (polyRootSetIn L f).card) (i : ChartIdx L f) :
    Algebra (residueAlgCl L) (chartPreimageRing ϖ hϖ f hR2 i) :=
  Pi.algebra _ _

/-- Single component map `DH.A i ⊗[𝒪_L] k̄ →ₐ[k̄] compChartRing s.1 s.2.choose`. -/
def chartPreimageFactorHom (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f) (s : ChartPreimageIdx f hR2 i) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L) →ₐ[residueAlgCl L]
      compChartRing ϖ hϖ f hR2 s.1 s.2.choose :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  algHomCastDomain (S := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    s.2.choose_spec
    (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 s.1 s.2.choose)

/-- Product ring hom `DH.A i ⊗[𝒪_L] k̄ →ₐ[k̄] chartPreimageRing i`. -/
def chartPreimageRingHom (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L) →ₐ[residueAlgCl L]
      chartPreimageRing ϖ hϖ f hR2 i :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  AlgHom.pi (chartPreimageFactorHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i)

lemma chartPreimage_hcomm (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f) (s : ChartPreimageIdx f hR2 i) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    compChartOpen ϖ hϖ f hp hR2 s.1 s.2.choose ≫
        clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 s.1 =
      Spec.map (CommRingCat.ofHom
          (chartPreimageFactorHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i s).toRingHom) ≫
        specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i := by
  intro _ _
  rw [compChartOpen_clusterNormComp]
  dsimp only [compChartToX₀, chartPreimageFactorHom]
  exact algHomCastDomain_specMap
    (S := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (fun j => specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 j)
    s.2.choose_spec
    (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 s.1 s.2.choose)

lemma chartPreimage_hpre (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f)
    [IsOpenImmersion (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i)] :
    ∀ (v : ClusterVertex L f) (y : (clusterCompCurve ϖ hϖ f hp v).toScheme),
      y ∈ (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v) ⁻¹ᵁ
          (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).opensRange →
      ∃ (s : ChartPreimageIdx f hR2 i) (hs : s.1 = v)
        (P : Spec (.of (compChartRing ϖ hϖ f hR2 s.1 s.2.choose))),
        (compChartOpen ϖ hϖ f hp hR2 s.1 s.2.choose).base P = hs.symm ▸ y := by
  intro v y hy_in
  have hv_ex : ∃ α : CompChartIdx f v, compChartToChartIdx f hR2 v α = i := by
    by_contra hno
    have hbot := (clusterNormComp_preimage_specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v i).2 hno
    rw [hbot] at hy_in; exact hy_in
  let s : ChartPreimageIdx f hR2 i := ⟨v, hv_ex⟩
  have _ := compChartOpen_isOpenImmersion ϖ hϖ f hp hR2 s.1 s.2.choose
  have hy_open : y ∈ (compChartOpen ϖ hϖ f hp hR2 s.1 s.2.choose).opensRange := by
    rw [← (clusterNormComp_preimage_specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v i).1
      s.2.choose s.2.choose_spec]; exact hy_in
  obtain ⟨P, hP⟩ := hy_open
  exact ⟨s, rfl, P, hP⟩

/-- Canonical isomorphism `Spec (chartPreimageRing i) ≅ pullback clusterNorm (specChartX₀ i)`. -/
def chartPreimageIso (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f) :
    Spec (.of (chartPreimageRing ϖ hϖ f hR2 i)) ≅
      pullback (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
        (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let _ := specChartX₀_isOpenImmersion (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  let _ : ∀ s : ChartPreimageIdx f hR2 i, IsOpenImmersion (compChartOpen ϖ hϖ f hp hR2 s.1 s.2.choose) :=
    fun s => compChartOpen_isOpenImmersion ϖ hϖ f hp hR2 s.1 s.2.choose
  let _ : Fintype (ClusterVertex L f) := inferInstance
  let _ : Finite (ChartPreimageIdx f hR2 i) := inferInstance
  sigmaPullbackOpenSpecIso (fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).toScheme)
    (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (sigma_ι_clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i)
    Subtype.val Subtype.val_injective
    (fun s : ChartPreimageIdx f hR2 i => compChartRing ϖ hϖ f hR2 s.1 s.2.choose)
    (fun s : ChartPreimageIdx f hR2 i => compChartOpen ϖ hϖ f hp hR2 s.1 s.2.choose)
    (chartPreimageFactorHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i)
    (fun s => chartPreimage_hcomm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i s)
    (chartPreimage_hpre (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i)

lemma chartPreimageIso_snd (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    (chartPreimageIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).hom ≫
        pullback.snd (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
          (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i) =
      Spec.map (CommRingCat.ofHom
        (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).toRingHom) := by
  intro _ _
  have _ := specChartX₀_isOpenImmersion (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  have _ : ∀ s : ChartPreimageIdx f hR2 i, IsOpenImmersion (compChartOpen ϖ hϖ f hp hR2 s.1 s.2.choose) :=
    fun s => compChartOpen_isOpenImmersion ϖ hϖ f hp hR2 s.1 s.2.choose
  let _ : Fintype (ClusterVertex L f) := inferInstance
  have _ : Finite (ChartPreimageIdx f hR2 i) := inferInstance
  exact sigmaPullbackOpenSpecIso_snd (fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).toScheme)
    (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (sigma_ι_clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i)
    Subtype.val Subtype.val_injective
    (fun s : ChartPreimageIdx f hR2 i => compChartRing ϖ hϖ f hR2 s.1 s.2.choose)
    (fun s : ChartPreimageIdx f hR2 i => compChartOpen ϖ hϖ f hp hR2 s.1 s.2.choose)
    (chartPreimageFactorHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i)
    (fun s => chartPreimage_hcomm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i s)
    (chartPreimage_hpre (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i)

lemma chartPreimageIso_factor_fst (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f) (s : ChartPreimageIdx f hR2 i) :
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun s : ChartPreimageIdx f hR2 i => compChartRing ϖ hϖ f hR2 s.1 s.2.choose) s)) ≫
        (chartPreimageIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).hom ≫
        pullback.fst (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
          (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i) =
      compChartOpen ϖ hϖ f hp hR2 s.1 s.2.choose ≫
        Sigma.ι (fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).toScheme) s.1 := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  have _ := specChartX₀_isOpenImmersion (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  have _ : ∀ s : ChartPreimageIdx f hR2 i, IsOpenImmersion (compChartOpen ϖ hϖ f hp hR2 s.1 s.2.choose) :=
    fun s => compChartOpen_isOpenImmersion ϖ hϖ f hp hR2 s.1 s.2.choose
  let _ : Fintype (ClusterVertex L f) := inferInstance
  have _ : Finite (ChartPreimageIdx f hR2 i) := inferInstance
  exact sigmaPullbackOpenSpecIso_factor_fst (fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).toScheme)
    (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (sigma_ι_clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i)
    Subtype.val Subtype.val_injective
    (fun s : ChartPreimageIdx f hR2 i => compChartRing ϖ hϖ f hR2 s.1 s.2.choose)
    (fun s : ChartPreimageIdx f hR2 i => compChartOpen ϖ hϖ f hp hR2 s.1 s.2.choose)
    (chartPreimageFactorHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i)
    (fun s => chartPreimage_hcomm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i s)
    (chartPreimage_hpre (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i) s

end SpecialFibreNormFibersHelpers

end SimplyBranched.Conductors.DDMM
