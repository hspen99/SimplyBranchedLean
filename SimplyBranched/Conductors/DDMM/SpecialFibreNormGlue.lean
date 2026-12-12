/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreNormGlueHelpers

/-!
# Gluing the Normalization Morphism `ν : ∐ C_v ⟶ X₀`

Finishes generic-point agreement on child annulus charts (`compChartToX₀_generic_eq_anChild`,
`compChartToX₀_generic_eq`), proves pairwise overlap compatibility (`compChartToX₀_overlap_eq`)
via `ext_of_isDominant_of_isSeparated`, and glues `clusterNormComp` (`ν_v`) and `clusterNorm` (`ν`).
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial TensorProduct IntermediateField

universe u

section SpecialFibreNormGlue

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])

private lemma compChartToQuad_anChild_v_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hne : (vertexCluster f v).1 ≠ polyRootSetIn L f)
    (q_i : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v (some none)))
    (hqi_val : (q_i : CoverAmbientField L c f) = ⟨vCoord ϖ hϖ f ⟨vertexCluster f v, hne⟩, 0⟩) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
      (q_i ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨algebraMap (residueAlgCl L)[X] _ Polynomial.X, algebraMap (residueAlgCl L)[X] _ 0⟩ := by
  intro _
  let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨vertexCluster f v, hne⟩
  let q_an : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t :=
    ⟨⟨vCoord ϖ hϖ f t, 0⟩, by
      dsimp only [coverRingAn]
      split_ifs <;> exact ⟨Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)), by simp⟩⟩
  have hv_bar := congrArg Prod.snd (chartBaseAnEquiv_v ϖ hϖ f t)
  by_cases hev : Even t.1.1.card
  · refine compChartToQuad_anChild_even_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits
      hR2 v hne hev q_i q_an hqi_val Polynomial.X 0 ?_
    exact (coverChartAnEvenEquiv_tmul_one_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev
      q_an ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ 0
      rfl (zero_div _)).trans
      ((quadExt_mk_mul_zero hv_bar
        (congrArg (fun z => z.1.2)
          (tmul_one_map_zero_algEquiv (chartBaseAnEquiv ϖ hϖ f t) (rfl : (0 : ringAn ϖ hϖ f t) = 0)))).trans
        (QuadExt.ext rfl ((algebraMap (residueAlgCl L)[X] _).map_zero).symm))
  · have hodd := Nat.not_even_iff_odd.mp hev
    refine compChartToQuad_anChild_odd_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits
      hR2 v hne hev q_i q_an hqi_val Polynomial.X 0 ?_
    have h1 := congrArg Prod.snd (coverChartAnOddEquiv_base (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd
      ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ q_an.2)
    exact h1.trans (QuadExt.ext hv_bar ((algebraMap (residueAlgCl L)[X] _).map_zero).symm)

private lemma anChild_y_field_eq (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let h_t : ℕ := ((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)) / 2).toNat
    let g_t : RatFunc L := (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose *
      (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹
    let w : RatFunc L := ratC ((ϖ : L) ^ h_t) / uCoord ϖ hϖ f t
    (⟨ratC (anScaleRatio (p := p) ϖ hϖ f hp S t)⁻¹, 0⟩ : CoverAmbientField L c f) *
      (if Even t.1.1.card then (⟨0, g_t⟩ : CoverAmbientField L c f) else ⟨0, w * g_t⟩) =
      (⟨vCoord ϖ hϖ f t, 0⟩ : CoverAmbientField L c f) ^ ((t.1.1.card + 1) / 2) *
        ⟨0, (ratC (S.β t.1))⁻¹⟩ := by
  intro h_t g_t w
  rw [quadExt_mk_zero_pow]
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hγ_ne := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.1
  have hv_ne : vCoord ϖ hϖ f t ≠ 0 :=
    div_ne_zero ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)) (ratX_sub_ratC_ne_zero _)
  have h2ht : clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t) = 2 * (h_t : ℤ) := by
    have hss : t.1.1 ⊂ (parentProper f t).1 := (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1
    have hlt := clusterDepth_lt_of_ssubset ϖ hϖ f hss
    obtain ⟨a, ha⟩ := heven_d t.1; obtain ⟨b, hb⟩ := heven_d (parentProper f t); dsimp only [h_t]; omega
  have hdiv : (clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)) / 2 = (h_t : ℤ) := by
    rw [h2ht]; exact Int.mul_ediv_cancel_left (h_t : ℤ) (by decide)
  have huv : uCoord ϖ hϖ f t * vCoord ϖ hϖ f t = ratC ((ϖ : L) ^ (2 * h_t)) := by
    have h1 := uCoord_mul_vCoord ϖ hϖ f t
    rw [h2ht, show (2 : ℤ) * (h_t : ℤ) = ((2 * h_t : ℕ) : ℤ) by push_cast; rfl, zpow_natCast] at h1
    exact h1
  have hu_eq : uCoord ϖ hϖ f t = ratC ((ϖ : L) ^ (2 * h_t)) / vCoord ϖ hϖ f t :=
    eq_div_of_mul_eq hv_ne huv
  let k := t.1.1.card / 2
  by_cases hev : Even t.1.1.card
  · rw [ite_eq_left hev]
    apply QuadExt.ext
    · simp
    · simp only [quadExt_mul_snd, zero_mul, add_zero]
      have hnk : (t.1.1.card + 1) / 2 = k := by obtain ⟨m, hm⟩ := hev; dsimp only [k]; omega
      have h2k : (t.1.1.card : ℤ) = 2 * (k : ℤ) := by obtain ⟨m, hm⟩ := hev; dsimp only [k]; omega
      have hexp : -((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)) / 2) * (t.1.1.card : ℤ) =
          -((2 * h_t * k : ℕ) : ℤ) := by rw [hdiv, h2k]; push_cast; ring
      dsimp only [anScaleRatio, g_t]; rw [hexp, zpow_neg, zpow_natCast, hu_eq, div_pow, ← map_pow, ← pow_mul, hnk]
      rw [map_inv₀, map_div₀, map_mul, map_inv₀, inv_div]
      dsimp only [k]
      field_simp [(map_ne_zero _).mpr hγ_ne, (map_ne_zero _).mpr (S.β_ne t.1),
        (map_ne_zero _).mpr (pow_ne_zero _ hϖ_ne), pow_ne_zero _ hv_ne]
      have hγc_ne : ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose ≠ 0 := (map_ne_zero _).mpr hγ_ne
      have hϖk_ne : ratC ((ϖ : L) ^ (2 * h_t * k)) ≠ 0 := (map_ne_zero _).mpr (pow_ne_zero _ hϖ_ne)
      exact div_self (mul_ne_zero hγc_ne hϖk_ne)
  · rw [ite_eq_right hev]
    apply QuadExt.ext
    · simp
    · simp only [quadExt_mul_snd, zero_mul, add_zero]
      have hodd := Nat.not_even_iff_odd.mp hev
      have hnk : (t.1.1.card + 1) / 2 = k + 1 := by obtain ⟨m, hm⟩ := hodd; dsimp only [k]; omega
      have h2k1 : (t.1.1.card : ℤ) = 2 * (k : ℤ) + 1 := by obtain ⟨m, hm⟩ := hodd; dsimp only [k]; omega
      have hexp : -((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)) / 2) * (t.1.1.card : ℤ) =
          -((h_t * (2 * k + 1) : ℕ) : ℤ) := by rw [hdiv, h2k1]; push_cast; ring
      have hpow_w : (ϖ : L) ^ (2 * h_t * (k + 1)) = (ϖ : L) ^ h_t * (ϖ : L) ^ (h_t * (2 * k + 1)) := by
        rw [← pow_add]; congr 1; ring
      dsimp only [anScaleRatio, w, g_t]; rw [hexp, zpow_neg, zpow_natCast, hnk, hu_eq]
      rw [div_pow, map_inv₀, map_div₀, map_mul, map_inv₀, inv_div]
      have h1 : (ratC ((ϖ : L) ^ (2 * h_t))) ^ k * ratC ((ϖ : L) ^ (2 * h_t)) =
          ratC ((ϖ : L) ^ h_t) * ratC ((ϖ : L) ^ (h_t * (2 * k + 1))) := by
        rw [← map_pow, ← map_mul, ← pow_succ, ← pow_mul, hpow_w, map_mul]
      have hw_ne : ratC ((ϖ : L) ^ (2 * h_t)) ≠ 0 := (map_ne_zero _).mpr (pow_ne_zero _ hϖ_ne)
      have hwh_ne : ratC ((ϖ : L) ^ h_t) ≠ 0 := (map_ne_zero _).mpr (pow_ne_zero _ hϖ_ne)
      have hw3_ne : ratC ((ϖ : L) ^ (h_t * (2 * k + 1))) ≠ 0 := (map_ne_zero _).mpr (pow_ne_zero _ hϖ_ne)
      calc ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose /
            (ratC (S.β t.1) * (ratC ((ϖ : L) ^ (h_t * (2 * k + 1))))⁻¹) *
            (ratC ((ϖ : L) ^ h_t) / (ratC ((ϖ : L) ^ (2 * h_t)) / vCoord ϖ hϖ f t) *
              (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose *
                (ratC ((ϖ : L) ^ (2 * h_t)) ^ k / (vCoord ϖ hϖ f t) ^ k))⁻¹)
          = (ratC ((ϖ : L) ^ h_t) * ratC ((ϖ : L) ^ (h_t * (2 * k + 1)))) /
            (ratC ((ϖ : L) ^ (2 * h_t)) ^ k * ratC ((ϖ : L) ^ (2 * h_t))) *
            ((vCoord ϖ hϖ f t) ^ (k + 1) * (ratC (S.β t.1))⁻¹) := by
            rw [pow_succ]
            field_simp [(map_ne_zero _).mpr hγ_ne, (map_ne_zero _).mpr (S.β_ne t.1), hv_ne, hw_ne, hwh_ne, hw3_ne]
            exact div_self ((map_ne_zero _).mpr hγ_ne)
        _ = (vCoord ϖ hϖ f t) ^ (k + 1) * (ratC (S.β t.1))⁻¹ := by
            rw [h1, div_self (mul_ne_zero hwh_ne hw3_ne), one_mul]

private lemma anChild_y_witness (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hne : (vertexCluster f v).1 ≠ polyRootSetIn L f)
    (q_i : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v (some none)))
    (hqi_val : (q_i : CoverAmbientField L c f) = ⟨vCoord ϖ hϖ f ⟨vertexCluster f v, hne⟩, 0⟩)
    (hψ_v : let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      compChartToFuncField ϖ hϖ f hR2 v (some none)
        (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
          (q_i ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))) =
        algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v) ((ratX (residueAlgCl L))⁻¹)) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    ∃ (n : ℕ) (y : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (compChartToChartIdx f hR2 v (some none))),
      (y : CoverAmbientField L c f) = (q_i : CoverAmbientField L c f) ^ n * ⟨0, (ratC (S.β (vertexCluster f v)))⁻¹⟩ ∧
      compChartToFuncField ϖ hϖ f hR2 v (some none)
        (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
          (y ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))) =
        (compChartToFuncField ϖ hϖ f hR2 v (some none)
          (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
            (q_i ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)))) ^ n *
        compChartToFuncField ϖ hϖ f hR2 v none
          (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none
            ((⟨⟨0, (ratC (S.β (vertexCluster f v)))⁻¹⟩, ⟨zero_mem _, by
              rw [div_self (inv_ne_zero ((map_ne_zero _).mpr (S.β_ne (vertexCluster f v))))]; exact one_mem _⟩⟩ :
              coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v)) ⊗ₜ[normRingOfIntegers L]
              (1 : residueAlgCl L))) := by
  intro _
  let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨vertexCluster f v, hne⟩
  have hi_eq : compChartToChartIdx f hR2 v (some none) = Sum.inr (Sum.inr t) := by
    dsimp only [compChartToChartIdx]; rw [dite_eq_right hne]
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hγ_ne := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.1
  have hu_ne : uCoord ϖ hϖ f t ≠ 0 :=
    div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  let g_t : RatFunc L := (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose *
    (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹
  have hg_ne : g_t ≠ 0 := inv_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hγ_ne) (pow_ne_zero _ hu_ne))
  have ha_norm := norm_anScaleRatio_eq_one (p := p) ϖ hϖ f hp hc S heven_d t
  have ha_ne : anScaleRatio (p := p) ϖ hϖ f hp S t ≠ 0 := norm_ne_zero_iff.mp (by rw [ha_norm]; exact one_ne_zero)
  let aInv : normRingOfIntegers L :=
    ⟨(anScaleRatio (p := p) ϖ hϖ f hp S t)⁻¹, mem_normRingOfIntegers_iff.mpr (by rw [norm_inv, ha_norm, inv_one])⟩
  have haInv_bar : resBar L aInv = (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have hmul : aInv * ⟨anScaleRatio (p := p) ϖ hϖ f hp S t, mem_normRingOfIntegers_iff.mpr ha_norm.le⟩ = 1 :=
      Subtype.ext (inv_mul_cancel₀ ha_ne)
    simpa [anScaleBar] using congrArg (resBar L) hmul
  let h_t : ℕ := ((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)) / 2).toNat
  let w : RatFunc L := ratC ((ϖ : L) ^ h_t) / uCoord ϖ hϖ f t
  let genAn : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t :=
    if hev : Even t.1.1.card then
      ⟨⟨0, g_t⟩, by dsimp only [coverRingAn]; rw [dite_eq_left hev]; exact ⟨zero_mem _, by rw [div_self hg_ne]; exact one_mem _⟩⟩
    else
      ⟨⟨0, w * g_t⟩, by
        dsimp only [coverRingAn]; rw [dite_eq_right hev]
        exact ⟨zero_mem _, by rw [mul_div_cancel_right₀ _ hg_ne]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩⟩
  let y_target : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t :=
    algebraMap (normRingOfIntegers L) _ aInv * genAn
  let y_cov : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v (some none)) :=
    ⟨y_target.1, by rw [hi_eq]; exact y_target.2⟩
  have hto_y : compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
      (y_cov ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨algebraMap (residueAlgCl L)[X] _ 0, algebraMap (residueAlgCl L)[X] _ (anChildUnitPoly ϖ hϖ f t)⟩ := by
    by_cases hev : Even t.1.1.card
    · exact compChartToQuad_anChild_y_even (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits
        hR2 v hne hev aInv haInv_bar genAn (congrArg Subtype.val (dite_eq_left hev)) y_cov rfl
    · exact compChartToQuad_anChild_y_odd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits
        hR2 v hne hev aInv haInv_bar genAn (congrArg Subtype.val (dite_eq_right hev)) y_cov rfl
  refine ⟨(t.1.1.card + 1) / 2, y_cov, ?_, ?_⟩
  · change (y_target : CoverAmbientField L c f) = (q_i : CoverAmbientField L c f) ^ ((t.1.1.card + 1) / 2) * ⟨0, (ratC (S.β t.1))⁻¹⟩
    rw [hqi_val]
    have haInv_val : ((algebraMap (normRingOfIntegers L)
        (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t) aInv :
        coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t) : CoverAmbientField L c f) =
        ⟨ratC (anScaleRatio (p := p) ϖ hϖ f hp S t)⁻¹, 0⟩ :=
      (IsScalarTower.algebraMap_apply (normRingOfIntegers L) (RatFunc L) (CoverAmbientField L c f) aInv).trans
        (QuadExt.ext rfl rfl)
    have hgen_val : (genAn : CoverAmbientField L c f) =
        if Even t.1.1.card then ⟨0, g_t⟩ else ⟨0, w * g_t⟩ := by
      by_cases hev : Even t.1.1.card
      · exact (congrArg Subtype.val (dite_eq_left hev)).trans (ite_eq_left hev).symm
      · exact (congrArg Subtype.val (dite_eq_right hev)).trans (ite_eq_right hev).symm
    exact ((Subalgebra.coe_mul _ _ _).trans (congrArg₂ (· * ·) haInv_val hgen_val)).trans
      (anChild_y_field_eq (p := p) ϖ hϖ c f hp S heven_d t)
  · exact eval_eq_pow_mul_of_eq' hψ_v
      (compChartToFuncField_anChild_y_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits
        hR2 v hne y_cov hto_y)

private lemma compChartToX₀_generic_eq_anChild (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hne : (vertexCluster f v).1 ≠ polyRootSetIn L f) :
    Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v (some none)).toRingHom) ≫
        compChartToX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none) =
      Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v none).toRingHom) ≫
        compChartToX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none := by
  let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨vertexCluster f v, hne⟩
  have hi_eq : compChartToChartIdx f hR2 v (some none) = Sum.inr (Sum.inr t) := by
    dsimp only [compChartToChartIdx]; rw [dite_eq_right hne]
  have hAiP : chartRing ϖ hϖ f hR2 (compChartToChartIdx f hR2 v (some none)) ≤ ringPunct ϖ hϖ f (vertexCluster f v) := by
    rw [hi_eq]; exact ringAn_le_ringPunct_self ϖ hϖ f t
  have hv_mem : vCoord ϖ hϖ f t ∈ chartRing ϖ hϖ f hR2 (compChartToChartIdx f hR2 v (some none)) := by
    rw [hi_eq]; exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  let h_i : chartRing ϖ hϖ f hR2 (compChartToChartIdx f hR2 v (some none)) := ⟨vCoord ϖ hϖ f t, hv_mem⟩
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hhi_ne : (h_i : RatFunc L) ≠ 0 :=
    div_ne_zero ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)) (ratX_sub_ratC_ne_zero _)
  refine generic_eq_of_punct_loc ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
    hAiP h_i hhi_ne (isLoc_ringPunct_of_anChild_eq ϖ hϖ f hR2 hi_eq hAiP h_i rfl) ?_
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (compChartToChartIdx f hR2 v (some none)) ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  let φ_ch := (compChartToFuncField ϖ hϖ f hR2 v (some none)).comp
    (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none))
  let q_i := chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
    (compChartToChartIdx f hR2 v (some none)) h_i
  have hqi_val : (q_i : CoverAmbientField L c f) = ⟨vCoord ϖ hϖ f t, 0⟩ := QuadExt.ext rfl rfl
  have hto_v := compChartToQuad_anChild_v_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits
    hR2 v hne q_i hqi_val
  have hψ_v : φ_ch (q_i ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v) ((ratX (residueAlgCl L))⁻¹) := by
    refine compChartToFuncField_ringHom_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
      v (some none) q_i hto_v ((eval_toFunc_of_quad_inf ϖ hϖ f hR2 v Polynomial.X 0).trans ?_)
    cases v with
    | inl _ =>
      exact QuadExt.ext (Polynomial.aeval_X _)
        ((congrArg (· / _) (map_zero (Polynomial.aeval ((ratX (residueAlgCl L))⁻¹)))).trans (zero_div _))
    | inr sb =>
      rcases sb with ⟨_, b⟩
      cases b
      · exact (congrArg₂ (· + ·) (Polynomial.aeval_X ((ratX (residueAlgCl L))⁻¹))
          (map_zero (Polynomial.aeval ((ratX (residueAlgCl L))⁻¹)))).trans (add_zero _)
      · exact (congrArg₂ (· - ·) (Polynomial.aeval_X ((ratX (residueAlgCl L))⁻¹))
          (map_zero (Polynomial.aeval ((ratX (residueAlgCl L))⁻¹)))).trans (sub_zero _)
  refine ⟨?_, ⟨1, 1, ?_, ?_⟩, ?_⟩
  · exact fun h0 => (map_ne_zero (algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v))).mpr
      (inv_ne_zero (ratX_ne_zero _)) (hψ_v.symm.trans h0)
  · exact vCoord_mul_xCoord_quadExt ϖ hϖ c f t
  · exact eval_one_eq_pow_one_mul_inv' φ_ch (ratX_ne_zero _) hψ_v
      (compChartToFuncField_sm_x (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v)
  · exact anChild_y_witness (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits
      hR2 v hne q_i hqi_val hψ_v

/-- All chart morphisms `compChartToX₀ v α` agree on the generic point `Spec (CompFuncField v)`. -/
lemma compChartToX₀_generic_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v) :
    Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v α).toRingHom) ≫
        compChartToX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α =
      Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v none).toRingHom) ≫
        compChartToX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none := by
  rcases α with _ | (_ | t)
  · rfl
  · by_cases hR : (vertexCluster f v).1 = polyRootSetIn L f
    · exact compChartToX₀_generic_eq_inf ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v hR
    · exact compChartToX₀_generic_eq_anChild ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v hR
  · exact compChartToX₀_generic_eq_anParent ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v t

/-! ## Pairwise Overlap Compatibility & Glued Normalization `clusterNorm` -/

lemma compChartToX₀_overlap_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α β : CompChartIdx f v) :
    pullback.fst (compChartOpen ϖ hϖ f hp hR2 v α) (compChartOpen ϖ hϖ f hp hR2 v β) ≫
        compChartToX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α =
      pullback.snd (compChartOpen ϖ hϖ f hp hR2 v α) (compChartOpen ϖ hϖ f hp hR2 v β) ≫
        compChartToX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v β := by
  have _ : IsProper (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) :=
    (clusterCover_properties (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).2.1
  have _ : IsSeparated (pullback.snd (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
      (closedPointMorph L)) := inferInstance
  have _ : IsIntegral (clusterCompCurve ϖ hϖ f hp v).toScheme := SimplyBranched.smoothCurve_isIntegral _
  have _ := compChartOpen_isOpenImmersion ϖ hϖ f hp hR2 v α
  have _ := compChartOpen_isOpenImmersion ϖ hϖ f hp hR2 v β
  let j := pullback.fst (compChartOpen ϖ hϖ f hp hR2 v α) (compChartOpen ϖ hϖ f hp hR2 v β) ≫
    compChartOpen ϖ hϖ f hp hR2 v α
  have _ : IsOpenImmersion j := inferInstance
  have _ : IsReduced (pullback (compChartOpen ϖ hϖ f hp hR2 v α) (compChartOpen ϖ hϖ f hp hR2 v β)) :=
    isReduced_of_isOpenImmersion j
  let ι_W : Spec (.of (CompFuncField ϖ hϖ f v)) ⟶
      pullback (compChartOpen ϖ hϖ f hp hR2 v α) (compChartOpen ϖ hϖ f hp hR2 v β) :=
    pullback.lift
      (Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v α).toRingHom))
      (Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v β).toRingHom))
      ((compChartToFuncField_open_eq ϖ hϖ f hp hR2 v α).trans (compChartToFuncField_open_eq ϖ hϖ f hp hR2 v β).symm)
  have hι_j : ι_W ≫ j =
      Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v none).toRingHom) ≫
        compChartOpen ϖ hϖ f hp hR2 v none := by
    dsimp only [ι_W, j]; rw [← Category.assoc, pullback.lift_fst, compChartToFuncField_open_eq]
  have _ : IsDominant (ι_W ≫ j) := by
    rw [hι_j]; exact compChartToFuncField_open_dominant ϖ hϖ f hp hR2 v
  have _ : IsDominant ι_W := IsDominant.of_comp_of_isOpenImmersion ι_W j
  refine ext_of_isDominant_of_isSeparated
    (pullback.snd (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) (closedPointMorph L))
    ?_ ι_W ?_
  · rw [Category.assoc, Category.assoc, compChartToX₀_over, compChartToX₀_over,
      ← Category.assoc, ← Category.assoc, pullback.condition]
  · dsimp only [ι_W]
    rw [← Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_snd]
    exact (compChartToX₀_generic_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α).trans
      (compChartToX₀_generic_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v β).symm

/-- Normalization morphism `ν_v : C_v ⟶ X₀` on component `v : ClusterVertex L f`. -/
def clusterNormComp (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) :
    (clusterCompCurve ϖ hϖ f hp v).toScheme ⟶
      specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) :=
  (compChartOpenCover ϖ hϖ f hp hR2 v).glueMorphisms
    (compChartToX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v)
    (compChartToX₀_overlap_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v)

lemma compChartOpen_clusterNormComp (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v) :
    compChartOpen ϖ hϖ f hp hR2 v α ≫
        clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v =
      compChartToX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α :=
  (compChartOpenCover ϖ hϖ f hp hR2 v).ι_glueMorphisms _ _ α

lemma clusterNormComp_over (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) :
    clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v ≫
        pullback.snd (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
          (closedPointMorph L) =
      (clusterCompCurve ϖ hϖ f hp v).str := by
  refine (compChartOpenCover ϖ hϖ f hp hR2 v).hom_ext _ _ fun α => ?_
  let α' : CompChartIdx f v := α
  change compChartOpen ϖ hϖ f hp hR2 v α' ≫ _ = compChartOpen ϖ hϖ f hp hR2 v α' ≫ _
  rw [← Category.assoc, compChartOpen_clusterNormComp, compChartToX₀_over]

/-- Total normalization morphism `ν : ∐ C_v ⟶ X₀`. -/
def clusterNorm (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (∐ fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).toScheme) ⟶
      specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) :=
  Sigma.desc (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)

lemma sigma_ι_clusterNorm (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) :
    Sigma.ι (fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).toScheme) v ≫
        clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 =
      clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v :=
  Sigma.ι_comp_desc _ v

lemma clusterNorm_over (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ≫
        pullback.snd (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
          (closedPointMorph L) =
      Sigma.desc (fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).str) := by
  apply Sigma.hom_ext; intro v
  rw [← Category.assoc, sigma_ι_clusterNorm, clusterNormComp_over, Sigma.ι_comp_desc]

end SpecialFibreNormGlue

end SimplyBranched.Conductors.DDMM
