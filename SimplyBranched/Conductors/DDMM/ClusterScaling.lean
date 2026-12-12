/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterDepth

/-!
# Recursive `G₁`-Equivariant Cluster Scaling Square Roots

Constructs `ClusterScaling ϖ hϖ c f` (`exists_clusterScaling`) by induction on depth from the root
cluster, simultaneously preserving `G₁(L/K)`-equivariance mod `1 + 𝔪_L` and sign compatibility
across every über-even parent-child pair.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u

section ClusterScalingConstruction

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]

omit [FiniteDimensional K L] in
private lemma uberChildRatio_sq_lt_one [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (hc : c ≠ 0) (f : K[X])
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (t : ProperCluster L f) (htne : t.1 ≠ polyRootSetIn L f)
    {βs βt : L}
    (hs_sq : let s : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t.1,
        (isChildCluster_clusterParent t.2.1 htne).1, clusterParent_card_ge_two t.2.1 htne⟩
      βs ^ 2 = algebraMap K L c *
        (∏ r ∈ (polyRootSetIn L f) \ s.1, (finsetCenter s.1 - r)) *
        (ϖ : L) ^ (clusterDepth ϖ hϖ f s * (s.1.card : ℤ)))
    (ht_sq : βt ^ 2 = algebraMap K L c *
      (∏ r ∈ (polyRootSetIn L f) \ t.1, (finsetCenter t.1 - r)) *
      (ϖ : L) ^ (clusterDepth ϖ hϖ f t * (t.1.card : ℤ)))
    (hub : IsUberEven (polyRootSetIn L f) (clusterParent (polyRootSetIn L f) t.1)) :
    let s : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t.1,
      (isChildCluster_clusterParent t.2.1 htne).1, clusterParent_card_ge_two t.2.1 htne⟩
    ‖uberChildRatio ϖ hϖ f βs βt s t ^ 2 - 1‖ < 1 := by
  intro s
  let R := polyRootSetIn L f
  let ds := clusterDepth ϖ hϖ f s
  let dt := clusterDepth ϖ hϖ f t
  have hch_t : IsChildCluster R s.1 t.1 := isChildCluster_clusterParent t.2.1 htne
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hcL_ne : algebraMap K L c ≠ 0 := fun h0 => hc (FaithfulSMul.algebraMap_injective K L (h0.trans (map_zero _).symm))
  have hds_ev := clusterDepth_even ϖ hϖ f heven s
  have hdt_ev := clusterDepth_even ϖ hϖ f heven t
  have h2h : 2 * ((dt - ds) / 2) = dt - ds := by
    obtain ⟨a, ha⟩ := hds_ev; obtain ⟨b, hb⟩ := hdt_ev; omega
  have hts_sub : t.1 ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp hch_t.2.2.1).1
  have hsplit_R : R \ t.1 = (R \ s.1) ∪ (s.1 \ t.1) := by
    ext r; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hR, hnt⟩ => by by_cases hs' : r ∈ s.1; exact Or.inr ⟨hs', hnt⟩; exact Or.inl ⟨hR, hs'⟩,
      fun h => h.elim (fun ⟨hR, hns⟩ => ⟨hR, fun ht' => hns (hts_sub ht')⟩)
        (fun ⟨hs', hnt⟩ => ⟨s.2.1.1 hs', hnt⟩)⟩
  have hdisj_R : Disjoint (R \ s.1) (s.1 \ t.1) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hprod_split : ∏ r ∈ R \ t.1, (finsetCenter t.1 - r) =
      (∏ r ∈ R \ s.1, (finsetCenter t.1 - r)) * (∏ r ∈ s.1 \ t.1, (finsetCenter t.1 - r)) := by
    rw [hsplit_R, Finset.prod_union hdisj_R]
  have hbiU : ((clusterChildren R s.1).erase t.1).biUnion id = s.1 \ t.1 := by
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq, Finset.mem_sdiff, clusterChildren,
      Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨w, ⟨hne, _, hw⟩, hrw⟩
      refine ⟨(Finset.ssubset_iff_subset_ne.mp hw.2.2.1).1 hrw, fun hrt => ?_⟩
      have hdisj := clusterChildren_pairwiseDisjoint R s.1
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hw.2.1.1, hw⟩))
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch_t.2.1.1, hch_t⟩)) hne
      exact Finset.disjoint_left.mp hdisj hrw hrt
    · rintro ⟨hrs, hnt⟩
      obtain ⟨w, hw, hrw⟩ := exists_childCluster_mem s.2.1 s.2.2 hrs
      refine ⟨w, ⟨fun heq => hnt (heq ▸ hrw), hw.2.1.1, hw⟩, hrw⟩
  have hdisj_ch : (((clusterChildren R s.1).erase t.1 : Finset (Finset L)) : Set (Finset L)).PairwiseDisjoint id :=
    (clusterChildren_pairwiseDisjoint R s.1).subset (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hx)))
  have hsum_card : ∑ w ∈ (clusterChildren R s.1).erase t.1, w.card = s.1.card - t.1.card := by
    have hcard := Finset.card_biUnion hdisj_ch
    dsimp only [id] at hcard
    rw [← hcard, hbiU, Finset.card_sdiff_of_subset hts_sub]
  have hprod_st : ∏ r ∈ s.1 \ t.1, (finsetCenter t.1 - r) =
      ∏ w ∈ (clusterChildren R s.1).erase t.1, ∏ r ∈ w, (finsetCenter t.1 - r) := by
    have hprod := Finset.prod_biUnion (f := fun r => finsetCenter t.1 - r) hdisj_ch
    dsimp only [id] at hprod
    rw [← hbiU, hprod]
  have hprod_ch_sq : (∏ w ∈ (clusterChildren R s.1).erase t.1,
      ((finsetCenter t.1 - finsetCenter w) / (ϖ : L) ^ ds) ^ (w.card / 2)) ^ 2 =
      (∏ w ∈ (clusterChildren R s.1).erase t.1,
        (finsetCenter t.1 - finsetCenter w) ^ w.card) /
      ((ϖ : L) ^ (ds * ((s.1.card : ℤ) - (t.1.card : ℤ)))) := by
    rw [← Finset.prod_pow]
    have h1 : ∀ w ∈ (clusterChildren R s.1).erase t.1,
        (((finsetCenter t.1 - finsetCenter w) / (ϖ : L) ^ ds) ^ (w.card / 2)) ^ 2 =
        (finsetCenter t.1 - finsetCenter w) ^ w.card / ((ϖ : L) ^ ds) ^ w.card := fun w hw => by
      have hw_ch : IsChildCluster R s.1 w := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2
      obtain ⟨k, hk⟩ := hub.2 w hw_ch
      have h2k : w.card / 2 * 2 = w.card := by omega
      rw [← pow_mul, h2k, div_pow]
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib]
    congr 1
    calc ∏ w ∈ (clusterChildren R s.1).erase t.1, ((ϖ : L) ^ ds) ^ w.card
        = ((ϖ : L) ^ ds) ^ (∑ w ∈ (clusterChildren R s.1).erase t.1, w.card) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = ((ϖ : L) ^ ds) ^ (s.1.card - t.1.card) := by rw [hsum_card]
      _ = (ϖ : L) ^ (ds * ((s.1.card - t.1.card : ℕ) : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
      _ = (ϖ : L) ^ (ds * ((s.1.card : ℤ) - (t.1.card : ℤ))) := by
          congr 2; exact Nat.cast_sub (Finset.card_le_card hts_sub)
  have hpow_cancel : (ϖ : L) ^ (ds * (s.1.card : ℤ)) / (ϖ : L) ^ (ds * ((s.1.card : ℤ) - (t.1.card : ℤ))) =
      (ϖ : L) ^ (dt * (t.1.card : ℤ)) * ((ϖ : L) ^ (-((dt - ds) / 2) * (t.1.card : ℤ))) ^ 2 := by
    rw [← zpow_sub₀ hϖ_ne, ← zpow_natCast ((ϖ : L) ^ (-((dt - ds) / 2) * (t.1.card : ℤ))) 2,
      ← zpow_mul, ← zpow_add₀ hϖ_ne]
    congr 1
    rw [Nat.cast_ofNat]
    calc ds * (s.1.card : ℤ) - ds * ((s.1.card : ℤ) - (t.1.card : ℤ))
        = dt * (t.1.card : ℤ) - (dt - ds) * (t.1.card : ℤ) := by ring
      _ = dt * (t.1.card : ℤ) - 2 * ((dt - ds) / 2) * (t.1.card : ℤ) := by rw [h2h]
      _ = dt * (t.1.card : ℤ) + -((dt - ds) / 2) * (t.1.card : ℤ) * 2 := by ring
  have hdenom_ext_ne : ∏ r ∈ R \ s.1, (finsetCenter t.1 - r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr => sub_ne_zero.mpr fun heq =>
      (Finset.mem_sdiff.mp hr).2 (hts_sub (heq ▸ finsetCenter_mem t.2.1.2.1))
  have hdenom_st_ne : ∏ r ∈ s.1 \ t.1, (finsetCenter t.1 - r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr => sub_ne_zero.mpr fun heq =>
      (Finset.mem_sdiff.mp hr).2 (heq ▸ finsetCenter_mem t.2.1.2.1)
  have hsq_eq : uberChildRatio ϖ hϖ f βs βt s t ^ 2 =
      (∏ r ∈ R \ s.1, ((finsetCenter s.1 - r) / (finsetCenter t.1 - r))) *
      (∏ w ∈ (clusterChildren R s.1).erase t.1,
        ∏ r ∈ w, ((finsetCenter t.1 - finsetCenter w) / (finsetCenter t.1 - r))) := by
    dsimp only [uberChildRatio]
    rw [div_pow, mul_pow, mul_pow, hs_sq, ht_sq, hprod_split, hprod_ch_sq]
    have h1 : ∏ r ∈ R \ s.1, ((finsetCenter s.1 - r) / (finsetCenter t.1 - r)) =
        (∏ r ∈ R \ s.1, (finsetCenter s.1 - r)) / (∏ r ∈ R \ s.1, (finsetCenter t.1 - r)) := by
      rw [Finset.prod_div_distrib]
    have h2 : ∏ w ∈ (clusterChildren R s.1).erase t.1,
          ∏ r ∈ w, ((finsetCenter t.1 - finsetCenter w) / (finsetCenter t.1 - r)) =
        (∏ w ∈ (clusterChildren R s.1).erase t.1, (finsetCenter t.1 - finsetCenter w) ^ w.card) /
          (∏ r ∈ s.1 \ t.1, (finsetCenter t.1 - r)) := by
      rw [hprod_st, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Finset.prod_div_distrib, Finset.prod_const]
    rw [h1, h2]
    have hpw1 : (ϖ : L) ^ (clusterDepth ϖ hϖ f s * ((s.1.card : ℤ) - (t.1.card : ℤ))) ≠ 0 :=
      zpow_ne_zero _ hϖ_ne
    have hpw2 : (ϖ : L) ^ (clusterDepth ϖ hϖ f t * (t.1.card : ℤ)) ≠ 0 :=
      zpow_ne_zero _ hϖ_ne
    have hpw3 : ((ϖ : L) ^ (-((clusterDepth ϖ hϖ f t - clusterDepth ϖ hϖ f s) / 2) * (t.1.card : ℤ))) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (zpow_ne_zero _ hϖ_ne)
    have hdenom_ext_ne' : ∏ r ∈ polyRootSetIn L f \ s.1, (finsetCenter t.1 - r) ≠ 0 :=
      hdenom_ext_ne
    have hpow_mul : (ϖ : L) ^ (ds * (s.1.card : ℤ)) =
        (ϖ : L) ^ (dt * (t.1.card : ℤ)) * ((ϖ : L) ^ (-((dt - ds) / 2) * (t.1.card : ℤ))) ^ 2 *
          (ϖ : L) ^ (ds * ((s.1.card : ℤ) - (t.1.card : ℤ))) := by
      rw [← hpow_cancel, div_mul_cancel₀ _ hpw1]
    rw [hpow_mul]
    dsimp only [R, ds, dt]
    field_simp [hcL_ne, hdenom_ext_ne', hdenom_st_ne, hpw1, hpw2, hpw3]; ring
  rw [hsq_eq]
  refine norm_mul_one_add_lt_one ?_ ?_
  · refine norm_prod_one_add_lt_one _ _ fun r hr => ?_
    exact cluster_ext_diff_ratio_lt_one f s (finsetCenter_mem s.2.1.2.1)
      (hts_sub (finsetCenter_mem t.2.1.2.1)) (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2
  · refine norm_prod_one_add_lt_one _ _ fun w hw => ?_
    have hw_ne : w ≠ t.1 := (Finset.mem_erase.mp hw).1
    have hw_ch : IsChildCluster R s.1 w := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2
    refine norm_prod_one_add_lt_one _ _ fun r hr => ?_
    exact cluster_child_diff_ratio_lt_one f s hch_t hw_ch hw_ne.symm
      (finsetCenter_mem t.2.1.2.1) (finsetCenter_mem t.2.1.2.1)
      (finsetCenter_mem hw_ch.2.1.2.1) hr

private def scalingTarget [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])
    (s : ProperCluster L f) : L :=
  algebraMap K L c * (∏ r ∈ polyRootSetIn L f \ s.1, (finsetCenter s.1 - r)) *
    (ϖ : L) ^ (clusterDepth ϖ hϖ f s * (s.1.card : ℤ))

omit [FiniteDimensional K L] in
private lemma scalingTarget_ne_zero [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (hc : c ≠ 0) (f : K[X])
    (s : ProperCluster L f) : scalingTarget ϖ hϖ c f s ≠ 0 := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hcL_ne : algebraMap K L c ≠ 0 :=
    fun h0 => hc (FaithfulSMul.algebraMap_injective K L (h0.trans (map_zero _).symm))
  exact mul_ne_zero (mul_ne_zero hcL_ne (Finset.prod_ne_zero_iff.mpr fun r hr =>
    sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ finsetCenter_mem s.2.1.2.1)))
    (zpow_ne_zero _ hϖ_ne)

omit [FiniteDimensional K L] in
private lemma scalingTarget_isSquare [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])
    (hc_sq : ∃ w : L, w ^ 2 = algebraMap K L c)
    (hroots : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      (∃ y : L, y ^ 2 = r₁ - r₂) ∧
      (∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n)))
    (s : ProperCluster L f) : ∃ b : L, b ^ 2 = scalingTarget ϖ hϖ c f s := by
  obtain ⟨w, hw⟩ := hc_sq
  obtain ⟨m, hm⟩ := clusterDepth_even ϖ hϖ f
    (fun r₁ hr₁ r₂ hr₂ hne => (hroots r₁ hr₁ r₂ hr₂ hne).2) s
  have hprod_sq : ∃ q : L, q ^ 2 = ∏ r ∈ polyRootSetIn L f \ s.1, (finsetCenter s.1 - r) := by
    have hsq_mem : ∀ r ∈ polyRootSetIn L f \ s.1, ∃ y : L, y ^ 2 = finsetCenter s.1 - r := fun r hr =>
      (hroots _ (s.2.1.1 (finsetCenter_mem s.2.1.2.1)) r (Finset.mem_sdiff.mp hr).1
        (fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ finsetCenter_mem s.2.1.2.1))).1
    choose y hy using fun r : { r // r ∈ polyRootSetIn L f \ s.1 } => hsq_mem r.1 r.2
    refine ⟨∏ r ∈ (polyRootSetIn L f \ s.1).attach, y r, ?_⟩
    rw [← Finset.prod_pow, Finset.prod_congr rfl (fun r _ => hy r),
      Finset.prod_attach _ (fun r => finsetCenter s.1 - r)]
  obtain ⟨q, hq⟩ := hprod_sq
  refine ⟨w * q * (ϖ : L) ^ (m * (s.1.card : ℤ)), ?_⟩
  dsimp only [scalingTarget]
  rw [mul_pow, mul_pow, hw, hq, ← zpow_natCast ((ϖ : L) ^ (m * (s.1.card : ℤ))) 2, ← zpow_mul]
  congr 1; congr 1
  rw [Nat.cast_ofNat, hm]; ring

private lemma scalingTarget_wild_ratio [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (hc : c ≠ 0) (f : K[X])
    (σ : wildInertiaSubgroup p K L) (s : ProperCluster L f) :
    ‖σ.1 (scalingTarget ϖ hϖ c f s) / scalingTarget ϖ hϖ c f (properClusterAction σ.1 s) - 1‖ < 1 := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hcL_ne : algebraMap K L c ≠ 0 :=
    fun h0 => hc (FaithfulSMul.algebraMap_injective K L (h0.trans (map_zero _).symm))
  let s' := properClusterAction σ.1 s
  have hcard : s'.1.card = s.1.card := Finset.card_image_of_injective _ σ.1.injective
  have hdep : clusterDepth ϖ hϖ f s' = clusterDepth ϖ hϖ f s := clusterDepth_galois ϖ hϖ f σ.1 s
  have hsdiff : (polyRootSetIn L f \ s.1).image σ.1 = polyRootSetIn L f \ s'.1 := by
    ext x; simp only [Finset.mem_image, Finset.mem_sdiff, s', properClusterAction]
    constructor
    · rintro ⟨r, ⟨hR, hns⟩, rfl⟩
      exact ⟨by rw [← polyRootSetIn_image_galois L f σ.1]; exact Finset.mem_image_of_mem _ hR,
        fun ⟨r', hr', heq⟩ => hns (σ.1.injective heq ▸ hr')⟩
    · rintro ⟨hR, hns⟩
      rw [← polyRootSetIn_image_galois L f σ.1] at hR
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hR
      exact ⟨r, ⟨hr, fun hs => hns ⟨r, hs, rfl⟩⟩, rfl⟩
  have hprod_σ : σ.1 (∏ r ∈ polyRootSetIn L f \ s.1, (finsetCenter s.1 - r)) =
      ∏ r' ∈ polyRootSetIn L f \ s'.1, (σ.1 (finsetCenter s.1) - r') := by
    rw [map_prod, ← hsdiff, Finset.prod_image (fun _ _ _ _ h => σ.1.injective h)]
    exact Finset.prod_congr rfl fun _ _ => map_sub σ.1 _ _
  have hratio : σ.1 (scalingTarget ϖ hϖ c f s) / scalingTarget ϖ hϖ c f s' =
      (∏ r' ∈ polyRootSetIn L f \ s'.1, ((σ.1 (finsetCenter s.1) - r') / (finsetCenter s'.1 - r'))) *
      (σ.1 (ϖ : L) / (ϖ : L)) ^ (clusterDepth ϖ hϖ f s * (s.1.card : ℤ)) := by
    dsimp only [scalingTarget]
    rw [map_mul, map_mul, AlgEquiv.commutes, map_zpow₀, hprod_σ, hcard, hdep,
      Finset.prod_div_distrib, div_zpow]
    have h1 : ∏ r' ∈ polyRootSetIn L f \ s'.1, (finsetCenter s'.1 - r') ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r' hr' => sub_ne_zero.mpr fun h =>
        (Finset.mem_sdiff.mp hr').2 (h ▸ finsetCenter_mem s'.2.1.2.1)
    have h2' : (ϖ : L) ^ (clusterDepth ϖ hϖ f s * (s.1.card : ℤ)) ≠ 0 := zpow_ne_zero _ hϖ_ne
    field_simp [hcL_ne, h1, h2']
  rw [hratio]
  refine norm_mul_one_add_lt_one ?_
    (norm_zpow_one_add_lt_one (wildInertia_div_sub_one_lt_one σ hϖ_ne) _)
  refine norm_prod_one_add_lt_one _ _ fun r' hr' => ?_
  exact cluster_ext_diff_ratio_lt_one f s'
    (Finset.mem_image_of_mem σ.1 (finsetCenter_mem s.2.1.2.1))
    (finsetCenter_mem s'.2.1.2.1) (Finset.mem_sdiff.mp hr').1 (Finset.mem_sdiff.mp hr').2

private lemma uberChildRatio_wild_transfer [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])
    (σ : wildInertiaSubgroup p K L)
    (t : ProperCluster L f) (htne : t.1 ≠ polyRootSetIn L f)
    {βs βs' βt βt' : L}
    (hβs_ne : βs ≠ 0) (hβs'_ne : βs' ≠ 0) (hβt_ne : βt ≠ 0) (hβt'_ne : βt' ≠ 0)
    (hβs_w : ‖βs / σ⁻¹.1 βs' - 1‖ < 1)
    (hQ1 : let sp : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t.1,
        (isChildCluster_clusterParent t.2.1 htne).1, clusterParent_card_ge_two t.2.1 htne⟩
      ‖uberChildRatio ϖ hϖ f βs βt sp t - 1‖ < 1)
    (hQ2 : let sp : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t.1,
        (isChildCluster_clusterParent t.2.1 htne).1, clusterParent_card_ge_two t.2.1 htne⟩
      ‖uberChildRatio ϖ hϖ f βs' βt' (properClusterAction σ.1 sp) (properClusterAction σ.1 t) - 1‖ < 1) :
    ‖βt / σ⁻¹.1 βt' - 1‖ < 1 := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  let sp : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t.1,
    (isChildCluster_clusterParent t.2.1 htne).1, clusterParent_card_ge_two t.2.1 htne⟩
  let t' : ProperCluster L f := properClusterAction σ.1 t
  let sp' : ProperCluster L f := properClusterAction σ.1 sp
  have hQ2_inv : ‖σ⁻¹.1 (uberChildRatio ϖ hϖ f βs' βt' sp' t') - 1‖ < 1 := by
    rw [← map_one σ⁻¹.1, ← map_sub, galois_norm_eq]; exact hQ2
  have hch_t : IsChildCluster (polyRootSetIn L f) sp.1 t.1 :=
    isChildCluster_clusterParent t.2.1 htne
  have himg_inj : ∀ w₁ w₂ : Finset L, w₁.image σ.1 = w₂.image σ.1 → w₁ = w₂ := fun w₁ w₂ h => by
    ext x
    have hx := Finset.ext_iff.mp h (σ.1 x)
    simp only [Finset.mem_image, σ.1.injective.eq_iff, exists_eq_right] at hx
    exact hx
  have hch_img : ((clusterChildren (polyRootSetIn L f) sp.1).erase t.1).image (fun w => w.image σ.1) =
      (clusterChildren (polyRootSetIn L f) sp'.1).erase t'.1 := by
    ext u
    simp only [Finset.mem_image, Finset.mem_erase, clusterChildren, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨w, ⟨hne, _, hw⟩, rfl⟩
      have hw' : IsChildCluster (polyRootSetIn L f) sp'.1 (w.image σ.1) :=
        (isChildCluster_image_galois_iff L f σ.1).mpr hw
      exact ⟨fun heq => hne (himg_inj w t.1 heq), hw'.2.1.1, hw'⟩
    · rintro ⟨hne, _, hu⟩
      let w := u.image σ.1.symm
      have hw_eq : w.image σ.1 = u := by
        ext x
        simp only [w, Finset.mem_image]
        exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
          fun hx => ⟨σ.1.symm x, ⟨x, hx, rfl⟩, σ.1.apply_symm_apply x⟩⟩
      have hw : IsChildCluster (polyRootSetIn L f) sp.1 w :=
        (isChildCluster_image_galois_iff L f σ.1).mp (hw_eq.symm ▸ hu)
      exact ⟨w, ⟨fun heq => hne (by rw [← hw_eq, heq]; rfl), hw.2.1.1, hw⟩, hw_eq⟩
  let P1 : L := ∏ w ∈ (clusterChildren (polyRootSetIn L f) sp.1).erase t.1,
    ((finsetCenter t.1 - finsetCenter w) / (ϖ : L) ^ clusterDepth ϖ hϖ f sp) ^ (w.card / 2)
  let P2 : L := σ⁻¹.1 (∏ w' ∈ (clusterChildren (polyRootSetIn L f) sp'.1).erase t'.1,
    ((finsetCenter t'.1 - finsetCenter w') / (ϖ : L) ^ clusterDepth ϖ hϖ f sp') ^ (w'.card / 2))
  have hprod_ratio : ‖P1 / P2 - 1‖ < 1 := by
    dsimp only [P1, P2]
    rw [map_prod, ← hch_img, Finset.prod_image (fun w₁ _ w₂ _ h => himg_inj w₁ w₂ h),
      ← Finset.prod_div_distrib]
    refine norm_prod_one_add_lt_one _ _ fun w hw => ?_
    have hw_ne : w ≠ t.1 := (Finset.mem_erase.mp hw).1
    have hw_ch : IsChildCluster (polyRootSetIn L f) sp.1 w :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2
    have hcard_w : (w.image σ.1).card = w.card := Finset.card_image_of_injective _ σ.1.injective
    have hdep_sp : clusterDepth ϖ hϖ f sp' = clusterDepth ϖ hϖ f sp :=
      clusterDepth_galois ϖ hϖ f σ.1 sp
    rw [hcard_w, hdep_sp, map_pow, ← div_pow]
    refine norm_pow_one_add_lt_one ?_ _
    rw [map_div₀, map_sub, map_zpow₀, div_div_div_comm]
    refine norm_div_one_add_lt_one ?_
      (by
        have h := norm_inv_one_add_lt_one
          (norm_zpow_one_add_lt_one (wildInertia_div_sub_one_lt_one σ⁻¹ hϖ_ne) (clusterDepth ϖ hϖ f sp))
        rwa [div_zpow, inv_div] at h)
    have hc1 : σ⁻¹.1 (finsetCenter t'.1) ∈ t.1 := by
      obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp (finsetCenter_mem t'.2.1.2.1)
      have hinv : σ⁻¹.1 (σ.1 r) = r := σ.1.symm_apply_apply r
      change σ⁻¹.1 (finsetCenter (t.1.image σ.1)) ∈ t.1
      rw [← heq, hinv]; exact hr
    have hc2 : σ⁻¹.1 (finsetCenter (w.image σ.1)) ∈ w := by
      obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp (finsetCenter_mem (hw_ch.2.1.2.1.image σ.1))
      have hinv : σ⁻¹.1 (σ.1 r) = r := σ.1.symm_apply_apply r
      rw [← heq, hinv]; exact hr
    exact cluster_child_diff_ratio_lt_one f sp hch_t hw_ch hw_ne.symm
      (finsetCenter_mem t.2.1.2.1) hc1 (finsetCenter_mem hw_ch.2.1.2.1) hc2
  let E_exp : ℤ := -((clusterDepth ϖ hϖ f t - clusterDepth ϖ hϖ f sp) / 2) * (t.1.card : ℤ)
  have hE_eq : -((clusterDepth ϖ hϖ f t' - clusterDepth ϖ hϖ f sp') / 2) * (t'.1.card : ℤ) = E_exp := by
    dsimp only [E_exp, t', sp']
    rw [clusterDepth_galois ϖ hϖ f σ.1 sp, clusterDepth_galois ϖ hϖ f σ.1 t]
    have hcard : (properClusterAction σ.1 t).1.card = t.1.card :=
      Finset.card_image_of_injective _ σ.1.injective
    rw [hcard]
  have hβs'_inv_ne : σ⁻¹.1 βs' ≠ 0 := (map_ne_zero_iff _ σ⁻¹.1.injective).mpr hβs'_ne
  have hβt'_inv_ne : σ⁻¹.1 βt' ≠ 0 := (map_ne_zero_iff _ σ⁻¹.1.injective).mpr hβt'_ne
  have hP1_ne : P1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w hw => pow_ne_zero _ <|
    div_ne_zero (sub_ne_zero.mpr fun heq => by
      have hdisj := clusterChildren_pairwiseDisjoint (polyRootSetIn L f) sp.1
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch_t.2.1.1, hch_t⟩))
        (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hw)) (Finset.mem_erase.mp hw).1.symm
      exact Finset.disjoint_left.mp hdisj (finsetCenter_mem t.2.1.2.1)
        (heq ▸ finsetCenter_mem ((Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2.2.1.2.1)))
      (zpow_ne_zero _ hϖ_ne)
  have hP2_ne : P2 ≠ 0 := by
    have hnorm := norm_eq_one_of_norm_sub_lt_one norm_one hprod_ratio
    intro h0; rw [h0, div_zero, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hϖE_ne : (ϖ : L) ^ E_exp ≠ 0 := zpow_ne_zero _ hϖ_ne
  have hϖE2_ne : σ⁻¹.1 ((ϖ : L) ^ E_exp) ≠ 0 := by
    rw [map_zpow₀]; exact zpow_ne_zero _ ((map_ne_zero_iff _ σ⁻¹.1.injective).mpr hϖ_ne)
  have hEq : βt / σ⁻¹.1 βt' =
      (βs / σ⁻¹.1 βs') * (P1 / P2) *
      (σ⁻¹.1 (uberChildRatio ϖ hϖ f βs' βt' sp' t') / uberChildRatio ϖ hϖ f βs βt sp t) *
      (σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ E_exp := by
    have hQ1_def : uberChildRatio ϖ hϖ f βs βt sp t =
        (βs * P1) / (βt * (ϖ : L) ^ E_exp) := rfl
    have hQ2_def : σ⁻¹.1 (uberChildRatio ϖ hϖ f βs' βt' sp' t') =
        (σ⁻¹.1 βs' * P2) / (σ⁻¹.1 βt' * σ⁻¹.1 ((ϖ : L) ^ E_exp)) := by
      have hU : uberChildRatio ϖ hϖ f βs' βt' sp' t' =
          (βs' * ∏ w' ∈ (clusterChildren (polyRootSetIn L f) sp'.1).erase t'.1,
            ((finsetCenter t'.1 - finsetCenter w') / (ϖ : L) ^ clusterDepth ϖ hϖ f sp') ^ (w'.card / 2)) /
          (βt' * (ϖ : L) ^ E_exp) := by
        dsimp only [uberChildRatio]; rw [hE_eq]
      dsimp only [P2]
      rw [hU, map_div₀, map_mul, map_mul]
    rw [hQ1_def, hQ2_def, div_zpow, ← map_zpow₀]
    field_simp [hβs_ne, hβs'_inv_ne, hβt_ne, hβt'_inv_ne, hP1_ne, hP2_ne, hϖE_ne, hϖE2_ne]
  rw [hEq]
  exact norm_mul_one_add_lt_one
    (norm_mul_one_add_lt_one
      (norm_mul_one_add_lt_one hβs_w hprod_ratio)
      (norm_div_one_add_lt_one hQ2_inv hQ1))
    (norm_zpow_one_add_lt_one (wildInertia_div_sub_one_lt_one σ⁻¹ hϖ_ne) E_exp)

private lemma clusterScaling_level_step [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (hc : c ≠ 0) (f : K[X])
    (h2 : ‖(2 : L)‖ = 1)
    (heven_roots : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (htarget_sq : ∀ s : ProperCluster L f, ∃ b : L, b ^ 2 = scalingTarget ϖ hϖ c f s)
    (n : ℕ)
    (βprev : { s : ProperCluster L f // (polyRootSetIn L f).card - s.1.card ≤ n } → L)
    (hprev_sq : ∀ s, βprev s ^ 2 = scalingTarget ϖ hϖ c f s.1)
    (hprev_wild : ∀ (σ : wildInertiaSubgroup p K L)
        (s : { s : ProperCluster L f // (polyRootSetIn L f).card - s.1.card ≤ n }),
      let s' : { s : ProperCluster L f // (polyRootSetIn L f).card - s.1.card ≤ n } :=
        ⟨properClusterAction σ.1 s.1, by
          dsimp [properClusterAction]; rw [Finset.card_image_of_injective _ σ.1.injective]; exact s.2⟩
      ‖βprev s / σ⁻¹.1 (βprev s') - 1‖ < 1)
    (hprev_uber : ∀ (t : { s : ProperCluster L f // (polyRootSetIn L f).card - s.1.card ≤ n })
        (htne : t.1.1 ≠ polyRootSetIn L f),
      let sp : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t.1.1,
        (isChildCluster_clusterParent t.1.2.1 htne).1, clusterParent_card_ge_two t.1.2.1 htne⟩
      have hsp_le : (polyRootSetIn L f).card - sp.1.card ≤ n := by
        have h1 : t.1.1.card < sp.1.card :=
          Finset.card_lt_card (isChildCluster_clusterParent t.1.2.1 htne).2.2.1
        have _ : (polyRootSetIn L f).card - t.1.1.card ≤ n := t.2
        omega
      IsUberEven (polyRootSetIn L f) sp.1 →
        ‖uberChildRatio ϖ hϖ f (βprev ⟨sp, hsp_le⟩) (βprev t) sp t.1 - 1‖ < 1) :
    ∃ βnext : { s : ProperCluster L f // (polyRootSetIn L f).card - s.1.card ≤ n + 1 } → L,
      (∀ s, βnext s ^ 2 = scalingTarget ϖ hϖ c f s.1) ∧
      (∀ (σ : wildInertiaSubgroup p K L)
          (s : { s : ProperCluster L f // (polyRootSetIn L f).card - s.1.card ≤ n + 1 }),
        let s' : { s : ProperCluster L f // (polyRootSetIn L f).card - s.1.card ≤ n + 1 } :=
          ⟨properClusterAction σ.1 s.1, by
            dsimp [properClusterAction]; rw [Finset.card_image_of_injective _ σ.1.injective]; exact s.2⟩
        ‖βnext s / σ⁻¹.1 (βnext s') - 1‖ < 1) ∧
      (∀ (t : { s : ProperCluster L f // (polyRootSetIn L f).card - s.1.card ≤ n + 1 })
          (htne : t.1.1 ≠ polyRootSetIn L f),
        let sp : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t.1.1,
          (isChildCluster_clusterParent t.1.2.1 htne).1, clusterParent_card_ge_two t.1.2.1 htne⟩
        have hsp_le : (polyRootSetIn L f).card - sp.1.card ≤ n + 1 := by
          have h1 : t.1.1.card < sp.1.card :=
            Finset.card_lt_card (isChildCluster_clusterParent t.1.2.1 htne).2.2.1
          have _ : (polyRootSetIn L f).card - t.1.1.card ≤ n + 1 := t.2
          omega
        IsUberEven (polyRootSetIn L f) sp.1 →
          ‖uberChildRatio ϖ hϖ f (βnext ⟨sp, hsp_le⟩) (βnext t) sp t.1 - 1‖ < 1) := by
  let Cur := { s : ProperCluster L f // (polyRootSetIn L f).card - s.1.card = n + 1 }
  have hcur_ne_R : ∀ s : Cur, s.1.1 ≠ polyRootSetIn L f := fun s heq => by
    have h := s.2; rw [heq, Nat.sub_self] at h; omega
  have hpar_le : ∀ s : Cur,
      (polyRootSetIn L f).card - (clusterParent (polyRootSetIn L f) s.1.1).card ≤ n := fun s => by
    have h1 : s.1.1.card < (clusterParent (polyRootSetIn L f) s.1.1).card :=
      Finset.card_lt_card (isChildCluster_clusterParent s.1.2.1 (hcur_ne_R s)).2.2.1
    have h2' : (clusterParent (polyRootSetIn L f) s.1.1).card ≤ (polyRootSetIn L f).card :=
      Finset.card_le_card (isChildCluster_clusterParent s.1.2.1 (hcur_ne_R s)).1.1
    have h3 : (polyRootSetIn L f).card - s.1.1.card = n + 1 := s.2
    omega
  let _ : MulAction (wildInertiaSubgroup p K L) Cur :=
    { smul := fun σ s => ⟨properClusterAction σ.1 s.1, by
        dsimp [properClusterAction]; rw [Finset.card_image_of_injective _ σ.1.injective]; exact s.2⟩,
      one_smul := fun s => Subtype.ext (Subtype.ext (finset_image_one (K := K) s.1.1)),
      mul_smul := fun σ τ s => Subtype.ext (Subtype.ext (finset_image_mul σ.1 τ.1 s.1.1)) }
  let orbRep : Cur → Cur := fun s =>
    Quotient.out (⟦s⟧ : Quotient (MulAction.orbitRel (wildInertiaSubgroup p K L) Cur))
  have horb_ex : ∀ s : Cur, ∃ g : wildInertiaSubgroup p K L, g • orbRep s = s := fun s =>
    Quotient.exact (Quotient.out_eq (⟦s⟧ : Quotient (MulAction.orbitRel (wildInertiaSubgroup p K L) Cur))).symm
  let baseVal : Cur → L := fun s =>
    let b₀ := (htarget_sq s.1).choose
    let g := (horb_ex s).choose
    let b_ref := g.1 (htarget_sq (orbRep s).1).choose
    if ‖b₀ / b_ref - 1‖ < 1 then b₀ else -b₀
  have hbase_sq : ∀ s : Cur, baseVal s ^ 2 = scalingTarget ϖ hϖ c f s.1 := fun s => by
    dsimp only [baseVal]
    split_ifs <;> simp [(htarget_sq s.1).choose_spec]
  have hbase_ref : ∀ s : Cur,
      ‖baseVal s / ((horb_ex s).choose).1 (htarget_sq (orbRep s).1).choose - 1‖ < 1 := fun s => by
    let b₀ := (htarget_sq s.1).choose
    let g := (horb_ex s).choose
    let b_ref := g.1 (htarget_sq (orbRep s).1).choose
    have hgs : properClusterAction g.1 (orbRep s).1 = s.1 :=
      congrArg Subtype.val (horb_ex s).choose_spec
    have hsq_lt : ‖(b₀ / b_ref) ^ 2 - 1‖ < 1 := by
      dsimp only [b₀, b_ref]
      rw [div_pow, (htarget_sq s.1).choose_spec, ← map_pow, (htarget_sq (orbRep s).1).choose_spec]
      have htw := scalingTarget_wild_ratio ϖ hϖ c hc f g (orbRep s).1
      rw [hgs] at htw
      have h' := norm_inv_one_add_lt_one htw
      rwa [inv_div] at h'
    dsimp only [baseVal]
    by_cases hlt : ‖b₀ / b_ref - 1‖ < 1
    · rw [ite_eq_left hlt]; exact hlt
    · rw [ite_eq_right hlt, neg_div]
      have hor := norm_sub_one_or_add_one_of_sq_lt_one h2 hsq_lt
      have hadd := hor.resolve_left hlt
      rwa [show -(b₀ / b_ref) - 1 = -(b₀ / b_ref + 1) by ring, norm_neg]
  let curVal : Cur → L := fun s =>
    let sp : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) s.1.1,
      (isChildCluster_clusterParent s.1.2.1 (hcur_ne_R s)).1,
      clusterParent_card_ge_two s.1.2.1 (hcur_ne_R s)⟩
    if _ : IsUberEven (polyRootSetIn L f) sp.1 then
      let b₀ := (htarget_sq s.1).choose
      if ‖uberChildRatio ϖ hϖ f (βprev ⟨sp, hpar_le s⟩) b₀ sp s.1 - 1‖ < 1 then b₀ else -b₀
    else baseVal s
  have hcur_sq : ∀ s : Cur, curVal s ^ 2 = scalingTarget ϖ hϖ c f s.1 := fun s => by
    dsimp only [curVal]
    split_ifs <;> simp [(htarget_sq s.1).choose_spec, hbase_sq s]
  have hcur_uber : ∀ s : Cur,
      let sp : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) s.1.1,
        (isChildCluster_clusterParent s.1.2.1 (hcur_ne_R s)).1,
        clusterParent_card_ge_two s.1.2.1 (hcur_ne_R s)⟩
      IsUberEven (polyRootSetIn L f) sp.1 →
      ‖uberChildRatio ϖ hϖ f (βprev ⟨sp, hpar_le s⟩) (curVal s) sp s.1 - 1‖ < 1 := fun s hub => by
    let sp : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) s.1.1,
      (isChildCluster_clusterParent s.1.2.1 (hcur_ne_R s)).1,
      clusterParent_card_ge_two s.1.2.1 (hcur_ne_R s)⟩
    let b₀ := (htarget_sq s.1).choose
    have hsq_lt := uberChildRatio_sq_lt_one ϖ hϖ c hc f heven_roots s.1 (hcur_ne_R s)
      (hprev_sq ⟨sp, hpar_le s⟩) (htarget_sq s.1).choose_spec hub
    dsimp only [curVal]
    rw [dite_eq_left hub]
    by_cases hlt : ‖uberChildRatio ϖ hϖ f (βprev ⟨sp, hpar_le s⟩) b₀ sp s.1 - 1‖ < 1
    · rw [ite_eq_left hlt]; exact hlt
    · rw [ite_eq_right hlt]
      have hor := norm_sub_one_or_add_one_of_sq_lt_one h2 hsq_lt
      have hadd := hor.resolve_left hlt
      have hneg : uberChildRatio ϖ hϖ f (βprev ⟨sp, hpar_le s⟩) (-b₀) sp s.1 =
          -uberChildRatio ϖ hϖ f (βprev ⟨sp, hpar_le s⟩) b₀ sp s.1 := by
        dsimp only [uberChildRatio]; rw [neg_mul, div_neg]
      rw [hneg, show -uberChildRatio ϖ hϖ f (βprev ⟨sp, hpar_le s⟩) b₀ sp s.1 - 1 =
        -(uberChildRatio ϖ hϖ f (βprev ⟨sp, hpar_le s⟩) b₀ sp s.1 + 1) by ring, norm_neg]
      exact hadd
  have hcur_wild : ∀ (σ : wildInertiaSubgroup p K L) (s : Cur),
      ‖curVal s / σ⁻¹.1 (curVal (σ • s)) - 1‖ < 1 := fun σ s => by
    let sp : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) s.1.1,
      (isChildCluster_clusterParent s.1.2.1 (hcur_ne_R s)).1,
      clusterParent_card_ge_two s.1.2.1 (hcur_ne_R s)⟩
    let sp' : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) (σ • s).1.1,
      (isChildCluster_clusterParent (σ • s).1.2.1 (hcur_ne_R (σ • s))).1,
      clusterParent_card_ge_two (σ • s).1.2.1 (hcur_ne_R (σ • s))⟩
    have hsp'_eq : sp' = properClusterAction σ.1 sp :=
      Subtype.ext (clusterParent_image_galois L f σ.1 s.1.2.1 (hcur_ne_R s))
    have hub_iff : IsUberEven (polyRootSetIn L f) sp'.1 ↔ IsUberEven (polyRootSetIn L f) sp.1 := by
      rw [hsp'_eq]; exact isUberEven_image_galois_iff L f σ.1
    by_cases hub : IsUberEven (polyRootSetIn L f) sp.1
    · have hub' : IsUberEven (polyRootSetIn L f) sp'.1 := hub_iff.mpr hub
      let βs' : L := βprev ⟨sp', hpar_le (σ • s)⟩
      have hQ1 : ‖uberChildRatio ϖ hϖ f (βprev ⟨sp, hpar_le s⟩) (curVal s) sp s.1 - 1‖ < 1 :=
        hcur_uber s hub
      have hQ2_raw : ‖uberChildRatio ϖ hϖ f βs' (curVal (σ • s)) sp' (properClusterAction σ.1 s.1) - 1‖ < 1 :=
        hcur_uber (σ • s) hub'
      have hQ2 : ‖uberChildRatio ϖ hϖ f βs' (curVal (σ • s))
          (properClusterAction σ.1 sp) (properClusterAction σ.1 s.1) - 1‖ < 1 := by
        rw [← hsp'_eq]; exact hQ2_raw
      have hβs_w : ‖βprev ⟨sp, hpar_le s⟩ / σ⁻¹.1 βs' - 1‖ < 1 := by
        have h := hprev_wild σ ⟨sp, hpar_le s⟩
        have heq : (⟨properClusterAction σ.1 sp, by
            dsimp [properClusterAction]; rw [Finset.card_image_of_injective _ σ.1.injective]
            exact hpar_le s⟩ : { s : ProperCluster L f // (polyRootSetIn L f).card - s.1.card ≤ n }) =
            ⟨sp', hpar_le (σ • s)⟩ := Subtype.ext hsp'_eq.symm
        rwa [heq] at h
      have hβs_ne : βprev ⟨sp, hpar_le s⟩ ≠ 0 := fun h0 =>
        scalingTarget_ne_zero ϖ hϖ c hc f sp (by rw [← hprev_sq ⟨sp, hpar_le s⟩, h0, zero_pow two_ne_zero])
      have hβs'_ne : βs' ≠ 0 := fun h0 =>
        scalingTarget_ne_zero ϖ hϖ c hc f sp' (by
          dsimp only [βs'] at h0; rw [← hprev_sq ⟨sp', hpar_le (σ • s)⟩, h0, zero_pow two_ne_zero])
      have hβt_ne : curVal s ≠ 0 := fun h0 =>
        scalingTarget_ne_zero ϖ hϖ c hc f s.1 (by rw [← hcur_sq s, h0, zero_pow two_ne_zero])
      have hβt'_ne : curVal (σ • s) ≠ 0 := fun h0 =>
        scalingTarget_ne_zero ϖ hϖ c hc f (σ • s).1 (by rw [← hcur_sq (σ • s), h0, zero_pow two_ne_zero])
      exact uberChildRatio_wild_transfer ϖ hϖ f σ s.1 (hcur_ne_R s)
        hβs_ne hβs'_ne hβt_ne hβt'_ne hβs_w hQ1 hQ2
    · have hub' : ¬ IsUberEven (polyRootSetIn L f) sp'.1 := fun h => hub (hub_iff.mp h)
      have hcv1 : curVal s = baseVal s := by dsimp only [curVal]; rw [dite_eq_right hub]
      have hcv2 : curVal (σ • s) = baseVal (σ • s) := by dsimp only [curVal]; rw [dite_eq_right hub']
      rw [hcv1, hcv2]
      have horb_eq : orbRep (σ • s) = orbRep s := by
        dsimp only [orbRep]; congr 1; exact Quotient.sound ⟨σ, rfl⟩
      let g1 := (horb_ex s).choose
      let g2 := (horb_ex (σ • s)).choose
      let b_rep := (htarget_sq (orbRep s).1).choose
      have hb_rep_ne : b_rep ≠ 0 := fun h0 =>
        scalingTarget_ne_zero ϖ hϖ c hc f (orbRep s).1 (by
          dsimp only [b_rep] at h0; rw [← (htarget_sq (orbRep s).1).choose_spec, h0, zero_pow two_ne_zero])
      have h1 : ‖baseVal s / g1.1 b_rep - 1‖ < 1 := hbase_ref s
      have h2' : ‖baseVal (σ • s) / g2.1 b_rep - 1‖ < 1 := by
        have hbrep : (htarget_sq (orbRep (σ • s)).1).choose = b_rep := by
          dsimp only [b_rep]; rw [horb_eq]
        have h := hbase_ref (σ • s)
        rw [hbrep] at h
        exact h
      have h2_inv : ‖σ⁻¹.1 (baseVal (σ • s)) / σ⁻¹.1 (g2.1 b_rep) - 1‖ < 1 := by
        rw [← map_div₀, ← map_one σ⁻¹.1, ← map_sub, galois_norm_eq]; exact h2'
      let τ : wildInertiaSubgroup p K L := g1⁻¹ * σ⁻¹ * g2
      have hτ_r : ‖τ.1 b_rep / b_rep - 1‖ < 1 := wildInertia_div_sub_one_lt_one τ hb_rep_ne
      have hτ_g : ‖σ⁻¹.1 (g2.1 b_rep) / g1.1 b_rep - 1‖ < 1 := by
        have heq : σ⁻¹.1 (g2.1 b_rep) / g1.1 b_rep = g1.1 (τ.1 b_rep / b_rep) := by
          rw [map_div₀]
          congr 1
          change (σ⁻¹ * g2).1 b_rep = (g1 * (g1⁻¹ * σ⁻¹ * g2)).1 b_rep
          have hmul_g : σ⁻¹ * g2 = g1 * (g1⁻¹ * σ⁻¹ * g2) := by
            rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
          exact congrArg (fun h : wildInertiaSubgroup p K L => h.1 b_rep) hmul_g
        rw [heq, ← map_one g1.1, ← map_sub, galois_norm_eq]; exact hτ_r
      have hg1_ne : g1.1 b_rep ≠ 0 := (map_ne_zero_iff _ g1.1.injective).mpr hb_rep_ne
      have hg2_ne : σ⁻¹.1 (g2.1 b_rep) ≠ 0 :=
        (map_ne_zero_iff _ σ⁻¹.1.injective).mpr ((map_ne_zero_iff _ g2.1.injective).mpr hb_rep_ne)
      have hbv2_ne : σ⁻¹.1 (baseVal (σ • s)) ≠ 0 := fun h0 =>
        scalingTarget_ne_zero ϖ hϖ c hc f (σ • s).1 (by
          have h0' : baseVal (σ • s) = 0 := σ⁻¹.1.injective (by simpa using h0)
          rw [← hbase_sq (σ • s), h0', zero_pow two_ne_zero])
      have hsplit : baseVal s / σ⁻¹.1 (baseVal (σ • s)) =
          (baseVal s / g1.1 b_rep) / (σ⁻¹.1 (baseVal (σ • s)) / σ⁻¹.1 (g2.1 b_rep)) /
            (σ⁻¹.1 (g2.1 b_rep) / g1.1 b_rep) := by
        apply (eq_div_iff (div_ne_zero hg2_ne hg1_ne)).mpr
        apply (eq_div_iff (div_ne_zero hbv2_ne hg2_ne)).mpr
        rw [div_mul_div_comm, div_mul_div_comm]
        have hnum : baseVal s * σ⁻¹.1 (g2.1 b_rep) * σ⁻¹.1 (baseVal (σ • s)) =
            baseVal s * (σ⁻¹.1 (baseVal (σ • s)) * σ⁻¹.1 (g2.1 b_rep)) := by ring
        have hden : σ⁻¹.1 (baseVal (σ • s)) * g1.1 b_rep * σ⁻¹.1 (g2.1 b_rep) =
            g1.1 b_rep * (σ⁻¹.1 (baseVal (σ • s)) * σ⁻¹.1 (g2.1 b_rep)) := by ring
        rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero hbv2_ne hg2_ne)]
      rw [hsplit]
      exact norm_div_one_add_lt_one (norm_div_one_add_lt_one h1 h2_inv) hτ_g
  let βnext : { s : ProperCluster L f // (polyRootSetIn L f).card - s.1.card ≤ n + 1 } → L := fun s =>
    if h : (polyRootSetIn L f).card - s.1.1.card ≤ n then βprev ⟨s.1, h⟩
    else curVal ⟨s.1, by have h2' := s.2; omega⟩
  refine ⟨βnext, ?_, ?_, ?_⟩
  · intro s; dsimp only [βnext]; split_ifs with h
    · exact hprev_sq ⟨s.1, h⟩
    · exact hcur_sq ⟨s.1, by have h2' := s.2; omega⟩
  · intro σ s
    have hcard : (polyRootSetIn L f).card - (properClusterAction σ.1 s.1).1.card =
        (polyRootSetIn L f).card - s.1.1.card := by
      dsimp [properClusterAction]; rw [Finset.card_image_of_injective _ σ.1.injective]
    dsimp only [βnext]
    by_cases h : (polyRootSetIn L f).card - s.1.1.card ≤ n
    · have h' : (polyRootSetIn L f).card - (properClusterAction σ.1 s.1).1.card ≤ n := by omega
      rw [dite_eq_left h, dite_eq_left h']
      exact hprev_wild σ ⟨s.1, h⟩
    · have h' : ¬ (polyRootSetIn L f).card - (properClusterAction σ.1 s.1).1.card ≤ n := by omega
      rw [dite_eq_right h, dite_eq_right h']
      exact hcur_wild σ ⟨s.1, by have h2' := s.2; omega⟩
  · intro t htne
    dsimp only
    intro hub
    let sp : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t.1.1,
      (isChildCluster_clusterParent t.1.2.1 htne).1, clusterParent_card_ge_two t.1.2.1 htne⟩
    have hsp_le : (polyRootSetIn L f).card - sp.1.card ≤ n := by
      have h1 : t.1.1.card < sp.1.card :=
        Finset.card_lt_card (isChildCluster_clusterParent t.1.2.1 htne).2.2.1
      have h2' : sp.1.card ≤ (polyRootSetIn L f).card :=
        Finset.card_le_card (isChildCluster_clusterParent t.1.2.1 htne).1.1
      have h3 : (polyRootSetIn L f).card - t.1.1.card ≤ n + 1 := t.2
      omega
    dsimp only [βnext]
    rw [dite_eq_left hsp_le]
    by_cases ht_le : (polyRootSetIn L f).card - t.1.1.card ≤ n
    · rw [dite_eq_left ht_le]
      exact hprev_uber ⟨t.1, ht_le⟩ htne hub
    · rw [dite_eq_right ht_le]
      exact hcur_uber ⟨t.1, by have h2' := t.2; omega⟩ hub

/-- Existence of `ClusterScaling` for our extended Galois field `L`. -/
theorem exists_clusterScaling (hp : 2 < p)
    [IsDiscreteValuationRing (normRingOfIntegers L)]
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ)
    (c : K) (hc : c ≠ 0) (f : K[X])
    (hc_sq : ∃ w : L, w ^ 2 = algebraMap K L c)
    (hroots : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      (∃ y : L, y ^ 2 = r₁ - r₂) ∧
      (∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))) :
    Nonempty (ClusterScaling (p := p) ϖ hϖ c f) := by
  have h2 : ‖(2 : L)‖ = 1 := norm_two_eq_one_of_residue_charP hp
  have heven_roots : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n) :=
    fun r₁ hr₁ r₂ hr₂ hne => (hroots r₁ hr₁ r₂ hr₂ hne).2
  have htarget_sq : ∀ s : ProperCluster L f, ∃ b : L, b ^ 2 = scalingTarget ϖ hϖ c f s :=
    scalingTarget_isSquare ϖ hϖ c f hc_sq hroots
  have hbuild : ∀ n : ℕ,
      ∃ βf : { s : ProperCluster L f // (polyRootSetIn L f).card - s.1.card ≤ n } → L,
        (∀ s, βf s ^ 2 = scalingTarget ϖ hϖ c f s.1) ∧
        (∀ (σ : wildInertiaSubgroup p K L)
            (s : { s : ProperCluster L f // (polyRootSetIn L f).card - s.1.card ≤ n }),
          let s' : { s : ProperCluster L f // (polyRootSetIn L f).card - s.1.card ≤ n } :=
            ⟨properClusterAction σ.1 s.1, by
              dsimp [properClusterAction]; rw [Finset.card_image_of_injective _ σ.1.injective]; exact s.2⟩
          ‖βf s / σ⁻¹.1 (βf s') - 1‖ < 1) ∧
        (∀ (t : { s : ProperCluster L f // (polyRootSetIn L f).card - s.1.card ≤ n })
            (htne : t.1.1 ≠ polyRootSetIn L f),
          let sp : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t.1.1,
            (isChildCluster_clusterParent t.1.2.1 htne).1, clusterParent_card_ge_two t.1.2.1 htne⟩
          have hsp_le : (polyRootSetIn L f).card - sp.1.card ≤ n := by
            have h1 : t.1.1.card < sp.1.card :=
              Finset.card_lt_card (isChildCluster_clusterParent t.1.2.1 htne).2.2.1
            have h2' : (polyRootSetIn L f).card - t.1.1.card ≤ n := t.2
            omega
          IsUberEven (polyRootSetIn L f) sp.1 →
            ‖uberChildRatio ϖ hϖ f (βf ⟨sp, hsp_le⟩) (βf t) sp t.1 - 1‖ < 1) := by
    intro n
    induction n with
    | zero =>
      let Level0 := { s : ProperCluster L f // (polyRootSetIn L f).card - s.1.card ≤ 0 }
      have huniq : ∀ s : Level0, s.1.1 = polyRootSetIn L f := fun s => by
        have h1 : s.1.1.card ≤ (polyRootSetIn L f).card := Finset.card_le_card s.1.2.1.1
        have h2' : (polyRootSetIn L f).card - s.1.1.card ≤ 0 := s.2
        exact Finset.eq_of_subset_of_card_le s.1.2.1.1 (by omega)
      have hsub : Subsingleton Level0 :=
        ⟨fun a b => Subtype.ext (Subtype.ext ((huniq a).trans (huniq b).symm))⟩
      let βf : Level0 → L := fun s => (htarget_sq s.1).choose
      refine ⟨βf, fun s => (htarget_sq s.1).choose_spec, ?_, ?_⟩
      · intro σ s
        have heq : (⟨properClusterAction σ.1 s.1, by
            dsimp [properClusterAction]; rw [Finset.card_image_of_injective _ σ.1.injective]; exact s.2⟩ : Level0) = s :=
          Subsingleton.elim _ _
        rw [heq]
        have hne : βf s ≠ 0 := fun h0 => scalingTarget_ne_zero ϖ hϖ c hc f s.1 (by
          dsimp only [βf] at h0; rw [← (htarget_sq s.1).choose_spec, h0, zero_pow two_ne_zero])
        have h := wildInertia_div_sub_one_lt_one σ⁻¹ hne
        have h' := norm_inv_one_add_lt_one h
        rwa [inv_div] at h'
      · intro t htne; exact absurd (huniq t) htne
    | succ n ih =>
      obtain ⟨βprev, hprev_sq, hprev_wild, hprev_uber⟩ := ih
      exact clusterScaling_level_step ϖ hϖ c hc f h2 heven_roots htarget_sq n
        βprev hprev_sq hprev_wild hprev_uber
  obtain ⟨βall, hsq, hwild, huber⟩ := hbuild (polyRootSetIn L f).card
  let β : ProperCluster L f → L := fun s => βall ⟨s, Nat.sub_le _ _⟩
  refine ⟨{
    β := β
    β_ne := fun s h0 => scalingTarget_ne_zero ϖ hϖ c hc f s (by
      dsimp only [β] at h0; rw [← hsq ⟨s, Nat.sub_le _ _⟩, h0, zero_pow two_ne_zero])
    β_sq := fun s => hsq ⟨s, Nat.sub_le _ _⟩
    β_wild := fun σ s => hwild σ ⟨s, Nat.sub_le _ _⟩
    β_uber := fun t htne hub => huber ⟨t, Nat.sub_le _ _⟩ htne hub }⟩

end ClusterScalingConstruction

end SimplyBranched.Conductors.DDMM
