/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterScaling

/-!
# Full Inertia Group (`G₀`) Sheet-Sign 1-Cocycle

Defines `inertiaSign S σ s : Bool` recording whether `σ⁻¹` (`σ ∈ G₀(L/K)`) swaps the two sheets of
an even cluster `s` on the special fibre, and proves:
- `inertiaSign_one`, `inertiaSign_wild` (trivial on `G₁(L/K)`),
- `inertiaSign_mul` (1-cocycle law over `G₀(L/K)`),
- `inertiaSign_eq_parent_of_isUberEven` (parent-child compatibility for über-even clusters).
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u

section InertiaSignCocycle

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]

def inertiaSign [IsDiscreteValuationRing (normRingOfIntegers L)]
    {ϖ : normRingOfIntegers L} {hϖ : Irreducible ϖ} {c : K} {f : K[X]}
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : inertiaSubgroup p K L)
    (s : ProperCluster L f) : Bool :=
  let ratio : L := (S.β s / σ⁻¹.1 (S.β (properClusterAction σ.1 s))) *
    (σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))
  decide (¬ ‖ratio - 1‖ < 1)

lemma inertiaSign_ratio_sq_lt_one [IsDiscreteValuationRing (normRingOfIntegers L)]
    {ϖ : normRingOfIntegers L} {hϖ : Irreducible ϖ} {c : K} (hc : c ≠ 0) {f : K[X]}
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : inertiaSubgroup p K L)
    (s : ProperCluster L f) :
    let ratio : L := (S.β s / σ⁻¹.1 (S.β (properClusterAction σ.1 s))) *
      (σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))
    ‖ratio ^ 2 - 1‖ < 1 := by
  intro ratio
  let s' := properClusterAction σ.1 s
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hcL_ne : algebraMap K L c ≠ 0 :=
    fun h0 => hc (FaithfulSMul.algebraMap_injective K L (h0.trans (map_zero _).symm))
  have hcard : s'.1.card = s.1.card := Finset.card_image_of_injective _ σ.1.injective
  have hdep : clusterDepth ϖ hϖ f s' = clusterDepth ϖ hϖ f s := clusterDepth_galois ϖ hϖ f σ.1 s
  obtain ⟨m, hm⟩ := clusterDepth_even ϖ hϖ f heven s
  have h2m : 2 * (clusterDepth ϖ hϖ f s / 2) = clusterDepth ϖ hϖ f s := by omega
  have hexp2 : (clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ) * ((2 : ℕ) : ℤ) =
      clusterDepth ϖ hϖ f s * (s.1.card : ℤ) := by
    rw [Nat.cast_ofNat]
    calc (clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ) * 2
        = (2 * (clusterDepth ϖ hϖ f s / 2)) * (s.1.card : ℤ) := by ring
      _ = clusterDepth ϖ hϖ f s * (s.1.card : ℤ) := by rw [h2m]
  have hc_mem : σ⁻¹.1 (finsetCenter s'.1) ∈ s.1 := by
    obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp (finsetCenter_mem s'.2.1.2.1)
    have hinv : σ⁻¹.1 (σ.1 a) = a := σ.1.symm_apply_apply a
    change σ⁻¹.1 (finsetCenter (s.1.image σ.1)) ∈ s.1
    rw [← ha_eq, hinv]; exact ha
  have hsdiff : (polyRootSetIn L f \ s'.1).image σ⁻¹.1 = polyRootSetIn L f \ s.1 := by
    ext x; simp only [Finset.mem_image, Finset.mem_sdiff, s', properClusterAction]
    constructor
    · rintro ⟨r', ⟨hR', hns'⟩, rfl⟩
      exact ⟨by rw [← polyRootSetIn_image_galois L f σ⁻¹.1]; exact Finset.mem_image_of_mem _ hR',
        fun hs => hns' ⟨σ⁻¹.1 r', hs, σ.1.apply_symm_apply r'⟩⟩
    · rintro ⟨hR, hns⟩
      refine ⟨σ.1 x, ⟨by rw [← polyRootSetIn_image_galois L f σ.1]; exact Finset.mem_image_of_mem _ hR,
        fun ⟨r, hr, heq⟩ => hns (σ.1.injective heq ▸ hr)⟩, σ.1.symm_apply_apply x⟩
  have hprod_σ : σ⁻¹.1 (∏ r' ∈ polyRootSetIn L f \ s'.1, (finsetCenter s'.1 - r')) =
      ∏ r ∈ polyRootSetIn L f \ s.1, (σ⁻¹.1 (finsetCenter s'.1) - r) := by
    rw [map_prod, ← hsdiff, Finset.prod_image (fun _ _ _ _ h => σ⁻¹.1.injective h)]
    exact Finset.prod_congr rfl fun _ _ => map_sub σ⁻¹.1 _ _
  have hsq_eq : ratio ^ 2 =
      ∏ r ∈ polyRootSetIn L f \ s.1, ((finsetCenter s.1 - r) / (σ⁻¹.1 (finsetCenter s'.1) - r)) := by
    dsimp only [ratio]
    rw [mul_pow, div_pow, S.β_sq s, ← map_pow, S.β_sq s', map_mul, map_mul, AlgEquiv.commutes,
      map_zpow₀, hprod_σ, hcard, hdep,
      ← zpow_natCast ((σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))) 2,
      ← zpow_mul, hexp2, div_zpow, Finset.prod_div_distrib]
    have h1 : ∏ r ∈ polyRootSetIn L f \ s.1, (σ⁻¹.1 (finsetCenter s'.1) - r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr => sub_ne_zero.mpr fun h =>
        (Finset.mem_sdiff.mp hr).2 (h ▸ hc_mem)
    have hpw1 : (ϖ : L) ^ (clusterDepth ϖ hϖ f s * (s.1.card : ℤ)) ≠ 0 := zpow_ne_zero _ hϖ_ne
    have hpw2 : (σ⁻¹.1 (ϖ : L)) ^ (clusterDepth ϖ hϖ f s * (s.1.card : ℤ)) ≠ 0 :=
      zpow_ne_zero _ ((map_ne_zero_iff _ σ⁻¹.1.injective).mpr hϖ_ne)
    field_simp [hcL_ne, h1, hpw1, hpw2]
  rw [hsq_eq]
  refine norm_prod_one_add_lt_one _ _ fun r hr => ?_
  exact cluster_ext_diff_ratio_lt_one f s (finsetCenter_mem s.2.1.2.1) hc_mem
    (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2

lemma inertiaSign_one [IsDiscreteValuationRing (normRingOfIntegers L)]
    {ϖ : normRingOfIntegers L} {hϖ : Irreducible ϖ} {c : K} {f : K[X]}
    (S : ClusterScaling (p := p) ϖ hϖ c f) (s : ProperCluster L f) :
    inertiaSign S 1 s = false := by
  have h1 : properClusterAction (1 : inertiaSubgroup p K L).1 s = s :=
    Subtype.ext (finset_image_one (K := K) s.1)
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  dsimp only [inertiaSign]
  rw [h1, inv_one, show (1 : inertiaSubgroup p K L).1 = 1 from rfl, AlgEquiv.one_apply,
    AlgEquiv.one_apply, div_self (S.β_ne s), div_self hϖ_ne, one_zpow, mul_one, sub_self, norm_zero]
  exact decide_eq_false (not_not.mpr zero_lt_one)

lemma inertiaSign_wild [IsDiscreteValuationRing (normRingOfIntegers L)]
    {ϖ : normRingOfIntegers L} {hϖ : Irreducible ϖ} {c : K} {f : K[X]}
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : wildInertiaSubgroup p K L)
    (s : ProperCluster L f) :
    inertiaSign S (wildToInertia σ) s = false := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  dsimp only [inertiaSign]
  have hlt : ‖(S.β s / (wildToInertia σ)⁻¹.1 (S.β (properClusterAction (wildToInertia σ).1 s))) *
      ((wildToInertia σ)⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ)) - 1‖ < 1 :=
    norm_mul_one_add_lt_one (S.β_wild σ s)
      (norm_zpow_one_add_lt_one (wildInertia_div_sub_one_lt_one σ⁻¹ hϖ_ne) _)
  exact decide_eq_false (not_not.mpr hlt)

lemma inertiaSign_mul (hp : 2 < p) [IsDiscreteValuationRing (normRingOfIntegers L)]
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    {ϖ : normRingOfIntegers L} {hϖ : Irreducible ϖ} {c : K} (hc : c ≠ 0) {f : K[X]}
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ τ : inertiaSubgroup p K L)
    (s : ProperCluster L f) :
    inertiaSign S (σ * τ) s = xor (inertiaSign S σ (properClusterAction τ.1 s)) (inertiaSign S τ s) := by
  have h2 : ‖(2 : L)‖ = 1 := norm_two_eq_one_of_residue_charP hp
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  let rFn : inertiaSubgroup p K L → ProperCluster L f → L := fun g u =>
    (S.β u / g⁻¹.1 (S.β (properClusterAction g.1 u))) *
      (g⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f u / 2) * (u.1.card : ℤ))
  let t := properClusterAction τ.1 s
  have hmul_eq : rFn (σ * τ) s = τ⁻¹.1 (rFn σ t) * rFn τ s := by
    have hst : properClusterAction (σ * τ).1 s = properClusterAction σ.1 (properClusterAction τ.1 s) :=
      Subtype.ext (finset_image_mul σ.1 τ.1 s.1)
    have hcard : (properClusterAction τ.1 s).1.card = s.1.card :=
      Finset.card_image_of_injective _ τ.1.injective
    have hdep : clusterDepth ϖ hϖ f (properClusterAction τ.1 s) = clusterDepth ϖ hϖ f s :=
      clusterDepth_galois ϖ hϖ f τ.1 s
    dsimp only [rFn, t]
    rw [hst, hcard, hdep, map_mul, map_div₀, map_zpow₀, map_div₀]
    have hinv_apply : ∀ x : L, (σ * τ)⁻¹.1 x = τ⁻¹.1 (σ⁻¹.1 x) := fun x => by
      change (τ⁻¹ * σ⁻¹).1 x = _; rfl
    rw [hinv_apply, hinv_apply]
    have h1 : τ⁻¹.1 (S.β (properClusterAction τ.1 s)) ≠ 0 :=
      (map_ne_zero_iff _ τ⁻¹.1.injective).mpr (S.β_ne (properClusterAction τ.1 s))
    have h2' : τ⁻¹.1 (σ⁻¹.1 (S.β (properClusterAction σ.1 (properClusterAction τ.1 s)))) ≠ 0 :=
      (map_ne_zero_iff _ τ⁻¹.1.injective).mpr ((map_ne_zero_iff _ σ⁻¹.1.injective).mpr (S.β_ne _))
    have h3 : (τ⁻¹.1 (ϖ : L)) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ)) ≠ 0 :=
      zpow_ne_zero _ ((map_ne_zero_iff _ τ⁻¹.1.injective).mpr hϖ_ne)
    have h4 : (ϖ : L) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ)) ≠ 0 := zpow_ne_zero _ hϖ_ne
    rw [div_zpow, div_zpow, div_zpow]
    field_simp [h1, h2', h3, h4]
  have hpm : ∀ (g : inertiaSubgroup p K L) (u : ProperCluster L f),
      (inertiaSign S g u = false ∧ ‖rFn g u - 1‖ < 1) ∨
      (inertiaSign S g u = true ∧ ‖rFn g u + 1‖ < 1) := fun g u => by
    dsimp only [inertiaSign]
    by_cases h : ‖rFn g u - 1‖ < 1
    · left; exact ⟨decide_eq_false (not_not.mpr h), h⟩
    · right
      have hor := norm_sub_one_or_add_one_of_sq_lt_one h2 (inertiaSign_ratio_sq_lt_one hc heven S g u)
      exact ⟨decide_eq_true h, hor.resolve_left h⟩
  have hgal_sub : ∀ x : L, ‖x - 1‖ < 1 → ‖τ⁻¹.1 x - 1‖ < 1 := fun x hx => by
    rw [← map_one τ⁻¹.1, ← map_sub, galois_norm_eq]; exact hx
  have hgal_add : ∀ x : L, ‖x + 1‖ < 1 → ‖τ⁻¹.1 x + 1‖ < 1 := fun x hx => by
    rw [← map_one τ⁻¹.1, ← map_add, galois_norm_eq]; exact hx
  have hdecide : ∀ (x : L), ‖x - 1‖ < 1 → decide (¬ ‖x - 1‖ < 1) = false :=
    fun _ h => decide_eq_false (not_not.mpr h)
  have hdecide_neg : ∀ (x : L), ‖x + 1‖ < 1 → decide (¬ ‖x - 1‖ < 1) = true :=
    fun _ h => decide_eq_true (fun h1 => not_both_sub_one_add_one h2 h1 h)
  change decide (¬ ‖rFn (σ * τ) s - 1‖ < 1) = _
  rw [hmul_eq]
  rcases hpm σ t with ⟨hσb, hσ⟩ | ⟨hσb, hσ⟩ <;> rcases hpm τ s with ⟨hτb, hτ⟩ | ⟨hτb, hτ⟩
  · rw [hσb, hτb]; exact hdecide _ (norm_mul_one_add_lt_one (hgal_sub _ hσ) hτ)
  · rw [hσb, hτb]
    have hadd : ‖τ⁻¹.1 (rFn σ t) * rFn τ s + 1‖ < 1 := by
      have h := norm_mul_one_add_lt_one (hgal_sub _ hσ) (by rwa [show -rFn τ s - 1 = -(rFn τ s + 1) by ring, norm_neg])
      rwa [show τ⁻¹.1 (rFn σ t) * (-rFn τ s) - 1 = -(τ⁻¹.1 (rFn σ t) * rFn τ s + 1) by ring, norm_neg] at h
    exact hdecide_neg _ hadd
  · rw [hσb, hτb]
    have hadd : ‖τ⁻¹.1 (rFn σ t) * rFn τ s + 1‖ < 1 := by
      have h := norm_mul_one_add_lt_one
        (by have := hgal_add _ hσ; rwa [show -τ⁻¹.1 (rFn σ t) - 1 = -(τ⁻¹.1 (rFn σ t) + 1) by ring, norm_neg]) hτ
      rwa [show (-τ⁻¹.1 (rFn σ t)) * rFn τ s - 1 = -(τ⁻¹.1 (rFn σ t) * rFn τ s + 1) by ring, norm_neg] at h
    exact hdecide_neg _ hadd
  · rw [hσb, hτb]
    have hsub : ‖τ⁻¹.1 (rFn σ t) * rFn τ s - 1‖ < 1 := by
      have h := norm_mul_one_add_lt_one
        (by have := hgal_add _ hσ; rwa [show -τ⁻¹.1 (rFn σ t) - 1 = -(τ⁻¹.1 (rFn σ t) + 1) by ring, norm_neg])
        (by rwa [show -rFn τ s - 1 = -(rFn τ s + 1) by ring, norm_neg])
      rwa [neg_mul_neg] at h
    exact hdecide _ hsub

private lemma uber_ratio_field_identity {E : Type*} [Field E]
    {a b c' d N1 N2 p1 p2 q1 q2 : E}
    (hb : b ≠ 0) (hc' : c' ≠ 0) (hd : d ≠ 0)
    (hN1 : N1 ≠ 0) (hN2 : N2 ≠ 0) (_hp1 : p1 ≠ 0) (hp2 : p2 ≠ 0) (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) :
    ((a / b) / (c' / d)) * ((p2 / p1) * (q2 / q1)) =
    (((a * (N1 / p1)) / (c' * q1)) / ((b * (N2 / p2)) / (d * q2))) / (N1 / N2) := by
  apply (eq_div_iff (div_ne_zero hN1 hN2)).mpr
  apply (eq_div_iff (div_ne_zero (mul_ne_zero hb (div_ne_zero hN2 hp2)) (mul_ne_zero hd hq2))).mpr
  apply (eq_div_iff (mul_ne_zero hc' hq1)).mpr
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  trans (a * (N1 * p1⁻¹) * (b * b⁻¹) * (c' * c'⁻¹) * (d * d⁻¹) *
      (N2 * N2⁻¹) * (p2 * p2⁻¹) * (q1 * q1⁻¹) * (q2 * q2⁻¹))
  · ring
  · rw [mul_inv_cancel₀ hb, mul_inv_cancel₀ hc', mul_inv_cancel₀ hd,
      mul_inv_cancel₀ hN2, mul_inv_cancel₀ hp2, mul_inv_cancel₀ hq1, mul_inv_cancel₀ hq2]
    ring

private lemma inertiaSign_uber_ratio_div [IsDiscreteValuationRing (normRingOfIntegers L)]
    {ϖ : normRingOfIntegers L} {hϖ : Irreducible ϖ} {c : K} {f : K[X]}
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : inertiaSubgroup p K L)
    (t : ProperCluster L f) (htne : t.1 ≠ polyRootSetIn L f)
    (hub : IsUberEven (polyRootSetIn L f) (clusterParent (polyRootSetIn L f) t.1)) :
    let s : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t.1,
      (isChildCluster_clusterParent t.2.1 htne).1, clusterParent_card_ge_two t.2.1 htne⟩
    let t' : ProperCluster L f := properClusterAction σ.1 t
    let ht'ne : t'.1 ≠ polyRootSetIn L f := properCluster_ne_root_image σ.1 htne
    let s' : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t'.1,
      (isChildCluster_clusterParent t'.2.1 ht'ne).1, clusterParent_card_ge_two t'.2.1 ht'ne⟩
    ((S.β s / σ⁻¹.1 (S.β s')) *
      (σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))) /
    ((S.β t / σ⁻¹.1 (S.β t')) *
      (σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f t / 2) * (t.1.card : ℤ))) =
    (uberChildRatio ϖ hϖ f (S.β s) (S.β t) s t /
      σ⁻¹.1 (uberChildRatio ϖ hϖ f (S.β s') (S.β t') s' t')) /
    (∏ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1,
      ((finsetCenter t.1 - finsetCenter w) /
        (σ⁻¹.1 (finsetCenter t'.1) - σ⁻¹.1 (finsetCenter (w.image σ.1)))) ^ (w.card / 2)) := by
  intro s t' ht'ne s'
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hσϖ_ne : σ⁻¹.1 (ϖ : L) ≠ 0 := (map_ne_zero_iff _ σ⁻¹.1.injective).mpr hϖ_ne
  have hs'_eq : s' = properClusterAction σ.1 s :=
    Subtype.ext (clusterParent_image_galois L f σ.1 t.2.1 htne)
  have hch_t : IsChildCluster (polyRootSetIn L f) s.1 t.1 := isChildCluster_clusterParent t.2.1 htne
  have himg_inj : ∀ w₁ w₂ : Finset L, w₁.image σ.1 = w₂.image σ.1 → w₁ = w₂ := fun w₁ w₂ h => by
    ext x
    have hx := Finset.ext_iff.mp h (σ.1 x)
    simp only [Finset.mem_image, σ.1.injective.eq_iff, exists_eq_right] at hx
    exact hx
  have hch_img : ((clusterChildren (polyRootSetIn L f) s.1).erase t.1).image (fun w => w.image σ.1) =
      (clusterChildren (polyRootSetIn L f) s'.1).erase t'.1 := by
    ext u
    simp only [Finset.mem_image, Finset.mem_erase, clusterChildren, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨w, ⟨hne, _, hw⟩, rfl⟩
      have hw' : IsChildCluster (polyRootSetIn L f) s'.1 (w.image σ.1) := by
        rw [hs'_eq]; exact (isChildCluster_image_galois_iff L f σ.1).mpr hw
      exact ⟨fun heq => hne (himg_inj w t.1 heq), hw'.2.1.1, hw'⟩
    · rintro ⟨hne, _, hu⟩
      let w := u.image σ.1.symm
      have hw_eq : w.image σ.1 = u := by
        ext x
        simp only [w, Finset.mem_image]
        exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; rwa [σ.1.apply_symm_apply],
          fun hx => ⟨σ.1.symm x, ⟨x, hx, rfl⟩, σ.1.apply_symm_apply x⟩⟩
      have hw : IsChildCluster (polyRootSetIn L f) s.1 w := by
        rw [hs'_eq] at hu; exact (isChildCluster_image_galois_iff L f σ.1).mp (hw_eq.symm ▸ hu)
      exact ⟨w, ⟨fun heq => hne (by rw [← hw_eq, heq]; rfl), hw.2.1.1, hw⟩, hw_eq⟩
  have hts_sub : t.1 ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp hch_t.2.2.1).1
  have hdisj_ch : (((clusterChildren (polyRootSetIn L f) s.1).erase t.1 : Finset (Finset L)) : Set (Finset L)).PairwiseDisjoint id :=
    (clusterChildren_pairwiseDisjoint (polyRootSetIn L f) s.1).subset
      (fun _ hx => Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hx)))
  have hbiU : ((clusterChildren (polyRootSetIn L f) s.1).erase t.1).biUnion id = s.1 \ t.1 := by
    ext r; simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq, Finset.mem_sdiff, clusterChildren,
      Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨w, ⟨hne, _, hw⟩, hrw⟩
      refine ⟨(Finset.ssubset_iff_subset_ne.mp hw.2.2.1).1 hrw, fun hrt => ?_⟩
      have hdisj := clusterChildren_pairwiseDisjoint (polyRootSetIn L f) s.1
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hw.2.1.1, hw⟩))
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch_t.2.1.1, hch_t⟩)) hne
      exact Finset.disjoint_left.mp hdisj hrw hrt
    · rintro ⟨hrs, hnt⟩
      obtain ⟨w, hw, hrw⟩ := exists_childCluster_mem s.2.1 s.2.2 hrs
      exact ⟨w, ⟨fun heq => hnt (heq ▸ hrw), hw.2.1.1, hw⟩, hrw⟩
  have hsum_half : (∑ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1, ((w.card / 2 : ℕ) : ℤ)) * 2 =
      (s.1.card : ℤ) - (t.1.card : ℤ) := by
    have h1 : ∑ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1, (w.card / 2 * 2) =
        ∑ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1, w.card :=
      Finset.sum_congr rfl fun w hw => by
        obtain ⟨k, hk⟩ := hub.2 w (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2; omega
    have h2' : ∑ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1, w.card = s.1.card - t.1.card := by
      have hcard := Finset.card_biUnion hdisj_ch
      dsimp only [id] at hcard
      rw [← hcard, hbiU, Finset.card_sdiff_of_subset hts_sub]
    have h3 : (∑ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1, (w.card / 2)) * 2 =
        s.1.card - t.1.card := by
      rw [Finset.sum_mul, h1, h2']
    have h4 := congrArg (Nat.cast (R := ℤ)) h3
    rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_sub (Finset.card_le_card hts_sub), Nat.cast_ofNat] at h4
    exact h4
  have hexp_eq : (clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ) -
      (clusterDepth ϖ hϖ f t / 2) * (t.1.card : ℤ) =
      clusterDepth ϖ hϖ f s *
        (∑ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1, ((w.card / 2 : ℕ) : ℤ)) +
      -((clusterDepth ϖ hϖ f t - clusterDepth ϖ hϖ f s) / 2) * (t.1.card : ℤ) := by
    obtain ⟨ms, hms⟩ := clusterDepth_even ϖ hϖ f heven s
    obtain ⟨mt, hmt⟩ := clusterDepth_even ϖ hϖ f heven t
    have h1 : clusterDepth ϖ hϖ f s / 2 = ms := by omega
    have h2' : clusterDepth ϖ hϖ f t / 2 = mt := by omega
    have h3 : (clusterDepth ϖ hϖ f t - clusterDepth ϖ hϖ f s) / 2 = mt - ms := by omega
    rw [h1, h2', h3, hms]
    calc ms * (s.1.card : ℤ) - mt * (t.1.card : ℤ)
        = ms * ((s.1.card : ℤ) - (t.1.card : ℤ)) - (mt - ms) * (t.1.card : ℤ) := by ring
      _ = ms * ((∑ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1, ((w.card / 2 : ℕ) : ℤ)) * 2) -
            (mt - ms) * (t.1.card : ℤ) := by rw [← hsum_half]
      _ = (ms + ms) * (∑ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1, ((w.card / 2 : ℕ) : ℤ)) +
            -(mt - ms) * (t.1.card : ℤ) := by ring
  have hdep_s : clusterDepth ϖ hϖ f s' = clusterDepth ϖ hϖ f s :=
    hs'_eq ▸ clusterDepth_galois ϖ hϖ f σ.1 s
  have hdep_t : clusterDepth ϖ hϖ f t' = clusterDepth ϖ hϖ f t :=
    clusterDepth_galois ϖ hϖ f σ.1 t
  have hcard_t : t'.1.card = t.1.card := Finset.card_image_of_injective _ σ.1.injective
  have hP2 : σ⁻¹.1 (∏ w' ∈ (clusterChildren (polyRootSetIn L f) s'.1).erase t'.1,
        ((finsetCenter t'.1 - finsetCenter w') / (ϖ : L) ^ clusterDepth ϖ hϖ f s) ^ (w'.card / 2)) =
      (∏ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1,
        (σ⁻¹.1 (finsetCenter t'.1) - σ⁻¹.1 (finsetCenter (w.image σ.1))) ^ (w.card / 2)) /
      (σ⁻¹.1 (ϖ : L)) ^ (clusterDepth ϖ hϖ f s *
        ∑ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1, ((w.card / 2 : ℕ) : ℤ)) := by
    rw [map_prod, ← hch_img, Finset.prod_image (fun w₁ _ w₂ _ h => himg_inj w₁ w₂ h)]
    have h1 : ∀ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1,
        σ⁻¹.1 (((finsetCenter t'.1 - finsetCenter (w.image σ.1)) / (ϖ : L) ^ clusterDepth ϖ hϖ f s) ^ ((w.image σ.1).card / 2)) =
        (σ⁻¹.1 (finsetCenter t'.1) - σ⁻¹.1 (finsetCenter (w.image σ.1))) ^ (w.card / 2) /
          ((σ⁻¹.1 (ϖ : L)) ^ clusterDepth ϖ hϖ f s) ^ (w.card / 2) := fun w _ => by
      rw [Finset.card_image_of_injective _ σ.1.injective, map_pow, map_div₀, map_sub, map_zpow₀, div_pow]
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1; rw [← zpow_natCast, ← zpow_mul, Nat.cast_sum]
  have hP1 : ∏ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1,
        ((finsetCenter t.1 - finsetCenter w) / (ϖ : L) ^ clusterDepth ϖ hϖ f s) ^ (w.card / 2) =
      (∏ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1,
        (finsetCenter t.1 - finsetCenter w) ^ (w.card / 2)) /
      (ϖ : L) ^ (clusterDepth ϖ hϖ f s *
        ∑ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1, ((w.card / 2 : ℕ) : ℤ)) := by
    have h1 : ∀ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1,
        ((finsetCenter t.1 - finsetCenter w) / (ϖ : L) ^ clusterDepth ϖ hϖ f s) ^ (w.card / 2) =
        (finsetCenter t.1 - finsetCenter w) ^ (w.card / 2) /
          ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ^ (w.card / 2) :=
      fun _ _ => div_pow _ _ _
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1; rw [← zpow_natCast, ← zpow_mul, Nat.cast_sum]
  have hD : ∏ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1,
        ((finsetCenter t.1 - finsetCenter w) /
          (σ⁻¹.1 (finsetCenter t'.1) - σ⁻¹.1 (finsetCenter (w.image σ.1)))) ^ (w.card / 2) =
      (∏ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1,
        (finsetCenter t.1 - finsetCenter w) ^ (w.card / 2)) /
      (∏ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1,
        (σ⁻¹.1 (finsetCenter t'.1) - σ⁻¹.1 (finsetCenter (w.image σ.1))) ^ (w.card / 2)) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun _ _ => div_pow _ _ _
  have hpow_l : (σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ)) /
      (σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f t / 2) * (t.1.card : ℤ)) =
      ((σ⁻¹.1 (ϖ : L)) ^ (clusterDepth ϖ hϖ f s *
        ∑ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1, ((w.card / 2 : ℕ) : ℤ)) /
        (ϖ : L) ^ (clusterDepth ϖ hϖ f s *
          ∑ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1, ((w.card / 2 : ℕ) : ℤ))) *
      ((σ⁻¹.1 (ϖ : L)) ^ (-((clusterDepth ϖ hϖ f t - clusterDepth ϖ hϖ f s) / 2) * (t.1.card : ℤ)) /
        (ϖ : L) ^ (-((clusterDepth ϖ hϖ f t - clusterDepth ϖ hϖ f s) / 2) * (t.1.card : ℤ))) := by
    rw [← div_zpow, ← div_zpow, ← zpow_sub₀ (div_ne_zero hσϖ_ne hϖ_ne),
      ← zpow_add₀ (div_ne_zero hσϖ_ne hϖ_ne), hexp_eq]
  have hnum_ne : ∏ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1,
      (finsetCenter t.1 - finsetCenter w) ^ (w.card / 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w hw => pow_ne_zero _ <| sub_ne_zero.mpr fun heq => by
      have hdisj := clusterChildren_pairwiseDisjoint (polyRootSetIn L f) s.1
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch_t.2.1.1, hch_t⟩))
        (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hw)) (Finset.mem_erase.mp hw).1.symm
      exact Finset.disjoint_left.mp hdisj (finsetCenter_mem t.2.1.2.1)
        (heq ▸ finsetCenter_mem ((Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2.2.1.2.1))
  have hden_ne : ∏ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1,
      (σ⁻¹.1 (finsetCenter t'.1) - σ⁻¹.1 (finsetCenter (w.image σ.1))) ^ (w.card / 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w hw => pow_ne_zero _ <| sub_ne_zero.mpr fun heq => by
      have h1 := σ⁻¹.1.injective heq
      have hw_ch : IsChildCluster (polyRootSetIn L f) s.1 w :=
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2
      have hw'_ch : IsChildCluster (polyRootSetIn L f) s'.1 (w.image σ.1) := by
        rw [hs'_eq]; exact (isChildCluster_image_galois_iff L f σ.1).mpr hw_ch
      have ht'_ch : IsChildCluster (polyRootSetIn L f) s'.1 t'.1 :=
        isChildCluster_clusterParent t'.2.1 ht'ne
      have hne' : t'.1 ≠ w.image σ.1 := fun heq' =>
        (Finset.mem_erase.mp hw).1 (himg_inj w t.1 heq'.symm)
      have hdisj := clusterChildren_pairwiseDisjoint (polyRootSetIn L f) s'.1
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht'_ch.2.1.1, ht'_ch⟩))
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hw'_ch.2.1.1, hw'_ch⟩)) hne'
      exact Finset.disjoint_left.mp hdisj (finsetCenter_mem t'.2.1.2.1)
        (h1 ▸ finsetCenter_mem (hw_ch.2.1.2.1.image σ.1))
  have hβs'_ne : σ⁻¹.1 (S.β s') ≠ 0 := (map_ne_zero_iff _ σ⁻¹.1.injective).mpr (S.β_ne s')
  have hβt'_ne : σ⁻¹.1 (S.β t') ≠ 0 := (map_ne_zero_iff _ σ⁻¹.1.injective).mpr (S.β_ne t')
  have hpw1 : (ϖ : L) ^ (clusterDepth ϖ hϖ f s *
      ∑ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1, ((w.card / 2 : ℕ) : ℤ)) ≠ 0 :=
    zpow_ne_zero _ hϖ_ne
  have hpw2 : (σ⁻¹.1 (ϖ : L)) ^ (clusterDepth ϖ hϖ f s *
      ∑ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1, ((w.card / 2 : ℕ) : ℤ)) ≠ 0 :=
    zpow_ne_zero _ hσϖ_ne
  have hpw3 : (ϖ : L) ^ (-((clusterDepth ϖ hϖ f t - clusterDepth ϖ hϖ f s) / 2) * (t.1.card : ℤ)) ≠ 0 :=
    zpow_ne_zero _ hϖ_ne
  have hpw4 : (σ⁻¹.1 (ϖ : L)) ^ (-((clusterDepth ϖ hϖ f t - clusterDepth ϖ hϖ f s) / 2) * (t.1.card : ℤ)) ≠ 0 :=
    zpow_ne_zero _ hσϖ_ne
  dsimp only [uberChildRatio]
  rw [hdep_s, hdep_t, hcard_t, map_div₀, map_mul, map_mul, map_zpow₀, hP1, hP2, hD,
    mul_div_mul_comm, hpow_l]
  exact uber_ratio_field_identity hβs'_ne (S.β_ne t) hβt'_ne hnum_ne hden_ne hpw1 hpw2 hpw3 hpw4

/-- **Sign compatibility for über-even parent and child under ALL of `G₀(L/K)`**:
`inertiaSign S σ t = inertiaSign S σ (parent t)` whenever `parent t` is über-even. -/
lemma inertiaSign_eq_parent_of_isUberEven (_hp : 2 < p)
    [IsDiscreteValuationRing (normRingOfIntegers L)]
    {ϖ : normRingOfIntegers L} {hϖ : Irreducible ϖ} {c : K} (hc : c ≠ 0) {f : K[X]}
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : inertiaSubgroup p K L)
    (t : ProperCluster L f) (htne : t.1 ≠ polyRootSetIn L f)
    (hub : IsUberEven (polyRootSetIn L f) (clusterParent (polyRootSetIn L f) t.1)) :
    let s : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t.1,
      (isChildCluster_clusterParent t.2.1 htne).1, clusterParent_card_ge_two t.2.1 htne⟩
    inertiaSign S σ t = inertiaSign S σ s := by
  intro s
  let t' := properClusterAction σ.1 t
  have ht'ne : t'.1 ≠ polyRootSetIn L f := properCluster_ne_root_image σ.1 htne
  let s' : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t'.1,
    (isChildCluster_clusterParent t'.2.1 ht'ne).1, clusterParent_card_ge_two t'.2.1 ht'ne⟩
  have hs'_eq : s' = properClusterAction σ.1 s :=
    Subtype.ext (clusterParent_image_galois L f σ.1 t.2.1 htne)
  have hub' : IsUberEven (polyRootSetIn L f) s'.1 := by
    rw [hs'_eq]; exact (isUberEven_image_galois_iff L f σ.1).mpr hub
  have hQ1 := S.β_uber t htne hub
  have hQ2 := S.β_uber t' ht'ne hub'
  have hQ2_inv : ‖σ⁻¹.1 (uberChildRatio ϖ hϖ f (S.β s') (S.β t') s' t') - 1‖ < 1 := by
    rw [← map_one σ⁻¹.1, ← map_sub, galois_norm_eq]; exact hQ2
  let rs : L := (S.β s / σ⁻¹.1 (S.β s')) *
    (σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))
  let rt : L := (S.β t / σ⁻¹.1 (S.β t')) *
    (σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f t / 2) * (t.1.card : ℤ))
  have hch_t : IsChildCluster (polyRootSetIn L f) s.1 t.1 := isChildCluster_clusterParent t.2.1 htne
  have hdiff_lt : ‖∏ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1,
      ((finsetCenter t.1 - finsetCenter w) /
        (σ⁻¹.1 (finsetCenter t'.1) - σ⁻¹.1 (finsetCenter (w.image σ.1)))) ^ (w.card / 2) - 1‖ < 1 := by
    refine norm_prod_one_add_lt_one _ _ fun w hw => norm_pow_one_add_lt_one ?_ _
    have hw_ne : w ≠ t.1 := (Finset.mem_erase.mp hw).1
    have hw_ch : IsChildCluster (polyRootSetIn L f) s.1 w :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2
    have hc1 : σ⁻¹.1 (finsetCenter t'.1) ∈ t.1 := by
      obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp (finsetCenter_mem t'.2.1.2.1)
      have hinv : σ⁻¹.1 (σ.1 r) = r := σ.1.symm_apply_apply r
      change σ⁻¹.1 (finsetCenter (t.1.image σ.1)) ∈ t.1
      rw [← heq, hinv]; exact hr
    have hc2 : σ⁻¹.1 (finsetCenter (w.image σ.1)) ∈ w := by
      obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp (finsetCenter_mem (hw_ch.2.1.2.1.image σ.1))
      have hinv : σ⁻¹.1 (σ.1 r) = r := σ.1.symm_apply_apply r
      rw [← heq, hinv]; exact hr
    exact cluster_child_diff_ratio_lt_one f s hch_t hw_ch hw_ne.symm
      (finsetCenter_mem t.2.1.2.1) hc1 (finsetCenter_mem hw_ch.2.1.2.1) hc2
  have hclose : ‖rs / rt - 1‖ < 1 := by
    have hrs_div_rt : rs / rt =
        (uberChildRatio ϖ hϖ f (S.β s) (S.β t) s t /
          σ⁻¹.1 (uberChildRatio ϖ hϖ f (S.β s') (S.β t') s' t')) /
        (∏ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1,
          ((finsetCenter t.1 - finsetCenter w) /
            (σ⁻¹.1 (finsetCenter t'.1) - σ⁻¹.1 (finsetCenter (w.image σ.1)))) ^ (w.card / 2)) :=
      inertiaSign_uber_ratio_div heven S σ t htne hub
    rw [hrs_div_rt]
    exact norm_div_one_add_lt_one (norm_div_one_add_lt_one hQ1 hQ2_inv) hdiff_lt
  have hrt_norm : ‖rt‖ = 1 := by
    have hsq := inertiaSign_ratio_sq_lt_one hc heven S σ t
    have hsq1 : ‖rt ^ 2‖ = 1 := norm_eq_one_of_norm_sub_lt_one norm_one hsq
    rw [norm_pow] at hsq1; nlinarith [norm_nonneg rt]
  have hrt_ne : rt ≠ 0 := by intro h0; rw [h0, norm_zero] at hrt_norm; exact zero_ne_one hrt_norm
  have hdiff_rs_rt : ‖rs - rt‖ < 1 := by
    rw [show rs - rt = (rs / rt - 1) * rt by rw [sub_mul, div_mul_cancel₀ _ hrt_ne, one_mul],
      norm_mul, hrt_norm, mul_one]
    exact hclose
  have hiff : ‖rt - 1‖ < 1 ↔ ‖rs - 1‖ < 1 := by
    constructor
    · intro h; rw [show rs - 1 = (rs - rt) + (rt - 1) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hdiff_rs_rt h)
    · intro h; rw [show rt - 1 = -(rs - rt) + (rs - 1) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_neg]) h)
  dsimp only [inertiaSign]
  have hs'_r : rs = (S.β s / σ⁻¹.1 (S.β (properClusterAction σ.1 s))) *
      (σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ)) := by
    dsimp only [rs]; rw [hs'_eq]
  rw [← hs'_r]
  exact decide_eq_decide.mpr (not_congr hiff)

end InertiaSignCocycle

end SimplyBranched.Conductors.DDMM
