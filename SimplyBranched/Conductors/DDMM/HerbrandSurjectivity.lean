/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HerbrandHelpers
public import Mathlib.CategoryTheory.CofilteredSystem

/-!
# Herbrand Composition, Finite-Tower Surjectivity, and Profinite Upper-Ramification Surjectivity

This file establishes profinite Herbrand surjectivity for DDMM Theorem 11.3:
1. `herbrand_composition_and_finite_surj`: the min-sum formula
   `|G_0| (φ(t) + 1) = ∑ min(i(σ), t + 1)` for `t ≥ -1`, Herbrand composition
   `herbrandPhi p K M t = herbrandPhi p K L' (herbrandPhi p L' M t)`, and finite-tower
   upper-ramification surjectivity `Subgroup.map res (G_{M/K}^u) = G_{L'/K}^u` for `u > 0`.
2. `profinite_upperRamification_surj`: profinite surjectivity
   `Subgroup.map (PadicAlgClExt.absGalRestrictHom p K L') (absUpperRamificationGroup p K u) = upperRamificationGroup p K L' u`
   via `nonempty_sections_of_finite_inverse_system`.
3. `absUpperRamificationGroup_restrict_eq`: wild-inertia containment `G_K^u ≤ P_K` (`u > 0`),
   absolute upper-ramification surjectivity onto `G_{L/K}^u` (`u > 0`), and absolute wild-inertia
   surjectivity onto `G_1(L/K)` for `L : IntermediateField K (NormedAlgCl K)`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open SimplyBranched SimplyBranched.WildConductor
open scoped Polynomial IntermediateField

/-! ## Section 1: Min-Sum Formula, Herbrand Composition, and Finite-Tower Surjectivity -/

/-- Real truncation `min(x, r)` for `x : WithTop ℕ` and `r : ℝ`, with `min(⊤, r) = r`. -/
private def minTop (x : WithTop ℕ) (r : ℝ) : ℝ :=
  WithTop.recTopCoe r (fun n : ℕ => min (n : ℝ) r) x

@[simp] private lemma minTop_top (r : ℝ) : minTop ⊤ r = r := rfl
@[simp] private lemma minTop_coe (n : ℕ) (r : ℝ) : minTop (n : WithTop ℕ) r = min (n : ℝ) r := rfl

private lemma minTop_min_nat (x : WithTop ℕ) (n : ℕ) (r : ℝ) :
    minTop (min x (n : WithTop ℕ)) r = minTop x (min (n : ℝ) r) := by
  cases x with
  | top => rw [min_eq_right le_top]; rfl
  | coe m =>
    change min (((min m n : ℕ) : ℝ)) r = min (m : ℝ) (min (n : ℝ) r)
    rw [Nat.cast_min, min_assoc]

private lemma min_add_right_real (a b c : ℝ) : min (a + c) (b + c) = min a b + c := by
  rcases le_total a b with h | h
  · rw [min_eq_left (by linarith), min_eq_left h]
  · rw [min_eq_right (by linarith), min_eq_right h]

private lemma exists_nat_of_ne_top {x : WithTop ℕ} (hx : x ≠ ⊤) :
    ∃ n : ℕ, x = (n : WithTop ℕ) := by
  cases x with
  | top => exact absurd rfl hx
  | coe n => exact ⟨n, rfl⟩

/-- Min-sum representation of `herbrandPhi` for all `t ≥ -1`:
`|G_0| * (φ(t) + 1) = ∑ γ, minTop (i γ) (t + 1)`. -/
private lemma herbrandPhi_minSum (p : ℕ) [Fact p.Prime]
    {A B : Type*} [NontriviallyNormedField A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedAlgebra ℚ_[p] A] [FiniteDimensional ℚ_[p] A]
    [NontriviallyNormedField B] [IsUltrametricDist B]
    [NormedAlgebra A B] [FiniteDimensional A B] [IsGalois A B]
    {iBA : (B ≃ₐ[A] B) → WithTop ℕ}
    (hiBA : ∀ γ (j : ℕ), γ ∈ lowerRamificationGroup A B j ↔ (j + 1 : WithTop ℕ) ≤ iBA γ)
    {t : ℝ} (ht : -1 ≤ t) :
    (Nat.card (lowerRamificationGroup A B 0) : ℝ) * (herbrandPhi p A B t + 1) =
      ∑ γ : B ≃ₐ[A] B, minTop (iBA γ) (t + 1) := by
  classical
  let G := lowerRamificationGroup A B
  let g0 : ℝ := (Nat.card (G 0) : ℝ)
  have hcard_sum : ∀ j : ℕ, (Nat.card (G j) : ℝ) =
      ∑ γ : B ≃ₐ[A] B, if (j + 1 : WithTop ℕ) ≤ iBA γ then (1 : ℝ) else 0 := by
    intro j
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun γ : B ≃ₐ[A] B => γ ∈ G j)) =
        Finset.univ.filter (fun γ : B ≃ₐ[A] B => (j + 1 : WithTop ℕ) ≤ iBA γ) := by
      ext γ; simp [G, hiBA]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun γ _ => by split_ifs <;> simp
  have ht1 : 0 ≤ t + 1 := by linarith
  by_cases ht0 : t ≤ 0
  · rw [herbrandPhi, ite_eq_left ht0, show (Nat.card (lowerRamificationGroup A B 0) : ℝ) =
      (Nat.card (G 0) : ℝ) from rfl, hcard_sum 0, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ => ?_
    cases hγ : iBA γ with
    | top => simp [minTop_top]
    | coe n =>
      rcases eq_or_ne n 0 with rfl | hn0
      · have hmin0 : minTop (WithTop.some 0) (t + 1) = 0 := by
          change min ((0 : ℕ) : ℝ) (t + 1) = 0; rw [Nat.cast_zero, min_eq_left ht1]
        rw [hmin0]
        split_ifs with hle
        · exfalso; simp at hle
        · exact zero_mul _
      · change _ = min (n : ℝ) (t + 1)
        split_ifs with hle
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
          rw [one_mul]; exact (min_eq_right (by linarith)).symm
        · exfalso
          exact hle (by change ((0 : ℕ) : WithTop ℕ) + 1 ≤ (n : WithTop ℕ); exact_mod_cast Nat.pos_of_ne_zero hn0)
  · have ht_pos : 0 < t := lt_of_not_ge ht0
    let m : ℕ := Nat.ceil t
    have hm1 : 1 ≤ m := Nat.ceil_pos.mpr ht_pos
    have hm_hi : t ≤ (m : ℝ) := Nat.le_ceil t
    have hm_lo : ((m - 1 : ℕ) : ℝ) < t := by
      have h : (m : ℝ) < t + 1 := Nat.ceil_lt_add_one ht_pos.le
      rw [Nat.cast_sub hm1, Nat.cast_one]; linarith
    have hg0_pos : (0 : ℝ) < g0 := Nat.cast_pos.mpr Nat.card_pos
    have hexpand : g0 * (herbrandPhi p A B t + 1) =
        g0 + (∑ j ∈ Finset.Ico 1 m, (Nat.card (G j) : ℝ)) +
          (t - ((m - 1 : ℕ) : ℝ)) * (Nat.card (G m) : ℝ) := by
      rw [herbrandPhi, ite_eq_right ht0]
      change g0 * (((∑ j ∈ Finset.Ico 1 m, (Nat.card (G j) : ℝ) / g0) +
          (t - ((m - 1 : ℕ) : ℝ)) * ((Nat.card (G m) : ℝ) / g0)) + 1) = _
      rw [mul_add, mul_add, mul_one, Finset.mul_sum,
        Finset.sum_congr rfl (fun j _ => mul_div_cancel₀ _ hg0_pos.ne'),
        mul_left_comm, mul_div_cancel₀ _ hg0_pos.ne']
      ring
    change g0 * (herbrandPhi p A B t + 1) = _
    rw [hexpand]
    dsimp only [g0]
    simp_rw [hcard_sum]
    rw [Finset.sum_comm (s := Finset.Ico 1 m), Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    cases hγ : iBA γ with
    | top =>
      simp only [le_top, ↓reduceIte, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        minTop_top]
      ring
    | coe n =>
      by_cases hn0 : n = 0
      · subst hn0
        have hmin0 : minTop (WithTop.some 0) (t + 1) = 0 := by
          change min ((0 : ℕ) : ℝ) (t + 1) = 0; rw [Nat.cast_zero, min_eq_left ht1]
        rw [hmin0]
        rw [Finset.sum_eq_zero (fun x _ => by
          split_ifs with hle
          · exfalso; simp at hle
          · rfl)]
        have h00 : ¬ (((0 : ℕ) : WithTop ℕ) + 1 ≤ WithTop.some 0) := by
          intro hle; simp at hle
        have hm0 : ¬ (((m : ℕ) : WithTop ℕ) + 1 ≤ WithTop.some 0) := by
          intro hle; simp at hle
        rw [ite_eq_right h00, ite_eq_right hm0]
        ring
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have h0n : ((0 : ℕ) : WithTop ℕ) + 1 ≤ WithTop.some n := by
          change ((0 : ℕ) : WithTop ℕ) + 1 ≤ (n : WithTop ℕ); exact_mod_cast hn1
        rw [ite_eq_left h0n]
        by_cases hnm : n ≤ m
        · have hm_not : ¬ ((m : WithTop ℕ) + 1 ≤ WithTop.some n) := fun hle => by
            have hmn' : ((m + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) := by
              simpa [WithTop.coe_add] using hle
            have : m + 1 ≤ n := WithTop.coe_le_coe.mp hmn'
            omega
          rw [ite_eq_right hm_not, mul_zero, add_zero]
          have hfilt : (Finset.Ico 1 m).filter (fun j : ℕ => (j : WithTop ℕ) + 1 ≤ WithTop.some n) =
              Finset.Ico 1 n := by
            ext j; simp only [Finset.mem_filter, Finset.mem_Ico]
            constructor
            · rintro ⟨⟨h1, _⟩, hle⟩
              have hj' : ((j + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) := by
                simpa [WithTop.coe_add] using hle
              have : j + 1 ≤ n := WithTop.coe_le_coe.mp hj'
              exact ⟨h1, by omega⟩
            · rintro ⟨h1, hjn⟩
              refine ⟨⟨h1, lt_of_lt_of_le hjn hnm⟩, ?_⟩
              change (j : WithTop ℕ) + 1 ≤ (n : WithTop ℕ); exact_mod_cast hjn
          have hsum_n : (∑ j ∈ Finset.Ico 1 m,
              if (j : WithTop ℕ) + 1 ≤ WithTop.some n then (1 : ℝ) else 0) = ((n - 1 : ℕ) : ℝ) := by
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          rw [hsum_n, Nat.cast_sub hn1, Nat.cast_one]
          have hn_le_t1 : (n : ℝ) ≤ t + 1 := by
            have hm_eq : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
              rw [Nat.cast_sub hm1, Nat.cast_one]; ring
            have hnm_r : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
            linarith
          change _ = min (n : ℝ) (t + 1)
          rw [min_eq_left hn_le_t1]; ring
        · have hm_lt : m + 1 ≤ n := by omega
          have hmn : (m : WithTop ℕ) + 1 ≤ WithTop.some n := by
            change (m : WithTop ℕ) + 1 ≤ (n : WithTop ℕ); exact_mod_cast hm_lt
          rw [ite_eq_left hmn, mul_one]
          have hsum_m : (∑ j ∈ Finset.Ico 1 m,
              if (j : WithTop ℕ) + 1 ≤ WithTop.some n then (1 : ℝ) else 0) = ((m - 1 : ℕ) : ℝ) := by
            have hcongr : ∀ j ∈ Finset.Ico 1 m,
                (if (j : WithTop ℕ) + 1 ≤ WithTop.some n then (1 : ℝ) else 0) = 1 := fun j hj => by
              have hjm : j < m := (Finset.mem_Ico.mp hj).2
              have hjn : (j : WithTop ℕ) + 1 ≤ WithTop.some n := by
                change (j : WithTop ℕ) + 1 ≤ (n : WithTop ℕ)
                exact_mod_cast (by omega : j + 1 ≤ n)
              exact ite_eq_left hjn
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          rw [hsum_m]
          have ht1_le_n : t + 1 ≤ (n : ℝ) := by
            have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hm_lt
            linarith
          change _ = min (n : ℝ) (t + 1)
          rw [min_eq_right ht1_le_n]; ring

/-- Characterization of `upperRamificationGroup p A B u` (`u > 0`) in terms of `herbrandPhi`. -/
private lemma mem_upperRamificationGroup_iff_le_herbrandPhi (p : ℕ) [Fact p.Prime]
    {A B : Type*} [NontriviallyNormedField A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedAlgebra ℚ_[p] A] [FiniteDimensional ℚ_[p] A]
    [NontriviallyNormedField B] [IsUltrametricDist B]
    [NormedAlgebra A B] [FiniteDimensional A B] [IsGalois A B]
    (hpsi : ∀ u t : ℝ, u ≤ herbrandPhi p A B t ↔ herbrandPsi p A B u ≤ t)
    {iBA : (B ≃ₐ[A] B) → WithTop ℕ}
    (hiBA : ∀ σ (j : ℕ), σ ∈ lowerRamificationGroup A B j ↔ (j + 1 : WithTop ℕ) ≤ iBA σ)
    {u : ℝ} (hu : 0 < u) {σ : B ≃ₐ[A] B} {k : ℕ} (hk : iBA σ = (k : WithTop ℕ)) :
    σ ∈ upperRamificationGroup p A B u ↔ u ≤ herbrandPhi p A B ((k : ℝ) - 1) := by
  rw [upperRamificationGroup, ite_eq_right (not_lt_of_gt hu)]
  change σ ∈ lowerRamificationGroup A B (Nat.ceil (herbrandPsi p A B u)) ↔ _
  rw [hiBA, hk]
  have hpsi_pos : 0 < herbrandPsi p A B u := by
    by_contra hle
    have h1 : u ≤ herbrandPhi p A B 0 := (hpsi u 0).mpr (le_of_not_gt hle)
    rw [herbrandPhi_zero] at h1; linarith
  cases k with
  | zero =>
    constructor
    · intro hle; have : Nat.ceil (herbrandPsi p A B u) + 1 ≤ 0 := by exact_mod_cast hle
      omega
    · intro hle
      have hneg : herbrandPhi p A B ((0 : ℝ) - 1) = -1 := by simp [herbrandPhi]
      rw [Nat.cast_zero, hneg] at hle; linarith
  | succ n =>
    have hsub : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
    rw [hsub, hpsi, ← Nat.ceil_le (a := herbrandPsi p A B u) (n := n)]
    constructor
    · intro hle
      have hnat : Nat.ceil (herbrandPsi p A B u) + 1 ≤ n + 1 := by exact_mod_cast hle
      omega
    · intro hle
      exact_mod_cast Nat.succ_le_succ hle

/-- **Herbrand composition theorem and finite-tower upper-ramification surjectivity**
(Serre, *Local Fields*, Ch. IV §3 Prop. 14 & Prop. 15). -/
theorem herbrand_composition_and_finite_surj (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {L' : Type*} [NontriviallyNormedField L'] [IsUltrametricDist L'] [CompleteSpace L']
    [NormedAlgebra K L'] [FiniteDimensional K L'] [IsGalois K L']
    [NormedAlgebra ℚ_[p] L'] [FiniteDimensional ℚ_[p] L']
    {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
    [NormedAlgebra K M] [NormedAlgebra L' M] [IsScalarTower K L' M]
    [FiniteDimensional K M] [FiniteDimensional L' M] [IsGalois K M] [IsGalois L' M]
    (hpsi_MK : (∀ u : ℝ, herbrandPhi p K M (herbrandPsi p K M u) = u) ∧
      (∀ u t : ℝ, u ≤ herbrandPhi p K M t ↔ herbrandPsi p K M u ≤ t))
    (hpsi_LK : (∀ u : ℝ, herbrandPhi p K L' (herbrandPsi p K L' u) = u) ∧
      (∀ u t : ℝ, u ≤ herbrandPhi p K L' t ↔ herbrandPsi p K L' u ≤ t))
    (_hpsi_ML : (∀ u : ℝ, herbrandPhi p L' M (herbrandPsi p L' M u) = u) ∧
      (∀ u t : ℝ, u ≤ herbrandPhi p L' M t ↔ herbrandPsi p L' M u ≤ t))
    (iMK : (M ≃ₐ[K] M) → WithTop ℕ) (iLK : (L' ≃ₐ[K] L') → WithTop ℕ) (iML : (M ≃ₐ[L'] M) → WithTop ℕ)
    (hiMK : ∀ σ (j : ℕ), σ ∈ lowerRamificationGroup K M j ↔ (j + 1 : WithTop ℕ) ≤ iMK σ)
    (hiLK : ∀ σ (j : ℕ), σ ∈ lowerRamificationGroup K L' j ↔ (j + 1 : WithTop ℕ) ≤ iLK σ)
    (hiML : ∀ τ (j : ℕ), τ ∈ lowerRamificationGroup L' M j ↔ (j + 1 : WithTop ℕ) ≤ iML τ)
    (hcard_MK : Nat.card (lowerRamificationGroup K M 0) =
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M)) (normRingOfIntegers K))
    (hcard_LK : Nat.card (lowerRamificationGroup K L' 0) =
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers L')) (normRingOfIntegers K))
    (hcard_ML : Nat.card (lowerRamificationGroup L' M 0) =
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M)) (normRingOfIntegers L'))
    (he_mul : Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M)) (normRingOfIntegers K) =
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers L')) (normRingOfIntegers K) *
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M)) (normRingOfIntegers L'))
    (hi_incl : ∀ τ : M ≃ₐ[L'] M, iMK (AlgEquiv.restrictScalars K τ) = iML τ)
    (hcoset : ∀ (σbar : L' ≃ₐ[K] L') (σ : M ≃ₐ[K] M), σbar ≠ 1 → AlgEquiv.restrictNormalHom L' σ = σbar →
      (Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M))
        (normRingOfIntegers L') : WithTop ℕ) * iLK σbar =
        ∑ τ : M ≃ₐ[L'] M, iMK (σ * AlgEquiv.restrictScalars K τ))
    (hcoset_max : ∀ (σbar : L' ≃ₐ[K] L') (σ₀ : M ≃ₐ[K] M), σbar ≠ 1 →
      AlgEquiv.restrictNormalHom L' σ₀ = σbar →
      (∀ τ : M ≃ₐ[L'] M, iMK (σ₀ * AlgEquiv.restrictScalars K τ) ≤ iMK σ₀) →
      ∀ τ : M ≃ₐ[L'] M, iMK (σ₀ * AlgEquiv.restrictScalars K τ) = min (iML τ) (iMK σ₀)) :
    (∀ t : ℝ, herbrandPhi p K M t = herbrandPhi p K L' (herbrandPhi p L' M t)) ∧
    (∀ u : ℝ, 0 < u →
      Subgroup.map (AlgEquiv.restrictNormalHom L' : (M ≃ₐ[K] M) →* (L' ≃ₐ[K] L'))
        (upperRamificationGroup p K M u) = upperRamificationGroup p K L' u) := by
  classical
  let e_MK := Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M)) (normRingOfIntegers K)
  let e_LK := Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers L')) (normRingOfIntegers K)
  let e_ML := Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M)) (normRingOfIntegers L')
  have he_MK_pos : 0 < e_MK := by dsimp only [e_MK]; rw [← hcard_MK]; exact Nat.card_pos
  have he_ML_pos : 0 < e_ML := by dsimp only [e_ML]; rw [← hcard_ML]; exact Nat.card_pos
  have hiMK_ne_top : ∀ {σ : M ≃ₐ[K] M}, σ ≠ 1 → iMK σ ≠ ⊤ := fun {σ} hσ htop => by
    obtain ⟨N, hN⟩ := exists_lowerRamificationGroup_eq_bot p K M
    exact hσ (Subgroup.mem_bot.mp (hN N le_rfl ▸ (hiMK σ N).mpr (htop ▸ le_top)))
  have hiLK_ne_top : ∀ {σbar : L' ≃ₐ[K] L'}, σbar ≠ 1 → iLK σbar ≠ ⊤ := fun {σbar} hσbar htop => by
    obtain ⟨N, hN⟩ := exists_lowerRamificationGroup_eq_bot p K L'
    exact hσbar (Subgroup.mem_bot.mp (hN N le_rfl ▸ (hiLK σbar N).mpr (htop ▸ le_top)))
  have hres_incl : ∀ τ : M ≃ₐ[L'] M,
      AlgEquiv.restrictNormalHom L' (AlgEquiv.restrictScalars K τ) = 1 :=
    restrictNormal_restrictScalars_eq_one
  have hker_lift : ∀ g : M ≃ₐ[K] M, AlgEquiv.restrictNormalHom L' g = 1 →
      ∃ τ : M ≃ₐ[L'] M, AlgEquiv.restrictScalars K τ = g := fun g hg =>
    ⟨{ toRingEquiv := g.toRingEquiv
       commutes' := fun x => by
         have hc := AlgEquiv.restrictNormal_commutes g L' x
         change g (algebraMap L' M x) = algebraMap L' M x
         rw [← hc]
         change algebraMap L' M ((AlgEquiv.restrictNormalHom L' g) x) = algebraMap L' M x
         rw [hg]; rfl }, AlgEquiv.ext fun _ => rfl⟩
  have hex_max : ∀ σbar : L' ≃ₐ[K] L',
      ∃ σ₀ : M ≃ₐ[K] M, AlgEquiv.restrictNormalHom L' σ₀ = σbar ∧
        (∀ τ : M ≃ₐ[L'] M, iMK (σ₀ * AlgEquiv.restrictScalars K τ) ≤ iMK σ₀) := by
    intro σbar
    by_cases h1 : σbar = 1
    · subst h1
      exact ⟨1, map_one _, fun _ => by rw [ramificationFun_one_eq_top hiMK]; exact le_top⟩
    · obtain ⟨σ₁, hσ₁⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L') (E := M) σbar
      obtain ⟨τ₀, _, hτ₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (M ≃ₐ[L'] M))
        (fun τ => iMK (σ₁ * AlgEquiv.restrictScalars K τ)) ⟨1, Finset.mem_univ 1⟩
      refine ⟨σ₁ * AlgEquiv.restrictScalars K τ₀, by rw [map_mul, hσ₁, hres_incl τ₀, mul_one],
        fun τ => ?_⟩
      have hmul : (σ₁ * AlgEquiv.restrictScalars K τ₀) * AlgEquiv.restrictScalars K τ =
          σ₁ * AlgEquiv.restrictScalars K (τ₀ * τ) := AlgEquiv.ext fun _ => rfl
      rw [hmul]; exact hτ₀_max (τ₀ * τ) (Finset.mem_univ _)
  let pick : (L' ≃ₐ[K] L') → (M ≃ₐ[K] M) := fun σbar =>
    if σbar = 1 then 1 else Classical.choose (hex_max σbar)
  have hpick_res : ∀ σbar : L' ≃ₐ[K] L', AlgEquiv.restrictNormalHom L' (pick σbar) = σbar := by
    intro σbar; dsimp only [pick]; split_ifs with h1
    · rw [h1, map_one]
    · exact (Classical.choose_spec (hex_max σbar)).1
  have hpick_max : ∀ (σbar : L' ≃ₐ[K] L') (τ : M ≃ₐ[L'] M),
      iMK (pick σbar * AlgEquiv.restrictScalars K τ) ≤ iMK (pick σbar) := by
    intro σbar τ; dsimp only [pick]; split_ifs with h1
    · rw [ramificationFun_one_eq_top hiMK]; exact le_top
    · exact (Classical.choose_spec (hex_max σbar)).2 τ
  have hjump : ∀ (σbar : L' ≃ₐ[K] L') (k₀ l_bar : ℕ), σbar ≠ 1 →
      iMK (pick σbar) = (k₀ : WithTop ℕ) → iLK σbar = (l_bar : WithTop ℕ) →
      herbrandPhi p L' M ((k₀ : ℝ) - 1) + 1 = (l_bar : ℝ) := by
    intro σbar k₀ l_bar hσbar hk₀ hl_bar
    have hc := hcoset σbar (pick σbar) hσbar (hpick_res σbar)
    have hcm := hcoset_max σbar (pick σbar) hσbar (hpick_res σbar) (hpick_max σbar)
    rw [hl_bar] at hc; simp_rw [hcm, hk₀] at hc
    let m_τ : (M ≃ₐ[L'] M) → ℕ := fun τ => WithTop.recTopCoe k₀ (fun n : ℕ => min n k₀) (iML τ)
    have hm_coe : ∀ τ, min (iML τ) (k₀ : WithTop ℕ) = (m_τ τ : WithTop ℕ) := fun τ => by
      dsimp only [m_τ]; cases iML τ with | top => simp | coe n => rfl
    have hm_real : ∀ τ, (m_τ τ : ℝ) = minTop (iML τ) (k₀ : ℝ) := fun τ => by
      dsimp only [m_τ]; cases iML τ with
      | top => rfl
      | coe n => exact Nat.cast_min n k₀
    simp_rw [hm_coe] at hc; rw [← Nat.cast_mul, ← Nat.cast_sum] at hc
    have hnat : e_ML * l_bar = ∑ τ : M ≃ₐ[L'] M, m_τ τ := by
      dsimp only [e_ML]; exact_mod_cast hc
    have hreal : (e_ML : ℝ) * (l_bar : ℝ) = ∑ τ : M ≃ₐ[L'] M, minTop (iML τ) (k₀ : ℝ) := by
      have h1 : ((e_ML * l_bar : ℕ) : ℝ) = ((∑ τ : M ≃ₐ[L'] M, m_τ τ : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      push_cast at h1; simpa only [hm_real] using h1
    have hms := herbrandPhi_minSum p hiML (t := (k₀ : ℝ) - 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) k₀])
    rw [sub_add_cancel, hcard_ML] at hms
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr he_ML_pos.ne') (hms.trans hreal.symm)
  have hker_pick : ∀ σ : M ≃ₐ[K] M,
      AlgEquiv.restrictNormalHom L' ((pick (AlgEquiv.restrictNormalHom L' σ))⁻¹ * σ) = 1 :=
    fun σ => by rw [map_mul, map_inv, hpick_res, inv_mul_cancel]
  let cosetEquiv : (L' ≃ₐ[K] L') × (M ≃ₐ[L'] M) ≃ (M ≃ₐ[K] M) :=
    { toFun := fun q => pick q.1 * AlgEquiv.restrictScalars K q.2
      invFun := fun σ =>
        (AlgEquiv.restrictNormalHom L' σ, Classical.choose (hker_lift _ (hker_pick σ)))
      left_inv := fun ⟨σbar, τ⟩ => by
        dsimp only
        have hres : AlgEquiv.restrictNormalHom L' (pick σbar * AlgEquiv.restrictScalars K τ) =
            σbar := by rw [map_mul, hpick_res, hres_incl, mul_one]
        refine Prod.ext hres ?_
        have hspec := Classical.choose_spec
          (hker_lift _ (hker_pick (pick σbar * AlgEquiv.restrictScalars K τ)))
        have hspec' : AlgEquiv.restrictScalars K
            (Classical.choose (hker_lift _ (hker_pick (pick σbar * AlgEquiv.restrictScalars K τ)))) =
            AlgEquiv.restrictScalars K τ :=
          hspec.trans (by rw [hres, inv_mul_cancel_left])
        exact AlgEquiv.ext fun x => congrArg (fun f : M ≃ₐ[K] M => f x) hspec'
      right_inv := fun σ => by
        dsimp only
        rw [Classical.choose_spec (hker_lift _ (hker_pick σ)), mul_inv_cancel_left] }
  have hcomp : ∀ t : ℝ, herbrandPhi p K M t = herbrandPhi p K L' (herbrandPhi p L' M t) := by
    intro t
    by_cases ht0 : t ≤ 0
    · simp [herbrandPhi, ht0]
    · have ht_pos : 0 < t := lt_of_not_ge ht0
      let s := herbrandPhi p L' M t
      have hs_pos : 0 < s := by
        have h := herbrandPhi_strictMono p L' M ht_pos
        rwa [herbrandPhi_zero] at h
      have hms_LK := herbrandPhi_minSum p hiLK (t := s) (by linarith)
      rw [hcard_LK] at hms_LK
      change (e_LK : ℝ) * (herbrandPhi p K L' s + 1) = _ at hms_LK
      have hterm : ∀ σbar : L' ≃ₐ[K] L',
          (e_ML : ℝ) * minTop (iLK σbar) (s + 1) =
            ∑ τ : M ≃ₐ[L'] M, minTop (iMK (pick σbar * AlgEquiv.restrictScalars K τ)) (t + 1) := by
        intro σbar
        by_cases h1 : σbar = 1
        · subst h1
          have hpick1 : pick 1 = 1 := by simp [pick]
          rw [ramificationFun_one_eq_top hiLK, hpick1]
          simp only [minTop, WithTop.recTopCoe_top, one_mul, hi_incl]
          dsimp only [s]
          have hms_ML := herbrandPhi_minSum p hiML (t := t) (by linarith)
          rw [hcard_ML] at hms_ML
          exact hms_ML
        · have hσ₀_ne1 : pick σbar ≠ 1 := fun h => h1 (by rw [← hpick_res σbar, h, map_one])
          obtain ⟨k₀, hk₀⟩ := exists_nat_of_ne_top (hiMK_ne_top hσ₀_ne1)
          obtain ⟨l_bar, hl_bar⟩ := exists_nat_of_ne_top (hiLK_ne_top h1)
          have hj := hjump σbar k₀ l_bar h1 hk₀ hl_bar
          let r : ℝ := min ((k₀ : ℝ) - 1) t
          have hr_ge : -1 ≤ r := le_min (by linarith [Nat.cast_nonneg (α := ℝ) k₀]) (by linarith)
          have hr_add : r + 1 = min (k₀ : ℝ) (t + 1) := by
            dsimp only [r]; rw [← min_add_right_real, sub_add_cancel]
          have hmin_phi : minTop (iLK σbar) (s + 1) = herbrandPhi p L' M r + 1 := by
            rw [hl_bar]; change min (l_bar : ℝ) (s + 1) = herbrandPhi p L' M r + 1
            rw [← hj]; dsimp only [s, r]
            rw [min_add_right_real, ← (herbrandPhi_strictMono p L' M).monotone.map_min]
          rw [hmin_phi]
          have hms_r := herbrandPhi_minSum p hiML (t := r) hr_ge
          rw [hcard_ML, hr_add] at hms_r
          change (e_ML : ℝ) * (herbrandPhi p L' M r + 1) = _ at hms_r
          rw [hms_r]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [hcoset_max σbar (pick σbar) h1 (hpick_res σbar) (hpick_max σbar) τ, hk₀,
            minTop_min_nat]
      have htot : (e_MK : ℝ) * (herbrandPhi p K L' s + 1) =
          (e_MK : ℝ) * (herbrandPhi p K M t + 1) := by
        have he_mul_r : (e_MK : ℝ) = (e_ML : ℝ) * (e_LK : ℝ) := by
          dsimp only [e_MK, e_ML, e_LK]; rw [he_mul, Nat.cast_mul, mul_comm]
        calc (e_MK : ℝ) * (herbrandPhi p K L' s + 1)
            = (e_ML : ℝ) * ((e_LK : ℝ) * (herbrandPhi p K L' s + 1)) := by rw [he_mul_r, mul_assoc]
          _ = (e_ML : ℝ) * ∑ σbar : L' ≃ₐ[K] L', minTop (iLK σbar) (s + 1) := by rw [hms_LK]
          _ = ∑ σbar : L' ≃ₐ[K] L', (e_ML : ℝ) * minTop (iLK σbar) (s + 1) := Finset.mul_sum _ _ _
          _ = ∑ σbar : L' ≃ₐ[K] L', ∑ τ : M ≃ₐ[L'] M,
                minTop (iMK (pick σbar * AlgEquiv.restrictScalars K τ)) (t + 1) :=
              Finset.sum_congr rfl fun σbar _ => hterm σbar
          _ = ∑ q : (L' ≃ₐ[K] L') × (M ≃ₐ[L'] M), minTop (iMK (cosetEquiv q)) (t + 1) := by
              rw [Fintype.sum_prod_type]; rfl
          _ = ∑ σ : M ≃ₐ[K] M, minTop (iMK σ) (t + 1) :=
              Fintype.sum_equiv cosetEquiv _ _ fun _ => rfl
          _ = (e_MK : ℝ) * (herbrandPhi p K M t + 1) := by
              dsimp only [e_MK]
              rw [← herbrandPhi_minSum p hiMK (t := t) (by linarith), hcard_MK]
      have hcancel := mul_left_cancel₀ (Nat.cast_ne_zero.mpr he_MK_pos.ne') htot
      dsimp only [s] at hcancel; linarith
  have hsurj : ∀ u : ℝ, 0 < u →
      Subgroup.map (AlgEquiv.restrictNormalHom L' : (M ≃ₐ[K] M) →* (L' ≃ₐ[K] L'))
        (upperRamificationGroup p K M u) = upperRamificationGroup p K L' u := by
    intro u hu
    ext σbar
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      set σbar := AlgEquiv.restrictNormalHom L' σ with hσbar_def
      by_cases h1 : σbar = 1
      · rw [h1]; exact Subgroup.one_mem _
      · have hσ_ne1 : σ ≠ 1 := fun h => h1 (by rw [hσbar_def, h, map_one])
        have hσ₀_ne1 : pick σbar ≠ 1 := fun h => h1 (by rw [← hpick_res σbar, h, map_one])
        obtain ⟨k_σ, hk_σ⟩ := exists_nat_of_ne_top (hiMK_ne_top hσ_ne1)
        obtain ⟨k₀, hk₀⟩ := exists_nat_of_ne_top (hiMK_ne_top hσ₀_ne1)
        obtain ⟨l_bar, hl_bar⟩ := exists_nat_of_ne_top (hiLK_ne_top h1)
        obtain ⟨τ, hτ⟩ := hker_lift _ (hker_pick σ)
        have hσ_eq : σ = pick σbar * AlgEquiv.restrictScalars K τ := by
          rw [hτ, mul_inv_cancel_left]
        have hk_le : k_σ ≤ k₀ := by
          have hle := hpick_max σbar τ; rw [← hσ_eq, hk_σ, hk₀] at hle; exact_mod_cast hle
        have hu_le : u ≤ herbrandPhi p K M ((k_σ : ℝ) - 1) :=
          (mem_upperRamificationGroup_iff_le_herbrandPhi p hpsi_MK.2 hiMK hu hk_σ).mp hσ
        have hj' : herbrandPhi p L' M ((k₀ : ℝ) - 1) = (l_bar : ℝ) - 1 := by
          linarith [hjump σbar k₀ l_bar h1 hk₀ hl_bar]
        rw [mem_upperRamificationGroup_iff_le_herbrandPhi p hpsi_LK.2 hiLK hu hl_bar,
          ← hj', ← hcomp]
        exact hu_le.trans ((herbrandPhi_strictMono p K M).monotone
          (sub_le_sub_right (Nat.cast_le.mpr hk_le) 1))
    · intro hσbar
      by_cases h1 : σbar = 1
      · rw [h1]; exact ⟨1, Subgroup.one_mem _, map_one _⟩
      · have hσ₀_ne1 : pick σbar ≠ 1 := fun h => h1 (by rw [← hpick_res σbar, h, map_one])
        obtain ⟨k₀, hk₀⟩ := exists_nat_of_ne_top (hiMK_ne_top hσ₀_ne1)
        obtain ⟨l_bar, hl_bar⟩ := exists_nat_of_ne_top (hiLK_ne_top h1)
        have hj' : herbrandPhi p L' M ((k₀ : ℝ) - 1) = (l_bar : ℝ) - 1 := by
          linarith [hjump σbar k₀ l_bar h1 hk₀ hl_bar]
        have hu_le : u ≤ herbrandPhi p K L' ((l_bar : ℝ) - 1) :=
          (mem_upperRamificationGroup_iff_le_herbrandPhi p hpsi_LK.2 hiLK hu hl_bar).mp hσbar
        rw [← hj', ← hcomp] at hu_le
        exact ⟨pick σbar,
          (mem_upperRamificationGroup_iff_le_herbrandPhi p hpsi_MK.2 hiMK hu hk₀).mpr hu_le,
          hpick_res σbar⟩
  exact ⟨hcomp, hsurj⟩

/-! ## Section 2: Profinite Upper-Ramification Surjectivity -/

/-- Glue a compatible family of `K`-automorphisms on all finite normal extensions `M / K` inside
`PadicAlgClExt p K` containing a fixed finite normal `L'` into a single element of
`Field.absoluteGaloisGroup K`. -/
lemma absGal_of_compatible_family (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L' : IntermediateField K (PadicAlgClExt p K)) [FiniteDimensional K L'] [Normal K L']
    (sec : ∀ M : { M : IntermediateField K (PadicAlgClExt p K) //
      FiniteDimensional K M ∧ Normal K M ∧ L' ≤ M }, M.1 ≃ₐ[K] M.1)
    (hcompat : ∀ (M₁ M₂ : { M : IntermediateField K (PadicAlgClExt p K) //
      FiniteDimensional K M ∧ Normal K M ∧ L' ≤ M }) (h12 : M₁.1 ≤ M₂.1) (x : M₁.1),
      ((sec M₁ x : M₁.1) : PadicAlgClExt p K) =
        ((sec M₂ ⟨x.1, h12 x.2⟩ : M₂.1) : PadicAlgClExt p K)) :
    ∃ σ₀ : Field.absoluteGaloisGroup K,
      ∀ M : { M : IntermediateField K (PadicAlgClExt p K) //
        FiniteDimensional K M ∧ Normal K M ∧ L' ≤ M },
        have _ : Normal K M.1 := M.2.2.1
        PadicAlgClExt.absGalRestrictHom p K M.1 σ₀ = sec M := by
  let J := { M : IntermediateField K (PadicAlgClExt p K) //
    FiniteDimensional K M ∧ Normal K M ∧ L' ≤ M }
  let supJ : J → J → J := fun M₁ M₂ =>
    have _ : FiniteDimensional K M₁.1 := M₁.2.1; have _ : Normal K M₁.1 := M₁.2.2.1
    have _ : FiniteDimensional K M₂.1 := M₂.2.1; have _ : Normal K M₂.1 := M₂.2.2.1
    ⟨M₁.1 ⊔ M₂.1, IntermediateField.finiteDimensional_sup M₁.1 M₂.1,
      IntermediateField.normal_sup K (PadicAlgClExt p K) M₁.1 M₂.1,
      M₁.2.2.2.trans le_sup_left⟩
  let fieldOf : PadicAlgClExt p K → J := fun x =>
    let E := IntermediateField.adjoin K ((minpoly K x).rootSet (PadicAlgClExt p K))
    have _ : (minpoly K x).IsSplittingField K E :=
      IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    have _ : FiniteDimensional K E := Polynomial.IsSplittingField.finiteDimensional E (minpoly K x)
    have _ : Normal K E := Normal.of_isSplittingField (minpoly K x)
    ⟨L' ⊔ E, IntermediateField.finiteDimensional_sup L' E,
      IntermediateField.normal_sup K (PadicAlgClExt p K) L' E, le_sup_left⟩
  have hmem_fieldOf : ∀ x : PadicAlgClExt p K, x ∈ (fieldOf x).1 := fun x =>
    mem_of_le_of_mem le_sup_right (IntermediateField.subset_adjoin K _
      ((minpoly.monic (Algebra.IsIntegral.isIntegral x)).mem_rootSet.mpr (minpoly.aeval K x)))
  let f_fun : PadicAlgClExt p K → PadicAlgClExt p K := fun x =>
    ((sec (fieldOf x) ⟨x, hmem_fieldOf x⟩ : (fieldOf x).1) : PadicAlgClExt p K)
  have hf_eq : ∀ (M : J) (x : PadicAlgClExt p K) (hx : x ∈ M.1),
      f_fun x = ((sec M ⟨x, hx⟩ : M.1) : PadicAlgClExt p K) := fun M x hx =>
    (hcompat (fieldOf x) (supJ M (fieldOf x)) le_sup_right ⟨x, hmem_fieldOf x⟩).trans
      (hcompat M (supJ M (fieldOf x)) le_sup_left ⟨x, hx⟩).symm
  let M_L : J := ⟨L', inferInstance, inferInstance, le_rfl⟩
  let f_alg : PadicAlgClExt p K →ₐ[K] PadicAlgClExt p K :=
    { toFun := f_fun
      map_one' := by
        rw [hf_eq M_L 1 (one_mem L')]; exact congrArg Subtype.val (map_one (sec M_L))
      map_zero' := by
        rw [hf_eq M_L 0 (zero_mem L')]; exact congrArg Subtype.val (map_zero (sec M_L))
      map_add' := fun x y => by
        let Mxy := supJ (fieldOf x) (fieldOf y)
        have hxM : x ∈ Mxy.1 := mem_of_le_of_mem le_sup_left (hmem_fieldOf x)
        have hyM : y ∈ Mxy.1 := mem_of_le_of_mem le_sup_right (hmem_fieldOf y)
        rw [hf_eq Mxy (x + y) (add_mem hxM hyM), hf_eq Mxy x hxM, hf_eq Mxy y hyM]
        exact congrArg Subtype.val (map_add (sec Mxy) ⟨x, hxM⟩ ⟨y, hyM⟩)
      map_mul' := fun x y => by
        let Mxy := supJ (fieldOf x) (fieldOf y)
        have hxM : x ∈ Mxy.1 := mem_of_le_of_mem le_sup_left (hmem_fieldOf x)
        have hyM : y ∈ Mxy.1 := mem_of_le_of_mem le_sup_right (hmem_fieldOf y)
        rw [hf_eq Mxy (x * y) (mul_mem hxM hyM), hf_eq Mxy x hxM, hf_eq Mxy y hyM]
        exact congrArg Subtype.val (map_mul (sec Mxy) ⟨x, hxM⟩ ⟨y, hyM⟩)
      commutes' := fun r => by
        rw [hf_eq M_L (algebraMap K _ r) (IntermediateField.algebraMap_mem L' r)]
        exact congrArg Subtype.val ((sec M_L).commutes r) }
  have hf_bij : Function.Bijective f_alg := by
    refine ⟨f_alg.toRingHom.injective, fun y => ?_⟩
    let M := fieldOf y
    let xM : M.1 := (sec M).symm ⟨y, hmem_fieldOf y⟩
    refine ⟨xM.1, ?_⟩
    change f_fun xM.1 = y
    rw [hf_eq M xM.1 xM.2]
    exact congrArg Subtype.val (AlgEquiv.apply_symm_apply (sec M) ⟨y, hmem_fieldOf y⟩)
  let σ_cl : PadicAlgClExt p K ≃ₐ[K] PadicAlgClExt p K := AlgEquiv.ofBijective f_alg hf_bij
  let σ₀ : Field.absoluteGaloisGroup K := (PadicAlgClExt.absGalEquiv p K).symm σ_cl
  refine ⟨σ₀, fun M => ?_⟩
  have _ : Normal K M.1 := M.2.2.1; ext x
  have hc := AlgEquiv.restrictNormal_commutes (PadicAlgClExt.absGalEquiv p K σ₀) M.1 x
  change ((PadicAlgClExt.absGalRestrictHom p K M.1 σ₀ x : M.1) : PadicAlgClExt p K) = _
  rw [show ((PadicAlgClExt.absGalRestrictHom p K M.1 σ₀ x : M.1) : PadicAlgClExt p K) =
      (PadicAlgClExt.absGalEquiv p K σ₀) x.1 from hc,
    (PadicAlgClExt.absGalEquiv p K).apply_symm_apply σ_cl]
  exact hf_eq M x.1 x.2

/-- Profinite lifting of upper-ramification automorphisms from any finite normal intermediate field
`L' ≤ PadicAlgClExt p K` to `Field.absoluteGaloisGroup K` via
`nonempty_sections_of_finite_inverse_system`. -/
theorem profinite_upperRamification_surj (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L' : IntermediateField K (PadicAlgClExt p K)) [FiniteDimensional K L'] [Normal K L']
    (u : ℝ) (_hu : 0 < u)
    (hfinite : ∀ (A B : IntermediateField K (PadicAlgClExt p K))
      [FiniteDimensional K A] [Normal K A] [FiniteDimensional K B] [Normal K B]
      (hAB : A ≤ B),
      let _ : Algebra A B := (IntermediateField.inclusion hAB).toAlgebra
      let _ : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      Subgroup.map (AlgEquiv.restrictNormalHom A : (B ≃ₐ[K] B) →* (A ≃ₐ[K] A))
        (upperRamificationGroup p K B u) = upperRamificationGroup p K A u) :
    Subgroup.map (PadicAlgClExt.absGalRestrictHom p K L') (absUpperRamificationGroup p K u) =
      upperRamificationGroup p K L' u := by
  classical
  apply le_antisymm
  · rintro _ ⟨σ, hσ, rfl⟩; exact hσ L'
  · intro τ hτ
    let resMap : ∀ {A B : IntermediateField K (PadicAlgClExt p K)} [Normal K A],
        A ≤ B → (B ≃ₐ[K] B) →* (A ≃ₐ[K] A) := fun {A B} _ hAB =>
      let _ : Algebra A B := (IntermediateField.inclusion hAB).toAlgebra
      let _ : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      AlgEquiv.restrictNormalHom A
    have hresMap_val : ∀ {A B : IntermediateField K (PadicAlgClExt p K)} [Normal K A]
        (hAB : A ≤ B) (σ : B ≃ₐ[K] B) (x : A),
        ((resMap hAB σ x : A) : PadicAlgClExt p K) =
          ((σ ⟨x.1, hAB x.2⟩ : B) : PadicAlgClExt p K) := fun {A B} _ hAB σ x => by
      let _ : Algebra A B := (IntermediateField.inclusion hAB).toAlgebra
      have _ : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      exact congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ A x)
    have hresMap_id : ∀ {A : IntermediateField K (PadicAlgClExt p K)} [Normal K A]
        (σ : A ≃ₐ[K] A), resMap (le_refl A) σ = σ := fun σ => by
      ext x; exact hresMap_val (le_refl _) σ x
    have hresMap_comp : ∀ {A B C : IntermediateField K (PadicAlgClExt p K)}
        [Normal K A] [Normal K B] (hAB : A ≤ B) (hBC : B ≤ C) (σ : C ≃ₐ[K] C),
        resMap hAB (resMap hBC σ) = resMap (hAB.trans hBC) σ := fun hAB hBC σ => by
      ext x; rw [hresMap_val hAB, hresMap_val hBC, hresMap_val (hAB.trans hBC)]
    let J := { M : IntermediateField K (PadicAlgClExt p K) //
      FiniteDimensional K M ∧ Normal K M ∧ L' ≤ M }
    let supJ : J → J → J := fun M₁ M₂ =>
      have _ : FiniteDimensional K M₁.1 := M₁.2.1; have _ : Normal K M₁.1 := M₁.2.2.1
      have _ : FiniteDimensional K M₂.1 := M₂.2.1; have _ : Normal K M₂.1 := M₂.2.2.1
      ⟨M₁.1 ⊔ M₂.1, IntermediateField.finiteDimensional_sup M₁.1 M₂.1,
        IntermediateField.normal_sup K (PadicAlgClExt p K) M₁.1 M₂.1,
        M₁.2.2.2.trans le_sup_left⟩
    have _instDirJ : IsDirectedOrder J :=
      ⟨fun M₁ M₂ => ⟨supJ M₁ M₂,
        show M₁.1 ≤ M₁.1 ⊔ M₂.1 from le_sup_left,
        show M₂.1 ≤ M₁.1 ⊔ M₂.1 from le_sup_right⟩⟩
    let F : CategoryTheory.Functor Jᵒᵖ (Type _) :=
      { obj := fun M =>
          have _ : FiniteDimensional K M.unop.1 := M.unop.2.1
          have _ : Normal K M.unop.1 := M.unop.2.2.1
          { σM : M.unop.1 ≃ₐ[K] M.unop.1 //
            σM ∈ upperRamificationGroup p K M.unop.1 u ∧ resMap M.unop.2.2.2 σM = τ }
        map := fun {M₁ M₂} f =>
          TypeCat.ofHom fun s =>
            have _ : FiniteDimensional K M₁.unop.1 := M₁.unop.2.1
            have _ : Normal K M₁.unop.1 := M₁.unop.2.2.1
            have _ : FiniteDimensional K M₂.unop.1 := M₂.unop.2.1
            have _ : Normal K M₂.unop.1 := M₂.unop.2.2.1
            let hle : M₂.unop.1 ≤ M₁.unop.1 := CategoryTheory.leOfHom f.unop
            ⟨resMap hle s.1,
              by rw [← hfinite M₂.unop.1 M₁.unop.1 hle]; exact Subgroup.mem_map_of_mem _ s.2.1,
              by rw [hresMap_comp M₂.unop.2.2.2 hle s.1]; exact s.2.2⟩
        map_id := fun M => by
          have _ : FiniteDimensional K M.unop.1 := M.unop.2.1
          have _ : Normal K M.unop.1 := M.unop.2.2.1
          apply TypeCat.homEquiv.injective; funext s; exact Subtype.ext (hresMap_id s.1)
        map_comp := fun {M₁ M₂ M₃} f g => by
          have _ : FiniteDimensional K M₁.unop.1 := M₁.unop.2.1
          have _ : Normal K M₁.unop.1 := M₁.unop.2.2.1
          have _ : FiniteDimensional K M₂.unop.1 := M₂.unop.2.1
          have _ : Normal K M₂.unop.1 := M₂.unop.2.2.1
          have _ : FiniteDimensional K M₃.unop.1 := M₃.unop.2.1
          have _ : Normal K M₃.unop.1 := M₃.unop.2.2.1
          apply TypeCat.homEquiv.injective; funext s
          exact Subtype.ext (hresMap_comp (CategoryTheory.leOfHom g.unop)
            (CategoryTheory.leOfHom f.unop) s.1).symm }
    have _instFinF : ∀ M : Jᵒᵖ, Finite (F.obj M) := fun M => by
      have _ : FiniteDimensional K M.unop.1 := M.unop.2.1
      have _ : Normal K M.unop.1 := M.unop.2.2.1
      exact Subtype.finite
    have _instNeF : ∀ M : Jᵒᵖ, Nonempty (F.obj M) := fun M => by
      have _ : FiniteDimensional K M.unop.1 := M.unop.2.1
      have _ : Normal K M.unop.1 := M.unop.2.2.1
      have hmap := hfinite L' M.unop.1 M.unop.2.2.2
      rw [← hmap] at hτ
      obtain ⟨σM, hσM_mem, hσM_eq⟩ := Subgroup.mem_map.mp hτ
      exact ⟨⟨σM, hσM_mem, hσM_eq⟩⟩
    obtain ⟨sec, hsec⟩ := nonempty_sections_of_finite_inverse_system F
    have hcompat : ∀ (M₁ M₂ : J) (h12 : M₁.1 ≤ M₂.1) (x : M₁.1),
        ((sec (Opposite.op M₁)).1 x : PadicAlgClExt p K) =
          ((sec (Opposite.op M₂)).1 ⟨x.1, h12 x.2⟩ : PadicAlgClExt p K) := by
      intro M₁ M₂ h12 x
      have _ : FiniteDimensional K M₁.1 := M₁.2.1; have _ : Normal K M₁.1 := M₁.2.2.1
      have _ : FiniteDimensional K M₂.1 := M₂.2.1; have _ : Normal K M₂.1 := M₂.2.2.1
      have hsec_eq := hsec (CategoryTheory.homOfLE (h12 : M₁ ≤ M₂)).op
      have hval := congrArg (fun s : F.obj (Opposite.op M₁) => (s.1 x : PadicAlgClExt p K)) hsec_eq
      dsimp only [F] at hval; rw [TypeCat.ofHom_apply] at hval; rw [← hval]
      exact hresMap_val h12 (sec (Opposite.op M₂)).1 x
    obtain ⟨σ₀, hσ₀_on_J⟩ :=
      absGal_of_compatible_family p L' (fun M => (sec (Opposite.op M)).1) hcompat
    let M_L : J := ⟨L', inferInstance, inferInstance, le_rfl⟩
    refine ⟨σ₀, ?_, ?_⟩
    · intro N _ _
      let M : J := ⟨L' ⊔ N, IntermediateField.finiteDimensional_sup L' N,
        IntermediateField.normal_sup K (PadicAlgClExt p K) L' N, le_sup_left⟩
      have hM_mem : PadicAlgClExt.absGalRestrictHom p K M.1 σ₀ ∈ upperRamificationGroup p K M.1 u := by
        rw [hσ₀_on_J M]; exact (sec (Opposite.op M)).2.1
      have hres_N : PadicAlgClExt.absGalRestrictHom p K N σ₀ =
          resMap (le_sup_right : N ≤ M.1) (PadicAlgClExt.absGalRestrictHom p K M.1 σ₀) := by
        ext x; rw [hresMap_val (le_sup_right : N ≤ M.1)]
        exact (AlgEquiv.restrictNormal_commutes (PadicAlgClExt.absGalEquiv p K σ₀) N x).trans
          (AlgEquiv.restrictNormal_commutes (PadicAlgClExt.absGalEquiv p K σ₀) M.1
            ⟨x.1, mem_of_le_of_mem le_sup_right x.2⟩).symm
      rw [hres_N, ← hfinite N M.1 le_sup_right]
      exact Subgroup.mem_map_of_mem _ hM_mem
    · rw [hσ₀_on_J M_L, ← hresMap_id (sec (Opposite.op M_L)).1]
      exact (sec (Opposite.op M_L)).2.2

/-! ## Section 3: Absolute Upper-Ramification and Wild-Inertia Restriction -/

/-- For every `u > 0`, the absolute upper-ramification subgroup `G_K^u` is contained in the
absolute wild inertia subgroup `P_K`. -/
theorem absUpperRamificationGroup_le_absWildInertia (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {u : ℝ} (hu : 0 < u) :
    absUpperRamificationGroup p K u ≤ absWildInertia p K := by
  intro σ hσ M _ _
  exact upperRamificationGroup_le_of_lt p K M (i := 1) le_rfl
    (by simpa [herbrandPhi_zero] using hu) (hσ M)

/-- Finite-tower upper-ramification surjectivity for any finite Galois tower `M / L' / K`
of complete `ℚ_[p]`-extensions. -/
theorem upperRamificationGroup_map_restrictNormal_eq (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {L' : Type*} [NontriviallyNormedField L'] [IsUltrametricDist L'] [CompleteSpace L']
    [NormedAlgebra K L'] [FiniteDimensional K L'] [IsGalois K L']
    [NormedAlgebra ℚ_[p] L'] [FiniteDimensional ℚ_[p] L']
    {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
    [NormedAlgebra K M] [NormedAlgebra L' M] [IsScalarTower K L' M]
    [FiniteDimensional K M] [FiniteDimensional L' M] [IsGalois K M] [IsGalois L' M]
    {u : ℝ} (hu : 0 < u) :
    Subgroup.map (AlgEquiv.restrictNormalHom L' : (M ≃ₐ[K] M) →* (L' ≃ₐ[K] L'))
      (upperRamificationGroup p K M u) = upperRamificationGroup p K L' u := by
  have hmono_M := normRingOfIntegers_monogenic p (K := K) (E := M)
  have hmono_L := normRingOfIntegers_monogenic p (K := K) (E := L')
  have hpsi_KM := herbrandPhi_continuous_and_psi p (K := K) (E := M)
  have hpsi_KL := herbrandPhi_continuous_and_psi p (K := K) (E := L')
  have hpsi_LM := herbrandPhi_continuous_and_psi p (K := L') (E := M)
  let iKM := canonicalRamificationFun p (A := K) (B := M)
  let iKL := canonicalRamificationFun p (A := K) (B := L')
  let iLM := canonicalRamificationFun p (A := L') (B := M)
  have hiKM := mem_lowerRamificationGroup_iff_canonicalRamificationFun p (A := K) (B := M)
  have hiKL := mem_lowerRamificationGroup_iff_canonicalRamificationFun p (A := K) (B := L')
  have hiLM := mem_lowerRamificationGroup_iff_canonicalRamificationFun p (A := L') (B := M)
  obtain ⟨⟨hcard_KM, hcard_KL, hcard_LM, he_mul⟩, hi_incl, hcoset, hcoset_max⟩ :=
    serre_coset_ramification_formula p hmono_M hmono_L iKM iKL iLM hiKM hiKL hiLM
  exact (herbrand_composition_and_finite_surj p hpsi_KM.2 hpsi_KL.2 hpsi_LM.2
    iKM iKL iLM hiKM hiKL hiLM hcard_KM hcard_KL hcard_LM he_mul hi_incl hcoset hcoset_max).2 u hu

/-- Finite-tower upper-ramification surjectivity for `A ≤ B` inside `PadicAlgClExt p K`. -/
theorem finite_intermediate_upper_surj (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (u : ℝ) (hu : 0 < u)
    (A B : IntermediateField K (PadicAlgClExt p K))
    [FiniteDimensional K A] [Normal K A] [FiniteDimensional K B] [Normal K B]
    (hAB : A ≤ B) :
    let _ : Algebra A B := (IntermediateField.inclusion hAB).toAlgebra
    let _ : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Subgroup.map (AlgEquiv.restrictNormalHom A : (B ≃ₐ[K] B) →* (A ≃ₐ[K] A))
      (upperRamificationGroup p K B u) = upperRamificationGroup p K A u := by
  have hCharK : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let _instAlgAB : Algebra A B := (IntermediateField.inclusion hAB).toAlgebra
  have _instST_KAB : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _instNormAB : NormedAlgebra A B :=
    { toAlgebra := _instAlgAB
      norm_smul_le := fun a b => by
        change ‖(a : PadicAlgClExt p K) * (b : PadicAlgClExt p K)‖ ≤
          ‖(a : PadicAlgClExt p K)‖ * ‖(b : PadicAlgClExt p K)‖
        exact (norm_mul _ _).le }
  let _instAlgQpA : Algebra ℚ_[p] A := Algebra.compHom A (algebraMap ℚ_[p] K)
  have _instST_QpKA : IsScalarTower ℚ_[p] K A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _instNormQpA : NormedAlgebra ℚ_[p] A :=
    { toAlgebra := _instAlgQpA
      norm_smul_le := fun r x => by
        change ‖(algebraMap ℚ_[p] K r) • x‖ ≤ ‖r‖ * ‖x‖
        exact (norm_smul_le _ _).trans (by rw [norm_algebraMap']) }
  have _instFinQpA : FiniteDimensional ℚ_[p] A :=
    @FiniteDimensional.trans ℚ_[p] K A _ _ _ _ _ _instAlgQpA.toModule _instST_QpKA _ _
  have _instCompA : CompleteSpace A := FiniteDimensional.complete K A
  have _instCompB : CompleteSpace B := FiniteDimensional.complete K B
  have _instFinAB : FiniteDimensional A B :=
    @Module.Finite.of_restrictScalars_finite K A B _ _ _ _ _instAlgAB.toModule _ _instST_KAB _
  have _instGalKA : IsGalois K A := ⟨⟩
  have _instGalKB : IsGalois K B := ⟨⟩
  have _instGalAB : IsGalois A B :=
    @IsGalois.tower_top_of_isGalois K A B _ _ _ _ _ _instAlgAB _instST_KAB _instGalKB
  exact @upperRamificationGroup_map_restrictNormal_eq p _ K _ _ _ _ _
    A _ _ _instCompA _ _ _instGalKA _instNormQpA _instFinQpA
    B _ _ _instCompB _ _instNormAB _instST_KAB _ _instFinAB _instGalKB _instGalAB u hu

/-- **Absolute upper-ramification containment and profinite restriction surjectivity**:
for any finite Galois extension `L / K` inside `NormedAlgCl K`:
1. `absUpperRamificationGroup p K u ≤ absWildInertia p K` for all `u > 0`;
2. `Subgroup.map (absGalRestrictNormed L) (absUpperRamificationGroup p K u) = upperRamificationGroup p K L u`
   for all `u > 0`;
3. `Subgroup.map (absGalRestrictNormed L) (absWildInertia p K) = wildInertiaSubgroup p K L`. -/
theorem absUpperRamificationGroup_restrict_eq (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L] :
    (∀ u : ℝ, 0 < u → absUpperRamificationGroup p K u ≤ absWildInertia p K) ∧
    (∀ u : ℝ, 0 < u →
      Subgroup.map (absGalRestrictNormed L) (absUpperRamificationGroup p K u) =
        upperRamificationGroup p K L u) ∧
    Subgroup.map (absGalRestrictNormed L) (absWildInertia p K) = wildInertiaSubgroup p K L := by
  classical
  have h_part1 : ∀ u : ℝ, 0 < u → absUpperRamificationGroup p K u ≤ absWildInertia p K :=
    fun _ hu => absUpperRamificationGroup_le_absWildInertia p hu
  let L' : IntermediateField K (PadicAlgClExt p K) :=
    { carrier := L.carrier, mul_mem' := L.mul_mem', one_mem' := L.one_mem',
      add_mem' := L.add_mem', zero_mem' := L.zero_mem', algebraMap_mem' := L.algebraMap_mem',
      inv_mem' := L.inv_mem' }
  have _ : FiniteDimensional K L' := inferInstanceAs (FiniteDimensional K L)
  have _ : Normal K L' := inferInstanceAs (Normal K L)
  have _ : IsGalois K L' := inferInstanceAs (IsGalois K L)
  let e_L : L' ≃ₐ[K] L :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  let φ_L : (L' ≃ₐ[K] L') ≃* (L ≃ₐ[K] L) :=
    { toFun := fun τ => (e_L.symm.trans τ).trans e_L
      invFun := fun τ => (e_L.trans τ).trans e_L.symm
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl
      map_mul' := fun _ _ => by ext; rfl }
  have hres_eq : ∀ σ : Field.absoluteGaloisGroup K,
      φ_L (PadicAlgClExt.absGalRestrictHom p K L' σ) = absGalRestrictNormed L σ := by
    intro σ; ext x
    let σ_norm : NormedAlgCl K ≃ₐ[K] NormedAlgCl K :=
      { toRingEquiv := σ.toRingEquiv, commutes' := σ.commutes }
    have h1 : ((absGalRestrictNormed L σ x : L) : NormedAlgCl K) = σ.toRingEquiv x.1 :=
      AlgEquiv.restrictNormal_commutes σ_norm L x
    have h2 : ((PadicAlgClExt.absGalRestrictHom p K L' σ ⟨x.1, x.2⟩ : L') : PadicAlgClExt p K) =
        σ.toRingEquiv x.1 :=
      AlgEquiv.restrictNormal_commutes (PadicAlgClExt.absGalEquiv p K σ) L' ⟨x.1, x.2⟩
    change ((PadicAlgClExt.absGalRestrictHom p K L' σ ⟨x.1, x.2⟩ : L') : PadicAlgClExt p K) =
      ((absGalRestrictNormed L σ x : L) : NormedAlgCl K)
    rw [h1, h2]
  have hnorm_eq : ∀ y : L', ‖(y : L')‖ = ‖(e_L y : L)‖ := fun y => by
    have h1 := NormedAlgebra.norm_eq_spectralNorm K (y : PadicAlgClExt p K)
    have h2 := NormedAlgebra.norm_eq_spectralNorm K ((e_L y : L) : NormedAlgCl K)
    change ‖(y : PadicAlgClExt p K)‖ = ‖((e_L y : L) : NormedAlgCl K)‖
    rw [h1, h2]; rfl
  let e_ring : normRingOfIntegers L' ≃+* normRingOfIntegers L :=
    { toFun := fun y => ⟨e_L y.1, mem_normRingOfIntegers_iff.mpr <| by
        rw [← hnorm_eq]; exact mem_normRingOfIntegers_iff.mp y.2⟩
      invFun := fun y => ⟨e_L.symm y.1, mem_normRingOfIntegers_iff.mpr <| by
        have h := hnorm_eq (e_L.symm y.1); rw [h, e_L.apply_symm_apply]
        exact mem_normRingOfIntegers_iff.mp y.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
  have hmap_m : (IsLocalRing.maximalIdeal (normRingOfIntegers L')).map e_ring.toRingHom =
      IsLocalRing.maximalIdeal (normRingOfIntegers L) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]; intro z hz
      rw [Ideal.mem_comap, mem_maximalIdeal_normRingOfIntegers_iff]
      rw [mem_maximalIdeal_normRingOfIntegers_iff] at hz
      change ‖(e_L z.1 : L)‖ < 1; rw [← hnorm_eq]; exact hz
    · intro z hz
      have hz' : e_ring.symm z ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L') := by
        rw [mem_maximalIdeal_normRingOfIntegers_iff] at hz ⊢
        change ‖(e_ring.symm z).1‖ < 1; rw [hnorm_eq]; exact hz
      simpa [e_ring.apply_symm_apply] using Ideal.mem_map_of_mem e_ring.toRingHom hz'
  have hmap_m_symm : (IsLocalRing.maximalIdeal (normRingOfIntegers L)).map e_ring.symm.toRingHom ≤
      IsLocalRing.maximalIdeal (normRingOfIntegers L') := by
    rw [Ideal.map_le_iff_le_comap]; intro z hz
    rw [Ideal.mem_comap, mem_maximalIdeal_normRingOfIntegers_iff]
    rw [mem_maximalIdeal_normRingOfIntegers_iff] at hz
    change ‖(e_ring.symm z).1‖ < 1; rw [hnorm_eq]; exact hz
  have hpow_m_symm : ∀ k : ℕ,
      (IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ k).map e_ring.symm.toRingHom ≤
        IsLocalRing.maximalIdeal (normRingOfIntegers L') ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Ideal.map_mul, pow_succ]
      exact Ideal.mul_mono ih hmap_m_symm
  have hlower_iff : ∀ (i : ℕ) (τ : L' ≃ₐ[K] L'),
      τ ∈ lowerRamificationGroup K L' i ↔ φ_L τ ∈ lowerRamificationGroup K L i := by
    intro i τ
    have heq : ∀ x : normRingOfIntegers L',
        e_ring (galRingEquiv τ x - x) = galRingEquiv (φ_L τ) (e_ring x) - e_ring x := fun x => by
      ext1; ext1; rfl
    constructor
    · intro hτ y
      have h1 : e_ring (galRingEquiv τ (e_ring.symm y) - e_ring.symm y) ∈
          IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ (i + 1) := by
        rw [← hmap_m, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem e_ring.toRingHom (hτ (e_ring.symm y))
      have h2 := heq (e_ring.symm y); rw [e_ring.apply_symm_apply] at h2; rwa [← h2]
    · intro hτ x
      have hmem := hτ (e_ring x); rw [← heq x] at hmem
      simpa [e_ring.symm_apply_apply] using hpow_m_symm (i + 1) (Ideal.mem_map_of_mem e_ring.symm.toRingHom hmem)
  have hlower_map : ∀ i : ℕ,
      Subgroup.map φ_L.toMonoidHom (lowerRamificationGroup K L' i) = lowerRamificationGroup K L i := by
    intro i; ext σ; constructor
    · rintro ⟨τ, hτ, rfl⟩; exact (hlower_iff i τ).mp hτ
    · intro hσ
      exact ⟨φ_L.symm σ, (hlower_iff i (φ_L.symm σ)).mpr (by rw [φ_L.apply_symm_apply]; exact hσ),
        φ_L.apply_symm_apply σ⟩
  have hcard_eq : ∀ i : ℕ,
      Nat.card (lowerRamificationGroup K L' i) = Nat.card (lowerRamificationGroup K L i) := fun i =>
    Nat.card_congr
      { toFun := fun τ => ⟨φ_L τ.1, (hlower_iff i τ.1).mp τ.2⟩
        invFun := fun σ => ⟨φ_L.symm σ.1, (hlower_iff i (φ_L.symm σ.1)).mpr (by
          rw [φ_L.apply_symm_apply]; exact σ.2)⟩
        left_inv := fun τ => Subtype.ext (φ_L.symm_apply_apply τ.1)
        right_inv := fun σ => Subtype.ext (φ_L.apply_symm_apply σ.1) }
  have hphi_eq : herbrandPhi p K L' = herbrandPhi p K L := by
    funext t; simp only [herbrandPhi, hcard_eq]
  have hpsi_eq : herbrandPsi p K L' = herbrandPsi p K L := by
    funext u; simp only [herbrandPsi, hphi_eq]
  have hupper_map : ∀ u : ℝ,
      Subgroup.map φ_L.toMonoidHom (upperRamificationGroup p K L' u) =
        upperRamificationGroup p K L u := by
    intro u; by_cases hu0 : u < 0
    · change Subgroup.map φ_L.toMonoidHom (if u < 0 then ⊤ else _) = if u < 0 then ⊤ else _
      simp only [hu0, ↓reduceIte]
      exact Subgroup.map_top_of_surjective φ_L.toMonoidHom φ_L.surjective
    · change Subgroup.map φ_L.toMonoidHom (if u < 0 then ⊤ else _) = if u < 0 then ⊤ else _
      simp only [hu0, ↓reduceIte, hpsi_eq]; exact hlower_map ⌈herbrandPsi p K L u⌉₊
  have h_part2 : ∀ u : ℝ, 0 < u →
      Subgroup.map (absGalRestrictNormed L) (absUpperRamificationGroup p K u) =
        upperRamificationGroup p K L u := by
    intro u hu
    have hL' := profinite_upperRamification_surj p L' u hu
      (fun A B _ _ _ _ hAB => finite_intermediate_upper_surj p u hu A B hAB)
    have hcomp : absGalRestrictNormed L = φ_L.toMonoidHom.comp (PadicAlgClExt.absGalRestrictHom p K L') :=
      MonoidHom.ext fun σ => (hres_eq σ).symm
    rw [hcomp, ← Subgroup.map_map, hL', hupper_map u]
  have h_part3 : Subgroup.map (absGalRestrictNormed L) (absWildInertia p K) = wildInertiaSubgroup p K L := by
    apply le_antisymm
    · rintro _ ⟨σ, hσ, rfl⟩
      change absGalRestrictNormed L σ ∈ lowerRamificationGroup K L 1
      rw [← hres_eq σ, ← hlower_map 1]
      exact Subgroup.mem_map_of_mem _ (hσ L')
    · intro τ hτ
      let u : ℝ := herbrandPhi p K L ↑(1 : ℕ)
      have hu : 0 < u := by
        have hlt := herbrandPhi_strictMono p K L (by norm_num : (0 : ℝ) < ↑(1 : ℕ))
        rwa [herbrandPhi_zero] at hlt
      have hτ_upper : τ ∈ upperRamificationGroup p K L u :=
        le_upperRamificationGroup_of_le p K L (i := 1) (u := u) le_rfl hτ
      rw [← h_part2 u hu] at hτ_upper
      obtain ⟨σ, hσ_upper, rfl⟩ := Subgroup.mem_map.mp hτ_upper
      exact Subgroup.mem_map_of_mem _ (h_part1 u hu hσ_upper)
  exact ⟨h_part1, h_part2, h_part3⟩

end SimplyBranched.Conductors.DDMM
