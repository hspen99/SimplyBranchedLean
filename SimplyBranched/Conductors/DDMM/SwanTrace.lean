/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HerbrandSurjectivity

/-!
# Reynolds Trace-Codimension Formula and Swan Conductor Matching on Wild Inertia

This file establishes the Swan-conductor trace bridge for DDMM Theorem 11.3:
1. `finrank_quotient_fixedBySubgroup_eq_of_trace_eq`: universe-polymorphic Reynolds projector
   codimension identity in characteristic `0` (`ℚ_[ℓ]`), using
   `SimplyBranched.WildConductor.invariantSubmoduleTrace`.
2. `swanConductor_eq_swanConductorFinite_of_upper_codim_eq`: equality of `swanConductor p K ρ₁`
   and `(swanConductorFinite p K L ρ₂ : ℝ)` whenever the upper-ramification codimensions match
   for all `u > 0`, combining the overlap-interval Riemann-sum upper bound with evaluation at the
   explicit rational Herbrand partition `q k = herbrandPhi p K L k`.
3. `swanConductor_eq_swanConductorFinite_of_wild_trace_eq`: equality of `swanConductor p K ρ₁`
   and `(swanConductorFinite p K L ρ₂ : ℝ)` whenever `ρ₁` factors on `absWildInertia p K`
   through `wildInertiaSubgroup p K L` with matching `dim - Tr` on `absWildInertia p K`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open SimplyBranched SimplyBranched.WildConductor

/-! ## Section 1: Characteristic-0 Reynolds Averaging Codimension Formula -/

/-- Characteristic-0 Reynolds trace formula for a finite subgroup `H ≤ G`:
`|H| * dim(V / V^H) = ∑ h ∈ H, (dim V - Tr(ρ h))` in `ℚ_[ℓ]`. -/
private lemma card_mul_finrank_quotient_fixedBySubgroup (ℓ : ℕ) [Fact ℓ.Prime]
    {G : Type*} [Group G] (H : Subgroup G) [Fintype H]
    {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] [Module.Finite ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] G V) :
    (Fintype.card H : ℚ_[ℓ]) *
        (Module.finrank ℚ_[ℓ] (V ⧸ fixedBySubgroup ρ H) : ℚ_[ℓ]) =
      ∑ h : H, ((Module.finrank ℚ_[ℓ] V : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] V (ρ h.1)) := by
  have hcard_pos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard_ne : (Fintype.card H : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  let W : Submodule ℚ_[ℓ] V := fixedBySubgroup ρ H
  let P : V →ₗ[ℚ_[ℓ]] V := (Fintype.card H : ℚ_[ℓ])⁻¹ • ∑ h : H, ρ h.1
  have hP_mem : ∀ x : V, P x ∈ W := by
    intro x g hg
    change (ρ g) (P x) = P x
    have h1 : (ρ g) (P x) = (Fintype.card H : ℚ_[ℓ])⁻¹ • ∑ h : H, (ρ g) ((ρ h.1) x) := by
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    have h2 : ∑ h : H, (ρ g) ((ρ h.1) x) = ∑ h : H, (ρ h.1) x := by
      have hmul : ∀ h : H, (ρ g) ((ρ h.1) x) = (ρ ((⟨g, hg⟩ * h : H).1)) x := fun h => by
        change ((ρ g) * (ρ h.1)) x = (ρ (g * h.1)) x
        rw [← map_mul]
      simp_rw [hmul]
      exact Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : H)) _ _ fun _ => rfl
    rw [h1, h2]
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
  have hP_fix : ∀ v ∈ W, P v = v := by
    intro v hv
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
    have hsum : ∑ h : H, (ρ h.1) v = ∑ _ : H, v :=
      Finset.sum_congr rfl fun h _ => hv h.1 h.2
    rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ],
      smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  have hinv : ∀ x ∈ W, P x ∈ W := fun x _ => hP_mem x
  have hrestr : P.restrict hinv = LinearMap.id :=
    LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (hP_fix v hv)
  have hquot : W.mapQ W P hinv = 0 :=
    LinearMap.ext fun x => Submodule.Quotient.induction_on W x fun v => by
      rw [Submodule.mapQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
      exact hP_mem v
  have htr_P : LinearMap.trace ℚ_[ℓ] V P = (Module.finrank ℚ_[ℓ] W : ℚ_[ℓ]) := by
    rw [invariantSubmoduleTrace W P hinv, hrestr, hquot, LinearMap.trace_id, map_zero, add_zero]
  have htr_sum : (Fintype.card H : ℚ_[ℓ]) * (Module.finrank ℚ_[ℓ] W : ℚ_[ℓ]) =
      ∑ h : H, LinearMap.trace ℚ_[ℓ] V (ρ h.1) := by
    rw [← htr_P]
    simp only [P, map_smul, smul_eq_mul, map_sum, mul_inv_cancel_left₀ hcard_ne]
  have hdim_add : (Module.finrank ℚ_[ℓ] (V ⧸ W) : ℚ_[ℓ]) + (Module.finrank ℚ_[ℓ] W : ℚ_[ℓ]) =
      (Module.finrank ℚ_[ℓ] V : ℚ_[ℓ]) := by
    exact_mod_cast W.finrank_quotient_add_finrank
  have hdim_sub : (Module.finrank ℚ_[ℓ] (V ⧸ W) : ℚ_[ℓ]) =
      (Module.finrank ℚ_[ℓ] V : ℚ_[ℓ]) - (Module.finrank ℚ_[ℓ] W : ℚ_[ℓ]) :=
    eq_sub_of_add_eq hdim_add
  calc (Fintype.card H : ℚ_[ℓ]) * (Module.finrank ℚ_[ℓ] (V ⧸ W) : ℚ_[ℓ])
      = (Fintype.card H : ℚ_[ℓ]) * (Module.finrank ℚ_[ℓ] V : ℚ_[ℓ]) -
          (Fintype.card H : ℚ_[ℓ]) * (Module.finrank ℚ_[ℓ] W : ℚ_[ℓ]) := by
        rw [hdim_sub, mul_sub]
    _ = (∑ _ : H, (Module.finrank ℚ_[ℓ] V : ℚ_[ℓ])) -
          ∑ h : H, LinearMap.trace ℚ_[ℓ] V (ρ h.1) := by
        rw [htr_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ h : H, ((Module.finrank ℚ_[ℓ] V : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] V (ρ h.1)) :=
        (Finset.sum_sub_distrib _ _).symm

/-- If two finite-dimensional `ℚ_[ℓ]`-representations `ρ₁, ρ₂` of a finite group `G` satisfy
`dim V₁ - Tr(ρ₁ g) = dim V₂ - Tr(ρ₂ g)` on a subgroup `H ≤ G`, then
`dim (V₁ / V₁^H) = dim (V₂ / V₂^H)`. Universe-polymorphic in `V₁, V₂`. -/
theorem finrank_quotient_fixedBySubgroup_eq_of_trace_eq (ℓ : ℕ) [Fact ℓ.Prime]
    {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    {V₁ : Type*} [AddCommGroup V₁] [Module ℚ_[ℓ] V₁] [Module.Finite ℚ_[ℓ] V₁]
    (ρ₁ : Representation ℚ_[ℓ] G V₁)
    {V₂ : Type*} [AddCommGroup V₂] [Module ℚ_[ℓ] V₂] [Module.Finite ℚ_[ℓ] V₂]
    (ρ₂ : Representation ℚ_[ℓ] G V₂)
    (htr : ∀ g ∈ H,
      (Module.finrank ℚ_[ℓ] V₁ : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] V₁ (ρ₁ g) =
        (Module.finrank ℚ_[ℓ] V₂ : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] V₂ (ρ₂ g)) :
    Module.finrank ℚ_[ℓ] (V₁ ⧸ fixedBySubgroup ρ₁ H) =
      Module.finrank ℚ_[ℓ] (V₂ ⧸ fixedBySubgroup ρ₂ H) := by
  let _ : Fintype H := Fintype.ofFinite H
  have hcard_pos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard_ne : (Fintype.card H : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have h1 := card_mul_finrank_quotient_fixedBySubgroup ℓ H ρ₁
  have h2 := card_mul_finrank_quotient_fixedBySubgroup ℓ H ρ₂
  have hsum : (∑ h : H, ((Module.finrank ℚ_[ℓ] V₁ : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] V₁ (ρ₁ h.1))) =
      ∑ h : H, ((Module.finrank ℚ_[ℓ] V₂ : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] V₂ (ρ₂ h.1)) :=
    Finset.sum_congr rfl fun h _ => htr h.1 h.2
  have hmul : (Fintype.card H : ℚ_[ℓ]) *
        (Module.finrank ℚ_[ℓ] (V₁ ⧸ fixedBySubgroup ρ₁ H) : ℚ_[ℓ]) =
      (Fintype.card H : ℚ_[ℓ]) *
        (Module.finrank ℚ_[ℓ] (V₂ ⧸ fixedBySubgroup ρ₂ H) : ℚ_[ℓ]) :=
    h1.trans (hsum.trans h2.symm)
  exact Nat.cast_injective (mul_left_cancel₀ hcard_ne hmul)

/-! ## Section 2: Swan Conductor Equality from Upper-Ramification Codimension Matching -/

/-- If `dim(V₁ / V₁^{G_K^u}) = dim(V₂ / V₂^{G_{L/K}^u})` for every `u > 0`, then
`swanConductor p K ρ₁ = (swanConductorFinite p K L ρ₂ : ℝ)`. -/
theorem swanConductor_eq_swanConductorFinite_of_upper_codim_eq (p ℓ : ℕ)
    [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    {V₁ : Type*} [AddCommGroup V₁] [Module ℚ_[ℓ] V₁] [Module.Finite ℚ_[ℓ] V₁]
    (ρ₁ : Representation ℚ_[ℓ] (Field.absoluteGaloisGroup K) V₁)
    {V₂ : Type*} [AddCommGroup V₂] [Module ℚ_[ℓ] V₂] [Module.Finite ℚ_[ℓ] V₂]
    (ρ₂ : Representation ℚ_[ℓ] (L ≃ₐ[K] L) V₂)
    (hcodim : ∀ u : ℝ, 0 < u →
      Module.finrank ℚ_[ℓ] (V₁ ⧸ fixedBySubgroup ρ₁ (absUpperRamificationGroup p K u)) =
        Module.finrank ℚ_[ℓ] (V₂ ⧸ fixedBySubgroup ρ₂ (upperRamificationGroup p K L u))) :
    swanConductor p K ρ₁ = (swanConductorFinite p K L ρ₂ : ℝ) := by
  let S : Set ℝ := { s : ℝ | ∃ (n : ℕ) (q : Fin (n + 1) → ℚ),
    q 0 = 0 ∧ StrictMono q ∧
    s = ∑ k : Fin n, ((q k.succ - q k.castSucc : ℚ) : ℝ) *
      (Module.finrank ℚ_[ℓ]
        (V₁ ⧸ fixedBySubgroup ρ₁ (absUpperRamificationGroup p K (q k.succ : ℝ))) : ℝ) }
  let G := fun i => @lowerRamificationGroup K L _ _ (FiniteDimensional.complete ℚ_[p] K) _ _ _
    (Algebra.IsAlgebraic.of_finite K L) i
  -- Upper bound: every Riemann sum in `S` is `≤ swanConductorFinite p K L ρ₂`
  have hupper_mem : ∀ s ∈ S, s ≤ (swanConductorFinite p K L ρ₂ : ℝ) := by
    rintro s ⟨n, q, hq0, hqs, rfl⟩
    let N := max 1 (ramificationBound p K L)
    let c : ℕ → ℝ := fun i => (Module.finrank ℚ_[ℓ] (V₂ ⧸ fixedBySubgroup ρ₂ (G i)) : ℝ)
    have hc_nonneg : ∀ i, 0 ≤ c i := fun i => Nat.cast_nonneg _
    have hc_anti : Antitone c := fun i j hij =>
      Nat.cast_le.mpr (finrank_quotient_anti
        (fixedBySubgroup_antitone ρ₂ (@lowerRamificationGroup_antitone K L _ _
          (FiniteDimensional.complete ℚ_[p] K) _ _ _ (Algebra.IsAlgebraic.of_finite K L) _ _ hij)))
    let ov : ℝ → ℝ → ℕ → ℝ := fun a b i =>
      max 0 (min b (herbrandPhi p K L i) - max a (herbrandPhi p K L (i - 1)))
    have hstep_le : ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b),
        (b - a) * (Module.finrank ℚ_[ℓ]
          (V₂ ⧸ fixedBySubgroup ρ₂ (upperRamificationGroup p K L b)) : ℝ) ≤
        ∑ i ∈ Finset.Ico 1 N, ov a b i * c i := by
      intro a b ha hab
      have hpos_b : 0 < b := lt_of_le_of_lt ha hab
      by_cases hgt : herbrandPhi p K L (N - 1 : ℕ) < b
      · have hupper_bot : upperRamificationGroup p K L b ≤ G N :=
          upperRamificationGroup_le_of_lt p K L (le_max_left 1 _) hgt
        have hNbot : G N = ⊥ := lowerRamificationGroup_eq_bot_of_ge p K L (le_max_right 1 _)
        have htop : fixedBySubgroup ρ₂ (upperRamificationGroup p K L b) = ⊤ := by
          rw [eq_bot_iff.mpr (hupper_bot.trans hNbot.le)]
          ext v; simp [fixedBySubgroup]
        rw [htop, finrank_quotient_top_eq_zero]
        simp only [Nat.cast_zero, mul_zero]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (le_max_left _ _) (hc_nonneg i)
      · have hb_le_phi : b ≤ herbrandPhi p K L (N - 1 : ℕ) := le_of_not_gt hgt
        let T := (Finset.Ico 1 N).filter (fun i : ℕ => b ≤ herbrandPhi p K L i)
        have hN_gt : 1 ≤ N := le_max_left 1 _
        have hT_ne : T.Nonempty := by
          by_cases hN1 : N = 1
          · exfalso
            have : b ≤ herbrandPhi p K L 0 := by simpa [hN1] using hb_le_phi
            rw [herbrandPhi_zero] at this
            linarith
          · exact ⟨N - 1, Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨by omega, Nat.sub_lt hN_gt Nat.one_pos⟩, hb_le_phi⟩⟩
        let i0 := T.min' hT_ne
        have hi0_mem : i0 ∈ T := Finset.min'_mem T hT_ne
        have hi0_Ico : i0 ∈ Finset.Ico 1 N := (Finset.mem_filter.mp hi0_mem).1
        have hi0_ge1 : 1 ≤ i0 := (Finset.mem_Ico.mp hi0_Ico).1
        have hi0_ltN : i0 < N := (Finset.mem_Ico.mp hi0_Ico).2
        have hbi0 : b ≤ herbrandPhi p K L i0 := (Finset.mem_filter.mp hi0_mem).2
        have hi0_prev : herbrandPhi p K L (i0 - 1 : ℕ) < b := by
          by_cases hi01 : i0 = 1
          · simpa [hi01, herbrandPhi_zero] using hpos_b
          · by_contra! hle
            have hprev_T : i0 - 1 ∈ T := Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hle⟩
            have := Finset.min'_le T (i0 - 1) hprev_T
            omega
        have hdim_i0 : (Module.finrank ℚ_[ℓ]
            (V₂ ⧸ fixedBySubgroup ρ₂ (upperRamificationGroup p K L b)) : ℝ) ≤ c i0 :=
          Nat.cast_le.mpr (finrank_quotient_anti (fixedBySubgroup_antitone ρ₂
            (upperRamificationGroup_le_of_lt p K L hi0_ge1 hi0_prev)))
        have hlen_cov : b - a ≤ ∑ i ∈ Finset.Ico 1 (i0 + 1), ov a b i := by
          have hsub_len : ∀ {m : ℕ} {x y : ℝ}, 0 ≤ x → x ≤ y →
              y ≤ herbrandPhi p K L m → y - x ≤ ∑ i ∈ Finset.Ico 1 (m + 1), ov x y i := by
            intro m
            induction m with
            | zero =>
              intro x y hx hxy hy0
              simp [herbrandPhi_zero] at hy0
              have : x = y := by linarith
              simp [this]
            | succ m ih =>
              intro x y hx hxy hym
              by_cases hym' : y ≤ herbrandPhi p K L m
              · calc y - x ≤ ∑ i ∈ Finset.Ico 1 (m + 1), ov x y i := ih hx hxy hym'
                  _ ≤ ∑ i ∈ Finset.Ico 1 (m + 2), ov x y i := by
                    conv_rhs => rw [Finset.sum_Ico_succ_top (Nat.le_add_left 1 _)]
                    exact le_add_of_nonneg_right (le_max_left _ _)
              · have hy_gt : herbrandPhi p K L m < y := lt_of_not_ge hym'
                rw [Finset.sum_Ico_succ_top (Nat.le_add_left 1 _)]
                by_cases hxm : x ≤ herbrandPhi p K L m
                · have h1 := (ih hx hxm le_rfl).trans (Finset.sum_le_sum fun i _ =>
                    max_le_max le_rfl (sub_le_sub_right (min_le_min_right _ hy_gt.le) _))
                  have hlast : y - herbrandPhi p K L m ≤ ov x y (m + 1) := by
                    dsimp [ov]
                    have hphi_sub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
                    rw [hphi_sub, min_eq_left hym, max_eq_right hxm]
                    exact le_max_right _ _
                  linarith
                · have hx_gt : herbrandPhi p K L m < x := lt_of_not_ge hxm
                  have hlast : y - x ≤ ov x y (m + 1) := by
                    dsimp [ov]
                    have hphi_sub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
                    rw [hphi_sub, min_eq_left hym, max_eq_left hx_gt.le]
                    exact le_max_right _ _
                  have h0 : 0 ≤ ∑ i ∈ Finset.Ico 1 (m + 1), ov x y i :=
                    Finset.sum_nonneg fun i _ => le_max_left _ _
                  linarith
          exact hsub_len ha hab.le hbi0
        have hterm_mono : ∑ i ∈ Finset.Ico 1 (i0 + 1), ov a b i * c i0 ≤
            ∑ i ∈ Finset.Ico 1 (i0 + 1), ov a b i * c i :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hc_anti (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2))
              (le_max_left _ _)
        have hsum_sub : ∑ i ∈ Finset.Ico 1 (i0 + 1), ov a b i * c i ≤
            ∑ i ∈ Finset.Ico 1 N, ov a b i * c i :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_right (Nat.succ_le_of_lt hi0_ltN))
            (fun i _ _ => mul_nonneg (le_max_left _ _) (hc_nonneg i))
        calc (b - a) * (Module.finrank ℚ_[ℓ]
                (V₂ ⧸ fixedBySubgroup ρ₂ (upperRamificationGroup p K L b)) : ℝ)
            ≤ (b - a) * c i0 := mul_le_mul_of_nonneg_left hdim_i0 (sub_nonneg.mpr hab.le)
          _ ≤ (∑ i ∈ Finset.Ico 1 (i0 + 1), ov a b i) * c i0 :=
              mul_le_mul_of_nonneg_right hlen_cov (hc_nonneg i0)
          _ = ∑ i ∈ Finset.Ico 1 (i0 + 1), ov a b i * c i0 := Finset.sum_mul _ _ _
          _ ≤ ∑ i ∈ Finset.Ico 1 N, ov a b i * c i := hterm_mono.trans hsum_sub
    have hsum_ov : ∀ i ∈ Finset.Ico 1 N,
        ∑ k : Fin n, ov (q k.castSucc : ℝ) (q k.succ : ℝ) i ≤
          herbrandPhi p K L i - herbrandPhi p K L (i - 1 : ℕ) := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hbound_end : ∀ (k : ℕ) (p_fn : Fin (k + 1) → ℚ), p_fn 0 = 0 → StrictMono p_fn →
          ∑ j : Fin k, ov (p_fn j.castSucc : ℝ) (p_fn j.succ : ℝ) i ≤
            max 0 (min (p_fn (Fin.last k) : ℝ) (herbrandPhi p K L i) -
              herbrandPhi p K L (i - 1 : ℕ)) := by
        intro k
        induction k with
        | zero => intro _ _ _; simp
        | succ k ihk =>
          intro p_fn hp0 hps
          let p' : Fin (k + 1) → ℚ := fun j => p_fn j.castSucc
          have h1 := ihk p' hp0 (fun a b hab => hps (Fin.castSucc_lt_castSucc_iff.mpr hab))
          rw [Fin.sum_univ_castSucc]
          dsimp [p'] at h1
          have hp_mono : (p_fn (Fin.last k).castSucc : ℝ) ≤ (p_fn (Fin.last (k + 1)) : ℝ) := by
            exact_mod_cast (hps.monotone (Fin.le_last (Fin.last k).castSucc))
          have hle_last : ∀ (x y α β : ℝ), α ≤ β → x ≤ y →
              max 0 (min x β - α) + max 0 (min y β - max x α) ≤ max 0 (min y β - α) := by
            intro x y α β hαβ hxy
            by_cases hxα : x ≤ α
            · have hm1 : min x β - α ≤ 0 := by linarith [min_le_left x β]
              rw [max_eq_left hm1, zero_add, max_eq_right hxα]
            · have hαx : α < x := lt_of_not_ge hxα
              rw [max_eq_left hαx.le]
              by_cases hβy : β ≤ y
              · by_cases hβx : β ≤ x
                · have hm2 : min y β - x ≤ 0 := by linarith [min_le_right y β]
                  rw [max_eq_left hm2, add_zero, min_eq_right hβx, min_eq_right hβy]
                · have hxβ : x < β := lt_of_not_ge hβx
                  rw [min_eq_left hxβ.le, min_eq_right hβy,
                    max_eq_right (sub_nonneg.mpr hαx.le),
                    max_eq_right (sub_nonneg.mpr hxβ.le),
                    max_eq_right (sub_nonneg.mpr (hαx.le.trans hxβ.le))]
                  linarith
              · have hyβ : y < β := lt_of_not_ge hβy
                have hxβ : x < β := hxy.trans_lt hyβ
                rw [min_eq_left hxβ.le, min_eq_left hyβ.le,
                  max_eq_right (sub_nonneg.mpr hαx.le),
                  max_eq_right (sub_nonneg.mpr hxy),
                  max_eq_right (sub_nonneg.mpr (hαx.le.trans hxy))]
                linarith
          have htr := hle_last (p_fn (Fin.last k).castSucc : ℝ)
            (p_fn (Fin.last (k + 1)) : ℝ) (herbrandPhi p K L (i - 1 : ℕ))
            (herbrandPhi p K L i)
            ((herbrandPhi_strictMono p K L).monotone (by exact_mod_cast Nat.sub_le i 1)) hp_mono
          have h1' : ∑ j : Fin k, ov (p_fn j.castSucc.castSucc : ℝ) (p_fn j.succ.castSucc : ℝ) i ≤
              max 0 (min (p_fn (Fin.last k).castSucc : ℝ) (herbrandPhi p K L i) -
                herbrandPhi p K L (i - 1 : ℕ)) := by
            convert h1 using 2; simp
          have hphi : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi1, Nat.cast_one]
          change ∑ j : Fin k, ov (p_fn j.castSucc.castSucc : ℝ) (p_fn j.succ.castSucc : ℝ) i +
              ov (p_fn (Fin.last k).castSucc : ℝ) (p_fn (Fin.last (k + 1)) : ℝ) i ≤ _
          dsimp [ov] at htr h1' ⊢
          rw [hphi] at htr h1' ⊢
          linarith
      calc ∑ k : Fin n, ov (q k.castSucc : ℝ) (q k.succ : ℝ) i
          ≤ max 0 (min (q (Fin.last n) : ℝ) (herbrandPhi p K L i) -
              herbrandPhi p K L (i - 1 : ℕ)) := hbound_end n q hq0 hqs
        _ ≤ herbrandPhi p K L i - herbrandPhi p K L (i - 1 : ℕ) := by
          rw [max_le_iff]
          exact ⟨sub_nonneg.mpr ((herbrandPhi_strictMono p K L).monotone
              (by exact_mod_cast Nat.sub_le i 1)),
            sub_le_sub_right (min_le_right _ _) _⟩
    have hmain : ∑ k : Fin n, ((q k.succ - q k.castSucc : ℚ) : ℝ) *
        (Module.finrank ℚ_[ℓ]
          (V₁ ⧸ fixedBySubgroup ρ₁ (absUpperRamificationGroup p K (q k.succ : ℝ))) : ℝ) ≤
        ∑ i ∈ Finset.Ico 1 N,
          (herbrandPhi p K L i - herbrandPhi p K L (i - 1 : ℕ)) * c i := by
      calc ∑ k : Fin n, ((q k.succ - q k.castSucc : ℚ) : ℝ) *
              (Module.finrank ℚ_[ℓ]
                (V₁ ⧸ fixedBySubgroup ρ₁ (absUpperRamificationGroup p K (q k.succ : ℝ))) : ℝ)
          = ∑ k : Fin n, ((q k.succ : ℝ) - (q k.castSucc : ℝ)) *
              (Module.finrank ℚ_[ℓ]
                (V₂ ⧸ fixedBySubgroup ρ₂ (upperRamificationGroup p K L (q k.succ : ℝ))) : ℝ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hkpos : (0 : ℝ) < (q k.succ : ℝ) := by
              have : (0 : ℚ) < q k.succ := hq0 ▸ hqs (Fin.succ_pos k)
              exact_mod_cast this
            rw [hcodim _ hkpos]
            push_cast; rfl
        _ ≤ ∑ k : Fin n, ∑ i ∈ Finset.Ico 1 N,
              ov (q k.castSucc : ℝ) (q k.succ : ℝ) i * c i := by
            apply Finset.sum_le_sum
            intro k _
            have hk0 : (0 : ℝ) ≤ (q k.castSucc : ℝ) := by
              exact_mod_cast hq0 ▸ hqs.monotone (Fin.zero_le k.castSucc)
            have hk_lt : (q k.castSucc : ℝ) < (q k.succ : ℝ) := by
              exact_mod_cast hqs k.castSucc_lt_succ
            exact hstep_le _ _ hk0 hk_lt
        _ = ∑ i ∈ Finset.Ico 1 N,
              (∑ k : Fin n, ov (q k.castSucc : ℝ) (q k.succ : ℝ) i) * c i := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ i ∈ Finset.Ico 1 N,
              (herbrandPhi p K L i - herbrandPhi p K L (i - 1 : ℕ)) * c i :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hsum_ov i hi) (hc_nonneg i)
    refine hmain.trans_eq ?_
    rw [swanConductorFinite_eq_sum_of_le p K L ρ₂ (le_max_right 1 _)]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hdiff := herbrandPhi_succ_sub p K L (i - 1)
    rw [Nat.sub_add_cancel hi1] at hdiff
    rw [hdiff]
  -- Lower bound: `(swanConductorFinite p K L ρ₂ : ℝ) ∈ S` via the rational Herbrand partition
  have hmem_S : (swanConductorFinite p K L ρ₂ : ℝ) ∈ S := by
    let N := ramificationBound p K L
    let q : Fin (N + 1) → ℚ := fun k =>
      ∑ i ∈ Finset.Ico 1 (k.val + 1), (Nat.card (G i) : ℚ) / (Nat.card (G 0) : ℚ)
    have hq0 : q 0 = 0 := by simp [q]
    have hqs : StrictMono q := by
      intro a b hab
      have h1a : 1 ≤ a.val + 1 := Nat.succ_pos a.val
      have hab' : a.val + 1 ≤ b.val + 1 := Nat.succ_le_succ hab.le
      have hsplit : q b = q a +
          ∑ i ∈ Finset.Ico (a.val + 1) (b.val + 1),
            (Nat.card (G i) : ℚ) / (Nat.card (G 0) : ℚ) := by
        dsimp only [q]
        exact (Finset.sum_Ico_consecutive _ h1a hab').symm
      rw [hsplit]
      have hpos : 0 < ∑ i ∈ Finset.Ico (a.val + 1) (b.val + 1),
          (Nat.card (G i) : ℚ) / (Nat.card (G 0) : ℚ) :=
        Finset.sum_pos (fun i _ => div_pos (Nat.cast_pos.mpr Nat.card_pos)
          (Nat.cast_pos.mpr Nat.card_pos)) (Finset.nonempty_Ico.mpr (Nat.succ_lt_succ hab))
      linarith
    have hq_real : ∀ k : Fin (N + 1), (q k : ℝ) = herbrandPhi p K L k.val := fun k => by
      rw [herbrandPhi_nat]
      simp only [q, Rat.cast_sum, Rat.cast_div, Rat.cast_natCast, G]
    have hq_diff : ∀ k : Fin N,
        q k.succ - q k.castSucc = (Nat.card (G (k.val + 1)) : ℚ) / (Nat.card (G 0) : ℚ) := fun k => by
      dsimp only [q]
      change (∑ i ∈ Finset.Ico 1 (k.val + 1 + 1), (Nat.card (G i) : ℚ) / (Nat.card (G 0) : ℚ)) -
        (∑ i ∈ Finset.Ico 1 (k.val + 1), (Nat.card (G i) : ℚ) / (Nat.card (G 0) : ℚ)) = _
      rw [Finset.sum_Ico_succ_top (Nat.succ_pos k.val), add_sub_cancel_left]
    have hupper_eq : ∀ k : Fin N,
        upperRamificationGroup p K L (q k.succ : ℝ) = G (k.val + 1) := fun k => by
      rw [hq_real k.succ]
      apply le_antisymm
      · refine upperRamificationGroup_le_of_lt p K L (i := k.val + 1) (Nat.succ_pos k.val) ?_
        have hlt : ((k.val : ℕ) : ℝ) < (((k.val + 1 : ℕ) : ℝ)) := by exact_mod_cast Nat.lt_succ_self k.val
        exact herbrandPhi_strictMono p K L hlt
      · exact le_upperRamificationGroup_of_le p K L (i := k.val + 1) le_rfl
    refine ⟨N, q, hq0, hqs, ?_⟩
    rw [swanConductorFinite_eq_sum_of_le p K L ρ₂ (Nat.le_succ N)]
    push_cast
    symm
    refine Finset.sum_bij (fun (k : Fin N) _ => k.val + 1)
      (fun k _ => Finset.mem_Ico.mpr ⟨Nat.succ_pos k.val, Nat.succ_lt_succ k.isLt⟩)
      (fun _ _ _ _ hab => Fin.ext (Nat.succ.inj hab))
      (fun i hi => ⟨⟨i - 1, by have := Finset.mem_Ico.mp hi; omega⟩,
        Finset.mem_univ _, by have := Finset.mem_Ico.mp hi; dsimp only; omega⟩)
      (fun k _ => ?_)
    have hkpos : (0 : ℝ) < (q k.succ : ℝ) := by
      have : (0 : ℚ) < q k.succ := hq0 ▸ hqs (Fin.succ_pos k)
      exact_mod_cast this
    rw [← Rat.cast_sub, hq_diff k, hcodim _ hkpos, hupper_eq k]
    push_cast; rfl
  have hS_ne : S.Nonempty := ⟨(swanConductorFinite p K L ρ₂ : ℝ), hmem_S⟩
  have hS_bdd : BddAbove S := ⟨(swanConductorFinite p K L ρ₂ : ℝ), hupper_mem⟩
  exact le_antisymm (csSup_le hS_ne hupper_mem) (le_csSup hS_bdd hmem_S)

/-! ## Section 3: Swan Conductor Equality from Wild-Inertia Trace Matching -/

/-- If `ρ₁` factors on `absWildInertia p K` through `wildInertiaSubgroup p K L` and satisfies
`dim V₁ - Tr(ρ₁ σ) = dim V₂ - Tr(ρ₂ (σ|_L))` for all `σ ∈ absWildInertia p K`, then
`swanConductor p K ρ₁ = (swanConductorFinite p K L ρ₂ : ℝ)`. -/
theorem swanConductor_eq_swanConductorFinite_of_wild_trace_eq (p ℓ : ℕ)
    [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    {V₁ : Type*} [AddCommGroup V₁] [Module ℚ_[ℓ] V₁] [Module.Finite ℚ_[ℓ] V₁]
    (ρ₁ : Representation ℚ_[ℓ] (Field.absoluteGaloisGroup K) V₁)
    {V₂ : Type*} [AddCommGroup V₂] [Module ℚ_[ℓ] V₂] [Module.Finite ℚ_[ℓ] V₂]
    (ρ₂ : Representation ℚ_[ℓ] (L ≃ₐ[K] L) V₂)
    (htriv : ∀ τ ∈ absWildInertia p K, absGalRestrictNormed L τ = 1 → ρ₁ τ = 1)
    (htr : ∀ σ ∈ absWildInertia p K,
      (Module.finrank ℚ_[ℓ] V₁ : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] V₁ (ρ₁ σ) =
        (Module.finrank ℚ_[ℓ] V₂ : ℚ_[ℓ]) -
          LinearMap.trace ℚ_[ℓ] V₂ (ρ₂ (absGalRestrictNormed L σ))) :
    swanConductor p K ρ₁ = (swanConductorFinite p K L ρ₂ : ℝ) := by
  obtain ⟨hupper_le_wild, hupper_map, hwild_map⟩ :=
    absUpperRamificationGroup_restrict_eq p L
  let W := wildInertiaSubgroup p K L
  have hW_lift : ∀ τ : W, ∃ σ ∈ absWildInertia p K, absGalRestrictNormed L σ = τ.1 := by
    intro τ
    have hmem : τ.1 ∈ Subgroup.map (absGalRestrictNormed L) (absWildInertia p K) := by
      rw [hwild_map]
      exact τ.2
    exact Subgroup.mem_map.mp hmem
  let lift : W → Field.absoluteGaloisGroup K := fun τ => Classical.choose (hW_lift τ)
  have hlift_mem : ∀ τ : W, lift τ ∈ absWildInertia p K :=
    fun τ => (Classical.choose_spec (hW_lift τ)).1
  have hlift_eq : ∀ τ : W, absGalRestrictNormed L (lift τ) = τ.1 :=
    fun τ => (Classical.choose_spec (hW_lift τ)).2
  let ρ₁_wild : Representation ℚ_[ℓ] W V₁ :=
    { toFun := fun τ => ρ₁ (lift τ)
      map_one' := htriv (lift 1) (hlift_mem 1) (hlift_eq 1)
      map_mul' := fun τ₁ τ₂ => by
        let g : Field.absoluteGaloisGroup K := (lift (τ₁ * τ₂))⁻¹ * (lift τ₁ * lift τ₂)
        have hg_mem : g ∈ absWildInertia p K :=
          Subgroup.mul_mem _ (Subgroup.inv_mem _ (hlift_mem (τ₁ * τ₂)))
            (Subgroup.mul_mem _ (hlift_mem τ₁) (hlift_mem τ₂))
        have hg_eq : absGalRestrictNormed L g = 1 := by
          simp only [g, map_mul, map_inv, hlift_eq]
          change (τ₁.1 * τ₂.1)⁻¹ * (τ₁.1 * τ₂.1) = 1
          exact inv_mul_cancel _
        have hρg : ρ₁ g = 1 := htriv g hg_mem hg_eq
        calc ρ₁ (lift (τ₁ * τ₂))
            = ρ₁ (lift (τ₁ * τ₂)) * ρ₁ g := by rw [hρg, mul_one]
          _ = ρ₁ (lift (τ₁ * τ₂) * g) := (ρ₁.map_mul _ _).symm
          _ = ρ₁ (lift τ₁ * lift τ₂) := by simp [g]
          _ = ρ₁ (lift τ₁) * ρ₁ (lift τ₂) := ρ₁.map_mul _ _ }
  let ρ₂_wild : Representation ℚ_[ℓ] W V₂ := ρ₂.comp W.subtype
  have htr_wild : ∀ τ : W,
      (Module.finrank ℚ_[ℓ] V₁ : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] V₁ (ρ₁_wild τ) =
        (Module.finrank ℚ_[ℓ] V₂ : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] V₂ (ρ₂_wild τ) := fun τ => by
    simpa [ρ₁_wild, ρ₂_wild, hlift_eq τ] using htr (lift τ) (hlift_mem τ)
  refine swanConductor_eq_swanConductorFinite_of_upper_codim_eq p ℓ L ρ₁ ρ₂ ?_
  intro u hu
  have hupper_le_W : upperRamificationGroup p K L u ≤ W :=
    upperRamificationGroup_le_of_lt p K L le_rfl (by simpa [herbrandPhi_zero] using hu)
  let H_u : Subgroup W := (upperRamificationGroup p K L u).comap W.subtype
  have hfix₁ : fixedBySubgroup ρ₁ (absUpperRamificationGroup p K u) =
      fixedBySubgroup ρ₁_wild H_u := by
    ext v
    constructor
    · intro hv τ hτ
      have hτ_mem : τ.1 ∈ upperRamificationGroup p K L u := Subgroup.mem_comap.mp hτ
      have hτ_map : τ.1 ∈ Subgroup.map (absGalRestrictNormed L) (absUpperRamificationGroup p K u) := by
        rw [hupper_map u hu]
        exact hτ_mem
      obtain ⟨σ, hσ_upper, hσ_eq⟩ := Subgroup.mem_map.mp hτ_map
      have hσ_wild : σ ∈ absWildInertia p K := hupper_le_wild u hu hσ_upper
      let g : Field.absoluteGaloisGroup K := σ⁻¹ * lift τ
      have hg_mem : g ∈ absWildInertia p K :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ hσ_wild) (hlift_mem τ)
      have hg_eq : absGalRestrictNormed L g = 1 := by
        simp only [g, map_mul, map_inv, hσ_eq, hlift_eq]
        exact inv_mul_cancel _
      have hρg : ρ₁ g = 1 := htriv g hg_mem hg_eq
      have hρ_eq : ρ₁ (lift τ) = ρ₁ σ := by
        calc ρ₁ (lift τ)
            = ρ₁ (σ * g) := by simp [g]
          _ = ρ₁ σ * ρ₁ g := ρ₁.map_mul σ g
          _ = ρ₁ σ := by rw [hρg, mul_one]
      change (ρ₁ (lift τ)) v = v
      rw [hρ_eq]
      exact hv σ hσ_upper
    · intro hv σ hσ_upper
      have hσ_wild : σ ∈ absWildInertia p K := hupper_le_wild u hu hσ_upper
      have hσ_res : absGalRestrictNormed L σ ∈ upperRamificationGroup p K L u := by
        rw [← hupper_map u hu]
        exact Subgroup.mem_map_of_mem _ hσ_upper
      let τ : W := ⟨absGalRestrictNormed L σ, hupper_le_W hσ_res⟩
      have hτ_mem : τ ∈ H_u := Subgroup.mem_comap.mpr hσ_res
      let g : Field.absoluteGaloisGroup K := (lift τ)⁻¹ * σ
      have hg_mem : g ∈ absWildInertia p K :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (hlift_mem τ)) hσ_wild
      have hg_eq : absGalRestrictNormed L g = 1 := by
        simp only [g, map_mul, map_inv, hlift_eq]
        exact inv_mul_cancel _
      have hρg : ρ₁ g = 1 := htriv g hg_mem hg_eq
      have hρ_eq : ρ₁ σ = ρ₁_wild τ := by
        calc ρ₁ σ
            = ρ₁ (lift τ * g) := by simp [g]
          _ = ρ₁ (lift τ) * ρ₁ g := ρ₁.map_mul (lift τ) g
          _ = ρ₁_wild τ := by rw [hρg, mul_one]; rfl
      rw [hρ_eq]
      exact hv τ hτ_mem
  have hfix₂ : fixedBySubgroup ρ₂ (upperRamificationGroup p K L u) =
      fixedBySubgroup ρ₂_wild H_u := by
    ext v
    constructor
    · intro hv τ hτ
      exact hv τ.1 (Subgroup.mem_comap.mp hτ)
    · intro hv g hg
      exact hv ⟨g, hupper_le_W hg⟩ (Subgroup.mem_comap.mpr hg)
  rw [hfix₁, hfix₂]
  exact finrank_quotient_fixedBySubgroup_eq_of_trace_eq ℓ H_u ρ₁_wild ρ₂_wild
    (fun τ _ => htr_wild τ)

end SimplyBranched.Conductors.DDMM
