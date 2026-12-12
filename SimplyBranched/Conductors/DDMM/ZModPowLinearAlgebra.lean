/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.GraphCohomology
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace

/-!
# Finite Free `ℤ/ℓⁿ`-Module Linear Algebra, Bilinear Duality, and Unipotent Order Bounds

Pure algebraic foundations over `Λ = ZMod (ℓ ^ n)` (`ℓ` prime, `1 ≤ n`) used by
`semistable_specialization_and_PL_trace`:

1. **Cardinality and direct summands**:
   - `natCard_eq_pow_finrank_of_free`: `Nat.card M = (Nat.card Λ) ^ Module.finrank Λ M`.
   - `exists_retraction_of_free_submodule_zmodPow`: any finite free submodule `W₀ ≤ V` of a finite
     free `ZMod (ℓ ^ n)`-module admits a `ZMod (ℓ ^ n)`-linear retraction `V →ₗ W₀` (via mod-`ℓ`
     basis extension and `ℓ`-adic induction).
2. **Orthogonal complement and trace duality**:
   - `bilin_quotient_equiv_dual`: for a left-nondegenerate bilinear form `e : V →ₗ V →ₗ Λ` on a
     finite free `Λ`-module and finite free submodules `W₀ ≤ W ≤ V` with `e(W, W₀) = 0` and
     `finrank V = finrank W + finrank W₀`, `W = W₀^⊥` and `V ⧸ W ≃ₗ[Λ] Module.Dual Λ W₀`.
   - `trace_quotient_eq_trace_dual_inv`: for an `e`-preserving automorphism `T : V ≃ₗ[Λ] V`
     stabilizing `W₀` and `W`, `Tr(T | V ⧸ W) = Tr(T⁻¹ | W₀)`.
   - `trace_eq_add_quotient_of_free_quotient`: trace additivity `Tr(T | V) = Tr(T | W) + Tr(T | V/W)`.
3. **Unipotent + `p`-power order triviality** (`P_L`-triviality):
   - `linearEquiv_eq_id_of_id_on_sub_and_quot_of_pow_p_eq_id`: if `T : V ≃ₗ[Λ] V` acts as `id` on
     `W` and on `V ⧸ W`, and `T ^ (p ^ m) = id` with `p ≠ ℓ` prime, then `T = id`.
4. **Block-permutation trace**:
   - `trace_pi_of_support_perm`: trace of a block-permuting linear endomorphism on `∀ i, M i`
     equals the sum of traces over fixed indices `i` with `σ i = i`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Module

/-! ## Section 1: Cardinality and Direct Summands over `ZMod (ℓ ^ n)` -/

section FreeSubmoduleRetraction

/-- Over any finite nontrivial commutative ring `Λ`, a finite free `Λ`-module `M` has cardinality
`(Nat.card Λ) ^ (Module.finrank Λ M)`. -/
theorem natCard_eq_pow_finrank_of_free (Λ M : Type*) [CommRing Λ] [Nontrivial Λ] [Finite Λ]
    [AddCommGroup M] [Module Λ M] [Module.Free Λ M] [Module.Finite Λ M] :
    Nat.card M = (Nat.card Λ) ^ Module.finrank Λ M := by
  let b := Module.Free.chooseBasis Λ M
  have hcard_idx : Nat.card (Module.Free.ChooseBasisIndex Λ M) = Module.finrank Λ M := by
    rw [Nat.card_eq_fintype_card]
    exact (Module.finrank_eq_card_chooseBasisIndex (R := Λ) (M := M)).symm
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, hcard_idx]

/-- Over any finite nontrivial commutative ring `Λ`, the dual `Module.Dual Λ M` of a finite free
`Λ`-module `M` has cardinality `(Nat.card Λ) ^ (Module.finrank Λ M)`. -/
theorem natCard_dual_eq_pow_finrank_of_free (Λ M : Type*) [CommRing Λ] [Nontrivial Λ] [Finite Λ]
    [AddCommGroup M] [Module Λ M] [Module.Free Λ M] [Module.Finite Λ M] :
    Nat.card (Module.Dual Λ M) = (Nat.card Λ) ^ Module.finrank Λ M := by
  classical
  let b := Module.Free.chooseBasis Λ M
  have hcard_idx : Nat.card (Module.Free.ChooseBasisIndex Λ M) = Module.finrank Λ M := by
    rw [Nat.card_eq_fintype_card]
    exact (Module.finrank_eq_card_chooseBasisIndex (R := Λ) (M := M)).symm
  rw [Nat.card_congr b.dualBasis.equivFun.toEquiv, Nat.card_fun, hcard_idx]

/-- Helper: if `ℓ` is prime, `m < n`, and `ℓ ^ m * a = 0` in `ZMod (ℓ ^ n)`, then `ℓ ∣ a.val`. -/
private lemma prime_dvd_val_of_pow_mul_eq_zero {ℓ m n : ℕ} [Fact ℓ.Prime] (hmn : m < n)
    {a : ZMod (ℓ ^ n)} (h : ((ℓ ^ m : ℕ) : ZMod (ℓ ^ n)) * a = 0) :
    ℓ ∣ a.val := by
  have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have _ : NeZero (ℓ ^ n) := ⟨(pow_pos hℓ n).ne'⟩
  have hcast : ((ℓ ^ m * a.val : ℕ) : ZMod (ℓ ^ n)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact h
  have hdvd : ℓ ^ n ∣ ℓ ^ m * a.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hsplit : ℓ ^ n = ℓ ^ m * ℓ ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn.le]
  have hdvd1 : ℓ ^ m * ℓ ^ (n - m) ∣ ℓ ^ m * a.val := hsplit ▸ hdvd
  have hdvd' : ℓ ^ (n - m) ∣ a.val := (Nat.mul_dvd_mul_iff_left (pow_pos hℓ m)).mp hdvd1
  exact (dvd_pow_self ℓ (by omega : n - m ≠ 0)).trans hdvd'

/-- Any finite free submodule `W₀ ≤ V` of a finite free `ZMod (ℓ ^ n)`-module (`ℓ` prime, `1 ≤ n`)
is a direct summand: there exists a `ZMod (ℓ ^ n)`-linear retraction `π : V →ₗ W₀`. -/
theorem exists_retraction_of_free_submodule_zmodPow {ℓ n : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n)
    {V : Type*} [AddCommGroup V] [Module (ZMod (ℓ ^ n)) V]
    [Module.Free (ZMod (ℓ ^ n)) V] [Module.Finite (ZMod (ℓ ^ n)) V]
    (W₀ : Submodule (ZMod (ℓ ^ n)) V)
    [Module.Free (ZMod (ℓ ^ n)) W₀] [Module.Finite (ZMod (ℓ ^ n)) W₀] :
    ∃ π : V →ₗ[ZMod (ℓ ^ n)] W₀, ∀ w : W₀, π w.1 = w := by
  classical
  let Λ := ZMod (ℓ ^ n)
  have hℓ : ℓ.Prime := Fact.out
  have hpow_gt : 1 < ℓ ^ n := one_lt_pow₀ hℓ.one_lt (by omega)
  have _ : Nontrivial Λ := ZMod.nontrivial_iff.mpr (by omega)
  have _ : NeZero (ℓ ^ n) := ⟨by omega⟩
  have _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let d := Module.finrank Λ V
  let r₀ := Module.finrank Λ W₀
  let bV : Module.Basis (Fin d) Λ V :=
    (Module.Free.chooseBasis Λ V).reindex
      (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex (R := Λ) (M := V)).symm)
  let bW : Module.Basis (Fin r₀) Λ W₀ :=
    (Module.Free.chooseBasis Λ W₀).reindex
      (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex (R := Λ) (M := W₀)).symm)
  let eV : V ≃ₗ[Λ] (Fin d → Λ) := bV.equivFun
  let eW : W₀ ≃ₗ[Λ] (Fin r₀ → Λ) := bW.equivFun
  let redR : Λ →+* ZMod ℓ := ZMod.castHom (dvd_pow_self ℓ (by omega : n ≠ 0)) (ZMod ℓ)
  let redV : (Fin d → Λ) → (Fin d → ZMod ℓ) := fun v k => redR (v k)
  have hredR_zero_iff : ∀ a : Λ, redR a = 0 ↔ ℓ ∣ a.val := fun a => by
    have ha : redR a = (a.val : ZMod ℓ) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      exact map_natCast redR a.val
    rw [ha, ZMod.natCast_eq_zero_iff]
  have hredV_add : ∀ x y : Fin d → Λ, redV (x + y) = redV x + redV y := fun x y => by
    funext k; exact map_add redR (x k) (y k)
  have hredV_smul : ∀ (c : Λ) (x : Fin d → Λ), redV (c • x) = redR c • redV x := fun c x => by
    funext k; exact map_mul redR c (x k)
  have hredV_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Fin d → Λ),
      redV (∑ i ∈ s, f i) = ∑ i ∈ s, redV (f i) := fun s f => by
    funext k
    change redR ((∑ i ∈ s, f i) k) = (∑ i ∈ s, redV (f i)) k
    rw [Finset.sum_apply, Finset.sum_apply, map_sum]
  let v_bar : Fin r₀ → (Fin d → ZMod ℓ) := fun i => redV (eV (bW i).1)
  have hv_indep : LinearIndependent (ZMod ℓ) v_bar := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let ĉ : Fin r₀ → Λ := fun i => ((c i).val : Λ)
    have hred_c : ∀ i, redR (ĉ i) = c i := fun i => by
      dsimp only [ĉ]; rw [map_natCast, ZMod.natCast_zmod_val]
    have hsum_red : redV (∑ i, ĉ i • eV (bW i).1) = 0 := by
      rw [hredV_sum]
      simpa only [hredV_smul, hred_c] using hc
    have hmul0 : ((ℓ ^ (n - 1) : ℕ) : Λ) • (∑ i, ĉ i • eV (bW i).1) = 0 := by
      funext k
      have hk : ℓ ∣ ((∑ i, ĉ i • eV (bW i).1) k).val :=
        (hredR_zero_iff _).mp (congrFun hsum_red k)
      obtain ⟨t, ht⟩ := hk
      change ((ℓ ^ (n - 1) : ℕ) : Λ) * ((∑ i, ĉ i • eV (bW i).1) k) = 0
      rw [← ZMod.natCast_zmod_val ((∑ i, ĉ i • eV (bW i).1) k), ht, ← Nat.cast_mul, ← mul_assoc,
        ← pow_succ, Nat.sub_add_cancel hn, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hW0 : ∑ i, (((ℓ ^ (n - 1) : ℕ) : Λ) * ĉ i) • bW i = 0 := by
      apply Subtype.ext
      apply eV.injective
      rw [Submodule.coe_zero, map_zero, Submodule.coe_sum, map_sum]
      simpa only [Submodule.coe_smul_of_tower, map_smul, Finset.smul_sum, smul_smul] using hmul0
    have hcoeff0 := Fintype.linearIndependent_iff.mp bW.linearIndependent _ hW0
    intro i
    have hi0 : ((ℓ ^ (n - 1) * (c i).val : ℕ) : Λ) = 0 := by
      rw [Nat.cast_mul]
      exact hcoeff0 i
    have hdvd : ℓ ^ n ∣ ℓ ^ (n - 1) * (c i).val := (ZMod.natCast_eq_zero_iff _ _).mp hi0
    have hsplit : ℓ ^ n = ℓ ^ (n - 1) * ℓ := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have hdvd1 : ℓ ^ (n - 1) * ℓ ∣ ℓ ^ (n - 1) * (c i).val := hsplit ▸ hdvd
    have hdvd_c : ℓ ∣ (c i).val := (Nat.mul_dvd_mul_iff_left (pow_pos hℓ.pos (n - 1))).mp hdvd1
    rw [← ZMod.natCast_zmod_val (c i), ZMod.natCast_eq_zero_iff]
    exact hdvd_c
  let W_bar : Submodule (ZMod ℓ) (Fin d → ZMod ℓ) := Submodule.span (ZMod ℓ) (Set.range v_bar)
  obtain ⟨U_bar, hcomp⟩ := Submodule.exists_isCompl W_bar
  let r₁ := Module.finrank (ZMod ℓ) U_bar
  let bU : Module.Basis (Fin r₁) (ZMod ℓ) U_bar := Module.finBasis (ZMod ℓ) U_bar
  have hrW : Module.finrank (ZMod ℓ) W_bar = r₀ := by
    rw [finrank_span_eq_card hv_indep, Fintype.card_fin]
  have hr_add : r₀ + r₁ = d := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcomp
    rw [hrW, Module.finrank_fin_fun] at h1
    exact h1
  let u : Fin r₁ → (Fin d → Λ) := fun j k => (((bU j).1 k).val : Λ)
  have hred_u : ∀ j, redV (u j) = (bU j).1 := fun j => by
    funext k
    change redR (((bU j).1 k).val : Λ) = (bU j).1 k
    rw [map_natCast, ZMod.natCast_zmod_val]
  let F : ((Fin r₀ → Λ) × (Fin r₁ → Λ)) →ₗ[Λ] (Fin d → Λ) :=
    { toFun := fun p => ∑ i, p.1 i • eV (bW i).1 + ∑ j, p.2 j • u j
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          smul_add, Finset.smul_sum, smul_smul] }
  have hF_inj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hdvd_all : ∀ m : ℕ, m ≤ n →
        (∀ i, ℓ ^ m ∣ (p.1 i).val) ∧ (∀ j, ℓ ^ m ∣ (p.2 j).val) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨fun _ => one_dvd _, fun _ => one_dvd _⟩
      | succ m ih =>
        intro hmn
        obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hmn)
        let a : Fin r₀ → ℕ := fun i => (p.1 i).val / ℓ ^ m
        let b : Fin r₁ → ℕ := fun j => (p.2 j).val / ℓ ^ m
        have ha : ∀ i, p.1 i = ((ℓ ^ m : ℕ) : Λ) * (a i : Λ) := fun i => by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' (ih1 i), ZMod.natCast_zmod_val]
        have hb : ∀ j, p.2 j = ((ℓ ^ m : ℕ) : Λ) * (b j : Λ) := fun j => by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' (ih2 j), ZMod.natCast_zmod_val]
        let p' : (Fin r₀ → Λ) × (Fin r₁ → Λ) := (fun i => (a i : Λ), fun j => (b j : Λ))
        have hp_eq : p = ((ℓ ^ m : ℕ) : Λ) • p' := by
          ext i
          · exact ha i
          · exact hb i
        have hmul0 : ((ℓ ^ m : ℕ) : Λ) • F p' = 0 := by
          rw [← map_smul, ← hp_eq, hp]
        have hred0 : redV (F p') = 0 := by
          funext k
          exact (hredR_zero_iff _).mpr
            (prime_dvd_val_of_pow_mul_eq_zero (Nat.lt_of_succ_le hmn) (congrFun hmul0 k))
        have hsum0 : (∑ i, redR (p'.1 i) • v_bar i) + (∑ j, redR (p'.2 j) • (bU j).1) = 0 := by
          have h1 : redV (F p') =
              (∑ i, redR (p'.1 i) • v_bar i) + (∑ j, redR (p'.2 j) • (bU j).1) := by
            dsimp only [F, LinearMap.coe_mk, AddHom.coe_mk]
            rw [hredV_add, hredV_sum, hredV_sum]
            simp only [hredV_smul, hred_u, v_bar]
          exact h1.symm.trans hred0
        have hw_mem : (∑ i, redR (p'.1 i) • v_bar i) ∈ W_bar :=
          Submodule.sum_mem W_bar fun i _ =>
            Submodule.smul_mem W_bar _ (Submodule.subset_span ⟨i, rfl⟩)
        have hu_mem : (∑ j, redR (p'.2 j) • (bU j).1) ∈ U_bar :=
          Submodule.sum_mem U_bar fun j _ => Submodule.smul_mem U_bar _ (bU j).2
        have hw_eq_neg : ∑ i, redR (p'.1 i) • v_bar i = -(∑ j, redR (p'.2 j) • (bU j).1) :=
          eq_neg_of_add_eq_zero_left hsum0
        have hw0 : ∑ i, redR (p'.1 i) • v_bar i = 0 := by
          have hmem : (∑ i, redR (p'.1 i) • v_bar i) ∈ W_bar ⊓ U_bar :=
            ⟨hw_mem, hw_eq_neg ▸ neg_mem hu_mem⟩
          rwa [hcomp.inf_eq_bot, Submodule.mem_bot] at hmem
        have hu0 : ∑ j, redR (p'.2 j) • (bU j).1 = 0 := by
          rw [hw0, zero_add] at hsum0; exact hsum0
        have hu0' : ∑ j, redR (p'.2 j) • bU j = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_zero, Submodule.coe_sum]
          simpa only [Submodule.coe_smul_of_tower] using hu0
        have hred_a := Fintype.linearIndependent_iff.mp hv_indep _ hw0
        have hred_b := Fintype.linearIndependent_iff.mp bU.linearIndependent _ hu0'
        constructor
        · intro i
          have hℓa : ℓ ∣ a i := by
            have h1 : (a i : ZMod ℓ) = 0 := by
              rw [← map_natCast redR]
              exact hred_a i
            exact (ZMod.natCast_eq_zero_iff _ _).mp h1
          obtain ⟨q, hq⟩ := hℓa
          refine ⟨q, ?_⟩
          rw [← Nat.mul_div_cancel' (ih1 i)]
          change ℓ ^ m * a i = ℓ ^ (m + 1) * q
          rw [hq, pow_succ, mul_assoc]
        · intro j
          have hℓb : ℓ ∣ b j := by
            have h1 : (b j : ZMod ℓ) = 0 := by
              rw [← map_natCast redR]
              exact hred_b j
            exact (ZMod.natCast_eq_zero_iff _ _).mp h1
          obtain ⟨q, hq⟩ := hℓb
          refine ⟨q, ?_⟩
          rw [← Nat.mul_div_cancel' (ih2 j)]
          change ℓ ^ m * b j = ℓ ^ (m + 1) * q
          rw [hq, pow_succ, mul_assoc]
    obtain ⟨hd1, hd2⟩ := hdvd_all n le_rfl
    ext i
    · change p.1 i = 0
      rw [← ZMod.natCast_zmod_val (p.1 i), ZMod.natCast_eq_zero_iff]; exact hd1 i
    · change p.2 i = 0
      rw [← ZMod.natCast_zmod_val (p.2 i), ZMod.natCast_eq_zero_iff]; exact hd2 i
  have hcard : Fintype.card ((Fin r₀ → Λ) × (Fin r₁ → Λ)) = Fintype.card (Fin d → Λ) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_add, hr_add]
  have hF_bij : Function.Bijective F :=
    (Fintype.bijective_iff_injective_and_card F).mpr ⟨hF_inj, hcard⟩
  let eF : ((Fin r₀ → Λ) × (Fin r₁ → Λ)) ≃ₗ[Λ] (Fin d → Λ) := LinearEquiv.ofBijective F hF_bij
  refine ⟨eW.symm.toLinearMap.comp
    ((LinearMap.fst Λ (Fin r₀ → Λ) (Fin r₁ → Λ)).comp
      (eF.symm.toLinearMap.comp eV.toLinearMap)), fun w => ?_⟩
  have hFw : eF (eW w, 0) = eV w.1 := by
    change ∑ i, eW w i • eV (bW i).1 + ∑ j, (0 : Λ) • u j = eV w.1
    simp only [zero_smul, Finset.sum_const_zero, add_zero]
    have hsum : ∑ i, eW w i • bW i = w := bW.sum_repr w
    conv_rhs => rw [← hsum]
    rw [Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul_of_tower, map_smul]
  have hinv : eF.symm (eV w.1) = (eW w, 0) := (eF.symm_apply_eq).mpr hFw.symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hinv, LinearMap.fst_apply,
    LinearEquiv.symm_apply_apply]

end FreeSubmoduleRetraction

/-! ## Section 2: Bilinear Orthogonal Complement and Trace Duality over `ZMod (ℓ ^ n)` -/

section BilinearDuality

/-- **Orthogonal complement and quotient duality over `ZMod (ℓ ^ n)`**:
given a finite free `Λ`-module `V`, a left-nondegenerate bilinear form `e : V →ₗ[Λ] V →ₗ[Λ] Λ`,
and finite free submodules `W₀ ≤ W ≤ V` with `e(W, W₀) = 0` and
`finrank V = finrank W + finrank W₀`, the map `v ↦ (w₀ ↦ e v w₀)` has kernel exactly `W` and
induces a `Λ`-linear equivalence `V ⧸ W ≃ₗ[Λ] Module.Dual Λ W₀`. -/
def bilinQuotientEquivDual {ℓ n : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n)
    {V : Type*} [AddCommGroup V] [Module (ZMod (ℓ ^ n)) V]
    [Module.Free (ZMod (ℓ ^ n)) V] [Module.Finite (ZMod (ℓ ^ n)) V]
    (e : V →ₗ[ZMod (ℓ ^ n)] V →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n))
    (he_nondeg : ∀ v : V, (∀ y : V, e v y = 0) → v = 0)
    (W W₀ : Submodule (ZMod (ℓ ^ n)) V)
    [Module.Free (ZMod (ℓ ^ n)) W] [Module.Finite (ZMod (ℓ ^ n)) W]
    [Module.Free (ZMod (ℓ ^ n)) W₀] [Module.Finite (ZMod (ℓ ^ n)) W₀]
    (horth : ∀ w ∈ W, ∀ w₀ ∈ W₀, e w w₀ = 0)
    (hrank : Module.finrank (ZMod (ℓ ^ n)) V =
      Module.finrank (ZMod (ℓ ^ n)) W + Module.finrank (ZMod (ℓ ^ n)) W₀) :
    (V ⧸ W) ≃ₗ[ZMod (ℓ ^ n)] Module.Dual (ZMod (ℓ ^ n)) W₀ :=
  let Λ := ZMod (ℓ ^ n)
  have hℓ : ℓ.Prime := Fact.out
  have hpow_gt : 1 < ℓ ^ n := one_lt_pow₀ hℓ.one_lt (by omega)
  have _ : Nontrivial Λ := ZMod.nontrivial_iff.mpr (by omega)
  have _ : NeZero (ℓ ^ n) := ⟨by omega⟩
  have _ : Finite V := Module.finite_of_finite Λ
  have _ : Finite W := Module.finite_of_finite Λ
  have _ : Finite W₀ := Module.finite_of_finite Λ
  have _ : Finite (Module.Dual Λ V) := by
    classical
    exact Finite.of_equiv _ (Module.Free.chooseBasis Λ V).dualBasis.equivFun.toEquiv.symm
  have _ : Finite (Module.Dual Λ W₀) := by
    classical
    exact Finite.of_equiv _ (Module.Free.chooseBasis Λ W₀).dualBasis.equivFun.toEquiv.symm
  -- Step 1: `e : V →ₗ Dual Λ V` is bijective (injective between finite sets of equal cardinality).
  have he_inj : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact he_nondeg v fun y => congrFun (congrArg DFunLike.coe hv) y
  have he_card : Nat.card V = Nat.card (Module.Dual Λ V) := by
    rw [natCard_eq_pow_finrank_of_free Λ V, natCard_dual_eq_pow_finrank_of_free Λ V]
  have he_surj : Function.Surjective e := by
    classical
    let _ : Fintype V := Fintype.ofFinite V
    let _ : Fintype (Module.Dual Λ V) := Fintype.ofFinite (Module.Dual Λ V)
    exact ((Fintype.bijective_iff_injective_and_card e).mpr
      ⟨he_inj, by simpa only [Nat.card_eq_fintype_card] using he_card⟩).2
  let Ψ : V →ₗ[Λ] Module.Dual Λ W₀ := (LinearMap.dualMap W₀.subtype).comp e
  have hΨ_surj : Function.Surjective Ψ := by
    obtain ⟨π, hπ⟩ := exists_retraction_of_free_submodule_zmodPow hn W₀
    intro φ
    obtain ⟨v, hv⟩ := he_surj (φ.comp π)
    refine ⟨v, LinearMap.ext fun w₀ => ?_⟩
    change e v w₀.1 = φ w₀
    rw [hv, LinearMap.comp_apply, hπ w₀]
  have hW_le_ker : W ≤ LinearMap.ker Ψ := by
    intro w hw
    rw [LinearMap.mem_ker]
    exact LinearMap.ext fun w₀ => horth w hw w₀.1 w₀.2
  have hker_card : Nat.card (LinearMap.ker Ψ) = Nat.card W := by
    have hq_card : Nat.card V = Nat.card (LinearMap.ker Ψ) * Nat.card (Module.Dual Λ W₀) := by
      have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.ker Ψ).toAddSubgroup
      change Nat.card V = Nat.card (V ⧸ LinearMap.ker Ψ) * Nat.card (LinearMap.ker Ψ) at h1
      rw [mul_comm,
        Nat.card_congr (LinearMap.quotKerEquivOfSurjective Ψ hΨ_surj).toEquiv] at h1
      exact h1
    have hV_card : Nat.card V = (Nat.card Λ) ^ Module.finrank Λ V :=
      natCard_eq_pow_finrank_of_free Λ V
    have hW_card : Nat.card W = (Nat.card Λ) ^ Module.finrank Λ W :=
      natCard_eq_pow_finrank_of_free Λ W
    have hD_card : Nat.card (Module.Dual Λ W₀) = (Nat.card Λ) ^ Module.finrank Λ W₀ :=
      natCard_dual_eq_pow_finrank_of_free Λ W₀
    rw [hV_card, hrank, pow_add, hD_card] at hq_card
    have hpos : (Nat.card Λ) ^ Module.finrank Λ W₀ ≠ 0 := by
      rw [Nat.card_zmod]
      exact (pow_pos (pow_pos hℓ.pos n) _).ne'
    have heq := mul_right_cancel₀ hpos hq_card.symm
    exact heq.trans hW_card.symm
  have hW_eq_ker : W = LinearMap.ker Ψ := by
    let incl : W → LinearMap.ker Ψ := fun w => ⟨w.1, hW_le_ker w.2⟩
    have hinj : Function.Injective incl := fun a b hab =>
      Subtype.ext (congrArg (fun x : LinearMap.ker Ψ => x.1) hab)
    have hbij : Function.Bijective incl := by
      classical
      let _ : Fintype W := Fintype.ofFinite W
      let _ : Fintype (LinearMap.ker Ψ) := Fintype.ofFinite (LinearMap.ker Ψ)
      refine (Fintype.bijective_iff_injective_and_card incl).mpr ⟨hinj, ?_⟩
      simpa only [Nat.card_eq_fintype_card] using hker_card.symm
    refine le_antisymm hW_le_ker fun x hx => ?_
    obtain ⟨w, hw⟩ := hbij.2 ⟨x, hx⟩
    have hval : w.1 = x := congrArg (fun y : LinearMap.ker Ψ => y.1) hw
    exact hval ▸ w.2
  (Submodule.quotEquivOfEq W (LinearMap.ker Ψ) hW_eq_ker).trans
    (LinearMap.quotKerEquivOfSurjective Ψ hΨ_surj)

@[simp]
lemma bilinQuotientEquivDual_mk_apply {ℓ n : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n)
    {V : Type*} [AddCommGroup V] [Module (ZMod (ℓ ^ n)) V]
    [Module.Free (ZMod (ℓ ^ n)) V] [Module.Finite (ZMod (ℓ ^ n)) V]
    (e : V →ₗ[ZMod (ℓ ^ n)] V →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n))
    (he_nondeg : ∀ v : V, (∀ y : V, e v y = 0) → v = 0)
    (W W₀ : Submodule (ZMod (ℓ ^ n)) V)
    [Module.Free (ZMod (ℓ ^ n)) W] [Module.Finite (ZMod (ℓ ^ n)) W]
    [Module.Free (ZMod (ℓ ^ n)) W₀] [Module.Finite (ZMod (ℓ ^ n)) W₀]
    (horth : ∀ w ∈ W, ∀ w₀ ∈ W₀, e w w₀ = 0)
    (hrank : Module.finrank (ZMod (ℓ ^ n)) V =
      Module.finrank (ZMod (ℓ ^ n)) W + Module.finrank (ZMod (ℓ ^ n)) W₀)
    (v : V) (w₀ : W₀) :
    bilinQuotientEquivDual hn e he_nondeg W W₀ horth hrank (Submodule.Quotient.mk v) w₀ =
      e v w₀.1 :=
  rfl

/-- **Trace duality on `V ⧸ W ≃ₗ Module.Dual Λ W₀`**:
if `T : V ≃ₗ[Λ] V` preserves the left-nondegenerate bilinear form `e` and stabilizes `W` and `W₀`,
then the trace of the induced operator on `V ⧸ W` equals the trace of `T⁻¹` restricted to `W₀`. -/
theorem trace_quotient_eq_trace_dual_inv {ℓ n : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n)
    {V : Type*} [AddCommGroup V] [Module (ZMod (ℓ ^ n)) V]
    [Module.Free (ZMod (ℓ ^ n)) V] [Module.Finite (ZMod (ℓ ^ n)) V]
    (e : V →ₗ[ZMod (ℓ ^ n)] V →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n))
    (he_nondeg : ∀ v : V, (∀ y : V, e v y = 0) → v = 0)
    (W W₀ : Submodule (ZMod (ℓ ^ n)) V)
    [Module.Free (ZMod (ℓ ^ n)) W] [Module.Finite (ZMod (ℓ ^ n)) W]
    [Module.Free (ZMod (ℓ ^ n)) W₀] [Module.Finite (ZMod (ℓ ^ n)) W₀]
    (horth : ∀ w ∈ W, ∀ w₀ ∈ W₀, e w w₀ = 0)
    (hrank : Module.finrank (ZMod (ℓ ^ n)) V =
      Module.finrank (ZMod (ℓ ^ n)) W + Module.finrank (ZMod (ℓ ^ n)) W₀)
    (T : V ≃ₗ[ZMod (ℓ ^ n)] V)
    (he_inv : ∀ x y : V, e (T x) (T y) = e x y)
    (hW_stab : ∀ w ∈ W, T w ∈ W)
    (hW₀_stab : ∀ w₀ ∈ W₀, T w₀ ∈ W₀) :
    let Λ := ZMod (ℓ ^ n)
    have hW_map : W ≤ Submodule.comap T.toLinearMap W := fun w hw => hW_stab w hw
    have hW₀_inv_stab : ∀ w₀ ∈ W₀, T.symm w₀ ∈ W₀ := by
      let _ : NeZero (ℓ ^ n) := ⟨(pow_pos (Fact.out : ℓ.Prime).pos n).ne'⟩
      let _ : Finite W₀ := Module.finite_of_finite Λ
      let f₀ : W₀ → W₀ := fun w => ⟨T w.1, hW₀_stab w.1 w.2⟩
      have hf₀_inj : Function.Injective f₀ := fun a b hab =>
        Subtype.ext (T.injective (congrArg Subtype.val hab))
      have hf₀_surj : Function.Surjective f₀ := Finite.injective_iff_surjective.mp hf₀_inj
      intro w₀ hw₀
      obtain ⟨w₁, hw₁⟩ := hf₀_surj ⟨w₀, hw₀⟩
      have hval : T w₁.1 = w₀ := congrArg Subtype.val hw₁
      have hsymm : T.symm w₀ = w₁.1 := by rw [← hval, LinearEquiv.symm_apply_apply]
      exact hsymm ▸ w₁.2
    let T_Q : (V ⧸ W) →ₗ[Λ] (V ⧸ W) := Submodule.mapQ W W T.toLinearMap hW_map
    let T₀_inv : W₀ →ₗ[Λ] W₀ :=
      LinearMap.restrict T.symm.toLinearMap (fun w₀ hw₀ => hW₀_inv_stab w₀ hw₀)
    LinearMap.trace Λ (V ⧸ W) T_Q = LinearMap.trace Λ W₀ T₀_inv := by
  intro Λ hW_map hW₀_inv_stab T_Q T₀_inv
  let Φ : (V ⧸ W) ≃ₗ[Λ] Module.Dual Λ W₀ :=
    bilinQuotientEquivDual hn e he_nondeg W W₀ horth hrank
  have hconj : Φ.conj T_Q = Module.Dual.transpose (R := Λ) T₀_inv := by
    apply LinearMap.ext
    intro φ
    obtain ⟨q, rfl⟩ := Φ.surjective φ
    refine Submodule.Quotient.induction_on W q fun v => ?_
    apply LinearMap.ext
    intro w₀
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    change Φ (Submodule.Quotient.mk (T v)) w₀ = Φ (Submodule.Quotient.mk v) (T₀_inv w₀)
    rw [bilinQuotientEquivDual_mk_apply, bilinQuotientEquivDual_mk_apply]
    have hT_inv : T (T₀_inv w₀).1 = w₀.1 := T.apply_symm_apply w₀.1
    conv_lhs => rw [← hT_inv]
    exact he_inv v (T₀_inv w₀).1
  rw [← LinearMap.trace_conj' T_Q Φ, hconj, LinearMap.trace_transpose']

/-- If `T` fixes every element of `W` and preserves `e` with `e(W, W₀) = 0` and
`finrank V = finrank W + finrank W₀`, then `T` also induces the identity on `V ⧸ W` (i.e.
`∀ v : V, T v - v ∈ W`). -/
theorem sub_mem_of_bilin_of_id_on_sub {ℓ n : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n)
    {V : Type*} [AddCommGroup V] [Module (ZMod (ℓ ^ n)) V]
    [Module.Free (ZMod (ℓ ^ n)) V] [Module.Finite (ZMod (ℓ ^ n)) V]
    (e : V →ₗ[ZMod (ℓ ^ n)] V →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n))
    (he_nondeg : ∀ v : V, (∀ y : V, e v y = 0) → v = 0)
    (W W₀ : Submodule (ZMod (ℓ ^ n)) V) (hW₀W : W₀ ≤ W)
    [Module.Free (ZMod (ℓ ^ n)) W] [Module.Finite (ZMod (ℓ ^ n)) W]
    [Module.Free (ZMod (ℓ ^ n)) W₀] [Module.Finite (ZMod (ℓ ^ n)) W₀]
    (horth : ∀ w ∈ W, ∀ w₀ ∈ W₀, e w w₀ = 0)
    (hrank : Module.finrank (ZMod (ℓ ^ n)) V =
      Module.finrank (ZMod (ℓ ^ n)) W + Module.finrank (ZMod (ℓ ^ n)) W₀)
    (T : V ≃ₗ[ZMod (ℓ ^ n)] V)
    (he_inv : ∀ x y : V, e (T x) (T y) = e x y)
    (hT_W : ∀ w ∈ W, T w = w) (v : V) :
    T v - v ∈ W := by
  let Φ := bilinQuotientEquivDual hn e he_nondeg W W₀ horth hrank
  rw [← Submodule.Quotient.mk_eq_zero]
  apply Φ.injective
  rw [map_zero]
  apply LinearMap.ext
  intro w₀
  rw [bilinQuotientEquivDual_mk_apply, map_sub, LinearMap.sub_apply, LinearMap.zero_apply]
  have hTw₀ : T w₀.1 = w₀.1 := hT_W w₀.1 (hW₀W w₀.2)
  conv_lhs =>
    arg 1
    rw [← hTw₀]
  rw [he_inv v w₀.1, sub_self]

/-- Trace additivity for a `T`-stable submodule `W ≤ V` when `W` and `V ⧸ W` are finite free
over `Λ`. -/
theorem trace_eq_add_quotient_of_free_quotient {Λ : Type*} [CommRing Λ]
    {V : Type*} [AddCommGroup V] [Module Λ V]
    (W : Submodule Λ V)
    [Module.Free Λ W] [Module.Finite Λ W]
    [Module.Free Λ (V ⧸ W)] [Module.Finite Λ (V ⧸ W)]
    (T : V →ₗ[Λ] V) (hW_stab : ∀ w ∈ W, T w ∈ W) :
    let hW_map : W ≤ Submodule.comap T W := fun w hw => hW_stab w hw
    LinearMap.trace Λ V T =
      LinearMap.trace Λ W (LinearMap.restrict T hW_stab) +
      LinearMap.trace Λ (V ⧸ W) (Submodule.mapQ W W T hW_map) := by
  intro hW_map
  classical
  let bW := Module.Free.chooseBasis Λ W
  let bQ := Module.Free.chooseBasis Λ (V ⧸ W)
  let s : (V ⧸ W) →ₗ[Λ] V := bQ.constr Λ (fun i => Quotient.out (bQ i))
  have hps : ∀ q : V ⧸ W, W.mkQ (s q) = q := by
    intro q
    have h1 : W.mkQ.comp s = LinearMap.id := by
      apply bQ.ext
      intro i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, s, Module.Basis.constr_basis]
      exact Quotient.out_eq (bQ i)
    exact congrFun (congrArg DFunLike.coe h1) q
  exact trace_add_of_split_shortExact bW bQ W.subtype W.mkQ s
    Subtype.val_injective hps
    (by rw [Submodule.range_subtype, Submodule.ker_mkQ])
    (LinearMap.restrict T hW_stab) T (Submodule.mapQ W W T hW_map)
    (fun _ => rfl)
    (fun _ => rfl)

end BilinearDuality

/-! ## Section 3: Unipotent + `p`-Power Order Triviality (`P_L`-Triviality) -/

section UnipotentTriviality

/-- If `N ^ 2 = 0` in a ring `R`, then `(1 + N) ^ k = 1 + k * N` for all `k : ℕ`. -/
private lemma one_add_pow_of_sq_eq_zero {R : Type*} [Ring R] {N : R} (hN : N ^ 2 = 0) (k : ℕ) :
    (1 + N) ^ k = 1 + (k : R) * N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    have hsq : N * N = 0 := by simpa only [sq] using hN
    calc (1 + (k : R) * N) * (1 + N)
        = 1 + (k : R) * N + N + (k : R) * (N * N) := by noncomm_ring
      _ = 1 + ((k : R) + 1) * N := by rw [hsq, mul_zero, add_zero]; noncomm_ring

/-- **`P_L`-triviality algebraic lemma**: let `p ≠ ℓ` be primes, `1 ≤ n`, `Λ = ZMod (ℓ ^ n)`,
and let `T : V ≃ₗ[Λ] V` stabilize a submodule `W ≤ V`. If `T` acts trivially on `W` and on `V ⧸ W`
(i.e. `∀ v, T v - v ∈ W`), and `T ^ (p ^ m) = id` for some `m : ℕ`, then `T = id`. -/
theorem linearEquiv_eq_id_of_id_on_sub_and_quot_of_pow_p_eq_id
    {p ℓ n : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    {V : Type*} [AddCommGroup V] [Module (ZMod (ℓ ^ n)) V]
    (W : Submodule (ZMod (ℓ ^ n)) V)
    (T : V ≃ₗ[ZMod (ℓ ^ n)] V)
    (hT_W : ∀ w ∈ W, T w = w)
    (hT_Q : ∀ v : V, T v - v ∈ W)
    {m : ℕ} (hpow_p : T.toLinearMap ^ (p ^ m) = LinearMap.id) :
    T.toLinearMap = LinearMap.id := by
  let Λ := ZMod (ℓ ^ n)
  let N : Module.End Λ V := T.toLinearMap - 1
  have hN_sq : N ^ 2 = 0 := by
    rw [sq]
    apply LinearMap.ext
    intro v
    change T (T v - v) - (T v - v) = 0
    rw [hT_W (T v - v) (hT_Q v), sub_self]
  have hT_eq : (T.toLinearMap : Module.End Λ V) = 1 + N := by
    simp [N]
  have hpow_ell : T.toLinearMap ^ (ℓ ^ n) = LinearMap.id := by
    change (T.toLinearMap : Module.End Λ V) ^ (ℓ ^ n) = 1
    rw [hT_eq, one_add_pow_of_sq_eq_zero hN_sq (ℓ ^ n)]
    have hcast : ((ℓ ^ n : ℕ) : Module.End Λ V) = 0 := by
      apply LinearMap.ext
      intro v
      change ((ℓ ^ n : ℕ) • v : V) = 0
      rw [← Nat.cast_smul_eq_nsmul Λ, ZMod.natCast_self, zero_smul]
    rw [hcast, zero_mul, add_zero]
  -- Lift `T` to the group of linear automorphisms `LinearEquiv.automorphismGroup` via `T` itself.
  let u : (Module.End Λ V)ˣ :=
    { val := T.toLinearMap
      inv := T.symm.toLinearMap
      val_inv := LinearMap.ext fun v => T.apply_symm_apply v
      inv_val := LinearMap.ext fun v => T.symm_apply_apply v }
  have hu_p : u ^ (p ^ m) = 1 :=
    Units.ext (by change T.toLinearMap ^ (p ^ m) = 1; rw [Module.End.one_eq_id]; exact hpow_p)
  have hu_ell : u ^ (ℓ ^ n) = 1 :=
    Units.ext (by change T.toLinearMap ^ (ℓ ^ n) = 1; rw [Module.End.one_eq_id]; exact hpow_ell)
  have hcop : Nat.Coprime (p ^ m) (ℓ ^ n) :=
    ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).mpr hpℓ).pow m n
  have hdvd1 : orderOf u ∣ p ^ m := orderOf_dvd_of_pow_eq_one hu_p
  have hdvd2 : orderOf u ∣ ℓ ^ n := orderOf_dvd_of_pow_eq_one hu_ell
  have hdvd_gcd : orderOf u ∣ Nat.gcd (p ^ m) (ℓ ^ n) := Nat.dvd_gcd hdvd1 hdvd2
  rw [hcop.gcd_eq_one] at hdvd_gcd
  have hu1 : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd_gcd)
  exact congrArg Units.val hu1

end UnipotentTriviality

/-! ## Section 4: Block-Permutation Trace on a Finite Product of Free Modules -/

section BlockPermutationTrace

/-- For a finite family of finite free `Λ`-modules `M i` and a linear endomorphism `T` of
`∀ i, M i` whose `(i, i)`-block vanishes whenever `σ i ≠ i` and equals `T_diag i hi` whenever
`hi : σ i = i`, the trace of `T` equals `∑ i : {i // σ i = i}, Tr(T_diag i)`. -/
theorem trace_pi_of_support_perm {Λ : Type*} [CommRing Λ]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module Λ (M i)]
    [∀ i, Module.Free Λ (M i)] [∀ i, Module.Finite Λ (M i)]
    (σ : ι → ι) (T : (∀ i, M i) →ₗ[Λ] (∀ i, M i))
    (T_diag : ∀ i : ι, σ i = i → M i →ₗ[Λ] M i)
    (hT_off : ∀ (i : ι) (x : M i), σ i ≠ i → T (Pi.single i x) i = 0)
    (hT_diag : ∀ (i : ι) (hi : σ i = i) (x : M i), T (Pi.single i x) i = T_diag i hi x) :
    LinearMap.trace Λ (∀ i, M i) T =
      ∑ i : {i : ι // σ i = i}, LinearMap.trace Λ (M i.1) (T_diag i.1 i.2) := by
  classical
  let b : ∀ i : ι, Module.Basis (Module.Free.ChooseBasisIndex Λ (M i)) Λ (M i) :=
    fun i => Module.Free.chooseBasis Λ (M i)
  let B := Pi.basis b
  rw [LinearMap.trace_eq_matrix_trace Λ B T, Matrix.trace]
  simp_rw [Matrix.diag_apply]
  rw [Fintype.sum_sigma]
  have hinner : ∀ i : ι,
      (∑ k : Module.Free.ChooseBasisIndex Λ (M i),
        (LinearMap.toMatrix B B T) ⟨i, k⟩ ⟨i, k⟩) =
      if hi : σ i = i then LinearMap.trace Λ (M i) (T_diag i hi) else 0 := by
    intro i
    by_cases hi : σ i = i
    · rw [dite_eq_left hi, LinearMap.trace_eq_matrix_trace Λ (b i) (T_diag i hi), Matrix.trace]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
        Pi.basis_apply, Pi.basis_repr, hT_diag i hi (b i k)]
    · rw [dite_eq_right hi]
      apply Finset.sum_eq_zero
      intro k _
      rw [LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr, hT_off i (b i k) hi,
        map_zero, Finsupp.zero_apply]
  simp_rw [hinner]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : ι => σ i = i)
    (fun i => if hi : σ i = i then LinearMap.trace Λ (M i) (T_diag i hi) else 0)]
  have hzero : ∑ i : {i : ι // ¬ σ i = i},
      (if hi : σ i.1 = i.1 then LinearMap.trace Λ (M i.1) (T_diag i.1 hi) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => dite_eq_right i.2
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun i _ => dite_eq_left i.2

end BlockPermutationTrace

end SimplyBranched.Conductors.DDMM
