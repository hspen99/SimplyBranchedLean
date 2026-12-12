/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.WildConductor.LocalIntegers
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Polynomial.Subring
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Trace.Quotient

/-!
# Tame Different Exponent and Discriminant Tower Identity

Proves `differentIdeal 𝒪_M 𝒪_L = 𝓂_L ^ (e - 1)` for tamely ramified extensions of local fields
and the discriminant tower identity
`v_K(Δ_{L/K}) - [L:K] + f_{L/K} = [L:M] * (v_K(Δ_{M/K}) - [M:K] + f_{M/K})`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.WildConductor

open CategoryTheory AlgebraicGeometry Limits Opposite
open scoped TensorProduct IntermediateField NNReal Polynomial nonZeroDivisors

universe u

/-! ## Section 3: Tame different exponent and discriminant tower identity -/

section TameDifferent

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

lemma exists_maximalIdeal_pow_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n = I := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
  refine ⟨n, ?_⟩
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, hn]

lemma maximalIdeal_pow_injective {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {a b : ℕ}
    (h : IsLocalRing.maximalIdeal R ^ a = IsLocalRing.maximalIdeal R ^ b) :
    a = b := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_pow] at h
  have hle : ∀ {m n : ℕ}, Ideal.span {ϖ ^ m} = Ideal.span {ϖ ^ n} → m ≤ n → m = n := by
    intro m n hmn hmle
    by_contra hne
    have hlt : m < n := lt_of_le_of_ne hmle hne
    have hmem : ϖ ^ m ∈ Ideal.span {ϖ ^ n} := hmn ▸ Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    have hmul : ϖ ^ m * 1 = ϖ ^ m * (ϖ ^ (n - m) * c) := by
      calc ϖ ^ m * 1 = ϖ ^ m := mul_one _
        _ = ϖ ^ n * c := hc
        _ = ϖ ^ (m + (n - m)) * c := by rw [Nat.add_sub_cancel' hlt.le]
        _ = ϖ ^ m * (ϖ ^ (n - m) * c) := by rw [pow_add, mul_assoc]
    have h1 := mul_left_cancel₀ (pow_ne_zero m hϖ.ne_zero) hmul
    have hpos : 1 ≤ n - m := Nat.sub_pos_of_lt hlt
    rw [← Nat.sub_add_cancel hpos, pow_succ'] at h1
    exact hϖ.not_isUnit (isUnit_of_dvd_one ⟨ϖ ^ (n - m - 1) * c, by rw [mul_assoc] at h1; exact h1⟩)
  rcases le_total a b with hab | hba
  · exact hle h hab
  · exact (hle h.symm hba).symm

lemma maximalIdeal_pow_le_pow_iff {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {a b : ℕ} :
    IsLocalRing.maximalIdeal R ^ a ≤ IsLocalRing.maximalIdeal R ^ b ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hlt
    have hab : a < b := lt_of_not_ge hlt
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hmem : ϖ ^ a ∈ Ideal.span {ϖ ^ b} := by
      rw [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
      exact h (by
        rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
        exact Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    have hmul : ϖ ^ a * 1 = ϖ ^ a * (ϖ ^ (b - a) * c) := by
      calc ϖ ^ a * 1 = ϖ ^ a := mul_one _
        _ = ϖ ^ b * c := hc
        _ = ϖ ^ (a + (b - a)) * c := by rw [Nat.add_sub_cancel' hab.le]
        _ = ϖ ^ a * (ϖ ^ (b - a) * c) := by rw [pow_add, mul_assoc]
    have h1 := mul_left_cancel₀ (pow_ne_zero a hϖ.ne_zero) hmul
    have hpos : 1 ≤ b - a := Nat.sub_pos_of_lt hab
    rw [← Nat.sub_add_cancel hpos, pow_succ'] at h1
    exact hϖ.not_isUnit (isUnit_of_dvd_one ⟨ϖ ^ (b - a - 1) * c, by rw [mul_assoc] at h1; exact h1⟩)
  · exact fun h => Ideal.pow_le_pow_right h

lemma maximalIdeal_pow_ne_bot {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (n : ℕ) :
    IsLocalRing.maximalIdeal R ^ n ≠ ⊥ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  intro hbot
  have hmem : ϖ ^ n ∈ (⊥ : Ideal R) := hbot ▸ Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.mem_bot] at hmem
  exact pow_ne_zero n hϖ.ne_zero hmem

/-- The normalized valuation `n : ℕ` such that `I = maximalIdeal R ^ n` in a DVR `R`. -/
def idealValDVR (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (I : Ideal R) (hI : I ≠ ⊥) : ℕ :=
  Classical.choose (exists_maximalIdeal_pow_eq hI)

lemma maximalIdeal_pow_idealValDVR {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (I : Ideal R) (hI : I ≠ ⊥) :
    IsLocalRing.maximalIdeal R ^ idealValDVR R I hI = I :=
  Classical.choose_spec (exists_maximalIdeal_pow_eq hI)

lemma idealValDVR_maximalIdeal_pow {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (n : ℕ) :
    idealValDVR R (IsLocalRing.maximalIdeal R ^ n) (maximalIdeal_pow_ne_bot n) = n :=
  maximalIdeal_pow_injective (maximalIdeal_pow_idealValDVR _ _)

lemma idealValDVR_eq_of_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (h : I = J) :
    idealValDVR R I hI = idealValDVR R J hJ :=
  maximalIdeal_pow_injective <| by
    rw [maximalIdeal_pow_idealValDVR, maximalIdeal_pow_idealValDVR, h]

lemma algebraMap_injective_of_tower (A M B L : Type*) [CommRing A] [CommRing B]
    [Field M] [Field L] [Algebra A B] [Algebra A M] [Algebra B L] [Algebra A L] [Algebra M L]
    [IsScalarTower A B L] [IsScalarTower A M L]
    [IsFractionRing A M] [IsFractionRing B L] :
    Function.Injective (algebraMap A B) := by
  have hcomp : (algebraMap B L).comp (algebraMap A B) = (algebraMap M L).comp (algebraMap A M) := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply A B L, ← IsScalarTower.algebraMap_apply A M L]
  have hinj : Function.Injective ((algebraMap M L).comp (algebraMap A M)) :=
    (algebraMap M L).injective.comp (IsFractionRing.injective A M)
  have hinj' : Function.Injective ((algebraMap B L).comp (algebraMap A B)) :=
    hcomp ▸ hinj
  intro x y hxy
  exact hinj' (by simp [hxy])

lemma isSeparable_fractionRing_of_tower (A M B L : Type*)
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Field M] [Field L] [Algebra A B] [Algebra A M] [Algebra B L] [Algebra A L] [Algebra M L]
    [hTowerABL : IsScalarTower A B L] [hTowerAML : IsScalarTower A M L] [FaithfulSMul A B]
    [hFracAM : IsFractionRing A M] [hFracBL : IsFractionRing B L] [Algebra.IsSeparable M L] :
    Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
  let e₁ : M ≃+* FractionRing A := (FractionRing.algEquiv A M).symm.toRingEquiv
  let e₂ : L ≃+* FractionRing B := (FractionRing.algEquiv B L).symm.toRingEquiv
  have H : RingHom.comp (algebraMap (FractionRing A) (FractionRing B)) (↑e₁ : M →+* FractionRing A) =
      RingHom.comp (↑e₂ : L →+* FractionRing B) (algebraMap M L) := by
    apply IsLocalization.ringHom_ext A⁰
    ext x
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
      e₁, e₂, AlgEquiv.coe_toRingEquiv]
    change algebraMap (FractionRing A) (FractionRing B)
        ((FractionRing.algEquiv A M).symm (algebraMap A M x)) =
      (FractionRing.algEquiv B L).symm (algebraMap M L (algebraMap A M x))
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing B),
      ← IsScalarTower.algebraMap_apply A M L, IsScalarTower.algebraMap_apply A B L,
      AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply A B (FractionRing B)]
  exact Algebra.IsSeparable.of_equiv_equiv e₁ e₂ H

lemma ramificationIdx_mul_inertiaDeg_eq_finrank (A M B L : Type*)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field M] [Field L] [Algebra A B] [Algebra A M] [Algebra B L] [Algebra A L] [Algebra M L]
    [hTowerABL : IsScalarTower A B L] [hTowerAML : IsScalarTower A M L]
    [hFracAM : IsFractionRing A M] [hFracBL : IsFractionRing B L] [IsIntegralClosure B A L]
    [Module.Finite A B] [Module.Flat A B] [FiniteDimensional M L]
    [IsLocalHom (algebraMap A B)] :
    Ideal.ramificationIdx (IsLocalRing.maximalIdeal B) A *
      Ideal.inertiaDeg (IsLocalRing.maximalIdeal B) A = Module.finrank M L := by
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr (algebraMap_injective_of_tower A M B L)
  obtain ⟨ϖA, hϖA⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hp0 : IsLocalRing.maximalIdeal A ≠ ⊥ := by
    intro hbot
    rw [hϖA.maximalIdeal_eq, Ideal.span_singleton_eq_bot] at hbot
    exact hϖA.ne_zero hbot
  have hp_over : (IsLocalRing.maximalIdeal A).primesOver B = {IsLocalRing.maximalIdeal B} :=
    IsLocalRing.primesOver_eq B hp0
  have hmem : IsLocalRing.maximalIdeal B ∈ (IsLocalRing.maximalIdeal A).primesOver B := by
    rw [hp_over]
    rfl
  have huniv : (Finset.univ : Finset ((IsLocalRing.maximalIdeal A).primesOver B)) =
      {⟨IsLocalRing.maximalIdeal B, hmem⟩} := by
    ext ⟨q, hq⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    have hq' := hq
    rw [hp_over, Set.mem_singleton_iff] at hq'
    exact hq'
  have hsum := Ideal.sum_ramification_inertia_eq_finrank
    (R := A) (S := B) (IsLocalRing.maximalIdeal A)
  rw [huniv, Finset.sum_singleton] at hsum
  rw [hsum, IsFractionRing.finrank_eq A M B L]

lemma ideal_map_maximalIdeal_eq_pow_ramificationIdx (A M B L : Type*)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field M] [Field L] [Algebra A B] [Algebra A M] [Algebra B L] [Algebra A L] [Algebra M L]
    [hTowerABL : IsScalarTower A B L] [hTowerAML : IsScalarTower A M L]
    [hFracAM : IsFractionRing A M] [hFracBL : IsFractionRing B L] [IsIntegralClosure B A L]
    [Module.Finite A B] [Module.Flat A B] [FiniteDimensional M L] [Algebra.IsSeparable M L]
    [IsLocalHom (algebraMap A B)] :
    Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A) =
      IsLocalRing.maximalIdeal B ^ Ideal.ramificationIdx (IsLocalRing.maximalIdeal B) A := by
  have hinj : Function.Injective (algebraMap A B) := algebraMap_injective_of_tower A M B L
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have : Algebra.IsSeparable (FractionRing A) (FractionRing B) :=
    isSeparable_fractionRing_of_tower A M B L
  have hne : Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A) ≠ ⊥ := by
    obtain ⟨ϖA, hϖA⟩ := IsDiscreteValuationRing.exists_irreducible A
    intro hbot
    have hmem : algebraMap A B ϖA ∈ (⊥ : Ideal B) := by
      rw [← hbot]
      refine Ideal.mem_map_of_mem _ ?_
      rw [hϖA.maximalIdeal_eq]
      exact Ideal.subset_span (Set.mem_singleton ϖA)
    rw [Ideal.mem_bot] at hmem
    exact hϖA.ne_zero (hinj (by simpa using hmem))
  obtain ⟨k, hk⟩ := exists_maximalIdeal_pow_eq hne
  have hnorm1 : Ideal.relNorm A (Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)) =
      IsLocalRing.maximalIdeal A ^ Module.finrank M L := by
    rw [Ideal.relNorm_algebraMap B (IsLocalRing.maximalIdeal A), IsFractionRing.finrank_eq A M B L]
  have hnorm2 : Ideal.relNorm A (IsLocalRing.maximalIdeal B ^ k) =
      IsLocalRing.maximalIdeal A ^
        (Ideal.inertiaDeg (IsLocalRing.maximalIdeal B) A * k) := by
    rw [map_pow, Ideal.relNorm_eq_pow_of_isMaximal (IsLocalRing.maximalIdeal B)
      (IsLocalRing.maximalIdeal A), ← pow_mul, mul_comm]
  have hpow_eq : IsLocalRing.maximalIdeal A ^
      (Ideal.inertiaDeg (IsLocalRing.maximalIdeal B) A * k) =
      IsLocalRing.maximalIdeal A ^ Module.finrank M L := by
    rw [← hnorm2, hk, hnorm1]
  have hdeg_eq : Ideal.inertiaDeg (IsLocalRing.maximalIdeal B) A * k = Module.finrank M L :=
    maximalIdeal_pow_injective hpow_eq
  have hmul := ramificationIdx_mul_inertiaDeg_eq_finrank A M B L
  have hpos : 0 < Module.finrank M L := Module.finrank_pos
  have hf_ne0 : Ideal.inertiaDeg (IsLocalRing.maximalIdeal B) A ≠ 0 := by
    intro hf0
    rw [hf0, mul_zero] at hmul
    omega
  have hk_eq : k = Ideal.ramificationIdx (IsLocalRing.maximalIdeal B) A := by
    have hmul' : Ideal.inertiaDeg (IsLocalRing.maximalIdeal B) A * k =
        Ideal.inertiaDeg (IsLocalRing.maximalIdeal B) A *
        Ideal.ramificationIdx (IsLocalRing.maximalIdeal B) A := by
      rw [hdeg_eq, ← hmul, mul_comm]
    exact mul_left_cancel₀ hf_ne0 hmul'
  rw [← hk, hk_eq]

lemma ramificationIdx_pos_of_dvr (A M B L : Type*)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field M] [Field L] [Algebra A B] [Algebra A M] [Algebra B L] [Algebra A L] [Algebra M L]
    [hTowerABL : IsScalarTower A B L] [hTowerAML : IsScalarTower A M L]
    [hFracAM : IsFractionRing A M] [hFracBL : IsFractionRing B L] [IsIntegralClosure B A L]
    [Module.Finite A B] [Module.Flat A B] [FiniteDimensional M L]
    [IsLocalHom (algebraMap A B)] :
    0 < Ideal.ramificationIdx (IsLocalRing.maximalIdeal B) A := by
  have hmul := ramificationIdx_mul_inertiaDeg_eq_finrank A M B L
  have hpos : 0 < Module.finrank M L := Module.finrank_pos
  rw [← hmul] at hpos
  exact Nat.pos_of_mul_pos_right hpos

lemma invariantSubmoduleTrace {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (W : Submodule k V) (f : V →ₗ[k] V)
    (hf : ∀ x ∈ W, f x ∈ W) :
    LinearMap.trace k V f =
      LinearMap.trace k W (f.restrict hf) +
        LinearMap.trace k (V ⧸ W) (W.mapQ W f hf) := by
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let eProd : (W × W') ≃ₗ[k] V := Submodule.prodEquivOfIsCompl W W' hcompl
  let eQuot : (V ⧸ W) ≃ₗ[k] W' := W.quotientEquivOfIsCompl W' hcompl
  let g : (W × W') →ₗ[k] (W × W') := eProd.symm.toLinearMap ∘ₗ f ∘ₗ eProd.toLinearMap
  have htr_eq : LinearMap.trace k V f = LinearMap.trace k (W × W') g := by
    have hconj := LinearMap.trace_conj' f eProd.symm
    simpa [g, LinearEquiv.conj_apply, LinearMap.comp_assoc] using hconj.symm
  let bW := Module.Free.chooseBasis k W
  let bW' := Module.Free.chooseBasis k W'
  let b := bW.prod bW'
  let fQ' : W' →ₗ[k] W' := eQuot.toLinearMap ∘ₗ W.mapQ W f hf ∘ₗ eQuot.symm.toLinearMap
  have htrQ : LinearMap.trace k (V ⧸ W) (W.mapQ W f hf) = LinearMap.trace k W' fQ' := by
    have hconj := LinearMap.trace_conj' (W.mapQ W f hf) eQuot
    simpa [fQ', LinearEquiv.conj_apply, LinearMap.comp_assoc] using hconj.symm
  rw [htr_eq, htrQ, LinearMap.trace_eq_matrix_trace k b g,
    LinearMap.trace_eq_matrix_trace k bW (f.restrict hf),
    LinearMap.trace_eq_matrix_trace k bW' fQ']
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i₁ _ => ?_
    have hb_inl : b (Sum.inl i₁) = (bW i₁, 0) := by
      simp [b, Module.Basis.prod_apply]
    have he_inl : eProd (bW i₁, 0) = (bW i₁ : V) := by
      simp [eProd, Submodule.coe_prodEquivOfIsCompl']
    have hf_inl : f (bW i₁ : V) = ((f.restrict hf (bW i₁) : W) : V) := rfl
    have hsymm : eProd.symm ((f.restrict hf (bW i₁) : W) : V) =
        (f.restrict hf (bW i₁), 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left W W' hcompl _
    change b.repr (eProd.symm (f (eProd (b (Sum.inl i₁))))) (Sum.inl i₁) = _
    rw [hb_inl, he_inl, hf_inl, hsymm, Module.Basis.prod_repr_inl]
  · refine Finset.sum_congr rfl fun i₂ _ => ?_
    have hb_inr : b (Sum.inr i₂) = (0, bW' i₂) := by
      simp [b, Module.Basis.prod_apply]
    have he_inr : eProd (0, bW' i₂) = (bW' i₂ : V) := by
      simp [eProd, Submodule.coe_prodEquivOfIsCompl']
    let p := eProd.symm (f (bW' i₂ : V))
    have hp_eq : f (bW' i₂ : V) = (p.1 : V) + (p.2 : V) := by
      have h := (eProd.apply_symm_apply (f (bW' i₂ : V))).symm
      simpa [p, eProd, Submodule.coe_prodEquivOfIsCompl'] using h
    have hmkQ : W.mkQ (f (bW' i₂ : V)) = W.mkQ (p.2 : V) := by
      rw [hp_eq, map_add]
      have h0 : W.mkQ (p.1 : V) = 0 := (Submodule.mkQ_apply W (p.1 : V)).trans
        ((Submodule.Quotient.mk_eq_zero W).mpr p.1.2)
      rw [h0, zero_add]
    have hp2 : p.2 = fQ' (bW' i₂) := by
      have hL : eQuot (W.mkQ (p.2 : V)) = p.2 :=
        Submodule.quotientEquivOfIsCompl_apply_mk_right hcompl p.2
      have hR : eQuot.symm (bW' i₂) = W.mkQ (bW' i₂ : V) :=
        eQuot.symm_apply_eq.mpr
          (Submodule.quotientEquivOfIsCompl_apply_mk_right hcompl (bW' i₂)).symm
      calc p.2 = eQuot (W.mkQ (p.2 : V)) := hL.symm
        _ = eQuot (W.mkQ (f (bW' i₂ : V))) := by rw [← hmkQ]
        _ = eQuot (W.mapQ W f hf (W.mkQ (bW' i₂ : V))) := rfl
        _ = fQ' (bW' i₂) := by
          simp [fQ', hR]
    change b.repr (eProd.symm (f (eProd (b (Sum.inr i₂))))) (Sum.inr i₂) = _
    rw [hb_inr, he_inr]
    change b.repr p (Sum.inr i₂) = _
    rw [Module.Basis.prod_repr_inr, hp2]

/-- Type wrapper for `B ⧸ Ideal.map (algebraMap A B) (maximalIdeal A)` carrying a canonical
`ResidueField A`-algebra structure. -/
def QuotientOverMaximal (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A]
    [Algebra A B] : Type _ :=
  B ⧸ Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)

namespace QuotientOverMaximal

instance instCommRing (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A] [Algebra A B] :
    CommRing (QuotientOverMaximal A B) :=
  inferInstanceAs (CommRing (B ⧸ Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)))

instance instAlgebraBase (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A] [Algebra A B] :
    Algebra A (QuotientOverMaximal A B) :=
  inferInstanceAs (Algebra A (B ⧸ Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)))

instance instAlgebraResidueField (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A]
    [Algebra A B] :
    Algebra (IsLocalRing.ResidueField A) (QuotientOverMaximal A B) :=
  Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map

instance instIsScalarTower (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A]
    [Algebra A B] :
    IsScalarTower A (IsLocalRing.ResidueField A) (QuotientOverMaximal A B) := by
  refine .of_algebraMap_eq fun a => ?_
  rfl

instance instModuleFinite (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A]
    [Algebra A B] [Module.Finite A B] :
    Module.Finite (IsLocalRing.ResidueField A) (QuotientOverMaximal A B) := by
  have hfinA : Module.Finite A (QuotientOverMaximal A B) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ A (Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A))).toLinearMap
      Ideal.Quotient.mk_surjective
  exact Module.Finite.of_restrictScalars_finite A (IsLocalRing.ResidueField A)
    (QuotientOverMaximal A B)

end QuotientOverMaximal

set_option backward.isDefEq.respectTransparency false in
lemma algebraTrace_quotient_eq_intTrace (A M B L : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B]
    [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B]
    [Module.Finite A B] [Field M] [Field L]
    [Algebra A M] [Algebra B L] [Algebra A L] [Algebra M L] [IsScalarTower A B L] [IsScalarTower A M L]
    [IsFractionRing A M] [IsFractionRing B L] [IsIntegralClosure B A L] [FiniteDimensional M L]
    [Algebra.IsSeparable M L] (b : B) :
    IsLocalRing.residue A (Algebra.intTrace A B b) =
      Algebra.trace (IsLocalRing.ResidueField A) (QuotientOverMaximal A B)
        (Ideal.Quotient.mk (Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)) b) := by
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (Algebra.intTrace A B b) =
    Algebra.trace (A ⧸ IsLocalRing.maximalIdeal A)
      (B ⧸ Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A))
      (Ideal.Quotient.mk (Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)) b)
  exact (Algebra.trace_quotient_eq_of_isDedekindDomain (R := A) (S := B)
    (p := IsLocalRing.maximalIdeal A) b).symm

set_option backward.isDefEq.respectTransparency false in
lemma algebraTrace_quotient_maximalIdeal_pow (A M B L : Type*)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field M] [Field L] [Algebra A B] [Algebra A M] [Algebra B L] [Algebra A L] [Algebra M L]
    [IsScalarTower A B L] [IsScalarTower A M L]
    [IsFractionRing A M] [IsFractionRing B L] [IsIntegralClosure B A L]
    [Module.Finite A B] [Module.Flat A B] [FiniteDimensional M L] [Algebra.IsSeparable M L]
    [IsLocalHom (algebraMap A B)] (b : B) :
    Algebra.trace (IsLocalRing.ResidueField A) (QuotientOverMaximal A B)
        (Ideal.Quotient.mk (Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)) b) =
      (Ideal.ramificationIdx (IsLocalRing.maximalIdeal B) A : IsLocalRing.ResidueField A) *
      Algebra.trace (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)
        (IsLocalRing.residue B b) := by
  let kA := IsLocalRing.ResidueField A
  let kB := IsLocalRing.ResidueField B
  let mA := IsLocalRing.maximalIdeal A
  let mB := IsLocalRing.maximalIdeal B
  let e := Ideal.ramificationIdx mB A
  let I := Ideal.map (algebraMap A B) mA
  let Q := QuotientOverMaximal A B
  let mkQ : B →+* Q := Ideal.Quotient.mk I
  have hI_eq : I = mB ^ e := ideal_map_maximalIdeal_eq_pow_ramificationIdx A M B L
  obtain ⟨ϖB, hϖB⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hmB_span : mB = Ideal.span {ϖB} := hϖB.maximalIdeal_eq
  let S : ℕ → Submodule kA Q := fun j =>
    Submodule.restrictScalars kA ((mB ^ j).map mkQ)
  have hS_inv : ∀ j, ∀ x ∈ S j, Algebra.lmul kA Q (mkQ b) x ∈ S j := by
    intro j x hx
    change mkQ b * x ∈ (mB ^ j).map mkQ
    exact Ideal.mul_mem_left _ (mkQ b) hx
  let stepMap : ∀ j, S j →ₗ[kA] S j := fun j =>
    (Algebra.lmul kA Q (mkQ b)).restrict (hS_inv j)
  have hS_antitone : ∀ j, S (j + 1) ≤ S j := by
    intro j x hx
    exact Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ j)) hx
  have hSe : S e = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    change x ∈ (mB ^ e).map mkQ at hx
    rw [← hI_eq] at hx
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective mkQ Ideal.Quotient.mk_surjective).mp hx
    change Ideal.Quotient.mk I y = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have hS0 : S 0 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    change x ∈ (mB ^ 0).map mkQ
    rw [pow_zero]
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.mem_map_of_mem mkQ (by simp)
  have hdown : ∀ d : ℕ, d ≤ e →
      LinearMap.trace kA (S (e - d)) (stepMap (e - d)) =
        (d : kA) * Algebra.trace kA kB (IsLocalRing.residue B b) := by
    intro d hd
    induction d with
    | zero =>
      rw [Nat.sub_zero, Nat.cast_zero, zero_mul]
      have h0 : stepMap e = 0 := by
        ext ⟨x, hx⟩
        rw [hSe, Submodule.mem_bot] at hx
        simp [stepMap, hx]
      rw [h0, map_zero]
    | succ d ih =>
      let k := e - (d + 1)
      have hk_lt : k < e := Nat.sub_lt_self (Nat.succ_pos d) hd
      have hk_succ : k + 1 = e - d := by omega
      have ih' := ih (Nat.le_of_succ_le hd)
      rw [← hk_succ] at ih'
      let W : Submodule kA (S k) := (S (k + 1)).comap (S k).subtype
      have hW_inv : ∀ x ∈ W, stepMap k x ∈ W := by
        intro x hx
        exact hS_inv (k + 1) (x : Q) hx
      have htr_split := invariantSubmoduleTrace W (stepMap k) hW_inv
      have htr_W : LinearMap.trace kA W ((stepMap k).restrict hW_inv) =
          LinearMap.trace kA (S (k + 1)) (stepMap (k + 1)) := by
        let eW : W ≃ₗ[kA] S (k + 1) := Submodule.comapSubtypeEquivOfLe (hS_antitone k)
        have hconj : eW.conj ((stepMap k).restrict hW_inv) = stepMap (k + 1) := by
          ext ⟨x, hx⟩
          rfl
        rw [← hconj]
        exact (LinearMap.trace_conj' (R := kA) (M := ↥W) (N := ↥(S (k + 1)))
          ((stepMap k).restrict hW_inv) eW).symm
      have hquot_tr : LinearMap.trace kA (S k ⧸ W) (W.mapQ W (stepMap k) hW_inv) =
          Algebra.trace kA kB (IsLocalRing.residue B b) := by
        have hpow_mem : ∀ c : B, ϖB ^ k * c ∈ mB ^ k := fun c => by
          rw [hmB_span, Ideal.span_singleton_pow]
          exact Ideal.mem_span_singleton.mpr ⟨c, rfl⟩
        let ψ0 : B →+ S k :=
          { toFun := fun c => ⟨mkQ (ϖB ^ k * c),
              Ideal.mem_map_of_mem mkQ (hpow_mem c)⟩
            map_zero' := by ext; simp
            map_add' := fun c₁ c₂ => by ext; simp [mul_add, map_add] }
        let ψ1 : B →+ (S k ⧸ W) := W.mkQ.toAddMonoidHom.comp ψ0
        have hker : ∀ c ∈ mB, ψ1 c = 0 := by
          intro c hc
          change W.mkQ (ψ0 c) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          change mkQ (ϖB ^ k * c) ∈ (mB ^ (k + 1)).map mkQ
          refine Ideal.mem_map_of_mem mkQ ?_
          rw [pow_succ']
          have hϖk : ϖB ^ k ∈ mB ^ k := by
            rw [hmB_span, Ideal.span_singleton_pow]
            exact Ideal.subset_span (Set.mem_singleton _)
          exact mul_comm (ϖB ^ k) c ▸ Ideal.mul_mem_mul hc hϖk
        let ψ2 : kB →+ (S k ⧸ W) := QuotientAddGroup.lift mB.toAddSubgroup ψ1 hker
        let ψLin : kB →ₗ[kA] (S k ⧸ W) :=
          { toFun := ψ2
            map_add' := ψ2.map_add
            map_smul' := fun r x => by
              obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
              obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective x
              change ψ2 (IsLocalRing.residue A a • IsLocalRing.residue B c) =
                IsLocalRing.residue A a • ψ2 (IsLocalRing.residue B c)
              have hsmul_kB : IsLocalRing.residue A a • IsLocalRing.residue B c =
                  IsLocalRing.residue B (algebraMap A B a * c) := by
                rw [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_residue,
                  ← map_mul]
              rw [hsmul_kB]
              change W.mkQ (ψ0 (algebraMap A B a * c)) =
                IsLocalRing.residue A a • W.mkQ (ψ0 c)
              rw [← map_smul]
              congr 1
              ext1
              change mkQ (ϖB ^ k * (algebraMap A B a * c)) =
                IsLocalRing.residue A a • mkQ (ϖB ^ k * c)
              rw [Algebra.smul_def]
              have halg : algebraMap kA Q (IsLocalRing.residue A a) = mkQ (algebraMap A B a) :=
                rfl
              rw [halg, ← map_mul]
              congr 1
              ring }
        have hbij : Function.Bijective ψLin := by
          constructor
          · intro x₁ x₂ hx
            rw [← sub_eq_zero, ← map_sub] at hx
            obtain ⟨c, hc⟩ := IsLocalRing.residue_surjective (x₁ - x₂)
            rw [← hc] at hx
            change W.mkQ (ψ0 c) = 0 at hx
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
            change mkQ (ϖB ^ k * c) ∈ (mB ^ (k + 1)).map mkQ at hx
            obtain ⟨y, hy, hy_eq⟩ :=
              (Ideal.mem_map_iff_of_surjective mkQ Ideal.Quotient.mk_surjective).mp hx
            have hdiff : ϖB ^ k * c - y ∈ I := by
              rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
              exact hy_eq.symm
            have hI_le : I ≤ mB ^ (k + 1) := by
              rw [hI_eq]
              exact Ideal.pow_le_pow_right (Nat.succ_le_of_lt hk_lt)
            have hmem_succ : ϖB ^ k * c ∈ mB ^ (k + 1) := by
              have h1 := add_mem (hI_le hdiff) hy
              simpa using h1
            rw [hmB_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem_succ
            obtain ⟨q, hq⟩ := hmem_succ
            have hc_mul : ϖB ^ k * c = ϖB ^ k * (ϖB * q) := by
              calc ϖB ^ k * c = ϖB ^ (k + 1) * q := hq
                _ = ϖB ^ k * (ϖB * q) := by rw [pow_succ, mul_assoc]
            have hc_eq : c = ϖB * q := mul_left_cancel₀ (pow_ne_zero k hϖB.ne_zero) hc_mul
            have hc_mem : c ∈ mB := by
              rw [hmB_span, Ideal.mem_span_singleton]
              exact ⟨q, hc_eq⟩
            have hzero : IsLocalRing.residue B c = 0 :=
              (IsLocalRing.residue_eq_zero_iff _).mpr hc_mem
            rw [hzero] at hc
            exact sub_eq_zero.mp hc.symm
          · intro q
            obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective W q
            change x ∈ (mB ^ k).map mkQ at hx
            obtain ⟨y, hy, rfl⟩ :=
              (Ideal.mem_map_iff_of_surjective mkQ Ideal.Quotient.mk_surjective).mp hx
            rw [hmB_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hy
            obtain ⟨c, rfl⟩ := hy
            refine ⟨IsLocalRing.residue B c, ?_⟩
            rfl
        let eRes : kB ≃ₗ[kA] (S k ⧸ W) := LinearEquiv.ofBijective ψLin hbij
        have hconj : eRes.conj (Algebra.lmul kA kB (IsLocalRing.residue B b)) =
            W.mapQ W (stepMap k) hW_inv := by
          apply LinearMap.ext
          intro x
          obtain ⟨x', rfl⟩ := eRes.surjective x
          simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            eRes.symm_apply_apply]
          obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective x'
          change eRes (IsLocalRing.residue B b * IsLocalRing.residue B c) =
            W.mapQ W (stepMap k) hW_inv (W.mkQ (ψ0 c))
          rw [← map_mul]
          change W.mkQ (ψ0 (b * c)) = W.mapQ W (stepMap k) hW_inv (W.mkQ (ψ0 c))
          change W.mkQ (ψ0 (b * c)) = W.mkQ (stepMap k (ψ0 c))
          congr 1
          ext1
          change mkQ (ϖB ^ k * (b * c)) = mkQ b * mkQ (ϖB ^ k * c)
          rw [← map_mul]
          congr 1
          ring
        rw [← hconj]
        exact LinearMap.trace_conj' (Algebra.lmul kA kB (IsLocalRing.residue B b)) eRes
      rw [htr_split, htr_W, ih', hquot_tr]
      push_cast
      ring
  have h0 := hdown e le_rfl
  rw [Nat.sub_self] at h0
  let eTop : S 0 ≃ₗ[kA] Q := (LinearEquiv.ofEq _ _ hS0).trans Submodule.topEquiv
  have hconj : eTop.conj (stepMap 0) = Algebra.lmul kA Q (mkQ b) := by
    apply LinearMap.ext
    intro x
    obtain ⟨x', rfl⟩ := eTop.surjective x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      eTop.symm_apply_apply]
    rfl
  change Algebra.trace kA Q (mkQ b) =
    (e : kA) * Algebra.trace kA kB (IsLocalRing.residue B b)
  rw [Algebra.trace_apply]
  change LinearMap.trace kA Q (Algebra.lmul kA Q (mkQ b)) =
    (e : kA) * Algebra.trace kA kB (IsLocalRing.residue B b)
  rw [← hconj, LinearMap.trace_conj' (R := kA) (M := ↥(S 0)) (N := Q) (stepMap 0) eTop, h0]

/-- Helper: in any finite extension of local fields `L/M`, if `¬ p ∣ e(L/M)`, then
the different ideal equals `𝓂_L ^ (e(L/M) - 1)`. -/
lemma tame_differentIdeal_eq (p : ℕ) [Fact p.Prime] (A M B L : Type*)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field M] [Field L] [Algebra A B] [Algebra A M] [Algebra B L] [Algebra A L] [Algebra M L]
    [hTowerABL : IsScalarTower A B L] [hTowerAML : IsScalarTower A M L]
    [hFracAM : IsFractionRing A M] [hFracBL : IsFractionRing B L] [IsIntegralClosure B A L]
    [Module.Finite A B] [Module.Flat A B] [FiniteDimensional M L] [Algebra.IsSeparable M L]
    [IsLocalHom (algebraMap A B)]
    [CharP (IsLocalRing.ResidueField A) p]
    [Finite (IsLocalRing.ResidueField A)]
    [Algebra.IsSeparable (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)]
    (htame : ¬ p ∣ Ideal.ramificationIdx (IsLocalRing.maximalIdeal B) A) :
    differentIdeal A B =
      IsLocalRing.maximalIdeal B ^ (Ideal.ramificationIdx (IsLocalRing.maximalIdeal B) A - 1) := by
  let mA := IsLocalRing.maximalIdeal A
  let mB := IsLocalRing.maximalIdeal B
  let e := Ideal.ramificationIdx mB A
  have he_pos : 0 < e := ramificationIdx_pos_of_dvr A M B L
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr (algebraMap_injective_of_tower A M B L)
  have : Algebra.IsSeparable (FractionRing A) (FractionRing B) :=
    isSeparable_fractionRing_of_tower A M B L
  have hne : differentIdeal A B ≠ ⊥ := differentIdeal_ne_bot
  let d := idealValDVR B (differentIdeal A B) hne
  have hd : mB ^ d = differentIdeal A B := maximalIdeal_pow_idealValDVR _ hne
  obtain ⟨ϖA, hϖA⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨ϖB, hϖB⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hmA_span : mA = Ideal.span {ϖA} := hϖA.maximalIdeal_eq
  have hmB_span : mB = Ideal.span {ϖB} := hϖB.maximalIdeal_eq
  have hI_eq : Ideal.map (algebraMap A B) mA = mB ^ e :=
    ideal_map_maximalIdeal_eq_pow_ramificationIdx A M B L
  have hϖA_B_mem : algebraMap A B ϖA ∈ mB ^ e := by
    rw [← hI_eq]
    exact Ideal.mem_map_of_mem _ (hmA_span ▸ Ideal.subset_span (Set.mem_singleton ϖA))
  rw [hmB_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hϖA_B_mem
  obtain ⟨u0, hu0⟩ := hϖA_B_mem
  have hϖB_pow_mem : ϖB ^ e ∈ Ideal.span {algebraMap A B ϖA} := by
    have : Ideal.map (algebraMap A B) mA = Ideal.span {algebraMap A B ϖA} := by
      rw [hmA_span, Ideal.map_span, Set.image_singleton]
    rw [← this, hI_eq, hmB_span, Ideal.span_singleton_pow]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨v0, hv0⟩ := Ideal.mem_span_singleton.mp hϖB_pow_mem
  have hu_unit : IsUnit u0 := by
    rw [isUnit_iff_exists_inv]
    refine ⟨v0, ?_⟩
    have hmul : ϖB ^ e * 1 = ϖB ^ e * (u0 * v0) := by
      calc ϖB ^ e * 1 = ϖB ^ e := mul_one _
        _ = algebraMap A B ϖA * v0 := hv0
        _ = (ϖB ^ e * u0) * v0 := by rw [hu0]
        _ = ϖB ^ e * (u0 * v0) := by ring
    exact (mul_left_cancel₀ (pow_ne_zero e hϖB.ne_zero) hmul).symm
  obtain ⟨u, hu⟩ := hu_unit
  have hϖA_eq : algebraMap A B ϖA = (u : B) * ϖB ^ e := by
    rw [hu, hu0, mul_comm]
  have hϖA_L_ne0 : algebraMap A L ϖA ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A M L]
    exact (map_ne_zero (algebraMap M L)).mpr
      (by simpa using (IsFractionRing.injective A M).ne hϖA.ne_zero)
  have hle_diff : differentIdeal A B ≤ mB ^ (e - 1) := by
    rcases Nat.lt_or_ge e 2 with _ | _
    · have : e = 1 := by omega
      rw [this, Nat.sub_self, pow_zero, Ideal.one_eq_top]
      exact le_top
    · rw [differentialIdeal_le_iff (K := M) (L := L) (maximalIdeal_pow_ne_bot (R := B) (e - 1)),
        Submodule.map_le_iff_le_comap]
      intro x hx
      rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coe,
        FractionalIdeal.mem_inv_iff
          (FractionalIdeal.coeIdeal_ne_zero.mpr (maximalIdeal_pow_ne_bot (R := B) (e - 1)))] at hx
      rw [Submodule.mem_comap, LinearMap.coe_restrictScalars,
        ← FractionalIdeal.coe_one (S := nonZeroDivisors A),
        FractionalIdeal.mem_coe, FractionalIdeal.mem_one_iff]
      have hx1 : x * algebraMap B L (ϖB ^ (e - 1)) ∈
          (1 : FractionalIdeal (nonZeroDivisors B) L) := by
        apply hx
        rw [FractionalIdeal.mem_coeIdeal]
        refine ⟨ϖB ^ (e - 1), ?_, rfl⟩
        change ϖB ^ (e - 1) ∈ mB ^ (e - 1)
        rw [hmB_span, Ideal.span_singleton_pow]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [FractionalIdeal.mem_one_iff] at hx1
      obtain ⟨b, hb⟩ := hx1
      have hprod : algebraMap M L (algebraMap A M ϖA) * x =
          algebraMap B L (ϖB * ((u : B) * b)) := by
        have h1 : algebraMap M L (algebraMap A M ϖA) = algebraMap B L (algebraMap A B ϖA) := by
          rw [← IsScalarTower.algebraMap_apply A M L, IsScalarTower.algebraMap_apply A B L]
        rw [h1, hϖA_eq]
        calc algebraMap B L ((u : B) * ϖB ^ e) * x
            = algebraMap B L ((u : B) * (ϖB ^ (e - 1) * ϖB)) * x := by
              congr 2
              rw [← pow_succ, Nat.sub_add_cancel he_pos]
          _ = (x * algebraMap B L (ϖB ^ (e - 1))) * algebraMap B L (ϖB * (u : B)) := by
              simp only [map_mul]; ring
          _ = algebraMap B L b * algebraMap B L (ϖB * (u : B)) := by rw [← hb]
          _ = algebraMap B L (ϖB * ((u : B) * b)) := by
              rw [← map_mul]; congr 1; ring
      let w : B := ϖB * ((u : B) * b)
      let q : QuotientOverMaximal A B := Ideal.Quotient.mk (Ideal.map (algebraMap A B) mA) w
      have hnil : IsNilpotent q := by
        refine ⟨e, ?_⟩
        have h0 : (Ideal.Quotient.mk (Ideal.map (algebraMap A B) mA) w) ^ e = 0 := by
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, hI_eq]
          change (ϖB * ((u : B) * b)) ^ e ∈ mB ^ e
          rw [mul_pow]
          exact Ideal.mul_mem_right _ _ (by
            rw [hmB_span, Ideal.span_singleton_pow]
            exact Ideal.subset_span (Set.mem_singleton _))
        exact h0
      have htr0 : Algebra.trace (IsLocalRing.ResidueField A) (QuotientOverMaximal A B) q = 0 :=
        (Algebra.isNilpotent_trace_of_isNilpotent
          (R := IsLocalRing.ResidueField A) (S := QuotientOverMaximal A B) hnil).eq_zero
      have hres0 : IsLocalRing.residue A (Algebra.intTrace A B w) = 0 := by
        rw [algebraTrace_quotient_eq_intTrace A M B L w]
        exact htr0
      have hint_mem : Algebra.intTrace A B w ∈ mA :=
        (IsLocalRing.residue_eq_zero_iff _).mp hres0
      rw [hmA_span, Ideal.mem_span_singleton] at hint_mem
      obtain ⟨a, ha⟩ := hint_mem
      have htr_eq : Algebra.trace M L x = algebraMap A M a := by
        have hM_eq : algebraMap A M ϖA * Algebra.trace M L x = algebraMap A M (ϖA * a) := by
          rw [← smul_eq_mul, ← LinearMap.map_smul, Algebra.smul_def, hprod,
            ← Algebra.algebraMap_intTrace (A := A) (B := B) (K := M) (L := L) w, ha]
        have hϖA_M_ne0 : algebraMap A M ϖA ≠ 0 := by
          simpa using (IsFractionRing.injective A M).ne hϖA.ne_zero
        rw [map_mul] at hM_eq
        exact mul_left_cancel₀ hϖA_M_ne0 hM_eq
      exact ⟨a, htr_eq.symm⟩
  have hnot_le : ¬ differentIdeal A B ≤ mB ^ e := by
    intro hle
    rw [differentialIdeal_le_iff (K := M) (L := L) (maximalIdeal_pow_ne_bot (R := B) e),
      Submodule.map_le_iff_le_comap] at hle
    let x : L := (algebraMap A L ϖA)⁻¹
    have hx_mem : x ∈
        ((mB ^ e : Ideal B) : FractionalIdeal (nonZeroDivisors B) L)⁻¹ := by
      rw [FractionalIdeal.mem_inv_iff
        (FractionalIdeal.coeIdeal_ne_zero.mpr (maximalIdeal_pow_ne_bot (R := B) e))]
      intro y hy
      rw [FractionalIdeal.mem_coeIdeal] at hy
      obtain ⟨y', hy', rfl⟩ := hy
      change y' ∈ mB ^ e at hy'
      rw [hmB_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hy'
      obtain ⟨c, rfl⟩ := hy'
      rw [FractionalIdeal.mem_one_iff]
      refine ⟨((u⁻¹ : Bˣ) : B) * c, ?_⟩
      have h1 : algebraMap A L ϖA = algebraMap B L ((u : B) * ϖB ^ e) := by
        rw [IsScalarTower.algebraMap_apply A B L, hϖA_eq]
      apply mul_left_cancel₀ hϖA_L_ne0
      symm
      calc algebraMap A L ϖA * (x * algebraMap B L (ϖB ^ e * c))
          = (algebraMap A L ϖA * x) * algebraMap B L (ϖB ^ e * c) := by ring
        _ = algebraMap B L (ϖB ^ e * c) := by
            rw [mul_inv_cancel₀ hϖA_L_ne0, one_mul]
        _ = algebraMap B L (((u : B) * ϖB ^ e) * (((u⁻¹ : Bˣ) : B) * c)) := by
            congr 1
            have hu_inv : (u : B) * ((u⁻¹ : Bˣ) : B) = 1 := by exact_mod_cast u.mul_inv
            calc ϖB ^ e * c = ((u : B) * ((u⁻¹ : Bˣ) : B)) * (ϖB ^ e * c) := by
                  rw [hu_inv, one_mul]
              _ = ((u : B) * ϖB ^ e) * (((u⁻¹ : Bˣ) : B) * c) := by ring
        _ = algebraMap A L ϖA * algebraMap B L (((u⁻¹ : Bˣ) : B) * c) := by
            rw [map_mul, ← h1]
    have htr_all : ∀ b : B, Algebra.intTrace A B b ∈ mA := by
      intro b
      let F : FractionalIdeal (nonZeroDivisors B) L := (mB ^ e : Ideal B)
      have hxb_mem : x * algebraMap B L b ∈
          ((F⁻¹ : FractionalIdeal (nonZeroDivisors B) L) : Submodule B L).restrictScalars A := by
        rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coe, mul_comm, ← Algebra.smul_def]
        exact Submodule.smul_mem ((F⁻¹ : FractionalIdeal (nonZeroDivisors B) L) : Submodule B L) b
          hx_mem
      have hmem : Algebra.trace M L (x * algebraMap B L b) ∈
          (1 : FractionalIdeal (nonZeroDivisors A) M) := by
        have hmem' := hle hxb_mem
        rw [Submodule.mem_comap, LinearMap.coe_restrictScalars,
          ← FractionalIdeal.coe_one (S := nonZeroDivisors A), FractionalIdeal.mem_coe] at hmem'
        exact hmem'
      rw [FractionalIdeal.mem_one_iff] at hmem
      obtain ⟨a, ha⟩ := hmem
      have hmul_tr : algebraMap A M (Algebra.intTrace A B b) = algebraMap A M (ϖA * a) := by
        calc algebraMap A M (Algebra.intTrace A B b)
            = Algebra.trace M L (algebraMap B L b) :=
              Algebra.algebraMap_intTrace (A := A) (B := B) (K := M) (L := L) b
          _ = Algebra.trace M L (algebraMap A M ϖA • (x * algebraMap B L b)) := by
              congr 1
              rw [Algebra.smul_def]
              have hA_eq : algebraMap M L (algebraMap A M ϖA) = algebraMap A L ϖA :=
                (IsScalarTower.algebraMap_apply A M L ϖA).symm
              rw [hA_eq, ← mul_assoc, mul_inv_cancel₀ hϖA_L_ne0, one_mul]
          _ = algebraMap A M ϖA * Algebra.trace M L (x * algebraMap B L b) := by
              rw [LinearMap.map_smul, smul_eq_mul]
          _ = algebraMap A M ϖA * algebraMap A M a := by rw [← ha]
          _ = algebraMap A M (ϖA * a) := by rw [map_mul]
      have heq : Algebra.intTrace A B b = ϖA * a := IsFractionRing.injective A M hmul_tr
      rw [hmA_span, Ideal.mem_span_singleton]
      exact ⟨a, heq⟩
    have hres_all : ∀ b : B,
        (e : IsLocalRing.ResidueField A) *
          Algebra.trace (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)
            (IsLocalRing.residue B b) = 0 := by
      intro b
      have h0 : IsLocalRing.residue A (Algebra.intTrace A B b) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr (htr_all b)
      rw [algebraTrace_quotient_eq_intTrace A M B L b,
        algebraTrace_quotient_maximalIdeal_pow A M B L b] at h0
      exact h0
    have he_ne0 : (e : IsLocalRing.ResidueField A) ≠ 0 := by
      intro h0
      exact htame ((CharP.cast_eq_zero_iff (IsLocalRing.ResidueField A) p e).mp h0)
    have htr_nz : Algebra.trace (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) ≠ 0 :=
      Algebra.trace_ne_zero (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)
    have hex : ∃ c : IsLocalRing.ResidueField B,
        Algebra.trace (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) c ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply htr_nz
      ext c
      exact hnone c
    obtain ⟨c, hc⟩ := hex
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective c
    exact hc ((mul_eq_zero.mp (hres_all b)).resolve_left he_ne0)
  have h_le1 : e - 1 ≤ d := maximalIdeal_pow_le_pow_iff.mp (hd.symm ▸ hle_diff)
  have h_lt : d < e := by
    by_contra hge
    exact hnot_le (hd ▸ maximalIdeal_pow_le_pow_iff.mpr (Nat.le_of_not_lt hge))
  have hde : d = e - 1 := by omega
  rw [← hd, hde]

end TameDifferent

section DiscriminantTower

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

/-- Type wrapper around `normRingOfIntegers M` parameterized by `(p : ℕ)` and base field
`K / ℚ_[p]` so that all DVR, Dedekind, integral closure, and residue field instances
synthesize automatically without `letI` or `haveI`. -/
def LocalValRing (p : ℕ) [Fact p.Prime] (K M : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField M] [IsUltrametricDist M]
    [NormedAlgebra K M] [FiniteDimensional K M] : Type _ :=
  normRingOfIntegers M

namespace LocalValRing

section SingleRingInstances

variable (p : ℕ) [Fact p.Prime] (K M : Type*)
variable [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable [NontriviallyNormedField M] [IsUltrametricDist M]
  [NormedAlgebra K M] [FiniteDimensional K M]

instance instCommRing : CommRing (LocalValRing p K M) :=
  inferInstanceAs (CommRing (normRingOfIntegers M))

instance instIsDomain : IsDomain (LocalValRing p K M) :=
  inferInstanceAs (IsDomain (normRingOfIntegers M))

instance instIsLocalRing : IsLocalRing (LocalValRing p K M) :=
  inferInstanceAs (IsLocalRing (normRingOfIntegers M))

instance instIsDiscreteValuationRing : IsDiscreteValuationRing (LocalValRing p K M) := by
  have hCompK : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  have hDVR_K : IsDiscreteValuationRing (normRingOfIntegers K) :=
    (localFieldData_of_padicExt p K).1
  have hCharK : CharZero K :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  exact @normRingOfIntegers_isDiscreteValuationRing K M _ _ hCompK hCharK _ _ _ _ hDVR_K

lemma instIsDedekindDomain : IsDedekindDomain (LocalValRing p K M) :=
  inferInstance

@[instance 2000]
instance instAlgebraField : Algebra (LocalValRing p K M) M :=
  inferInstanceAs (Algebra (normRingOfIntegers M) M)

instance instFaithfulSMulField : FaithfulSMul (LocalValRing p K M) M :=
  inferInstanceAs (FaithfulSMul (normRingOfIntegers M) M)

@[instance 2000]
instance instIsFractionRing : IsFractionRing (LocalValRing p K M) M :=
  inferInstanceAs (IsFractionRing (normRingOfIntegers M) M)

@[instance 2100]
instance instIsFractionRingSemifield :
    @IsFractionRing (LocalValRing p K M)
      (@CommRing.toCommSemiring _ (inferInstance : CommRing (LocalValRing p K M)))
      M
      (@Semifield.toCommSemiring M (@Field.toSemifield M (@NormedField.toField M inferInstance)))
      (inferInstance : Algebra (LocalValRing p K M) M) :=
  instIsFractionRing p K M

@[instance 2200]
instance instIsFractionRingField :
    @IsFractionRing (LocalValRing p K M)
      (@CommRing.toCommSemiring _ (inferInstance : CommRing (LocalValRing p K M)))
      M
      (@CommRing.toCommSemiring M (@Field.toCommRing M (@NormedField.toField M inferInstance)))
      (inferInstance : Algebra (LocalValRing p K M) M) :=
  instIsFractionRing p K M

instance instCharPResidue : CharP (IsLocalRing.ResidueField (LocalValRing p K M)) p := by
  have hCharK : CharP (IsLocalRing.ResidueField (normRingOfIntegers K)) p :=
    (localFieldData_of_padicExt p K).2.2.2.2
  exact @normRingOfIntegers_charP_residueField K M _ _ _ _ _ p hCharK

instance instFiniteResidue : Finite (IsLocalRing.ResidueField (LocalValRing p K M)) := by
  have hProperK : ProperSpace K := (localFieldData_of_padicExt p K).2.2.1
  exact @normRingOfIntegers_finite_residueField K M _ _ hProperK _ _ _ _

instance instPerfectFieldResidue : PerfectField (IsLocalRing.ResidueField (LocalValRing p K M)) :=
  PerfectField.ofFinite

end SingleRingInstances

section TowerInstances

variable (p : ℕ) [Fact p.Prime] (K M L : Type*)
variable [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable [NontriviallyNormedField M] [IsUltrametricDist M]
  [NormedAlgebra K M] [FiniteDimensional K M]
variable [NontriviallyNormedField L] [IsUltrametricDist L]
  [NormedAlgebra K L] [FiniteDimensional K L] [NormedAlgebra M L]
  [FiniteDimensional M L] [IsScalarTower K M L]

instance instAlgebraBase : Algebra (LocalValRing p K M) (LocalValRing p K L) :=
  inferInstanceAs (Algebra (normRingOfIntegers M) (normRingOfIntegers L))

instance instIsLocalHom : IsLocalHom (algebraMap (LocalValRing p K M) (LocalValRing p K L)) :=
  inferInstanceAs (IsLocalHom (algebraMap (normRingOfIntegers M) (normRingOfIntegers L)))

@[instance 50]
instance instAlgebraMiddleToTopField : Algebra (LocalValRing p K M) L :=
  inferInstanceAs (Algebra (normRingOfIntegers M) L)

instance instIsScalarTowerField : IsScalarTower (LocalValRing p K M) (LocalValRing p K L) L :=
  inferInstanceAs (IsScalarTower (normRingOfIntegers M) (normRingOfIntegers L) L)

instance instIsScalarTowerBaseField : IsScalarTower (LocalValRing p K M) M L :=
  inferInstanceAs (IsScalarTower (normRingOfIntegers M) M L)

instance instIsIntegralClosure : IsIntegralClosure (LocalValRing p K L) (LocalValRing p K M) L := by
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  have hCompM : CompleteSpace M := FiniteDimensional.complete K M
  exact @normRingOfIntegers_isIntegralClosure M L _ _ hCompM _ _ _ _

instance instModuleFinite : Module.Finite (LocalValRing p K M) (LocalValRing p K L) := by
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  have hCompM : CompleteSpace M := FiniteDimensional.complete K M
  have hCharM : CharZero M :=
    charZero_of_injective_ringHom (f := (algebraMap K M).comp (algebraMap ℚ_[p] K))
      ((algebraMap K M).injective.comp (algebraMap ℚ_[p] K).injective)
  exact @normRingOfIntegers_module_finite M L _ _ hCompM hCharM _ _ _ _
    (instIsDedekindDomain p K M)

instance instIsTorsionFree : Module.IsTorsionFree (LocalValRing p K M) (LocalValRing p K L) :=
  inferInstanceAs (Module.IsTorsionFree (normRingOfIntegers M) (normRingOfIntegers L))

instance instFaithfulSMul : FaithfulSMul (LocalValRing p K M) (LocalValRing p K L) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ hxy =>
    Subtype.ext ((algebraMap M L).injective (congrArg Subtype.val hxy))

instance instIsSeparableFractionRing :
    Algebra.IsSeparable (FractionRing (LocalValRing p K M))
      (FractionRing (LocalValRing p K L)) := by
  have : CharZero M :=
    charZero_of_injective_ringHom (f := (algebraMap K M).comp (algebraMap ℚ_[p] K))
      ((algebraMap K M).injective.comp (algebraMap ℚ_[p] K).injective)
  have : Algebra.IsSeparable M L := inferInstance
  exact isSeparable_fractionRing_of_tower (LocalValRing p K M) M (LocalValRing p K L) L
    (hTowerABL := LocalValRing.instIsScalarTowerField p K M L)
    (hTowerAML := LocalValRing.instIsScalarTowerBaseField p K M L)
    (hFracAM := LocalValRing.instIsFractionRing p K M)
    (hFracBL := LocalValRing.instIsFractionRing p K L)

instance instIsSeparableResidue :
    Algebra.IsSeparable (IsLocalRing.ResidueField (LocalValRing p K M))
      (IsLocalRing.ResidueField (LocalValRing p K L)) :=
  inferInstance

instance instIsScalarTowerThree {B : Type*} [NontriviallyNormedField B]
    [IsUltrametricDist B] [NormedAlgebra K B] [FiniteDimensional K B]
    [NormedAlgebra B M] [FiniteDimensional B M] [NormedAlgebra B L] [FiniteDimensional B L]
    [IsScalarTower K B M] [IsScalarTower K B L] [IsScalarTower B M L] :
    IsScalarTower (LocalValRing p K B) (LocalValRing p K M) (LocalValRing p K L) :=
  inferInstanceAs (IsScalarTower (normRingOfIntegers B) (normRingOfIntegers M)
    (normRingOfIntegers L))

end TowerInstances

/-- Equivalence between `LocalValRing p K M` and `normRingOfIntegers M`. -/
def toNormRing (p : ℕ) [Fact p.Prime] (K M : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField M] [IsUltrametricDist M]
    [NormedAlgebra K M] [FiniteDimensional K M] :
    LocalValRing p K M ≃+* normRingOfIntegers M :=
  RingEquiv.refl _

/-- Underlying field element of `x : LocalValRing p K M`. -/
abbrev val {p : ℕ} [Fact p.Prime] {K M : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField M] [IsUltrametricDist M]
    [NormedAlgebra K M] [FiniteDimensional K M] (x : LocalValRing p K M) : M :=
  (toNormRing p K M x).1

end LocalValRing

section TermDefs

variable (p : ℕ) [Fact p.Prime] (K M : Type*)
variable [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable [NontriviallyNormedField M] [IsUltrametricDist M]
  [NormedAlgebra K M] [FiniteDimensional K M]

/-- Normalized exponent of the different ideal `𝒟_{M/K} = 𝓂_M ^ d`. -/
def differentExponent : ℕ :=
  idealValDVR (LocalValRing p K M) (differentIdeal (LocalValRing p K K) (LocalValRing p K M))
    (differentIdeal_ne_bot)

lemma maximalIdeal_pow_differentExponent :
    IsLocalRing.maximalIdeal (LocalValRing p K M) ^ differentExponent p K M =
      differentIdeal (LocalValRing p K K) (LocalValRing p K M) :=
  maximalIdeal_pow_idealValDVR _ _

/-- Normalized valuation `v_K(Δ_{M/K})` of the discriminant ideal `N_{M/K}(𝒟_{M/K})`. -/
def discriminantValuation : ℕ :=
  Ideal.inertiaDeg (IsLocalRing.maximalIdeal (LocalValRing p K M)) (LocalValRing p K K) *
    differentExponent p K M

lemma discriminantIdeal_eq_pow :
    Ideal.relNorm (LocalValRing p K K) (differentIdeal (LocalValRing p K K) (LocalValRing p K M)) =
      IsLocalRing.maximalIdeal (LocalValRing p K K) ^ discriminantValuation p K M := by
  rw [← maximalIdeal_pow_differentExponent p K M, map_pow,
    Ideal.relNorm_eq_pow_of_isMaximal (IsLocalRing.maximalIdeal (LocalValRing p K M))
      (IsLocalRing.maximalIdeal (LocalValRing p K K)),
    ← pow_mul, discriminantValuation, mul_comm]

lemma discriminantValuation_eq_idealValDVR :
    discriminantValuation p K M =
      idealValDVR (LocalValRing p K K)
        (Ideal.relNorm (LocalValRing p K K)
          (differentIdeal (LocalValRing p K K) (LocalValRing p K M)))
        (by
          rw [discriminantIdeal_eq_pow p K M]
          exact maximalIdeal_pow_ne_bot _) := by
  symm
  exact (idealValDVR_eq_of_eq _ (maximalIdeal_pow_ne_bot _)
    (discriminantIdeal_eq_pow p K M)).trans (idealValDVR_maximalIdeal_pow _)

/-- The wild local weight `v_K(Δ_{M/K}) - [M : K] + f_{M/K}` (Spencer §1.2). -/
def localWildTerm : ℤ :=
  (discriminantValuation p K M : ℤ) - (Module.finrank K M : ℤ) +
    (Ideal.inertiaDeg (IsLocalRing.maximalIdeal (LocalValRing p K M)) (LocalValRing p K K) : ℤ)

private lemma differentialIdeal_le_iff_explicit
    {A K B L : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Algebra A K] [CommRing B] [IsDedekindDomain B] [Field L]
    [Algebra A B] [Algebra B L] [Algebra A L] [Algebra K L]
    [hTowerAKL : IsScalarTower A K L] [hTowerABL : IsScalarTower A B L]
    [IsIntegralClosure B A L] [Module.IsTorsionFree A B]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (hAK : IsFractionRing A K) (hBL : IsFractionRing B L)
    {I : Ideal B} (hI : I ≠ ⊥) :
    differentIdeal A B ≤ I ↔ (((I⁻¹ : FractionalIdeal B⁰ L) : Submodule B L).restrictScalars A).map
      ((Algebra.trace K L).restrictScalars A) ≤ 1 := by
  let _ := hAK
  let _ := hBL
  exact differentialIdeal_le_iff (A := A) (K := K) (B := B) (L := L) hI

private lemma mem_coeIdeal_inv_of_forall {B L : Type*} [CommRing B] [IsDomain B]
    [Field L] [Algebra B L] [hBL : IsFractionRing B L]
    {I : Ideal B} (hI : I ≠ ⊥) {x : L}
    (hx : ∀ w : B, w ∈ I → x * algebraMap B L w ∈ (1 : FractionalIdeal B⁰ L)) :
    x ∈ ((I : FractionalIdeal B⁰ L)⁻¹ : FractionalIdeal B⁰ L) := by
  rw [FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr hI)]
  intro w hw
  rw [FractionalIdeal.mem_coeIdeal] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  exact hx w' hw'

private lemma mul_coeIdeal_mem_one_of_mem_inv {B L : Type*} [CommRing B] [IsDomain B]
    [Field L] [Algebra B L] [hBL : IsFractionRing B L]
    {I : Ideal B} (hI : I ≠ ⊥) {x : L}
    (hx : x ∈ ((I : FractionalIdeal B⁰ L)⁻¹ : FractionalIdeal B⁰ L))
    {w : B} (hw : w ∈ I) :
    x * algebraMap B L w ∈ (1 : FractionalIdeal B⁰ L) := by
  rw [FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr hI)] at hx
  exact hx (algebraMap B L w) (FractionalIdeal.mem_coeIdeal_of_mem B⁰ hw)

private lemma differentIdeal_le_map_of_algEquiv (p : ℕ) [Fact p.Prime] (K : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {M₁ M₂ : Type*} [NontriviallyNormedField M₁] [IsUltrametricDist M₁]
    [NormedAlgebra K M₁] [FiniteDimensional K M₁]
    [NontriviallyNormedField M₂] [IsUltrametricDist M₂]
    [NormedAlgebra K M₂] [FiniteDimensional K M₂]
    (e : M₁ ≃ₐ[K] M₂)
    (eO : LocalValRing p K M₁ ≃ₐ[LocalValRing p K K] LocalValRing p K M₂)
    (heO : ∀ x : LocalValRing p K M₁,
      algebraMap (LocalValRing p K M₂) M₂ (eO x) = e (algebraMap (LocalValRing p K M₁) M₁ x)) :
    differentIdeal (LocalValRing p K K) (LocalValRing p K M₂) ≤
      (differentIdeal (LocalValRing p K K) (LocalValRing p K M₁)).map eO.toRingHom := by
  have hCharK : CharZero K :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : Algebra.IsSeparable K M₁ := inferInstance
  have : Algebra.IsSeparable K M₂ := inferInstance
  let J := (differentIdeal (LocalValRing p K K) (LocalValRing p K M₁)).map eO.toRingHom
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    apply differentIdeal_ne_bot (A := LocalValRing p K K) (B := LocalValRing p K M₁)
    rw [eq_bot_iff]
    intro x hx
    have hmem : eO x ∈ (⊥ : Ideal (LocalValRing p K M₂)) := hbot ▸ Ideal.mem_map_of_mem _ hx
    rw [Ideal.mem_bot] at hmem
    exact eO.injective (hmem.trans (map_zero eO).symm)
  rw [differentialIdeal_le_iff_explicit
    (hTowerAKL := LocalValRing.instIsScalarTowerBaseField p K K M₂)
    (hTowerABL := LocalValRing.instIsScalarTowerField p K K M₂)
    (LocalValRing.instIsFractionRing p K K) (LocalValRing.instIsFractionRing p K M₂) hJ_ne,
    Submodule.map_le_iff_le_comap]
  intro y hy
  rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coe] at hy
  rw [Submodule.mem_comap, LinearMap.coe_restrictScalars,
    ← FractionalIdeal.coe_one (S := nonZeroDivisors (LocalValRing p K K)),
    FractionalIdeal.mem_coe]
  have hy' := mem_coeIdeal_inv_of_forall (hBL := LocalValRing.instIsFractionRing p K M₁)
    (differentIdeal_ne_bot (A := LocalValRing p K K) (B := LocalValRing p K M₁))
    (x := e.symm y) fun w' hw' => by
    have hmemJ : eO w' ∈ J := Ideal.mem_map_of_mem _ hw'
    have hyw := mul_coeIdeal_mem_one_of_mem_inv (hBL := LocalValRing.instIsFractionRing p K M₂)
      hJ_ne hy hmemJ
    rw [FractionalIdeal.mem_one_iff] at hyw ⊢
    obtain ⟨c, hc⟩ := hyw
    refine ⟨eO.symm c, ?_⟩
    apply e.injective
    rw [map_mul]
    have hew : e (algebraMap (LocalValRing p K M₁) M₁ w') =
        algebraMap (LocalValRing p K M₂) M₂ (eO w') := (heO w').symm
    have hec : e (algebraMap (LocalValRing p K M₁) M₁ (eO.symm c)) =
        algebraMap (LocalValRing p K M₂) M₂ c := by
      rw [← heO (eO.symm c), eO.apply_symm_apply]
    rw [e.apply_symm_apply]
    exact hec.trans (hc.trans (congrArg (y * ·) hew.symm))
  have hdual1 := (differentialIdeal_le_iff_explicit
    (hTowerAKL := LocalValRing.instIsScalarTowerBaseField p K K M₁)
    (hTowerABL := LocalValRing.instIsScalarTowerField p K K M₁)
    (LocalValRing.instIsFractionRing p K K) (LocalValRing.instIsFractionRing p K M₁)
    (differentIdeal_ne_bot (A := LocalValRing p K K) (B := LocalValRing p K M₁))).mp le_rfl
  rw [Submodule.map_le_iff_le_comap] at hdual1
  have hmem1 := hdual1 (by
    rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coe]
    exact hy')
  rw [Submodule.mem_comap, LinearMap.coe_restrictScalars,
    ← FractionalIdeal.coe_one (S := nonZeroDivisors (LocalValRing p K K)),
    FractionalIdeal.mem_coe] at hmem1
  have htr_eq : Algebra.trace K M₂ y = Algebra.trace K M₁ (e.symm y) := by
    have h := Algebra.trace_eq_of_algEquiv e (e.symm y)
    rwa [e.apply_symm_apply] at h
  rw [htr_eq]
  exact hmem1

lemma localWildTerm_congr {M₁ M₂ : Type*} [NontriviallyNormedField M₁]
    [IsUltrametricDist M₁] [NormedAlgebra K M₁] [FiniteDimensional K M₁]
    [NontriviallyNormedField M₂] [IsUltrametricDist M₂]
    [NormedAlgebra K M₂] [FiniteDimensional K M₂] (e : M₁ ≃ₐ[K] M₂) :
    localWildTerm p K M₁ = localWildTerm p K M₂ := by
  have hCompK : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  have hnorm : ∀ x : M₁, ‖e x‖ = ‖x‖ := fun x => by
    have h1 : ‖e x‖ = spectralNorm K M₂ (e x) :=
      @NormedAlgebra.norm_eq_spectralNorm K _ _ M₂ _ _ _ hCompK (e x)
    have h2 : ‖x‖ = spectralNorm K M₁ x :=
      @NormedAlgebra.norm_eq_spectralNorm K _ _ M₁ _ _ _ hCompK x
    rw [h1, h2]
    dsimp [spectralNorm]
    rw [minpoly.algEquiv_eq]
  let eO : LocalValRing p K M₁ ≃ₐ[LocalValRing p K K] LocalValRing p K M₂ :=
    { toFun := fun x => (LocalValRing.toNormRing p K M₂).symm
        ⟨e (LocalValRing.val x), mem_normRingOfIntegers_iff.mpr <| by
          rw [hnorm]; exact mem_normRingOfIntegers_iff.mp (LocalValRing.toNormRing p K M₁ x).2⟩
      invFun := fun y => (LocalValRing.toNormRing p K M₁).symm
        ⟨e.symm (LocalValRing.val y), mem_normRingOfIntegers_iff.mpr <| by
          have hsymm : ‖e.symm (LocalValRing.val y)‖ = ‖LocalValRing.val y‖ := by
            simpa [e.apply_symm_apply] using (hnorm (e.symm (LocalValRing.val y))).symm
          rw [hsymm]; exact mem_normRingOfIntegers_iff.mp (LocalValRing.toNormRing p K M₂ y).2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply _)
      map_mul' := fun x y => Subtype.ext (map_mul e _ _)
      map_add' := fun x y => Subtype.ext (map_add e _ _)
      commutes' := fun a => Subtype.ext (e.commutes _) }
  have hfin : Module.finrank K M₁ = Module.finrank K M₂ := e.toLinearEquiv.finrank_eq
  have hmax : (IsLocalRing.maximalIdeal (LocalValRing p K M₁)).map eO.toRingHom =
      IsLocalRing.maximalIdeal (LocalValRing p K M₂) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap]
      erw [mem_maximalIdeal_normRingOfIntegers_iff]
      change ‖e (LocalValRing.val x)‖ < 1
      rw [hnorm]
      erw [← mem_maximalIdeal_normRingOfIntegers_iff]
      exact hx
    · intro y hy
      rw [← eO.apply_symm_apply y]
      refine Ideal.mem_map_of_mem eO.toRingHom ?_
      erw [mem_maximalIdeal_normRingOfIntegers_iff]
      change ‖e.symm (LocalValRing.val y)‖ < 1
      have hsymm : ‖e.symm (LocalValRing.val y)‖ = ‖LocalValRing.val y‖ := by
        simpa [e.apply_symm_apply] using (hnorm (e.symm (LocalValRing.val y))).symm
      rw [hsymm]
      erw [← mem_maximalIdeal_normRingOfIntegers_iff]
      exact hy
  have hf_eq : Ideal.inertiaDeg (IsLocalRing.maximalIdeal (LocalValRing p K M₁))
        (LocalValRing p K K) =
      Ideal.inertiaDeg (IsLocalRing.maximalIdeal (LocalValRing p K M₂))
        (LocalValRing p K K) := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal (LocalValRing p K K))
        (IsLocalRing.maximalIdeal (LocalValRing p K M₁)),
      Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal (LocalValRing p K K))
        (IsLocalRing.maximalIdeal (LocalValRing p K M₂))]
    exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _)
      (Ideal.quotientEquiv _ _ eO.toRingEquiv hmax.symm) <| by
      apply RingHom.ext
      intro r
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      change Ideal.Quotient.mk _ (algebraMap (LocalValRing p K K) (LocalValRing p K M₂) a) =
        Ideal.Quotient.mk _ (eO (algebraMap (LocalValRing p K K) (LocalValRing p K M₁) a))
      rw [eO.commutes]
  have hdiff_map : (differentIdeal (LocalValRing p K K) (LocalValRing p K M₁)).map eO.toRingHom =
      differentIdeal (LocalValRing p K K) (LocalValRing p K M₂) := by
    have hle1 : differentIdeal (LocalValRing p K K) (LocalValRing p K M₂) ≤
        (differentIdeal (LocalValRing p K K) (LocalValRing p K M₁)).map eO.toRingHom :=
      differentIdeal_le_map_of_algEquiv p K e eO (fun _ => rfl)
    have hle2 : (differentIdeal (LocalValRing p K K) (LocalValRing p K M₁)).map eO.toRingHom ≤
        differentIdeal (LocalValRing p K K) (LocalValRing p K M₂) := by
      rw [Ideal.map_le_iff_le_comap]
      have hle_sym : differentIdeal (LocalValRing p K K) (LocalValRing p K M₁) ≤
          (differentIdeal (LocalValRing p K K) (LocalValRing p K M₂)).map eO.symm.toRingHom :=
        differentIdeal_le_map_of_algEquiv p K e.symm eO.symm (fun _ => rfl)
      intro x hx
      rw [Ideal.mem_comap]
      have hmem := hle_sym hx
      obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ eO.symm.surjective).mp hmem
      have : eO x = y := by rw [← hyx, eO.apply_symm_apply]
      change eO x ∈ differentIdeal (LocalValRing p K K) (LocalValRing p K M₂)
      rwa [this]
    exact le_antisymm hle2 hle1
  have hd_eq : differentExponent p K M₁ = differentExponent p K M₂ := by
    have hpow1 : (IsLocalRing.maximalIdeal (LocalValRing p K M₁) ^ differentExponent p K M₁).map
        eO.toRingHom = IsLocalRing.maximalIdeal (LocalValRing p K M₂) ^ differentExponent p K M₁ := by
      rw [Ideal.map_pow, hmax]
    rw [maximalIdeal_pow_differentExponent, hdiff_map,
      ← maximalIdeal_pow_differentExponent p K M₂] at hpow1
    exact (maximalIdeal_pow_injective hpow1).symm
  simp only [localWildTerm, discriminantValuation, hd_eq, hf_eq, hfin]

/-- Spencer [18, Lemma 1.11] tower formula: if `L/M` is tamely ramified (`¬ p ∣ e(L/M)`), then
`v_K(Δ_{L/K}) - [L:K] + f_{L/K} = [L:M] * (v_K(Δ_{M/K}) - [M:K] + f_{M/K})`. -/
lemma localWildTerm_tower_of_tame (L : Type*) [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra K L] [FiniteDimensional K L]
    [NormedAlgebra M L] [FiniteDimensional M L]
    [IsScalarTower K M L]
    (htame : ¬ p ∣ Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K L))
      (LocalValRing p K M)) :
    localWildTerm p K L = (Module.finrank M L : ℤ) * localWildTerm p K M := by
  have hCharM : CharZero M :=
    charZero_of_injective_ringHom (f := (algebraMap K M).comp (algebraMap ℚ_[p] K))
      ((algebraMap K M).injective.comp (algebraMap ℚ_[p] K).injective)
  have : Algebra.IsSeparable M L := inferInstance
  let 𝒪K := LocalValRing p K K
  let 𝒪M := LocalValRing p K M
  let 𝒪L := LocalValRing p K L
  let mK := IsLocalRing.maximalIdeal 𝒪K
  let mM := IsLocalRing.maximalIdeal 𝒪M
  let mL := IsLocalRing.maximalIdeal 𝒪L
  let e₁ := Ideal.ramificationIdx mL 𝒪M
  let f₀ := Ideal.inertiaDeg mM 𝒪K
  let f₁ := Ideal.inertiaDeg mL 𝒪M
  let fL := Ideal.inertiaDeg mL 𝒪K
  let d₀ := differentExponent p K M
  have he₁_pos : 0 < e₁ := ramificationIdx_pos_of_dvr 𝒪M M 𝒪L L
    (hTowerABL := LocalValRing.instIsScalarTowerField p K M L)
    (hTowerAML := LocalValRing.instIsScalarTowerBaseField p K M L)
    (hFracAM := LocalValRing.instIsFractionRing p K M)
    (hFracBL := LocalValRing.instIsFractionRing p K L)
  have htame_diff : differentIdeal 𝒪M 𝒪L = mL ^ (e₁ - 1) :=
    tame_differentIdeal_eq p 𝒪M M 𝒪L L htame
      (hTowerABL := LocalValRing.instIsScalarTowerField p K M L)
      (hTowerAML := LocalValRing.instIsScalarTowerBaseField p K M L)
      (hFracAM := LocalValRing.instIsFractionRing p K M)
      (hFracBL := LocalValRing.instIsFractionRing p K L)
  have hdiff_tower : differentIdeal 𝒪K 𝒪L =
      Ideal.map (algebraMap 𝒪M 𝒪L) (differentIdeal 𝒪K 𝒪M) * differentIdeal 𝒪M 𝒪L := by
    rw [mul_comm]
    exact differentIdeal_eq_differentIdeal_mul_differentIdeal (A := 𝒪K) (B := 𝒪M) 𝒪L
  have hmap_mM : Ideal.map (algebraMap 𝒪M 𝒪L) mM = mL ^ e₁ :=
    ideal_map_maximalIdeal_eq_pow_ramificationIdx 𝒪M M 𝒪L L
      (hTowerABL := LocalValRing.instIsScalarTowerField p K M L)
      (hTowerAML := LocalValRing.instIsScalarTowerBaseField p K M L)
      (hFracAM := LocalValRing.instIsFractionRing p K M)
      (hFracBL := LocalValRing.instIsFractionRing p K L)
  have hdiff_L_eq : differentIdeal 𝒪K 𝒪L = mL ^ (e₁ * d₀ + (e₁ - 1)) := by
    rw [hdiff_tower, ← maximalIdeal_pow_differentExponent p K M, Ideal.map_pow, hmap_mM,
      ← pow_mul, htame_diff, ← pow_add]
  have hdL : differentExponent p K L = e₁ * d₀ + (e₁ - 1) := by
    have hpow := (maximalIdeal_pow_differentExponent p K L).trans hdiff_L_eq
    exact maximalIdeal_pow_injective hpow
  have hf_tower : fL = f₀ * f₁ := by
    simpa [fL, f₀, f₁] using Ideal.inertiaDeg_tower (R := 𝒪K) (S := 𝒪M) mM mL
  have hML_deg : e₁ * f₁ = Module.finrank M L :=
    ramificationIdx_mul_inertiaDeg_eq_finrank 𝒪M M 𝒪L L
      (hTowerABL := LocalValRing.instIsScalarTowerField p K M L)
      (hTowerAML := LocalValRing.instIsScalarTowerBaseField p K M L)
      (hFracAM := LocalValRing.instIsFractionRing p K M)
      (hFracBL := LocalValRing.instIsFractionRing p K L)
  have hKL_deg : Module.finrank K M * Module.finrank M L = Module.finrank K L :=
    Module.finrank_mul_finrank K M L
  simp only [localWildTerm, discriminantValuation]
  change (fL : ℤ) * (differentExponent p K L : ℤ) - (Module.finrank K L : ℤ) + (fL : ℤ) =
    (Module.finrank M L : ℤ) * ((f₀ : ℤ) * (d₀ : ℤ) - (Module.finrank K M : ℤ) + (f₀ : ℤ))
  rw [hdL, hf_tower, ← hKL_deg, ← hML_deg]
  have hsub : ((e₁ - 1 : ℕ) : ℤ) = (e₁ : ℤ) - 1 := Nat.cast_sub he₁_pos
  push_cast
  rw [hsub]
  ring

end TermDefs

/-- Wrapper around `L : IntermediateField K (NormedAlgCl K)` when `M ≤ L`, giving a diamond-free
`NormedAlgebra M` and `IsScalarTower K M` structure. -/
def TowerTop {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (M L : IntermediateField K (NormedAlgCl K)) (_hML : M ≤ L) : Type _ :=
  L

namespace TowerTop

section Instances

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable (M L : IntermediateField K (NormedAlgCl K)) (hML : M ≤ L)

instance instField : Field (TowerTop M L hML) :=
  inferInstanceAs (Field L)

instance instNontriviallyNormedField : NontriviallyNormedField (TowerTop M L hML) :=
  inferInstanceAs (NontriviallyNormedField L)

instance instIsUltrametricDist : IsUltrametricDist (TowerTop M L hML) :=
  inferInstanceAs (IsUltrametricDist L)

instance instAlgebraK : Algebra K (TowerTop M L hML) :=
  inferInstanceAs (Algebra K L)

instance instNormedAlgebraK : NormedAlgebra K (TowerTop M L hML) :=
  inferInstanceAs (NormedAlgebra K L)

instance instFiniteDimensionalK [FiniteDimensional K L] : FiniteDimensional K (TowerTop M L hML) :=
  inferInstanceAs (FiniteDimensional K L)

instance instAlgebraM : Algebra M (TowerTop M L hML) :=
  (IntermediateField.inclusion hML).toRingHom.toAlgebra

instance instNormedAlgebraM : NormedAlgebra M (TowerTop M L hML) where
  norm_smul_le r x := by
    let xL : L := x
    change ‖((r : NormedAlgCl K) * (xL : NormedAlgCl K))‖ ≤ ‖r‖ * ‖xL‖
    exact (norm_mul _ _).le

instance instIsScalarTowerKM : IsScalarTower K M (TowerTop M L hML) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance instFiniteDimensionalM [FiniteDimensional K L] :
    FiniteDimensional M (TowerTop M L hML) :=
  Module.Finite.of_restrictScalars_finite K M (TowerTop M L hML)

end Instances

/-- Canonical `K`-algebra equivalence `L ≃ₐ[K] TowerTop M L hML`. -/
def equiv {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (M L : IntermediateField K (NormedAlgCl K)) (hML : M ≤ L) :
    L ≃ₐ[K] TowerTop M L hML :=
  AlgEquiv.refl

/-- Canonical `M`-algebra embedding `TowerTop M L hML →ₐ[M] NormedAlgCl K`. -/
def toAlgCl {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (M L : IntermediateField K (NormedAlgCl K)) (hML : M ≤ L) :
    TowerTop M L hML →ₐ[M] NormedAlgCl K where
  toFun x := ((equiv M L hML).symm x : NormedAlgCl K)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma toAlgCl_injective {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (M L : IntermediateField K (NormedAlgCl K)) (hML : M ≤ L) :
    Function.Injective (toAlgCl M L hML) :=
  Subtype.coe_injective.comp (equiv M L hML).symm.injective

lemma finrank_eq {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (M L : IntermediateField K (NormedAlgCl K)) (hML : M ≤ L) :
    Module.finrank M (TowerTop M L hML) * Module.finrank K M = Module.finrank K L := by
  have h1 := Module.finrank_mul_finrank K M (TowerTop M L hML)
  have h2 : Module.finrank K (TowerTop M L hML) = Module.finrank K L :=
    (equiv M L hML).symm.toLinearEquiv.finrank_eq
  rw [← h2, mul_comm]
  exact h1

end TowerTop

end DiscriminantTower

end SimplyBranched.WildConductor
