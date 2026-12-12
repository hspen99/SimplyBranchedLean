/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HyperellipticModelDef
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Algebraic Parametrization of Degree-2 Hyperelliptic Affine Rings

Pure commutative algebra and polynomial localization helpers for the genus-0 theorem
(`HyperellipticGenusZero.lean`):
1. `hyperellipticAffineRing_ringHom_ext`: ring-homomorphism extensionality on
   `HyperellipticAffineRing c f` via scalars, `hyperellipticX`, and `hyperellipticY`.
2. `degTwoSplitRoots`: splits a monic separable quadratic polynomial `f ∈ K[X]` into
   `(X - C r₁) * (X - C r₂)` with `r₁ ≠ r₂` over `AlgebraicClosure K`.
3. `hyperellipticBaseChangeEquiv`: constructs the `k`-algebra base-change normalization
   `k ⊗[K] HyperellipticAffineRing c f ≃ₐ[k] HyperellipticAffineRing 1 ((X - C r₁) * (X - C r₂))`.
4. `degTwoLocalizationEquiv`: constructs the explicit `k`-linear localization isomorphism
   `Localization.Away (X² - 1 : k[X]) ≃+* Localization.Away (x_A - r₂)` via
   `T = y_A / (x_A - r₂)` and `x_A = (r₂ T² - r₁) / (T² - 1)`, `y_A = (r₂ - r₁) T / (T² - 1)`.
5. `nontrivial_away_T2_sub_one` and `nontrivial_away_hyperellipticX_sub`: nontriviality witnesses
   for both localized rings.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Polynomial
open scoped TensorProduct

universe u

/-! ## Section 1: Extensionality and Quadratic Splitting -/

/-- Two ring homomorphisms out of `HyperellipticAffineRing c f` coincide if they agree on
scalars `algebraMap K _ a`, on `hyperellipticX c f`, and on `hyperellipticY c f`. -/
lemma hyperellipticAffineRing_ringHom_ext {K : Type u} [Field K] (c : K) (f : Polynomial K)
    {B : Type*} [CommRing B] {φ ψ : HyperellipticAffineRing c f →+* B}
    (hC : ∀ a : K, φ (algebraMap K (HyperellipticAffineRing c f) a) =
      ψ (algebraMap K (HyperellipticAffineRing c f) a))
    (hX : φ (hyperellipticX c f) = ψ (hyperellipticX c f))
    (hY : φ (hyperellipticY c f) = ψ (hyperellipticY c f)) : φ = ψ := by
  have hpoly : φ.comp (algebraMap (Polynomial K) (HyperellipticAffineRing c f)) =
      ψ.comp (algebraMap (Polynomial K) (HyperellipticAffineRing c f)) := by
    apply Polynomial.ringHom_ext
    · intro a; exact hC a
    · exact hX
  refine RingHom.ext fun z => ?_
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (I := hyperellipticIdeal c f) z
  change φ (hyperellipticMk c f q) = ψ (hyperellipticMk c f q)
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, h₁, h₂]
  | monomial n p =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    change φ (algebraMap (Polynomial K) (HyperellipticAffineRing c f) p *
        hyperellipticY c f ^ n) =
      ψ (algebraMap (Polynomial K) (HyperellipticAffineRing c f) p *
        hyperellipticY c f ^ n)
    have hp : φ (algebraMap (Polynomial K) (HyperellipticAffineRing c f) p) =
        ψ (algebraMap (Polynomial K) (HyperellipticAffineRing c f) p) :=
      DFunLike.congr_fun hpoly p
    rw [map_mul, map_mul, map_pow, map_pow, hp, hY]

/-- A monic separable quadratic polynomial `f ∈ K[X]` splits over `AlgebraicClosure K` into
`(X - C r₁) * (X - C r₂)` with `r₁ ≠ r₂`. -/
lemma degTwoSplitRoots {K : Type u} [Field K] (f : Polynomial K)
    (hf_monic : f.Monic) (hf_sep : Polynomial.Separable f) (hf2 : f.natDegree = 2) :
    ∃ r₁ r₂ : AlgebraicClosure K, r₁ ≠ r₂ ∧
      f.map (algebraMap K (AlgebraicClosure K)) =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
  let k := AlgebraicClosure K
  let fk : Polynomial k := f.map (algebraMap K k)
  have hfk_monic : fk.Monic := hf_monic.map (algebraMap K k)
  have hfk_deg : fk.natDegree = 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K k).injective, hf2]
  have hfk_splits : fk.Splits := IsAlgClosed.splits fk
  have hcard : fk.roots.card = 2 := by
    rw [← hfk_deg]
    exact Polynomial.splits_iff_card_roots.mp hfk_splits
  obtain ⟨r₁, r₂, hroots⟩ := Multiset.card_eq_two.mp hcard
  have hnodup : fk.roots.Nodup := Polynomial.nodup_roots (hf_sep.map (f := algebraMap K k))
  rw [hroots] at hnodup
  change (r₁ ::ₘ ({r₂} : Multiset k)).Nodup at hnodup
  have hr : r₁ ≠ r₂ := by
    rw [Multiset.nodup_cons] at hnodup
    intro heq
    subst heq
    exact hnodup.1 (Multiset.mem_singleton_self _)
  refine ⟨r₁, r₂, hr, ?_⟩
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hfk_monic
    (hcard.trans hfk_deg.symm)
  rw [hroots] at hprod
  change (Multiset.map (fun a : k => Polynomial.X - Polynomial.C a)
    (r₁ ::ₘ ({r₂} : Multiset k))).prod = fk at hprod
  rw [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton] at hprod
  exact hprod.symm

/-! ## Section 2: Base-Change Normalization Isomorphism -/

/-- Base-change normalization isomorphism: given `s^2 = algebraMap K k c` (`s ≠ 0`) and
`f.map (algebraMap K k) = (X - C r₁) * (X - C r₂)`, produces a `k`-algebra isomorphism
`k ⊗[K] HyperellipticAffineRing c f ≃ₐ[k] HyperellipticAffineRing 1 ((X - C r₁) * (X - C r₂))`. -/
def hyperellipticBaseChangeEquiv {K k : Type u} [Field K] [Field k] [Algebra K k]
    (c : K) (f : Polynomial K) (s r₁ r₂ : k)
    (hs : s ^ 2 = algebraMap K k c) (hs0 : s ≠ 0)
    (hfk : f.map (algebraMap K k) =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) :
    (k ⊗[K] HyperellipticAffineRing c f) ≃ₐ[k]
      HyperellipticAffineRing (1 : k)
        ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) := by
  let R := HyperellipticAffineRing c f
  let g_poly : Polynomial k := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
  let A := HyperellipticAffineRing (1 : k) g_poly
  let xR : R := hyperellipticX c f
  let yR : R := hyperellipticY c f
  let xA : A := hyperellipticX (1 : k) g_poly
  let yA : A := hyperellipticY (1 : k) g_poly
  let _ : Algebra K A := ((algebraMap k A).comp (algebraMap K k)).toAlgebra
  have _ : IsScalarTower K k A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φX : Polynomial K →+* A :=
    (algebraMap (Polynomial k) A).comp (Polynomial.mapRingHom (algebraMap K k))
  let φY : Polynomial (Polynomial K) →+* A :=
    Polynomial.eval₂RingHom φX (algebraMap k A s * yA)
  have hφY_rel : φY (Polynomial.X ^ 2 - Polynomial.C (Polynomial.C c * f)) = 0 := by
    rw [map_sub, map_pow]
    change (Polynomial.eval₂ φX (algebraMap k A s * yA) Polynomial.X) ^ 2 -
        Polynomial.eval₂ φX (algebraMap k A s * yA) (Polynomial.C (Polynomial.C c * f)) = 0
    rw [Polynomial.eval₂_X, Polynomial.eval₂_C, mul_pow, ← map_pow, hs, hyperellipticY_sq]
    change algebraMap k A (algebraMap K k c) *
          algebraMap (Polynomial k) A (Polynomial.C (1 : k) * g_poly) -
        algebraMap (Polynomial k) A ((Polynomial.C c * f).map (algebraMap K k)) = 0
    rw [Polynomial.C_1, one_mul, Polynomial.map_mul, Polynomial.map_C, hfk]
    have hc_eq : algebraMap k A (algebraMap K k c) =
        algebraMap (Polynomial k) A (Polynomial.C (algebraMap K k c)) := rfl
    dsimp only [g_poly]
    rw [hc_eq, ← map_mul, sub_self]
  let g_ring : R →+* A :=
    Ideal.Quotient.lift (hyperellipticIdeal c f) φY fun q hq => by
      rw [hyperellipticIdeal, Ideal.mem_span_singleton] at hq
      obtain ⟨r, rfl⟩ := hq
      rw [map_mul, hφY_rel, zero_mul]
  let g_alg : R →ₐ[K] A :=
    { toRingHom := g_ring
      commutes' := fun a => by
        change Ideal.Quotient.lift _ φY _
          (Ideal.Quotient.mk _ (Polynomial.C (Polynomial.C a))) = algebraMap k A (algebraMap K k a)
        rw [Ideal.Quotient.lift_mk]
        change Polynomial.eval₂ φX (algebraMap k A s * yA) (Polynomial.C (Polynomial.C a)) = _
        rw [Polynomial.eval₂_C]
        change algebraMap (Polynomial k) A ((Polynomial.C a).map (algebraMap K k)) = _
        rw [Polynomial.map_C]
        rfl }
  let Φ : (k ⊗[K] R) →ₐ[k] A :=
    Algebra.TensorProduct.lift (Algebra.ofId k A) g_alg (fun _ _ => Commute.all _ _)
  have hΦ_sc : ∀ a : k, Φ (a ⊗ₜ[K] (1 : R)) = algebraMap k A a := fun a => by
    dsimp only [Φ]; rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
  have hΦ_x : Φ ((1 : k) ⊗ₜ[K] xR) = xA := by
    dsimp only [Φ]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    change Ideal.Quotient.lift _ φY _ (Ideal.Quotient.mk _ (Polynomial.C Polynomial.X)) = xA
    rw [Ideal.Quotient.lift_mk]
    change Polynomial.eval₂ φX (algebraMap k A s * yA) (Polynomial.C Polynomial.X) = xA
    rw [Polynomial.eval₂_C]
    change algebraMap (Polynomial k) A (Polynomial.X.map (algebraMap K k)) = xA
    rw [Polynomial.map_X]
    rfl
  have hΦ_y : Φ ((1 : k) ⊗ₜ[K] yR) = algebraMap k A s * yA := by
    dsimp only [Φ]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    change Ideal.Quotient.lift _ φY _ (Ideal.Quotient.mk _ Polynomial.X) = algebraMap k A s * yA
    rw [Ideal.Quotient.lift_mk]
    exact Polynomial.eval₂_X φX (algebraMap k A s * yA)
  let ψX : Polynomial k →ₐ[k] (k ⊗[K] R) := Polynomial.aeval ((1 : k) ⊗ₜ[K] xR)
  have hψX_map : ∀ p : Polynomial K,
      ψX (p.map (algebraMap K k)) = (1 : k) ⊗ₜ[K] (algebraMap (Polynomial K) R p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [Polynomial.map_add, map_add, h₁, h₂, map_add, TensorProduct.tmul_add]
    | monomial n a =>
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      dsimp only [ψX]
      rw [Polynomial.aeval_C, Polynomial.aeval_X, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self_apply, Algebra.TensorProduct.tmul_pow, one_pow,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      change (algebraMap K k a) ⊗ₜ[K] (xR ^ n) = (1 : k) ⊗ₜ[K] (algebraMap K R a * xR ^ n)
      calc (algebraMap K k a) ⊗ₜ[K] (xR ^ n)
          = (a • (1 : k)) ⊗ₜ[K] (xR ^ n) := by rw [Algebra.smul_def, mul_one]
        _ = (1 : k) ⊗ₜ[K] (a • (xR ^ n)) := TensorProduct.smul_tmul a (1 : k) (xR ^ n)
        _ = (1 : k) ⊗ₜ[K] (algebraMap K R a * xR ^ n) := by rw [Algebra.smul_def]
  let yT : k ⊗[K] R := s⁻¹ ⊗ₜ[K] yR
  have hc_k0 : algebraMap K k c ≠ 0 := by
    rw [← hs]; exact pow_ne_zero 2 hs0
  have hyT : yT ^ 2 = ψX (Polynomial.C (1 : k) * g_poly) := by
    dsimp only [g_poly]
    rw [Polynomial.C_1, one_mul, ← hfk, hψX_map]
    calc yT ^ 2
        = ((s⁻¹) ^ 2) ⊗ₜ[K] (yR ^ 2) := Algebra.TensorProduct.tmul_pow s⁻¹ yR 2
      _ = ((s ^ 2)⁻¹) ⊗ₜ[K] (algebraMap (Polynomial K) R (Polynomial.C c * f)) := by
          rw [inv_pow, hyperellipticY_sq]
      _ = ((algebraMap K k c)⁻¹) ⊗ₜ[K] (algebraMap K R c * algebraMap (Polynomial K) R f) := by
          rw [hs, map_mul]; rfl
      _ = ((algebraMap K k c)⁻¹) ⊗ₜ[K] (c • algebraMap (Polynomial K) R f) := by
          rw [Algebra.smul_def]
      _ = (c • (algebraMap K k c)⁻¹) ⊗ₜ[K] (algebraMap (Polynomial K) R f) :=
          (TensorProduct.smul_tmul c (algebraMap K k c)⁻¹ (algebraMap (Polynomial K) R f)).symm
      _ = (algebraMap K k c * (algebraMap K k c)⁻¹) ⊗ₜ[K] (algebraMap (Polynomial K) R f) := by
          rw [Algebra.smul_def]
      _ = (1 : k) ⊗ₜ[K] (algebraMap (Polynomial K) R f) := by
          rw [mul_inv_cancel₀ hc_k0]
  let ψY : Polynomial (Polynomial k) →+* (k ⊗[K] R) := Polynomial.eval₂RingHom ψX.toRingHom yT
  have hψY_rel : ψY (Polynomial.X ^ 2 - Polynomial.C (Polynomial.C (1 : k) * g_poly)) = 0 := by
    rw [map_sub, map_pow]
    change (Polynomial.eval₂ ψX.toRingHom yT Polynomial.X) ^ 2 -
        Polynomial.eval₂ ψX.toRingHom yT (Polynomial.C (Polynomial.C (1 : k) * g_poly)) = 0
    rw [Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact sub_eq_zero.mpr hyT
  let ψ_ring : A →+* (k ⊗[K] R) :=
    Ideal.Quotient.lift (hyperellipticIdeal (1 : k) g_poly) ψY fun q hq => by
      rw [hyperellipticIdeal, Ideal.mem_span_singleton] at hq
      obtain ⟨r, rfl⟩ := hq
      rw [map_mul, hψY_rel, zero_mul]
  let Ψ : A →ₐ[k] (k ⊗[K] R) :=
    { toRingHom := ψ_ring
      commutes' := fun a => by
        change Ideal.Quotient.lift _ ψY _
          (Ideal.Quotient.mk _ (Polynomial.C (Polynomial.C a))) = algebraMap k (k ⊗[K] R) a
        rw [Ideal.Quotient.lift_mk]
        change Polynomial.eval₂ ψX.toRingHom yT (Polynomial.C (Polynomial.C a)) = _
        rw [Polynomial.eval₂_C]
        exact Polynomial.aeval_C ((1 : k) ⊗ₜ[K] xR) a }
  have hΨ_x : Ψ xA = (1 : k) ⊗ₜ[K] xR := by
    change Ideal.Quotient.lift _ ψY _ (Ideal.Quotient.mk _ (Polynomial.C Polynomial.X)) = _
    rw [Ideal.Quotient.lift_mk]
    change Polynomial.eval₂ ψX.toRingHom yT (Polynomial.C Polynomial.X) = _
    rw [Polynomial.eval₂_C]
    exact Polynomial.aeval_X ((1 : k) ⊗ₜ[K] xR)
  have hΨ_y : Ψ yA = yT := by
    change Ideal.Quotient.lift _ ψY _ (Ideal.Quotient.mk _ Polynomial.X) = yT
    rw [Ideal.Quotient.lift_mk]
    exact Polynomial.eval₂_X ψX.toRingHom yT
  have hΦΨ : Φ.comp Ψ = AlgHom.id k A := by
    apply AlgHom.toRingHom_injective
    apply hyperellipticAffineRing_ringHom_ext (1 : k) g_poly
    · intro a
      change Φ (Ψ (algebraMap k A a)) = algebraMap k A a
      rw [Ψ.commutes, Φ.commutes]
    · change Φ (Ψ xA) = xA
      rw [hΨ_x, hΦ_x]
    · change Φ (Ψ yA) = yA
      rw [hΨ_y]
      have hyT_fac : yT = (s⁻¹ ⊗ₜ[K] (1 : R)) * ((1 : k) ⊗ₜ[K] yR) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hyT_fac, map_mul, hΦ_sc, hΦ_y, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hs0, map_one,
        one_mul]
  have hΨΦ : Ψ.comp Φ = AlgHom.id k (k ⊗[K] R) := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext; intro a
      change Ψ (Φ (a ⊗ₜ[K] (1 : R))) = a ⊗ₜ[K] (1 : R)
      rw [hΦ_sc, Ψ.commutes]
      rfl
    · apply AlgHom.toRingHom_injective
      apply hyperellipticAffineRing_ringHom_ext c f
      · intro a
        change Ψ (Φ ((1 : k) ⊗ₜ[K] algebraMap K R a)) = (1 : k) ⊗ₜ[K] algebraMap K R a
        have htm : (1 : k) ⊗ₜ[K] algebraMap K R a = (algebraMap K k a) ⊗ₜ[K] (1 : R) := by
          calc (1 : k) ⊗ₜ[K] algebraMap K R a
              = (1 : k) ⊗ₜ[K] (a • (1 : R)) := by rw [Algebra.smul_def, mul_one]
            _ = (a • (1 : k)) ⊗ₜ[K] (1 : R) := (TensorProduct.smul_tmul a (1 : k) (1 : R)).symm
            _ = (algebraMap K k a) ⊗ₜ[K] (1 : R) := by rw [Algebra.smul_def, mul_one]
        rw [htm, hΦ_sc, Ψ.commutes]
        rfl
      · change Ψ (Φ ((1 : k) ⊗ₜ[K] xR)) = (1 : k) ⊗ₜ[K] xR
        rw [hΦ_x, hΨ_x]
      · change Ψ (Φ ((1 : k) ⊗ₜ[K] yR)) = (1 : k) ⊗ₜ[K] yR
        rw [hΦ_y, map_mul, Ψ.commutes, hΨ_y]
        change (s ⊗ₜ[K] (1 : R)) * (s⁻¹ ⊗ₜ[K] yR) = (1 : k) ⊗ₜ[K] yR
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hs0, one_mul]
  exact AlgEquiv.ofAlgHom Φ Ψ hΦΨ hΨΦ

/-! ## Section 3: Explicit Localization Isomorphism `k[T]_{T²-1} ≃+* A_{x-r₂}` -/

/-- Forward ring homomorphism `k[T]_{T²-1} →+* A_{x-r₂}` sending `T ↦ y_A / (x_A - r₂)`. -/
def degTwoLocFwd {k : Type u} [Field k] {r₁ r₂ : k} (hr : r₁ ≠ r₂) :
    Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k) →+*
      Localization.Away
        (hyperellipticX (1 : k)
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) -
          algebraMap k
            (HyperellipticAffineRing (1 : k)
              ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) r₂) :=
  let g_poly : Polynomial k := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
  let A := HyperellipticAffineRing (1 : k) g_poly
  let xA : A := hyperellipticX (1 : k) g_poly
  let yA : A := hyperellipticY (1 : k) g_poly
  let LocH := Localization.Away (xA - algebraMap k A r₂)
  let toH : A →+* LocH := algebraMap A LocH
  let invH : LocH := IsLocalization.Away.invSelf (xA - algebraMap k A r₂)
  IsLocalization.Away.lift (Polynomial.X ^ 2 - 1 : Polynomial k)
    (g := Polynomial.eval₂RingHom (toH.comp (algebraMap k A)) (toH yA * invH)) (by
      have hinvH : toH (xA - algebraMap k A r₂) * invH = 1 :=
        IsLocalization.Away.mul_invSelf (xA - algebraMap k A r₂)
      have hd : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr.symm
      have hyA2 : yA ^ 2 = (xA - algebraMap k A r₁) * (xA - algebraMap k A r₂) := by
        rw [hyperellipticY_sq, Polynomial.C_1, one_mul, map_mul, map_sub, map_sub]
        rfl
      have hT2 : Polynomial.eval₂RingHom (toH.comp (algebraMap k A)) (toH yA * invH)
          (Polynomial.X ^ 2 - 1) = toH (algebraMap k A (r₂ - r₁)) * invH := by
        rw [map_sub, map_pow, map_one]
        change (Polynomial.eval₂ (toH.comp (algebraMap k A)) (toH yA * invH) Polynomial.X) ^ 2 - 1 = _
        rw [Polynomial.eval₂_X]
        have hsq : (toH yA * invH) ^ 2 = toH (xA - algebraMap k A r₁) * invH := by
          calc (toH yA * invH) ^ 2
              = toH (yA ^ 2) * invH ^ 2 := by rw [mul_pow, map_pow]
            _ = toH (xA - algebraMap k A r₁) * (toH (xA - algebraMap k A r₂) * invH) * invH := by
                rw [hyA2, map_mul]; ring
            _ = toH (xA - algebraMap k A r₁) * invH := by rw [hinvH, mul_one]
        rw [hsq]
        calc toH (xA - algebraMap k A r₁) * invH - 1
            = toH (xA - algebraMap k A r₁) * invH - toH (xA - algebraMap k A r₂) * invH := by
                rw [hinvH]
          _ = (toH xA - toH (algebraMap k A r₁) - (toH xA - toH (algebraMap k A r₂))) * invH := by
                rw [map_sub, map_sub]; ring
          _ = (toH (algebraMap k A r₂) - toH (algebraMap k A r₁)) * invH := by ring
          _ = toH (algebraMap k A (r₂ - r₁)) * invH := by rw [map_sub, map_sub]
      rw [hT2]
      refine isUnit_iff_exists_inv.mpr ⟨toH (algebraMap k A (r₂ - r₁)⁻¹) *
          toH (xA - algebraMap k A r₂), ?_⟩
      calc (toH (algebraMap k A (r₂ - r₁)) * invH) *
            (toH (algebraMap k A (r₂ - r₁)⁻¹) * toH (xA - algebraMap k A r₂))
          = toH (algebraMap k A ((r₂ - r₁) * (r₂ - r₁)⁻¹)) *
              (toH (xA - algebraMap k A r₂) * invH) := by
              rw [map_mul, map_mul]; ring
        _ = 1 := by rw [mul_inv_cancel₀ hd, map_one, map_one, hinvH, mul_one])

lemma degTwoLocFwd_C {k : Type u} [Field k] {r₁ r₂ : k} (hr : r₁ ≠ r₂) (a : k) :
    degTwoLocFwd hr
        (algebraMap (Polynomial k) (Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k))
          (Polynomial.C a)) =
      algebraMap
        (HyperellipticAffineRing (1 : k)
          ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)))
        _
        (algebraMap k _ a) := by
  dsimp only [degTwoLocFwd]
  rw [IsLocalization.Away.lift_eq]
  change Polynomial.eval₂ _ _ (Polynomial.C a) = _
  rw [Polynomial.eval₂_C]
  rfl

lemma degTwoLocFwd_X {k : Type u} [Field k] {r₁ r₂ : k} (hr : r₁ ≠ r₂) :
    degTwoLocFwd hr
        (algebraMap (Polynomial k) (Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k))
          Polynomial.X) =
      algebraMap
          (HyperellipticAffineRing (1 : k)
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)))
          (Localization.Away
            (hyperellipticX (1 : k)
                ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) -
              algebraMap k
                (HyperellipticAffineRing (1 : k)
                  ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) r₂))
          (hyperellipticY (1 : k)
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) *
        IsLocalization.Away.invSelf
          (hyperellipticX (1 : k)
              ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) -
            algebraMap k
              (HyperellipticAffineRing (1 : k)
                ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) r₂) := by
  dsimp only [degTwoLocFwd]
  rw [IsLocalization.Away.lift_eq]
  change Polynomial.eval₂ _ _ Polynomial.X = _
  exact Polynomial.eval₂_X _ _

lemma degTwoLocFwd_T2 {k : Type u} [Field k] {r₁ r₂ : k} (hr : r₁ ≠ r₂) :
    degTwoLocFwd hr
        (algebraMap (Polynomial k) (Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k))
          (Polynomial.X ^ 2 - 1)) =
      algebraMap
          (HyperellipticAffineRing (1 : k)
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)))
          (Localization.Away
            (hyperellipticX (1 : k)
                ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) -
              algebraMap k
                (HyperellipticAffineRing (1 : k)
                  ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) r₂))
          (algebraMap k
            (HyperellipticAffineRing (1 : k)
              ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)))
            (r₂ - r₁)) *
        IsLocalization.Away.invSelf
          (hyperellipticX (1 : k)
              ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) -
            algebraMap k
              (HyperellipticAffineRing (1 : k)
                ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) r₂) := by
  let g_poly : Polynomial k := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
  let A := HyperellipticAffineRing (1 : k) g_poly
  let xA : A := hyperellipticX (1 : k) g_poly
  let yA : A := hyperellipticY (1 : k) g_poly
  let LocH := Localization.Away (xA - algebraMap k A r₂)
  let toH : A →+* LocH := algebraMap A LocH
  let invH : LocH := IsLocalization.Away.invSelf (xA - algebraMap k A r₂)
  have hinvH : toH (xA - algebraMap k A r₂) * invH = 1 :=
    IsLocalization.Away.mul_invSelf (xA - algebraMap k A r₂)
  have hyA2 : yA ^ 2 = (xA - algebraMap k A r₁) * (xA - algebraMap k A r₂) := by
    rw [hyperellipticY_sq, Polynomial.C_1, one_mul, map_mul, map_sub, map_sub]
    rfl
  let toP1 : Polynomial k →+* Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k) :=
    algebraMap (Polynomial k) (Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k))
  change degTwoLocFwd hr (toP1 (Polynomial.X ^ 2 - 1)) = toH (algebraMap k A (r₂ - r₁)) * invH
  rw [toP1.map_sub, toP1.map_pow, toP1.map_one,
    (degTwoLocFwd hr).map_sub, (degTwoLocFwd hr).map_pow, (degTwoLocFwd hr).map_one]
  have hfX : degTwoLocFwd hr (toP1 Polynomial.X) = toH yA * invH := degTwoLocFwd_X hr
  rw [hfX]
  have hsq : (toH yA * invH) ^ 2 = toH (xA - algebraMap k A r₁) * invH := by
    calc (toH yA * invH) ^ 2
        = toH (yA ^ 2) * invH ^ 2 := by rw [mul_pow, map_pow]
      _ = toH (xA - algebraMap k A r₁) * (toH (xA - algebraMap k A r₂) * invH) * invH := by
          rw [hyA2, map_mul]; ring
      _ = toH (xA - algebraMap k A r₁) * invH := by rw [hinvH, mul_one]
  rw [hsq]
  calc toH (xA - algebraMap k A r₁) * invH - 1
      = toH (xA - algebraMap k A r₁) * invH - toH (xA - algebraMap k A r₂) * invH := by
          rw [hinvH]
    _ = (toH xA - toH (algebraMap k A r₁) - (toH xA - toH (algebraMap k A r₂))) * invH := by
          rw [map_sub, map_sub]; ring
    _ = (toH (algebraMap k A r₂) - toH (algebraMap k A r₁)) * invH := by ring
    _ = toH (algebraMap k A (r₂ - r₁)) * invH := by rw [map_sub, map_sub]

/-- Base ring homomorphism `A →+* k[T]_{T²-1}` sending
`x_A ↦ (r₂ T² - r₁) / (T² - 1)` and `y_A ↦ (r₂ - r₁) T / (T² - 1)`.
Defined separately with explicit `HyperellipticAffineRing` domain so `IsLocalization.Away.lift_eq`
matches syntactically under implicit transparency. -/
def degTwoBwdBase {k : Type u} [Field k] (r₁ r₂ : k) :
    HyperellipticAffineRing (1 : k)
        ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) →+*
      Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k) :=
  let g_poly : Polynomial k := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
  let LocP1 := Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k)
  let toP1 : Polynomial k →+* LocP1 := algebraMap (Polynomial k) LocP1
  let invP1 : LocP1 := IsLocalization.Away.invSelf (Polynomial.X ^ 2 - 1 : Polynomial k)
  let xVal : LocP1 := toP1 (Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) * invP1
  let yVal : LocP1 := toP1 (Polynomial.C (r₂ - r₁) * Polynomial.X) * invP1
  let g_base : Polynomial k →+* LocP1 := Polynomial.eval₂RingHom (toP1.comp Polynomial.C) xVal
  let g_polyHom : Polynomial (Polynomial k) →+* LocP1 := Polynomial.eval₂RingHom g_base yVal
  let φ : (Polynomial (Polynomial k) ⧸ hyperellipticIdeal (1 : k) g_poly) →+* LocP1 :=
    Ideal.Quotient.lift (hyperellipticIdeal (1 : k) g_poly) g_polyHom (by
      intro q hq
      have hinvP1 : toP1 (Polynomial.X ^ 2 - 1) * invP1 = 1 :=
        IsLocalization.Away.mul_invSelf (Polynomial.X ^ 2 - 1 : Polynomial k)
      have hx1 : xVal - toP1 (Polynomial.C r₁) =
          toP1 (Polynomial.C (r₂ - r₁) * Polynomial.X ^ 2) * invP1 := by
        calc xVal - toP1 (Polynomial.C r₁)
            = toP1 (Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) * invP1 -
                toP1 (Polynomial.C r₁) * (toP1 (Polynomial.X ^ 2 - 1) * invP1) := by
                rw [hinvP1, mul_one]
          _ = toP1 ((Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) -
                Polynomial.C r₁ * (Polynomial.X ^ 2 - 1)) * invP1 := by
                simp only [map_sub, map_mul]; ring
          _ = toP1 (Polynomial.C (r₂ - r₁) * Polynomial.X ^ 2) * invP1 := by
                congr 2; rw [Polynomial.C_sub]; ring
      have hx2 : xVal - toP1 (Polynomial.C r₂) = toP1 (Polynomial.C (r₂ - r₁)) * invP1 := by
        calc xVal - toP1 (Polynomial.C r₂)
            = toP1 (Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) * invP1 -
                toP1 (Polynomial.C r₂) * (toP1 (Polynomial.X ^ 2 - 1) * invP1) := by
                rw [hinvP1, mul_one]
          _ = toP1 ((Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) -
                Polynomial.C r₂ * (Polynomial.X ^ 2 - 1)) * invP1 := by
                simp only [map_sub, map_mul]; ring
          _ = toP1 (Polynomial.C (r₂ - r₁)) * invP1 := by
                congr 2; rw [Polynomial.C_sub]; ring
      have hg_rel : g_polyHom (Polynomial.X ^ 2 - Polynomial.C (Polynomial.C (1 : k) * g_poly)) = 0 := by
        rw [map_sub, map_pow]
        change (Polynomial.eval₂ g_base yVal Polynomial.X) ^ 2 -
            Polynomial.eval₂ g_base yVal (Polynomial.C (Polynomial.C (1 : k) * g_poly)) = 0
        rw [Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.C_1, one_mul]
        have hgb : g_base g_poly =
            (xVal - toP1 (Polynomial.C r₁)) * (xVal - toP1 (Polynomial.C r₂)) := by
          dsimp only [g_poly, g_base]
          rw [map_mul, map_sub, map_sub]
          change (Polynomial.eval₂ (toP1.comp Polynomial.C) xVal Polynomial.X -
                Polynomial.eval₂ (toP1.comp Polynomial.C) xVal (Polynomial.C r₁)) *
              (Polynomial.eval₂ (toP1.comp Polynomial.C) xVal Polynomial.X -
                Polynomial.eval₂ (toP1.comp Polynomial.C) xVal (Polynomial.C r₂)) = _
          rw [Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C]
          rfl
        rw [hgb, hx1, hx2]
        dsimp only [yVal]
        simp only [map_mul, map_pow]
        ring
      rw [hyperellipticIdeal, Ideal.mem_span_singleton] at hq
      obtain ⟨r, rfl⟩ := hq
      rw [map_mul, hg_rel, zero_mul])
  { toFun := fun a => φ a
    map_one' := φ.map_one
    map_mul' := fun a b => φ.map_mul a b
    map_zero' := φ.map_zero
    map_add' := fun a b => φ.map_add a b }

lemma degTwoBwdBase_C {k : Type u} [Field k] (r₁ r₂ : k) (a : k) :
    degTwoBwdBase r₁ r₂
        (algebraMap k
          (HyperellipticAffineRing (1 : k)
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) a) =
      algebraMap (Polynomial k) (Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k))
        (Polynomial.C a) := by
  let LocP1 := Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k)
  let toP1 : Polynomial k →+* LocP1 := algebraMap (Polynomial k) LocP1
  let invP1 : LocP1 := IsLocalization.Away.invSelf (Polynomial.X ^ 2 - 1 : Polynomial k)
  let xVal : LocP1 := toP1 (Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) * invP1
  let yVal : LocP1 := toP1 (Polynomial.C (r₂ - r₁) * Polynomial.X) * invP1
  let g_base : Polynomial k →+* LocP1 := Polynomial.eval₂RingHom (toP1.comp Polynomial.C) xVal
  change Polynomial.eval₂ g_base yVal (Polynomial.C (Polynomial.C a)) = toP1 (Polynomial.C a)
  rw [Polynomial.eval₂_C]
  change Polynomial.eval₂ (toP1.comp Polynomial.C) xVal (Polynomial.C a) = toP1 (Polynomial.C a)
  rw [Polynomial.eval₂_C]
  rfl

lemma degTwoBwdBase_x {k : Type u} [Field k] (r₁ r₂ : k) :
    degTwoBwdBase r₁ r₂
        (hyperellipticX (1 : k)
          ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) =
      algebraMap (Polynomial k) (Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k))
          (Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) *
        IsLocalization.Away.invSelf (Polynomial.X ^ 2 - 1 : Polynomial k) := by
  let LocP1 := Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k)
  let toP1 : Polynomial k →+* LocP1 := algebraMap (Polynomial k) LocP1
  let invP1 : LocP1 := IsLocalization.Away.invSelf (Polynomial.X ^ 2 - 1 : Polynomial k)
  let xVal : LocP1 := toP1 (Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) * invP1
  let yVal : LocP1 := toP1 (Polynomial.C (r₂ - r₁) * Polynomial.X) * invP1
  let g_base : Polynomial k →+* LocP1 := Polynomial.eval₂RingHom (toP1.comp Polynomial.C) xVal
  change Polynomial.eval₂ g_base yVal (Polynomial.C Polynomial.X) = xVal
  rw [Polynomial.eval₂_C]
  exact Polynomial.eval₂_X (toP1.comp Polynomial.C) xVal

lemma degTwoBwdBase_y {k : Type u} [Field k] (r₁ r₂ : k) :
    degTwoBwdBase r₁ r₂
        (hyperellipticY (1 : k)
          ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) =
      algebraMap (Polynomial k) (Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k))
          (Polynomial.C (r₂ - r₁) * Polynomial.X) *
        IsLocalization.Away.invSelf (Polynomial.X ^ 2 - 1 : Polynomial k) := by
  let LocP1 := Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k)
  let toP1 : Polynomial k →+* LocP1 := algebraMap (Polynomial k) LocP1
  let invP1 : LocP1 := IsLocalization.Away.invSelf (Polynomial.X ^ 2 - 1 : Polynomial k)
  let xVal : LocP1 := toP1 (Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) * invP1
  let yVal : LocP1 := toP1 (Polynomial.C (r₂ - r₁) * Polynomial.X) * invP1
  let g_base : Polynomial k →+* LocP1 := Polynomial.eval₂RingHom (toP1.comp Polynomial.C) xVal
  change Polynomial.eval₂ g_base yVal Polynomial.X = yVal
  exact Polynomial.eval₂_X g_base yVal

/-- Backward ring homomorphism `A_{x-r₂} →+* k[T]_{T²-1}` sending
`x_A ↦ (r₂ T² - r₁) / (T² - 1)` and `y_A ↦ (r₂ - r₁) T / (T² - 1)`. -/
def degTwoLocBwd {k : Type u} [Field k] {r₁ r₂ : k} (hr : r₁ ≠ r₂) :
    Localization.Away
        (hyperellipticX (1 : k)
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) -
          algebraMap k
            (HyperellipticAffineRing (1 : k)
              ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) r₂) →+*
      Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k) :=
  let g_poly : Polynomial k := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
  let A := HyperellipticAffineRing (1 : k) g_poly
  let xA : A := hyperellipticX (1 : k) g_poly
  IsLocalization.Away.lift (xA - algebraMap k A r₂) (g := degTwoBwdBase r₁ r₂) (by
    let LocP1 := Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k)
    let toP1 : Polynomial k →+* LocP1 := algebraMap (Polynomial k) LocP1
    let invP1 : LocP1 := IsLocalization.Away.invSelf (Polynomial.X ^ 2 - 1 : Polynomial k)
    let xVal : LocP1 := toP1 (Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) * invP1
    have hinvP1 : toP1 (Polynomial.X ^ 2 - 1) * invP1 = 1 :=
      IsLocalization.Away.mul_invSelf (Polynomial.X ^ 2 - 1 : Polynomial k)
    have hd : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr.symm
    have hx2 : xVal - toP1 (Polynomial.C r₂) = toP1 (Polynomial.C (r₂ - r₁)) * invP1 := by
      calc xVal - toP1 (Polynomial.C r₂)
          = toP1 (Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) * invP1 -
              toP1 (Polynomial.C r₂) * (toP1 (Polynomial.X ^ 2 - 1) * invP1) := by
              rw [hinvP1, mul_one]
        _ = toP1 ((Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) -
              Polynomial.C r₂ * (Polynomial.X ^ 2 - 1)) * invP1 := by
              simp only [map_sub, map_mul]; ring
        _ = toP1 (Polynomial.C (r₂ - r₁)) * invP1 := by
              congr 2; rw [Polynomial.C_sub]; ring
    have hsub : degTwoBwdBase r₁ r₂ (xA - algebraMap k A r₂) =
        toP1 (Polynomial.C (r₂ - r₁)) * invP1 := by
      rw [map_sub, degTwoBwdBase_x r₁ r₂, degTwoBwdBase_C r₁ r₂ r₂]
      exact hx2
    rw [hsub]
    refine isUnit_iff_exists_inv.mpr ⟨toP1 (Polynomial.C (r₂ - r₁)⁻¹) *
        toP1 (Polynomial.X ^ 2 - 1), ?_⟩
    calc (toP1 (Polynomial.C (r₂ - r₁)) * invP1) *
          (toP1 (Polynomial.C (r₂ - r₁)⁻¹) * toP1 (Polynomial.X ^ 2 - 1))
        = toP1 (Polynomial.C ((r₂ - r₁) * (r₂ - r₁)⁻¹)) *
            (toP1 (Polynomial.X ^ 2 - 1) * invP1) := by
            rw [Polynomial.C_mul, map_mul]; ring
      _ = 1 := by rw [mul_inv_cancel₀ hd, Polynomial.C_1, map_one, hinvP1, mul_one])

lemma degTwoLocBwd_C {k : Type u} [Field k] {r₁ r₂ : k} (hr : r₁ ≠ r₂) (a : k) :
    degTwoLocBwd hr
        (algebraMap
          (HyperellipticAffineRing (1 : k)
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)))
          (Localization.Away
            (hyperellipticX (1 : k)
                ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) -
              algebraMap k
                (HyperellipticAffineRing (1 : k)
                  ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) r₂))
          (algebraMap k
            (HyperellipticAffineRing (1 : k)
              ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) a)) =
      algebraMap (Polynomial k) (Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k))
        (Polynomial.C a) := by
  dsimp only [degTwoLocBwd]
  rw [IsLocalization.Away.lift_eq]
  exact degTwoBwdBase_C r₁ r₂ a

lemma degTwoLocBwd_x {k : Type u} [Field k] {r₁ r₂ : k} (hr : r₁ ≠ r₂) :
    degTwoLocBwd hr
        (algebraMap
          (HyperellipticAffineRing (1 : k)
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)))
          (Localization.Away
            (hyperellipticX (1 : k)
                ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) -
              algebraMap k
                (HyperellipticAffineRing (1 : k)
                  ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) r₂))
          (hyperellipticX (1 : k)
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)))) =
      algebraMap (Polynomial k) (Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k))
          (Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) *
        IsLocalization.Away.invSelf (Polynomial.X ^ 2 - 1 : Polynomial k) := by
  dsimp only [degTwoLocBwd]
  rw [IsLocalization.Away.lift_eq]
  exact degTwoBwdBase_x r₁ r₂

lemma degTwoLocBwd_y {k : Type u} [Field k] {r₁ r₂ : k} (hr : r₁ ≠ r₂) :
    degTwoLocBwd hr
        (algebraMap
          (HyperellipticAffineRing (1 : k)
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)))
          (Localization.Away
            (hyperellipticX (1 : k)
                ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) -
              algebraMap k
                (HyperellipticAffineRing (1 : k)
                  ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) r₂))
          (hyperellipticY (1 : k)
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)))) =
      algebraMap (Polynomial k) (Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k))
          (Polynomial.C (r₂ - r₁) * Polynomial.X) *
        IsLocalization.Away.invSelf (Polynomial.X ^ 2 - 1 : Polynomial k) := by
  dsimp only [degTwoLocBwd]
  rw [IsLocalization.Away.lift_eq]
  exact degTwoBwdBase_y r₁ r₂

lemma degTwoLocBwd_comp_fwd {k : Type u} [Field k] {r₁ r₂ : k} (hr : r₁ ≠ r₂) :
    (degTwoLocBwd hr).comp (degTwoLocFwd hr) =
      RingHom.id (Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k)) := by
  let g_poly : Polynomial k := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
  let A := HyperellipticAffineRing (1 : k) g_poly
  let xA : A := hyperellipticX (1 : k) g_poly
  let yA : A := hyperellipticY (1 : k) g_poly
  let LocP1 := Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k)
  let LocH := Localization.Away (xA - algebraMap k A r₂)
  let toP1 : Polynomial k →+* LocP1 := algebraMap (Polynomial k) LocP1
  let toH : A →+* LocH := algebraMap A LocH
  let invP1 : LocP1 := IsLocalization.Away.invSelf (Polynomial.X ^ 2 - 1 : Polynomial k)
  let invH : LocH := IsLocalization.Away.invSelf (xA - algebraMap k A r₂)
  let xVal : LocP1 := toP1 (Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) * invP1
  let yVal : LocP1 := toP1 (Polynomial.C (r₂ - r₁) * Polynomial.X) * invP1
  have hinvP1 : toP1 (Polynomial.X ^ 2 - 1) * invP1 = 1 :=
    IsLocalization.Away.mul_invSelf (Polynomial.X ^ 2 - 1 : Polynomial k)
  have hinvH : toH (xA - algebraMap k A r₂) * invH = 1 :=
    IsLocalization.Away.mul_invSelf (xA - algebraMap k A r₂)
  have hx2 : xVal - toP1 (Polynomial.C r₂) = toP1 (Polynomial.C (r₂ - r₁)) * invP1 := by
    calc xVal - toP1 (Polynomial.C r₂)
        = toP1 (Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) * invP1 -
            toP1 (Polynomial.C r₂) * (toP1 (Polynomial.X ^ 2 - 1) * invP1) := by
            rw [hinvP1, mul_one]
      _ = toP1 ((Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) -
            Polynomial.C r₂ * (Polynomial.X ^ 2 - 1)) * invP1 := by
            simp only [map_sub, map_mul]; ring
      _ = toP1 (Polynomial.C (r₂ - r₁)) * invP1 := by
            congr 2; rw [Polynomial.C_sub]; ring
  have hf_C : ∀ a : k, degTwoLocFwd hr (toP1 (Polynomial.C a)) = toH (algebraMap k A a) :=
    degTwoLocFwd_C hr
  have hf_X : degTwoLocFwd hr (toP1 Polynomial.X) = toH yA * invH := degTwoLocFwd_X hr
  have hg_C : ∀ a : k, degTwoLocBwd hr (toH (algebraMap k A a)) = toP1 (Polynomial.C a) :=
    degTwoLocBwd_C hr
  have hg_x : degTwoLocBwd hr (toH xA) = xVal := degTwoLocBwd_x hr
  have hg_y : degTwoLocBwd hr (toH yA) = yVal := degTwoLocBwd_y hr
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X ^ 2 - 1 : Polynomial k))
  apply Polynomial.ringHom_ext
  · intro a
    change degTwoLocBwd hr (degTwoLocFwd hr (toP1 (Polynomial.C a))) = toP1 (Polynomial.C a)
    rw [hf_C, hg_C]
  · change degTwoLocBwd hr (degTwoLocFwd hr (toP1 Polynomial.X)) = toP1 Polynomial.X
    rw [hf_X, map_mul, hg_y]
    have hg_x2_inv : degTwoLocBwd hr (toH (xA - algebraMap k A r₂)) * degTwoLocBwd hr invH = 1 := by
      rw [← map_mul, hinvH, map_one]
    have hg_x2_val : degTwoLocBwd hr (toH (xA - algebraMap k A r₂)) =
        toP1 (Polynomial.C (r₂ - r₁)) * invP1 := by
      rw [toH.map_sub, (degTwoLocBwd hr).map_sub, hg_x, hg_C, hx2]
    have hu : IsUnit (degTwoLocBwd hr (toH (xA - algebraMap k A r₂))) :=
      isUnit_iff_exists_inv.mpr ⟨degTwoLocBwd hr invH, hg_x2_inv⟩
    apply hu.mul_left_cancel
    calc degTwoLocBwd hr (toH (xA - algebraMap k A r₂)) * (yVal * degTwoLocBwd hr invH)
        = yVal * (degTwoLocBwd hr (toH (xA - algebraMap k A r₂)) * degTwoLocBwd hr invH) := by ring
      _ = toP1 (Polynomial.C (r₂ - r₁)) * invP1 * toP1 Polynomial.X := by
          rw [hg_x2_inv, mul_one]; dsimp only [yVal]; rw [map_mul]; ring
      _ = degTwoLocBwd hr (toH (xA - algebraMap k A r₂)) * toP1 Polynomial.X := by rw [hg_x2_val]

lemma degTwoLocFwd_comp_bwd {k : Type u} [Field k] {r₁ r₂ : k} (hr : r₁ ≠ r₂) :
    (degTwoLocFwd hr).comp (degTwoLocBwd hr) =
      RingHom.id (Localization.Away
        (hyperellipticX (1 : k)
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) -
          algebraMap k
            (HyperellipticAffineRing (1 : k)
              ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) r₂)) := by
  let g_poly : Polynomial k := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
  let A := HyperellipticAffineRing (1 : k) g_poly
  let xA : A := hyperellipticX (1 : k) g_poly
  let yA : A := hyperellipticY (1 : k) g_poly
  let LocP1 := Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k)
  let LocH := Localization.Away (xA - algebraMap k A r₂)
  let toP1 : Polynomial k →+* LocP1 := algebraMap (Polynomial k) LocP1
  let toH : A →+* LocH := algebraMap A LocH
  let invP1 : LocP1 := IsLocalization.Away.invSelf (Polynomial.X ^ 2 - 1 : Polynomial k)
  let invH : LocH := IsLocalization.Away.invSelf (xA - algebraMap k A r₂)
  let xVal : LocP1 := toP1 (Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁) * invP1
  let yVal : LocP1 := toP1 (Polynomial.C (r₂ - r₁) * Polynomial.X) * invP1
  have hinvP1 : toP1 (Polynomial.X ^ 2 - 1) * invP1 = 1 :=
    IsLocalization.Away.mul_invSelf (Polynomial.X ^ 2 - 1 : Polynomial k)
  have hinvH : toH (xA - algebraMap k A r₂) * invH = 1 :=
    IsLocalization.Away.mul_invSelf (xA - algebraMap k A r₂)
  have hyA2 : yA ^ 2 = (xA - algebraMap k A r₁) * (xA - algebraMap k A r₂) := by
    rw [hyperellipticY_sq, Polynomial.C_1, one_mul, map_mul, map_sub, map_sub]
    rfl
  have hf_C : ∀ a : k, degTwoLocFwd hr (toP1 (Polynomial.C a)) = toH (algebraMap k A a) :=
    degTwoLocFwd_C hr
  have hf_X : degTwoLocFwd hr (toP1 Polynomial.X) = toH yA * invH := degTwoLocFwd_X hr
  have hf_T2 : degTwoLocFwd hr (toP1 (Polynomial.X ^ 2 - 1)) =
      toH (algebraMap k A (r₂ - r₁)) * invH := degTwoLocFwd_T2 hr
  have hg_C : ∀ a : k, degTwoLocBwd hr (toH (algebraMap k A a)) = toP1 (Polynomial.C a) :=
    degTwoLocBwd_C hr
  have hg_x : degTwoLocBwd hr (toH xA) = xVal := degTwoLocBwd_x hr
  have hg_y : degTwoLocBwd hr (toH yA) = yVal := degTwoLocBwd_y hr
  apply IsLocalization.ringHom_ext (Submonoid.powers (xA - algebraMap k A r₂))
  apply hyperellipticAffineRing_ringHom_ext (1 : k) g_poly
  · intro a
    change degTwoLocFwd hr (degTwoLocBwd hr (toH (algebraMap k A a))) = toH (algebraMap k A a)
    rw [hg_C, hf_C]
  · change degTwoLocFwd hr (degTwoLocBwd hr (toH xA)) = toH xA
    rw [hg_x]
    have hf_invP1 : degTwoLocFwd hr (toP1 (Polynomial.X ^ 2 - 1)) * degTwoLocFwd hr invP1 = 1 := by
      rw [← map_mul, hinvP1, map_one]
    have hu1 : IsUnit (degTwoLocFwd hr (toP1 (Polynomial.X ^ 2 - 1))) :=
      isUnit_iff_exists_inv.mpr ⟨degTwoLocFwd hr invP1, hf_invP1⟩
    have hu2 : IsUnit (toH (xA - algebraMap k A r₂)) :=
      isUnit_iff_exists_inv.mpr ⟨invH, hinvH⟩
    apply hu1.mul_left_cancel
    rw [mul_comm _ (toH xA)]
    apply hu2.mul_left_cancel
    have hsq : (toH yA * invH) ^ 2 = toH (xA - algebraMap k A r₁) * invH := by
      calc (toH yA * invH) ^ 2
          = toH (yA ^ 2) * invH ^ 2 := by rw [mul_pow, map_pow]
        _ = toH (xA - algebraMap k A r₁) * (toH (xA - algebraMap k A r₂) * invH) * invH := by
            rw [hyA2, map_mul]; ring
        _ = toH (xA - algebraMap k A r₁) * invH := by rw [hinvH, mul_one]
    calc toH (xA - algebraMap k A r₂) *
          (degTwoLocFwd hr (toP1 (Polynomial.X ^ 2 - 1)) * degTwoLocFwd hr xVal)
        = toH (xA - algebraMap k A r₂) *
            (degTwoLocFwd hr (toP1 (Polynomial.C r₂ * Polynomial.X ^ 2 - Polynomial.C r₁)) *
              (degTwoLocFwd hr (toP1 (Polynomial.X ^ 2 - 1)) * degTwoLocFwd hr invP1)) := by
            dsimp only [xVal]; rw [map_mul]; ring
      _ = toH (xA - algebraMap k A r₂) *
            (toH (algebraMap k A r₂) * (toH (xA - algebraMap k A r₁) * invH) -
              toH (algebraMap k A r₁)) := by
            rw [hf_invP1, mul_one, toP1.map_sub, toP1.map_mul, toP1.map_pow,
              (degTwoLocFwd hr).map_sub, (degTwoLocFwd hr).map_mul, (degTwoLocFwd hr).map_pow,
              hf_C r₂, hf_C r₁, hf_X, hsq]
      _ = toH (algebraMap k A r₂) * toH (xA - algebraMap k A r₁) *
            (toH (xA - algebraMap k A r₂) * invH) -
            toH (algebraMap k A r₁) * toH (xA - algebraMap k A r₂) := by ring
      _ = toH (algebraMap k A r₂) * (toH xA - toH (algebraMap k A r₁)) -
            toH (algebraMap k A r₁) * (toH xA - toH (algebraMap k A r₂)) := by
            rw [hinvH, mul_one, toH.map_sub, toH.map_sub]
      _ = (toH (algebraMap k A r₂) - toH (algebraMap k A r₁)) * toH xA := by ring
      _ = (toH (xA - algebraMap k A r₂) * invH) *
            toH (algebraMap k A (r₂ - r₁)) * toH xA := by
            rw [hinvH, one_mul, (algebraMap k A).map_sub, toH.map_sub]
      _ = toH (xA - algebraMap k A r₂) *
            (toH xA * degTwoLocFwd hr (toP1 (Polynomial.X ^ 2 - 1))) := by
            rw [hf_T2]; ring
  · change degTwoLocFwd hr (degTwoLocBwd hr (toH yA)) = toH yA
    rw [hg_y]
    have hf_invP1 : degTwoLocFwd hr (toP1 (Polynomial.X ^ 2 - 1)) * degTwoLocFwd hr invP1 = 1 := by
      rw [← map_mul, hinvP1, map_one]
    have hu1 : IsUnit (degTwoLocFwd hr (toP1 (Polynomial.X ^ 2 - 1))) :=
      isUnit_iff_exists_inv.mpr ⟨degTwoLocFwd hr invP1, hf_invP1⟩
    apply hu1.mul_left_cancel
    calc degTwoLocFwd hr (toP1 (Polynomial.X ^ 2 - 1)) * degTwoLocFwd hr yVal
        = degTwoLocFwd hr (toP1 (Polynomial.C (r₂ - r₁))) * degTwoLocFwd hr (toP1 Polynomial.X) *
            (degTwoLocFwd hr (toP1 (Polynomial.X ^ 2 - 1)) * degTwoLocFwd hr invP1) := by
            dsimp only [yVal]
            rw [(degTwoLocFwd hr).map_mul, toP1.map_mul, (degTwoLocFwd hr).map_mul]; ring
      _ = (toH (algebraMap k A (r₂ - r₁)) * invH) * toH yA := by
            rw [hf_invP1, mul_one, hf_C, hf_X]; ring
      _ = degTwoLocFwd hr (toP1 (Polynomial.X ^ 2 - 1)) * toH yA := by rw [hf_T2]

/-- Explicit ring isomorphism between `Localization.Away (X² - 1 : k[X])` and
`Localization.Away (x_A - r₂)` on `HyperellipticAffineRing 1 ((X - C r₁) * (X - C r₂))`
whenever `r₁ ≠ r₂`, given by `T ↦ y_A / (x_A - r₂)` and
`x_A ↦ (r₂ T² - r₁) / (T² - 1)`, `y_A ↦ (r₂ - r₁) T / (T² - 1)`. -/
def degTwoLocalizationEquiv {k : Type u} [Field k] {r₁ r₂ : k} (hr : r₁ ≠ r₂) :
    Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k) ≃+*
      Localization.Away
        (hyperellipticX (1 : k)
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) -
          algebraMap k
            (HyperellipticAffineRing (1 : k)
              ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) r₂) :=
  { toFun := degTwoLocFwd hr
    invFun := degTwoLocBwd hr
    left_inv := DFunLike.congr_fun (degTwoLocBwd_comp_fwd hr)
    right_inv := DFunLike.congr_fun (degTwoLocFwd_comp_bwd hr)
    map_mul' := (degTwoLocFwd hr).map_mul
    map_add' := (degTwoLocFwd hr).map_add }

/-- `degTwoLocalizationEquiv` commutes with the base field `k`. -/
lemma degTwoLocalizationEquiv_commutes {k : Type u} [Field k] {r₁ r₂ : k} (hr : r₁ ≠ r₂) (a : k) :
    degTwoLocalizationEquiv hr
        (algebraMap (Polynomial k) (Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k))
          (Polynomial.C a)) =
      algebraMap
        (HyperellipticAffineRing (1 : k)
          ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)))
        _
        (algebraMap k _ a) :=
  degTwoLocFwd_C hr a

/-! ## Section 4: Nontriviality Witnesses -/

/-- `Localization.Away (X² - 1 : k[X])` is nontrivial (witnessed by evaluation at `0`). -/
lemma nontrivial_away_T2_sub_one (k : Type u) [Field k] :
    Nontrivial (Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k)) := by
  have hunit : IsUnit (Polynomial.evalRingHom (0 : k) (Polynomial.X ^ 2 - 1)) := by
    simp [isUnit_iff_ne_zero]
  let φ : Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k) →+* k :=
    IsLocalization.Away.lift (Polynomial.X ^ 2 - 1 : Polynomial k) hunit
  refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
  have h := congrArg φ h10
  rw [map_one, map_zero] at h
  exact one_ne_zero h

/-- `Localization.Away (x_A - r₂)` on `HyperellipticAffineRing 1 ((X - C r₁) * (X - C r₂))`
is nontrivial over an algebraically closed field `k` (witnessed by `x_A = r₂ + 1`). -/
lemma nontrivial_away_hyperellipticX_sub {k : Type u} [Field k] [IsAlgClosed k] (r₁ r₂ : k) :
    Nontrivial (Localization.Away
      (hyperellipticX (1 : k)
          ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) -
        algebraMap k
          (HyperellipticAffineRing (1 : k)
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) r₂)) := by
  let g_poly : Polynomial k := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
  let A := HyperellipticAffineRing (1 : k) g_poly
  let xA : A := hyperellipticX (1 : k) g_poly
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq (r₂ + 1 - r₁) Nat.zero_lt_two
  let evX : Polynomial k →+* k := Polynomial.evalRingHom (r₂ + 1)
  let evY : Polynomial (Polynomial k) →+* k := Polynomial.eval₂RingHom evX y₀
  have hrel : evY (Polynomial.X ^ 2 - Polynomial.C (Polynomial.C (1 : k) * g_poly)) = 0 := by
    rw [map_sub, map_pow]
    change (Polynomial.eval₂ evX y₀ Polynomial.X) ^ 2 -
        Polynomial.eval₂ evX y₀ (Polynomial.C (Polynomial.C (1 : k) * g_poly)) = 0
    rw [Polynomial.eval₂_X, Polynomial.eval₂_C]
    simp only [evX, g_poly, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, one_mul, hy₀]
    ring
  let evA : A →+* k :=
    Ideal.Quotient.lift (hyperellipticIdeal (1 : k) g_poly) evY fun q hq => by
      rw [hyperellipticIdeal, Ideal.mem_span_singleton] at hq
      obtain ⟨r, rfl⟩ := hq
      rw [map_mul, hrel, zero_mul]
  have hunit : IsUnit (evA (xA - algebraMap k A r₂)) := by
    rw [map_sub]
    have hx : evA xA = r₂ + 1 := by
      change Ideal.Quotient.lift _ evY _ (Ideal.Quotient.mk _ (Polynomial.C Polynomial.X)) = r₂ + 1
      rw [Ideal.Quotient.lift_mk]
      change Polynomial.eval₂ evX y₀ (Polynomial.C Polynomial.X) = r₂ + 1
      rw [Polynomial.eval₂_C]
      exact Polynomial.eval_X
    have hc : evA (algebraMap k A r₂) = r₂ := by
      change Ideal.Quotient.lift _ evY _ (Ideal.Quotient.mk _ (Polynomial.C (Polynomial.C r₂))) = r₂
      rw [Ideal.Quotient.lift_mk]
      change Polynomial.eval₂ evX y₀ (Polynomial.C (Polynomial.C r₂)) = r₂
      rw [Polynomial.eval₂_C]
      exact Polynomial.eval_C
    rw [hx, hc, add_sub_cancel_left]
    exact isUnit_one
  let φ : Localization.Away (xA - algebraMap k A r₂) →+* k :=
    IsLocalization.Away.lift (xA - algebraMap k A r₂) hunit
  refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
  have h := congrArg φ h10
  rw [map_one, map_zero] at h
  exact one_ne_zero h

end SimplyBranched.Conductors.DDMM
