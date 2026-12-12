/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterModelP1Glue
public import SimplyBranched.Conductors.DDMM.QuadExtField
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# Affine Hyperelliptic Smoothness, Infinity Polynomial `g_inf`, and Dedekind Property

Proves for any field `k` with `(2 : k) ≠ 0`:
1. `smoothOfRelativeDimension_hyperellipticAffine`:
   `SmoothOfRelativeDimension 1 (Spec (HyperellipticAffineRing 1 h) ⟶ Spec k)` for ANY nonzero
   separable `h : k[X]` via `StandardEtalePair` on `D(2 y)` and `D(h'(x))`.
2. `hyperellipticInfPoly g`: the reversed polynomial `g_inf(U) = U^{2m} g(U⁻¹)` (`m = (deg g + 1) / 2`),
   proved nonzero, separable, and of positive degree whenever `g` is monic separable of degree `≥ 1`.
3. `hyperellipticAffineRing_isDedekindDomain`: `IsDedekindDomain (HyperellipticAffineRing 1 g)`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched
open scoped Polynomial

universe u

/-! ## Section 1: Smoothness of Relative Dimension 1 of Affine Hyperelliptic Charts -/

section AffineHyperellipticSmooth

variable {k : Type u} [Field k]

private lemma isStandardSmooth_poly_one :
    Algebra.IsStandardSmoothOfRelativeDimension 1 k k[X] := by
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 1 k (MvPolynomial (Fin 1) k) :=
    Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial_fin
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
    (MvPolynomial.uniqueAlgEquiv k (Fin 1))

private lemma isStandardSmooth_algebraMap_poly :
    RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap k k[X]) :=
  (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).mpr isStandardSmooth_poly_one

private lemma hyperelliptic_loc_twoY_standardSmooth (h : k[X]) :
    let R := HyperellipticAffineRing 1 h
    RingHom.IsStandardSmoothOfRelativeDimension 1
      ((algebraMap R (Localization.Away (2 * hyperellipticY 1 h : R))).comp (algebraMap k R)) := by
  intro R
  let y : R := hyperellipticY 1 h
  let S := Localization.Away (2 * y)
  let φ : k[X] →+* S := (algebraMap R S).comp (algebraMap k[X] R)
  let _ : Algebra k[X] S := φ.toAlgebra
  let P₁ : StandardEtalePair k[X] :=
    { f := Polynomial.X ^ 2 - Polynomial.C h
      monic_f := Polynomial.monic_X_pow_sub_C h (by norm_num)
      g := 2 * Polynomial.X
      cond := ⟨1, 0, 1, by simp; ring⟩ }
  have hmap : P₁.HasMap (algebraMap R S y) := by
    refine ⟨?_, ?_⟩
    · simp only [P₁, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      rw [← map_pow]
      change algebraMap R S (hyperellipticY 1 h ^ 2) - algebraMap R S (algebraMap k[X] R h) = 0
      rw [hyperellipticY_sq, map_one, one_mul, sub_self]
    · change IsUnit (Polynomial.aeval (algebraMap R S y) (2 * Polynomial.X))
      rw [map_mul, map_ofNat, Polynomial.aeval_X, ← map_ofNat (algebraMap R S) 2, ← map_mul]
      exact IsLocalization.Away.algebraMap_isUnit (2 * y)
  let fwd : P₁.Ring →ₐ[k[X]] S := P₁.lift (algebraMap R S y) hmap
  have hPX_sq : P₁.X ^ 2 = algebraMap k[X] P₁.Ring (Polynomial.C 1 * h) := by
    have h0 := P₁.hasMap_X.1
    simp only [P₁, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    rw [map_one, one_mul]; exact sub_eq_zero.mp h0
  let liftR : R →ₐ[k[X]] P₁.Ring := hyperellipticLift 1 h P₁.X hPX_sq
  have h2y_unit : IsUnit (liftR (2 * y)) := by
    have hu := P₁.hasMap_X.2
    simp only [P₁, map_mul, map_ofNat, Polynomial.aeval_X] at hu
    rw [map_mul, map_ofNat liftR 2]
    change IsUnit (2 * liftR (hyperellipticY 1 h))
    rw [hyperellipticLift_Y]
    exact hu
  let invRing : S →+* P₁.Ring := IsLocalization.Away.lift (2 * y) h2y_unit
  let inv : S →ₐ[k[X]] P₁.Ring :=
    { toRingHom := invRing
      commutes' := fun p => by
        change invRing (algebraMap R S (algebraMap k[X] R p)) = algebraMap k[X] P₁.Ring p
        dsimp only [invRing]
        rw [IsLocalization.Away.lift_eq]
        exact liftR.commutes p }
  let e : P₁.Ring ≃ₐ[k[X]] S :=
    AlgEquiv.ofAlgHom fwd inv
      (by
        apply AlgHom.ext; intro s
        obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (2 * y)) s
        have hmul : ∀ z : R, fwd (inv (algebraMap R S z)) = algebraMap R S z := fun z => by
          change fwd (invRing (algebraMap R S z)) = algebraMap R S z
          dsimp only [invRing]
          rw [IsLocalization.Away.lift_eq]
          change fwd (liftR z) = algebraMap R S z
          obtain ⟨p, q, rfl⟩ := hyperelliptic_span 1 h z
          change fwd (liftR (algebraMap k[X] R p + algebraMap k[X] R q * hyperellipticY 1 h)) =
            algebraMap R S (algebraMap k[X] R p + algebraMap k[X] R q * hyperellipticY 1 h)
          rw [map_add, map_mul, map_add, map_mul, map_add, map_mul]
          have hly : liftR (hyperellipticY 1 h) = P₁.X := hyperellipticLift_Y 1 h P₁.X hPX_sq
          have hfy : fwd P₁.X = algebraMap R S y := P₁.lift_X _ _
          rw [liftR.commutes, liftR.commutes, fwd.commutes, fwd.commutes, hly, hfy]; rfl
        have hmk : IsLocalization.mk' S r m * algebraMap R S m =
            algebraMap R S r := IsLocalization.mk'_spec S r m
        have hu : IsUnit (algebraMap R S m) := IsLocalization.map_units S m
        apply hu.mul_right_cancel
        change fwd (inv (IsLocalization.mk' S r m)) * algebraMap R S m =
          IsLocalization.mk' S r m * algebraMap R S m
        rw [hmk]
        conv_lhs => rw [← hmul m]
        rw [← map_mul, ← map_mul, hmk, hmul r])
      (P₁.hom_ext (by
        change inv (fwd P₁.X) = P₁.X
        rw [show fwd P₁.X = algebraMap R S y from P₁.lift_X _ _]
        change invRing (algebraMap R S y) = P₁.X
        dsimp only [invRing]
        rw [IsLocalization.Away.lift_eq]; exact hyperellipticLift_Y 1 h P₁.X hPX_sq))
  have _ : Algebra.IsStandardEtale k[X] S := Algebra.IsStandardEtale.of_equiv e
  have _ : Algebra.Etale k[X] S := inferInstance
  have h0 : RingHom.IsStandardSmoothOfRelativeDimension 0 φ :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  have hcomp : φ.comp (algebraMap k k[X]) = (algebraMap R S).comp (algebraMap k R) :=
    RingHom.ext fun c => by rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.algebraMap_eq]; rfl
  rw [← hcomp]
  simpa only [zero_add] using h0.comp isStandardSmooth_algebraMap_poly

private lemma hyperelliptic_loc_deriv_standardSmooth (h : k[X]) (hh_deg : 1 ≤ h.natDegree) :
    let R := HyperellipticAffineRing 1 h
    let hd : R := algebraMap k[X] R h.derivative
    RingHom.IsStandardSmoothOfRelativeDimension 1
      ((algebraMap R (Localization.Away hd)).comp (algebraMap k R)) := by
  intro R hd
  let S := Localization.Away hd
  have ha_ne : h.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr fun h0 => by rw [h0, Polynomial.natDegree_zero] at hh_deg; omega
  let a : k := h.leadingCoeff
  let yMap : k[X] →+* R := Polynomial.eval₂RingHom (algebraMap k R) (hyperellipticY 1 h)
  have hyC : ∀ c : k, yMap (Polynomial.C c) = algebraMap k R c := fun c => by simp [yMap]
  have hyX : yMap Polynomial.X = hyperellipticY 1 h := by simp [yMap]
  let φ : k[X] →+* S := (algebraMap R S).comp yMap
  let _ : Algebra k[X] S := φ.toAlgebra
  have hφC : φ.comp (algebraMap k k[X]) = (algebraMap R S).comp (algebraMap k R) :=
    RingHom.ext fun c => by
      rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.algebraMap_eq]
      change algebraMap R S (yMap (Polynomial.C c)) = algebraMap R S (algebraMap k R c)
      simp [yMap]
  let f₂ : (k[X])[X] :=
    (Polynomial.C a⁻¹ * h).map Polynomial.C - Polynomial.C (Polynomial.C a⁻¹ * Polynomial.X ^ 2)
  have hf₂_mon : f₂.Monic := by
    have hm1 : (Polynomial.C a⁻¹ * h).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ ha_ne]
    have hm2 : ((Polynomial.C a⁻¹ * h).map Polynomial.C).Monic := hm1.map Polynomial.C
    have hdeg1 : ((Polynomial.C a⁻¹ * h).map Polynomial.C).natDegree = h.natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective,
        Polynomial.natDegree_C_mul (inv_ne_zero ha_ne)]
    refine Polynomial.Monic.sub_of_left hm2 ?_
    calc (Polynomial.C (Polynomial.C a⁻¹ * Polynomial.X ^ 2)).degree
        ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
      _ < ((Polynomial.C a⁻¹ * h).map Polynomial.C).degree := by
        rw [Polynomial.degree_eq_natDegree hm2.ne_zero, hdeg1]
        exact_mod_cast (by omega : 0 < h.natDegree)
  have hf₂_deriv : f₂.derivative = (Polynomial.C a⁻¹ * h.derivative).map Polynomial.C := by
    dsimp only [f₂]
    rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_map,
      Polynomial.derivative_C_mul]
  let P₂ : StandardEtalePair k[X] :=
    { f := f₂
      monic_f := hf₂_mon
      g := h.derivative.map Polynomial.C
      cond := ⟨Polynomial.C (Polynomial.C a), 0, 1, by
        rw [hf₂_deriv, mul_zero, add_zero, pow_one, Polynomial.map_mul, Polynomial.map_C,
          mul_comm _ (Polynomial.C (Polynomial.C a)), ← mul_assoc, ← Polynomial.C_mul,
          ← Polynomial.C_mul, mul_inv_cancel₀ ha_ne, map_one, map_one, one_mul]⟩ }
  have haeval_S : ∀ p : k[X],
      Polynomial.aeval (R := k[X]) (algebraMap R S (hyperellipticX 1 h)) (p.map Polynomial.C) =
        algebraMap R S (algebraMap k[X] R p) := fun p => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    change Polynomial.eval₂ (φ.comp Polynomial.C) (algebraMap R S (hyperellipticX 1 h)) p = _
    have hφC' : φ.comp Polynomial.C = (algebraMap R S).comp (algebraMap k R) :=
      RingHom.ext fun c => by
        change algebraMap R S (yMap (Polynomial.C c)) = algebraMap R S (algebraMap k R c)
        simp [yMap]
    rw [hφC']
    induction p using Polynomial.induction_on' with
    | add u v hu hv => rw [Polynomial.eval₂_add, map_add, map_add, hu, hv]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, map_mul, map_pow, map_mul, map_pow]
      rfl
  have hmap : P₂.HasMap (algebraMap R S (hyperellipticX 1 h)) := by
    refine ⟨?_, ?_⟩
    · dsimp only [P₂, f₂]
      rw [map_sub, haeval_S, Polynomial.aeval_C]
      have hy_eq : algebraMap k[X] S (Polynomial.C a⁻¹ * Polynomial.X ^ 2) =
          algebraMap R S (algebraMap k[X] R (Polynomial.C a⁻¹ * h)) := by
        change algebraMap R S (yMap (Polynomial.C a⁻¹ * Polynomial.X ^ 2)) = _
        congr 1
        rw [map_mul, map_pow, hyC, hyX, hyperellipticY_sq, map_one, one_mul, map_mul]; rfl
      rw [hy_eq, sub_self]
    · dsimp only [P₂]
      rw [haeval_S]
      exact IsLocalization.Away.algebraMap_isUnit hd
  let fwd : P₂.Ring →ₐ[k[X]] S := P₂.lift (algebraMap R S (hyperellipticX 1 h)) hmap
  let yP₂ : P₂.Ring := algebraMap k[X] P₂.Ring Polynomial.X
  let kToP₂ : k →+* P₂.Ring := (algebraMap k[X] P₂.Ring).comp Polynomial.C
  let xMap : k[X] →+* P₂.Ring := Polynomial.eval₂RingHom kToP₂ P₂.X
  have hxC : ∀ c : k, xMap (Polynomial.C c) = kToP₂ c := fun c => by simp [xMap]
  have haeval_P₂ : ∀ p : k[X],
      Polynomial.aeval (R := k[X]) P₂.X (p.map Polynomial.C) = xMap p := fun p => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
  have hY_sq : yP₂ ^ 2 = xMap (Polynomial.C 1 * h) := by
    have h0 : Polynomial.aeval (R := k[X]) P₂.X
        ((Polynomial.C a⁻¹ * h).map Polynomial.C - Polynomial.C (Polynomial.C a⁻¹ * Polynomial.X ^ 2)) = 0 :=
      P₂.hasMap_X.1
    rw [map_sub, haeval_P₂, Polynomial.aeval_C, map_mul, map_mul, map_pow, sub_eq_zero, hxC] at h0
    change kToP₂ a⁻¹ * xMap h = kToP₂ a⁻¹ * yP₂ ^ 2 at h0
    have h1 := congrArg (fun z => kToP₂ a * z) h0
    rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha_ne, map_one, one_mul, one_mul] at h1
    rw [map_mul, hxC, map_one, one_mul]
    exact h1.symm
  let φR : (k[X])[X] →+* P₂.Ring := Polynomial.eval₂RingHom xMap yP₂
  let liftR : R →+* P₂.Ring :=
    Ideal.Quotient.lift (hyperellipticIdeal 1 h) φR (by
      intro q hq
      rw [hyperellipticIdeal, Ideal.mem_span_singleton] at hq
      obtain ⟨r, rfl⟩ := hq
      rw [map_mul, show φR (Polynomial.X ^ 2 - Polynomial.C (Polynomial.C 1 * h)) = 0 by
        simp [φR, hY_sq], zero_mul])
  have hliftR_poly : ∀ p : k[X], liftR (algebraMap k[X] R p) = xMap p := fun p => by
    change Ideal.Quotient.lift _ φR _ (Ideal.Quotient.mk _ (Polynomial.C p)) = _; simp [φR]
  have hliftR_Y : liftR (hyperellipticY 1 h) = yP₂ := by
    change Ideal.Quotient.lift _ φR _ (Ideal.Quotient.mk _ Polynomial.X) = _; simp [φR]
  have hliftR_X : liftR (hyperellipticX 1 h) = P₂.X := by
    change liftR (algebraMap k[X] R Polynomial.X) = _; rw [hliftR_poly]; simp [xMap]
  have hliftR_k : ∀ c : k, liftR (algebraMap k R c) = kToP₂ c := fun c => by
    change liftR (algebraMap k[X] R (Polynomial.C c)) = _; rw [hliftR_poly, hxC]
  have hhd_unit : IsUnit (liftR hd) := by
    dsimp only [hd]; rw [hliftR_poly, ← haeval_P₂]; exact P₂.hasMap_X.2
  let invRing : S →+* P₂.Ring := IsLocalization.Away.lift hd hhd_unit
  let inv : S →ₐ[k[X]] P₂.Ring :=
    { toRingHom := invRing
      commutes' := fun q => by
        change invRing (algebraMap R S (yMap q)) = algebraMap k[X] P₂.Ring q
        dsimp only [invRing]
        rw [IsLocalization.Away.lift_eq]
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
            map_mul, map_pow, hyC, hyX, hliftR_k, hliftR_Y]; rfl }
  have hfwd_y : fwd yP₂ = algebraMap R S (hyperellipticY 1 h) := by
    change fwd (algebraMap k[X] P₂.Ring Polynomial.X) = _
    rw [fwd.commutes]
    change algebraMap R S (yMap Polynomial.X) = _
    simp [yMap]
  have hfwd_k : ∀ c : k, fwd (kToP₂ c) = algebraMap R S (algebraMap k R c) := fun c => by
    change fwd (algebraMap k[X] P₂.Ring (Polynomial.C c)) = _
    rw [fwd.commutes]
    change algebraMap R S (yMap (Polynomial.C c)) = _
    simp [yMap]
  have hfwd_x : ∀ p : k[X], fwd (xMap p) = algebraMap R S (algebraMap k[X] R p) := fun p => by
    induction p using Polynomial.induction_on' with
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    | monomial j c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        map_mul, map_pow, map_mul, map_pow]
      have hX : fwd P₂.X = algebraMap R S (hyperellipticX 1 h) := P₂.lift_X _ _
      rw [hxC, show xMap Polynomial.X = P₂.X by simp [xMap], hfwd_k, hX]; rfl
  let e : P₂.Ring ≃ₐ[k[X]] S :=
    AlgEquiv.ofAlgHom fwd inv
      (by
        apply AlgHom.ext; intro s
        obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers hd) s
        have hmul : ∀ z : R, fwd (inv (algebraMap R S z)) = algebraMap R S z := fun z => by
          change fwd (invRing (algebraMap R S z)) = algebraMap R S z
          dsimp only [invRing]; rw [IsLocalization.Away.lift_eq]
          obtain ⟨p, q, rfl⟩ := hyperelliptic_span 1 h z
          change fwd (liftR (algebraMap k[X] R p + algebraMap k[X] R q * hyperellipticY 1 h)) =
            algebraMap R S (algebraMap k[X] R p + algebraMap k[X] R q * hyperellipticY 1 h)
          rw [map_add, map_mul, map_add, map_mul, map_add, map_mul,
            hliftR_poly, hliftR_poly, hliftR_Y, hfwd_x, hfwd_x, hfwd_y]
        have hmk : IsLocalization.mk' S r m * algebraMap R S m =
            algebraMap R S r := IsLocalization.mk'_spec S r m
        have hu : IsUnit (algebraMap R S m) := IsLocalization.map_units S m
        apply hu.mul_right_cancel
        change fwd (inv (IsLocalization.mk' S r m)) * algebraMap R S m =
          IsLocalization.mk' S r m * algebraMap R S m
        rw [hmk]
        conv_lhs => rw [← hmul m]
        rw [← map_mul, ← map_mul, hmk, hmul r])
      (P₂.hom_ext (by
        change inv (fwd P₂.X) = P₂.X
        rw [show fwd P₂.X = algebraMap R S (hyperellipticX 1 h) from P₂.lift_X _ _]
        change invRing (algebraMap R S (hyperellipticX 1 h)) = P₂.X
        dsimp only [invRing]
        rw [IsLocalization.Away.lift_eq, hliftR_X]))
  have _ : Algebra.IsStandardEtale k[X] S := Algebra.IsStandardEtale.of_equiv e
  have _ : Algebra.Etale k[X] S := inferInstance
  have h0 : RingHom.IsStandardSmoothOfRelativeDimension 0 φ :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  rw [← hφC]
  simpa only [zero_add] using h0.comp isStandardSmooth_algebraMap_poly

/-- Every affine hyperelliptic curve `Spec (k[x][y]/(y² - h(x)))` with `h ≠ 0` separable and
`char k ≠ 2` is smooth of relative dimension `1` over `Spec k`. -/
theorem smoothOfRelativeDimension_hyperellipticAffine (h2 : (2 : k) ≠ 0) (h : k[X])
    (hh_ne : h ≠ 0) (hh_sep : h.Separable) :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap k (HyperellipticAffineRing 1 h)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  let R := HyperellipticAffineRing 1 h
  let y : R := hyperellipticY 1 h
  let hd : R := algebraMap k[X] R h.derivative
  by_cases hdeg0 : h.natDegree = 0
  · refine ⟨{2 * y}, ?_, fun t ht => ?_⟩
    · rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
      have hc_eq : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0_ne : h.coeff 0 ≠ 0 := fun h0 => hh_ne (by rw [hc_eq, h0, map_zero])
      have h4_ne : (4 : k) ≠ 0 := fun h4 => h2 (mul_self_eq_zero.mp (by linear_combination h4))
      refine ⟨algebraMap k R ((4 * h.coeff 0)⁻¹) * (2 * y), ?_⟩
      have hysq : y ^ 2 = algebraMap k R (h.coeff 0) := by
        rw [hyperellipticY_sq, map_one, one_mul]
        exact congrArg (algebraMap k[X] R) hc_eq
      calc 1 = algebraMap k R ((4 * h.coeff 0)⁻¹ * (4 * h.coeff 0)) := by
              rw [inv_mul_cancel₀ (mul_ne_zero h4_ne hc0_ne), map_one]
        _ = algebraMap k R ((4 * h.coeff 0)⁻¹) * (4 * y ^ 2) := by
              rw [map_mul, map_mul, map_ofNat (algebraMap k R) 4, hysq]
        _ = 2 * y * (algebraMap k R ((4 * h.coeff 0)⁻¹) * (2 * y)) := by ring
    · rw [Set.mem_singleton_iff.mp ht]
      exact hyperelliptic_loc_twoY_standardSmooth h
  · refine ⟨{2 * y, hd}, ?_, fun t ht => ?_⟩
    · rw [Ideal.eq_top_iff_one]
      obtain ⟨u, v, huv⟩ := hh_sep
      have h1 : algebraMap k[X] R u * y ^ 2 + algebraMap k[X] R v * hd = 1 := by
        rw [hyperellipticY_sq, map_one, one_mul, ← map_mul, ← map_mul, ← map_add, huv, map_one]
      have h4_ne : (4 : k) ≠ 0 := fun h4 => h2 (mul_self_eq_zero.mp (by linear_combination h4))
      have h2y_mem : 2 * y ∈ Ideal.span ({2 * y, hd} : Set R) := Ideal.subset_span (Set.mem_insert _ _)
      have hd_mem : hd ∈ Ideal.span ({2 * y, hd} : Set R) :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hysq_mem : y ^ 2 ∈ Ideal.span ({2 * y, hd} : Set R) := by
        have : y ^ 2 = (algebraMap k R (4 : k)⁻¹ * (2 * y)) * (2 * y) := by
          have h4inv : (4 : R) * algebraMap k R (4 : k)⁻¹ = 1 := by
            rw [← map_ofNat (algebraMap k R) 4, ← map_mul, mul_inv_cancel₀ h4_ne, map_one]
          linear_combination -y ^ 2 * h4inv
        rw [this]; exact Ideal.mul_mem_left _ _ h2y_mem
      rw [← h1]
      exact add_mem (Ideal.mul_mem_left _ _ hysq_mem) (Ideal.mul_mem_left _ _ hd_mem)
    · rcases ht with rfl | rfl
      · exact hyperelliptic_loc_twoY_standardSmooth h
      · exact hyperelliptic_loc_deriv_standardSmooth h (Nat.pos_of_ne_zero hdeg0)

end AffineHyperellipticSmooth

/-! ## Section 2: Reversed Polynomial `g_inf` at `∞` and Dedekind Property -/

section HyperellipticInfPoly

variable {k : Type u} [Field k]

private lemma polyEquivP1A1Ring_coe (p : k[X]) :
    ((polyEquivP1A1Ring k p : p1A1Ring k) : RatFunc k) = algebraMap k[X] (RatFunc k) p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, Subalgebra.coe_add, map_add, ha, hb]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul,
      Subalgebra.coe_pow, map_mul, map_pow, polyEquivP1A1Ring_X,
      ← Polynomial.algebraMap_eq, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply k k[X] (RatFunc k) c]
    rfl

private lemma polyEquivP1InfRing_coe (p : k[X]) :
    ((polyEquivP1InfRing k p : p1InfRing k) : RatFunc k) =
      Polynomial.aeval ((ratX k)⁻¹) p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, Subalgebra.coe_add, map_add, ha, hb]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul,
      Subalgebra.coe_pow, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      polyEquivP1InfRing_X, ← Polynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl

/-- Even ceiling half-degree `m = (deg g + 1) / 2` so `2m ∈ {deg g, deg g + 1}`. -/
def halfDegCeil (g : k[X]) : ℕ := (g.natDegree + 1) / 2

lemma two_mul_halfDegCeil_ge (g : k[X]) : g.natDegree ≤ 2 * halfDegCeil g := by
  dsimp only [halfDegCeil]; omega

lemma two_mul_halfDegCeil_le (g : k[X]) : 2 * halfDegCeil g ≤ g.natDegree + 1 := by
  dsimp only [halfDegCeil]; omega

/-- Polynomial `g_inf(U) = U^{2m} g(U⁻¹)` defining the affine chart at `∞` of `y² = g(x)`. -/
def hyperellipticInfPoly (g : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (2 * halfDegCeil g + 1),
    Polynomial.C (g.coeff i) * Polynomial.X ^ (2 * halfDegCeil g - i)

lemma hyperellipticInfPoly_coeff (g : k[X]) (d : ℕ) :
    (hyperellipticInfPoly g).coeff d =
      if d ≤ 2 * halfDegCeil g then g.coeff (2 * halfDegCeil g - d) else 0 := by
  dsimp only [hyperellipticInfPoly]
  rw [Polynomial.finsetSum_coeff]
  by_cases hd : d ≤ 2 * halfDegCeil g
  · rw [ite_eq_left hd, Finset.sum_eq_single (2 * halfDegCeil g - d)]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left (by omega)]
    · intro i hi hne
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by rw [Finset.mem_range] at hi; omega)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hd]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

lemma hyperellipticInfPoly_ne_zero {g : k[X]} (hg_mon : g.Monic) :
    hyperellipticInfPoly g ≠ 0 := by
  intro h0
  have hle := two_mul_halfDegCeil_ge g
  have hc := congrArg (fun p : k[X] => p.coeff (2 * halfDegCeil g - g.natDegree)) h0
  rw [hyperellipticInfPoly_coeff, ite_eq_left (by omega),
    show 2 * halfDegCeil g - (2 * halfDegCeil g - g.natDegree) = g.natDegree by omega,
    Polynomial.coeff_natDegree, hg_mon.leadingCoeff, Polynomial.coeff_zero] at hc
  exact one_ne_zero hc

lemma hyperellipticInfPoly_natDegree_pos {g : k[X]} (_hg_mon : g.Monic) (hg_sep : g.Separable)
    (hg_deg : 1 ≤ g.natDegree) : 1 ≤ (hyperellipticInfPoly g).natDegree := by
  by_contra hlt
  have h0 : (hyperellipticInfPoly g).natDegree = 0 := by omega
  have hge := two_mul_halfDegCeil_ge g
  have hcoeff_zero : ∀ i < 2 * halfDegCeil g, g.coeff i = 0 := fun i hi => by
    have hc : (hyperellipticInfPoly g).coeff (2 * halfDegCeil g - i) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hyperellipticInfPoly_coeff, ite_eq_left (by omega),
      show 2 * halfDegCeil g - (2 * halfDegCeil g - i) = i by omega] at hc
    exact hc
  have h2m_ge2 : 2 ≤ 2 * halfDegCeil g := by dsimp [halfDegCeil]; omega
  have hX2_dvd : Polynomial.X ^ 2 ∣ g := Polynomial.X_pow_dvd_iff.mpr fun d hd => hcoeff_zero d (by omega)
  have hX_dvd_g : Polynomial.X ∣ g := dvd_trans (dvd_pow_self _ (by norm_num)) hX2_dvd
  have hX_dvd_dg : Polynomial.X ∣ g.derivative := by
    obtain ⟨q, rfl⟩ := hX2_dvd
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
    have hX_pow : Polynomial.X ∣ (Polynomial.X : k[X]) ^ (2 - 1) := by simp
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hX_pow _) _)
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by norm_num)) _)
  obtain ⟨u, v, huv⟩ := hg_sep
  have hX_dvd_1 : Polynomial.X ∣ (1 : k[X]) := by
    rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hX_dvd_g _) (dvd_mul_of_dvd_right hX_dvd_dg _)
  exact Polynomial.not_isUnit_X (isUnit_of_dvd_one hX_dvd_1)

lemma hyperellipticInfPoly_eval_inv {g : k[X]} :
    Polynomial.aeval ((ratX k)⁻¹) (hyperellipticInfPoly g) =
      ((ratX k)⁻¹) ^ (2 * halfDegCeil g) * fRat 1 g := by
  have hx0 : ratX k ≠ 0 := ratX_ne_zero k
  have hg_sum : Polynomial.aeval (ratX k) g =
      ∑ i ∈ Finset.range (2 * halfDegCeil g + 1),
        Polynomial.aeval (ratX k) (Polynomial.C (g.coeff i) * Polynomial.X ^ i) := by
    rw [← map_sum, ← Polynomial.as_sum_range_C_mul_X_pow' g (n := 2 * halfDegCeil g + 1)
      (by have := two_mul_halfDegCeil_ge g; omega)]
  dsimp only [hyperellipticInfPoly, fRat]
  rw [map_one, one_mul, map_sum, hg_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ 2 * halfDegCeil g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  have hpow : (ratX k)⁻¹ ^ (2 * halfDegCeil g) * (ratX k) ^ i = (ratX k)⁻¹ ^ (2 * halfDegCeil g - i) := by
    have hsplit : 2 * halfDegCeil g = (2 * halfDegCeil g - i) + i := by omega
    conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, mul_one]
  rw [← mul_assoc, mul_comm ((ratX k)⁻¹ ^ _), mul_assoc, hpow]

/-- `hyperellipticInfPoly g` is separable whenever `g` is monic separable of degree `≥ 1`. -/
lemma hyperellipticInfPoly_separable {g : k[X]} (hg_mon : g.Monic) (hg_sep : g.Separable)
    (_hg_deg : 1 ≤ g.natDegree) : (hyperellipticInfPoly g).Separable := by
  classical
  let Kbar := AlgebraicClosure k
  rw [← Polynomial.separable_map (algebraMap k Kbar)]
  let gK : Kbar[X] := g.map (algebraMap k Kbar)
  have hgK_mon : gK.Monic := hg_mon.map _
  have hgK_sep : gK.Separable := hg_sep.map
  have hgK_deg : gK.natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap k Kbar).injective g
  have hmap_inf : (hyperellipticInfPoly g).map (algebraMap k Kbar) = hyperellipticInfPoly gK := by
    ext d
    rw [Polynomial.coeff_map, hyperellipticInfPoly_coeff, hyperellipticInfPoly_coeff]
    have hm : halfDegCeil gK = halfDegCeil g := by dsimp [halfDegCeil]; rw [hgK_deg]
    rw [hm]
    split_ifs <;> simp [gK]
  rw [hmap_inf]
  let R : Finset Kbar := gK.roots.toFinset
  have hnodup : gK.roots.Nodup := Polynomial.nodup_roots hgK_sep
  have hgK_prod : gK = ∏ α ∈ R, (Polynomial.X - Polynomial.C α) := by
    rw [Finset.prod_eq_multiset_prod]
    have hval : R.val = gK.roots := by
      dsimp only [R]; rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    rw [hval]
    exact (IsAlgClosed.splits gK).eq_prod_roots_of_monic hgK_mon
  have hRcard : R.card = gK.natDegree := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup,
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits gK)]
  let e : ℕ := 2 * halfDegCeil gK - gK.natDegree
  have he_le : e ≤ 1 := by have := two_mul_halfDegCeil_le gK; omega
  have hfac : hyperellipticInfPoly gK =
      Polynomial.X ^ e * ∏ α ∈ R, (1 - Polynomial.C α * Polynomial.X) := by
    apply (polyEquivP1InfRing Kbar).injective
    apply Subtype.ext
    rw [polyEquivP1InfRing_coe, polyEquivP1InfRing_coe, hyperellipticInfPoly_eval_inv,
      map_mul, map_pow, Polynomial.aeval_X, map_prod]
    have hsplit : 2 * halfDegCeil gK = e + R.card := by
      have := two_mul_halfDegCeil_ge gK; rw [hRcard]; dsimp only [e]; omega
    rw [hsplit]
    dsimp only [fRat]
    rw [map_one, one_mul, hgK_prod, map_prod, pow_add, mul_assoc, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun α _ => ?_
    rw [map_sub, map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Polynomial.aeval_C, Polynomial.aeval_X, mul_sub, inv_mul_cancel₀ (ratX_ne_zero Kbar),
      mul_comm (ratX Kbar)⁻¹]
  rw [hfac]
  have hXe_sep : (Polynomial.X ^ e : Kbar[X]).Separable := by
    rcases (show e = 0 ∨ e = 1 by omega) with he | he
    · rw [he, pow_zero]; exact Polynomial.separable_one
    · rw [he, pow_one]; exact Polynomial.separable_X
  have hfac_sep : ∀ α ∈ R, (1 - Polynomial.C α * Polynomial.X : Kbar[X]).Separable := fun α _ => by
    by_cases hα : α = 0
    · rw [hα, map_zero, zero_mul, sub_zero]; exact Polynomial.separable_one
    · refine ⟨0, Polynomial.C (-α⁻¹), ?_⟩
      rw [zero_mul, zero_add, Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X, mul_one, mul_neg, ← Polynomial.C_mul, neg_mul,
        inv_mul_cancel₀ hα, map_neg, neg_neg, map_one]
  have hpair_cop : ∀ α ∈ R, ∀ β ∈ R, α ≠ β →
      IsCoprime (1 - Polynomial.C α * Polynomial.X : Kbar[X]) (1 - Polynomial.C β * Polynomial.X) := by
    intro α _ β _ hne
    have hba : β - α ≠ 0 := sub_ne_zero.mpr hne.symm
    refine ⟨Polynomial.C ((β - α)⁻¹ * β), Polynomial.C (-((β - α)⁻¹ * α)), ?_⟩
    calc Polynomial.C ((β - α)⁻¹ * β) * (1 - Polynomial.C α * Polynomial.X) +
          Polynomial.C (-((β - α)⁻¹ * α)) * (1 - Polynomial.C β * Polynomial.X)
        = Polynomial.C ((β - α)⁻¹ * (β - α)) := by
          simp only [map_mul, map_neg, map_sub]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hba, map_one]
  have hprod_sep : (∏ α ∈ R, (1 - Polynomial.C α * Polynomial.X : Kbar[X])).Separable :=
    Polynomial.separable_prod' hpair_cop hfac_sep
  have hcop_Xe : IsCoprime (Polynomial.X ^ e : Kbar[X])
      (∏ α ∈ R, (1 - Polynomial.C α * Polynomial.X : Kbar[X])) :=
    IsCoprime.prod_right fun α _ => by
      have hc : IsCoprime (Polynomial.X : Kbar[X]) (1 - Polynomial.C α * Polynomial.X) :=
        ⟨Polynomial.C α, 1, by ring⟩
      exact hc.pow_left
  exact hXe_sep.mul hprod_sep hcop_Xe

private lemma isFractionRing_p1A1Ring : IsFractionRing (p1A1Ring k) (RatFunc k) :=
  IsFractionRing.of_ringEquiv_left (polyEquivP1A1Ring k).symm.toRingEquiv fun x => by
    rw [← polyEquivP1A1Ring_coe]
    change (x : RatFunc k) = ((polyEquivP1A1Ring k ((polyEquivP1A1Ring k).symm x) : p1A1Ring k) : RatFunc k)
    rw [AlgEquiv.apply_symm_apply]

private lemma isPrincipalIdealRing_p1A1Ring : IsPrincipalIdealRing (p1A1Ring k) :=
  IsPrincipalIdealRing.of_surjective (polyEquivP1A1Ring k).toRingHom (polyEquivP1A1Ring k).surjective

private lemma isSeparable_quadExtRatFunc (h2 : (2 : k) ≠ 0) {g : k[X]}
    (hg_mon : g.Monic) (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree) :
    let _ : Field (QuadExt (RatFunc k) (fRat 1 g)) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
    Algebra.IsSeparable (RatFunc k) (QuadExt (RatFunc k) (fRat 1 g)) := by
  intro _
  refine ⟨fun x => ?_⟩
  let Q : (RatFunc k)[X] := Polynomial.X ^ 2 - Polynomial.C (2 * x.fst) * Polynomial.X +
    Polynomial.C (x.fst ^ 2 - fRat 1 g * x.snd ^ 2)
  have hQ0 : Polynomial.aeval x Q = 0 := by
    dsimp only [Q]; ext <;> simp [sq] <;> ring
  have hdvd : minpoly (RatFunc k) x ∣ Q := minpoly.dvd _ _ hQ0
  by_cases hxs : x.snd = 0
  · have hx_in : x = algebraMap (RatFunc k) _ x.fst := by ext <;> simp [hxs]
    rw [hx_in]; exact isSeparable_algebraMap x.fst
  · have hQ_sep : Q.Separable := by
      have h2r : (2 : RatFunc k) ≠ 0 := by
        intro h0
        exact h2 ((algebraMap k (RatFunc k)).injective (by rw [map_ofNat, map_zero]; exact h0))
      have hdisc : Q.derivative = Polynomial.C (2 : RatFunc k) * (Polynomial.X - Polynomial.C x.fst) := by
        dsimp only [Q]
        rw [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_C, add_zero,
          Polynomial.derivative_X_pow, Polynomial.derivative_C_mul_X, show (2 : ℕ) - 1 = 1 from rfl,
          pow_one, Nat.cast_ofNat, map_mul, map_ofNat]
        ring
      have hrem : Q = (Polynomial.X - Polynomial.C x.fst) ^ 2 - Polynomial.C (fRat 1 g * x.snd ^ 2) := by
        dsimp only [Q]; simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
      have hne : fRat 1 g * x.snd ^ 2 ≠ 0 :=
        mul_ne_zero (fun h0 => not_isSquare_fRat one_ne_zero hg_mon hg_sep hg_deg (h0 ▸ ⟨0, by simp⟩))
          (pow_ne_zero 2 hxs)
      refine ⟨-Polynomial.C (fRat 1 g * x.snd ^ 2)⁻¹,
        Polynomial.C ((fRat 1 g * x.snd ^ 2)⁻¹ * (2 : RatFunc k)⁻¹) * (Polynomial.X - Polynomial.C x.fst), ?_⟩
      rw [hdisc, hrem]
      calc -Polynomial.C (fRat 1 g * x.snd ^ 2)⁻¹ *
            ((Polynomial.X - Polynomial.C x.fst) ^ 2 - Polynomial.C (fRat 1 g * x.snd ^ 2)) +
            Polynomial.C ((fRat 1 g * x.snd ^ 2)⁻¹ * (2 : RatFunc k)⁻¹) * (Polynomial.X - Polynomial.C x.fst) *
              (Polynomial.C (2 : RatFunc k) * (Polynomial.X - Polynomial.C x.fst))
          = Polynomial.C ((fRat 1 g * x.snd ^ 2)⁻¹ * (fRat 1 g * x.snd ^ 2)) +
            Polynomial.C ((fRat 1 g * x.snd ^ 2)⁻¹ * ((2 : RatFunc k)⁻¹ * 2 - 1)) *
              (Polynomial.X - Polynomial.C x.fst) ^ 2 := by
            simp only [map_mul, map_sub, map_one, map_ofNat]; ring
        _ = 1 := by
            rw [inv_mul_cancel₀ hne, inv_mul_cancel₀ h2r, sub_self, mul_zero, map_zero, zero_mul,
              add_zero, map_one]
    exact hQ_sep.of_dvd hdvd

private lemma quadExtSubalgebra_mem_iff_isIntegral (h2 : (2 : k) ≠ 0) {g : k[X]}
    (hg_sep : g.Separable) (hg_mem : fRat 1 g ∈ p1A1Ring k)
    (x : QuadExt (RatFunc k) (fRat 1 g)) :
    x ∈ quadExtSubalgebra (p1A1Ring k) hg_mem ↔ IsIntegral k[X] x := by
  have _ : IsFractionRing (p1A1Ring k) (RatFunc k) := isFractionRing_p1A1Ring
  have _ : IsPrincipalIdealRing (p1A1Ring k) := isPrincipalIdealRing_p1A1Ring
  have h2_inv : IsUnit (2 : p1A1Ring k) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h2).map (algebraMap k (p1A1Ring k))
  have hg_sub_eq : (⟨fRat 1 g, hg_mem⟩ : p1A1Ring k) = polyEquivP1A1Ring k g := by
    apply Subtype.ext
    change fRat 1 g = ((polyEquivP1A1Ring k g : p1A1Ring k) : RatFunc k)
    rw [fRat_eq_algebraMap, map_one, one_mul, polyEquivP1A1Ring_coe]
  have hsqf_prime : ∀ p : p1A1Ring k, Prime p → ¬ p ^ 2 ∣ (⟨fRat 1 g, hg_mem⟩ : p1A1Ring k) := by
    intro p hp hdvd
    rw [hg_sub_eq, sq] at hdvd
    have hdvd' : (polyEquivP1A1Ring k).symm p * (polyEquivP1A1Ring k).symm p ∣ g := by
      have h1 := (map_dvd_iff (polyEquivP1A1Ring k).symm).mpr hdvd
      rwa [AlgEquiv.symm_apply_apply, map_mul] at h1
    have hu' : IsUnit ((polyEquivP1A1Ring k).symm p) := hg_sep.squarefree _ hdvd'
    have hu : IsUnit p := by
      have h1 := hu'.map (polyEquivP1A1Ring k).toRingHom
      change IsUnit (polyEquivP1A1Ring k ((polyEquivP1A1Ring k).symm p)) at h1
      rwa [AlgEquiv.apply_symm_apply] at h1
    exact hp.not_isUnit hu
  have halg_eq : (algebraMap (p1A1Ring k) (QuadExt (RatFunc k) (fRat 1 g))).comp
      (polyEquivP1A1Ring k).toRingHom = algebraMap k[X] (QuadExt (RatFunc k) (fRat 1 g)) :=
    RingHom.ext fun p => QuadExt.ext (polyEquivP1A1Ring_coe p) rfl
  have halg_symm : (algebraMap k[X] (QuadExt (RatFunc k) (fRat 1 g))).comp
      (polyEquivP1A1Ring k).symm.toRingHom = algebraMap (p1A1Ring k) (QuadExt (RatFunc k) (fRat 1 g)) :=
    RingHom.ext fun a => QuadExt.ext (by
      change algebraMap k[X] (RatFunc k) ((polyEquivP1A1Ring k).symm a) = (a : RatFunc k)
      rw [← polyEquivP1A1Ring_coe, AlgEquiv.apply_symm_apply]) rfl
  have hint_iff : IsIntegral (p1A1Ring k) x ↔ IsIntegral k[X] x := by
    constructor
    · rintro ⟨P, hPm, hP0⟩
      refine ⟨P.map (polyEquivP1A1Ring k).symm.toRingHom, hPm.map _, ?_⟩
      rw [Polynomial.eval₂_map, halg_symm]
      exact hP0
    · rintro ⟨P, hPm, hP0⟩
      refine ⟨P.map (polyEquivP1A1Ring k).toRingHom, hPm.map _, ?_⟩
      rw [Polynomial.eval₂_map, halg_eq]
      exact hP0
  rw [← hint_iff]
  constructor
  · intro hx
    have hgen_int : IsIntegral (p1A1Ring k) (quadExtGen (fRat 1 g)) := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨fRat 1 g, hg_mem⟩,
        Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, quadExtGen_sq]
      change (⟨fRat 1 g, 0⟩ : QuadExt (RatFunc k) (fRat 1 g)) - ⟨fRat 1 g, 0⟩ = 0
      exact sub_self _
    have hx_eq : x = algebraMap (p1A1Ring k) _ (⟨x.fst, hx.1⟩ : p1A1Ring k) +
        algebraMap (p1A1Ring k) _ (⟨x.snd, hx.2⟩ : p1A1Ring k) * quadExtGen (fRat 1 g) := by
      apply QuadExt.ext
      · change x.fst = x.fst + (x.snd * 0 + fRat 1 g * 0 * 1); ring
      · change x.snd = 0 + (x.snd * 1 + 0 * 0); ring
    rw [hx_eq]
    exact isIntegral_algebraMap.add (isIntegral_algebraMap.mul hgen_int)
  · exact quadExtSubalgebra_eq_integralClosure_of_squarefree (p1A1Ring k) h2_inv hg_mem hsqf_prime x

/-- `HyperellipticAffineRing 1 g` is a Dedekind domain whenever `2 ≠ 0` and `g` is monic separable
of degree `≥ 1`. -/
lemma hyperellipticAffineRing_isDedekindDomain (h2 : (2 : k) ≠ 0) {g : k[X]}
    (hg_mon : g.Monic) (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree) :
    IsDedekindDomain (HyperellipticAffineRing 1 g) := by
  let _ : Field (QuadExt (RatFunc k) (fRat 1 g)) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
  have hg_mem : fRat 1 g ∈ p1A1Ring k := by
    rw [fRat_eq_algebraMap, map_one, one_mul, ← polyEquivP1A1Ring_coe]
    exact (polyEquivP1A1Ring k g).2
  have hmem : ∀ x : QuadExt (RatFunc k) (fRat 1 g),
      x ∈ quadExtSubalgebra (p1A1Ring k) hg_mem ↔
        x ∈ integralClosure k[X] (QuadExt (RatFunc k) (fRat 1 g)) :=
    fun x => quadExtSubalgebra_mem_iff_isIntegral h2 hg_sep hg_mem x
  have _ : FiniteDimensional (RatFunc k) (QuadExt (RatFunc k) (fRat 1 g)) :=
    Module.Finite.equiv (quadExtLinearEquivProd (fRat 1 g)).symm
  have _ : Algebra.IsSeparable (RatFunc k) (QuadExt (RatFunc k) (fRat 1 g)) :=
    isSeparable_quadExtRatFunc h2 hg_mon hg_sep hg_deg
  have _ : IsDedekindDomain (integralClosure k[X] (QuadExt (RatFunc k) (fRat 1 g))) :=
    integralClosure.isDedekindDomain k[X] (RatFunc k) (QuadExt (RatFunc k) (fRat 1 g))
  let e_sub : quadExtSubalgebra (p1A1Ring k) hg_mem ≃+*
      integralClosure k[X] (QuadExt (RatFunc k) (fRat 1 g)) :=
    { toFun := fun x => ⟨x.1, (hmem x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (hmem x.1).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let e : HyperellipticAffineRing 1 g ≃+*
      integralClosure k[X] (QuadExt (RatFunc k) (fRat 1 g)) :=
    (hyperellipticEquivQuadExt 1 g).toRingEquiv.trans
      ((quadExtEquiv (polyEquivP1A1Ring k).toRingEquiv (Polynomial.C 1 * g)).trans
        ((quadExtCongr (by
          apply Subtype.ext
          change ((polyEquivP1A1Ring k (Polynomial.C 1 * g) : p1A1Ring k) : RatFunc k) = fRat 1 g
          rw [polyEquivP1A1Ring_coe, fRat_eq_algebraMap])).trans
          ((quadExtEquivSubalgebra (p1A1Ring k) hg_mem).trans e_sub)))
  have _ : IsDomain (HyperellipticAffineRing 1 g) := e.toMulEquiv.isDomain _
  have _ : IsNoetherianRing (HyperellipticAffineRing 1 g) := isNoetherianRing_of_ringEquiv _ e.symm
  have _ : Ring.DimensionLEOne (HyperellipticAffineRing 1 g) := Ring.DimensionLEOne.of_ringEquiv e
  have _ : IsIntegrallyClosed (HyperellipticAffineRing 1 g) := IsIntegrallyClosed.of_equiv e.symm
  exact (isDedekindDomain_iff (HyperellipticAffineRing 1 g)
      (FractionRing (HyperellipticAffineRing 1 g))).mpr
    ⟨inferInstance, inferInstance, inferInstance,
      fun {_} => (isIntegrallyClosed_iff (FractionRing (HyperellipticAffineRing 1 g))).mp inferInstance⟩

end HyperellipticInfPoly

end SimplyBranched.Conductors.DDMM
