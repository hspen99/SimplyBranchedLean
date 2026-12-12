/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HyperellipticQuadExt
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Algebraic Descent of Hyperelliptic Rings to the Infinity Chart

Pure commutative algebra over `K[u]` (`CharZero K`) proving that an integrally closed finite
`K[u]`-domain `B` whose localization away from `u` is identified with
`(HyperellipticAffineRing c f)[X⁻¹]` via `X · u = 1` is isomorphic as a `K[u]`-algebra to
`HyperellipticAffineRing c (X ^ (2 * ((d + 1) / 2) - d) * f.reverse)`:

* `inf_hom_and_loc_iso`: lifts `z = u^k y` into `B` via `IsIntegrallyClosed B` and
  `Polynomial.eval₂_reverse_mul_pow`, building `φ : HyperellipticAffineRing c g_inf →ₐ[K[X]] B`
  and the overlap localization isomorphism `φ_loc`.
* `integral_descent_at_zero`: integral-closure descent at `u = 0` on `QuadExt (Localization.Away X)`
  using `quadExtConj`, `[CharZero K]`, `r₀ ≤ 1`, and `h_rev(0) ≠ 0`.
* `hyperelliptic_inf_algebra_descent`: main algebraic descent theorem.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Polynomial

universe u

/-! ## Section 1: Lifting `z = u^k y` into `B` and the Overlap Localization Isomorphism -/

private lemma localizationAway_lift_fractionRing_injective
    {A : Type u} [CommRing A] [IsDomain A] (x : A)
    (hxF : IsUnit (algebraMap A (FractionRing A) x)) :
    Function.Injective
      (IsLocalization.Away.lift (S := Localization.Away x) x hxF) := by
  intro z₁ z₂ hz
  let j : Localization.Away x →+* FractionRing A :=
    IsLocalization.Away.lift (S := Localization.Away x) x hxF
  have hj_eq_map : ∀ a : A, j (algebraMap A (Localization.Away x) a) =
      algebraMap A (FractionRing A) a :=
    IsLocalization.Away.lift_eq (S := Localization.Away x) x hxF
  obtain ⟨n₁, b₁, hb₁⟩ := IsLocalization.Away.surj x z₁
  obtain ⟨n₂, b₂, hb₂⟩ := IsLocalization.Away.surj x z₂
  have hl : algebraMap A (Localization.Away x) (b₁ * x ^ n₂) =
      z₁ * algebraMap A (Localization.Away x) x ^ (n₁ + n₂) := by
    rw [map_mul, map_pow, pow_add, ← mul_assoc, hb₁]
  have hr : algebraMap A (Localization.Away x) (b₂ * x ^ n₁) =
      z₂ * algebraMap A (Localization.Away x) x ^ (n₁ + n₂) := by
    rw [map_mul, map_pow, add_comm n₁ n₂, pow_add, ← mul_assoc, hb₂]
  have hj_eq : algebraMap A (FractionRing A) (b₁ * x ^ n₂) =
      algebraMap A (FractionRing A) (b₂ * x ^ n₁) := by
    rw [← hj_eq_map, ← hj_eq_map, hl, hr, map_mul, map_mul]
    exact congrArg (· * _) hz
  have hb_eq : b₁ * x ^ n₂ = b₂ * x ^ n₁ :=
    IsFractionRing.injective A (FractionRing A) hj_eq
  have hmul : z₁ * algebraMap A (Localization.Away x) x ^ (n₁ + n₂) =
      z₂ * algebraMap A (Localization.Away x) x ^ (n₁ + n₂) :=
    hl.symm.trans ((congrArg (algebraMap A (Localization.Away x)) hb_eq).trans hr)
  obtain ⟨v, hv⟩ :=
    (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away x) x
      (n₁ + n₂)).exists_right_inv
  calc z₁ = z₁ * (algebraMap A (Localization.Away x) x ^ (n₁ + n₂) * v) := by rw [hv, mul_one]
    _ = (z₁ * algebraMap A (Localization.Away x) x ^ (n₁ + n₂)) * v := by rw [mul_assoc]
    _ = (z₂ * algebraMap A (Localization.Away x) x ^ (n₁ + n₂)) * v := by rw [hmul]
    _ = z₂ * (algebraMap A (Localization.Away x) x ^ (n₁ + n₂) * v) := by rw [mul_assoc]
    _ = z₂ := by rw [hv, mul_one]

private lemma inf_lift_hom {K : Type u} [Field K]
    (c : K) (f : Polynomial K)
    (B : Type u) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (Polynomial K) B] :
    let R₀ := HyperellipticAffineRing c f
    let x_R0 : R₀ := hyperellipticX c f
    let ι₀ := algebraMap R₀ (Localization.Away x_R0)
    let u_B : B := algebraMap (Polynomial K) B Polynomial.X
    let g_inf : Polynomial K :=
      Polynomial.X ^ (2 * ((f.natDegree + 1) / 2) - f.natDegree) * f.reverse
    ∀ (ψ : Localization.Away x_R0 ≃+* Localization.Away u_B),
      ψ (ι₀ x_R0) * algebraMap B (Localization.Away u_B) u_B = 1 →
      (∀ a : K,
        ψ (ι₀ (algebraMap (Polynomial K) R₀ (Polynomial.C a))) =
          algebraMap B (Localization.Away u_B) (algebraMap (Polynomial K) B (Polynomial.C a))) →
      u_B ≠ 0 ∧
      ∃ φ : HyperellipticAffineRing c g_inf →ₐ[Polynomial K] B,
        algebraMap B (Localization.Away u_B) (φ (hyperellipticY c g_inf)) =
          algebraMap B (Localization.Away u_B) u_B ^ ((f.natDegree + 1) / 2) *
            ψ (ι₀ (hyperellipticY c f)) := by
  intro R₀ x_R0 ι₀ u_B g_inf ψ hψ_inv hψ_K
  have hι₀_inj : Function.Injective ι₀ :=
    IsLocalization.injective (Localization.Away x_R0)
      (Submonoid.powers_le.mpr (hyperellipticX_mem_nonZeroDivisors c f))
  have hR₀_nt : Nontrivial R₀ := by
    refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
    have h1 := congrArg (fun r => (hyperellipticEquivQuadExt c f r).fst) h10
    simp at h1
  have hL0_nt : Nontrivial (Localization.Away x_R0) := by
    obtain ⟨a, b, hab⟩ := hR₀_nt.exists_pair_ne
    exact ⟨⟨ι₀ a, ι₀ b, fun h => hab (hι₀_inj h)⟩⟩
  have hLB_nt : Nontrivial (Localization.Away u_B) := by
    obtain ⟨a, b, hab⟩ := hL0_nt.exists_pair_ne
    exact ⟨⟨ψ a, ψ b, fun h => hab (ψ.injective h)⟩⟩
  have hu_ne0 : u_B ≠ 0 := by
    intro hu0
    have hunit : IsUnit (algebraMap B (Localization.Away u_B) u_B) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away u_B) u_B
    have hzero : algebraMap B (Localization.Away u_B) u_B = 0 :=
      (congrArg (algebraMap B (Localization.Away u_B)) hu0).trans (map_zero _)
    rw [hzero] at hunit
    obtain ⟨v, hv⟩ := hunit.exists_right_inv
    rw [zero_mul] at hv
    obtain ⟨a, b, hab⟩ := hLB_nt.exists_pair_ne
    exact hab (by
      calc a = a * 1 := (mul_one a).symm
        _ = a * 0 := by rw [← hv]
        _ = 0 := mul_zero a
        _ = b * 0 := (mul_zero b).symm
        _ = b * 1 := by rw [hv]
        _ = b := mul_one b)
  let ι_B : B →+* Localization.Away u_B := algebraMap B (Localization.Away u_B)
  have hι_B_inj : Function.Injective ι_B :=
    IsLocalization.injective (Localization.Away u_B)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hu_ne0))
  have huF_unit : IsUnit (algebraMap B (FractionRing B) u_B) :=
    isUnit_iff_ne_zero.mpr (fun h0 =>
      hu_ne0 (IsFractionRing.injective B (FractionRing B) (h0.trans (map_zero _).symm)))
  let j : Localization.Away u_B →+* FractionRing B :=
    IsLocalization.Away.lift (S := Localization.Away u_B) u_B huF_unit
  have hj_eq_map : ∀ b : B, j (ι_B b) = algebraMap B (FractionRing B) b :=
    IsLocalization.Away.lift_eq (S := Localization.Away u_B) u_B huF_unit
  have hj_inj : Function.Injective j :=
    localizationAway_lift_fractionRing_injective u_B huF_unit
  let d : ℕ := f.natDegree
  let k : ℕ := (d + 1) / 2
  let r₀ : ℕ := 2 * k - d
  have hr₀_add : r₀ + d = 2 * k := by dsimp only [r₀, k, d]; omega
  let u_loc : Localization.Away u_B := ι_B u_B
  let x_loc : Localization.Away u_B := ψ (ι₀ x_R0)
  let y_loc : Localization.Away u_B := ψ (ι₀ (hyperellipticY c f))
  have hψ_inv' : x_loc * u_loc = 1 := hψ_inv
  let z : Localization.Away u_B := u_loc ^ k * y_loc
  let i_B : K →+* Localization.Away u_B := (ι_B.comp (algebraMap (Polynomial K) B)).comp Polynomial.C
  have h_eval_R0 : ψ.toRingHom.comp (ι₀.comp (algebraMap (Polynomial K) R₀)) =
      Polynomial.eval₂RingHom i_B x_loc := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact hψ_K a
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rfl
  have h_eval_B : ι_B.comp (algebraMap (Polynomial K) B) = Polynomial.eval₂RingHom i_B u_loc := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rfl
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rfl
  have hy_loc_sq : y_loc ^ 2 = i_B c * Polynomial.eval₂ i_B x_loc f := by
    dsimp only [y_loc]
    rw [← map_pow, ← map_pow, hyperellipticY_sq]
    change (ψ.toRingHom.comp (ι₀.comp (algebraMap (Polynomial K) R₀))) (Polynomial.C c * f) = _
    rw [h_eval_R0]
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have hrev_B : Polynomial.eval₂ i_B u_loc f.reverse * x_loc ^ d = Polynomial.eval₂ i_B x_loc f := by
    let _ : Invertible x_loc := ⟨u_loc, by rw [mul_comm]; exact hψ_inv, hψ_inv⟩
    exact Polynomial.eval₂_reverse_mul_pow i_B x_loc f
  have hz_sq : z ^ 2 = ι_B (algebraMap (Polynomial K) B (Polynomial.C c * g_inf)) := by
    calc z ^ 2
        = u_loc ^ (2 * k) * y_loc ^ 2 := by dsimp only [z]; ring
      _ = u_loc ^ (r₀ + d) * (i_B c * Polynomial.eval₂ i_B x_loc f) := by
            rw [hr₀_add, hy_loc_sq]
      _ = u_loc ^ (r₀ + d) * (i_B c * (Polynomial.eval₂ i_B u_loc f.reverse * x_loc ^ d)) := by
            rw [← hrev_B]
      _ = i_B c * (u_loc ^ r₀ * Polynomial.eval₂ i_B u_loc f.reverse) *
            (x_loc * u_loc) ^ d := by rw [pow_add]; ring
      _ = i_B c * (u_loc ^ r₀ * Polynomial.eval₂ i_B u_loc f.reverse) := by
            rw [hψ_inv', one_pow, mul_one]
      _ = (ι_B.comp (algebraMap (Polynomial K) B)) (Polynomial.C c * g_inf) := by
            rw [h_eval_B]
            simp only [g_inf, r₀, k, d, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
              Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have hjz_int : IsIntegral B (j z) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (algebraMap (Polynomial K) B (Polynomial.C c * g_inf)),
      Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, ← map_pow, hz_sq,
      hj_eq_map, sub_self]
  obtain ⟨z₀, hz₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp hjz_int
  have hιz₀ : ι_B z₀ = z := by
    apply hj_inj
    rw [hj_eq_map]
    exact hz₀
  have hz₀_sq : z₀ ^ 2 = algebraMap (Polynomial K) B (Polynomial.C c * g_inf) := by
    apply hι_B_inj
    rw [map_pow, hιz₀, hz_sq]
  refine ⟨hu_ne0, hyperellipticLift c g_inf z₀ hz₀_sq, ?_⟩
  rw [hyperellipticLift_Y]
  exact hιz₀

lemma inf_hom_and_loc_iso {K : Type u} [Field K]
    (c : K) (f : Polynomial K)
    (B : Type u) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (Polynomial K) B] :
    let R₀ := HyperellipticAffineRing c f
    let x_R0 : R₀ := hyperellipticX c f
    let ι₀ := algebraMap R₀ (Localization.Away x_R0)
    let u_B : B := algebraMap (Polynomial K) B Polynomial.X
    let g_inf : Polynomial K :=
      Polynomial.X ^ (2 * ((f.natDegree + 1) / 2) - f.natDegree) * f.reverse
    ∀ (ψ : Localization.Away x_R0 ≃+* Localization.Away u_B),
      ψ (ι₀ x_R0) * algebraMap B (Localization.Away u_B) u_B = 1 →
      (∀ a : K,
        ψ (ι₀ (algebraMap (Polynomial K) R₀ (Polynomial.C a))) =
          algebraMap B (Localization.Away u_B) (algebraMap (Polynomial K) B (Polynomial.C a))) →
      u_B ≠ 0 ∧
      ∃ (φ : HyperellipticAffineRing c g_inf →ₐ[Polynomial K] B)
        (φ_loc : Localization.Away (hyperellipticX c g_inf) ≃+* Localization.Away u_B),
        ∀ r : HyperellipticAffineRing c g_inf,
          φ_loc (algebraMap (HyperellipticAffineRing c g_inf)
            (Localization.Away (hyperellipticX c g_inf)) r) =
            algebraMap B (Localization.Away u_B) (φ r) := by
  intro R₀ x_R0 ι₀ u_B g_inf ψ hψ_inv hψ_K
  obtain ⟨hu_ne0, φ, hφY_loc⟩ := inf_lift_hom c f B ψ hψ_inv hψ_K
  let d : ℕ := f.natDegree
  let k : ℕ := (d + 1) / 2
  let r₀ : ℕ := 2 * k - d
  have hr₀_add : r₀ + d = 2 * k := by dsimp only [r₀, k, d]; omega
  let ι_B : B →+* Localization.Away u_B := algebraMap B (Localization.Away u_B)
  let u_loc : Localization.Away u_B := ι_B u_B
  let x_loc : Localization.Away u_B := ψ (ι₀ x_R0)
  let y_loc : Localization.Away u_B := ψ (ι₀ (hyperellipticY c f))
  have hψ_inv' : x_loc * u_loc = 1 := hψ_inv
  have hψ_K' : ∀ a : K,
      ψ (ι₀ (algebraMap (Polynomial K) R₀ (Polynomial.C a))) =
        ι_B (algebraMap (Polynomial K) B (Polynomial.C a)) := hψ_K
  have hφY_loc' : ι_B (φ (hyperellipticY c g_inf)) = u_loc ^ k * y_loc := hφY_loc
  let R_inf := HyperellipticAffineRing c g_inf
  let u_R : R_inf := hyperellipticX c g_inf
  have hφ_u : φ u_R = u_B := φ.commutes Polynomial.X
  have hφ_unit : IsUnit ((ι_B.comp φ.toRingHom) u_R) := by
    change IsUnit (ι_B (φ u_R))
    rw [hφ_u]
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away u_B) u_B
  let φ_loc_hom : Localization.Away u_R →+* Localization.Away u_B :=
    IsLocalization.Away.lift (S := Localization.Away u_R) u_R hφ_unit
  let ι_R : R_inf →+* Localization.Away u_R := algebraMap R_inf (Localization.Away u_R)
  have hφ_loc_eq : ∀ r : R_inf, φ_loc_hom (ι_R r) = ι_B (φ r) :=
    IsLocalization.Away.lift_eq (S := Localization.Away u_R) u_R hφ_unit
  let u_Rloc : Localization.Away u_R := ι_R u_R
  let u_Rloc_inv : Localization.Away u_R :=
    IsLocalization.Away.invSelf (S := Localization.Away u_R) u_R
  have huR_mul : u_Rloc * u_Rloc_inv = 1 :=
    IsLocalization.Away.mul_invSelf (S := Localization.Away u_R) u_R
  have huR_mul' : u_Rloc_inv * u_Rloc = 1 := by rw [mul_comm]; exact huR_mul
  let i_R : K →+* Localization.Away u_R :=
    (ι_R.comp (algebraMap (Polynomial K) R_inf)).comp Polynomial.C
  let α₀ : Polynomial K →+* Localization.Away u_R := Polynomial.eval₂RingHom i_R u_Rloc_inv
  let y_R : Localization.Away u_R := u_Rloc_inv ^ k * ι_R (hyperellipticY c g_inf)
  have h_eval_Rinf : ι_R.comp (algebraMap (Polynomial K) R_inf) =
      Polynomial.eval₂RingHom i_R u_Rloc := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rfl
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rfl
  have hrev_R : Polynomial.eval₂ i_R u_Rloc f.reverse * u_Rloc_inv ^ d =
      Polynomial.eval₂ i_R u_Rloc_inv f := by
    let _ : Invertible u_Rloc_inv := ⟨u_Rloc, huR_mul, huR_mul'⟩
    exact Polynomial.eval₂_reverse_mul_pow i_R u_Rloc_inv f
  have hy_R_sq : y_R ^ 2 = α₀ (Polynomial.C c * f) := by
    have hY_inf_sq : ι_R (hyperellipticY c g_inf) ^ 2 =
        i_R c * (u_Rloc ^ r₀ * Polynomial.eval₂ i_R u_Rloc f.reverse) := by
      rw [← map_pow, hyperellipticY_sq]
      change (ι_R.comp (algebraMap (Polynomial K) R_inf)) (Polynomial.C c * g_inf) = _
      rw [h_eval_Rinf]
      simp only [g_inf, r₀, k, d, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    calc y_R ^ 2
        = u_Rloc_inv ^ (2 * k) * ι_R (hyperellipticY c g_inf) ^ 2 := by dsimp only [y_R]; ring
      _ = u_Rloc_inv ^ (r₀ + d) *
            (i_R c * (u_Rloc ^ r₀ * Polynomial.eval₂ i_R u_Rloc f.reverse)) := by
            rw [hr₀_add, hY_inf_sq]
      _ = i_R c * (u_Rloc_inv * u_Rloc) ^ r₀ *
            (Polynomial.eval₂ i_R u_Rloc f.reverse * u_Rloc_inv ^ d) := by rw [pow_add]; ring
      _ = i_R c * Polynomial.eval₂ i_R u_Rloc_inv f := by rw [huR_mul', one_pow, mul_one, hrev_R]
      _ = α₀ (Polynomial.C c * f) := by
            dsimp only [α₀]
            simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  let θ₀ : R₀ →+* Localization.Away u_R :=
    Ideal.Quotient.lift (hyperellipticIdeal c f) (Polynomial.eval₂RingHom α₀ y_R) (by
      intro q hq
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
      rw [map_mul]
      have h0 : Polynomial.eval₂RingHom α₀ y_R
          (Polynomial.X ^ 2 - Polynomial.C (Polynomial.C c * f)) = 0 := by
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_C, hy_R_sq, sub_self]
      rw [h0, zero_mul])
  have hθ₀_base : ∀ p : Polynomial K, θ₀ (algebraMap (Polynomial K) R₀ p) = α₀ p := fun p => by
    change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (Polynomial.C p)) = α₀ p
    rw [Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have hθ₀_Y : θ₀ (hyperellipticY c f) = y_R := by
    change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ Polynomial.X) = y_R
    rw [Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hθ₀_x : θ₀ x_R0 = u_Rloc_inv := by
    change θ₀ (algebraMap (Polynomial K) R₀ Polynomial.X) = u_Rloc_inv
    rw [hθ₀_base]
    simp [α₀]
  have hθ₀_unit : IsUnit (θ₀ x_R0) := by
    rw [hθ₀_x, isUnit_iff_exists_inv]
    exact ⟨u_Rloc, huR_mul'⟩
  let θ : Localization.Away x_R0 →+* Localization.Away u_R :=
    IsLocalization.Away.lift (S := Localization.Away x_R0) x_R0 hθ₀_unit
  have hθ_eq : ∀ r : R₀, θ (ι₀ r) = θ₀ r :=
    IsLocalization.Away.lift_eq (S := Localization.Away x_R0) x_R0 hθ₀_unit
  have hφ_uRloc : φ_loc_hom u_Rloc = u_loc := by
    dsimp only [u_Rloc, u_loc]
    rw [hφ_loc_eq, hφ_u]
  have hφ_uRloc_inv : φ_loc_hom u_Rloc_inv = x_loc := by
    have h1 : φ_loc_hom u_Rloc_inv * u_loc = 1 := by
      rw [← hφ_uRloc, ← map_mul, huR_mul', map_one]
    obtain ⟨v, hv⟩ :=
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away u_B) u_B).exists_right_inv
    have hv' : u_loc * v = 1 := hv
    calc φ_loc_hom u_Rloc_inv
        = φ_loc_hom u_Rloc_inv * (u_loc * v) := by rw [hv', mul_one]
      _ = (φ_loc_hom u_Rloc_inv * u_loc) * v := by rw [mul_assoc]
      _ = (x_loc * u_loc) * v := by rw [h1, hψ_inv']
      _ = x_loc * (u_loc * v) := by rw [mul_assoc]
      _ = x_loc := by rw [hv', mul_one]
  have hφθ : φ_loc_hom.comp θ = ψ.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers x_R0)
    apply RingHom.ext
    intro r
    obtain ⟨p, q, rfl⟩ := hyperelliptic_span c f r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul]
    have hbase : φ_loc_hom.comp α₀ = ψ.toRingHom.comp (ι₀.comp (algebraMap (Polynomial K) R₀)) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        rw [show α₀ (Polynomial.C a) = i_R a by simp [α₀]]
        change φ_loc_hom (ι_R (algebraMap (Polynomial K) R_inf (Polynomial.C a))) = _
        rw [hφ_loc_eq, φ.commutes, hψ_K' a]
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        rw [show α₀ Polynomial.X = u_Rloc_inv by simp [α₀], hφ_uRloc_inv]
        rfl
    have hp_eq : ∀ a : Polynomial K,
        φ_loc_hom (θ (ι₀ (algebraMap (Polynomial K) R₀ a))) =
          ψ (ι₀ (algebraMap (Polynomial K) R₀ a)) := fun a => by
      rw [hθ_eq, hθ₀_base]
      exact congrArg (fun f : Polynomial K →+* _ => f a) hbase
    have hY_eq : φ_loc_hom (θ (ι₀ (hyperellipticY c f))) = ψ (ι₀ (hyperellipticY c f)) := by
      rw [hθ_eq, hθ₀_Y]
      dsimp only [y_R]
      rw [map_mul, map_pow, hφ_uRloc_inv, hφ_loc_eq, hφY_loc']
      calc x_loc ^ k * (u_loc ^ k * y_loc)
          = (x_loc * u_loc) ^ k * y_loc := by ring
        _ = y_loc := by rw [hψ_inv', one_pow, one_mul]
    rw [hp_eq p, hp_eq q, hY_eq]
  have hθψ_u : θ (ψ.symm u_loc) = u_Rloc := by
    have h1 : u_Rloc_inv * θ (ψ.symm u_loc) = 1 := by
      have hmul : ι₀ x_R0 * ψ.symm u_loc = 1 := by
        apply ψ.injective
        rw [map_mul, ψ.apply_symm_apply, map_one]
        exact hψ_inv
      have h2 := congrArg θ hmul
      rw [map_mul, map_one, hθ_eq, hθ₀_x] at h2
      exact h2
    calc θ (ψ.symm u_loc)
        = (u_Rloc * u_Rloc_inv) * θ (ψ.symm u_loc) := by rw [huR_mul, one_mul]
      _ = u_Rloc * (u_Rloc_inv * θ (ψ.symm u_loc)) := by rw [mul_assoc]
      _ = u_Rloc := by rw [h1, mul_one]
  have hθψφ : (θ.comp ψ.symm.toRingHom).comp φ_loc_hom = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers u_R)
    apply RingHom.ext
    intro r
    obtain ⟨p, q, rfl⟩ := hyperelliptic_span c g_inf r
    simp only [RingHom.comp_apply, RingHom.id_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      map_add, map_mul]
    have hbase : (θ.comp ψ.symm.toRingHom).comp (ι_B.comp (algebraMap (Polynomial K) B)) =
        ι_R.comp (algebraMap (Polynomial K) R_inf) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← hψ_K' a, ψ.symm_apply_apply, hθ_eq, hθ₀_base]
        simp [α₀, i_R]
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        exact hθψ_u
    have hp_eq : ∀ a : Polynomial K,
        θ (ψ.symm (φ_loc_hom (ι_R (algebraMap (Polynomial K) R_inf a)))) =
          ι_R (algebraMap (Polynomial K) R_inf a) := fun a => by
      rw [hφ_loc_eq, φ.commutes]
      exact congrArg (fun f : Polynomial K →+* _ => f a) hbase
    have hY_eq : θ (ψ.symm (φ_loc_hom (ι_R (hyperellipticY c g_inf)))) =
        ι_R (hyperellipticY c g_inf) := by
      rw [hφ_loc_eq, hφY_loc']
      dsimp only [y_loc]
      rw [map_mul, map_pow, ψ.symm_apply_apply, map_mul, map_pow, hθψ_u, hθ_eq, hθ₀_Y]
      dsimp only [y_R]
      calc u_Rloc ^ k * (u_Rloc_inv ^ k * ι_R (hyperellipticY c g_inf))
          = (u_Rloc * u_Rloc_inv) ^ k * ι_R (hyperellipticY c g_inf) := by ring
        _ = ι_R (hyperellipticY c g_inf) := by rw [huR_mul, one_pow, one_mul]
    rw [hp_eq p, hp_eq q, hY_eq]
  let φ_loc : Localization.Away u_R ≃+* Localization.Away u_B :=
    { toFun := φ_loc_hom
      invFun := θ.comp ψ.symm.toRingHom
      left_inv := fun w => congrArg (fun f : Localization.Away u_R →+* _ => f w) hθψφ
      right_inv := fun w => by
        change φ_loc_hom (θ (ψ.symm w)) = w
        have h := congrArg (fun f : Localization.Away x_R0 →+* _ => f (ψ.symm w)) hφθ
        exact h.trans (ψ.apply_symm_apply w)
      map_mul' := φ_loc_hom.map_mul
      map_add' := φ_loc_hom.map_add }
  exact ⟨hu_ne0, φ, φ_loc, hφ_loc_eq⟩

/-! ## Section 2: Integral-Closure Descent at `u = 0` -/

lemma integral_descent_at_zero {K : Type u} [Field K] [CharZero K]
    (c : K) (hc : c ≠ 0) (r₀ : ℕ) (hr₀ : r₀ ≤ 1)
    (h_rev : Polynomial K) (h_rev0 : h_rev.eval 0 ≠ 0) :
    let L_u := Localization.Away (Polynomial.X : Polynomial K)
    let h_u : L_u := algebraMap (Polynomial K) L_u (Polynomial.C c * (Polynomial.X ^ r₀ * h_rev))
    let _ : Algebra (Polynomial K) (QuadExt L_u h_u) :=
      ((quadExtBaseMap h_u).comp (algebraMap (Polynomial K) L_u)).toAlgebra
    ∀ w : QuadExt L_u h_u,
      IsIntegral (Polynomial K) w →
      ∃ p₀ q₀ : Polynomial K,
        w = ⟨algebraMap (Polynomial K) L_u p₀, algebraMap (Polynomial K) L_u q₀⟩ := by
  intro L_u h_u _ w hw
  have hX_nzd : (Polynomial.X : Polynomial K) ∈ nonZeroDivisors (Polynomial K) :=
    mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero
  have hιL_inj : Function.Injective (algebraMap (Polynomial K) L_u) :=
    IsLocalization.injective L_u (Submonoid.powers_le.mpr hX_nzd)
  have hXF_unit : IsUnit (algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X) :=
    isUnit_iff_ne_zero.mpr (fun h0 =>
      Polynomial.X_ne_zero
        (IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
          (h0.trans (map_zero _).symm)))
  let emb : L_u →+* FractionRing (Polynomial K) :=
    IsLocalization.Away.lift (S := L_u) (Polynomial.X : Polynomial K) hXF_unit
  have hemb_eq : ∀ p : Polynomial K,
      emb (algebraMap (Polynomial K) L_u p) =
        algebraMap (Polynomial K) (FractionRing (Polynomial K)) p :=
    IsLocalization.Away.lift_eq (S := L_u) (Polynomial.X : Polynomial K) hXF_unit
  have hemb_inj : Function.Injective emb :=
    localizationAway_lift_fractionRing_injective (Polynomial.X : Polynomial K) hXF_unit
  have h_lift_L : ∀ a : L_u, IsIntegral (Polynomial K) a →
      ∃ a₀ : Polynomial K, algebraMap (Polynomial K) L_u a₀ = a := by
    intro a ha
    have hemb_comp : algebraMap (Polynomial K) (FractionRing (Polynomial K)) =
        emb.comp (algebraMap (Polynomial K) L_u) :=
      RingHom.ext fun p => (hemb_eq p).symm
    have h_int_F : IsIntegral (Polynomial K) (emb a) :=
      IsIntegral.map_of_comp_eq (RingHom.id _) emb ((RingHom.comp_id _).trans hemb_comp) ha
    obtain ⟨a₀, ha₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp h_int_F
    refine ⟨a₀, hemb_inj ?_⟩
    rw [hemb_eq]
    exact ha₀
  have h_base_int : ∀ a : L_u, IsIntegral (Polynomial K) (⟨a, 0⟩ : QuadExt L_u h_u) →
      IsIntegral (Polynomial K) a := by
    intro a ha
    obtain ⟨P, hP_monic, hP_eval⟩ := ha
    refine ⟨P, hP_monic, ?_⟩
    have h1 : quadExtBaseMap h_u (P.eval₂ (algebraMap (Polynomial K) L_u) a) = 0 :=
      (Polynomial.hom_eval₂ P (algebraMap (Polynomial K) L_u) (quadExtBaseMap h_u) a).trans hP_eval
    exact congrArg QuadExt.fst h1
  let σ : QuadExt L_u h_u ≃ₐ[L_u] QuadExt L_u h_u := quadExtConj h_u
  have hσ_comp : algebraMap (Polynomial K) (QuadExt L_u h_u) =
      σ.toRingHom.comp (algebraMap (Polynomial K) (QuadExt L_u h_u)) :=
    RingHom.ext fun p => by
      change (⟨algebraMap (Polynomial K) L_u p, 0⟩ : QuadExt L_u h_u) =
        ⟨algebraMap (Polynomial K) L_u p, -0⟩
      simp
  have hσw : IsIntegral (Polynomial K) (σ w) :=
    IsIntegral.map_of_comp_eq (RingHom.id _) σ.toRingHom ((RingHom.comp_id _).trans hσ_comp) hw
  have hsum : w + σ w = ⟨2 * w.fst, 0⟩ := by
    apply QuadExt.ext
    · simp [σ, two_mul]
    · simp [σ]
  have h2p_int : IsIntegral (Polynomial K) (2 * w.fst) :=
    h_base_int (2 * w.fst) (hsum ▸ hw.add hσw)
  obtain ⟨p', hp'⟩ := h_lift_L (2 * w.fst) h2p_int
  let p₀ : Polynomial K := Polynomial.C (2 : K)⁻¹ * p'
  have hp₀ : algebraMap (Polynomial K) L_u p₀ = w.fst := by
    have h2K : (2 : K) ≠ 0 := by norm_num
    have h2inv : algebraMap (Polynomial K) L_u (Polynomial.C (2 : K)⁻¹) * (2 : L_u) = 1 := by
      have h2eq : algebraMap (Polynomial K) L_u (Polynomial.C (2 : K)) = (2 : L_u) := by
        rw [show (2 : K) = 1 + 1 by norm_num, map_add, map_one, map_add, map_one,
          one_add_one_eq_two]
      rw [← h2eq, ← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ h2K, Polynomial.C_1, map_one]
    calc algebraMap (Polynomial K) L_u p₀
        = algebraMap (Polynomial K) L_u (Polynomial.C (2 : K)⁻¹) *
            algebraMap (Polynomial K) L_u p' := map_mul _ _ _
      _ = algebraMap (Polynomial K) L_u (Polynomial.C (2 : K)⁻¹) * (2 * w.fst) := by rw [hp']
      _ = (algebraMap (Polynomial K) L_u (Polynomial.C (2 : K)⁻¹) * 2) * w.fst := by ring
      _ = w.fst := by rw [h2inv, one_mul]
  have hp_int : IsIntegral (Polynomial K) (⟨w.fst, 0⟩ : QuadExt L_u h_u) := by
    rw [← hp₀]
    exact isIntegral_algebraMap
  have hq_elem : w - ⟨w.fst, 0⟩ = ⟨0, w.snd⟩ := by
    apply QuadExt.ext <;> simp
  have hq_elem_int : IsIntegral (Polynomial K) (⟨0, w.snd⟩ : QuadExt L_u h_u) :=
    hq_elem ▸ hw.sub hp_int
  have hq_sq : (⟨0, w.snd⟩ : QuadExt L_u h_u) ^ 2 = ⟨w.snd ^ 2 * h_u, 0⟩ := by
    apply QuadExt.ext
    · simp [sq]; ring
    · simp [sq]
  have hq2h_int : IsIntegral (Polynomial K) (w.snd ^ 2 * h_u) :=
    h_base_int _ (hq_sq ▸ hq_elem_int.pow 2)
  obtain ⟨H, hH⟩ := h_lift_L (w.snd ^ 2 * h_u) hq2h_int
  classical
  have h_ex : ∃ r : ℕ, ∃ a : Polynomial K,
      w.snd * algebraMap (Polynomial K) L_u Polynomial.X ^ r = algebraMap (Polynomial K) L_u a :=
    IsLocalization.Away.surj (Polynomial.X : Polynomial K) w.snd
  let r_min : ℕ := Nat.find h_ex
  obtain ⟨a, ha⟩ := Nat.find_spec h_ex
  have hr_eq0 : r_min = 0 := by
    by_contra hr_ne0
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr_ne0
    have ha0 : a.eval 0 ≠ 0 := by
      intro h0
      have hdvd : Polynomial.X ∣ a :=
        Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero a).trans h0)
      obtain ⟨a', ha'⟩ := hdvd
      have hmul_X : (w.snd * algebraMap (Polynomial K) L_u Polynomial.X ^ r') *
            algebraMap (Polynomial K) L_u Polynomial.X =
          algebraMap (Polynomial K) L_u a' * algebraMap (Polynomial K) L_u Polynomial.X := by
        calc (w.snd * algebraMap (Polynomial K) L_u Polynomial.X ^ r') *
                algebraMap (Polynomial K) L_u Polynomial.X
            = w.snd * algebraMap (Polynomial K) L_u Polynomial.X ^ r_min := by
                rw [hr', pow_succ, mul_assoc]
          _ = algebraMap (Polynomial K) L_u a := ha
          _ = algebraMap (Polynomial K) L_u (Polynomial.X * a') := by rw [ha']
          _ = algebraMap (Polynomial K) L_u a' * algebraMap (Polynomial K) L_u Polynomial.X := by
                rw [map_mul, mul_comm]
      have hstep : w.snd * algebraMap (Polynomial K) L_u Polynomial.X ^ r' =
          algebraMap (Polynomial K) L_u a' := by
        let invX : L_u := IsLocalization.Away.invSelf (S := L_u) (Polynomial.X : Polynomial K)
        have hmul1 : algebraMap (Polynomial K) L_u Polynomial.X * invX = 1 :=
          IsLocalization.Away.mul_invSelf (S := L_u) (Polynomial.X : Polynomial K)
        calc w.snd * algebraMap (Polynomial K) L_u Polynomial.X ^ r'
            = (w.snd * algebraMap (Polynomial K) L_u Polynomial.X ^ r') *
                (algebraMap (Polynomial K) L_u Polynomial.X * invX) := by rw [hmul1, mul_one]
          _ = ((w.snd * algebraMap (Polynomial K) L_u Polynomial.X ^ r') *
                algebraMap (Polynomial K) L_u Polynomial.X) * invX := by ring
          _ = (algebraMap (Polynomial K) L_u a' * algebraMap (Polynomial K) L_u Polynomial.X) *
                invX := by rw [hmul_X]
          _ = algebraMap (Polynomial K) L_u a' *
                (algebraMap (Polynomial K) L_u Polynomial.X * invX) := by rw [mul_assoc]
          _ = algebraMap (Polynomial K) L_u a' := by rw [hmul1, mul_one]
      exact Nat.find_min h_ex (by omega : r' < r_min) ⟨a', hstep⟩
    have hL_eq : algebraMap (Polynomial K) L_u (Polynomial.X ^ (2 * r_min) * H) =
        algebraMap (Polynomial K) L_u
          (a ^ 2 * (Polynomial.C c * (Polynomial.X ^ r₀ * h_rev))) := by
      calc algebraMap (Polynomial K) L_u (Polynomial.X ^ (2 * r_min) * H)
          = (algebraMap (Polynomial K) L_u Polynomial.X ^ r_min) ^ 2 * (w.snd ^ 2 * h_u) := by
              rw [map_mul, map_pow, hH, mul_comm 2 r_min, pow_mul]
        _ = (w.snd * algebraMap (Polynomial K) L_u Polynomial.X ^ r_min) ^ 2 * h_u := by ring
        _ = (algebraMap (Polynomial K) L_u a) ^ 2 * h_u := by rw [ha]
        _ = algebraMap (Polynomial K) L_u
              (a ^ 2 * (Polynomial.C c * (Polynomial.X ^ r₀ * h_rev))) := by
              dsimp only [h_u]; simp only [map_mul, map_pow]
    have hpoly_eq : Polynomial.X ^ (2 * r_min) * H =
        a ^ 2 * (Polynomial.C c * (Polynomial.X ^ r₀ * h_rev)) := hιL_inj hL_eq
    have hexp : r₀ + (2 * r_min - r₀) = 2 * r_min := by omega
    have hfac : Polynomial.X ^ r₀ * (Polynomial.X ^ (2 * r_min - r₀) * H) =
        Polynomial.X ^ r₀ * (a ^ 2 * (Polynomial.C c * h_rev)) := by
      calc Polynomial.X ^ r₀ * (Polynomial.X ^ (2 * r_min - r₀) * H)
          = Polynomial.X ^ (2 * r_min) * H := by rw [← mul_assoc, ← pow_add, hexp]
        _ = a ^ 2 * (Polynomial.C c * (Polynomial.X ^ r₀ * h_rev)) := hpoly_eq
        _ = Polynomial.X ^ r₀ * (a ^ 2 * (Polynomial.C c * h_rev)) := by ring
    have hcancel : Polynomial.X ^ (2 * r_min - r₀) * H = a ^ 2 * (Polynomial.C c * h_rev) :=
      mul_left_cancel₀ (pow_ne_zero r₀ Polynomial.X_ne_zero) hfac
    have hev := congrArg (Polynomial.eval (0 : K)) hcancel
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      at hev
    rw [zero_pow (by omega : 2 * r_min - r₀ ≠ 0), zero_mul] at hev
    exact mul_ne_zero (pow_ne_zero 2 ha0) (mul_ne_zero hc h_rev0) hev.symm
  have hq₀ : algebraMap (Polynomial K) L_u a = w.snd := by
    dsimp only [r_min] at hr_eq0
    rw [hr_eq0, pow_zero, mul_one] at ha
    exact ha.symm
  exact ⟨p₀, a, by
    apply QuadExt.ext
    · exact hp₀.symm
    · exact hq₀.symm⟩

/-! ## Section 3: Main Algebraic Descent Theorem -/

/-- If `B` is an integrally closed finite `K[u]`-domain whose `u`-localization is ring-isomorphic
to `(HyperellipticAffineRing c f)[X⁻¹]` via `X · u = 1` over `K`, then
`HyperellipticAffineRing c (X ^ (2 * ((d + 1) / 2) - d) * f.reverse) ≃ₐ[K[X]] B`. -/
theorem hyperelliptic_inf_algebra_descent {K : Type u} [Field K] [CharZero K]
    (c : K) (hc : c ≠ 0) (f : Polynomial K) (hf_monic : f.Monic)
    (B : Type u) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (Polynomial K) B] (hfin : Module.Finite (Polynomial K) B) :
    let R₀ := HyperellipticAffineRing c f
    let x_R0 : R₀ := hyperellipticX c f
    let ι₀ := algebraMap R₀ (Localization.Away x_R0)
    let u_B : B := algebraMap (Polynomial K) B Polynomial.X
    ∀ (ψ : Localization.Away x_R0 ≃+* Localization.Away u_B),
      ψ (ι₀ x_R0) * algebraMap B (Localization.Away u_B) u_B = 1 →
      (∀ a : K,
        ψ (ι₀ (algebraMap (Polynomial K) R₀ (Polynomial.C a))) =
          algebraMap B (Localization.Away u_B) (algebraMap (Polynomial K) B (Polynomial.C a))) →
      Nonempty (HyperellipticAffineRing c
          (Polynomial.X ^ (2 * ((f.natDegree + 1) / 2) - f.natDegree) * f.reverse) ≃ₐ[Polynomial K]
            B) := by
  intro R₀ x_R0 ι₀ u_B ψ hψ_inv hψ_K
  let r₀ : ℕ := 2 * ((f.natDegree + 1) / 2) - f.natDegree
  let g_inf : Polynomial K := Polynomial.X ^ r₀ * f.reverse
  let R_inf := HyperellipticAffineRing c g_inf
  let u_R : R_inf := hyperellipticX c g_inf
  let ι_B := algebraMap B (Localization.Away u_B)
  let ι_R := algebraMap R_inf (Localization.Away u_R)
  obtain ⟨hu_ne0, φ, φ_loc, hφ_loc⟩ :=
    inf_hom_and_loc_iso c f B ψ hψ_inv hψ_K
  have hι_B_inj : Function.Injective ι_B :=
    IsLocalization.injective (Localization.Away u_B)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hu_ne0))
  have hι_R_inj : Function.Injective ι_R :=
    IsLocalization.injective (Localization.Away u_R)
      (Submonoid.powers_le.mpr (hyperellipticX_mem_nonZeroDivisors c g_inf))
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ hr
    apply hι_R_inj
    apply φ_loc.injective
    rw [hφ_loc r₁, hφ_loc r₂, hr]
  have hφ_surj : Function.Surjective φ := by
    intro b
    let L_u := Localization.Away (Polynomial.X : Polynomial K)
    let h_u : L_u := algebraMap (Polynomial K) L_u (Polynomial.C c * g_inf)
    let _ : Algebra (Polynomial K) (QuadExt L_u h_u) :=
      ((quadExtBaseMap h_u).comp (algebraMap (Polynomial K) L_u)).toAlgebra
    obtain ⟨e_loc, he_loc_base, he_loc_Y⟩ := exists_hyperellipticAwayEquivQuadExt c g_inf
    have hb_int : IsIntegral (Polynomial K) b :=
      (Algebra.IsIntegral.of_finite (Polynomial K) B).isIntegral b
    let ρ : B →+* QuadExt L_u h_u := (e_loc.toRingHom.comp φ_loc.symm.toRingHom).comp ι_B
    have hρ_comp : algebraMap (Polynomial K) (QuadExt L_u h_u) =
        ρ.comp (algebraMap (Polynomial K) B) := by
      apply RingHom.ext
      intro p
      simp only [ρ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      have h1 : φ_loc.symm (ι_B (algebraMap (Polynomial K) B p)) =
          ι_R (algebraMap (Polynomial K) R_inf p) := by
        apply φ_loc.injective
        rw [φ_loc.apply_symm_apply, hφ_loc, φ.commutes]
      rw [h1]
      exact (he_loc_base p).symm
    have hρb_int : IsIntegral (Polynomial K) (ρ b) :=
      IsIntegral.map_of_comp_eq (RingHom.id (Polynomial K)) ρ
        ((RingHom.comp_id _).trans hρ_comp) hb_int
    have hr₀_le : r₀ ≤ 1 := by dsimp only [r₀]; omega
    have h_rev0 : f.reverse.eval 0 ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reverse,
        Polynomial.revAt_zero, ← Polynomial.leadingCoeff, hf_monic.leadingCoeff]
      exact one_ne_zero
    obtain ⟨p₀, q₀, hw_eq⟩ :=
      integral_descent_at_zero c hc r₀ hr₀_le f.reverse h_rev0 (ρ b) hρb_int
    let r_inf : R_inf :=
      algebraMap (Polynomial K) R_inf p₀ +
        algebraMap (Polynomial K) R_inf q₀ * hyperellipticY c g_inf
    refine ⟨r_inf, ?_⟩
    have he_eq : e_loc (ι_R r_inf) = e_loc (φ_loc.symm (ι_B b)) := by
      dsimp only [r_inf]
      simp only [map_add, map_mul]
      change e_loc (ι_R (algebraMap (Polynomial K) R_inf p₀)) +
          e_loc (ι_R (algebraMap (Polynomial K) R_inf q₀)) *
            e_loc (ι_R (hyperellipticY c g_inf)) = ρ b
      rw [he_loc_base, he_loc_base, he_loc_Y, hw_eq]
      apply QuadExt.ext <;> simp
    have hι_eq : ι_R r_inf = φ_loc.symm (ι_B b) := e_loc.injective he_eq
    apply hι_B_inj
    rw [← hφ_loc r_inf, hι_eq, φ_loc.apply_symm_apply]
  exact ⟨AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩

end SimplyBranched.Conductors.DDMM
