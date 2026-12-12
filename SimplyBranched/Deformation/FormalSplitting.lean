/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

/-!
# Formal Splitting of Ramification Germs (Spencer Lemma 2.10)

This module formalizes Lemma 2.10 from Spencer (*Simply Branched Covers of Curves and Wild
Conductor Exponents*, pp. 9–10) over an algebraically closed field `k` of characteristic `0`:

For `e ≥ 2` and a formal deformation
`F(x, t) = x^e + t · (λ + μ·x + x^2·g₂(x)) + t^2 · H(x, t) ∈ k[[t]][[x]]`
(with `μ ≠ 0` when `e ≥ 3`), we prove:
1. **Weierstrass preparation over `k[[t]]`** (`weierstrassPrep_deriv`): `∂F/∂x = U · P` where `U`
   is a unit in `k[[t]][[x]]` and `P ∈ k[[t]][x]` is monic of degree `e - 1` with non-leading
   coefficients in `(t)` and constant term `≡ (μ/e)·t (mod t^2)`.
2. **Case `e = 2`** (`formalSplitting_deg_two`): `P = X - C r` with `r ∈ (t)`, `(∂²F/∂x²)(r)`
   a unit (`≡ 2 mod t`), and `F(r, t) ≡ λ·t (mod t^2)`.
3. **Case `e ≥ 3`** (`formalSplitting_deg_ge_three`): passing to `k[[s]]` via `t ↦ s^(e-1)`,
   the rescaled polynomial `Q(Y) = s^{-(e-1)} P(s·Y)` reduces mod `(s)` to `Y^(e-1) + μ/e`,
   lifting by Hensel's lemma to `e - 1` pairwise distinct roots `x_j = s·ỹ_j` of `P` with
   simple critical points (`(∂²F/∂x²)(x_j) ≠ 0`), pairwise distinct critical values
   `v_j = F(x_j, s^(e-1))`, and uniform leading term `λ·s^(e-1) (mod s^e)`.
4. **Public API**: unified `k[[s]]` splitting (`formalSplitting_ramification_germ`),
   `LaurentSeries k` / `AlgebraicClosure (LaurentSeries k)` splitting (`lemma_2_10` and
   `SimplyBranched.lemma_2_10`), and multi-cluster critical-value separation
   (`formalSplitting_cluster_values_pairwise_distinct`).
-/

@[expose] public noncomputable section

open scoped Polynomial PowerSeries

universe u

namespace SimplyBranched.Deformation

section PowerSeriesHelpers

/-- Formal derivative commutes with coefficientwise `PowerSeries.map`. -/
lemma derivative_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.derivative (f.map φ) = (PowerSeries.derivative f).map φ := by
  ext n
  simp [PowerSeries.coeff_derivative]

/-- Formal derivative commutes with multiplication by a constant series `PowerSeries.C r`. -/
lemma derivative_C_mul {R : Type*} [CommRing R] (r : R) (f : PowerSeries R) :
    PowerSeries.derivative (PowerSeries.C r * f) = PowerSeries.C r * PowerSeries.derivative f := by
  rw [← PowerSeries.smul_eq_C_mul, PowerSeries.derivative.map_smul, PowerSeries.smul_eq_C_mul]

/-- The residue field isomorphism `PowerSeries.residueFieldOfPowerSeries` sends `IsLocalRing.residue`
to `PowerSeries.constantCoeff`. -/
lemma residueFieldOfPowerSeries_comp_residue (k : Type*) [Field k] :
    (PowerSeries.residueFieldOfPowerSeries (k := k)).toRingHom.comp
        (IsLocalRing.residue (PowerSeries k)) =
      PowerSeries.constantCoeff := by
  ext r
  change (RingHom.quotientKerEquivOfSurjective PowerSeries.constantCoeff_surj)
      (Ideal.quotEquivOfEq (PowerSeries.ker_coeff_eq_max_ideal (k := k)).symm
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (PowerSeries k)) r)) =
    PowerSeries.constantCoeff r
  rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- Mapping a power series along a `RingEquiv` preserves its `PowerSeries.order`. -/
lemma order_map_ringEquiv {A B : Type*} [Semiring A] [Semiring B]
    (e : A ≃+* B) (f : PowerSeries A) :
    (f.map e.toRingHom).order = f.order := by
  refine le_antisymm ?_ (PowerSeries.le_order_map e.toRingHom)
  have hback : (f.map e.toRingHom).map e.symm.toRingHom = f := by
    ext n
    simp
  calc
    (f.map e.toRingHom).order ≤ ((f.map e.toRingHom).map e.symm.toRingHom).order :=
      PowerSeries.le_order_map e.symm.toRingHom
    _ = f.order := by rw [hback]

/-- `PowerSeries k` is complete with respect to its maximal ideal. -/
lemma isAdicComplete_maximalIdeal_powerSeries (k : Type*) [Field k] :
    IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries k)) (PowerSeries k) := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

/-- In an integral domain `R`, a polynomial vanishing on a finset `s` is divisible by
`∏ r ∈ s, (X - C r)`. -/
lemma prod_X_sub_C_dvd_of_isRoot {R : Type*} [CommRing R] [IsDomain R]
    (s : Finset R) {f : R[X]} (hf : ∀ r ∈ s, f.IsRoot r) :
    (∏ r ∈ s, (Polynomial.X - Polynomial.C r)) ∣ f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_s : ∀ r ∈ s, f.IsRoot r := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    obtain ⟨g, hg⟩ := ih hf_s
    have ha_root : f.IsRoot a := hf a (Finset.mem_insert_self a s)
    have hprod_ne : (∏ r ∈ s, (a - r)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro r hr hzero
      exact ha (sub_eq_zero.mp hzero ▸ hr)
    have hga : g.IsRoot a := by
      have heval : f.eval a = (∏ r ∈ s, (a - r)) * g.eval a := by
        rw [hg, Polynomial.eval_mul, Polynomial.eval_prod]
        congr 1
        refine Finset.prod_congr rfl fun r _ => ?_
        simp
      have heval' : (∏ r ∈ s, (a - r)) * g.eval a = 0 := heval.symm.trans ha_root
      exact or_iff_not_imp_left.mp (mul_eq_zero.mp heval') hprod_ne
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hga
    refine ⟨q, ?_⟩
    rw [Finset.prod_insert ha, hg, hq]
    ring

/-- Coefficient formula for substituting `C s * X` into a polynomial. -/
lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (p : R[X]) (s : R) (m : ℕ) :
    (p.comp (Polynomial.C s * Polynomial.X)).coeff m = p.coeff m * s ^ m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.add_comp, hp, hq, add_mul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

/-- Evaluating a power series `G : (PowerSeries A)⟦X⟧` at a power series `a : PowerSeries A`
whose constant term vanishes (`a.constantCoeff = 0`). -/
def evalZero {A : Type*} [CommRing A] (a : PowerSeries A)
    (G : PowerSeries (PowerSeries A)) : PowerSeries A :=
  PowerSeries.mk fun n =>
    ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff n (G.coeff i * a ^ i)

@[simp]
lemma coeff_evalZero {A : Type*} [CommRing A] (a : PowerSeries A)
    (G : PowerSeries (PowerSeries A)) (n : ℕ) :
    PowerSeries.coeff n (evalZero a G) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff n (G.coeff i * a ^ i) :=
  PowerSeries.coeff_mk n _

lemma coeff_mul_pow_eq_zero_of_lt {A : Type*} [CommRing A] {a : PowerSeries A}
    (ha : a.constantCoeff = 0) (c : PowerSeries A) {n i : ℕ} (hi : n < i) :
    PowerSeries.coeff n (c * a ^ i) = 0 := by
  obtain ⟨b, rfl⟩ := PowerSeries.X_dvd_iff.mpr ha
  have hmul : c * (PowerSeries.X * b) ^ i = PowerSeries.X ^ i * (c * b ^ i) := by
    rw [mul_pow]
    ring
  rw [hmul, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hi)]

lemma coeff_evalZero_eq_coeff_eval_trunc {A : Type*} [CommRing A] {a : PowerSeries A}
    (ha : a.constantCoeff = 0) (G : PowerSeries (PowerSeries A)) {n N : ℕ} (hN : n < N) :
    PowerSeries.coeff n (evalZero a G) = PowerSeries.coeff n ((G.trunc N).eval a) := by
  have heval : (G.trunc N).eval a = ∑ i ∈ Finset.range N, G.coeff i * a ^ i := by
    change (G.trunc N).eval₂ (RingHom.id (PowerSeries A)) a = _
    simpa using PowerSeries.eval₂_trunc_eq_sum_range a (RingHom.id (PowerSeries A)) N G
  rw [coeff_evalZero, heval, map_sum]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hN)) fun i hi hni => ?_
  rw [Finset.mem_range] at hi hni
  exact coeff_mul_pow_eq_zero_of_lt ha (G.coeff i) (by omega)

@[simp]
lemma evalZero_add {A : Type*} [CommRing A] (a : PowerSeries A)
    (G₁ G₂ : PowerSeries (PowerSeries A)) :
    evalZero a (G₁ + G₂) = evalZero a G₁ + evalZero a G₂ := by
  ext n
  simp [coeff_evalZero, add_mul, Finset.sum_add_distrib]

@[simp]
lemma evalZero_zero {A : Type*} [CommRing A] (a : PowerSeries A) :
    evalZero a 0 = 0 := by
  ext n
  simp [coeff_evalZero]

@[simp]
lemma evalZero_one {A : Type*} [CommRing A] (a : PowerSeries A) :
    evalZero a 1 = 1 := by
  ext n
  rw [coeff_evalZero, Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_one]
  · intro i _ hi0
    simp [PowerSeries.coeff_one, hi0]
  · intro h0
    simp at h0

@[simp]
lemma evalZero_C {A : Type*} [CommRing A] (a c : PowerSeries A) :
    evalZero a (PowerSeries.C c) = c := by
  ext n
  rw [coeff_evalZero, Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_C]
  · intro i _ hi0
    simp [PowerSeries.coeff_C, hi0]
  · intro h0
    simp at h0

@[simp]
lemma evalZero_X {A : Type*} [CommRing A] {a : PowerSeries A} (ha : a.constantCoeff = 0) :
    evalZero a PowerSeries.X = a := by
  ext n
  cases n with
  | zero =>
    simpa [coeff_evalZero, PowerSeries.coeff_X] using ha.symm
  | succ m =>
    rw [coeff_evalZero, Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro i _ hi1
      simp [PowerSeries.coeff_X, hi1]
    · intro h1
      exfalso
      apply h1
      rw [Finset.mem_range]
      omega

lemma evalZero_coe {A : Type*} [CommRing A] {a : PowerSeries A} (ha : a.constantCoeff = 0)
    (p : (PowerSeries A)[X]) :
    evalZero a (p : PowerSeries (PowerSeries A)) = p.eval a := by
  ext n
  let N : ℕ := max (n + 1) (p.natDegree + 1)
  have hnN : n < N := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)
  have hpN : p.natDegree < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [coeff_evalZero_eq_coeff_eval_trunc ha (p : PowerSeries (PowerSeries A)) hnN,
    PowerSeries.trunc_coe_eq_self hpN]

lemma evalZero_mul {A : Type*} [CommRing A] {a : PowerSeries A} (ha : a.constantCoeff = 0)
    (G₁ G₂ : PowerSeries (PowerSeries A)) :
    evalZero a (G₁ * G₂) = evalZero a G₁ * evalZero a G₂ := by
  ext n
  have hL : PowerSeries.coeff n (evalZero a (G₁ * G₂)) =
      PowerSeries.coeff n (((G₁ * G₂).trunc (n + 1)).eval a) :=
    coeff_evalZero_eq_coeff_eval_trunc ha (G₁ * G₂) (Nat.lt_succ_self n)
  have htrunc : (G₁ * G₂).trunc (n + 1) =
      (((G₁.trunc (n + 1) * G₂.trunc (n + 1) : (PowerSeries A)[X]) :
        PowerSeries (PowerSeries A)).trunc (n + 1)) := by
    rw [Polynomial.coe_mul, PowerSeries.trunc_trunc_mul_trunc]
  have hmul : PowerSeries.coeff n
      ((((G₁.trunc (n + 1) * G₂.trunc (n + 1) : (PowerSeries A)[X]) :
        PowerSeries (PowerSeries A)).trunc (n + 1)).eval a) =
      PowerSeries.coeff n ((G₁.trunc (n + 1) * G₂.trunc (n + 1)).eval a) := by
    rw [← coeff_evalZero_eq_coeff_eval_trunc ha _ (Nat.lt_succ_self n), evalZero_coe ha]
  rw [hL, htrunc, hmul, Polynomial.eval_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hij_le : ij.1 + ij.2 = n := by simpa using hij
  have h1 : ij.1 < n + 1 := Nat.lt_succ_of_le (by omega)
  have h2 : ij.2 < n + 1 := Nat.lt_succ_of_le (by omega)
  rw [coeff_evalZero_eq_coeff_eval_trunc ha G₁ h1, coeff_evalZero_eq_coeff_eval_trunc ha G₂ h2]

/-- The evaluation ring homomorphism `(PowerSeries A)⟦X⟧ →+* PowerSeries A` at `a` when
`a.constantCoeff = 0`. -/
def evalZeroHom {A : Type*} [CommRing A] {a : PowerSeries A} (ha : a.constantCoeff = 0) :
    PowerSeries (PowerSeries A) →+* PowerSeries A where
  toFun := evalZero a
  map_one' := evalZero_one a
  map_mul' := evalZero_mul ha
  map_zero' := evalZero_zero a
  map_add' := evalZero_add a

@[simp]
lemma coe_evalZeroHom {A : Type*} [CommRing A] {a : PowerSeries A} (ha : a.constantCoeff = 0) :
    (evalZeroHom ha : PowerSeries (PowerSeries A) → PowerSeries A) = evalZero a := rfl

lemma evalZero_sub {A : Type*} [CommRing A] {a : PowerSeries A} (ha : a.constantCoeff = 0)
    (G₁ G₂ : PowerSeries (PowerSeries A)) :
    evalZero a (G₁ - G₂) = evalZero a G₁ - evalZero a G₂ :=
  (evalZeroHom ha).map_sub G₁ G₂

lemma evalZero_pow {A : Type*} [CommRing A] {a : PowerSeries A} (ha : a.constantCoeff = 0)
    (G : PowerSeries (PowerSeries A)) (m : ℕ) :
    evalZero a (G ^ m) = (evalZero a G) ^ m :=
  (evalZeroHom ha).map_pow G m

lemma evalZero_C_mul {A : Type*} [CommRing A] {a : PowerSeries A} (ha : a.constantCoeff = 0)
    (c : PowerSeries A) (G : PowerSeries (PowerSeries A)) :
    evalZero a (PowerSeries.C c * G) = c * evalZero a G := by
  rw [← coe_evalZeroHom ha, map_mul, coe_evalZeroHom, evalZero_C]

end PowerSeriesHelpers

section PuiseuxExtensions

/-- The continuous `k`-algebra substitution `t ↦ s ^ (n + 1)` on `PowerSeries k`. -/
def puiseuxPowerSeriesSubst (k : Type*) [CommRing k] (n : ℕ) :
    PowerSeries k →+* PowerSeries k :=
  (PowerSeries.substAlgHom (PowerSeries.HasSubst.X_pow (Nat.succ_ne_zero n))).toRingHom

lemma puiseuxPowerSeriesSubst_apply {k : Type*} [CommRing k] (n : ℕ) (f : PowerSeries k) :
    puiseuxPowerSeriesSubst k n f = f.subst (PowerSeries.X ^ (n + 1)) := by
  rw [puiseuxPowerSeriesSubst, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    PowerSeries.coe_substAlgHom]

@[simp]
lemma coeff_puiseuxPowerSeriesSubst {k : Type*} [CommRing k] (n : ℕ) (f : PowerSeries k)
    (d : ℕ) :
    PowerSeries.coeff d (puiseuxPowerSeriesSubst k n f) =
      if (n + 1) ∣ d then PowerSeries.coeff (d / (n + 1)) f else 0 := by
  rw [puiseuxPowerSeriesSubst_apply, PowerSeries.coeff_subst_X_pow (Nat.succ_ne_zero n)]
  simp

@[simp]
lemma constantCoeff_puiseuxPowerSeriesSubst {k : Type*} [CommRing k] (n : ℕ)
    (f : PowerSeries k) :
    PowerSeries.constantCoeff (puiseuxPowerSeriesSubst k n f) = PowerSeries.constantCoeff f := by
  rw [puiseuxPowerSeriesSubst_apply, PowerSeries.constantCoeff_subst_X_pow (Nat.succ_ne_zero n)]
  simp

@[simp]
lemma puiseuxPowerSeriesSubst_X {k : Type*} [CommRing k] (n : ℕ) :
    puiseuxPowerSeriesSubst k n PowerSeries.X = PowerSeries.X ^ (n + 1) := by
  rw [puiseuxPowerSeriesSubst_apply,
    PowerSeries.subst_X (PowerSeries.HasSubst.X_pow (Nat.succ_ne_zero n))]

@[simp]
lemma puiseuxPowerSeriesSubst_C {k : Type*} [CommRing k] (n : ℕ) (c : k) :
    puiseuxPowerSeriesSubst k n (PowerSeries.C c) = PowerSeries.C c := by
  rw [puiseuxPowerSeriesSubst_apply, PowerSeries.subst_C]
  rfl

lemma puiseuxPowerSeriesSubst_injective {k : Type*} [CommRing k] (n : ℕ) :
    Function.Injective (puiseuxPowerSeriesSubst k n) := by
  intro f g hfg
  ext d
  have h := congrArg (PowerSeries.coeff (d * (n + 1))) hfg
  simp only [coeff_puiseuxPowerSeriesSubst, dvd_mul_left, ↓reduceIte,
    Nat.mul_div_cancel _ (Nat.succ_pos n)] at h
  exact h

lemma puiseuxPowerSeriesSubst_comp {k : Type*} [CommRing k] (m n : ℕ) :
    (puiseuxPowerSeriesSubst k m).comp (puiseuxPowerSeriesSubst k n) =
      puiseuxPowerSeriesSubst k ((n + 1) * (m + 1) - 1) := by
  ext f d
  have hm : (n + 1) * (m + 1) - 1 + 1 = (n + 1) * (m + 1) := by
    have hpos : 1 ≤ (n + 1) * (m + 1) := Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos n)
      (Nat.succ_pos m))
    omega
  change PowerSeries.coeff d (puiseuxPowerSeriesSubst k m (puiseuxPowerSeriesSubst k n f)) =
    PowerSeries.coeff d (puiseuxPowerSeriesSubst k ((n + 1) * (m + 1) - 1) f)
  simp only [puiseuxPowerSeriesSubst_apply]
  rw [PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.X_pow (Nat.succ_ne_zero n))
    (PowerSeries.HasSubst.X_pow (Nat.succ_ne_zero m)),
    PowerSeries.subst_pow (PowerSeries.HasSubst.X_pow (Nat.succ_ne_zero m)),
    PowerSeries.subst_X (PowerSeries.HasSubst.X_pow (Nat.succ_ne_zero m)),
    ← pow_mul, mul_comm (m + 1) (n + 1)]
  have hpow : (PowerSeries.X : PowerSeries k) ^ ((n + 1) * (m + 1)) =
      PowerSeries.X ^ ((n + 1) * (m + 1) - 1 + 1) :=
    congrArg (PowerSeries.X ^ ·) hm.symm
  rw [hpow]

/-- Naturality of `evalZero` under `puiseuxPowerSeriesSubst`. -/
lemma evalZero_map_puiseuxPowerSeriesSubst {A : Type*} [CommRing A] (m : ℕ)
    {a : PowerSeries A} (ha : a.constantCoeff = 0)
    (G : PowerSeries (PowerSeries A)) :
    evalZero (puiseuxPowerSeriesSubst A m a) (G.map (puiseuxPowerSeriesSubst A m)) =
      puiseuxPowerSeriesSubst A m (evalZero a G) := by
  ext n
  have hψa : (puiseuxPowerSeriesSubst A m a).constantCoeff = 0 := by
    rw [constantCoeff_puiseuxPowerSeriesSubst, ha]
  rw [coeff_evalZero_eq_coeff_eval_trunc hψa _ (Nat.lt_succ_self n),
    PowerSeries.trunc_map, Polynomial.eval_map, Polynomial.eval₂_hom,
    coeff_puiseuxPowerSeriesSubst]
  split_ifs with hdvd
  · rw [← coeff_evalZero_eq_coeff_eval_trunc ha G (Nat.lt_succ_of_le (Nat.div_le_self n (m + 1))),
      coeff_puiseuxPowerSeriesSubst, ite_eq_left hdvd]
  · rw [coeff_puiseuxPowerSeriesSubst, ite_eq_right hdvd]

/-- The field embedding `LaurentSeries k →+* LaurentSeries k` extending `t ↦ s ^ (n + 1)`. -/
def puiseuxLaurentSubst (k : Type*) [Field k] (n : ℕ) :
    LaurentSeries k →+* LaurentSeries k :=
  IsFractionRing.lift
    (A := PowerSeries k) (K := LaurentSeries k) (L := LaurentSeries k)
    (g := (algebraMap (PowerSeries k) (LaurentSeries k)).comp (puiseuxPowerSeriesSubst k n))
    (HahnSeries.ofPowerSeries_injective.comp (puiseuxPowerSeriesSubst_injective n))

@[simp]
lemma puiseuxLaurentSubst_algebraMap (k : Type*) [Field k] (n : ℕ) (f : PowerSeries k) :
    puiseuxLaurentSubst k n (algebraMap (PowerSeries k) (LaurentSeries k) f) =
      algebraMap (PowerSeries k) (LaurentSeries k) (puiseuxPowerSeriesSubst k n f) :=
  IsFractionRing.lift_algebraMap
    (g := (algebraMap (PowerSeries k) (LaurentSeries k)).comp (puiseuxPowerSeriesSubst k n)) _ f

/-- Wrapper type for `LaurentSeries k` viewed as a finite field extension of `LaurentSeries k`
via `t ↦ s ^ (n + 1)`, avoiding typeclass diamonds with `Algebra.id (LaurentSeries k)`. -/
structure PuiseuxLaurent (k : Type u) [Field k] (n : ℕ) where
  /-- Underlying Laurent series in the uniformizer `s`. -/
  toLaurent : LaurentSeries k

namespace PuiseuxLaurent

variable {k : Type u} [Field k] {n : ℕ}

lemma toLaurent_injective (k : Type u) [Field k] (n : ℕ) :
    Function.Injective (toLaurent (k := k) (n := n)) := by
  intro x y h
  cases x
  cases y
  congr

instance : Add (PuiseuxLaurent k n) := ⟨fun x y => ⟨x.toLaurent + y.toLaurent⟩⟩
instance : Sub (PuiseuxLaurent k n) := ⟨fun x y => ⟨x.toLaurent - y.toLaurent⟩⟩
instance : Neg (PuiseuxLaurent k n) := ⟨fun x => ⟨-x.toLaurent⟩⟩
instance : Mul (PuiseuxLaurent k n) := ⟨fun x y => ⟨x.toLaurent * y.toLaurent⟩⟩
instance : Div (PuiseuxLaurent k n) := ⟨fun x y => ⟨x.toLaurent / y.toLaurent⟩⟩
instance : Inv (PuiseuxLaurent k n) := ⟨fun x => ⟨x.toLaurent⁻¹⟩⟩
instance : Zero (PuiseuxLaurent k n) := ⟨⟨0⟩⟩
instance : One (PuiseuxLaurent k n) := ⟨⟨1⟩⟩
instance : SMul ℕ (PuiseuxLaurent k n) := ⟨fun m x => ⟨m • x.toLaurent⟩⟩
instance : SMul ℤ (PuiseuxLaurent k n) := ⟨fun m x => ⟨m • x.toLaurent⟩⟩
instance : SMul NNRat (PuiseuxLaurent k n) := ⟨fun q x => ⟨q • x.toLaurent⟩⟩
instance : SMul ℚ (PuiseuxLaurent k n) := ⟨fun q x => ⟨q • x.toLaurent⟩⟩
instance : Pow (PuiseuxLaurent k n) ℕ := ⟨fun x m => ⟨x.toLaurent ^ m⟩⟩
instance : Pow (PuiseuxLaurent k n) ℤ := ⟨fun x m => ⟨x.toLaurent ^ m⟩⟩
instance : NatCast (PuiseuxLaurent k n) := ⟨fun m => ⟨m⟩⟩
instance : IntCast (PuiseuxLaurent k n) := ⟨fun m => ⟨m⟩⟩
instance : NNRatCast (PuiseuxLaurent k n) := ⟨fun q => ⟨q⟩⟩
instance : RatCast (PuiseuxLaurent k n) := ⟨fun q => ⟨q⟩⟩

instance instField (k : Type u) [Field k] (n : ℕ) : Field (PuiseuxLaurent k n) :=
  Function.Injective.field toLaurent (toLaurent_injective k n)
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Ring isomorphism between `PuiseuxLaurent k n` and `LaurentSeries k`. -/
def toLaurentRingEquiv (k : Type u) [Field k] (n : ℕ) :
    PuiseuxLaurent k n ≃+* LaurentSeries k where
  toFun := toLaurent
  invFun := mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Canonical `LaurentSeries k`-algebra structure on `PuiseuxLaurent k n` via `t ↦ s ^ (n + 1)`. -/
instance instAlgebra (k : Type u) [Field k] (n : ℕ) :
    Algebra (LaurentSeries k) (PuiseuxLaurent k n) :=
  ((toLaurentRingEquiv k n).symm.toRingHom.comp (puiseuxLaurentSubst k n)).toAlgebra

lemma algebraMap_apply (k : Type u) [Field k] (n : ℕ) (z : LaurentSeries k) :
    (algebraMap (LaurentSeries k) (PuiseuxLaurent k n) z).toLaurent =
      puiseuxLaurentSubst k n z := rfl

lemma smul_toLaurent (k : Type u) [Field k] (n : ℕ) (z : LaurentSeries k)
    (x : PuiseuxLaurent k n) :
    (z • x).toLaurent = puiseuxLaurentSubst k n z * x.toLaurent := by
  rw [Algebra.smul_def]
  rfl

/-- `PuiseuxLaurent k n` is a finite-dimensional field extension of `LaurentSeries k`. -/
instance instModuleFinite (k : Type u) [Field k] (n : ℕ) :
    Module.Finite (LaurentSeries k) (PuiseuxLaurent k n) := by
  let gen : Fin (n + 1) → PuiseuxLaurent k n :=
    fun r => ⟨HahnSeries.single (r : ℤ) 1⟩
  let M : Submodule (LaurentSeries k) (PuiseuxLaurent k n) :=
    Submodule.span (LaurentSeries k) (Set.range gen)
  have hsingle_mem : ∀ d : ℤ,
      (⟨HahnSeries.single d (1 : k)⟩ : PuiseuxLaurent k n) ∈ M := by
    intro d
    let m : ℤ := (n + 1 : ℕ)
    have hm_pos : 0 < m := by omega
    let q : ℤ := d / m
    let r_int : ℤ := d % m
    have hr_nonneg : 0 ≤ r_int := Int.emod_nonneg d hm_pos.ne'
    have hr_lt : r_int < m := Int.emod_lt_of_pos d hm_pos
    let r : Fin (n + 1) := ⟨r_int.toNat, by omega⟩
    have hr_cast : (r : ℤ) = r_int := Int.toNat_of_nonneg hr_nonneg
    have hd_eq : m * q + r_int = d := Int.mul_ediv_add_emod d m
    let t_laur : LaurentSeries k := algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X
    have ht_single : puiseuxLaurentSubst k n (t_laur ^ q) =
        HahnSeries.single (m * q) (1 : k) := by
      rw [map_zpow₀, puiseuxLaurentSubst_algebraMap, puiseuxPowerSeriesSubst_X,
        LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X_pow,
        RatFunc.single_one_eq_pow, ← zpow_natCast, ← zpow_mul, ← RatFunc.single_zpow]
    have heq : (⟨HahnSeries.single d (1 : k)⟩ : PuiseuxLaurent k n) = (t_laur ^ q) • gen r := by
      apply toLaurent_injective k n
      rw [smul_toLaurent, ht_single]
      change HahnSeries.single d (1 : k) =
        HahnSeries.single (m * q) (1 : k) * HahnSeries.single (r : ℤ) (1 : k)
      rw [HahnSeries.single_mul_single, one_mul, hr_cast, hd_eq]
    rw [heq]
    exact Submodule.smul_mem M (t_laur ^ q) (Submodule.subset_span ⟨r, rfl⟩)
  have htop : M = ⊤ := by
    rw [eq_top_iff]
    intro z _
    by_cases hz : z.toLaurent = 0
    · have hz0 : z = 0 := toLaurent_injective k n hz
      rw [hz0]
      exact M.zero_mem
    · let p : PowerSeries k := z.toLaurent.powerSeriesPart
      let p_comp : Fin (n + 1) → PowerSeries k := fun i =>
        PowerSeries.mk fun d => PowerSeries.coeff (d * (n + 1) + i.1) p
      have hp_eq : p = ∑ i : Fin (n + 1),
          PowerSeries.X ^ i.1 * puiseuxPowerSeriesSubst k n (p_comp i) := by
        ext d
        rw [map_sum]
        let i₀ : Fin (n + 1) := ⟨d % (n + 1), Nat.mod_lt d (Nat.succ_pos n)⟩
        rw [Finset.sum_eq_single i₀]
        · have hi₀_le : i₀.1 ≤ d := Nat.mod_le d (n + 1)
          have hsub : d - i₀.1 = (d / (n + 1)) * (n + 1) := by
            have hdiv : (n + 1) * (d / (n + 1)) + d % (n + 1) = d := Nat.div_add_mod d (n + 1)
            rw [Nat.mul_comm (d / (n + 1)) (n + 1)]
            change d - d % (n + 1) = (n + 1) * (d / (n + 1))
            omega
          have hdvd : (n + 1) ∣ (d - i₀.1) := by
            rw [hsub]
            exact dvd_mul_left _ _
          rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hi₀_le, coeff_puiseuxPowerSeriesSubst,
            ite_eq_left hdvd, PowerSeries.coeff_mk, hsub, Nat.mul_div_cancel _ (Nat.succ_pos n)]
          have hidx : (d / (n + 1)) * (n + 1) + i₀.1 = d := by
            have hdiv : (n + 1) * (d / (n + 1)) + d % (n + 1) = d := Nat.div_add_mod d (n + 1)
            rw [Nat.mul_comm (d / (n + 1)) (n + 1)]
            exact hdiv
          rw [hidx]
        · intro i _ hi
          rw [PowerSeries.coeff_X_pow_mul']
          split_ifs with hle
          · rw [coeff_puiseuxPowerSeriesSubst]
            split_ifs with hdvd
            · exfalso
              apply hi
              apply Fin.ext
              obtain ⟨q, hq⟩ := hdvd
              have hmod : d % (n + 1) = i.1 := by
                have hdq : d = (n + 1) * q + i.1 := by omega
                rw [hdq, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
              exact hmod.symm
            · rfl
          · rfl
        · intro hi₀
          simp at hi₀
      have hz_sum : z = ∑ i : Fin (n + 1),
          (algebraMap (PowerSeries k) (LaurentSeries k) (p_comp i)) •
            (⟨HahnSeries.single (z.toLaurent.order + (i.1 : ℤ)) (1 : k)⟩ :
              PuiseuxLaurent k n) := by
        apply toLaurent_injective k n
        have hsum_toL :
            (∑ i : Fin (n + 1),
              (algebraMap (PowerSeries k) (LaurentSeries k) (p_comp i)) •
                (⟨HahnSeries.single (z.toLaurent.order + (i.1 : ℤ)) (1 : k)⟩ :
                  PuiseuxLaurent k n)).toLaurent =
            ∑ i : Fin (n + 1),
              (puiseuxLaurentSubst k n (algebraMap (PowerSeries k) (LaurentSeries k) (p_comp i))) *
                HahnSeries.single (z.toLaurent.order + (i.1 : ℤ)) (1 : k) := by
          change (toLaurentRingEquiv k n) (∑ i : Fin (n + 1), _) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact smul_toLaurent k n _ _
        rw [hsum_toL]
        calc
          z.toLaurent = HahnSeries.single z.toLaurent.order (1 : k) *
              (p : LaurentSeries k) :=
            z.toLaurent.single_order_mul_powerSeriesPart.symm
          _ = HahnSeries.single z.toLaurent.order (1 : k) *
              ∑ i : Fin (n + 1),
                HahnSeries.single (i.1 : ℤ) (1 : k) *
                  (algebraMap (PowerSeries k) (LaurentSeries k)
                    (puiseuxPowerSeriesSubst k n (p_comp i))) := by
            congr 1
            rw [hp_eq, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, HahnSeries.ofPowerSeries_X_pow]
            rfl
          _ = ∑ i : Fin (n + 1),
              (puiseuxLaurentSubst k n (algebraMap (PowerSeries k) (LaurentSeries k) (p_comp i))) *
                HahnSeries.single (z.toLaurent.order + (i.1 : ℤ)) (1 : k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [puiseuxLaurentSubst_algebraMap, ← mul_assoc, HahnSeries.single_mul_single, one_mul,
              mul_comm]
      rw [hz_sum]
      exact Submodule.sum_mem M fun i _ => Submodule.smul_mem M _ (hsingle_mem _)
  exact Module.Finite.of_fg_top
    (Submodule.fg_iff_exists_fin_generating_family.mpr ⟨n + 1, gen, htop⟩)

end PuiseuxLaurent

/-- For every `n : ℕ`, there exists a field embedding `LaurentSeries k →+* AlgebraicClosure (LaurentSeries k)`
whose composition with `t ↦ s ^ (n + 1)` equals the canonical `algebraMap`. -/
lemma exists_laurentEmbedding_algebraicClosure (k : Type u) [Field k] (n : ℕ) :
    ∃ ι : LaurentSeries k →+* AlgebraicClosure (LaurentSeries k),
      ι.comp (puiseuxLaurentSubst k n) =
        algebraMap (LaurentSeries k) (AlgebraicClosure (LaurentSeries k)) := by
  let emb : PuiseuxLaurent k n →ₐ[LaurentSeries k] AlgebraicClosure (LaurentSeries k) :=
    IsAlgClosed.lift (M := AlgebraicClosure (LaurentSeries k))
      (R := LaurentSeries k) (S := PuiseuxLaurent k n)
  let ι : LaurentSeries k →+* AlgebraicClosure (LaurentSeries k) :=
    emb.toRingHom.comp (PuiseuxLaurent.toLaurentRingEquiv k n).symm.toRingHom
  refine ⟨ι, ?_⟩
  ext z
  change emb ⟨puiseuxLaurentSubst k n z⟩ =
    algebraMap (LaurentSeries k) (AlgebraicClosure (LaurentSeries k)) z
  have hmem : (⟨puiseuxLaurentSubst k n z⟩ : PuiseuxLaurent k n) =
      algebraMap (LaurentSeries k) (PuiseuxLaurent k n) z := rfl
  rw [hmem, emb.commutes]

end PuiseuxExtensions

section MainDeformation

/-- The formal deformation `F(x, t) = x^e + t · (λ + μ·x + x^2·g₂(x)) + t^2 · H(x, t)` in
`(PowerSeries k)⟦X⟧` (`k[[t]][[x]]`). -/
def deformationSeries {k : Type*} [CommRing k] (e : ℕ) (lam mu : k)
    (g₂ : PowerSeries k) (H : PowerSeries (PowerSeries k)) :
    PowerSeries (PowerSeries k) :=
  let t : PowerSeries k := PowerSeries.X
  let g : PowerSeries k :=
    PowerSeries.C lam + PowerSeries.C mu * PowerSeries.X + PowerSeries.X ^ 2 * g₂
  PowerSeries.X ^ e + PowerSeries.C t * g.map PowerSeries.C + PowerSeries.C (t ^ 2) * H

lemma derivative_deformationSeries {k : Type*} [CommRing k] (e : ℕ) (lam mu : k)
    (g₂ : PowerSeries k) (H : PowerSeries (PowerSeries k)) :
    let t : PowerSeries k := PowerSeries.X
    let g : PowerSeries k :=
      PowerSeries.C lam + PowerSeries.C mu * PowerSeries.X + PowerSeries.X ^ 2 * g₂
    PowerSeries.derivative (deformationSeries e lam mu g₂ H) =
      PowerSeries.C (PowerSeries.C (e : k)) * PowerSeries.X ^ (e - 1) +
        PowerSeries.C t * (PowerSeries.derivative g).map PowerSeries.C +
        PowerSeries.C (t ^ 2) * PowerSeries.derivative H := by
  intro t g
  unfold deformationSeries
  rw [map_add, map_add, PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one,
    derivative_C_mul, derivative_C_mul, derivative_map]
  have he : (e : PowerSeries (PowerSeries k)) = PowerSeries.C (PowerSeries.C (e : k)) := by
    rw [map_natCast, map_natCast]
  rw [he]

lemma second_derivative_deformationSeries {k : Type*} [CommRing k] {e : ℕ} (he : 2 ≤ e)
    (lam mu : k) (g₂ : PowerSeries k) (H : PowerSeries (PowerSeries k)) :
    let t : PowerSeries k := PowerSeries.X
    let g : PowerSeries k :=
      PowerSeries.C lam + PowerSeries.C mu * PowerSeries.X + PowerSeries.X ^ 2 * g₂
    PowerSeries.derivative (PowerSeries.derivative (deformationSeries e lam mu g₂ H)) =
      PowerSeries.C (PowerSeries.C ((e : k) * ((e - 1 : ℕ) : k))) * PowerSeries.X ^ (e - 2) +
        PowerSeries.C t * (PowerSeries.derivative (PowerSeries.derivative g)).map PowerSeries.C +
        PowerSeries.C (t ^ 2) * PowerSeries.derivative (PowerSeries.derivative H) := by
  intro t g
  rw [derivative_deformationSeries, map_add, map_add, derivative_C_mul,
    PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one,
    derivative_C_mul, derivative_map, derivative_C_mul]
  have hsub : e - 1 - 1 = e - 2 := by omega
  have hc : PowerSeries.C (PowerSeries.C (e : k)) *
      ((e - 1 : ℕ) : PowerSeries (PowerSeries k)) =
      PowerSeries.C (PowerSeries.C ((e : k) * ((e - 1 : ℕ) : k))) := by
    have hm1 : ((e - 1 : ℕ) : PowerSeries (PowerSeries k)) =
        PowerSeries.C (PowerSeries.C ((e - 1 : ℕ) : k)) := by
      rw [← map_natCast PowerSeries.C (e - 1), ← map_natCast PowerSeries.C (e - 1)]
    rw [hm1, ← map_mul, ← map_mul]
  rw [hsub, ← mul_assoc, hc]

lemma coeff_zero_derivative_g {k : Type*} [CommRing k] (lam mu : k) (g₂ : PowerSeries k) :
    PowerSeries.coeff 0
      (PowerSeries.derivative
        (PowerSeries.C lam + PowerSeries.C mu * PowerSeries.X + PowerSeries.X ^ 2 * g₂)) = mu := by
  rw [PowerSeries.coeff_derivative, Nat.cast_zero, zero_add, zero_add, mul_one,
    map_add, map_add, PowerSeries.coeff_C, ite_eq_right one_ne_zero, zero_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one,
    PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide), add_zero]

lemma ψ_deformationSeries {k : Type*} [CommRing k]
    (ψ : PowerSeries (PowerSeries k) →+* PowerSeries k) (e : ℕ) (lam mu : k)
    (g₂ : PowerSeries k) (H : PowerSeries (PowerSeries k)) :
    ψ (deformationSeries e lam mu g₂ H) =
      (ψ PowerSeries.X) ^ e +
        ψ (PowerSeries.C PowerSeries.X) *
          (ψ (PowerSeries.C (PowerSeries.C lam)) +
            ψ (PowerSeries.C (PowerSeries.C mu)) * ψ PowerSeries.X +
            (ψ PowerSeries.X) ^ 2 * ψ (g₂.map PowerSeries.C)) +
        (ψ (PowerSeries.C PowerSeries.X)) ^ 2 * ψ H := by
  have hg_map :
      (PowerSeries.C lam + PowerSeries.C mu * PowerSeries.X +
          PowerSeries.X ^ 2 * g₂).map PowerSeries.C =
        PowerSeries.C (PowerSeries.C lam) + PowerSeries.C (PowerSeries.C mu) * PowerSeries.X +
          PowerSeries.X ^ 2 * g₂.map PowerSeries.C := by
    simp only [map_add, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X]
  unfold deformationSeries
  dsimp only
  rw [hg_map, ψ.map_add, ψ.map_add, ψ.map_pow, ψ.map_mul, ψ.map_add, ψ.map_add,
    ψ.map_mul, ψ.map_mul, ψ.map_pow, ψ.map_mul,
    map_pow (PowerSeries.C : PowerSeries k →+* PowerSeries (PowerSeries k)), ψ.map_pow]

lemma ψ_second_derivative_deformationSeries {k : Type*} [CommRing k]
    (ψ : PowerSeries (PowerSeries k) →+* PowerSeries k) {e : ℕ} (he : 2 ≤ e)
    (lam mu : k) (g₂ : PowerSeries k) (H : PowerSeries (PowerSeries k)) :
    ψ (PowerSeries.derivative (PowerSeries.derivative (deformationSeries e lam mu g₂ H))) =
      ψ (PowerSeries.C (PowerSeries.C ((e : k) * ((e - 1 : ℕ) : k)))) * (ψ PowerSeries.X) ^ (e - 2) +
        ψ (PowerSeries.C PowerSeries.X) *
          ψ ((PowerSeries.derivative (PowerSeries.derivative
            (PowerSeries.C lam + PowerSeries.C mu * PowerSeries.X + PowerSeries.X ^ 2 * g₂))).map
              PowerSeries.C) +
        (ψ (PowerSeries.C PowerSeries.X)) ^ 2 *
          ψ (PowerSeries.derivative (PowerSeries.derivative H)) := by
  rw [second_derivative_deformationSeries he]
  rw [ψ.map_add, ψ.map_add, ψ.map_mul, ψ.map_pow, ψ.map_mul, ψ.map_mul,
    map_pow (PowerSeries.C : PowerSeries k →+* PowerSeries (PowerSeries k)), ψ.map_pow]

/-- **Weierstrass preparation for `∂F/∂x` over `k[[t]]`**:
`∂F/∂x = U · P` where `U` is a unit in `(PowerSeries k)⟦X⟧` with `U(x, 0) = e`, and
`P ∈ (PowerSeries k)[X]` is monic of degree `e - 1` with non-leading coefficients in `(t)`
and constant coefficient `P.coeff 0 ≡ (μ / e) · t (mod t^2)`. -/
theorem weierstrassPrep_deriv {k : Type*} [Field k] [CharZero k]
    (e : ℕ) (he : 2 ≤ e) (lam mu : k) (g₂ : PowerSeries k)
    (H : PowerSeries (PowerSeries k)) :
    let F := deformationSeries e lam mu g₂ H
    let t : PowerSeries k := PowerSeries.X
    ∃ (U : (PowerSeries (PowerSeries k))ˣ) (P : (PowerSeries k)[X]),
      P.Monic ∧
      P.natDegree = e - 1 ∧
      (∀ i < e - 1, P.coeff i ∈ Ideal.span {t}) ∧
      PowerSeries.derivative F = (U : PowerSeries (PowerSeries k)) * (P : PowerSeries (PowerSeries k)) ∧
      (U : PowerSeries (PowerSeries k)).map PowerSeries.constantCoeff = PowerSeries.C (e : k) ∧
      P.coeff 0 - PowerSeries.C (mu / (e : k)) * t ∈ Ideal.span {t ^ 2} := by
  intro F t
  let R := PowerSeries k
  let f' : PowerSeries R := PowerSeries.derivative F
  have he_ne : (e : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf'_mod : f'.map PowerSeries.constantCoeff =
      PowerSeries.C (e : k) * PowerSeries.X ^ (e - 1) := by
    change (PowerSeries.derivative (deformationSeries e lam mu g₂ H)).map
      PowerSeries.constantCoeff = _
    simp only [derivative_deformationSeries, map_add, map_mul, map_pow,
      PowerSeries.map_C, PowerSeries.map_X, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero 1), map_zero, zero_mul, add_zero]
  have hf'_res_eq :
      (f'.map (IsLocalRing.residue R)).map (PowerSeries.residueFieldOfPowerSeries (k := k)).toRingHom =
        PowerSeries.C (e : k) * PowerSeries.X ^ (e - 1) := by
    change ((PowerSeries.map (PowerSeries.residueFieldOfPowerSeries (k := k)).toRingHom).comp
      (PowerSeries.map (IsLocalRing.residue R))) f' = _
    rw [← PowerSeries.map_comp, residueFieldOfPowerSeries_comp_residue, hf'_mod]
  have hCX_ne : PowerSeries.C (e : k) * PowerSeries.X ^ (e - 1) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (PowerSeries.coeff (e - 1)) h0
    rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl, map_zero] at hcoeff
    exact he_ne hcoeff
  have hf'_res_ne : f'.map (IsLocalRing.residue R) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hf'_res_eq
    exact hCX_ne hf'_res_eq.symm
  have hord : (f'.map (IsLocalRing.residue R)).order = (e - 1 : ℕ) := by
    rw [← order_map_ringEquiv (PowerSeries.residueFieldOfPowerSeries (k := k)),
      RingEquiv.toRingHom_eq_coe]
    change ((f'.map (IsLocalRing.residue R)).map
      (PowerSeries.residueFieldOfPowerSeries (k := k)).toRingHom).order = (e - 1 : ℕ)
    rw [hf'_res_eq, PowerSeries.order_eq_nat]
    refine ⟨?_, ?_⟩
    · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]
      exact he_ne
    · intro i hi
      rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right hi.ne]
  have hAdic : IsAdicComplete (IsLocalRing.maximalIdeal R) R :=
    isAdicComplete_maximalIdeal_powerSeries k
  obtain ⟨P, Uval, hW⟩ := @PowerSeries.exists_isWeierstrassFactorization R _ _ hAdic f' hf'_res_ne
  have hP_monic : P.Monic := hW.isDistinguishedAt.monic
  have hP_deg : P.natDegree = e - 1 := by
    rw [hW.natDegree_eq_toNat_order_map, hord, ENat.toNat_natCast]
  have hP_mem : ∀ i < e - 1, P.coeff i ∈ Ideal.span {t} := by
    intro i hi
    rw [← PowerSeries.maximalIdeal_eq_span_X]
    exact hW.isDistinguishedAt.mem (hP_deg.symm ▸ hi)
  let U : (PowerSeries R)ˣ := hW.isUnit.unit
  have hfac : f' = (U : PowerSeries R) * (P : PowerSeries R) := by
    rw [mul_comm]
    exact hW.eq_mul
  have hP_mod : P.map PowerSeries.constantCoeff = Polynomial.X ^ (e - 1) := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    by_cases hi : i = e - 1
    · subst hi
      rw [ite_eq_left rfl, ← hP_deg]
      change PowerSeries.constantCoeff P.leadingCoeff = 1
      rw [hP_monic.leadingCoeff, map_one]
    · rw [ite_eq_right hi]
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hmem := hP_mem i hlt
        rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at hmem
        exact hmem
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg.symm ▸ hgt), map_zero]
  have hU_mod : (U : PowerSeries R).map PowerSeries.constantCoeff = PowerSeries.C (e : k) := by
    have hmap := congrArg (PowerSeries.map PowerSeries.constantCoeff) hfac
    rw [hf'_mod, map_mul, ← Polynomial.polynomial_map_coe, hP_mod, Polynomial.coe_pow,
      Polynomial.coe_X] at hmap
    exact PowerSeries.mul_X_pow_cancel hmap.symm
  have hcoeff0 :
      PowerSeries.coeff 0 (U : PowerSeries R) * P.coeff 0 =
        t * PowerSeries.C mu +
          t ^ 2 * PowerSeries.coeff 0 (PowerSeries.derivative H) := by
    have h0 := congrArg (PowerSeries.coeff 0) hfac
    have hrhs : PowerSeries.coeff 0 ((U : PowerSeries R) * (P : PowerSeries R)) =
        PowerSeries.coeff 0 (U : PowerSeries R) * P.coeff 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    have hlhs : PowerSeries.coeff 0 f' =
        t * PowerSeries.C mu +
          t ^ 2 * PowerSeries.coeff 0 (PowerSeries.derivative H) := by
      change PowerSeries.coeff 0 (PowerSeries.derivative (deformationSeries e lam mu g₂ H)) = _
      rw [derivative_deformationSeries, map_add, map_add, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow, ite_eq_right (by omega), mul_zero, zero_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
        coeff_zero_derivative_g]
    rw [hrhs, hlhs] at h0
    exact h0.symm
  have hP0_mem : P.coeff 0 ∈ Ideal.span {t} := hP_mem 0 (by omega)
  obtain ⟨q₀, hq₀⟩ := Ideal.mem_span_singleton.mp hP0_mem
  have hq₀_eq : PowerSeries.coeff 0 (U : PowerSeries R) * q₀ =
      PowerSeries.C mu + t * PowerSeries.coeff 0 (PowerSeries.derivative H) := by
    apply PowerSeries.X_mul_cancel
    have hl : t * (PowerSeries.coeff 0 (U : PowerSeries R) * q₀) =
        PowerSeries.coeff 0 (U : PowerSeries R) * (t * q₀) := by ring
    have hr : t * (PowerSeries.C mu + t * PowerSeries.coeff 0 (PowerSeries.derivative H)) =
        t * PowerSeries.C mu + t ^ 2 * PowerSeries.coeff 0 (PowerSeries.derivative H) := by ring
    rw [hl, ← hq₀, hr]
    exact hcoeff0
  have hU0_const : PowerSeries.constantCoeff (PowerSeries.coeff 0 (U : PowerSeries R)) =
      (e : k) := by
    have h := congrArg (PowerSeries.coeff 0) hU_mod
    simpa [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h
  have hq₀_const : PowerSeries.constantCoeff q₀ = mu / (e : k) := by
    have hc := congrArg PowerSeries.constantCoeff hq₀_eq
    rw [map_mul, hU0_const, map_add, PowerSeries.constantCoeff_C, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, add_zero] at hc
    exact eq_div_of_mul_eq he_ne (mul_comm (e : k) _ ▸ hc)
  have hP0_cong : P.coeff 0 - PowerSeries.C (mu / (e : k)) * t ∈ Ideal.span {t ^ 2} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro m hm
    have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl
    · rw [map_sub, hq₀, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        PowerSeries.constantCoeff_X, zero_mul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
        mul_zero, sub_self]
    · rw [map_sub, hq₀, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hq₀_const, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_one_X, mul_one, sub_self]
  exact ⟨U, P, hP_monic, hP_deg, hP_mem, hfac, hU_mod, hP0_cong⟩

/-- **Case `e = 2`** of Spencer Lemma 2.10: `∂F/∂x = U · (X - C r)` with `r ∈ (t)`,
`(∂²F/∂x²)(r)` is a unit in `k[[t]]` (`≡ 2 mod t`), and `F(r, t) ≡ λ · t (mod t^2)`. -/
theorem formalSplitting_deg_two {k : Type*} [Field k] [CharZero k]
    (lam mu : k) (g₂ : PowerSeries k) (H : PowerSeries (PowerSeries k)) :
    let F := deformationSeries 2 lam mu g₂ H
    let t : PowerSeries k := PowerSeries.X
    ∃ (U : (PowerSeries (PowerSeries k))ˣ) (P : (PowerSeries k)[X]) (r : PowerSeries k),
      P.Monic ∧
      P.natDegree = 1 ∧
      P = Polynomial.X - Polynomial.C r ∧
      r ∈ Ideal.span {t} ∧
      PowerSeries.derivative F = (U : PowerSeries (PowerSeries k)) * (P : PowerSeries (PowerSeries k)) ∧
      evalZero r (PowerSeries.derivative F) = 0 ∧
      IsUnit (evalZero r (PowerSeries.derivative (PowerSeries.derivative F))) ∧
      evalZero r (PowerSeries.derivative (PowerSeries.derivative F)) ≠ 0 ∧
      evalZero r (PowerSeries.derivative (PowerSeries.derivative F)) -
        PowerSeries.C (2 : k) ∈ Ideal.span {t} ∧
      evalZero r F - PowerSeries.C lam * t ∈ Ideal.span {t ^ 2} := by
  intro F t
  obtain ⟨U, P, hP_monic, hP_deg, hP_mem, hfac, _, _⟩ :=
    weierstrassPrep_deriv 2 le_rfl lam mu g₂ H
  let r : PowerSeries k := -P.coeff 0
  have hP_eq : P = Polynomial.X - Polynomial.C r := by
    refine Polynomial.ext fun m => ?_
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases m with _ | _ | m
    · simp [r]
    · rw [ite_eq_left rfl, ite_eq_right (Nat.add_one_ne_zero 0), sub_zero]
      change P.coeff 1 = 1
      rw [← (show P.natDegree = 1 from hP_deg)]
      exact hP_monic.leadingCoeff
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
      have hlt : P.natDegree < m + 2 := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  have hr_mem : r ∈ Ideal.span {t} := Submodule.neg_mem _ (hP_mem 0 (by omega))
  have hr_const : r.constantCoeff = 0 := PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp hr_mem)
  have heval_deriv : evalZero r (PowerSeries.derivative F) = 0 := by
    rw [hfac, ← coe_evalZeroHom hr_const, map_mul, coe_evalZeroHom, evalZero_coe hr_const,
      hP_eq, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero]
  have hsecond : evalZero r (PowerSeries.derivative (PowerSeries.derivative F)) -
      PowerSeries.C (2 : k) ∈ Ideal.span {t} := by
    change evalZero r (PowerSeries.derivative (PowerSeries.derivative (deformationSeries 2 lam mu g₂ H))) -
      PowerSeries.C (2 : k) ∈ Ideal.span {t}
    rw [second_derivative_deformationSeries le_rfl,
      show (((2 : ℕ) : k) * ((2 - 1 : ℕ) : k)) = (2 : k) by norm_num,
      Nat.sub_self, pow_zero, mul_one, ← coe_evalZeroHom hr_const]
    simp only [map_add, map_mul, coe_evalZeroHom, evalZero_C]
    rw [add_assoc, add_sub_cancel_left]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self t))
      (Ideal.mul_mem_right _ _
        (by rw [pow_two]; exact Ideal.mul_mem_left _ t (Ideal.mem_span_singleton_self t)))
  have hsecond_const :
      PowerSeries.constantCoeff (evalZero r (PowerSeries.derivative (PowerSeries.derivative F))) =
        (2 : k) := by
    have h0 := PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp hsecond)
    rw [map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at h0
    exact h0
  have hsecond_unit : IsUnit (evalZero r (PowerSeries.derivative (PowerSeries.derivative F))) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hsecond_const]
    exact Ne.isUnit (by norm_num)
  have hsecond_ne : evalZero r (PowerSeries.derivative (PowerSeries.derivative F)) ≠ 0 :=
    hsecond_unit.ne_zero
  have hval_cong : evalZero r F - PowerSeries.C lam * t ∈ Ideal.span {t ^ 2} := by
    change evalZero r (deformationSeries 2 lam mu g₂ H) - PowerSeries.C lam * t ∈ Ideal.span {t ^ 2}
    unfold deformationSeries
    rw [← coe_evalZeroHom hr_const]
    simp only [map_add, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
      coe_evalZeroHom, evalZero_C, evalZero_X hr_const]
    obtain ⟨r₀, hr₀⟩ := Ideal.mem_span_singleton.mp hr_mem
    have hrearr :
        r ^ 2 +
          t * (PowerSeries.C lam + PowerSeries.C mu * r +
            r ^ 2 * evalZero r (g₂.map PowerSeries.C)) +
          t ^ 2 * evalZero r H -
          PowerSeries.C lam * t =
        t ^ 2 * (r₀ ^ 2 + PowerSeries.C mu * r₀ +
          t * r₀ ^ 2 * evalZero r (g₂.map PowerSeries.C) + evalZero r H) := by
      rw [hr₀]
      ring
    rw [hrearr]
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  exact ⟨U, P, r, hP_monic, hP_deg, hP_eq, hr_mem, hfac, heval_deriv, hsecond_unit,
    hsecond_ne, hsecond, hval_cong⟩

/-- Helper: in `k[X]` with `CharZero k`, `e ≥ 3`, and `mu ≠ 0`, the reduced polynomial
`X ^ (e - 1) + C (mu / e)` is separable and splits into `e - 1` distinct nonzero roots. -/
lemma reduced_poly_roots {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {e : ℕ} (he : 3 ≤ e) {mu : k} (hmu : mu ≠ 0) :
    let Q₀ : k[X] := Polynomial.X ^ (e - 1) + Polynomial.C (mu / (e : k))
    ∃ y : Fin (e - 1) → k,
      Function.Injective y ∧
      (∀ j, (e : k) * y j ^ (e - 1) + mu = 0) ∧
      (∀ j, y j ≠ 0) ∧
      Q₀ = ∏ j : Fin (e - 1), (Polynomial.X - Polynomial.C (y j)) := by
  intro Q₀
  have he_ne : (e : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : ((e - 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_ne : -(mu / (e : k)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hmu he_ne)
  have hQ₀_eq : Q₀ = Polynomial.X ^ (e - 1) - Polynomial.C (-(mu / (e : k))) := by
    simp [Q₀, sub_neg_eq_add]
  have hsep : Q₀.Separable := by
    rw [hQ₀_eq]
    exact Polynomial.separable_X_pow_sub_C (-(mu / (e : k))) hm_ne hc_ne
  have hsplits : Q₀.Splits := IsAlgClosed.splits Q₀
  have hdeg : Q₀.natDegree = e - 1 := by
    simp [Q₀]
  have hcard : Q₀.roots.card = e - 1 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hnodup : Q₀.roots.Nodup := Polynomial.nodup_roots hsep
  classical
  let eFin : Q₀.roots.toFinset ≃ Fin (e - 1) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, hcard])
  let y : Fin (e - 1) → k := fun j => (eFin.symm j).1
  have hy_inj : Function.Injective y :=
    Subtype.val_injective.comp eFin.symm.injective
  have hy_mem : ∀ j, y j ∈ Q₀.roots := fun j => Multiset.mem_toFinset.mp (eFin.symm j).2
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hy_eq : ∀ j, (e : k) * y j ^ (e - 1) + mu = 0 := by
    intro j
    have hroot : Q₀.IsRoot (y j) := (Polynomial.mem_roots hQ₀_ne).mp (hy_mem j)
    simp only [Q₀, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hroot
    have hmul := congrArg ((e : k) * ·) hroot
    rw [mul_add, mul_div_cancel₀ _ he_ne, mul_zero] at hmul
    exact hmul
  have hy_ne : ∀ j, y j ≠ 0 := by
    intro j hy0
    have h0 := hy_eq j
    rw [hy0, zero_pow (by omega), mul_zero, zero_add] at h0
    exact hmu h0
  have hprod : Q₀ = ∏ j : Fin (e - 1), (Polynomial.X - Polynomial.C (y j)) := by
    have hmonic : Q₀.Monic := Polynomial.monic_X_pow_add_C _ (by omega)
    have hsp := hsplits.eq_prod_roots_of_monic hmonic
    have hfinset : (∏ j : Fin (e - 1), (Polynomial.X - Polynomial.C (y j))) =
        ∏ z ∈ Q₀.roots.toFinset, (Polynomial.X - Polynomial.C z) := by
      rw [← Finset.prod_coe_sort Q₀.roots.toFinset (fun z => Polynomial.X - Polynomial.C z)]
      exact Fintype.prod_equiv eFin.symm _ _ fun _ => rfl
    rw [hsp, hfinset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup]
  exact ⟨y, hy_inj, hy_eq, hy_ne, hprod⟩

/-- **Case `e ≥ 3`** of Spencer Lemma 2.10: passing to `S = PowerSeries k` along `t ↦ s ^ (e - 1)`,
the Weierstrass polynomial `P` splits completely into `e - 1` distinct roots `x_j = s · ỹ_j ∈ (s)`,
every critical point is simple (`(∂²F/∂x²)(x_j)` has nonzero `s^(e-2)` coefficient), and the
`e - 1` critical values `v_j = F(x_j, s^(e-1))` are pairwise distinct with common leading term
`λ · s^(e-1)` and distinct `s^e` coefficients `-(e - 1) · y_j^e`. -/
theorem formalSplitting_deg_ge_three {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (e : ℕ) (he : 3 ≤ e) (lam mu : k) (hmu : mu ≠ 0)
    (g₂ : PowerSeries k) (H : PowerSeries (PowerSeries k)) :
    let F := deformationSeries e lam mu g₂ H
    let φ := puiseuxPowerSeriesSubst k (e - 2)
    let s : PowerSeries k := PowerSeries.X
    ∃ (U : (PowerSeries (PowerSeries k))ˣ) (P : (PowerSeries k)[X])
      (y : Fin (e - 1) → k) (ytilde x : Fin (e - 1) → PowerSeries k),
      P.Monic ∧
      P.natDegree = e - 1 ∧
      (∀ i < e - 1, P.coeff i ∈ Ideal.span {s}) ∧
      PowerSeries.derivative F = (U : PowerSeries (PowerSeries k)) * (P : PowerSeries (PowerSeries k)) ∧
      Function.Injective y ∧
      (∀ j, (e : k) * y j ^ (e - 1) + mu = 0) ∧
      (∀ j, ytilde j - PowerSeries.C (y j) ∈ Ideal.span {s}) ∧
      (∀ j, x j = s * ytilde j) ∧
      (∀ j, x j ∈ Ideal.span {s}) ∧
      Function.Injective x ∧
      P.map φ = ∏ j : Fin (e - 1), (Polynomial.X - Polynomial.C (x j)) ∧
      (∀ j, (P.map φ).eval (x j) = 0 ∧ (P.map φ).derivative.eval (x j) ≠ 0) ∧
      (∀ j, evalZero (x j) ((PowerSeries.derivative F).map φ) = 0) ∧
      (∀ j, evalZero (x j) ((PowerSeries.derivative (PowerSeries.derivative F)).map φ) ≠ 0) ∧
      (∀ j, evalZero (x j) ((PowerSeries.derivative (PowerSeries.derivative F)).map φ) -
        PowerSeries.C ((e : k) * ((e - 1 : ℕ) : k) * y j ^ (e - 2)) * s ^ (e - 2) ∈
          Ideal.span {s ^ (e - 1)}) ∧
      Function.Injective (fun j => evalZero (x j) (F.map φ)) ∧
      (∀ j, evalZero (x j) (F.map φ) -
        (PowerSeries.C lam * s ^ (e - 1) -
          PowerSeries.C (((e - 1 : ℕ) : k) * y j ^ e) * s ^ e) ∈ Ideal.span {s ^ (e + 1)}) ∧
      (∀ j, evalZero (x j) (F.map φ) - PowerSeries.C lam * s ^ (e - 1) ∈ Ideal.span {s ^ e}) := by
  intro F φ s
  obtain ⟨U, P, hP_monic, hP_deg, hP_mem, hfac, _, hP0_cong⟩ :=
    weierstrassPrep_deriv e (by omega) lam mu g₂ H
  have he_ne : (e : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : ((e - 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_idx : e - 2 + 1 = e - 1 := by omega
  let p_div_t : ℕ → PowerSeries k := fun i =>
    PowerSeries.mk fun n => PowerSeries.coeff (n + 1) (P.coeff i)
  have hp_div_eq : ∀ i < e - 1, P.coeff i = s * p_div_t i := by
    intro i hi
    have hconst : PowerSeries.constantCoeff (P.coeff i) = 0 :=
      PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp (hP_mem i hi))
    have heq := PowerSeries.eq_X_mul_shift_add_const (P.coeff i)
    rw [hconst, map_zero, add_zero] at heq
    exact heq
  have hp0_const : PowerSeries.constantCoeff (p_div_t 0) = mu / (e : k) := by
    have h1 : PowerSeries.coeff 1 (P.coeff 0 - PowerSeries.C (mu / (e : k)) * s) = 0 :=
      PowerSeries.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hP0_cong) 1 (by decide)
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one, sub_eq_zero] at h1
    change PowerSeries.coeff 1 (P.coeff 0) = mu / (e : k) at h1
    simpa [p_div_t, ← PowerSeries.coeff_zero_eq_constantCoeff_apply] using h1
  let Q : (PowerSeries k)[X] :=
    Polynomial.X ^ (e - 1) +
      ∑ i ∈ Finset.range (e - 1), Polynomial.monomial i (s ^ i * φ (p_div_t i))
  have hQ_tail_deg :
      (∑ i ∈ Finset.range (e - 1), Polynomial.monomial i (s ^ i * φ (p_div_t i))).degree <
        (e - 1 : ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_monomial, ite_eq_right (by omega)]
  have hQ_monic : Q.Monic := Polynomial.monic_X_pow_add hQ_tail_deg
  have hQ_deg : Q.natDegree = e - 1 := by
    have hdeg_eq : Q.degree = ((e - 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt (by simpa [Polynomial.degree_X_pow] using hQ_tail_deg),
        Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq
  have hQ_mod : Q.map PowerSeries.constantCoeff =
      Polynomial.X ^ (e - 1) + Polynomial.C (mu / (e : k)) := by
    ext m
    rw [Polynomial.coeff_map]
    conv_rhs => rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    rcases Nat.lt_trichotomy m (e - 1) with hm_lt | rfl | hm_gt
    · have hm_range : m ∈ Finset.range (e - 1) := Finset.mem_range.mpr hm_lt
      have hQm : Q.coeff m = s ^ m * φ (p_div_t m) := by
        dsimp [Q]
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right hm_lt.ne, zero_add,
          Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
        · rw [Polynomial.coeff_monomial, ite_eq_left rfl]
        · intro i _ him
          rw [Polynomial.coeff_monomial, ite_eq_right him]
        · intro hnm
          exact absurd hm_range hnm
      rw [hQm, ite_eq_right hm_lt.ne, zero_add]
      cases m with
      | zero =>
        rw [ite_eq_left rfl, pow_zero, one_mul, constantCoeff_puiseuxPowerSeriesSubst, hp0_const]
      | succ m' =>
        rw [ite_eq_right (Nat.succ_ne_zero m'), map_mul, map_pow, PowerSeries.constantCoeff_X,
          zero_pow (Nat.succ_ne_zero m'), zero_mul]
    · rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero]
      have hQm : Q.coeff (e - 1) = 1 := by
        rw [← hQ_deg]
        exact hQ_monic.leadingCoeff
      rw [hQm, map_one]
    · rw [ite_eq_right hm_gt.ne', ite_eq_right (by omega), zero_add]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg.symm ▸ hm_gt), map_zero]
  obtain ⟨y, hy_inj, hy_eq, hy_ne, _⟩ := reduced_poly_roots he hmu
  have hy_hensel : ∀ j : Fin (e - 1),
      ∃ a : PowerSeries k, Q.IsRoot a ∧ a - PowerSeries.C (y j) ∈ Ideal.span {s} := by
    intro j
    have hroot0 : PowerSeries.constantCoeff (Q.eval (PowerSeries.C (y j))) = 0 := by
      have hev : PowerSeries.constantCoeff (Q.eval (PowerSeries.C (y j))) =
          (Q.map PowerSeries.constantCoeff).eval (y j) := by
        rw [← Polynomial.eval_map_apply PowerSeries.constantCoeff (PowerSeries.C (y j)),
          PowerSeries.constantCoeff_C]
      rw [hev, hQ_mod, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      have h := congrArg ((e : k)⁻¹ * ·) (hy_eq j)
      rw [mul_add, mul_zero, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul,
        inv_mul_eq_div] at h
      exact h
    have hev_mem : Q.eval (PowerSeries.C (y j)) ∈ Ideal.span {s} :=
      Ideal.mem_span_singleton.mpr (PowerSeries.X_dvd_iff.mpr hroot0)
    have hderiv_const :
        PowerSeries.constantCoeff (Q.derivative.eval (PowerSeries.C (y j))) =
          ((e - 1 : ℕ) : k) * y j ^ (e - 2) := by
      have hev : PowerSeries.constantCoeff (Q.derivative.eval (PowerSeries.C (y j))) =
          (Q.map PowerSeries.constantCoeff).derivative.eval (y j) := by
        rw [← Polynomial.eval_map_apply PowerSeries.constantCoeff (PowerSeries.C (y j)),
          PowerSeries.constantCoeff_C, Polynomial.derivative_map]
      rw [hev, hQ_mod, Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
        Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hsub : e - 1 - 1 = e - 2 := by omega
      rw [hsub]
    have hderiv_ne : PowerSeries.constantCoeff (Q.derivative.eval (PowerSeries.C (y j))) ≠ 0 := by
      rw [hderiv_const]
      exact mul_ne_zero hm_ne (pow_ne_zero _ (hy_ne j))
    let c : k := PowerSeries.constantCoeff (Q.derivative.eval (PowerSeries.C (y j)))
    have hdiff_mem : Q.derivative.eval (PowerSeries.C (y j)) - PowerSeries.C c ∈ Ideal.span {s} := by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
        sub_self]
    have hq_eq : Ideal.Quotient.mk (Ideal.span {s}) (Q.derivative.eval (PowerSeries.C (y j))) =
        Ideal.Quotient.mk (Ideal.span {s}) (PowerSeries.C c) :=
      Ideal.Quotient.eq.mpr hdiff_mem
    have hderiv_unit :
        IsUnit (Ideal.Quotient.mk (Ideal.span {s}) (Q.derivative.eval (PowerSeries.C (y j)))) := by
      rw [hq_eq]
      exact IsUnit.map (Ideal.Quotient.mk _) (IsUnit.map PowerSeries.C (Ne.isUnit hderiv_ne))
    exact HenselianRing.is_henselian Q hQ_monic (PowerSeries.C (y j)) hev_mem hderiv_unit
  choose ytilde hytilde_root hytilde_mem using hy_hensel
  have hytilde_const : ∀ j, PowerSeries.constantCoeff (ytilde j) = y j := by
    intro j
    have h0 := PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp (hytilde_mem j))
    rw [map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at h0
    exact h0
  have hytilde_inj : Function.Injective ytilde := by
    intro j₁ j₂ h
    apply hy_inj
    rw [← hytilde_const j₁, ← hytilde_const j₂, h]
  have hQ_prod : Q = ∏ j : Fin (e - 1), (Polynomial.X - Polynomial.C (ytilde j)) := by
    let prodY : (PowerSeries k)[X] := ∏ j : Fin (e - 1), (Polynomial.X - Polynomial.C (ytilde j))
    have hprod_monic : prodY.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (ytilde j)
    have hprod_deg : prodY.natDegree = e - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (ytilde j)]
      simp
    have hdvd : prodY ∣ Q := by
      classical
      have himage : prodY = ∏ z ∈ Finset.univ.image ytilde, (Polynomial.X - Polynomial.C z) := by
        symm
        exact Finset.prod_image fun a _ b _ h => hytilde_inj h
      rw [himage]
      refine prod_X_sub_C_dvd_of_isRoot _ fun z hz => ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact hytilde_root j
    obtain ⟨G, hG⟩ := hdvd
    have hG_ne : G ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hG
      exact hQ_monic.ne_zero hG
    have hdeg_add : Q.natDegree = prodY.natDegree + G.natDegree := by
      rw [hG]
      exact hprod_monic.natDegree_mul' hG_ne
    have hG_deg : G.natDegree = 0 := by
      rw [hQ_deg, hprod_deg] at hdeg_add
      omega
    have hG_lc : G.leadingCoeff = 1 := by
      have hlc : Q.leadingCoeff = prodY.leadingCoeff * G.leadingCoeff := by
        rw [hG, Polynomial.leadingCoeff_mul]
      rw [hQ_monic.leadingCoeff, hprod_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hG_one : G = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hG_deg]
      have hlc' : G.coeff 0 = 1 := by
        simpa [Polynomial.leadingCoeff, hG_deg] using hG_lc
      rw [hlc', Polynomial.C_1]
    rw [hG, hG_one, mul_one]
  let x : Fin (e - 1) → PowerSeries k := fun j => s * ytilde j
  have hx_mem : ∀ j, x j ∈ Ideal.span {s} := fun j =>
    Ideal.mem_span_singleton.mpr ⟨ytilde j, rfl⟩
  have hx_const : ∀ j, (x j).constantCoeff = 0 := fun j =>
    PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp (hx_mem j))
  have hx_inj : Function.Injective x := by
    intro j₁ j₂ h
    exact hytilde_inj (PowerSeries.X_mul_cancel h)
  have hP_comp_eq : (P.map φ).comp (Polynomial.C s * Polynomial.X) =
      Polynomial.C (s ^ (e - 1)) * Q := by
    refine Polynomial.ext fun m => ?_
    rw [coeff_comp_C_mul_X, Polynomial.coeff_map]
    rcases Nat.lt_trichotomy m (e - 1) with hm_lt | rfl | hm_gt
    · have hQm : Q.coeff m = s ^ m * φ (p_div_t m) := by
        dsimp [Q]
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right hm_lt.ne, zero_add,
          Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
        · rw [Polynomial.coeff_monomial, ite_eq_left rfl]
        · intro i _ him
          rw [Polynomial.coeff_monomial, ite_eq_right him]
        · intro hnm
          exact absurd (Finset.mem_range.mpr hm_lt) hnm
      rw [Polynomial.coeff_C_mul, hQm, hp_div_eq m hm_lt, map_mul, puiseuxPowerSeriesSubst_X,
        hsub_idx]
      ring
    · have hPm : P.coeff (e - 1) = 1 := by
        rw [← hP_deg]
        exact hP_monic.leadingCoeff
      have hQm : Q.coeff (e - 1) = 1 := by
        rw [← hQ_deg]
        exact hQ_monic.leadingCoeff
      rw [hPm, map_one, one_mul, Polynomial.coeff_C_mul, hQm, mul_one]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg.symm ▸ hm_gt), map_zero, zero_mul,
        Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg.symm ▸ hm_gt), mul_zero]
  have hP_prod : P.map φ = ∏ j : Fin (e - 1), (Polynomial.X - Polynomial.C (x j)) := by
    let prodX : (PowerSeries k)[X] := ∏ j : Fin (e - 1), (Polynomial.X - Polynomial.C (x j))
    have hprodX_comp : prodX.comp (Polynomial.C s * Polynomial.X) =
        Polynomial.C (s ^ (e - 1)) * Q := by
      dsimp [prodX]
      rw [Polynomial.prod_comp]
      have hfac_eq : ∀ j : Fin (e - 1),
          (Polynomial.X - Polynomial.C (x j)).comp (Polynomial.C s * Polynomial.X) =
            Polynomial.C s * (Polynomial.X - Polynomial.C (ytilde j)) := by
        intro j
        rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_mul, mul_sub]
      rw [Finset.prod_congr rfl fun j _ => hfac_eq j, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_fin, ← Polynomial.C_pow, ← hQ_prod]
    refine Polynomial.ext fun m => ?_
    have hcomp_m := congrArg (fun p : (PowerSeries k)[X] => p.coeff m)
      (hP_comp_eq.trans hprodX_comp.symm)
    rw [coeff_comp_C_mul_X, coeff_comp_C_mul_X] at hcomp_m
    exact mul_right_cancel₀ (pow_ne_zero m (PowerSeries.X_ne_zero (R := k))) hcomp_m
  have hP_roots : ∀ j, (P.map φ).eval (x j) = 0 := by
    intro j
    rw [hP_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hP_deriv_ne : ∀ j, (P.map φ).derivative.eval (x j) ≠ 0 := by
    intro j
    rw [hP_prod, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum,
      Finset.sum_eq_single j]
    · rw [Polynomial.eval_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, Polynomial.eval_one, mul_one,
        Polynomial.eval_prod]
      rw [Finset.prod_ne_zero_iff]
      intro i hi h0
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h0
      exact Finset.ne_of_mem_erase hi (hx_inj h0).symm
    · intro i _ hij
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [Finset.prod_eq_zero hj_mem (by simp), zero_mul]
    · intro hj
      simp at hj
  have heval_deriv : ∀ j, evalZero (x j) ((PowerSeries.derivative F).map φ) = 0 := by
    intro j
    rw [hfac, map_mul, ← Polynomial.polynomial_map_coe, ← coe_evalZeroHom (hx_const j),
      map_mul, coe_evalZeroHom, evalZero_coe (hx_const j), hP_roots j, mul_zero]
  let ψj : Fin (e - 1) → (PowerSeries (PowerSeries k) →+* PowerSeries k) :=
    fun j => (evalZeroHom (hx_const j)).comp (PowerSeries.map φ)
  have hψj_apply : ∀ j G, ψj j G = evalZero (x j) (G.map φ) := fun _ _ => rfl
  have hψj_C : ∀ j (c : PowerSeries k), ψj j (PowerSeries.C c) = φ c := by
    intro j c
    rw [hψj_apply, PowerSeries.map_C, evalZero_C]
  have hψj_X : ∀ j, ψj j PowerSeries.X = x j := by
    intro j
    rw [hψj_apply, PowerSeries.map_X, evalZero_X (hx_const j)]
  have hφC : ∀ c : k, φ (PowerSeries.C c) = PowerSeries.C c :=
    fun c => puiseuxPowerSeriesSubst_C (e - 2) c
  have hφX : φ PowerSeries.X = s ^ (e - 1) := by
    dsimp [φ, s]
    rw [puiseuxPowerSeriesSubst_X, hsub_idx]
  have hsecond_cong : ∀ j,
      evalZero (x j) ((PowerSeries.derivative (PowerSeries.derivative F)).map φ) -
        PowerSeries.C ((e : k) * ((e - 1 : ℕ) : k) * y j ^ (e - 2)) * s ^ (e - 2) ∈
          Ideal.span {s ^ (e - 1)} := by
    intro j
    let g : PowerSeries k :=
      PowerSeries.C lam + PowerSeries.C mu * PowerSeries.X + PowerSeries.X ^ 2 * g₂
    let D2g : PowerSeries (PowerSeries k) :=
      (PowerSeries.derivative (PowerSeries.derivative g)).map PowerSeries.C
    let D2H : PowerSeries (PowerSeries k) :=
      PowerSeries.derivative (PowerSeries.derivative H)
    have hderiv2 :
        evalZero (x j) ((PowerSeries.derivative (PowerSeries.derivative
            (deformationSeries e lam mu g₂ H))).map φ) =
          PowerSeries.C ((e : k) * ((e - 1 : ℕ) : k)) * (x j) ^ (e - 2) +
            s ^ (e - 1) * evalZero (x j) (D2g.map φ) +
            s ^ ((e - 1) * 2) * evalZero (x j) (D2H.map φ) := by
      rw [← hψj_apply j, ψ_second_derivative_deformationSeries (ψj j) (by omega),
        hψj_C, hφC, hψj_X, hψj_C, hφX, ← pow_mul, hψj_apply, hψj_apply]
    change evalZero (x j) ((PowerSeries.derivative (PowerSeries.derivative
        (deformationSeries e lam mu g₂ H))).map φ) -
      PowerSeries.C ((e : k) * ((e - 1 : ℕ) : k) * y j ^ (e - 2)) * s ^ (e - 2) ∈
        Ideal.span {s ^ (e - 1)}
    rw [hderiv2]
    have hxj : x j = s * ytilde j := rfl
    have hytilde_pow : ytilde j ^ (e - 2) - PowerSeries.C (y j ^ (e - 2)) ∈ Ideal.span {s} := by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, map_pow,
        hytilde_const j, PowerSeries.constantCoeff_C, sub_self]
    obtain ⟨w₁, hw₁⟩ := Ideal.mem_span_singleton.mp hytilde_pow
    have hterm1 : PowerSeries.C ((e : k) * ((e - 1 : ℕ) : k)) * (x j) ^ (e - 2) -
        PowerSeries.C ((e : k) * ((e - 1 : ℕ) : k) * y j ^ (e - 2)) * s ^ (e - 2) =
        s ^ (e - 1) * (PowerSeries.C ((e : k) * ((e - 1 : ℕ) : k)) * w₁) := by
      rw [hxj, mul_pow]
      have hw₁' : ytilde j ^ (e - 2) = PowerSeries.C (y j ^ (e - 2)) + s * w₁ := by
        rw [← hw₁]; ring
      have hC_split : PowerSeries.C ((e : k) * ((e - 1 : ℕ) : k) * y j ^ (e - 2)) =
          PowerSeries.C ((e : k) * ((e - 1 : ℕ) : k)) * PowerSeries.C (y j ^ (e - 2)) :=
        map_mul PowerSeries.C _ _
      rw [hw₁', show s ^ (e - 1) = s ^ (e - 2) * s from by rw [← pow_succ, show e - 2 + 1 = e - 1 by omega],
        hC_split]
      ring
    have hdiv_pow : s ^ (e - 1) ∣ s ^ ((e - 1) * 2) :=
      pow_dvd_pow s (by omega)
    obtain ⟨w₂, hw₂⟩ := hdiv_pow
    have hrearr :
        PowerSeries.C ((e : k) * ((e - 1 : ℕ) : k)) * (x j) ^ (e - 2) +
          s ^ (e - 1) * evalZero (x j) (D2g.map φ) +
          s ^ ((e - 1) * 2) * evalZero (x j) (D2H.map φ) -
          PowerSeries.C ((e : k) * ((e - 1 : ℕ) : k) * y j ^ (e - 2)) * s ^ (e - 2) =
        (PowerSeries.C ((e : k) * ((e - 1 : ℕ) : k)) * (x j) ^ (e - 2) -
          PowerSeries.C ((e : k) * ((e - 1 : ℕ) : k) * y j ^ (e - 2)) * s ^ (e - 2)) +
          s ^ (e - 1) *
            (evalZero (x j) (D2g.map φ) + w₂ * evalZero (x j) (D2H.map φ)) := by
      rw [hw₂]
      ring
    rw [hrearr, hterm1, ← mul_add]
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  have hsecond_ne : ∀ j,
      evalZero (x j) ((PowerSeries.derivative (PowerSeries.derivative F)).map φ) ≠ 0 := by
    intro j h0
    have hmem := hsecond_cong j
    rw [h0, zero_sub, Ideal.neg_mem_iff, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hmem
    have hcoeff := hmem (e - 2) (by omega)
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one] at hcoeff
    exact mul_ne_zero (mul_ne_zero he_ne hm_ne) (pow_ne_zero _ (hy_ne j)) hcoeff
  let v : Fin (e - 1) → PowerSeries k := fun j => evalZero (x j) (F.map φ)
  have hv_cong : ∀ j,
      v j - (PowerSeries.C lam * s ^ (e - 1) -
        PowerSeries.C (((e - 1 : ℕ) : k) * y j ^ e) * s ^ e) ∈ Ideal.span {s ^ (e + 1)} := by
    intro j
    have hmap_g₂ : (g₂.map PowerSeries.C).map φ = g₂.map PowerSeries.C := by
      refine PowerSeries.ext fun n => ?_
      simp [φ]
    have hG2_eq : ψj j (g₂.map PowerSeries.C) = evalZero (x j) (g₂.map PowerSeries.C) := by
      rw [hψj_apply, hmap_g₂]
    have hvj_eq :
        evalZero (x j) ((deformationSeries e lam mu g₂ H).map φ) =
          (x j) ^ e +
            s ^ (e - 1) * (PowerSeries.C lam + PowerSeries.C mu * (x j) +
              (x j) ^ 2 * evalZero (x j) (g₂.map PowerSeries.C)) +
            s ^ ((e - 1) * 2) * evalZero (x j) (H.map φ) := by
      rw [← hψj_apply j, ψ_deformationSeries (ψj j), hψj_X, hψj_C, hφX, hψj_C, hφC, hψj_C, hφC,
        hG2_eq, ← pow_mul, hψj_apply]
    change evalZero (x j) ((deformationSeries e lam mu g₂ H).map φ) -
      (PowerSeries.C lam * s ^ (e - 1) -
        PowerSeries.C (((e - 1 : ℕ) : k) * y j ^ e) * s ^ e) ∈ Ideal.span {s ^ (e + 1)}
    rw [hvj_eq]
    let B : PowerSeries k := ytilde j ^ e + PowerSeries.C mu * ytilde j
    have hB_const : PowerSeries.constantCoeff B = -(((e - 1 : ℕ) : k) * y j ^ e) := by
      rw [map_add, map_pow, map_mul, PowerSeries.constantCoeff_C, hytilde_const j]
      have hmu_eq : mu = -((e : k) * y j ^ (e - 1)) := eq_neg_of_add_eq_zero_right (hy_eq j)
      rw [hmu_eq, neg_mul, mul_assoc, ← pow_succ, show e - 1 + 1 = e by omega]
      have hcast : ((e - 1 : ℕ) : k) = (e : k) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      ring
    have hB_mem : B - PowerSeries.C (-(((e - 1 : ℕ) : k) * y j ^ e)) ∈ Ideal.span {s} := by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
        hB_const, sub_self]
    obtain ⟨wB, hwB⟩ := Ideal.mem_span_singleton.mp hB_mem
    have hB_eq : B = PowerSeries.C (-(((e - 1 : ℕ) : k) * y j ^ e)) + s * wB := by
      rw [← hwB]; ring
    have hdiv_pow : s ^ (e + 1) ∣ s ^ ((e - 1) * 2) := pow_dvd_pow s (by omega)
    obtain ⟨wH, hwH⟩ := hdiv_pow
    have hxj : x j = s * ytilde j := rfl
    have hrearr :
        (x j) ^ e +
          s ^ (e - 1) * (PowerSeries.C lam + PowerSeries.C mu * (x j) +
            (x j) ^ 2 * evalZero (x j) (g₂.map PowerSeries.C)) +
          s ^ ((e - 1) * 2) * evalZero (x j) (H.map φ) -
          (PowerSeries.C lam * s ^ (e - 1) -
            PowerSeries.C (((e - 1 : ℕ) : k) * y j ^ e) * s ^ e) =
        s ^ e * (B - PowerSeries.C (-(((e - 1 : ℕ) : k) * y j ^ e))) +
          s ^ (e + 1) * (ytilde j ^ 2 * evalZero (x j) (g₂.map PowerSeries.C) +
            wH * evalZero (x j) (H.map φ)) := by
      rw [hxj, hwH]
      simp only [B, map_neg]
      have hpows : s ^ (e - 1) * (s * ytilde j) = s ^ e * ytilde j := by
        rw [← mul_assoc, ← pow_succ, show e - 1 + 1 = e by omega]
      have hpows2 : s ^ (e - 1) * (s * ytilde j) ^ 2 = s ^ (e + 1) * ytilde j ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← pow_add, show e - 1 + 2 = e + 1 by omega]
      calc
        (s * ytilde j) ^ e +
            s ^ (e - 1) * (PowerSeries.C lam + PowerSeries.C mu * (s * ytilde j) +
              (s * ytilde j) ^ 2 * evalZero (s * ytilde j) (g₂.map PowerSeries.C)) +
            s ^ (e + 1) * wH * evalZero (s * ytilde j) (H.map φ) -
            (PowerSeries.C lam * s ^ (e - 1) -
              PowerSeries.C (((e - 1 : ℕ) : k) * y j ^ e) * s ^ e)
          = s ^ e * ytilde j ^ e + s ^ (e - 1) * PowerSeries.C lam +
              PowerSeries.C mu * (s ^ (e - 1) * (s * ytilde j)) +
              (s ^ (e - 1) * (s * ytilde j) ^ 2) * evalZero (s * ytilde j) (g₂.map PowerSeries.C) +
              s ^ (e + 1) * (wH * evalZero (s * ytilde j) (H.map φ)) -
              (PowerSeries.C lam * s ^ (e - 1) -
                PowerSeries.C (((e - 1 : ℕ) : k) * y j ^ e) * s ^ e) := by
              rw [mul_pow]
              ring
        _ = s ^ e * (ytilde j ^ e + PowerSeries.C mu * ytilde j -
              -PowerSeries.C (((e - 1 : ℕ) : k) * y j ^ e)) +
            s ^ (e + 1) * (ytilde j ^ 2 * evalZero (s * ytilde j) (g₂.map PowerSeries.C) +
              wH * evalZero (s * ytilde j) (H.map φ)) := by
              rw [hpows, hpows2]
              ring
    rw [hrearr, hwB]
    have hpow_mul : s ^ e * (s * wB) +
        s ^ (e + 1) * (ytilde j ^ 2 * evalZero (x j) (g₂.map PowerSeries.C) +
          wH * evalZero (x j) (H.map φ)) =
        s ^ (e + 1) * (wB + ytilde j ^ 2 * evalZero (x j) (g₂.map PowerSeries.C) +
          wH * evalZero (x j) (H.map φ)) := by
      rw [← mul_assoc, ← pow_succ]
      ring
    rw [hpow_mul]
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  have hv_mod : ∀ j, v j - PowerSeries.C lam * s ^ (e - 1) ∈ Ideal.span {s ^ e} := by
    intro j
    have hmem := hv_cong j
    have hle : Ideal.span {s ^ (e + 1)} ≤ Ideal.span {s ^ e} := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact pow_dvd_pow s (Nat.le_succ e)
    have hdiff := hle hmem
    have hterm : PowerSeries.C (((e - 1 : ℕ) : k) * y j ^ e) * s ^ e ∈ Ideal.span {s ^ e} :=
      Ideal.mem_span_singleton.mpr ⟨_, mul_comm _ _⟩
    have hsum := Ideal.sub_mem _ hdiff hterm
    simpa [sub_sub, sub_eq_add_neg, add_assoc] using hsum
  have hv_coeff_e : ∀ j, PowerSeries.coeff e (v j) = -(((e - 1 : ℕ) : k) * y j ^ e) := by
    intro j
    have h0 := PowerSeries.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (hv_cong j)) e (by omega)
    rw [map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      ite_eq_right (by omega), mul_zero, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      ite_eq_left rfl, mul_one, zero_sub, sub_eq_zero] at h0
    exact h0
  have hv_inj : Function.Injective v := by
    intro j₁ j₂ h
    have hce := congrArg (PowerSeries.coeff e) h
    rw [hv_coeff_e j₁, hv_coeff_e j₂] at hce
    have hpow_eq : y j₁ ^ e = y j₂ ^ e :=
      mul_left_cancel₀ hm_ne (neg_inj.mp hce)
    have hpow_pred : y j₁ ^ (e - 1) = y j₂ ^ (e - 1) := by
      have h1 := hy_eq j₁
      have h2 := hy_eq j₂
      have heq : (e : k) * y j₁ ^ (e - 1) = (e : k) * y j₂ ^ (e - 1) := by
        calc
          (e : k) * y j₁ ^ (e - 1) = -mu := eq_neg_of_add_eq_zero_left h1
          _ = (e : k) * y j₂ ^ (e - 1) := (eq_neg_of_add_eq_zero_left h2).symm
      exact mul_left_cancel₀ he_ne heq
    have hy_eq_j : y j₁ = y j₂ := by
      have hmul : y j₁ ^ (e - 1) * y j₁ = y j₁ ^ (e - 1) * y j₂ := by
        calc
          y j₁ ^ (e - 1) * y j₁ = y j₁ ^ e := by rw [← pow_succ, show e - 1 + 1 = e by omega]
          _ = y j₂ ^ e := hpow_eq
          _ = y j₂ ^ (e - 1) * y j₂ := by rw [← pow_succ, show e - 1 + 1 = e by omega]
          _ = y j₁ ^ (e - 1) * y j₂ := by rw [← hpow_pred]
      exact mul_left_cancel₀ (pow_ne_zero _ (hy_ne j₁)) hmul
    exact hy_inj hy_eq_j
  exact ⟨U, P, y, ytilde, x, hP_monic, hP_deg, (fun i hi => hP_mem i hi), hfac,
    hy_inj, hy_eq, hytilde_mem, (fun _ => rfl), hx_mem, hx_inj, hP_prod,
    (fun j => ⟨hP_roots j, hP_deriv_ne j⟩), heval_deriv, hsecond_ne, hsecond_cong,
    hv_inj, hv_cong, hv_mod⟩

/-- **Unified `k[[s]]` Puiseux splitting theorem for a ramification germ** (`e ≥ 2`).
For `e = 2`, `t ↦ s ^ 1` is the identity on `PowerSeries k`; for `e ≥ 3`, `t ↦ s ^ (e - 1)`. -/
theorem formalSplitting_ramification_germ {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (e : ℕ) (he : 2 ≤ e) (lam mu : k) (hmu : 3 ≤ e → mu ≠ 0)
    (g₂ : PowerSeries k) (H : PowerSeries (PowerSeries k)) :
    let F := deformationSeries e lam mu g₂ H
    let φ := puiseuxPowerSeriesSubst k (e - 2)
    let s : PowerSeries k := PowerSeries.X
    ∃ (U : (PowerSeries (PowerSeries k))ˣ) (P : (PowerSeries k)[X])
      (x : Fin (e - 1) → PowerSeries k),
      P.Monic ∧
      P.natDegree = e - 1 ∧
      (∀ i < e - 1, P.coeff i ∈ Ideal.span {s}) ∧
      PowerSeries.derivative F = (U : PowerSeries (PowerSeries k)) * (P : PowerSeries (PowerSeries k)) ∧
      (∀ j, x j ∈ Ideal.span {s}) ∧
      Function.Injective x ∧
      P.map φ = ∏ j : Fin (e - 1), (Polynomial.X - Polynomial.C (x j)) ∧
      (∀ j, (P.map φ).eval (x j) = 0 ∧ (P.map φ).derivative.eval (x j) ≠ 0) ∧
      (∀ j, evalZero (x j) ((PowerSeries.derivative F).map φ) = 0) ∧
      (∀ j, evalZero (x j) ((PowerSeries.derivative (PowerSeries.derivative F)).map φ) ≠ 0) ∧
      Function.Injective (fun j => evalZero (x j) (F.map φ)) ∧
      (∀ j, evalZero (x j) (F.map φ) - PowerSeries.C lam * s ^ (e - 1) ∈ Ideal.span {s ^ e}) := by
  intro F φ s
  rcases Nat.eq_or_lt_of_le he with rfl | he3
  · obtain ⟨U, P, r, hP_monic, hP_deg, hP_eq, hr_mem, hfac, heval_deriv, _, hsecond_ne, _, hval⟩ :=
      formalSplitting_deg_two lam mu g₂ H
    have hφ_id : φ = RingHom.id (PowerSeries k) := by
      ext f
      rw [RingHom.id_apply, puiseuxPowerSeriesSubst_apply, show 2 - 2 + 1 = 1 by decide,
        pow_one, PowerSeries.X_subst]
    let x : Fin (2 - 1) → PowerSeries k := fun _ => r
    have hx_inj : Function.Injective x := fun j₁ j₂ _ => Fin.ext (by omega)
    have hP_map_eq : P.map φ = ∏ j : Fin (2 - 1), (Polynomial.X - Polynomial.C (x j)) := by
      rw [hφ_id, Polynomial.map_id, Fin.prod_univ_one]
      exact hP_eq
    have hF_map : ∀ G : PowerSeries (PowerSeries k), G.map φ = G := by
      intro G
      rw [hφ_id, PowerSeries.map_id, id_eq]
    refine ⟨U, P, x, hP_monic, hP_deg, ?_, hfac, (fun _ => hr_mem), hx_inj, hP_map_eq, ?_, ?_, ?_,
      (fun j₁ j₂ _ => Fin.ext (by omega)), ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have hP0 : P.coeff 0 = -r := by
        rw [hP_eq, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
          zero_sub]
      rw [hP0]
      exact Submodule.neg_mem _ hr_mem
    · intro j
      rw [hφ_id, Polynomial.map_id, hP_eq]
      simp [x]
    · intro j
      rw [hF_map]
      exact heval_deriv
    · intro j
      rw [hF_map]
      exact hsecond_ne
    · intro j
      rw [hF_map]
      simpa using hval
  · obtain ⟨U, P, _, _, x, hP_monic, hP_deg, hP_mem, hfac, _, _, _, _, hx_mem, hx_inj, hP_prod,
      hP_roots_deriv, heval_deriv, hsecond_ne, _, hv_inj, _, hv_mod⟩ :=
      formalSplitting_deg_ge_three e he3 lam mu (hmu he3) g₂ H
    exact ⟨U, P, x, hP_monic, hP_deg, hP_mem, hfac, hx_mem, hx_inj, hP_prod, hP_roots_deriv,
      heval_deriv, hsecond_ne, hv_inj, hv_mod⟩

/-- **Spencer Lemma 2.10** over `LaurentSeries k` and `AlgebraicClosure (LaurentSeries k)`:
`P` splits completely over `L = AlgebraicClosure (LaurentSeries k)` (factoring through
`k((s))` via `t ↦ s^(e-1)`) into `e - 1` distinct simple critical points `x_j` with `F'(x_j) = 0`,
`F''(x_j) ≠ 0`, pairwise distinct critical values `v_j = F(x_j, t)`, and uniform `t`-adic leading
term `λ · t`. -/
theorem lemma_2_10 {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (e : ℕ) (he : 2 ≤ e) (lam mu : k) (hmu : 3 ≤ e → mu ≠ 0)
    (g₂ : PowerSeries k) (H : PowerSeries (PowerSeries k)) :
    let F := deformationSeries e lam mu g₂ H
    let φ := puiseuxPowerSeriesSubst k (e - 2)
    let L := AlgebraicClosure (LaurentSeries k)
    ∃ (U : (PowerSeries (PowerSeries k))ˣ) (P : (PowerSeries k)[X])
      (ι : LaurentSeries k →+* L)
      (x_S : Fin (e - 1) → PowerSeries k) (x : Fin (e - 1) → L),
      ι.comp (puiseuxLaurentSubst k (e - 2)) = algebraMap (LaurentSeries k) L ∧
      P.Monic ∧
      P.natDegree = e - 1 ∧
      (∀ i < e - 1, P.coeff i ∈ Ideal.span {(PowerSeries.X : PowerSeries k)}) ∧
      PowerSeries.derivative F = (U : PowerSeries (PowerSeries k)) * (P : PowerSeries (PowerSeries k)) ∧
      (∀ j, (x_S j).constantCoeff = 0 ∧
        x j = ι (algebraMap (PowerSeries k) (LaurentSeries k) (x_S j))) ∧
      P.map (algebraMap (PowerSeries k) L) = ∏ j : Fin (e - 1), (Polynomial.X - Polynomial.C (x j)) ∧
      (P.map (algebraMap (PowerSeries k) L)).Splits ∧
      Function.Injective x ∧
      (∀ j, (P.map (algebraMap (PowerSeries k) L)).eval (x j) = 0 ∧
        (P.map (algebraMap (PowerSeries k) L)).derivative.eval (x j) ≠ 0) ∧
      (∀ j, evalZero (x_S j) ((PowerSeries.derivative F).map φ) = 0) ∧
      (∀ j, evalZero (x_S j) ((PowerSeries.derivative (PowerSeries.derivative F)).map φ) ≠ 0 ∧
        ι (algebraMap (PowerSeries k) (LaurentSeries k)
          (evalZero (x_S j) ((PowerSeries.derivative (PowerSeries.derivative F)).map φ))) ≠ 0) ∧
      Function.Injective (fun j =>
        ι (algebraMap (PowerSeries k) (LaurentSeries k) (evalZero (x_S j) (F.map φ)))) ∧
      (∀ j, evalZero (x_S j) (F.map φ) -
        PowerSeries.C lam * (PowerSeries.X : PowerSeries k) ^ (e - 1) ∈
          Ideal.span {(PowerSeries.X : PowerSeries k) ^ e}) ∧
      (∀ j, ∃ w : PowerSeries k,
        ι (algebraMap (PowerSeries k) (LaurentSeries k) (evalZero (x_S j) (F.map φ))) -
          algebraMap (PowerSeries k) L (PowerSeries.C lam * (PowerSeries.X : PowerSeries k)) =
            ι (algebraMap (PowerSeries k) (LaurentSeries k)
              ((PowerSeries.X : PowerSeries k) ^ e * w))) := by
  intro F φ L
  obtain ⟨U, P, x_S, hP_monic, hP_deg, hP_mem, hfac, hx_mem, hx_S_inj, hP_prod_S,
    hP_roots_deriv_S, heval_deriv, hsecond_ne, hv_S_inj, hv_S_mod⟩ :=
    formalSplitting_ramification_germ e he lam mu hmu g₂ H
  obtain ⟨ι, hι_comp⟩ := exists_laurentEmbedding_algebraicClosure k (e - 2)
  let emb_S : PowerSeries k →+* L := ι.comp (algebraMap (PowerSeries k) (LaurentSeries k))
  have hemb_S_inj : Function.Injective emb_S :=
    ι.injective.comp HahnSeries.ofPowerSeries_injective
  have hcomp_alg : emb_S.comp φ = algebraMap (PowerSeries k) L := by
    ext f
    have h1 : (ι.comp (algebraMap (PowerSeries k) (LaurentSeries k))).comp φ f =
        ι (puiseuxLaurentSubst k (e - 2) (algebraMap (PowerSeries k) (LaurentSeries k) f)) := by
      change ι (algebraMap (PowerSeries k) (LaurentSeries k) (φ f)) = _
      rw [puiseuxLaurentSubst_algebraMap]
    have h2 : ι (puiseuxLaurentSubst k (e - 2) (algebraMap (PowerSeries k) (LaurentSeries k) f)) =
        algebraMap (LaurentSeries k) L (algebraMap (PowerSeries k) (LaurentSeries k) f) := by
      have h := congrArg (fun g : LaurentSeries k →+* L => g (algebraMap (PowerSeries k) (LaurentSeries k) f)) hι_comp
      exact h
    rw [h1, h2, ← IsScalarTower.algebraMap_apply (PowerSeries k) (LaurentSeries k) L]
  let x : Fin (e - 1) → L := fun j => emb_S (x_S j)
  have hx_const : ∀ j, (x_S j).constantCoeff = 0 := fun j =>
    PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp (hx_mem j))
  have hx_inj : Function.Injective x := hemb_S_inj.comp hx_S_inj
  have hP_prod_L : P.map (algebraMap (PowerSeries k) L) =
      ∏ j : Fin (e - 1), (Polynomial.X - Polynomial.C (x j)) := by
    rw [← hcomp_alg, ← Polynomial.map_map, hP_prod_S, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [x, emb_S]
  have hP_splits_L : (P.map (algebraMap (PowerSeries k) L)).Splits := by
    rw [hP_prod_L]
    exact Polynomial.Splits.prod fun j _ => Polynomial.Splits.X_sub_C (x j)
  have hP_roots_deriv_L : ∀ j,
      (P.map (algebraMap (PowerSeries k) L)).eval (x j) = 0 ∧
        (P.map (algebraMap (PowerSeries k) L)).derivative.eval (x j) ≠ 0 := by
    intro j
    have hev_root : (P.map (algebraMap (PowerSeries k) L)).eval (x j) = 0 := by
      rw [← hcomp_alg, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_hom,
        (hP_roots_deriv_S j).1, map_zero]
    have hev_deriv : (P.map (algebraMap (PowerSeries k) L)).derivative.eval (x j) ≠ 0 := by
      rw [← hcomp_alg, ← Polynomial.map_map, Polynomial.derivative_map, Polynomial.eval_map,
        Polynomial.eval₂_hom]
      intro h0
      exact (hP_roots_deriv_S j).2 (hemb_S_inj (h0.trans (map_zero emb_S).symm))
    exact ⟨hev_root, hev_deriv⟩
  have hsecond_L : ∀ j, evalZero (x_S j) ((PowerSeries.derivative (PowerSeries.derivative F)).map φ) ≠ 0 ∧
      ι (algebraMap (PowerSeries k) (LaurentSeries k)
        (evalZero (x_S j) ((PowerSeries.derivative (PowerSeries.derivative F)).map φ))) ≠ 0 := by
    intro j
    refine ⟨hsecond_ne j, fun h0 => ?_⟩
    exact hsecond_ne j (hemb_S_inj (h0.trans (map_zero emb_S).symm))
  have hv_L_inj : Function.Injective (fun j =>
      ι (algebraMap (PowerSeries k) (LaurentSeries k) (evalZero (x_S j) (F.map φ)))) :=
    hemb_S_inj.comp hv_S_inj
  have hv_L_rem : ∀ j, ∃ w : PowerSeries k,
      ι (algebraMap (PowerSeries k) (LaurentSeries k) (evalZero (x_S j) (F.map φ))) -
        algebraMap (PowerSeries k) L (PowerSeries.C lam * (PowerSeries.X : PowerSeries k)) =
          ι (algebraMap (PowerSeries k) (LaurentSeries k)
            ((PowerSeries.X : PowerSeries k) ^ e * w)) := by
    intro j
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hv_S_mod j)
    refine ⟨w, ?_⟩
    have hlam_X : φ (PowerSeries.C lam * (PowerSeries.X : PowerSeries k)) =
        PowerSeries.C lam * (PowerSeries.X : PowerSeries k) ^ (e - 1) := by
      rw [map_mul, puiseuxPowerSeriesSubst_C, puiseuxPowerSeriesSubst_X,
        show e - 2 + 1 = e - 1 by omega]
    have hmap_lam : algebraMap (PowerSeries k) L (PowerSeries.C lam * (PowerSeries.X : PowerSeries k)) =
        emb_S (PowerSeries.C lam * (PowerSeries.X : PowerSeries k) ^ (e - 1)) := by
      rw [← hlam_X, ← hcomp_alg]
      rfl
    rw [hmap_lam]
    change emb_S (evalZero (x_S j) (F.map φ)) -
        emb_S (PowerSeries.C lam * (PowerSeries.X : PowerSeries k) ^ (e - 1)) =
      emb_S ((PowerSeries.X : PowerSeries k) ^ e * w)
    rw [← map_sub, hw]
  exact ⟨U, P, ι, x_S, x, hι_comp, hP_monic, hP_deg, hP_mem, hfac,
    (fun j => ⟨hx_const j, rfl⟩), hP_prod_L, hP_splits_L, hx_inj, hP_roots_deriv_L,
    heval_deriv, hsecond_L, hv_L_inj, hv_S_mod, hv_L_rem⟩

lemma map_comp_powerSeries {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (g : B →+* C) (f : A →+* B) (G : PowerSeries A) :
    G.map (g.comp f) = (G.map f).map g := rfl

/-- **Multi-cluster critical-value separation**: for a finite family of ramification clusters
`(e_i, λ_i, μ_i, F_i)` (`e_i ≥ 2`, `μ_i ≠ 0` when `e_i ≥ 3`) with `i ≠ j → sameBranch i j → λ_i ≠ λ_j`,
passing to the common uniformizer `s₀` with `t = s₀ ^ M` (`M = lcm_i (e_i - 1)`) splits every
cluster into `e_i - 1` simple critical points whose critical values are pairwise distinct across
all clusters sharing a branch (`sameBranch i j`). -/
theorem formalSplitting_cluster_values_pairwise_distinct {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {ι : Type*} [Fintype ι]
    (e : ι → ℕ) (he : ∀ i, 2 ≤ e i) (lam mu : ι → k) (g₂ : ι → PowerSeries k)
    (H : ι → PowerSeries (PowerSeries k)) (hmu : ∀ i, 3 ≤ e i → mu i ≠ 0)
    (sameBranch : ι → ι → Prop)
    (hsep : ∀ i j, i ≠ j → sameBranch i j → lam i ≠ lam j) :
    let M : ℕ := Finset.univ.lcm (fun i : ι => e i - 1)
    let φ₀ := puiseuxPowerSeriesSubst k (M - 1)
    let s₀ : PowerSeries k := PowerSeries.X
    ∃ (U : ι → (PowerSeries (PowerSeries k))ˣ) (P : ι → (PowerSeries k)[X])
      (x₀ : ∀ i, Fin (e i - 1) → PowerSeries k)
      (emb : LaurentSeries k →+* AlgebraicClosure (LaurentSeries k)),
      1 ≤ M ∧
      emb.comp (puiseuxLaurentSubst k (M - 1)) =
        algebraMap (LaurentSeries k) (AlgebraicClosure (LaurentSeries k)) ∧
      (∀ i, (P i).Monic ∧ (P i).natDegree = e i - 1 ∧
        PowerSeries.derivative (deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i)) =
          (U i : PowerSeries (PowerSeries k)) * (P i : PowerSeries (PowerSeries k))) ∧
      (∀ i a, (x₀ i a).constantCoeff = 0) ∧
      (∀ i, (P i).map φ₀ = ∏ a : Fin (e i - 1), (Polynomial.X - Polynomial.C (x₀ i a))) ∧
      (∀ i, Function.Injective (x₀ i)) ∧
      (∀ i a, evalZero (x₀ i a)
        ((PowerSeries.derivative (deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i))).map φ₀) = 0) ∧
      (∀ i a, evalZero (x₀ i a)
        ((PowerSeries.derivative (PowerSeries.derivative
          (deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i)))).map φ₀) ≠ 0) ∧
      (∀ i a,
        evalZero (x₀ i a) ((deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i)).map φ₀) -
          PowerSeries.C (lam i) * s₀ ^ M ∈ Ideal.span {s₀ ^ (M + 1)}) ∧
      (∀ i j a b, ((i = j ∧ HEq a b → False) → (i = j ∨ sameBranch i j) →
        evalZero (x₀ i a) ((deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i)).map φ₀) ≠
          evalZero (x₀ j b) ((deformationSeries (e j) (lam j) (mu j) (g₂ j) (H j)).map φ₀))) ∧
      (∀ i j a b, ((i = j ∧ HEq a b → False) → (i = j ∨ sameBranch i j) →
        emb (algebraMap (PowerSeries k) (LaurentSeries k)
          (evalZero (x₀ i a) ((deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i)).map φ₀))) ≠
          emb (algebraMap (PowerSeries k) (LaurentSeries k)
            (evalZero (x₀ j b) ((deformationSeries (e j) (lam j) (mu j) (g₂ j) (H j)).map φ₀))))) := by
  intro M φ₀ s₀
  have hM_ne : M ≠ 0 := by
    rw [ne_eq, Finset.lcm_eq_zero_iff]
    rintro ⟨i, _, hi⟩
    have := he i
    omega
  have hM_pos : 1 ≤ M := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hM_ne)
  have hM_sub : M - 1 + 1 = M := Nat.sub_add_cancel hM_pos
  have hsplit : ∀ i : ι,
      ∃ (Ui : (PowerSeries (PowerSeries k))ˣ) (Pi : (PowerSeries k)[X])
        (xi : Fin (e i - 1) → PowerSeries k),
        Pi.Monic ∧ Pi.natDegree = e i - 1 ∧
        PowerSeries.derivative (deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i)) =
          (Ui : PowerSeries (PowerSeries k)) * (Pi : PowerSeries (PowerSeries k)) ∧
        (∀ a, xi a ∈ Ideal.span {(PowerSeries.X : PowerSeries k)}) ∧
        Function.Injective xi ∧
        Pi.map (puiseuxPowerSeriesSubst k (e i - 2)) =
          ∏ a : Fin (e i - 1), (Polynomial.X - Polynomial.C (xi a)) ∧
        (∀ a, evalZero (xi a)
          ((PowerSeries.derivative (deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i))).map
            (puiseuxPowerSeriesSubst k (e i - 2))) = 0) ∧
        (∀ a, evalZero (xi a)
          ((PowerSeries.derivative (PowerSeries.derivative
            (deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i)))).map
            (puiseuxPowerSeriesSubst k (e i - 2))) ≠ 0) ∧
        Function.Injective (fun a => evalZero (xi a)
          ((deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i)).map
            (puiseuxPowerSeriesSubst k (e i - 2)))) ∧
        (∀ a, evalZero (xi a)
          ((deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i)).map
            (puiseuxPowerSeriesSubst k (e i - 2))) -
            PowerSeries.C (lam i) * (PowerSeries.X : PowerSeries k) ^ (e i - 1) ∈
              Ideal.span {(PowerSeries.X : PowerSeries k) ^ (e i)}) := by
    intro i
    obtain ⟨Ui, Pi, xi, h1, h2, _, h4, h5, h6, h7, _, h9, h10, h11, h12⟩ :=
      formalSplitting_ramification_germ (e i) (he i) (lam i) (mu i) (hmu i) (g₂ i) (H i)
    exact ⟨Ui, Pi, xi, h1, h2, h4, h5, h6, h7, h9, h10, h11, h12⟩
  choose U P x hP_monic hP_deg hfac hx_mem hx_inj hP_prod heval_deriv hsecond_ne hv_inj hv_mod using
    hsplit
  let q : ι → ℕ := fun i => M / (e i - 1)
  have hq_mul : ∀ i, (e i - 1) * q i = M := by
    intro i
    exact Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))
  have hq_pos : ∀ i, 1 ≤ q i := by
    intro i
    by_contra hq0
    have hq_eq : q i = 0 := by omega
    have h0 := hq_mul i
    rw [hq_eq, mul_zero] at h0
    exact hM_ne h0.symm
  let ψ : ι → (PowerSeries k →+* PowerSeries k) := fun i => puiseuxPowerSeriesSubst k (q i - 1)
  have hψ_comp : ∀ i, (ψ i).comp (puiseuxPowerSeriesSubst k (e i - 2)) = φ₀ := by
    intro i
    dsimp [ψ, φ₀]
    rw [puiseuxPowerSeriesSubst_comp]
    have hidx : (e i - 2 + 1) * (q i - 1 + 1) - 1 = M - 1 := by
      have he_sub : e i - 2 + 1 = e i - 1 := by have := he i; omega
      have hq_sub : q i - 1 + 1 = q i := Nat.sub_add_cancel (hq_pos i)
      rw [he_sub, hq_sub, hq_mul i]
    rw [hidx]
  have hψ_X : ∀ i, ψ i (PowerSeries.X : PowerSeries k) = s₀ ^ (q i) := by
    intro i
    dsimp [ψ, s₀]
    rw [puiseuxPowerSeriesSubst_X, Nat.sub_add_cancel (hq_pos i)]
  let x₀ : ∀ i, Fin (e i - 1) → PowerSeries k := fun i a => ψ i (x i a)
  have hx_const : ∀ i a, (x i a).constantCoeff = 0 := fun i a =>
    PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp (hx_mem i a))
  have hx₀_const : ∀ i a, (x₀ i a).constantCoeff = 0 := by
    intro i a
    dsimp [x₀]
    rw [constantCoeff_puiseuxPowerSeriesSubst, hx_const i a]
  have hx₀_inj : ∀ i, Function.Injective (x₀ i) := by
    intro i a₁ a₂ h
    exact hx_inj i (puiseuxPowerSeriesSubst_injective (q i - 1) h)
  have hP_prod₀ : ∀ i, (P i).map φ₀ =
      ∏ a : Fin (e i - 1), (Polynomial.X - Polynomial.C (x₀ i a)) := by
    intro i
    rw [← hψ_comp i, ← Polynomial.map_map, hP_prod i, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [x₀]
  have heval_deriv₀ : ∀ i a, evalZero (x₀ i a)
      ((PowerSeries.derivative (deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i))).map φ₀) =
      0 := by
    intro i a
    dsimp only [x₀]
    rw [← hψ_comp i, map_comp_powerSeries,
      evalZero_map_puiseuxPowerSeriesSubst (q i - 1) (hx_const i a), heval_deriv i a, map_zero]
  have hsecond_ne₀ : ∀ i a, evalZero (x₀ i a)
      ((PowerSeries.derivative (PowerSeries.derivative
        (deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i)))).map φ₀) ≠ 0 := by
    intro i a
    dsimp only [x₀]
    rw [← hψ_comp i, map_comp_powerSeries,
      evalZero_map_puiseuxPowerSeriesSubst (q i - 1) (hx_const i a)]
    intro h0
    exact hsecond_ne i a (puiseuxPowerSeriesSubst_injective (q i - 1) (h0.trans (map_zero (ψ i)).symm))
  have hv₀_eq : ∀ i a,
      evalZero (x₀ i a) ((deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i)).map φ₀) =
        ψ i (evalZero (x i a) ((deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i)).map
          (puiseuxPowerSeriesSubst k (e i - 2)))) := by
    intro i a
    dsimp only [x₀]
    rw [← hψ_comp i, map_comp_powerSeries]
    exact evalZero_map_puiseuxPowerSeriesSubst (q i - 1) (hx_const i a) _
  have hv₀_mod : ∀ i a,
      evalZero (x₀ i a) ((deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i)).map φ₀) -
        PowerSeries.C (lam i) * s₀ ^ M ∈ Ideal.span {s₀ ^ (M + 1)} := by
    intro i a
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hv_mod i a)
    have hmap := congrArg (ψ i) hw
    rw [map_sub, map_mul, puiseuxPowerSeriesSubst_C, map_pow, hψ_X i, ← pow_mul,
      mul_comm (q i) (e i - 1), hq_mul i, map_mul, map_pow, hψ_X i, ← pow_mul] at hmap
    rw [hv₀_eq i a, hmap]
    have hge : M + 1 ≤ q i * e i := by
      have he_eq : e i = (e i - 1) + 1 := by have := he i; omega
      calc
        M + 1 ≤ M + q i := Nat.add_le_add_left (hq_pos i) M
        _ = (e i - 1) * q i + q i := by rw [hq_mul i]
        _ = q i * (e i - 1) + q i * 1 := by rw [mul_comm, mul_one]
        _ = q i * ((e i - 1) + 1) := by rw [← mul_add]
        _ = q i * e i := by rw [← he_eq]
    obtain ⟨w', hw'⟩ := pow_dvd_pow s₀ hge
    rw [hw']
    exact Ideal.mem_span_singleton.mpr ⟨w' * ψ i w, by ring⟩
  have hv₀_coeff_M : ∀ i a,
      PowerSeries.coeff M (evalZero (x₀ i a)
        ((deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i)).map φ₀)) = lam i := by
    intro i a
    have h0 := PowerSeries.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (hv₀_mod i a)) M
      (Nat.lt_succ_self M)
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one,
      sub_eq_zero] at h0
    exact h0
  have hv₀_sep : ∀ i j a b, ((i = j ∧ HEq a b → False) → (i = j ∨ sameBranch i j) →
      evalZero (x₀ i a) ((deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i)).map φ₀) ≠
        evalZero (x₀ j b) ((deformationSeries (e j) (lam j) (mu j) (g₂ j) (H j)).map φ₀)) := by
    intro i j a b hne hbr heq
    by_cases hij : i = j
    · subst hij
      apply hne
      refine ⟨rfl, ?_⟩
      rw [heq_iff_eq]
      rw [hv₀_eq i a, hv₀_eq i b] at heq
      exact hv_inj i (puiseuxPowerSeriesSubst_injective (q i - 1) heq)
    · have hsbr : sameBranch i j := hbr.resolve_left hij
      have hlam_eq : lam i = lam j := by
        have hM := congrArg (PowerSeries.coeff M) heq
        rw [hv₀_coeff_M i a, hv₀_coeff_M j b] at hM
        exact hM
      exact hsep i j hij hsbr hlam_eq
  obtain ⟨emb, hemb⟩ := exists_laurentEmbedding_algebraicClosure k (M - 1)
  have hemb_inj : Function.Injective (emb.comp (algebraMap (PowerSeries k) (LaurentSeries k))) :=
    emb.injective.comp HahnSeries.ofPowerSeries_injective
  have hv_L_sep : ∀ i j a b, ((i = j ∧ HEq a b → False) → (i = j ∨ sameBranch i j) →
      emb (algebraMap (PowerSeries k) (LaurentSeries k)
        (evalZero (x₀ i a) ((deformationSeries (e i) (lam i) (mu i) (g₂ i) (H i)).map φ₀))) ≠
        emb (algebraMap (PowerSeries k) (LaurentSeries k)
          (evalZero (x₀ j b) ((deformationSeries (e j) (lam j) (mu j) (g₂ j) (H j)).map φ₀)))) := by
    intro i j a b hne hbr heq
    exact hv₀_sep i j a b hne hbr (hemb_inj heq)
  exact ⟨U, P, x₀, emb, hM_pos, hemb, (fun i => ⟨hP_monic i, hP_deg i, hfac i⟩), hx₀_const,
    hP_prod₀, hx₀_inj, heval_deriv₀, hsecond_ne₀, hv₀_mod, hv₀_sep, hv_L_sep⟩

end MainDeformation

end SimplyBranched.Deformation

namespace SimplyBranched

/-- **Spencer Lemma 2.10** (top-level wrapper in `SimplyBranched`): formal splitting of a
ramification germ `x^e + t·(λ + μ·x + x^2·g₂(x)) + t^2·H(x, t)` (`e ≥ 2`, `μ ≠ 0` if `e ≥ 3`)
over `AlgebraicClosure (LaurentSeries k)`. -/
theorem lemma_2_10 {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (e : ℕ) (he : 2 ≤ e) (lam mu : k) (hmu : 3 ≤ e → mu ≠ 0)
    (g₂ : PowerSeries k) (H : PowerSeries (PowerSeries k)) :
    let F := SimplyBranched.Deformation.deformationSeries e lam mu g₂ H
    let φ := SimplyBranched.Deformation.puiseuxPowerSeriesSubst k (e - 2)
    let L := AlgebraicClosure (LaurentSeries k)
    ∃ (U : (PowerSeries (PowerSeries k))ˣ) (P : (PowerSeries k)[X])
      (ι : LaurentSeries k →+* L)
      (x_S : Fin (e - 1) → PowerSeries k) (x : Fin (e - 1) → L),
      ι.comp (SimplyBranched.Deformation.puiseuxLaurentSubst k (e - 2)) =
        algebraMap (LaurentSeries k) L ∧
      P.Monic ∧
      P.natDegree = e - 1 ∧
      (∀ i < e - 1, P.coeff i ∈ Ideal.span {(PowerSeries.X : PowerSeries k)}) ∧
      PowerSeries.derivative F = (U : PowerSeries (PowerSeries k)) * (P : PowerSeries (PowerSeries k)) ∧
      (∀ j, (x_S j).constantCoeff = 0 ∧
        x j = ι (algebraMap (PowerSeries k) (LaurentSeries k) (x_S j))) ∧
      P.map (algebraMap (PowerSeries k) L) = ∏ j : Fin (e - 1), (Polynomial.X - Polynomial.C (x j)) ∧
      (P.map (algebraMap (PowerSeries k) L)).Splits ∧
      Function.Injective x ∧
      (∀ j, (P.map (algebraMap (PowerSeries k) L)).eval (x j) = 0 ∧
        (P.map (algebraMap (PowerSeries k) L)).derivative.eval (x j) ≠ 0) ∧
      (∀ j, SimplyBranched.Deformation.evalZero (x_S j) ((PowerSeries.derivative F).map φ) = 0) ∧
      (∀ j, SimplyBranched.Deformation.evalZero (x_S j)
        ((PowerSeries.derivative (PowerSeries.derivative F)).map φ) ≠ 0 ∧
        ι (algebraMap (PowerSeries k) (LaurentSeries k)
          (SimplyBranched.Deformation.evalZero (x_S j)
            ((PowerSeries.derivative (PowerSeries.derivative F)).map φ))) ≠ 0) ∧
      Function.Injective (fun j =>
        ι (algebraMap (PowerSeries k) (LaurentSeries k)
          (SimplyBranched.Deformation.evalZero (x_S j) (F.map φ)))) ∧
      (∀ j, SimplyBranched.Deformation.evalZero (x_S j) (F.map φ) -
        PowerSeries.C lam * (PowerSeries.X : PowerSeries k) ^ (e - 1) ∈
          Ideal.span {(PowerSeries.X : PowerSeries k) ^ e}) ∧
      (∀ j, ∃ w : PowerSeries k,
        ι (algebraMap (PowerSeries k) (LaurentSeries k)
          (SimplyBranched.Deformation.evalZero (x_S j) (F.map φ))) -
          algebraMap (PowerSeries k) L (PowerSeries.C lam * (PowerSeries.X : PowerSeries k)) =
            ι (algebraMap (PowerSeries k) (LaurentSeries k)
              ((PowerSeries.X : PowerSeries k) ^ e * w))) :=
  SimplyBranched.Deformation.lemma_2_10 e he lam mu hmu g₂ H

end SimplyBranched
