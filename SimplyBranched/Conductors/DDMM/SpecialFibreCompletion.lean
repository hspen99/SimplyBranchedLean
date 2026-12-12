/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SemistableModelDef
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# Formal Completion Lemmas for Smooth and Nodal Points on Special Fibres

Proves:
1. `adicCompletionRingEquiv` and `adicCompletionRingEquiv_of_localRing`: functoriality of
   `AdicCompletion` under ring isomorphisms.
2. `dvrCompletionEquivPowerSeries`: for any DVR `(R, 𝔪)` over a field `k` with `k ↠ R / 𝔪`,
   `AdicCompletion 𝔪 R ≃+* PowerSeries k` (compatible with `evalOneₐ ↔ constantCoeff`).
3. `mvPowerSeriesQuotXY_ringEquiv_fiberProd`:
   `(MvPowerSeries (Fin 2) k ⧸ Ideal.span {X 0 * X 1}) ≃+* powerSeriesFiberProd k`.
4. `RingFiberProd`, `ringFiberProd_isLocalRing`, `ringFiberProd_maximalIdeal_pow`, and
   `ringFiberProd_completion_equiv`: for the fiber product of two DVRs over `k`,
   `AdicCompletion 𝔪 (RingFiberProd π₁ π₂) ≃+* MvPowerSeries (Fin 2) k ⧸ (X 0 * X 1)`.
5. Scheme-level consequences `isSmoothPoint_of_dvr_stalk` and `isNodalPoint_of_fiberProd_stalk`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory
open scoped Polynomial

universe u

section AdicCompletionFunctor

lemma factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (hle : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  have hm : (I ^ m • ⊤ : Ideal R) ≤ I ^ m := le_of_eq (Ideal.mul_top _)
  have hn : (I ^ n • ⊤ : Ideal R) ≤ I ^ n := le_of_eq (Ideal.mul_top _)
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x hn, ← AdicCompletion.factor_eval_eq_evalₐ I x hm]
  have hx := x.property hle
  change Submodule.factorPow I R hle (AdicCompletion.eval I R n x) = AdicCompletion.eval I R m x at hx
  rw [← hx]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.eval I R n x)
  rw [← hr]
  rfl

/-- A ring isomorphism `e : R ≃+* S` sending `I` to `J` induces `AdicCompletion I R ≃+* AdicCompletion J S`. -/
def adicCompletionRingEquiv {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (e : R ≃+* S) (hIJ : J = I.map e.toRingHom) :
    AdicCompletion I R ≃+* AdicCompletion J S :=
  have hpow : ∀ n : ℕ, J ^ n = (I ^ n).map e.toRingHom := fun n => by
    rw [hIJ, Ideal.map_pow]
  have hpow_symm : ∀ n : ℕ, I ^ n = (J ^ n).map e.symm.toRingHom := fun n => by
    rw [hpow n, Ideal.map_map]
    have hcomp : RingHom.comp e.symm.toRingHom e.toRingHom = RingHom.id R := by
      ext x; exact e.symm_apply_apply x
    rw [hcomp, Ideal.map_id]
  let qFwd (n : ℕ) : (R ⧸ I ^ n) ≃+* (S ⧸ J ^ n) :=
    Ideal.quotientEquiv (I ^ n) (J ^ n) e (hpow n)
  let qInv (n : ℕ) : (S ⧸ J ^ n) ≃+* (R ⧸ I ^ n) :=
    Ideal.quotientEquiv (J ^ n) (I ^ n) e.symm (hpow_symm n)
  let fFwd : (n : ℕ) → AdicCompletion I R →+* (S ⧸ J ^ n) :=
    fun n => (qFwd n).toRingHom.comp (AdicCompletion.evalₐ I n).toRingHom
  have hfFwd : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow J hle).comp (fFwd n) = fFwd m :=
    fun {m n} hle => by
      ext x
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
      have hm : AdicCompletion.evalₐ I m x = Ideal.Quotient.mk (I ^ m) r := by
        rw [← factorPow_evalₐ I hle x, ← hr]; rfl
      simp only [fFwd, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, ← hr, hm]
      rfl
  let fwd : AdicCompletion I R →+* AdicCompletion J S := AdicCompletion.liftRingHom J fFwd hfFwd
  have hfwd_eval : ∀ n x, AdicCompletion.evalₐ J n (fwd x) = qFwd n (AdicCompletion.evalₐ I n x) :=
    fun n x => AdicCompletion.evalₐ_liftRingHom J fFwd hfFwd n x
  let fInv : (n : ℕ) → AdicCompletion J S →+* (R ⧸ I ^ n) :=
    fun n => (qInv n).toRingHom.comp (AdicCompletion.evalₐ J n).toRingHom
  have hfInv : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow I hle).comp (fInv n) = fInv m :=
    fun {m n} hle => by
      ext x
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)
      have hm : AdicCompletion.evalₐ J m x = Ideal.Quotient.mk (J ^ m) s := by
        rw [← factorPow_evalₐ J hle x, ← hs]; rfl
      simp only [fInv, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, ← hs, hm]
      rfl
  let inv : AdicCompletion J S →+* AdicCompletion I R := AdicCompletion.liftRingHom I fInv hfInv
  have hinv_eval : ∀ n y, AdicCompletion.evalₐ I n (inv y) = qInv n (AdicCompletion.evalₐ J n y) :=
    fun n y => AdicCompletion.evalₐ_liftRingHom I fInv hfInv n y
  RingEquiv.ofRingHom fwd inv
    (RingHom.ext fun y => AdicCompletion.ext_evalₐ fun n => by
      rw [RingHom.comp_apply, RingHom.id_apply, hfwd_eval, hinv_eval]
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n y)
      rw [← hs]
      change Ideal.Quotient.mk (J ^ n) (e (e.symm s)) = Ideal.Quotient.mk (J ^ n) s
      rw [e.apply_symm_apply])
    (RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => by
      rw [RingHom.comp_apply, RingHom.id_apply, hinv_eval, hfwd_eval]
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
      rw [← hr]
      change Ideal.Quotient.mk (I ^ n) (e.symm (e r)) = Ideal.Quotient.mk (I ^ n) r
      rw [e.symm_apply_apply])

lemma map_maximalIdeal_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map e.toRingHom := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  constructor
  · intro hy
    refine ⟨x, ?_, rfl⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
    exact fun hu => hy (hu.map e.toMonoidHom)
  · rintro ⟨a, ha, hax⟩
    have hax' : a = x := e.injective hax
    subst hax'
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
    exact fun hu => ha (by simpa using hu.map e.symm.toMonoidHom)

/-- Any ring isomorphism `R ≃+* S` between local rings induces an isomorphism on maximal-adic completions. -/
def adicCompletionRingEquiv_of_localRing {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    AdicCompletion (IsLocalRing.maximalIdeal R) R ≃+*
      AdicCompletion (IsLocalRing.maximalIdeal S) S :=
  adicCompletionRingEquiv (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) e
    (map_maximalIdeal_of_ringEquiv e)

end AdicCompletionFunctor

section DVRCompletion

variable {k R : Type*} [Field k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra k R]

/-- Evaluation `k[X] →ₐ[k] R / 𝔪^n` sending `X ↦ ϖ mod 𝔪^n`. -/
def dvrPolyEval (ϖ : R) (n : ℕ) : k[X] →ₐ[k] (R ⧸ IsLocalRing.maximalIdeal R ^ n) :=
  Polynomial.aeval (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) ϖ)

lemma dvrPolyEval_eq_mk (ϖ : R) (n : ℕ) (p : k[X]) :
    dvrPolyEval (k := k) ϖ n p =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) (Polynomial.aeval ϖ p) := by
  change Polynomial.aeval (Ideal.Quotient.mkₐ k _ ϖ) p = _
  rw [Polynomial.aeval_algHom_apply]; rfl

lemma dvrPolyEval_surjective (hres : Function.Surjective ((IsLocalRing.residue R).comp (algebraMap k R)))
    {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) :
    Function.Surjective (dvrPolyEval (k := k) ϖ n) := by
  induction n with
  | zero =>
    intro y
    refine ⟨0, ?_⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, pow_zero, Ideal.one_eq_top]
    trivial
  | succ n ih =>
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨q, hq⟩ := ih (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) r)
    have hdiff : r - Polynomial.aeval ϖ q ∈ IsLocalRing.maximalIdeal R ^ n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      have hq' : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) (Polynomial.aeval ϖ q) =
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) r :=
        (dvrPolyEval_eq_mk (k := k) ϖ n q).symm.trans hq
      rw [hq', sub_self]
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hdiff
    obtain ⟨t, ht⟩ := hdiff
    obtain ⟨c, hc⟩ := hres (IsLocalRing.residue R t)
    have htc : t - algebraMap k R c ∈ IsLocalRing.maximalIdeal R := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub]
      change IsLocalRing.residue R t - ((IsLocalRing.residue R).comp (algebraMap k R)) c = 0
      rw [hc, sub_self]
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at htc
    obtain ⟨s, hs⟩ := htc
    refine ⟨q + Polynomial.C c * Polynomial.X ^ n, ?_⟩
    rw [dvrPolyEval_eq_mk, Ideal.Quotient.eq, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    refine ⟨-s, ?_⟩
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    have ht' : t = algebraMap k R c + ϖ * s := eq_add_of_sub_eq' hs
    have hr' : r = Polynomial.aeval ϖ q + ϖ ^ n * t := eq_add_of_sub_eq' ht
    rw [hr', ht', pow_succ]; ring

lemma dvrPolyEval_ker {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) :
    RingHom.ker (dvrPolyEval (k := k) ϖ n).toRingHom = Ideal.span ({Polynomial.X ^ n} : Set k[X]) := by
  classical
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change dvrPolyEval (k := k) ϖ n p = 0 ↔ _
  rw [dvrPolyEval_eq_mk, Ideal.Quotient.eq_zero_iff_mem, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  constructor
  · intro hdvd
    rw [Polynomial.X_pow_dvd_iff]
    by_contra hnot
    push Not at hnot
    have hex : ∃ d : ℕ, d < n ∧ p.coeff d ≠ 0 := hnot
    let d := Nat.find hex
    have hd_spec : d < n ∧ p.coeff d ≠ 0 := Nat.find_spec hex
    have hd_min : ∀ j < d, p.coeff j = 0 := fun j hj => by
      by_contra hne
      exact Nat.find_min hex (show j < Nat.find hex from hj) ⟨lt_trans hj hd_spec.1, hne⟩
    have hX_dvd : Polynomial.X ^ d ∣ p := Polynomial.X_pow_dvd_iff.mpr hd_min
    obtain ⟨q, hq⟩ := hX_dvd
    have hq0 : q.coeff 0 = p.coeff d := by
      have := congrArg (fun r : k[X] => r.coeff (0 + d)) hq
      rw [Polynomial.coeff_X_pow_mul] at this
      simpa using this.symm
    have hq_split : q = Polynomial.C (p.coeff d) + Polynomial.X * q.divX := by
      rw [← hq0]; exact (Polynomial.X_mul_divX_add q).symm.trans (add_comm _ _)
    have hp_val : Polynomial.aeval ϖ p =
        ϖ ^ d * (algebraMap k R (p.coeff d) + ϖ * Polynomial.aeval ϖ q.divX) := by
      have heq := congrArg (Polynomial.aeval ϖ) (hq.trans (congrArg (Polynomial.X ^ d * ·) hq_split))
      simpa only [map_mul, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C] using heq
    obtain ⟨t, ht⟩ := hdvd
    rw [hp_val] at ht
    have hpow : ϖ ^ n = ϖ ^ d * ϖ ^ (n - d) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hd_spec.1)]
    rw [hpow, mul_assoc] at ht
    have hcancel : algebraMap k R (p.coeff d) + ϖ * Polynomial.aeval ϖ q.divX = ϖ ^ (n - d) * t :=
      mul_left_cancel₀ (pow_ne_zero d hϖ.ne_zero) ht
    have hmem_m : algebraMap k R (p.coeff d) ∈ IsLocalRing.maximalIdeal R := by
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
      have hsub : 1 ≤ n - d := by omega
      refine ⟨ϖ ^ (n - d - 1) * t - Polynomial.aeval ϖ q.divX, ?_⟩
      have hpow2 : ϖ ^ (n - d) = ϖ * ϖ ^ (n - d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hsub]
      rw [hpow2] at hcancel
      linear_combination hcancel
    have hu : IsUnit (algebraMap k R (p.coeff d)) := (isUnit_iff_ne_zero.mpr hd_spec.2).map (algebraMap k R)
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem_m hu
  · rintro ⟨q, rfl⟩
    rw [map_mul, map_pow, Polynomial.aeval_X]
    exact dvd_mul_right _ _

/-- Isomorphism `(k[X] / (X^n)) ≃+* (R / 𝔪^n)` for a DVR `R` with uniformizer `ϖ` and residue field `k`. -/
def dvrPolyQuotEquiv (hres : Function.Surjective ((IsLocalRing.residue R).comp (algebraMap k R)))
    {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) :
    (k[X] ⧸ Ideal.span ({Polynomial.X ^ n} : Set k[X])) ≃+* (R ⧸ IsLocalRing.maximalIdeal R ^ n) :=
  (Ideal.quotEquivOfEq (dvrPolyEval_ker (k := k) hϖ n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (dvrPolyEval_surjective hres hϖ n))

lemma dvrPolyQuotEquiv_mk (hres : Function.Surjective ((IsLocalRing.residue R).comp (algebraMap k R)))
    {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) (p : k[X]) :
    dvrPolyQuotEquiv hres hϖ n (Ideal.Quotient.mk _ p) = dvrPolyEval ϖ n p := rfl

/-- Truncation ring homomorphism `k[[X]] →+* k[X] / (X^n)`. -/
def powerSeriesToPolyQuot (k : Type*) [Field k] (n : ℕ) :
    PowerSeries k →+* (k[X] ⧸ Ideal.span ({Polynomial.X ^ n} : Set k[X])) where
  toFun f := Ideal.Quotient.mk _ (PowerSeries.trunc n f)
  map_one' := by
    cases n with
    | zero =>
      rw [PowerSeries.trunc_zero', map_zero, eq_comm,
        ← map_one (Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ 0} : Set k[X]))),
        Ideal.Quotient.eq_zero_iff_mem, pow_zero, Ideal.span_singleton_one]
      trivial
    | succ m => rw [PowerSeries.trunc_one, map_one]
  map_mul' f g := by
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hd, PowerSeries.coeff_mul,
      Polynomial.coeff_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [PowerSeries.coeff_trunc, ite_eq_left (by omega), PowerSeries.coeff_trunc, ite_eq_left (by omega)]
  map_zero' := by rw [map_zero, map_zero]
  map_add' f g := by rw [map_add, map_add]

lemma powerSeriesToPolyQuot_compat (k : Type*) [Field k] {m n : ℕ} (hle : m ≤ n) (f : PowerSeries k) :
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow Polynomial.X hle))
      (powerSeriesToPolyQuot k n f) = powerSeriesToPolyQuot k m f := by
  change Ideal.Quotient.mk _ (PowerSeries.trunc n f) = Ideal.Quotient.mk _ (PowerSeries.trunc m f)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left (lt_of_lt_of_le hd hle),
    PowerSeries.coeff_trunc, ite_eq_left hd, sub_self]

/-- Canonical ring homomorphism `k[[X]] →+* AdicCompletion 𝔪 R` sending `X ↦ ϖ`. -/
def dvrPowerSeriesToCompletion
    (hres : Function.Surjective ((IsLocalRing.residue R).comp (algebraMap k R)))
    {ϖ : R} (hϖ : Irreducible ϖ) :
    PowerSeries k →+* AdicCompletion (IsLocalRing.maximalIdeal R) R :=
  AdicCompletion.liftRingHom (IsLocalRing.maximalIdeal R)
    (fun n => (dvrPolyQuotEquiv hres hϖ n).toRingHom.comp (powerSeriesToPolyQuot k n))
    (fun {m n} hle => by
      ext f
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      have hcomp := powerSeriesToPolyQuot_compat k hle f
      have hsub : PowerSeries.trunc n f - PowerSeries.trunc m f ∈
          Ideal.span ({Polynomial.X ^ m} : Set k[X]) := by
        rw [← Ideal.Quotient.eq]; exact hcomp
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hsub
      change Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hle
          (dvrPolyQuotEquiv hres hϖ n (Ideal.Quotient.mk _ (PowerSeries.trunc n f))) =
        dvrPolyQuotEquiv hres hϖ m (Ideal.Quotient.mk _ (PowerSeries.trunc m f))
      rw [dvrPolyQuotEquiv_mk, dvrPolyQuotEquiv_mk, dvrPolyEval_eq_mk, dvrPolyEval_eq_mk]
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ m) (Polynomial.aeval ϖ (PowerSeries.trunc n f)) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ m) (Polynomial.aeval ϖ (PowerSeries.trunc m f))
      rw [Ideal.Quotient.eq, ← map_sub, hq, map_mul, map_pow, Polynomial.aeval_X,
        hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _)

lemma dvrPowerSeriesToCompletion_evalₐ
    (hres : Function.Surjective ((IsLocalRing.residue R).comp (algebraMap k R)))
    {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) (f : PowerSeries k) :
    AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) n (dvrPowerSeriesToCompletion hres hϖ f) =
      dvrPolyQuotEquiv hres hϖ n (powerSeriesToPolyQuot k n f) := by
  dsimp only [dvrPowerSeriesToCompletion]
  exact AdicCompletion.evalₐ_liftRingHom (IsLocalRing.maximalIdeal R) _ _ n f

/-- **DVR completion isomorphism**: for any DVR `(R, 𝔪)` over a field `k` with `k ↠ R / 𝔪`,
`AdicCompletion 𝔪 R ≃+* PowerSeries k`. -/
def dvrCompletionEquivPowerSeries
    (hres : Function.Surjective ((IsLocalRing.residue R).comp (algebraMap k R)))
    {ϖ : R} (hϖ : Irreducible ϖ) :
    AdicCompletion (IsLocalRing.maximalIdeal R) R ≃+* PowerSeries k :=
  have hbij : Function.Bijective (dvrPowerSeriesToCompletion hres hϖ) := by
    constructor
    · -- Injective
      intro f g hfg
      ext d
      have h1 := congrArg (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) (d + 1)) hfg
      rw [dvrPowerSeriesToCompletion_evalₐ, dvrPowerSeriesToCompletion_evalₐ] at h1
      have h2 := (dvrPolyQuotEquiv hres hϖ (d + 1)).injective h1
      have h3 := Polynomial.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h2)) d (Nat.lt_succ_self d)
      rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_self d),
        PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_self d)] at h3
      exact sub_eq_zero.mp h3
    · -- Surjective
      intro x
      let liftPoly : ℕ → k[X] := fun n =>
        (Ideal.Quotient.mk_surjective ((dvrPolyQuotEquiv hres hϖ n).symm
          (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) n x))).choose
      have hlift : ∀ n, Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n} : Set k[X])) (liftPoly n) =
          (dvrPolyQuotEquiv hres hϖ n).symm (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) n x) :=
        fun n => (Ideal.Quotient.mk_surjective _).choose_spec
      have hcompat : ∀ {m n} (hle : m ≤ n),
          Polynomial.X ^ m ∣ (liftPoly n - liftPoly m) := fun {m n} hle => by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
        apply (dvrPolyQuotEquiv hres hϖ m).injective
        rw [hlift m, RingEquiv.apply_symm_apply, dvrPolyQuotEquiv_mk]
        have hn := congrArg (dvrPolyQuotEquiv hres hϖ n) (hlift n)
        rw [RingEquiv.apply_symm_apply, dvrPolyQuotEquiv_mk] at hn
        have hfac := congrArg (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hle) hn
        rw [factorPow_evalₐ] at hfac
        have hfac_eval : Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hle
            (dvrPolyEval (k := k) ϖ n (liftPoly n)) = dvrPolyEval (k := k) ϖ m (liftPoly n) := by
          rw [dvrPolyEval_eq_mk, dvrPolyEval_eq_mk]; rfl
        rw [← hfac_eval]
        exact hfac
      let f : PowerSeries k := PowerSeries.mk fun d => (liftPoly (d + 1)).coeff d
      refine ⟨f, AdicCompletion.ext_evalₐ fun n => ?_⟩
      rw [dvrPowerSeriesToCompletion_evalₐ]
      apply (dvrPolyQuotEquiv hres hϖ n).symm.injective
      rw [RingEquiv.symm_apply_apply, ← hlift n]
      change Ideal.Quotient.mk _ (PowerSeries.trunc n f) = Ideal.Quotient.mk _ (liftPoly n)
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hd, PowerSeries.coeff_mk]
      have hdvd := Polynomial.X_pow_dvd_iff.mp (hcompat (Nat.succ_le_of_lt hd)) d (Nat.lt_succ_self d)
      rw [Polynomial.coeff_sub] at hdvd
      exact sub_eq_zero.mpr (sub_eq_zero.mp hdvd).symm
  (RingEquiv.ofBijective (dvrPowerSeriesToCompletion hres hϖ) hbij).symm

/-- Compatibility of `dvrCompletionEquivPowerSeries` with the residue projection to `k`. -/
lemma dvrCompletionEquivPowerSeries_constantCoeff
    (hres : Function.Surjective ((IsLocalRing.residue R).comp (algebraMap k R)))
    {ϖ : R} (hϖ : Irreducible ϖ) (x : AdicCompletion (IsLocalRing.maximalIdeal R) R) :
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
        (algebraMap k R (PowerSeries.constantCoeff (dvrCompletionEquivPowerSeries hres hϖ x))) =
      AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal R) x := by
  let e := dvrCompletionEquivPowerSeries hres hϖ
  set f := e x with hf_def
  have hx : x = e.symm f := (e.symm_apply_apply x).symm
  rw [hx]
  have h1 : AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) 1 (e.symm f) =
      dvrPolyEval ϖ 1 (PowerSeries.trunc 1 f) :=
    dvrPowerSeriesToCompletion_evalₐ hres hϖ 1 f
  have htrunc1 : PowerSeries.trunc 1 f = Polynomial.C (PowerSeries.constantCoeff f) := by
    ext d
    rw [PowerSeries.coeff_trunc, Polynomial.coeff_C]
    cases d with
    | zero => simp [PowerSeries.constantCoeff]
    | succ d => simp
  rw [← AdicCompletion.factorₐ_evalₐ_one, h1, htrunc1, dvrPolyEval_eq_mk, Polynomial.aeval_C]
  rfl

end DVRCompletion

section MvPowerSeriesQuotXY

variable (k : Type*) [Field k]

/-- The fiber product `k[[u]] ×_k k[[v]]` inside `k[[u]] × k[[v]]` of pairs with equal constant term. -/
def powerSeriesFiberProd : Subring (PowerSeries k × PowerSeries k) where
  carrier := { p | PowerSeries.constantCoeff p.1 = PowerSeries.constantCoeff p.2 }
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Prod.fst_add, Prod.snd_add, map_add, map_add, ha, hb]
  zero_mem' := by simp
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Prod.fst_neg, Prod.snd_neg, map_neg, map_neg, ha]

def mvToAxis (i : Fin 2) : MvPowerSeries (Fin 2) k →+* PowerSeries k where
  toFun F := PowerSeries.mk fun n => MvPowerSeries.coeff (Finsupp.single i n) F
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_one, PowerSeries.coeff_one]
    simp [Finsupp.single_eq_zero]
  map_mul' F G := by
    ext n
    rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
      PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab _ => ?_
    simp [PowerSeries.coeff_mk]
  map_zero' := by ext n; simp
  map_add' F G := by ext n; simp [map_add]

@[simp] lemma coeff_mvToAxis (i : Fin 2) (F : MvPowerSeries (Fin 2) k) (n : ℕ) :
    PowerSeries.coeff n (mvToAxis k i F) = MvPowerSeries.coeff (Finsupp.single i n) F := by
  change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single i m) F) = _
  exact PowerSeries.coeff_mk n _

def mvToFiberProd : MvPowerSeries (Fin 2) k →+* powerSeriesFiberProd k where
  toFun F := ⟨(mvToAxis k 0 F, mvToAxis k 1 F), by
    change MvPowerSeries.coeff (Finsupp.single 0 0) F = MvPowerSeries.coeff (Finsupp.single 1 0) F
    simp⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
  map_mul' F G := Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))
  map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
  map_add' F G := Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))

lemma mvToFiberProd_surjective : Function.Surjective (mvToFiberProd k) := by
  rintro ⟨⟨f, g⟩, hfg⟩
  let F : MvPowerSeries (Fin 2) k := fun d =>
    if d 1 = 0 then PowerSeries.coeff (d 0) f
    else if d 0 = 0 then PowerSeries.coeff (d 1) g
    else 0
  refine ⟨F, Subtype.ext (Prod.ext ?_ ?_)⟩
  · ext n
    change PowerSeries.coeff n (mvToAxis k 0 F) = PowerSeries.coeff n f
    rw [coeff_mvToAxis]
    change F (Finsupp.single 0 n) = PowerSeries.coeff n f
    dsimp only [F]
    have h1 : (Finsupp.single (0 : Fin 2) n) 1 = 0 := by simp
    have h0 : (Finsupp.single (0 : Fin 2) n) 0 = n := by simp
    rw [ite_eq_left h1, h0]
  · ext n
    change PowerSeries.coeff n (mvToAxis k 1 F) = PowerSeries.coeff n g
    rw [coeff_mvToAxis]
    change F (Finsupp.single 1 n) = PowerSeries.coeff n g
    dsimp only [F]
    cases n with
    | zero =>
      have h1 : (Finsupp.single (1 : Fin 2) 0) 1 = 0 := by simp
      have h0 : (Finsupp.single (1 : Fin 2) 0) 0 = 0 := by simp
      rw [ite_eq_left h1, h0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hfg
    | succ m =>
      have h1 : (Finsupp.single (1 : Fin 2) (m + 1)) 1 ≠ 0 := by simp
      have h0 : (Finsupp.single (1 : Fin 2) (m + 1)) 0 = 0 := by simp
      have h2 : (Finsupp.single (1 : Fin 2) (m + 1)) 1 = m + 1 := by simp
      rw [ite_eq_right h1, ite_eq_left h0, h2]

lemma mvToFiberProd_ker :
    RingHom.ker (mvToFiberProd k) =
      Ideal.span ({(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) * MvPowerSeries.X 1} : Set _) := by
  ext F
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  let xy : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hXY : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) * MvPowerSeries.X 1 =
      MvPowerSeries.monomial xy 1 := by
    have h0 : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) = MvPowerSeries.monomial (Finsupp.single 0 1) 1 := rfl
    have h1 : (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) = MvPowerSeries.monomial (Finsupp.single 1 1) 1 := rfl
    rw [h0, h1, MvPowerSeries.monomial_mul_monomial, mul_one]
  constructor
  · intro hF
    have h0 : ∀ n, MvPowerSeries.coeff (Finsupp.single 0 n) F = 0 := fun n => by
      have := congrArg (fun p : powerSeriesFiberProd k => PowerSeries.coeff n p.1.1) hF
      simpa [mvToFiberProd] using this
    have h1 : ∀ n, MvPowerSeries.coeff (Finsupp.single 1 n) F = 0 := fun n => by
      have := congrArg (fun p : powerSeriesFiberProd k => PowerSeries.coeff n p.1.2) hF
      simpa [mvToFiberProd] using this
    let G : MvPowerSeries (Fin 2) k := fun d => MvPowerSeries.coeff (d + xy) F
    refine ⟨G, MvPowerSeries.ext fun d => ?_⟩
    rw [hXY, MvPowerSeries.coeff_monomial_mul]
    by_cases hle : xy ≤ d
    · rw [ite_eq_left hle, one_mul]
      change MvPowerSeries.coeff d F = MvPowerSeries.coeff (d - xy + xy) F
      rw [tsub_add_cancel_of_le hle]
    · rw [ite_eq_right hle]
      have hzero : d 0 = 0 ∨ d 1 = 0 := by
        by_contra hpos
        push Not at hpos
        apply hle
        intro i
        fin_cases i
        · simp [xy]; omega
        · simp [xy]; omega
      rcases hzero with hd0 | hd1
      · have hd_eq : d = Finsupp.single 1 (d 1) := by
          ext i; fin_cases i <;> simp [hd0]
        rw [hd_eq]; exact h1 (d 1)
      · have hd_eq : d = Finsupp.single 0 (d 0) := by
          ext i; fin_cases i <;> simp [hd1]
        rw [hd_eq]; exact h0 (d 0)
  · rintro ⟨G, rfl⟩
    apply Subtype.ext; apply Prod.ext <;> ext n
    · change PowerSeries.coeff n (mvToAxis k 0 ((MvPowerSeries.X 0 * MvPowerSeries.X 1) * G)) =
        PowerSeries.coeff n 0
      rw [coeff_mvToAxis, map_zero, hXY, MvPowerSeries.coeff_monomial_mul]
      have hnot : ¬ xy ≤ Finsupp.single 0 n := fun h => by
        have := h 1; simp [xy] at this
      rw [ite_eq_right hnot]
    · change PowerSeries.coeff n (mvToAxis k 1 ((MvPowerSeries.X 0 * MvPowerSeries.X 1) * G)) =
        PowerSeries.coeff n 0
      rw [coeff_mvToAxis, map_zero, hXY, MvPowerSeries.coeff_monomial_mul]
      have hnot : ¬ xy ≤ Finsupp.single 1 n := fun h => by
        have := h 0; simp [xy] at this
      rw [ite_eq_right hnot]

/-- Ring isomorphism `k[[u, v]] / (u · v) ≃+* (k[[u]] ×_k k[[v]])`. -/
def mvPowerSeriesQuotXY_ringEquiv_fiberProd :
    (MvPowerSeries (Fin 2) k ⧸
      Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) * MvPowerSeries.X 1}) ≃+*
      powerSeriesFiberProd k :=
  (Ideal.quotEquivOfEq (mvToFiberProd_ker k).symm).trans
    (RingHom.quotientKerEquivOfSurjective (mvToFiberProd_surjective k))

end MvPowerSeriesQuotXY

section FiberProdCompletion

variable {k R₁ R₂ : Type*} [Field k]
  [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁] [Algebra k R₁]
  [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂] [Algebra k R₂]

/-- Fiber product `R₁ ×_k R₂ = { (a, b) ∈ R₁ × R₂ | π₁ a = π₂ b }`. -/
def RingFiberProd (π₁ : R₁ →+* k) (π₂ : R₂ →+* k) : Subring (R₁ × R₂) where
  carrier := { p | π₁ p.1 = π₂ p.2 }
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Prod.fst_add, Prod.snd_add, map_add, map_add, ha, hb]
  zero_mem' := by simp
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Prod.fst_neg, Prod.snd_neg, map_neg, map_neg, ha]

omit [Algebra k R₁] [Algebra k R₂] in
lemma ringFiberProd_isUnit_iff (π₁ : R₁ →+* k) (π₂ : R₂ →+* k)
    (hker₁ : RingHom.ker π₁ = IsLocalRing.maximalIdeal R₁)
    (hker₂ : RingHom.ker π₂ = IsLocalRing.maximalIdeal R₂)
    (x : RingFiberProd π₁ π₂) :
    IsUnit x ↔ π₁ x.1.1 ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 := congrArg (fun p : RingFiberProd π₁ π₂ => π₁ p.1.1) u.mul_inv
    simp only [Subring.coe_mul, Prod.fst_mul, map_mul, h0, zero_mul, OneMemClass.coe_one,
      Prod.fst_one, map_one] at h1
    exact zero_ne_one h1
  · intro hne
    have hne₂ : π₂ x.1.2 ≠ 0 := by rw [← x.2]; exact hne
    have hu₁ : IsUnit x.1.1 := by
      by_contra hnu
      exact hne (RingHom.mem_ker.mp (hker₁.symm ▸ (IsLocalRing.mem_maximalIdeal _).mpr hnu))
    have hu₂ : IsUnit x.1.2 := by
      by_contra hnu
      exact hne₂ (RingHom.mem_ker.mp (hker₂.symm ▸ (IsLocalRing.mem_maximalIdeal _).mpr hnu))
    obtain ⟨u₁, hu₁_eq⟩ := hu₁
    obtain ⟨u₂, hu₂_eq⟩ := hu₂
    have hinv_mem : π₁ (u₁⁻¹ : R₁ˣ).1 = π₂ (u₂⁻¹ : R₂ˣ).1 := by
      have h1 : π₁ x.1.1 * π₁ (u₁⁻¹ : R₁ˣ).1 = 1 := by
        rw [← map_mul, ← hu₁_eq, Units.mul_inv, map_one]
      have h2 : π₂ x.1.2 * π₂ (u₂⁻¹ : R₂ˣ).1 = 1 := by
        rw [← map_mul, ← hu₂_eq, Units.mul_inv, map_one]
      rw [← x.2] at h2
      exact mul_left_cancel₀ hne (h1.trans h2.symm)
    refine isUnit_iff_exists_inv.mpr ⟨⟨((u₁⁻¹ : R₁ˣ).1, (u₂⁻¹ : R₂ˣ).1), hinv_mem⟩, ?_⟩
    apply Subtype.ext; apply Prod.ext
    · change x.1.1 * (u₁⁻¹ : R₁ˣ).1 = 1; rw [← hu₁_eq, Units.mul_inv]
    · change x.1.2 * (u₂⁻¹ : R₂ˣ).1 = 1; rw [← hu₂_eq, Units.mul_inv]

omit [Algebra k R₁] [Algebra k R₂] in
lemma ringFiberProd_isLocalRing (π₁ : R₁ →+* k) (π₂ : R₂ →+* k)
    (hker₁ : RingHom.ker π₁ = IsLocalRing.maximalIdeal R₁)
    (hker₂ : RingHom.ker π₂ = IsLocalRing.maximalIdeal R₂) :
    IsLocalRing (RingFiberProd π₁ π₂) := by
  have _ : Nontrivial (RingFiberProd π₁ π₂) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun p : RingFiberProd π₁ π₂ => π₁ p.1.1) h
    simp at this⟩⟩
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  rw [mem_nonunits_iff, ringFiberProd_isUnit_iff π₁ π₂ hker₁ hker₂, not_not] at ha hb ⊢
  change π₁ (a.1.1 + b.1.1) = 0
  rw [map_add, ha, hb, add_zero]

omit [Algebra k R₁] [Algebra k R₂] in
lemma ringFiberProd_mem_maximalIdeal_iff (π₁ : R₁ →+* k) (π₂ : R₂ →+* k)
    (hker₁ : RingHom.ker π₁ = IsLocalRing.maximalIdeal R₁)
    (hker₂ : RingHom.ker π₂ = IsLocalRing.maximalIdeal R₂)
    [IsLocalRing (RingFiberProd π₁ π₂)] (x : RingFiberProd π₁ π₂) :
    x ∈ IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂) ↔
      x.1.1 ∈ IsLocalRing.maximalIdeal R₁ ∧ x.1.2 ∈ IsLocalRing.maximalIdeal R₂ := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ringFiberProd_isUnit_iff π₁ π₂ hker₁ hker₂,
    not_not, ← hker₁, ← hker₂, RingHom.mem_ker, RingHom.mem_ker]
  exact ⟨fun h => ⟨h, x.2.symm.trans h⟩, fun h => h.1⟩

lemma ringFiberProd_mem_maximalIdeal_pow_iff (π₁ : R₁ →+* k) (π₂ : R₂ →+* k)
    (hker₁ : RingHom.ker π₁ = IsLocalRing.maximalIdeal R₁)
    (hker₂ : RingHom.ker π₂ = IsLocalRing.maximalIdeal R₂)
    (hsec₁ : ∀ c : k, π₁ (algebraMap k R₁ c) = c)
    (hsec₂ : ∀ c : k, π₂ (algebraMap k R₂ c) = c)
    [IsLocalRing (RingFiberProd π₁ π₂)] {n : ℕ} (hn : 1 ≤ n) (x : RingFiberProd π₁ π₂) :
    x ∈ IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂) ^ n ↔
      x.1.1 ∈ IsLocalRing.maximalIdeal R₁ ^ n ∧ x.1.2 ∈ IsLocalRing.maximalIdeal R₂ ^ n := by
  let p₁ : RingFiberProd π₁ π₂ →+* R₁ := (RingHom.fst R₁ R₂).comp (RingFiberProd π₁ π₂).subtype
  let p₂ : RingFiberProd π₁ π₂ →+* R₂ := (RingHom.snd R₁ R₂).comp (RingFiberProd π₁ π₂).subtype
  constructor
  · intro hx
    have hm₁ : IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂) ≤ (IsLocalRing.maximalIdeal R₁).comap p₁ :=
      fun z hz => ((ringFiberProd_mem_maximalIdeal_iff π₁ π₂ hker₁ hker₂ z).mp hz).1
    have hm₂ : IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂) ≤ (IsLocalRing.maximalIdeal R₂).comap p₂ :=
      fun z hz => ((ringFiberProd_mem_maximalIdeal_iff π₁ π₂ hker₁ hker₂ z).mp hz).2
    have h1 := Ideal.pow_right_mono hm₁ n hx
    have h2 := Ideal.pow_right_mono hm₂ n hx
    exact ⟨Ideal.le_comap_pow p₁ n h1, Ideal.le_comap_pow p₂ n h2⟩
  · rintro ⟨hx₁, hx₂⟩
    obtain ⟨ϖ₁, hϖ₁⟩ := IsDiscreteValuationRing.exists_irreducible R₁
    obtain ⟨ϖ₂, hϖ₂⟩ := IsDiscreteValuationRing.exists_irreducible R₂
    rw [hϖ₁.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx₁
    rw [hϖ₂.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx₂
    obtain ⟨r₁, hr₁⟩ := hx₁
    obtain ⟨r₂, hr₂⟩ := hx₂
    have hϖ₁_ker : π₁ ϖ₁ = 0 := RingHom.mem_ker.mp (hker₁.symm ▸ (hϖ₁.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton _)))
    have hϖ₂_ker : π₂ ϖ₂ = 0 := RingHom.mem_ker.mp (hker₂.symm ▸ (hϖ₂.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton _)))
    let w₁ : RingFiberProd π₁ π₂ := ⟨(ϖ₁, 0), show π₁ ϖ₁ = π₂ 0 by rw [hϖ₁_ker, map_zero]⟩
    let w₂ : RingFiberProd π₁ π₂ := ⟨(0, ϖ₂), show π₁ 0 = π₂ ϖ₂ by rw [hϖ₂_ker, map_zero]⟩
    let s₁ : RingFiberProd π₁ π₂ :=
      ⟨(r₁, algebraMap k R₂ (π₁ r₁)), show π₁ r₁ = π₂ (algebraMap k R₂ (π₁ r₁)) from (hsec₂ _).symm⟩
    let s₂ : RingFiberProd π₁ π₂ :=
      ⟨(algebraMap k R₁ (π₂ r₂), r₂), show π₁ (algebraMap k R₁ (π₂ r₂)) = π₂ r₂ from hsec₁ _⟩
    have hw₁_m : w₁ ∈ IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂) :=
      (ringFiberProd_mem_maximalIdeal_iff π₁ π₂ hker₁ hker₂ w₁).mpr
        ⟨hϖ₁.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton _), zero_mem _⟩
    have hw₂_m : w₂ ∈ IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂) :=
      (ringFiberProd_mem_maximalIdeal_iff π₁ π₂ hker₁ hker₂ w₂).mpr
        ⟨zero_mem _, hϖ₂.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton _)⟩
    have hx_eq : x = w₁ ^ n * s₁ + w₂ ^ n * s₂ := by
      apply Subtype.ext; apply Prod.ext
      · change x.1.1 = ϖ₁ ^ n * r₁ + 0 ^ n * algebraMap k R₁ (π₂ r₂)
        rw [zero_pow (by omega), zero_mul, add_zero]; exact hr₁
      · change x.1.2 = 0 ^ n * algebraMap k R₂ (π₁ r₁) + ϖ₂ ^ n * r₂
        rw [zero_pow (by omega), zero_mul, zero_add]; exact hr₂
    rw [hx_eq]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hw₁_m n))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hw₂_m n))

/-- Completion of `RingFiberProd π₁ π₂` is isomorphic to `k[[u]] ×_k k[[v]]`. -/
def ringFiberProd_completion_equiv (π₁ : R₁ →+* k) (π₂ : R₂ →+* k)
    (hker₁ : RingHom.ker π₁ = IsLocalRing.maximalIdeal R₁)
    (hker₂ : RingHom.ker π₂ = IsLocalRing.maximalIdeal R₂)
    (hsec₁ : ∀ c : k, π₁ (algebraMap k R₁ c) = c)
    (hsec₂ : ∀ c : k, π₂ (algebraMap k R₂ c) = c)
    [IsLocalRing (RingFiberProd π₁ π₂)] :
    AdicCompletion (IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂)) (RingFiberProd π₁ π₂) ≃+*
      powerSeriesFiberProd k :=
  have hres₁ : Function.Surjective ((IsLocalRing.residue R₁).comp (algebraMap k R₁)) := fun y => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨π₁ r, ?_⟩
    change Ideal.Quotient.mk _ (algebraMap k R₁ (π₁ r)) = Ideal.Quotient.mk _ r
    rw [Ideal.Quotient.eq, ← hker₁, RingHom.mem_ker, map_sub, hsec₁, sub_self]
  have hres₂ : Function.Surjective ((IsLocalRing.residue R₂).comp (algebraMap k R₂)) := fun y => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨π₂ r, ?_⟩
    change Ideal.Quotient.mk _ (algebraMap k R₂ (π₂ r)) = Ideal.Quotient.mk _ r
    rw [Ideal.Quotient.eq, ← hker₂, RingHom.mem_ker, map_sub, hsec₂, sub_self]
  let ϖ₁ := (IsDiscreteValuationRing.exists_irreducible R₁).choose
  have hϖ₁ : Irreducible ϖ₁ := (IsDiscreteValuationRing.exists_irreducible R₁).choose_spec
  let ϖ₂ := (IsDiscreteValuationRing.exists_irreducible R₂).choose
  have hϖ₂ : Irreducible ϖ₂ := (IsDiscreteValuationRing.exists_irreducible R₂).choose_spec
  let e₁ := dvrCompletionEquivPowerSeries hres₁ hϖ₁
  let e₂ := dvrCompletionEquivPowerSeries hres₂ hϖ₂
  let p₁ : RingFiberProd π₁ π₂ →+* R₁ := (RingHom.fst R₁ R₂).comp (RingFiberProd π₁ π₂).subtype
  let p₂ : RingFiberProd π₁ π₂ →+* R₂ := (RingHom.snd R₁ R₂).comp (RingFiberProd π₁ π₂).subtype
  let qMap₁ (n : ℕ) : (RingFiberProd π₁ π₂ ⧸ IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂) ^ n) →+*
      (R₁ ⧸ IsLocalRing.maximalIdeal R₁ ^ n) :=
    Ideal.quotientMap (IsLocalRing.maximalIdeal R₁ ^ n) p₁ (fun x hx => by
      cases n with
      | zero => simp
      | succ m => exact ((ringFiberProd_mem_maximalIdeal_pow_iff π₁ π₂ hker₁ hker₂ hsec₁ hsec₂ (Nat.succ_pos m) x).mp hx).1)
  let qMap₂ (n : ℕ) : (RingFiberProd π₁ π₂ ⧸ IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂) ^ n) →+*
      (R₂ ⧸ IsLocalRing.maximalIdeal R₂ ^ n) :=
    Ideal.quotientMap (IsLocalRing.maximalIdeal R₂ ^ n) p₂ (fun x hx => by
      cases n with
      | zero => simp
      | succ m => exact ((ringFiberProd_mem_maximalIdeal_pow_iff π₁ π₂ hker₁ hker₂ hsec₁ hsec₂ (Nat.succ_pos m) x).mp hx).2)
  let fProj₁ : (n : ℕ) → AdicCompletion (IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂)) (RingFiberProd π₁ π₂) →+*
      (R₁ ⧸ IsLocalRing.maximalIdeal R₁ ^ n) :=
    fun n => (qMap₁ n).comp (AdicCompletion.evalₐ _ n).toRingHom
  have hfProj₁ : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R₁) hle).comp (fProj₁ n) = fProj₁ m :=
    fun {m n} hle => by
      ext x
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ n x)
      have hm : AdicCompletion.evalₐ _ m x = Ideal.Quotient.mk _ a := by rw [← factorPow_evalₐ _ hle x, ← ha]; rfl
      simp only [fProj₁, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← ha, hm]; rfl
  let proj₁ : AdicCompletion (IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂)) (RingFiberProd π₁ π₂) →+*
      AdicCompletion (IsLocalRing.maximalIdeal R₁) R₁ :=
    AdicCompletion.liftRingHom (IsLocalRing.maximalIdeal R₁) fProj₁ hfProj₁
  have hproj₁_eval : ∀ n x, AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R₁) n (proj₁ x) =
      qMap₁ n (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂)) n x) := fun n x =>
    AdicCompletion.evalₐ_liftRingHom (IsLocalRing.maximalIdeal R₁) fProj₁ hfProj₁ n x
  let fProj₂ : (n : ℕ) → AdicCompletion (IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂)) (RingFiberProd π₁ π₂) →+*
      (R₂ ⧸ IsLocalRing.maximalIdeal R₂ ^ n) :=
    fun n => (qMap₂ n).comp (AdicCompletion.evalₐ _ n).toRingHom
  have hfProj₂ : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R₂) hle).comp (fProj₂ n) = fProj₂ m :=
    fun {m n} hle => by
      ext x
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ n x)
      have hm : AdicCompletion.evalₐ _ m x = Ideal.Quotient.mk _ a := by rw [← factorPow_evalₐ _ hle x, ← ha]; rfl
      simp only [fProj₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← ha, hm]; rfl
  let proj₂ : AdicCompletion (IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂)) (RingFiberProd π₁ π₂) →+*
      AdicCompletion (IsLocalRing.maximalIdeal R₂) R₂ :=
    AdicCompletion.liftRingHom (IsLocalRing.maximalIdeal R₂) fProj₂ hfProj₂
  have hproj₂_eval : ∀ n x, AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R₂) n (proj₂ x) =
      qMap₂ n (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂)) n x) := fun n x =>
    AdicCompletion.evalₐ_liftRingHom (IsLocalRing.maximalIdeal R₂) fProj₂ hfProj₂ n x
  let Φ : AdicCompletion (IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂)) (RingFiberProd π₁ π₂) →+*
      powerSeriesFiberProd k :=
    { toFun := fun x => ⟨(e₁ (proj₁ x), e₂ (proj₂ x)), by
        have h1 := dvrCompletionEquivPowerSeries_constantCoeff hres₁ hϖ₁ (proj₁ x)
        have h2 := dvrCompletionEquivPowerSeries_constantCoeff hres₂ hϖ₂ (proj₂ x)
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ 1 x)
        have he1 : AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal R₁) (proj₁ x) =
            Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₁) a.1.1 := by
          rw [← AdicCompletion.factorₐ_evalₐ_one, hproj₁_eval, ← ha]; rfl
        have he2 : AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal R₂) (proj₂ x) =
            Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₂) a.1.2 := by
          rw [← AdicCompletion.factorₐ_evalₐ_one, hproj₂_eval, ← ha]; rfl
        rw [he1, Ideal.Quotient.eq] at h1
        have h1' : algebraMap k R₁ (PowerSeries.constantCoeff (e₁ (proj₁ x))) - a.1.1 ∈ RingHom.ker π₁ :=
          hker₁.symm ▸ h1
        rw [RingHom.mem_ker, map_sub, hsec₁] at h1'
        rw [he2, Ideal.Quotient.eq] at h2
        have h2' : algebraMap k R₂ (PowerSeries.constantCoeff (e₂ (proj₂ x))) - a.1.2 ∈ RingHom.ker π₂ :=
          hker₂.symm ▸ h2
        rw [RingHom.mem_ker, map_sub, hsec₂] at h2'
        exact (sub_eq_zero.mp h1').trans (a.2.trans (sub_eq_zero.mp h2').symm)⟩
      map_one' := Subtype.ext (Prod.ext
        (by change e₁ (proj₁ 1) = 1; rw [proj₁.map_one, e₁.map_one])
        (by change e₂ (proj₂ 1) = 1; rw [proj₂.map_one, e₂.map_one]))
      map_mul' := fun x y => Subtype.ext (Prod.ext
        (by change e₁ (proj₁ (x * y)) = e₁ (proj₁ x) * e₁ (proj₁ y); rw [proj₁.map_mul, e₁.map_mul])
        (by change e₂ (proj₂ (x * y)) = e₂ (proj₂ x) * e₂ (proj₂ y); rw [proj₂.map_mul, e₂.map_mul]))
      map_zero' := Subtype.ext (Prod.ext
        (by change e₁ (proj₁ 0) = 0; rw [proj₁.map_zero, e₁.map_zero])
        (by change e₂ (proj₂ 0) = 0; rw [proj₂.map_zero, e₂.map_zero]))
      map_add' := fun x y => Subtype.ext (Prod.ext
        (by change e₁ (proj₁ (x + y)) = e₁ (proj₁ x) + e₁ (proj₁ y); rw [proj₁.map_add, e₁.map_add])
        (by change e₂ (proj₂ (x + y)) = e₂ (proj₂ x) + e₂ (proj₂ y); rw [proj₂.map_add, e₂.map_add])) }
  have hbij : Function.Bijective Φ := by
    constructor
    · -- Injective
      intro x y hxy
      have h1 : proj₁ x = proj₁ y := e₁.injective (congrArg (fun p : powerSeriesFiberProd k => p.1.1) hxy)
      have h2 : proj₂ x = proj₂ y := e₂.injective (congrArg (fun p : powerSeriesFiberProd k => p.1.2) hxy)
      refine AdicCompletion.ext_evalₐ fun n => ?_
      cases n with
      | zero =>
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ 0 x)
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ 0 y)
        rw [← ha, ← hb, Ideal.Quotient.eq, pow_zero, Ideal.one_eq_top]; trivial
      | succ m =>
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (m + 1) x)
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (m + 1) y)
        rw [← ha, ← hb, Ideal.Quotient.eq,
          ringFiberProd_mem_maximalIdeal_pow_iff π₁ π₂ hker₁ hker₂ hsec₁ hsec₂ (Nat.succ_pos m)]
        have hp1 := congrArg (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R₁) (m + 1)) h1
        have hp2 := congrArg (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R₂) (m + 1)) h2
        rw [hproj₁_eval, hproj₁_eval, ← ha, ← hb] at hp1
        rw [hproj₂_eval, hproj₂_eval, ← ha, ← hb] at hp2
        exact ⟨Ideal.Quotient.eq.mp hp1, Ideal.Quotient.eq.mp hp2⟩
    · -- Surjective
      rintro ⟨⟨f, g⟩, hfg⟩
      let y₁ : AdicCompletion (IsLocalRing.maximalIdeal R₁) R₁ := e₁.symm f
      let y₂ : AdicCompletion (IsLocalRing.maximalIdeal R₂) R₂ := e₂.symm g
      have hconst : ∀ n, 1 ≤ n →
          ∀ a : R₁, Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₁ ^ n) a = AdicCompletion.evalₐ _ n y₁ →
          ∀ b : R₂, Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₂ ^ n) b = AdicCompletion.evalₐ _ n y₂ →
          π₁ a = π₂ b := fun n hn a ha b hb => by
        have h1 := dvrCompletionEquivPowerSeries_constantCoeff hres₁ hϖ₁ y₁
        have h2 := dvrCompletionEquivPowerSeries_constantCoeff hres₂ hϖ₂ y₂
        rw [e₁.apply_symm_apply] at h1
        rw [e₂.apply_symm_apply] at h2
        have h1a : AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal R₁) y₁ =
            Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₁) a := by
          rw [← AdicCompletion.factorₐ_evalₐ_one, ← factorPow_evalₐ _ hn y₁, ← ha]; rfl
        have h2b : AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal R₂) y₂ =
            Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₂) b := by
          rw [← AdicCompletion.factorₐ_evalₐ_one, ← factorPow_evalₐ _ hn y₂, ← hb]; rfl
        rw [h1a, Ideal.Quotient.eq] at h1
        have h1' : algebraMap k R₁ (PowerSeries.constantCoeff f) - a ∈ RingHom.ker π₁ := hker₁.symm ▸ h1
        rw [RingHom.mem_ker, map_sub, hsec₁] at h1'
        rw [h2b, Ideal.Quotient.eq] at h2
        have h2' : algebraMap k R₂ (PowerSeries.constantCoeff g) - b ∈ RingHom.ker π₂ := hker₂.symm ▸ h2
        rw [RingHom.mem_ker, map_sub, hsec₂] at h2'
        exact (sub_eq_zero.mp h1').symm.trans (hfg.trans (sub_eq_zero.mp h2'))
      let liftVal : (n : ℕ) → RingFiberProd π₁ π₂ := fun n =>
        match n with
        | 0 => 0
        | m + 1 =>
          let a := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (m + 1) y₁)).choose
          let b := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (m + 1) y₂)).choose
          have ha := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (m + 1) y₁)).choose_spec
          have hb := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (m + 1) y₂)).choose_spec
          ⟨(a, b), hconst (m + 1) (Nat.succ_pos m) a ha b hb⟩
      let x : AdicCompletion (IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂)) (RingFiberProd π₁ π₂) :=
        ⟨fun n => Ideal.Quotient.mk (IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂) ^ n • ⊤) (liftVal n),
          fun {m n} hle => by
            cases m with
            | zero =>
              change Ideal.Quotient.mk _ (liftVal n) = Ideal.Quotient.mk _ (liftVal 0)
              rw [Ideal.Quotient.eq, smul_eq_mul, pow_zero, Ideal.one_eq_top, Ideal.top_mul]; trivial
            | succ m' =>
              have hn : 1 ≤ n := le_trans (Nat.succ_pos m') hle
              obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
              change Ideal.Quotient.mk _ (liftVal (n' + 1)) = Ideal.Quotient.mk _ (liftVal (m' + 1))
              rw [Ideal.Quotient.eq, smul_eq_mul, Ideal.mul_top,
                ringFiberProd_mem_maximalIdeal_pow_iff π₁ π₂ hker₁ hker₂ hsec₁ hsec₂ (Nat.succ_pos m')]
              have ha_m := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (m' + 1) y₁)).choose_spec
              have ha_n := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (n' + 1) y₁)).choose_spec
              have hb_m := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (m' + 1) y₂)).choose_spec
              have hb_n := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (n' + 1) y₂)).choose_spec
              have h1 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₁ ^ (m' + 1)) (liftVal (n' + 1)).1.1 =
                  Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₁ ^ (m' + 1)) (liftVal (m' + 1)).1.1 := by
                change Ideal.Quotient.factorPow _ hle (Ideal.Quotient.mk _ _) = _
                rw [ha_n, factorPow_evalₐ, ← ha_m]
              have h2 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₂ ^ (m' + 1)) (liftVal (n' + 1)).1.2 =
                  Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₂ ^ (m' + 1)) (liftVal (m' + 1)).1.2 := by
                change Ideal.Quotient.factorPow _ hle (Ideal.Quotient.mk _ _) = _
                rw [hb_n, factorPow_evalₐ, ← hb_m]
              exact ⟨Ideal.Quotient.eq.mp h1, Ideal.Quotient.eq.mp h2⟩⟩
      refine ⟨x, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change e₁ (proj₁ x) = f
        apply e₁.symm.injective; rw [e₁.symm_apply_apply]
        refine AdicCompletion.ext_evalₐ fun n => ?_
        cases n with
        | zero =>
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ 0 (proj₁ x))
          obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ 0 y₁)
          rw [← hr, ← hs, Ideal.Quotient.eq, pow_zero, Ideal.one_eq_top]; trivial
        | succ m =>
          rw [hproj₁_eval]
          have hxm : AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂)) (m + 1) x =
              Ideal.Quotient.mk _ (liftVal (m + 1)) := by
            rw [← AdicCompletion.factor_eval_eq_evalₐ _ x (le_of_eq (Ideal.mul_top _))]; rfl
          rw [hxm]
          exact (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (m + 1) y₁)).choose_spec
      · change e₂ (proj₂ x) = g
        apply e₂.symm.injective; rw [e₂.symm_apply_apply]
        refine AdicCompletion.ext_evalₐ fun n => ?_
        cases n with
        | zero =>
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ 0 (proj₂ x))
          obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ 0 y₂)
          rw [← hr, ← hs, Ideal.Quotient.eq, pow_zero, Ideal.one_eq_top]; trivial
        | succ m =>
          rw [hproj₂_eval]
          have hxm : AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (RingFiberProd π₁ π₂)) (m + 1) x =
              Ideal.Quotient.mk _ (liftVal (m + 1)) := by
            rw [← AdicCompletion.factor_eval_eq_evalₐ _ x (le_of_eq (Ideal.mul_top _))]; rfl
          rw [hxm]
          exact (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (m + 1) y₂)).choose_spec
  RingEquiv.ofBijective Φ hbij

end FiberProdCompletion

section SchemeSmoothNodalCriteria

/-- A point `x : X` whose stalk is isomorphic to a DVR over `k` with residue field `k`
is formally smooth (`IsSmoothPoint k X x`). -/
lemma isSmoothPoint_of_dvr_stalk {k : Type u} [Field k] {X : Scheme.{u}} {x : X}
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra k R]
    (e : X.presheaf.stalk x ≃+* R)
    (hres : Function.Surjective ((IsLocalRing.residue R).comp (algebraMap k R))) :
    IsSmoothPoint k X x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  exact ⟨(adicCompletionRingEquiv_of_localRing e).trans (dvrCompletionEquivPowerSeries hres hϖ)⟩

/-- A point `x : X` whose stalk is isomorphic to the fiber product of two DVRs over `k`
is formally nodal (`IsNodalPoint k X x`). -/
lemma isNodalPoint_of_fiberProd_stalk {k : Type u} [Field k] {X : Scheme.{u}} {x : X}
    {R₁ R₂ : Type u}
    [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁] [Algebra k R₁]
    [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂] [Algebra k R₂]
    {π₁ : R₁ →+* k} {π₂ : R₂ →+* k}
    (hker₁ : RingHom.ker π₁ = IsLocalRing.maximalIdeal R₁)
    (hker₂ : RingHom.ker π₂ = IsLocalRing.maximalIdeal R₂)
    (hsec₁ : ∀ c : k, π₁ (algebraMap k R₁ c) = c)
    (hsec₂ : ∀ c : k, π₂ (algebraMap k R₂ c) = c)
    (e : X.presheaf.stalk x ≃+* RingFiberProd π₁ π₂) :
    IsNodalPoint k X x := by
  let _ : IsLocalRing (RingFiberProd π₁ π₂) := ringFiberProd_isLocalRing π₁ π₂ hker₁ hker₂
  exact ⟨(adicCompletionRingEquiv_of_localRing e).trans
    ((ringFiberProd_completion_equiv π₁ π₂ hker₁ hker₂ hsec₁ hsec₂).trans
      (mvPowerSeriesQuotXY_ringEquiv_fiberProd k).symm)⟩

end SchemeSmoothNodalCriteria

end SimplyBranched.Conductors.DDMM
