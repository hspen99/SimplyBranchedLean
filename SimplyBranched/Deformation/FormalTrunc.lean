/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.Deformation.Definitions
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Power series truncations, inverse-limit lifting, and compatible formal systems

1. Truncation maps `PowerSeries k →ₐ[k] TruncPoly k n`, Krull intersection, and inverse-limit
   lifting `CompatibleTruncSeq V → V ⊗[k] PowerSeries k` for finite-dimensional `k`-spaces.
2. `CompatibleFormalSystem π`: a system of deformations `𝒟_n` over `TruncPoly k n` with
   transition isomorphisms `𝒟_{n+1} ×_{A_{n+1}} A_n ≅ 𝒟_n`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace SimplyBranched.Deformation

/-! ### Part 1: Power series truncations and inverse-limit lifting -/

section PowerSeriesTrunc

variable (k : Type u) [Field k]

/-- The augmentation `k[[t]] →ₐ[k] k` given by constant coefficient. -/
def powerSeriesAug : PowerSeries k →ₐ[k] k where
  toRingHom := PowerSeries.constantCoeff
  commutes' r := PowerSeries.constantCoeff_C r

@[simp]
theorem powerSeriesAug_apply (f : PowerSeries k) :
    powerSeriesAug k f = PowerSeries.constantCoeff f := rfl

/-- The quotient `k`-algebra map `PowerSeries k →ₐ[k] TruncPoly k n` modulo `(t^{n+1})`. -/
def truncToTruncPoly (n : ℕ) : PowerSeries k →ₐ[k] TruncPoly k n where
  toFun f := Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) f)
  map_one' := by
    rw [PowerSeries.trunc_one]
    rfl
  map_mul' f g := by
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc]
    simp only [hd, ↓reduceIte, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hd,
      ← Polynomial.coe_mul]
    rw [Polynomial.coeff_coe, sub_self]
  map_zero' := by
    rw [map_zero, map_zero]
  map_add' f g := by
    rw [map_add, map_add]
  commutes' r := by
    rw [PowerSeries.algebraMap_apply, PowerSeries.trunc_C]
    rfl

/-- Surjectivity of `truncToTruncPoly k n`. -/
theorem truncToTruncPoly_surjective (n : ℕ) :
    Function.Surjective (truncToTruncPoly k n) := by
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨(p : PowerSeries k), ?_⟩
  dsimp [truncToTruncPoly]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc]
  simp only [hd, ↓reduceIte]
  rw [Polynomial.coeff_coe, sub_self]

/-- Kernel of `truncToTruncPoly k n` is `(PowerSeries.X ^ (n + 1))`. -/
theorem ker_truncToTruncPoly (n : ℕ) :
    RingHom.ker (truncToTruncPoly k n).toRingHom =
      Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)})
      (PowerSeries.trunc (n + 1) f) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  constructor
  · intro h d hd
    have hd' := h d hd
    rw [PowerSeries.coeff_trunc] at hd'
    simpa only [hd, ↓reduceIte] using hd'
  · intro h d hd
    rw [PowerSeries.coeff_trunc]
    simpa only [hd, ↓reduceIte] using h d hd

/-- Compatibility of `TruncPoly.proj` with `truncToTruncPoly`. -/
theorem proj_comp_truncToTruncPoly {m n : ℕ} (h : n ≤ m) :
    (TruncPoly.proj (k := k) h).comp (truncToTruncPoly k m) = truncToTruncPoly k n := by
  ext f
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)})
      (PowerSeries.trunc (m + 1) f) =
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)})
      (PowerSeries.trunc (n + 1) f)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro d hd
  have hdm : d < m + 1 := Nat.lt_of_lt_of_le hd (Nat.add_le_add_right h 1)
  simp [PowerSeries.coeff_trunc, hd, hdm]

/-- Compatibility of `TruncPoly.aug` with `truncToTruncPoly`. -/
theorem aug_comp_truncToTruncPoly (n : ℕ) :
    (TruncPoly.aug (k := k) n).comp (truncToTruncPoly k n) = powerSeriesAug k := by
  ext f
  change Polynomial.aeval (0 : k) (PowerSeries.trunc (n + 1) f) = PowerSeries.constantCoeff f
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_trunc]
  simp

/-- Intersection of all truncation kernels in `PowerSeries k` is `⊥`. -/
theorem iInf_ker_truncToTruncPoly :
    (⨅ n : ℕ, RingHom.ker (truncToTruncPoly k n).toRingHom) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Ideal.mem_iInf] at hf
  ext d
  have hd := hf d
  rw [ker_truncToTruncPoly, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hd
  exact hd d (Nat.lt_succ_self d)

/-- Coefficient extraction at degree `j ≤ n` on `TruncPoly k n`. -/
def truncPolyCoeffAt (n j : ℕ) (hj : j ≤ n) : TruncPoly k n →ₗ[k] k :=
  ((Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)}).restrictScalars k).liftQ
    (Polynomial.lcoeff k j) (fun p hp => by
      change p ∈ Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)} at hp
      rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hp
      exact hp j (Nat.lt_succ_of_le hj))

@[simp]
theorem truncPolyCoeffAt_truncToTruncPoly (n j : ℕ) (hj : j ≤ n) (f : PowerSeries k) :
    truncPolyCoeffAt k n j hj (truncToTruncPoly k n f) = PowerSeries.coeff j f := by
  change (PowerSeries.trunc (n + 1) f).coeff j = _
  rw [PowerSeries.coeff_trunc]
  simp [Nat.lt_succ_of_le hj]

@[simp]
theorem truncPolyCoeffAt_proj {m n : ℕ} (h : n ≤ m) (j : ℕ) (hj : j ≤ n) (r : TruncPoly k m) :
    truncPolyCoeffAt k n j hj (TruncPoly.proj h r) =
      truncPolyCoeffAt k m j (hj.trans h) r := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  rfl

/-- An element of `TruncPoly k n` is determined by its coefficients `0 ≤ j ≤ n`. -/
theorem truncPoly_ext {n : ℕ} {a b : TruncPoly k n}
    (h : ∀ j (hj : j ≤ n), truncPolyCoeffAt k n j hj a = truncPolyCoeffAt k n j hj b) :
    a = b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, sub_eq_zero]
  exact h d (Nat.lt_succ_iff.mp hd)

/-- A compatible sequence in `V ⊗[k] TruncPoly k n` across all `n`. -/
structure CompatibleTruncSeq (V : Type u) [AddCommGroup V] [Module k V] where
  /-- Component at truncation level `n`. -/
  atLevel : ∀ n : ℕ, V ⊗[k] TruncPoly k n
  /-- Transition compatibility from `n + 1` to `n`. -/
  compat : ∀ n : ℕ,
    LinearMap.lTensor V (TruncPoly.proj (k := k) (Nat.le_succ n)).toLinearMap
      (atLevel (n + 1)) = atLevel n

/-- Reduction compatibility holds for any `n ≤ m`. -/
theorem CompatibleTruncSeq.compat_le {V : Type u} [AddCommGroup V] [Module k V]
    (seq : CompatibleTruncSeq k V) {m n : ℕ} (h : n ≤ m) :
    LinearMap.lTensor V (TruncPoly.proj (k := k) h).toLinearMap (seq.atLevel m) =
      seq.atLevel n := by
  induction m, h using Nat.le_induction with
  | base =>
    have hid : TruncPoly.proj (k := k) (le_refl n) = AlgHom.id k (TruncPoly k n) :=
      Ideal.Quotient.factorₐ_refl (R := k) _
    rw [hid, AlgHom.toLinearMap_id, LinearMap.lTensor_id, LinearMap.id_apply]
  | succ m' hm' ih =>
    have hp : TruncPoly.proj (k := k) (Nat.le_succ_of_le hm') =
        (TruncPoly.proj (k := k) hm').comp (TruncPoly.proj (k := k) (Nat.le_succ m')) :=
      (Ideal.Quotient.factorₐ_comp (R₁ := k) _ _).symm
    rw [hp, AlgHom.comp_toLinearMap, LinearMap.lTensor_comp, LinearMap.comp_apply,
      seq.compat m', ih]

/-- Basis coordinate equivalence `(V ⊗[k] R) ≃ₗ[R] (Fin d → R)` from a finite basis of `V`. -/
def tensorFinBasisEquiv {V : Type u} [AddCommGroup V] [Module k V] {d : ℕ}
    (b : Module.Basis (Fin d) k V) (R : Type u) [CommRing R] [Algebra k R] :
    (V ⊗[k] R) ≃ₗ[k] (Fin d → R) :=
  (TensorProduct.congr b.equivFun (LinearEquiv.refl k R)).trans
    ((TensorProduct.comm k (Fin d → k) R).trans
      (TensorProduct.piScalarRight k k R (Fin d)))

@[simp]
theorem tensorFinBasisEquiv_lTensor {V : Type u} [AddCommGroup V] [Module k V] {d : ℕ}
    (b : Module.Basis (Fin d) k V) {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (x : V ⊗[k] R) (i : Fin d) :
    tensorFinBasisEquiv k b S (LinearMap.lTensor V f.toLinearMap x) i =
      f (tensorFinBasisEquiv k b R x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul v r =>
    simp only [tensorFinBasisEquiv, LinearEquiv.trans_apply, LinearMap.lTensor_tmul,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.comm_tmul,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
      AlgHom.toLinearMap_apply]
    exact (f.toLinearMap.map_smul (b.equivFun v i) r).symm
  | add x y hx hy =>
    simp [hx, hy]

/-- Lift a compatible sequence `CompatibleTruncSeq k V` (for finite-dimensional `V`) uniquely to
`V ⊗[k] PowerSeries k`. -/
def CompatibleTruncSeq.lift {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (seq : CompatibleTruncSeq k V) : V ⊗[k] PowerSeries k :=
  let b := Module.finBasis k V
  (tensorFinBasisEquiv k b (PowerSeries k)).symm fun i =>
    PowerSeries.mk fun j =>
      truncPolyCoeffAt k j j le_rfl (tensorFinBasisEquiv k b (TruncPoly k j) (seq.atLevel j) i)

/-- The lifted element reduces to `seq.atLevel n` at every level `n`. -/
theorem CompatibleTruncSeq.lTensor_lift {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (seq : CompatibleTruncSeq k V) (n : ℕ) :
    LinearMap.lTensor V (truncToTruncPoly k n).toLinearMap seq.lift = seq.atLevel n := by
  let b := Module.finBasis k V
  apply (tensorFinBasisEquiv k b (TruncPoly k n)).injective
  ext i
  rw [tensorFinBasisEquiv_lTensor]
  apply truncPoly_ext k
  intro j hj
  rw [truncPolyCoeffAt_truncToTruncPoly]
  dsimp only [CompatibleTruncSeq.lift]
  rw [LinearEquiv.apply_symm_apply, PowerSeries.coeff_mk]
  rw [← seq.compat_le k hj, tensorFinBasisEquiv_lTensor, truncPolyCoeffAt_proj]

/-- Uniqueness of the inverse limit lift for finite-dimensional `V`. -/
theorem eq_of_forall_lTensor_truncToTruncPoly_eq {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {x y : V ⊗[k] PowerSeries k}
    (h : ∀ n : ℕ, LinearMap.lTensor V (truncToTruncPoly k n).toLinearMap x =
      LinearMap.lTensor V (truncToTruncPoly k n).toLinearMap y) :
    x = y := by
  let b := Module.finBasis k V
  apply (tensorFinBasisEquiv k b (PowerSeries k)).injective
  ext i d
  have hd := h d
  have h1 := congrArg (fun z => truncPolyCoeffAt k d d le_rfl
    (tensorFinBasisEquiv k b (TruncPoly k d) z i)) hd
  simpa only [tensorFinBasisEquiv_lTensor, truncPolyCoeffAt_truncToTruncPoly] using h1

end PowerSeriesTrunc

/-! ### Part 2: Compatible formal system of deformations -/

/-- A compatible formal system of deformations of a cover `π : CurveCover k C D` over the Artinian
truncations `TruncPoly k n = k[t]/(t^{n+1})`. -/
structure CompatibleFormalSystem {k : Type u} [Field k] {C D : SmoothCurve k}
    (π : CurveCover k C D) where
  /-- Deformation at level `n` over `k[t]/(t^{n+1})`. -/
  defAt : ∀ n : ℕ, DeformationOver π (TruncPoly.aug (k := k) n)
  /-- Compatibility isomorphism between the reduction of `defAt (n + 1)` and `defAt n`. -/
  compat : ∀ n : ℕ,
    DeformationOver.Isomorphic
      ((defAt (n + 1)).baseChange (TruncPoly.proj (k := k) (Nat.le_succ n))
        (TruncPoly.comp_aug (k := k) (Nat.le_succ n)))
      (defAt n)

namespace CompatibleFormalSystem

variable {k : Type u} [Field k] {C D : SmoothCurve k} {π : CurveCover k C D}

/-- Chosen scheme isomorphism `C_{n+1} ×_{A_{n+1}} A_n ≅ C_n` compatible with covers and
reductions to `C`. -/
def compatIso (sys : CompatibleFormalSystem π) (n : ℕ) :
    ((sys.defAt (n + 1)).baseChange (TruncPoly.proj (k := k) (Nat.le_succ n))
      (TruncPoly.comp_aug (k := k) (Nat.le_succ n))).C_A.toScheme ≅
      (sys.defAt n).C_A.toScheme :=
  Classical.choose (sys.compat n).exists_iso

/-- The chosen transition isomorphism commutes with the curve covers over `D ×_k Spec A_n`. -/
theorem compatIso_cover (sys : CompatibleFormalSystem π) (n : ℕ) :
    (sys.compatIso n).hom ≫ (sys.defAt n).cover.toHom =
      ((sys.defAt (n + 1)).baseChange (TruncPoly.proj (k := k) (Nat.le_succ n))
        (TruncPoly.comp_aug (k := k) (Nat.le_succ n))).cover.toHom :=
  (Classical.choose_spec (sys.compat n).exists_iso).1

/-- Pullback morphism `(constCurve D A).toScheme ⟶ (constCurve D A').toScheme` along `φ : A' →ₐ[k] A`. -/
def constCurveProj (D : SmoothCurve k) {A' A : Type u} [CommRing A'] [CommRing A]
    [Algebra k A'] [Algebra k A] (φ : A' →ₐ[k] A) :
    (constCurve D A).toScheme ⟶ (constCurve D A').toScheme :=
  pullback.map (baseSpecMap k A) D.str (baseSpecMap k A') D.str
    (Spec.map (CommRingCat.ofHom φ.toRingHom)) (𝟙 D.toScheme) (𝟙 (Spec (.of k)))
    (by
      rw [baseSpecMap, baseSpecMap, Category.comp_id, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      ext r
      exact (AlgHom.commutes φ r).symm)
    (by simp)

end CompatibleFormalSystem

end SimplyBranched.Deformation
