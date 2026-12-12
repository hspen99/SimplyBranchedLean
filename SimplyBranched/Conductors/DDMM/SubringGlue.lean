/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# DVR Normality Lemma and Ambient-Field Subring Gluing

Provides two general-purpose algebraic geometry tools used for the cluster-tree model `ℳ` and
its normal cover `ℋ`:
1. `mem_subalgebra_of_isIntegral_of_reduced_quot`: if `B ⊆ F` is an `R`-subalgebra of a field `F`
   with `ϖ : R` nonzero in `F` such that `B[ϖ⁻¹]` contains every `B`-integral element of `F` and
   `B / ϖ B` is reduced (`ϖ ∣ b² → ϖ ∣ b`), then `B` is integrally closed in `F`.
2. `SubringGlueData R F`: glues affine schemes `{ Spec (A i) }_{i : J}` for a family of
   `R`-subalgebras `A i ≤ F` whose pairwise composita `A i ⊔ A j` are principal localizations of
   `A i`. Gives `glued : Scheme`, `str : glued ⟶ Spec R`, `IsSeparated str`, `QuasiCompact str`,
   `LocallyOfFiniteType str`, `Flat str`, and contravariant automorphisms `gluedAut`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Classical
open scoped TensorProduct

universe u

/-! ## Section 1: Eight-Line DVR Normality Lemma -/

/-- **DVR normality lemma**: if `B` is an `R`-subalgebra of a field `F` with `algebraMap R F ϖ ≠ 0`
such that every `B`-integral element `ξ ∈ F` lies in `B[ϖ⁻¹]` and `B / ϖ B` is reduced
(`ϖ ∣ b² → ϖ ∣ b`), then every `B`-integral element of `F` lies in `B`. -/
theorem mem_subalgebra_of_isIntegral_of_reduced_quot {R F : Type*} [CommRing R] [Field F]
    [Algebra R F] {ϖ : R} (hϖ : algebraMap R F ϖ ≠ 0)
    (B : Subalgebra R F)
    (hloc : ∀ ξ : F, IsIntegral B ξ → ∃ n : ℕ, (algebraMap R F ϖ) ^ n * ξ ∈ B)
    (hred : ∀ b : B, (∃ c : B, b ^ 2 = algebraMap R B ϖ * c) → ∃ d : B, b = algebraMap R B ϖ * d)
    {ξ : F} (hξ : IsIntegral B ξ) :
    ξ ∈ B := by
  let P : ℕ → Prop := fun n => (algebraMap R F ϖ) ^ n * ξ ∈ B
  obtain ⟨n₀, hn₀⟩ := hloc ξ hξ
  let n := Nat.find (⟨n₀, hn₀⟩ : ∃ m, P m)
  have hn : P n := Nat.find_spec (⟨n₀, hn₀⟩ : ∃ m, P m)
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · simpa [P, hn0] using hn
  · exfalso
    have hmin : ¬ P (n - 1) :=
      Nat.find_min (⟨n₀, hn₀⟩ : ∃ m, P m) (Nat.sub_lt hnpos Nat.one_pos)
    obtain ⟨q, hq_monic, hq_eval⟩ := hξ
    let d := q.natDegree
    have hd_pos : 0 < d := by
      by_contra h0; push Not at h0
      have hd0 : d = 0 := Nat.eq_zero_of_le_zero h0
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hd0
      rw [hq1, Polynomial.eval₂_one] at hq_eval; exact one_ne_zero hq_eval
    let a : B := ⟨(algebraMap R F ϖ) ^ n * ξ, hn⟩
    have had_dvd : ∃ c : B, a ^ d = algebraMap R B ϖ * c := by
      have hsum_eq : (a : F) ^ d =
          -(∑ i ∈ Finset.range d,
            (q.coeff i : F) * ((algebraMap R F ϖ) ^ (n * (d - i))) * (a : F) ^ i) := by
        have h1 : Polynomial.eval₂ (algebraMap B F) ξ q =
            ξ ^ d + ∑ i ∈ Finset.range d, (q.coeff i : F) * ξ ^ i := by
          rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
            show q.coeff d = 1 from hq_monic.leadingCoeff, map_one, one_mul, add_comm]
          rfl
        have h2 := congrArg (fun t => (algebraMap R F ϖ) ^ (n * d) * t) (h1.symm.trans hq_eval)
        rw [mul_zero, mul_add, Finset.mul_sum] at h2
        have hl : (algebraMap R F ϖ) ^ (n * d) * ξ ^ d = (a : F) ^ d := by
          dsimp only [a]; rw [mul_pow, ← pow_mul]
        have hr : ∀ i ∈ Finset.range d,
            (algebraMap R F ϖ) ^ (n * d) * ((q.coeff i : F) * ξ ^ i) =
            (q.coeff i : F) * (algebraMap R F ϖ) ^ (n * (d - i)) * (a : F) ^ i := fun i hi => by
          have hi_lt : i < d := Finset.mem_range.mp hi
          dsimp only [a]
          rw [mul_pow, ← pow_mul, show n * d = n * (d - i) + n * i by
            rw [← Nat.mul_add, Nat.sub_add_cancel hi_lt.le], pow_add]
          ring
        rw [hl, Finset.sum_congr rfl hr] at h2
        exact eq_neg_of_add_eq_zero_left h2
      let c : B := -(∑ i ∈ Finset.range d,
        q.coeff i * (algebraMap R B ϖ) ^ (n * (d - i) - 1) * a ^ i)
      refine ⟨c, Subtype.ext ?_⟩
      change (a : F) ^ d = algebraMap R F ϖ * (c : F)
      rw [hsum_eq]
      have hc_val : (c : F) = -(∑ i ∈ Finset.range d,
          (q.coeff i : F) * (algebraMap R F ϖ) ^ (n * (d - i) - 1) * (a : F) ^ i) := by
        dsimp only [c]; push_cast; rfl
      rw [hc_val, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < d := Finset.mem_range.mp hi
      have hpos_exp : 1 ≤ n * (d - i) := Nat.mul_pos hnpos (Nat.sub_pos_of_lt hi_lt)
      have hpow : algebraMap R F ϖ * (algebraMap R F ϖ) ^ (n * (d - i) - 1) =
          (algebraMap R F ϖ) ^ (n * (d - i)) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos_exp]
      rw [← hpow]; ring
    have ha_dvd : ∃ c : B, a = algebraMap R B ϖ * c := by
      have hpow2 : ∀ k : ℕ, (∃ c : B, a ^ (2 ^ k) = algebraMap R B ϖ * c) →
          ∃ c : B, a = algebraMap R B ϖ * c := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          intro h
          apply ih
          obtain ⟨c, hc⟩ := h
          rw [pow_succ, pow_mul] at hc
          exact hred (a ^ 2 ^ k) ⟨c, hc⟩
      obtain ⟨c, hc⟩ := had_dvd
      have hle : d ≤ 2 ^ d := Nat.le_of_lt Nat.lt_two_pow_self
      exact hpow2 d ⟨c * a ^ (2 ^ d - d), by
        calc a ^ (2 ^ d) = a ^ (d + (2 ^ d - d)) := by rw [Nat.add_sub_of_le hle]
          _ = a ^ d * a ^ (2 ^ d - d) := pow_add _ _ _
          _ = algebraMap R B ϖ * (c * a ^ (2 ^ d - d)) := by rw [hc]; ring⟩
    obtain ⟨c, hc⟩ := ha_dvd
    have hc_eq : (c : F) = (algebraMap R F ϖ) ^ (n - 1) * ξ := by
      have h1 : (algebraMap R F ϖ) ^ n * ξ = algebraMap R F ϖ * (c : F) :=
        congrArg (Subtype.val : B → F) hc
      rw [show n = (n - 1) + 1 by omega, pow_succ', mul_assoc] at h1
      exact (mul_left_cancel₀ hϖ h1).symm
    exact hmin (by dsimp only [P]; rw [← hc_eq]; exact c.2)

/-! ## Section 2: Ambient-Field Affine Gluing (`SubringGlueData`) -/

/-- Ambient-field gluing datum: a family `A : J → Subalgebra R F` of `R`-subalgebras of a
commutative ring `F` such that every pairwise compositum `A i ⊔ A j` is a principal localization
of `A i` at an element `loc i j : A i`. -/
structure SubringGlueData (R F : Type u) [CommRing R] [CommRing F] [Algebra R F] where
  J : Type u
  A : J → Subalgebra R F
  loc : (i : J) → J → A i
  isLoc : ∀ i j : J,
    let _ : Algebra (A i) (A i ⊔ A j : Subalgebra R F) := (Subalgebra.inclusion le_sup_left).toAlgebra
    IsLocalization.Away (loc i j) (A i ⊔ A j : Subalgebra R F)

namespace SubringGlueData

variable {R F : Type u} [CommRing R] [CommRing F] [Algebra R F] (D : SubringGlueData R F)

lemma isLoc_triple (i j k : D.J) :
    let _ : Algebra (D.A i) (D.A i ⊔ D.A j ⊔ D.A k : Subalgebra R F) :=
      (Subalgebra.inclusion (le_sup_left.trans le_sup_left)).toAlgebra
    IsLocalization.Away (D.loc i j * D.loc i k) (D.A i ⊔ D.A j ⊔ D.A k : Subalgebra R F) := by
  let Ai := D.A i
  let Aij : Subalgebra R F := D.A i ⊔ D.A j
  let Aik : Subalgebra R F := D.A i ⊔ D.A k
  let Aijk : Subalgebra R F := Aij ⊔ D.A k
  let _ : Algebra Ai Aij := (Subalgebra.inclusion le_sup_left).toAlgebra
  let _ : Algebra Ai Aik := (Subalgebra.inclusion le_sup_left).toAlgebra
  let _ : Algebra Ai Aijk := (Subalgebra.inclusion (le_sup_left.trans le_sup_left)).toAlgebra
  have hloc_ij : IsLocalization.Away (D.loc i j) Aij := D.isLoc i j
  have hloc_ik : IsLocalization.Away (D.loc i k) Aik := D.isLoc i k
  have hu1 : IsUnit (algebraMap Ai Aijk (D.loc i j)) :=
    (hloc_ij.toIsLocalizationMap.map_units ⟨D.loc i j, 1, pow_one _⟩).map
      (Subalgebra.inclusion (le_sup_left : Aij ≤ Aijk)).toRingHom
  have hu2 : IsUnit (algebraMap Ai Aijk (D.loc i k)) :=
    (hloc_ik.toIsLocalizationMap.map_units ⟨D.loc i k, 1, pow_one _⟩).map
      (Subalgebra.inclusion (sup_le (le_sup_left.trans le_sup_left) le_sup_right : Aik ≤ Aijk)).toRingHom
  let d : Ai := D.loc i j * D.loc i k
  let S : Subalgebra R F :=
    { carrier := { x : F | ∃ n : ℕ, (d : F) ^ n * x ∈ Ai }
      mul_mem' := by
        rintro x₁ x₂ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
        refine ⟨n₁ + n₂, ?_⟩
        rw [pow_add, show (d : F) ^ n₁ * (d : F) ^ n₂ * (x₁ * x₂) =
          ((d : F) ^ n₁ * x₁) * ((d : F) ^ n₂ * x₂) by ring]
        exact mul_mem h₁ h₂
      one_mem' := ⟨0, by rw [pow_zero, one_mul]; exact one_mem Ai⟩
      add_mem' := by
        rintro x₁ x₂ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
        refine ⟨n₁ + n₂, ?_⟩
        rw [mul_add, pow_add]
        refine add_mem ?_ ?_
        · rw [mul_comm ((d : F) ^ n₁), mul_assoc]; exact mul_mem (pow_mem d.2 n₂) h₁
        · rw [mul_assoc]; exact mul_mem (pow_mem d.2 n₁) h₂
      zero_mem' := ⟨0, by rw [mul_zero]; exact zero_mem Ai⟩
      algebraMap_mem' := fun r => ⟨0, by rw [pow_zero, one_mul]; exact Ai.algebraMap_mem r⟩ }
  have hS_ij : Aij ≤ S := by
    intro y hy
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := hloc_ij.toIsLocalizationMap.surj ⟨y, hy⟩
    refine ⟨n, ?_⟩
    have ha' : y * ((D.loc i j : Ai) : F) ^ n = (a : F) := by
      have h1 : y * ((algebraMap Ai Aij (D.loc i j ^ n) : Aij) : F) = ((algebraMap Ai Aij a : Aij) : F) :=
        congrArg Subtype.val ha
      change y * (((D.loc i j : Ai) ^ n : Ai) : F) = (a : F) at h1
      rwa [Subalgebra.coe_pow] at h1
    have heq : (d : F) ^ n * y = ((D.loc i k : Ai) : F) ^ n * (a : F) := by
      rw [← ha']; dsimp only [d]; rw [Subalgebra.coe_mul, mul_pow]; ring
    rw [heq]; exact mul_mem (pow_mem (D.loc i k).2 n) a.2
  have hS_ik : Aik ≤ S := by
    intro y hy
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := hloc_ik.toIsLocalizationMap.surj ⟨y, hy⟩
    refine ⟨n, ?_⟩
    have ha' : y * ((D.loc i k : Ai) : F) ^ n = (a : F) := by
      have h1 : y * ((algebraMap Ai Aik (D.loc i k ^ n) : Aik) : F) = ((algebraMap Ai Aik a : Aik) : F) :=
        congrArg Subtype.val ha
      change y * (((D.loc i k : Ai) ^ n : Ai) : F) = (a : F) at h1
      rwa [Subalgebra.coe_pow] at h1
    have heq : (d : F) ^ n * y = ((D.loc i j : Ai) : F) ^ n * (a : F) := by
      rw [← ha']; dsimp only [d]; rw [Subalgebra.coe_mul, mul_pow]; ring
    rw [heq]; exact mul_mem (pow_mem (D.loc i j).2 n) a.2
  have hS_ijk : Aijk ≤ S := sup_le hS_ij ((le_sup_right : D.A k ≤ Aik).trans hS_ik)
  refine (isLocalization_iff (Submonoid.powers d) Aijk).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow, map_mul]
    exact (hu1.mul hu2).pow n
  · intro z
    obtain ⟨n, hn⟩ := hS_ijk z.2
    refine ⟨(⟨_, hn⟩, ⟨d ^ n, n, rfl⟩), Subtype.ext ?_⟩
    change z.1 * ((d ^ n : Ai) : F) = (d : F) ^ n * z.1
    rw [Subalgebra.coe_pow, mul_comm]
  · intro x y hxy
    exact ⟨1, by
      change (1 : Ai) * x = (1 : Ai) * y
      rw [one_mul, one_mul]
      exact Subtype.ext (congrArg (Subtype.val : Aijk → F) hxy)⟩

/-- Canonical `A i`-algebra isomorphism `(A i ⊔ A j) ⊗_{A i} (A i ⊔ A k) ≃ₐ[A i] (A i ⊔ A j ⊔ A k)`. -/
def tripleTensorEquiv (i j k : D.J) :
    let _ : Algebra (D.A i) (D.A i ⊔ D.A j : Subalgebra R F) :=
      (Subalgebra.inclusion le_sup_left).toAlgebra
    let _ : Algebra (D.A i) (D.A i ⊔ D.A k : Subalgebra R F) :=
      (Subalgebra.inclusion le_sup_left).toAlgebra
    let _ : Algebra (D.A i) (D.A i ⊔ D.A j ⊔ D.A k : Subalgebra R F) :=
      (Subalgebra.inclusion (le_sup_left.trans le_sup_left)).toAlgebra
    (D.A i ⊔ D.A j : Subalgebra R F) ⊗[D.A i] (D.A i ⊔ D.A k : Subalgebra R F) ≃ₐ[D.A i]
      (D.A i ⊔ D.A j ⊔ D.A k : Subalgebra R F) := by
  let _ : Algebra (D.A i) (D.A i ⊔ D.A j : Subalgebra R F) :=
    (Subalgebra.inclusion le_sup_left).toAlgebra
  let _ : Algebra (D.A i) (D.A i ⊔ D.A k : Subalgebra R F) :=
    (Subalgebra.inclusion le_sup_left).toAlgebra
  let _ : Algebra (D.A i) (D.A i ⊔ D.A j ⊔ D.A k : Subalgebra R F) :=
    (Subalgebra.inclusion (le_sup_left.trans le_sup_left)).toAlgebra
  have _ : IsLocalization.Away (D.loc i j) (D.A i ⊔ D.A j : Subalgebra R F) := D.isLoc i j
  have _ : IsLocalization.Away (D.loc i k) (D.A i ⊔ D.A k : Subalgebra R F) := D.isLoc i k
  have _ : IsLocalization.Away (D.loc i j * D.loc i k) (D.A i ⊔ D.A j ⊔ D.A k : Subalgebra R F) :=
    D.isLoc_triple i j k
  let ι₁ : (D.A i ⊔ D.A j : Subalgebra R F) →ₐ[D.A i] (D.A i ⊔ D.A j ⊔ D.A k : Subalgebra R F) :=
    { (Subalgebra.inclusion (le_sup_left : D.A i ⊔ D.A j ≤ D.A i ⊔ D.A j ⊔ D.A k)).toRingHom with
      commutes' := fun _ => Subtype.ext rfl }
  let ι₂ : (D.A i ⊔ D.A k : Subalgebra R F) →ₐ[D.A i] (D.A i ⊔ D.A j ⊔ D.A k : Subalgebra R F) :=
    { (Subalgebra.inclusion (sup_le (le_sup_left.trans le_sup_left) le_sup_right :
        D.A i ⊔ D.A k ≤ D.A i ⊔ D.A j ⊔ D.A k)).toRingHom with
      commutes' := fun _ => Subtype.ext rfl }
  let fwd : (D.A i ⊔ D.A j : Subalgebra R F) ⊗[D.A i] (D.A i ⊔ D.A k : Subalgebra R F) →ₐ[D.A i]
      (D.A i ⊔ D.A j ⊔ D.A k : Subalgebra R F) :=
    Algebra.TensorProduct.lift ι₁ ι₂ (fun _ _ => Commute.all _ _)
  let T := (D.A i ⊔ D.A j : Subalgebra R F) ⊗[D.A i] (D.A i ⊔ D.A k : Subalgebra R F)
  have hu_ij : IsUnit (algebraMap (D.A i) T (D.loc i j)) := by
    have h : IsUnit (algebraMap (D.A i) (D.A i ⊔ D.A j : Subalgebra R F) (D.loc i j)) :=
      (D.isLoc i j).toIsLocalizationMap.map_units ⟨D.loc i j, 1, pow_one _⟩
    have hmap := h.map (Algebra.TensorProduct.includeLeft (R := D.A i) (S := D.A i)
      (A := (D.A i ⊔ D.A j : Subalgebra R F)) (B := (D.A i ⊔ D.A k : Subalgebra R F))).toRingHom
    have heq : (Algebra.TensorProduct.includeLeft (R := D.A i) (S := D.A i)
        (A := (D.A i ⊔ D.A j : Subalgebra R F)) (B := (D.A i ⊔ D.A k : Subalgebra R F))).toRingHom
        (algebraMap (D.A i) (D.A i ⊔ D.A j : Subalgebra R F) (D.loc i j)) =
        algebraMap (D.A i) T (D.loc i j) := by
      change algebraMap (D.A i) (D.A i ⊔ D.A j : Subalgebra R F) (D.loc i j) ⊗ₜ[D.A i] 1 = _
      exact (Algebra.TensorProduct.algebraMap_apply (D.loc i j)).symm
    rwa [heq] at hmap
  have hu_ik : IsUnit (algebraMap (D.A i) T (D.loc i k)) := by
    have h : IsUnit (algebraMap (D.A i) (D.A i ⊔ D.A k : Subalgebra R F) (D.loc i k)) :=
      (D.isLoc i k).toIsLocalizationMap.map_units ⟨D.loc i k, 1, pow_one _⟩
    have hmap := h.map (Algebra.TensorProduct.includeRight (R := D.A i)
      (A := (D.A i ⊔ D.A j : Subalgebra R F)) (B := (D.A i ⊔ D.A k : Subalgebra R F))).toRingHom
    have heq : (Algebra.TensorProduct.includeRight (R := D.A i)
        (A := (D.A i ⊔ D.A j : Subalgebra R F)) (B := (D.A i ⊔ D.A k : Subalgebra R F))).toRingHom
        (algebraMap (D.A i) (D.A i ⊔ D.A k : Subalgebra R F) (D.loc i k)) =
        algebraMap (D.A i) T (D.loc i k) := by
      calc (1 : (D.A i ⊔ D.A j : Subalgebra R F)) ⊗ₜ[D.A i]
            algebraMap (D.A i) (D.A i ⊔ D.A k : Subalgebra R F) (D.loc i k)
          = 1 ⊗ₜ[D.A i] (D.loc i k • (1 : (D.A i ⊔ D.A k : Subalgebra R F))) := by
              rw [Algebra.algebraMap_eq_smul_one]
        _ = (D.loc i k • (1 : (D.A i ⊔ D.A j : Subalgebra R F))) ⊗ₜ[D.A i] 1 :=
              (TensorProduct.smul_tmul (D.loc i k) (1 : (D.A i ⊔ D.A j : Subalgebra R F))
                (1 : (D.A i ⊔ D.A k : Subalgebra R F))).symm
        _ = algebraMap (D.A i) (D.A i ⊔ D.A j : Subalgebra R F) (D.loc i k) ⊗ₜ[D.A i] 1 := by
              rw [← Algebra.algebraMap_eq_smul_one]
        _ = algebraMap (D.A i) T (D.loc i k) :=
              (Algebra.TensorProduct.algebraMap_apply (D.loc i k)).symm
    rwa [heq] at hmap
  let bwdHom : (D.A i ⊔ D.A j ⊔ D.A k : Subalgebra R F) →+* T :=
    IsLocalization.Away.lift (D.loc i j * D.loc i k) (g := algebraMap (D.A i) T)
      (by rw [map_mul]; exact hu_ij.mul hu_ik)
  let bwd : (D.A i ⊔ D.A j ⊔ D.A k : Subalgebra R F) →ₐ[D.A i] T :=
    { toRingHom := bwdHom,
      commutes' := fun r => IsLocalization.Away.lift_eq (D.loc i j * D.loc i k) _ r }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (D.loc i j * D.loc i k))
    ext r; simp [fwd, bwd, bwdHom]
  · apply Algebra.TensorProduct.ext
    · apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (D.loc i j))
      ext r
      change bwd (fwd (algebraMap (D.A i) (D.A i ⊔ D.A j : Subalgebra R F) r ⊗ₜ 1)) =
        algebraMap (D.A i) (D.A i ⊔ D.A j : Subalgebra R F) r ⊗ₜ 1
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, ι₁.commutes r, bwd.commutes r,
        Algebra.TensorProduct.algebraMap_apply]
    · apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (D.loc i k))
      ext r
      change bwd (fwd (1 ⊗ₜ algebraMap (D.A i) (D.A i ⊔ D.A k : Subalgebra R F) r)) =
        1 ⊗ₜ algebraMap (D.A i) (D.A i ⊔ D.A k : Subalgebra R F) r
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, ι₂.commutes r, bwd.commutes r,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]

/-- The pullback `Spec(A i ⊔ A j) ×_{Spec(A i)} Spec(A i ⊔ A k) ≅ Spec(A i ⊔ A j ⊔ A k)`. -/
def triplePullbackIso (i j k : D.J) :
    pullback (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : D.A i ≤ D.A i ⊔ D.A j)).toRingHom))
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : D.A i ≤ D.A i ⊔ D.A k)).toRingHom)) ≅
    Spec (.of (D.A i ⊔ D.A j ⊔ D.A k : Subalgebra R F)) :=
  let _ : Algebra (D.A i) (D.A i ⊔ D.A j : Subalgebra R F) :=
    (Subalgebra.inclusion le_sup_left).toAlgebra
  let _ : Algebra (D.A i) (D.A i ⊔ D.A k : Subalgebra R F) :=
    (Subalgebra.inclusion le_sup_left).toAlgebra
  let _ : Algebra (D.A i) (D.A i ⊔ D.A j ⊔ D.A k : Subalgebra R F) :=
    (Subalgebra.inclusion (le_sup_left.trans le_sup_left)).toAlgebra
  pullbackSpecIso (D.A i) (D.A i ⊔ D.A j : Subalgebra R F) (D.A i ⊔ D.A k : Subalgebra R F) ≪≫
    Scheme.Spec.mapIso (D.tripleTensorEquiv i j k).toRingEquiv.symm.toCommRingCatIso.op

@[reassoc]
lemma triplePullbackIso_inv_fst (i j k : D.J) :
    (D.triplePullbackIso i j k).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_left : D.A i ⊔ D.A j ≤ D.A i ⊔ D.A j ⊔ D.A k)).toRingHom) := by
  let _ : Algebra (D.A i) (D.A i ⊔ D.A j : Subalgebra R F) :=
    (Subalgebra.inclusion le_sup_left).toAlgebra
  let _ : Algebra (D.A i) (D.A i ⊔ D.A k : Subalgebra R F) :=
    (Subalgebra.inclusion le_sup_left).toAlgebra
  let _ : Algebra (D.A i) (D.A i ⊔ D.A j ⊔ D.A k : Subalgebra R F) :=
    (Subalgebra.inclusion (le_sup_left.trans le_sup_left)).toAlgebra
  dsimp only [triplePullbackIso]
  rw [Iso.trans_inv, Category.assoc, pullbackSpecIso_inv_fst]
  change Spec.map (CommRingCat.ofHom (D.tripleTensorEquiv i j k).toRingHom) ≫
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) = _
  rw [← Spec.map_comp]
  refine congrArg Spec.map ?_
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x => Subtype.ext (by
    change ((D.tripleTensorEquiv i j k).toAlgHom (x ⊗ₜ[D.A i] 1) : F) = x.1
    dsimp only [tripleTensorEquiv]
    rw [AlgEquiv.toAlgHom_ofAlgHom, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl)

@[reassoc]
lemma triplePullbackIso_inv_snd (i j k : D.J) :
    (D.triplePullbackIso i j k).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (sup_le (le_sup_left.trans le_sup_left) le_sup_right :
          D.A i ⊔ D.A k ≤ D.A i ⊔ D.A j ⊔ D.A k)).toRingHom) := by
  let _ : Algebra (D.A i) (D.A i ⊔ D.A j : Subalgebra R F) :=
    (Subalgebra.inclusion le_sup_left).toAlgebra
  let _ : Algebra (D.A i) (D.A i ⊔ D.A k : Subalgebra R F) :=
    (Subalgebra.inclusion le_sup_left).toAlgebra
  let _ : Algebra (D.A i) (D.A i ⊔ D.A j ⊔ D.A k : Subalgebra R F) :=
    (Subalgebra.inclusion (le_sup_left.trans le_sup_left)).toAlgebra
  dsimp only [triplePullbackIso]
  rw [Iso.trans_inv, Category.assoc, pullbackSpecIso_inv_snd]
  change Spec.map (CommRingCat.ofHom (D.tripleTensorEquiv i j k).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := D.A i)
      (A := (D.A i ⊔ D.A j : Subalgebra R F)) (B := (D.A i ⊔ D.A k : Subalgebra R F))).toRingHom) = _
  rw [← Spec.map_comp]
  refine congrArg Spec.map ?_
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x => Subtype.ext (by
    change ((D.tripleTensorEquiv i j k).toAlgHom (1 ⊗ₜ[D.A i] x) : F) = x.1
    dsimp only [tripleTensorEquiv]
    rw [AlgEquiv.toAlgHom_ofAlgHom, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl)

lemma subalgebra_sup_rot (A B C : Subalgebra R F) : B ⊔ C ⊔ A = A ⊔ B ⊔ C := by
  rw [sup_comm (B ⊔ C) A, ← sup_assoc]

lemma spec_map_comp_three_eq_id {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f₁ : B →+* A) (f₂ : C →+* B) (f₃ : A →+* C)
    (h : (f₁.comp f₂).comp f₃ = RingHom.id A) :
    Spec.map (CommRingCat.ofHom f₁) ≫ Spec.map (CommRingCat.ofHom f₂) ≫
      Spec.map (CommRingCat.ofHom f₃) = 𝟙 (Spec (.of A)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    ← RingHom.comp_assoc, h, CommRingCat.ofHom_id, Spec.map_id]

lemma subalgebra_inclusion_comp_three (A B C : Subalgebra R F)
    (h₁ : B ≤ A) (h₂ : C ≤ B) (h₃ : A ≤ C) :
    ((Subalgebra.inclusion h₁).toRingHom.comp (Subalgebra.inclusion h₂).toRingHom).comp
      (Subalgebra.inclusion h₃).toRingHom = RingHom.id A :=
  RingHom.ext fun _ => Subtype.ext rfl

def tripleRot (i j k : D.J) :
    Spec (.of (D.A i ⊔ D.A j ⊔ D.A k : Subalgebra R F)) ⟶
      Spec (.of (D.A j ⊔ D.A k ⊔ D.A i : Subalgebra R F)) :=
  Spec.map (CommRingCat.ofHom
    (Subalgebra.inclusion (le_of_eq (subalgebra_sup_rot (D.A i) (D.A j) (D.A k)))).toRingHom)

theorem tripleRot_cocycle (i j k : D.J) :
    D.tripleRot i j k ≫ D.tripleRot j k i ≫ D.tripleRot k i j = 𝟙 _ :=
  spec_map_comp_three_eq_id _ _ _ (subalgebra_inclusion_comp_three _ _ _ _ _ _)

lemma cocycle_of_iso {C : Type*} [Category C] {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) (e₃ : X₃ ≅ Y₃)
    (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃) (g₃ : Y₃ ⟶ Y₁)
    (hg : g₁ ≫ g₂ ≫ g₃ = 𝟙 Y₁) :
    (e₁.hom ≫ g₁ ≫ e₂.inv) ≫ (e₂.hom ≫ g₂ ≫ e₃.inv) ≫ (e₃.hom ≫ g₃ ≫ e₁.inv) = 𝟙 X₁ := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc g₂, ← Category.assoc g₁, hg, Category.id_comp, Iso.hom_inv_id]

/-- The `Scheme.GlueData` obtained by gluing `{ Spec (A i) }_{i : J}` along `Spec (A i ⊔ A j)`. -/
def toSchemeGlueData : Scheme.GlueData.{u} where
  J := D.J
  U i := Spec (.of (D.A i))
  V p := Spec (.of (D.A p.1 ⊔ D.A p.2 : Subalgebra R F))
  f i j := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : D.A i ≤ D.A i ⊔ D.A j)).toRingHom)
  f_mono i j := by
    let _ : Algebra (D.A i) (D.A i ⊔ D.A j : Subalgebra R F) :=
      (Subalgebra.inclusion le_sup_left).toAlgebra
    have _ : IsLocalization.Away (D.loc i j) (D.A i ⊔ D.A j : Subalgebra R F) := D.isLoc i j
    have _ : IsOpenImmersion
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : D.A i ≤ D.A i ⊔ D.A j)).toRingHom)) :=
      IsOpenImmersion.of_isLocalization (D.loc i j)
    infer_instance
  f_open i j := by
    let _ : Algebra (D.A i) (D.A i ⊔ D.A j : Subalgebra R F) :=
      (Subalgebra.inclusion le_sup_left).toAlgebra
    have _ : IsLocalization.Away (D.loc i j) (D.A i ⊔ D.A j : Subalgebra R F) := D.isLoc i j
    exact IsOpenImmersion.of_isLocalization (D.loc i j)
  f_id i := by
    let e := (Subalgebra.equivOfEq (D.A i) (D.A i ⊔ D.A i)
      (sup_idem (a := D.A i)).symm).toRingEquiv.toCommRingCatIso
    have heq : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : D.A i ≤ D.A i ⊔ D.A i)).toRingHom) =
        (Scheme.Spec.mapIso e.op).hom := by
      refine congrArg Spec.map ?_
      apply CommRingCat.hom_ext
      exact RingHom.ext fun x => Subtype.ext rfl
    rw [heq]
    infer_instance
  t i j := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_of_eq (sup_comm (D.A j) (D.A i)))).toRingHom)
  t_id i := by
    have hid : CommRingCat.ofHom (Subalgebra.inclusion (le_of_eq (sup_comm (D.A i) (D.A i)))).toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext; exact RingHom.ext fun x => Subtype.ext rfl
    rw [hid, Spec.map_id]
  t' i j k :=
    (D.triplePullbackIso i j k).hom ≫ D.tripleRot i j k ≫ (D.triplePullbackIso j k i).inv
  t_fac i j k := by
    rw [← cancel_epi (D.triplePullbackIso i j k).inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    dsimp only [tripleRot]
    rw [D.triplePullbackIso_inv_snd, ← Spec.map_comp,
      D.triplePullbackIso_inv_fst_assoc, ← Spec.map_comp]
    refine congrArg Spec.map ?_
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => Subtype.ext rfl
  cocycle i j k :=
    cocycle_of_iso (D.triplePullbackIso i j k) (D.triplePullbackIso j k i)
      (D.triplePullbackIso k i j) (D.tripleRot i j k) (D.tripleRot j k i) (D.tripleRot k i j)
      (D.tripleRot_cocycle i j k)

/-- The glued `R`-scheme `D.glued`. -/
abbrev glued : Scheme.{u} := D.toSchemeGlueData.glued

/-- Open immersion `Spec (A i) ⟶ D.glued`. -/
abbrev ι (i : D.J) : Spec (.of (D.A i)) ⟶ D.glued := D.toSchemeGlueData.ι i

/-- Structure morphism `D.glued ⟶ Spec R`. -/
def str : D.glued ⟶ Spec (.of R) :=
  Multicoequalizer.desc D.toSchemeGlueData.diagram _
    (fun i => Spec.map (CommRingCat.ofHom (algebraMap R (D.A i))))
    (by
      rintro ⟨i, j⟩
      change D.toSchemeGlueData.f i j ≫ Spec.map (CommRingCat.ofHom (algebraMap R (D.A i))) =
        (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (D.A j)))
      dsimp only [toSchemeGlueData]
      rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map ?_
      apply CommRingCat.hom_ext
      exact RingHom.ext fun r => Subtype.ext rfl)

@[reassoc (attr := simp)]
lemma ι_str (i : D.J) :
    D.ι i ≫ D.str = Spec.map (CommRingCat.ofHom (algebraMap R (D.A i))) :=
  Multicoequalizer.π_desc D.toSchemeGlueData.diagram _ _ _ i

/-- Two morphisms out of `D.glued` agree if they agree on all affine charts `D.ι i`. -/
lemma glued_hom_ext {Y : Scheme.{u}} {f g : D.glued ⟶ Y}
    (h : ∀ i : D.J, D.ι i ≫ f = D.ι i ≫ g) : f = g :=
  Multicoequalizer.hom_ext D.toSchemeGlueData.diagram f g h

set_option backward.isDefEq.respectTransparency false in
/-- Every scheme glued from subalgebras of a common ring is **separated** over `Spec R`. -/
instance isSeparated_str : IsSeparated D.str := by
  let 𝒰 := D.toSchemeGlueData.openCover
  refine ⟨IsZariskiLocalAtTarget.of_openCover (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 D.str D.str) ?_⟩
  rintro ⟨i, j⟩
  dsimp [Scheme, Scheme.Cover.pullbackHom]
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    (f := (pullbackDiagonalMapIdIso ..).inv) _).mp ?_
  let e₁ : pullback (𝒰.f i ≫ D.str) (𝒰.f j ≫ D.str) ≅
      Spec (.of (D.A i ⊗[R] D.A j)) :=
    pullback.congrHom (D.ι_str i) (D.ι_str j) ≪≫ pullbackSpecIso R (D.A i) (D.A j)
  let e₂ : pullback (𝒰.f i) (𝒰.f j) ≅ Spec (.of (D.A i ⊔ D.A j : Subalgebra R F)) :=
    (D.toSchemeGlueData.vPullbackConeIsLimit i j).conePointUniqueUpToIso (limit.isLimit _) |>.symm
  rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₁.hom,
    ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₂.inv]
  let mulHom : D.A i ⊗[R] D.A j →ₐ[R] (D.A i ⊔ D.A j : Subalgebra R F) :=
    Algebra.TensorProduct.lift
      (Subalgebra.inclusion (le_sup_left : D.A i ≤ D.A i ⊔ D.A j))
      (Subalgebra.inclusion (le_sup_right : D.A j ≤ D.A i ⊔ D.A j))
      (fun _ _ => Commute.all _ _)
  have hsurj : Function.Surjective mulHom.toRingHom := by
    intro z
    suffices h : ∀ x : F, x ∈ (D.A i ⊔ D.A j : Subalgebra R F) →
        ∃ t : D.A i ⊗[R] D.A j, (mulHom t : F) = x by
      obtain ⟨t, ht⟩ := h z.1 z.2; exact ⟨t, Subtype.ext ht⟩
    intro x hx
    have hx' : x ∈ Algebra.adjoin R (((D.A i : Set F) ∪ (D.A j : Set F))) := by
      have hle : D.A i ⊔ D.A j ≤ Algebra.adjoin R ((D.A i : Set F) ∪ (D.A j : Set F)) :=
        sup_le (fun _ ha => Algebra.subset_adjoin (Or.inl ha))
          (fun _ hb => Algebra.subset_adjoin (Or.inr hb))
      exact hle hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx'
    · rintro y (hy | hy)
      · exact ⟨⟨y, hy⟩ ⊗ₜ[R] 1, by simp [mulHom]⟩
      · exact ⟨1 ⊗ₜ[R] ⟨y, hy⟩, by simp [mulHom]⟩
    · intro r; exact ⟨algebraMap R (D.A i) r ⊗ₜ[R] 1, by simp [mulHom]⟩
    · rintro x₁ x₂ _ _ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
      exact ⟨t₁ + t₂, by rw [map_add, Subalgebra.coe_add, h₁, h₂]⟩
    · rintro x₁ x₂ _ _ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
      exact ⟨t₁ * t₂, by rw [map_mul, Subalgebra.coe_mul, h₁, h₂]⟩
  convert IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom mulHom.toRingHom) hsurj using 1
  rw [← cancel_mono (pullbackSpecIso R (D.A i) (D.A j)).inv]
  apply pullback.hom_ext
  · simp only [Iso.trans_hom, pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      limit.lift_π, PullbackCone.mk_π_app, e₁, e₂, pullbackSpecIso_inv_fst, ← Spec.map_comp]
    erw [pullbackDiagonalMapIdIso_inv_snd_fst]
    have hpi : ((D.toSchemeGlueData.vPullbackConeIsLimit i j).conePointUniqueUpToIso
        (limit.isLimit _)).hom ≫ pullback.fst (𝒰.f i) (𝒰.f j) =
        D.toSchemeGlueData.f i j :=
      IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left
    erw [hpi]
    dsimp only [toSchemeGlueData]
    refine congrArg Spec.map ?_
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => Subtype.ext (by
      change x.1 = (mulHom (x ⊗ₜ[R] 1) : F); simp [mulHom])
  · simp only [Iso.trans_hom, pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      limit.lift_π, PullbackCone.mk_π_app, e₁, e₂, pullbackSpecIso_inv_snd, ← Spec.map_comp]
    erw [pullbackDiagonalMapIdIso_inv_snd_snd]
    have hpi : ((D.toSchemeGlueData.vPullbackConeIsLimit i j).conePointUniqueUpToIso
        (limit.isLimit _)).hom ≫ pullback.snd (𝒰.f i) (𝒰.f j) =
        D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i :=
      IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.right
    erw [hpi]
    dsimp only [toSchemeGlueData]
    rw [← Spec.map_comp]
    refine congrArg Spec.map ?_
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => Subtype.ext (by
      change x.1 = (mulHom (1 ⊗ₜ[R] x) : F); simp [mulHom])

/-- If `J` is finite, `D.str : D.glued ⟶ Spec R` is quasi-compact. -/
lemma quasiCompact_str [Finite D.J] : QuasiCompact D.str := by
  have _ : CompactSpace D.glued := by
    let 𝒰 := D.toSchemeGlueData.openCover
    have hcov : (Set.univ : Set D.glued) = ⋃ i : D.J, Set.range (𝒰.f i).base := by
      ext x; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
      exact D.toSchemeGlueData.ι_jointly_surjective x
    rw [← isCompact_univ_iff, hcov]
    refine isCompact_iUnion fun i => ?_
    have _ : CompactSpace (𝒰.X i) := inferInstanceAs (CompactSpace (Spec (.of (D.A i))))
    exact isCompact_range (𝒰.f i).continuous
  exact quasiCompact_of_compactSpace D.str

/-- If each `A i` is of finite type over `R`, then `D.str` is locally of finite type. -/
lemma locallyOfFiniteType_str (hft : ∀ i : D.J, Algebra.FiniteType R (D.A i)) :
    LocallyOfFiniteType D.str := by
  have _ : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{u})
  refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType.{u})
    D.toSchemeGlueData.openCover fun i => ?_
  change LocallyOfFiniteType (D.ι i ≫ D.str)
  rw [D.ι_str i]
  have _ : Algebra.FiniteType R (D.A i) := hft i
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{u})).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)

/-- If `R` is a Dedekind domain and `F` is a domain with `algebraMap R F` injective, `D.str` is flat. -/
lemma flat_str [IsDedekindDomain R] [IsDomain F] (hinj : Function.Injective (algebraMap R F)) :
    Flat D.str := by
  have _ : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{u}) (Q := RingHom.Flat)
  refine IsZariskiLocalAtSource.of_openCover (P := @Flat.{u})
    D.toSchemeGlueData.openCover fun i => ?_
  change Flat (D.ι i ≫ D.str)
  rw [D.ι_str i]
  have _ : Module.IsTorsionFree R (D.A i) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun r x hrx => ?_
    have h1 : algebraMap R F r * (x : F) = 0 := by
      simpa [Algebra.smul_def] using congrArg (Subtype.val : D.A i → F) hrx
    rcases mul_eq_zero.mp h1 with hr | hx
    · exact Or.inl (hinj (hr.trans (map_zero _).symm))
    · exact Or.inr (Subtype.ext hx)
  have _ : Module.Flat R (D.A i) := inferInstance
  exact (HasRingHomProperty.Spec_iff (P := @Flat.{u})).mpr
    (RingHom.flat_algebraMap_iff.mpr inferInstance)

lemma toSubring_sup_le (A B : Subalgebra R F) :
    (A ⊔ B : Subalgebra R F).toSubring ≤ A.toSubring ⊔ B.toSubring := by
  let U : Subring F := A.toSubring ⊔ B.toSubring
  let S : Subalgebra R F :=
    { carrier := (U : Set F)
      mul_mem' := U.mul_mem'
      one_mem' := U.one_mem'
      add_mem' := U.add_mem'
      zero_mem' := U.zero_mem'
      algebraMap_mem' := fun r =>
        (le_sup_left : A.toSubring ≤ U) (A.algebraMap_mem r) }
  have hle : (A ⊔ B : Subalgebra R F) ≤ S :=
    sup_le
      (fun _ hx => (le_sup_left : A.toSubring ≤ U) hx)
      (fun _ hx => (le_sup_right : B.toSubring ≤ U) hx)
  exact fun _ hx => hle hx

/-- Endomorphism of `D.glued` induced by a ring automorphism `τ : F ≃+* F` satisfying
`τ(A (π i)) = A i` for a permutation `π : D.J ≃ D.J`.
On schemes, `gluedAutHom τ π` sends chart `i` to chart `π i` via `Spec.map (τ : A (π i) → A i)`
(contravariant in `τ`). -/
def gluedAutHom (τ : F ≃+* F) (π : D.J ≃ D.J)
    (hτ : ∀ i : D.J, ∀ x : F, x ∈ D.A (π i) ↔ τ x ∈ D.A i) :
    D.glued ⟶ D.glued :=
  Multicoequalizer.desc D.toSchemeGlueData.diagram _
    (fun i =>
      Spec.map (CommRingCat.ofHom
        ({ toFun := fun x => ⟨τ x.1, (hτ i x.1).mp x.2⟩
           map_one' := Subtype.ext (map_one τ)
           map_mul' := fun _ _ => Subtype.ext (map_mul τ _ _)
           map_zero' := Subtype.ext (map_zero τ)
           map_add' := fun _ _ => Subtype.ext (map_add τ _ _) } : D.A (π i) →+* D.A i)) ≫
      D.ι (π i))
    (by
      rintro ⟨i, j⟩
      let φ_hom : ∀ k : D.J, D.A (π k) →+* D.A k := fun k =>
        { toFun := fun x => ⟨τ x.1, (hτ k x.1).mp x.2⟩
          map_one' := Subtype.ext (map_one τ)
          map_mul' := fun _ _ => Subtype.ext (map_mul τ _ _)
          map_zero' := Subtype.ext (map_zero τ)
          map_add' := fun _ _ => Subtype.ext (map_add τ _ _) }
      have hτ_sup : ∀ x : F, x ∈ (D.A (π i) ⊔ D.A (π j) : Subalgebra R F) →
          τ x ∈ (D.A i ⊔ D.A j : Subalgebra R F) := fun x hx => by
        have hle : (D.A (π i)).toSubring ⊔ (D.A (π j)).toSubring ≤
            (D.A i ⊔ D.A j : Subalgebra R F).toSubring.comap τ.toRingHom :=
          sup_le
            (fun _ ha => (le_sup_left : D.A i ≤ D.A i ⊔ D.A j) ((hτ i _).mp ha))
            (fun _ hb => (le_sup_right : D.A j ≤ D.A i ⊔ D.A j) ((hτ j _).mp hb))
        exact hle (toSubring_sup_le (D.A (π i)) (D.A (π j)) hx)
      let φ_sup : (D.A (π i) ⊔ D.A (π j) : Subalgebra R F) →+*
          (D.A i ⊔ D.A j : Subalgebra R F) :=
        { toFun := fun x => ⟨τ x.1, hτ_sup x.1 x.2⟩
          map_one' := Subtype.ext (map_one τ)
          map_mul' := fun _ _ => Subtype.ext (map_mul τ _ _)
          map_zero' := Subtype.ext (map_zero τ)
          map_add' := fun _ _ => Subtype.ext (map_add τ _ _) }
      let φi : D.toSchemeGlueData.U i ⟶ D.toSchemeGlueData.U (π i) :=
        Spec.map (CommRingCat.ofHom (φ_hom i))
      let φj : D.toSchemeGlueData.U j ⟶ D.toSchemeGlueData.U (π j) :=
        Spec.map (CommRingCat.ofHom (φ_hom j))
      let φs : D.toSchemeGlueData.V (i, j) ⟶ D.toSchemeGlueData.V (π i, π j) :=
        Spec.map (CommRingCat.ofHom φ_sup)
      change D.toSchemeGlueData.f i j ≫ φi ≫ D.toSchemeGlueData.ι (π i) =
        (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) ≫ φj ≫ D.toSchemeGlueData.ι (π j)
      have hL : D.toSchemeGlueData.f i j ≫ φi = φs ≫ D.toSchemeGlueData.f (π i) (π j) := by
        dsimp only [φi, φs, toSchemeGlueData]; rw [← Spec.map_comp, ← Spec.map_comp]
        refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
        exact RingHom.ext fun _ => Subtype.ext rfl
      have hR : (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) ≫ φj =
          φs ≫ D.toSchemeGlueData.t (π i) (π j) ≫ D.toSchemeGlueData.f (π j) (π i) := by
        dsimp only [φj, φs, toSchemeGlueData]
        rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
        refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
        exact RingHom.ext fun _ => Subtype.ext rfl
      let fij := D.toSchemeGlueData.f i j
      let tij := D.toSchemeGlueData.t i j
      let fji := D.toSchemeGlueData.f j i
      let f' := D.toSchemeGlueData.f (π i) (π j)
      let t' := D.toSchemeGlueData.t (π i) (π j)
      let f'ji := D.toSchemeGlueData.f (π j) (π i)
      let ιi := D.toSchemeGlueData.ι (π i)
      let ιj := D.toSchemeGlueData.ι (π j)
      exact
        (Category.assoc fij φi ιi).symm.trans <|
        (congrArg (· ≫ ιi) hL).trans <|
        (Category.assoc φs f' ιi).trans <|
        (congrArg (φs ≫ ·) (D.toSchemeGlueData.glue_condition (π i) (π j)).symm).trans <|
        (((Category.assoc φs (t' ≫ f'ji) ιj).trans
          (congrArg (φs ≫ ·) (Category.assoc t' f'ji ιj))).symm).trans <|
        (congrArg (· ≫ ιj) hR.symm).trans <|
        Category.assoc (tij ≫ fji) φj ιj)

lemma ι_gluedAutHom (τ : F ≃+* F) (π : D.J ≃ D.J)
    (hτ : ∀ i : D.J, ∀ x : F, x ∈ D.A (π i) ↔ τ x ∈ D.A i) (i : D.J) :
    D.ι i ≫ D.gluedAutHom τ π hτ =
      Spec.map (CommRingCat.ofHom
        ({ toFun := fun x => ⟨τ x.1, (hτ i x.1).mp x.2⟩
           map_one' := Subtype.ext (map_one τ)
           map_mul' := fun _ _ => Subtype.ext (map_mul τ _ _)
           map_zero' := Subtype.ext (map_zero τ)
           map_add' := fun _ _ => Subtype.ext (map_add τ _ _) } : D.A (π i) →+* D.A i)) ≫
      D.ι (π i) := by
  dsimp only [gluedAutHom]
  exact Multicoequalizer.π_desc D.toSchemeGlueData.diagram _ _ _ i

/-- Automorphism of `D.glued` induced by a ring automorphism `τ : F ≃+* F` satisfying
`τ(A (π i)) = A i` for a permutation `π : D.J ≃ D.J`.
On schemes, `gluedAut τ π` sends chart `i` to chart `π i` via `Spec.map (τ : A (π i) → A i)`
(contravariant in `τ`). -/
def gluedAut (τ : F ≃+* F) (π : D.J ≃ D.J)
    (hτ : ∀ i : D.J, ∀ x : F, x ∈ D.A (π i) ↔ τ x ∈ D.A i) :
    D.glued ≅ D.glued :=
  { hom := D.gluedAutHom τ π hτ
    inv := D.gluedAutHom τ.symm π.symm (fun i x => by
      have h := hτ (π.symm i) (τ.symm x)
      rw [π.apply_symm_apply, τ.apply_symm_apply] at h
      exact h.symm)
    hom_inv_id := by
      refine D.glued_hom_ext fun i => ?_
      rw [Category.comp_id, ← Category.assoc, D.ι_gluedAutHom, Category.assoc,
        D.ι_gluedAutHom, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hspec_ι : ∀ {a b : D.J} (h : a = b) (φ : D.A b →+* D.A a),
          (∀ x : D.A b, (φ x : F) = x.1) → Spec.map (CommRingCat.ofHom φ) ≫ D.ι b = D.ι a := by
        intro a b h φ hφ; subst h
        have : φ = RingHom.id _ := RingHom.ext fun x => Subtype.ext (hφ x)
        rw [this, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
      exact hspec_ι (π.symm_apply_apply i).symm _ (fun x => τ.apply_symm_apply x.1)
    inv_hom_id := by
      refine D.glued_hom_ext fun i => ?_
      rw [Category.comp_id, ← Category.assoc, D.ι_gluedAutHom, Category.assoc,
        D.ι_gluedAutHom, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hspec_ι : ∀ {a b : D.J} (h : a = b) (φ : D.A b →+* D.A a),
          (∀ x : D.A b, (φ x : F) = x.1) → Spec.map (CommRingCat.ofHom φ) ≫ D.ι b = D.ι a := by
        intro a b h φ hφ; subst h
        have : φ = RingHom.id _ := RingHom.ext fun x => Subtype.ext (hφ x)
        rw [this, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
      exact hspec_ι (π.apply_symm_apply i).symm _ (fun x => τ.symm_apply_apply x.1) }

lemma ι_gluedAut_hom (τ : F ≃+* F) (π : D.J ≃ D.J)
    (hτ : ∀ i : D.J, ∀ x : F, x ∈ D.A (π i) ↔ τ x ∈ D.A i) (i : D.J) :
    D.ι i ≫ (D.gluedAut τ π hτ).hom =
      Spec.map (CommRingCat.ofHom
        ({ toFun := fun x => ⟨τ x.1, (hτ i x.1).mp x.2⟩
           map_one' := Subtype.ext (map_one τ)
           map_mul' := fun _ _ => Subtype.ext (map_mul τ _ _)
           map_zero' := Subtype.ext (map_zero τ)
           map_add' := fun _ _ => Subtype.ext (map_add τ _ _) } : D.A (π i) →+* D.A i)) ≫
      D.ι (π i) :=
  D.ι_gluedAutHom τ π hτ i

lemma gluedAut_one :
    D.gluedAut (RingEquiv.refl F) (Equiv.refl D.J) (fun _ _ => Iff.rfl) = Iso.refl D.glued := by
  ext1
  refine D.glued_hom_ext fun i => ?_
  refine (D.ι_gluedAut_hom (RingEquiv.refl F) (Equiv.refl D.J) (fun _ _ => Iff.rfl) i).trans ?_
  rw [Iso.refl_hom, Category.comp_id]
  have h1 : ∀ (φ : D.A i →+* D.A i), (∀ x, (φ x : F) = x.1) →
      Spec.map (CommRingCat.ofHom φ) ≫ D.ι i = D.ι i := fun φ hφ => by
    have : φ = RingHom.id _ := RingHom.ext fun x => Subtype.ext (hφ x)
    rw [this, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  exact h1 _ (fun _ => rfl)

lemma gluedAut_mul (τ₁ τ₂ : F ≃+* F) (π₁ π₂ : D.J ≃ D.J)
    (h₁ : ∀ i : D.J, ∀ x : F, x ∈ D.A (π₁ i) ↔ τ₁ x ∈ D.A i)
    (h₂ : ∀ i : D.J, ∀ x : F, x ∈ D.A (π₂ i) ↔ τ₂ x ∈ D.A i)
    (h₁₂ : ∀ i : D.J, ∀ x : F, x ∈ D.A ((π₂.trans π₁) i) ↔ (τ₁.trans τ₂) x ∈ D.A i) :
    D.gluedAut (τ₁.trans τ₂) (π₂.trans π₁) h₁₂ =
      D.gluedAut τ₂ π₂ h₂ ≪≫ D.gluedAut τ₁ π₁ h₁ := by
  ext1
  refine D.glued_hom_ext fun i => ?_
  rw [D.ι_gluedAut_hom, Iso.trans_hom, ← Category.assoc, D.ι_gluedAut_hom,
    Category.assoc, D.ι_gluedAut_hom, ← Category.assoc, ← Spec.map_comp]
  refine congrArg (· ≫ D.ι (π₁ (π₂ i))) (congrArg Spec.map ?_)
  apply CommRingCat.hom_ext
  exact RingHom.ext fun _ => Subtype.ext rfl

lemma gluedAut_str (τ : F ≃+* F) (π : D.J ≃ D.J)
    (hτ : ∀ i : D.J, ∀ x : F, x ∈ D.A (π i) ↔ τ x ∈ D.A i)
    (α : R ≃+* R) (hα : ∀ r : R, τ (algebraMap R F r) = algebraMap R F (α r)) :
    (D.gluedAut τ π hτ).hom ≫ D.str = D.str ≫ Spec.map (CommRingCat.ofHom α.toRingHom) := by
  refine D.glued_hom_ext fun i => ?_
  rw [← Category.assoc, D.ι_gluedAut_hom, Category.assoc, D.ι_str, ← Category.assoc, D.ι_str,
    ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map ?_
  apply CommRingCat.hom_ext
  exact RingHom.ext fun r => Subtype.ext (hα r)

end SubringGlueData

end SimplyBranched.Conductors.DDMM
