/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HyperellipticAffineSmooth
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-!
# 2-Chart Gluing of Smooth Proper Hyperelliptic Curves

Defines for any field `k` and monic separable polynomial `g : k[X]` (`1 ≤ g.natDegree`):
- `HyperCurveField g := QuadExt (RatFunc k) (fRat 1 g)`,
- `hyperA1Subalgebra g`, `hyperInfSubalgebra g`, `hyperA1Equiv g`, `hyperInfEquiv g`,
- `smoothHyperellipticGlueData g : SubringGlueData k (HyperCurveField g)`,
- `smoothHyperellipticGlueCover g : DC.glued ⟶ (p1GlueData k).glued`,
- `isPullback_chart_smoothHyperellipticGlueCover`: each chart square over `ℙ¹` is Cartesian,
- `smoothHyperellipticGlueCover_properties`: `IsFinite ∧ Flat ∧ LocallyOfFinitePresentation ∧ finrank = 2`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched
open scoped Polynomial

universe u

section SmoothHyperellipticGluing

variable {k : Type u} [Field k]

lemma polyEquivP1A1Ring_coe_eq (p : k[X]) :
    ((polyEquivP1A1Ring k p : p1A1Ring k) : RatFunc k) = algebraMap k[X] (RatFunc k) p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, Subalgebra.coe_add, map_add, ha, hb]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul,
      Subalgebra.coe_pow, map_mul, map_pow, polyEquivP1A1Ring_X,
      ← Polynomial.algebraMap_eq, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply k k[X] (RatFunc k) c]
    rfl

lemma polyEquivP1InfRing_coe_eq (p : k[X]) :
    ((polyEquivP1InfRing k p : p1InfRing k) : RatFunc k) =
      Polynomial.aeval ((ratX k)⁻¹) p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, Subalgebra.coe_add, map_add, ha, hb]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul,
      Subalgebra.coe_pow, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      polyEquivP1InfRing_X, ← Polynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl

/-- Ambient quadratic function field `QuadExt (RatFunc k) (fRat 1 g)`. -/
abbrev HyperCurveField (g : k[X]) : Type u := QuadExt (RatFunc k) (fRat 1 g)

/-- The `∞`-chart subalgebra `A₁ ⊆ HyperCurveField g`: pairs `(a, b * x^{-m})` with `a, b ∈ k[x⁻¹]`. -/
def hyperInfSubalgebra (g : k[X]) : Subalgebra k (HyperCurveField g) where
  carrier := { z | z.fst ∈ p1InfRing k ∧ z.snd * (ratX k) ^ halfDegCeil g ∈ p1InfRing k }
  mul_mem' := fun {x y} hx hy => by
    refine ⟨?_, ?_⟩
    · change x.fst * y.fst + fRat 1 g * x.snd * y.snd ∈ p1InfRing k
      have hterm : fRat 1 g * x.snd * y.snd =
          Polynomial.aeval ((ratX k)⁻¹) (hyperellipticInfPoly g) *
            (x.snd * (ratX k) ^ halfDegCeil g) * (y.snd * (ratX k) ^ halfDegCeil g) := by
        rw [hyperellipticInfPoly_eval_inv]
        have hx0 : ratX k ≠ 0 := ratX_ne_zero k
        rw [inv_pow, show (ratX k) ^ (2 * halfDegCeil g) = (ratX k) ^ halfDegCeil g * (ratX k) ^ halfDegCeil g by
          rw [← pow_add, two_mul]]
        field_simp [pow_ne_zero (halfDegCeil g) hx0]
      have hginf : Polynomial.aeval ((ratX k)⁻¹) (hyperellipticInfPoly g) ∈ p1InfRing k := by
        rw [← polyEquivP1InfRing_coe_eq]
        exact (polyEquivP1InfRing k (hyperellipticInfPoly g)).2
      rw [hterm]
      exact add_mem (mul_mem hx.1 hy.1) (mul_mem (mul_mem hginf hx.2) hy.2)
    · change (x.fst * y.snd + x.snd * y.fst) * (ratX k) ^ halfDegCeil g ∈ p1InfRing k
      rw [add_mul, mul_assoc, mul_comm x.snd, mul_assoc]
      exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)
  one_mem' := ⟨one_mem _, by simp [zero_mem]⟩
  add_mem' := fun {a b} hx hy => ⟨add_mem hx.1 hy.1, by
    change (a.snd + b.snd) * (ratX k) ^ halfDegCeil g ∈ p1InfRing k
    rw [add_mul]; exact add_mem hx.2 hy.2⟩
  zero_mem' := ⟨zero_mem _, by simp [zero_mem]⟩
  algebraMap_mem' c := ⟨(p1InfRing k).algebraMap_mem c, by simp [zero_mem]⟩

/-- The `𝔸¹`-chart subalgebra `A₀ ⊆ HyperCurveField g`: pairs `(a, b)` with `a, b ∈ k[x]`. -/
def hyperA1Subalgebra (g : k[X]) : Subalgebra k (HyperCurveField g) where
  carrier := { z | z.fst ∈ p1A1Ring k ∧ z.snd ∈ p1A1Ring k }
  mul_mem' := fun {x y} hx hy => by
    have hf : fRat 1 g ∈ p1A1Ring k := by
      rw [fRat_eq_algebraMap, map_one, one_mul, ← polyEquivP1A1Ring_coe_eq]
      exact (polyEquivP1A1Ring k g).2
    exact ⟨add_mem (mul_mem hx.1 hy.1) (mul_mem (mul_mem hf hx.2) hy.2),
      add_mem (mul_mem hx.1 hy.2) (mul_mem hx.2 hy.1)⟩
  one_mem' := ⟨one_mem _, zero_mem _⟩
  add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  algebraMap_mem' c := ⟨(p1A1Ring k).algebraMap_mem c, zero_mem _⟩

/-- Algebra isomorphism `HyperellipticAffineRing 1 g ≃ₐ[k] hyperA1Subalgebra g`. -/
def hyperA1Equiv (g : k[X]) : HyperellipticAffineRing 1 g ≃ₐ[k] hyperA1Subalgebra g :=
  let φ : QuadExt k[X] (Polynomial.C 1 * g) ≃ₐ[k] hyperA1Subalgebra g :=
    { toFun := fun z => ⟨⟨(polyEquivP1A1Ring k z.fst).1, (polyEquivP1A1Ring k z.snd).1⟩,
        (polyEquivP1A1Ring k z.fst).2, (polyEquivP1A1Ring k z.snd).2⟩
      invFun := fun z => ⟨(polyEquivP1A1Ring k).symm ⟨z.1.fst, z.2.1⟩,
        (polyEquivP1A1Ring k).symm ⟨z.1.snd, z.2.2⟩⟩
      left_inv := fun z => by ext <;> simp
      right_inv := fun z => Subtype.ext (by ext <;> simp)
      map_mul' := fun x y => Subtype.ext (by
        have hfg : ((polyEquivP1A1Ring k g : p1A1Ring k) : RatFunc k) = fRat 1 g := by
          rw [polyEquivP1A1Ring_coe_eq, fRat_eq_algebraMap, map_one, one_mul]
        ext
        · simp [hfg, mul_assoc]
        · simp)
      map_add' := fun x y => Subtype.ext (by ext <;> simp)
      commutes' := fun c => Subtype.ext (by
        ext
        · change ((polyEquivP1A1Ring k (Polynomial.C c) : p1A1Ring k) : RatFunc k) = algebraMap k (RatFunc k) c
          rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
        · simp) }
  ((hyperellipticEquivQuadExt 1 g).restrictScalars k).trans φ

/-- Algebra isomorphism `HyperellipticAffineRing 1 (hyperellipticInfPoly g) ≃ₐ[k] hyperInfSubalgebra g`. -/
def hyperInfEquiv (g : k[X]) :
    HyperellipticAffineRing 1 (hyperellipticInfPoly g) ≃ₐ[k] hyperInfSubalgebra g :=
  have hx0 : ratX k ≠ 0 := ratX_ne_zero k
  have hxm_ne : (ratX k) ^ halfDegCeil g ≠ 0 := pow_ne_zero _ hx0
  let φ : QuadExt k[X] (Polynomial.C 1 * hyperellipticInfPoly g) ≃ₐ[k] hyperInfSubalgebra g :=
    { toFun := fun z =>
        ⟨⟨(polyEquivP1InfRing k z.fst).1, (polyEquivP1InfRing k z.snd).1 / (ratX k) ^ halfDegCeil g⟩,
          (polyEquivP1InfRing k z.fst).2, by rw [div_mul_cancel₀ _ hxm_ne]; exact (polyEquivP1InfRing k z.snd).2⟩
      invFun := fun z =>
        ⟨(polyEquivP1InfRing k).symm ⟨z.1.fst, z.2.1⟩,
          (polyEquivP1InfRing k).symm ⟨z.1.snd * (ratX k) ^ halfDegCeil g, z.2.2⟩⟩
      left_inv := fun z => by
        ext
        · simp
        · simp [div_mul_cancel₀ _ hxm_ne]
      right_inv := fun z => Subtype.ext (by
        ext
        · simp
        · simp [mul_div_cancel_right₀ _ hxm_ne])
      map_mul' := fun x y => Subtype.ext (by
        have hfg : ((polyEquivP1InfRing k (hyperellipticInfPoly g) : p1InfRing k) : RatFunc k) =
            ((ratX k)⁻¹) ^ (2 * halfDegCeil g) * fRat 1 g := by
          rw [polyEquivP1InfRing_coe_eq, hyperellipticInfPoly_eval_inv]
        ext
        · simp only [quadExt_mul_fst, map_add, map_mul, map_one, one_mul, Subalgebra.coe_add,
            Subalgebra.coe_mul, hfg]
          rw [inv_pow, show (ratX k) ^ (2 * halfDegCeil g) = (ratX k) ^ halfDegCeil g * (ratX k) ^ halfDegCeil g by
            rw [← pow_add, two_mul], mul_inv, div_eq_mul_inv, div_eq_mul_inv]
          ring
        · simp only [quadExt_mul_snd, map_add, map_mul, Subalgebra.coe_add, Subalgebra.coe_mul,
            div_eq_mul_inv]
          ring)
      map_add' := fun x y => Subtype.ext (by
        ext
        · simp
        · simp [add_div])
      commutes' := fun c => Subtype.ext (by
        ext
        · change ((polyEquivP1InfRing k (Polynomial.C c) : p1InfRing k) : RatFunc k) = algebraMap k (RatFunc k) c
          rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
        · simp) }
  ((hyperellipticEquivQuadExt 1 (hyperellipticInfPoly g)).restrictScalars k).trans φ

lemma hyperSup_mem_fst_snd (g : k[X]) (z : HyperCurveField g)
    (hz : z ∈ (hyperA1Subalgebra g ⊔ hyperInfSubalgebra g : Subalgebra k (HyperCurveField g))) :
    z.fst ∈ (p1A1Ring k ⊔ p1InfRing k : Subalgebra k (RatFunc k)) ∧
      z.snd ∈ (p1A1Ring k ⊔ p1InfRing k : Subalgebra k (RatFunc k)) := by
  have hx0 : ratX k ≠ 0 := ratX_ne_zero k
  have hleL : p1A1Ring k ≤ (p1A1Ring k ⊔ p1InfRing k : Subalgebra k (RatFunc k)) := le_sup_left
  have hleR : p1InfRing k ≤ (p1A1Ring k ⊔ p1InfRing k : Subalgebra k (RatFunc k)) := le_sup_right
  let S : Subalgebra k (HyperCurveField g) :=
    { carrier := { w | w.fst ∈ (p1A1Ring k ⊔ p1InfRing k : Subalgebra k (RatFunc k)) ∧
        w.snd ∈ (p1A1Ring k ⊔ p1InfRing k : Subalgebra k (RatFunc k)) }
      mul_mem' := fun {a b} ha hb => by
        have hf : fRat 1 g ∈ (p1A1Ring k ⊔ p1InfRing k : Subalgebra k (RatFunc k)) :=
          hleL (by
            rw [fRat_eq_algebraMap, map_one, one_mul, ← polyEquivP1A1Ring_coe_eq]
            exact (polyEquivP1A1Ring k g).2)
        exact ⟨add_mem (mul_mem ha.1 hb.1) (mul_mem (mul_mem hf ha.2) hb.2),
          add_mem (mul_mem ha.1 hb.2) (mul_mem ha.2 hb.1)⟩
      one_mem' := ⟨one_mem _, zero_mem _⟩
      add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
      zero_mem' := ⟨zero_mem _, zero_mem _⟩
      algebraMap_mem' := fun c => ⟨hleL ((p1A1Ring k).algebraMap_mem c), zero_mem _⟩ }
  have hA1 : hyperA1Subalgebra g ≤ S := fun w hw => ⟨hleL hw.1, hleL hw.2⟩
  have hInf : hyperInfSubalgebra g ≤ S := fun w hw => by
    refine ⟨hleR hw.1, ?_⟩
    have hxm_inv : ((ratX k)⁻¹) ^ halfDegCeil g ∈ (p1A1Ring k ⊔ p1InfRing k : Subalgebra k (RatFunc k)) :=
      pow_mem (hleR (Algebra.subset_adjoin (Set.mem_singleton _))) _
    have heq : w.snd = (w.snd * (ratX k) ^ halfDegCeil g) * ((ratX k)⁻¹) ^ halfDegCeil g := by
      rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx0), mul_one]
    rw [heq]; exact mul_mem (hleR hw.2) hxm_inv
  exact sup_le hA1 hInf hz

private lemma quadExt_pow_base {A : Type u} [CommRing A] (h a : A) (m : ℕ) :
    (⟨a, 0⟩ : QuadExt A h) ^ m = ⟨a ^ m, 0⟩ := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    apply QuadExt.ext
    · rw [quadExt_mul_fst, mul_zero, add_zero]
    · rw [quadExt_mul_snd, mul_zero, zero_mul, add_zero]

private lemma quadExt_mul_base {A : Type u} [CommRing A] (h : A) (z : QuadExt A h) (a : A) :
    z * ⟨a, 0⟩ = ⟨z.fst * a, z.snd * a⟩ := by
  apply QuadExt.ext
  · rw [quadExt_mul_fst, mul_zero, add_zero]
  · rw [quadExt_mul_snd, mul_zero, zero_add]

private lemma isLocalization_away_subalgebra_of_clear {R F : Type u} [CommRing R] [CommRing F]
    [Algebra R F] {A B : Subalgebra R F} (hAB : A ≤ B) (f : A) (g_inv : B)
    (hfg : (f : F) * (g_inv : F) = 1)
    (hclear : ∀ z : B, ∃ (n : ℕ) (a : A), (z : F) * (f : F) ^ n = (a : F)) :
    let _ : Algebra A B := (Subalgebra.inclusion hAB).toAlgebra
    IsLocalization.Away f B := by
  let _ : Algebra A B := (Subalgebra.inclusion hAB).toAlgebra
  refine (isLocalization_iff (Submonoid.powers f) B).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine (isUnit_iff_exists_inv.mpr ⟨g_inv, Subtype.ext ?_⟩).pow n
    rw [Subalgebra.coe_mul, Subalgebra.coe_one]
    exact hfg
  · intro z
    obtain ⟨n, a, ha⟩ := hclear z
    refine ⟨(a, ⟨f ^ n, n, rfl⟩), Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul]
    change (z : F) * ((f ^ n : A) : F) = (a : F)
    rwa [Subalgebra.coe_pow]
  · intro x y hxy
    exact ⟨1, by
      change (1 : A) * x = (1 : A) * y
      rw [one_mul, one_mul]
      exact Subtype.ext (congrArg (Subtype.val : B → F) hxy)⟩

private lemma adjoin_inv_pair_clear {F K : Type u} [Field F] [Field K] [Algebra F K]
    (x y : K) (hxy : x * y = 1) (u : K)
    (hu : u ∈ (Algebra.adjoin F {x} ⊔ Algebra.adjoin F {y} : Subalgebra F K)) :
    ∃ n : ℕ, x ^ n * u ∈ Algebra.adjoin F {x} := by
  let A0 : Subalgebra F K := Algebra.adjoin F {x}
  let S : Subalgebra F K :=
    { carrier := {z : K | ∃ n : ℕ, x ^ n * z ∈ A0}
      mul_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have heq : x ^ (n + m) * (a * b) = (x ^ n * a) * (x ^ m * b) := by rw [pow_add]; ring
        rw [heq]; exact mul_mem hn hm
      one_mem' := ⟨0, by rw [pow_zero, one_mul]; exact one_mem A0⟩
      add_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have heq : x ^ (n + m) * (a + b) =
            x ^ m * (x ^ n * a) + x ^ n * (x ^ m * b) := by rw [pow_add]; ring
        rw [heq]
        exact add_mem
          (mul_mem (pow_mem (Algebra.subset_adjoin (Set.mem_singleton x)) m) hn)
          (mul_mem (pow_mem (Algebra.subset_adjoin (Set.mem_singleton x)) n) hm)
      zero_mem' := ⟨0, by rw [mul_zero]; exact zero_mem A0⟩
      algebraMap_mem' := fun c => ⟨0, by rw [pow_zero, one_mul]; exact A0.algebraMap_mem c⟩ }
  have hS : (Algebra.adjoin F {x} ⊔ Algebra.adjoin F {y} : Subalgebra F K) ≤ S :=
    sup_le (fun _ hx => ⟨0, by rw [pow_zero, one_mul]; exact hx⟩)
      (Algebra.adjoin_le fun z hz => by
        rw [Set.mem_singleton_iff.mp hz]
        exact ⟨1, by rw [pow_one, hxy]; exact one_mem A0⟩)
  exact hS hu

private lemma p1Sup_clear_ratX (u : RatFunc k)
    (hu : u ∈ (p1A1Ring k ⊔ p1InfRing k : Subalgebra k (RatFunc k))) :
    ∃ (n : ℕ) (a : p1A1Ring k), u * (ratX k) ^ n = a.1 := by
  dsimp only [p1A1Ring, p1InfRing] at hu
  obtain ⟨n, hn⟩ := adjoin_inv_pair_clear (F := k) (ratX k) (ratX k)⁻¹
    (mul_inv_cancel₀ (ratX_ne_zero k)) u hu
  exact ⟨n, (⟨(ratX k) ^ n * u, hn⟩ : p1A1Ring k), mul_comm _ _⟩

private lemma p1Sup_clear_ratX_inv (u : RatFunc k)
    (hu : u ∈ (p1A1Ring k ⊔ p1InfRing k : Subalgebra k (RatFunc k))) :
    ∃ (n : ℕ) (a : p1InfRing k), u * ((ratX k)⁻¹) ^ n = a.1 := by
  rw [sup_comm] at hu
  dsimp only [p1A1Ring, p1InfRing] at hu
  obtain ⟨n, hn⟩ := adjoin_inv_pair_clear (F := k) (ratX k)⁻¹ (ratX k)
    (inv_mul_cancel₀ (ratX_ne_zero k)) u hu
  exact ⟨n, (⟨((ratX k)⁻¹) ^ n * u, hn⟩ : p1InfRing k), mul_comm _ _⟩

lemma isLoc_hyperA1_hyperInf (g : k[X]) :
    let _ : Algebra (hyperA1Subalgebra g)
        (hyperA1Subalgebra g ⊔ hyperInfSubalgebra g : Subalgebra k (HyperCurveField g)) :=
      (Subalgebra.inclusion le_sup_left).toAlgebra
    IsLocalization.Away
      (⟨⟨ratX k, 0⟩, Algebra.subset_adjoin (Set.mem_singleton _), zero_mem _⟩ : hyperA1Subalgebra g)
      (hyperA1Subalgebra g ⊔ hyperInfSubalgebra g : Subalgebra k (HyperCurveField g)) := by
  have hx0 : ratX k ≠ 0 := ratX_ne_zero k
  let f₀ : hyperA1Subalgebra g :=
    ⟨⟨ratX k, 0⟩, Algebra.subset_adjoin (Set.mem_singleton _), zero_mem _⟩
  let g_inv : (hyperA1Subalgebra g ⊔ hyperInfSubalgebra g : Subalgebra k (HyperCurveField g)) :=
    ⟨⟨(ratX k)⁻¹, 0⟩,
      (le_sup_right : hyperInfSubalgebra g ≤ hyperA1Subalgebra g ⊔ hyperInfSubalgebra g)
        ⟨Algebra.subset_adjoin (Set.mem_singleton _), by simp [zero_mem]⟩⟩
  refine isLocalization_away_subalgebra_of_clear le_sup_left f₀ g_inv ?_ ?_
  · rw [show (f₀ : HyperCurveField g) = ⟨ratX k, 0⟩ from rfl,
      show (g_inv : HyperCurveField g) = ⟨(ratX k)⁻¹, 0⟩ from rfl, quadExt_mul_base]
    apply QuadExt.ext
    · exact mul_inv_cancel₀ hx0
    · exact zero_mul _
  · intro z
    obtain ⟨hfst, hsnd⟩ := hyperSup_mem_fst_snd g z.1 z.2
    obtain ⟨n₁, a₁, h1⟩ := p1Sup_clear_ratX z.1.fst hfst
    obtain ⟨n₂, a₂, h2⟩ := p1Sup_clear_ratX z.1.snd hsnd
    let n : ℕ := max n₁ n₂
    have hn₁ : n₁ ≤ n := le_max_left n₁ n₂
    have hn₂ : n₂ ≤ n := le_max_right n₁ n₂
    have hpow_n1 : (ratX k) ^ n = (ratX k) ^ n₁ * (ratX k) ^ (n - n₁) := by
      rw [← pow_add, show n₁ + (n - n₁) = n by omega]
    have hpow_n2 : (ratX k) ^ n = (ratX k) ^ n₂ * (ratX k) ^ (n - n₂) := by
      rw [← pow_add, show n₂ + (n - n₂) = n by omega]
    refine ⟨n, ⟨⟨a₁.1 * (ratX k) ^ (n - n₁), a₂.1 * (ratX k) ^ (n - n₂)⟩,
      mul_mem a₁.2 (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _),
      mul_mem a₂.2 (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)⟩, ?_⟩
    rw [show (f₀ : HyperCurveField g) = ⟨ratX k, 0⟩ from rfl, quadExt_pow_base, quadExt_mul_base]
    apply QuadExt.ext
    · dsimp only; rw [hpow_n1, ← mul_assoc, h1]
    · dsimp only; rw [hpow_n2, ← mul_assoc, h2]

lemma isLoc_hyperInf_hyperA1 (g : k[X]) :
    let _ : Algebra (hyperInfSubalgebra g)
        (hyperInfSubalgebra g ⊔ hyperA1Subalgebra g : Subalgebra k (HyperCurveField g)) :=
      (Subalgebra.inclusion le_sup_left).toAlgebra
    IsLocalization.Away
      (⟨⟨(ratX k)⁻¹, 0⟩, Algebra.subset_adjoin (Set.mem_singleton _), by simp [zero_mem]⟩ : hyperInfSubalgebra g)
      (hyperInfSubalgebra g ⊔ hyperA1Subalgebra g : Subalgebra k (HyperCurveField g)) := by
  have hx0 : ratX k ≠ 0 := ratX_ne_zero k
  have hleL : p1A1Ring k ≤ (p1A1Ring k ⊔ p1InfRing k : Subalgebra k (RatFunc k)) := le_sup_left
  let f₁ : hyperInfSubalgebra g :=
    ⟨⟨(ratX k)⁻¹, 0⟩, Algebra.subset_adjoin (Set.mem_singleton _), by simp [zero_mem]⟩
  let g_inv : (hyperInfSubalgebra g ⊔ hyperA1Subalgebra g : Subalgebra k (HyperCurveField g)) :=
    ⟨⟨ratX k, 0⟩,
      (le_sup_right : hyperA1Subalgebra g ≤ hyperInfSubalgebra g ⊔ hyperA1Subalgebra g)
        ⟨Algebra.subset_adjoin (Set.mem_singleton _), zero_mem _⟩⟩
  refine isLocalization_away_subalgebra_of_clear le_sup_left f₁ g_inv ?_ ?_
  · rw [show (f₁ : HyperCurveField g) = ⟨(ratX k)⁻¹, 0⟩ from rfl,
      show (g_inv : HyperCurveField g) = ⟨ratX k, 0⟩ from rfl, quadExt_mul_base]
    apply QuadExt.ext
    · exact inv_mul_cancel₀ hx0
    · exact zero_mul _
  · intro z
    have hz' : z.1 ∈ (hyperA1Subalgebra g ⊔ hyperInfSubalgebra g : Subalgebra k (HyperCurveField g)) := by
      rw [sup_comm]; exact z.2
    obtain ⟨hfst, hsnd⟩ := hyperSup_mem_fst_snd g z.1 hz'
    have hxm_mem : z.1.snd * (ratX k) ^ halfDegCeil g ∈ (p1A1Ring k ⊔ p1InfRing k : Subalgebra k (RatFunc k)) :=
      mul_mem hsnd (pow_mem (hleL (Algebra.subset_adjoin (Set.mem_singleton _))) _)
    obtain ⟨n₁, a₁, h1⟩ := p1Sup_clear_ratX_inv z.1.fst hfst
    obtain ⟨n₂, a₂, h2⟩ := p1Sup_clear_ratX_inv (z.1.snd * (ratX k) ^ halfDegCeil g) hxm_mem
    let n : ℕ := max n₁ n₂
    have hn₁ : n₁ ≤ n := le_max_left n₁ n₂
    have hn₂ : n₂ ≤ n := le_max_right n₁ n₂
    have hpow_n1 : ((ratX k)⁻¹) ^ n = ((ratX k)⁻¹) ^ n₁ * ((ratX k)⁻¹) ^ (n - n₁) := by
      rw [← pow_add, show n₁ + (n - n₁) = n by omega]
    have hpow_n2 : ((ratX k)⁻¹) ^ n = ((ratX k)⁻¹) ^ n₂ * ((ratX k)⁻¹) ^ (n - n₂) := by
      rw [← pow_add, show n₂ + (n - n₂) = n by omega]
    have hxm_ne : (ratX k) ^ halfDegCeil g ≠ 0 := pow_ne_zero _ hx0
    refine ⟨n, ⟨⟨a₁.1 * ((ratX k)⁻¹) ^ (n - n₁),
      (a₂.1 * ((ratX k)⁻¹) ^ (n - n₂)) / (ratX k) ^ halfDegCeil g⟩,
      mul_mem a₁.2 (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _), by
        rw [div_mul_cancel₀ _ hxm_ne]
        exact mul_mem a₂.2 (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)⟩, ?_⟩
    rw [show (f₁ : HyperCurveField g) = ⟨(ratX k)⁻¹, 0⟩ from rfl, quadExt_pow_base, quadExt_mul_base]
    apply QuadExt.ext
    · dsimp only; rw [hpow_n1, ← mul_assoc, h1]
    · dsimp only; rw [eq_div_iff hxm_ne, hpow_n2]
      calc z.1.snd * (((ratX k)⁻¹) ^ n₂ * ((ratX k)⁻¹) ^ (n - n₂)) * (ratX k) ^ halfDegCeil g
          = (z.1.snd * (ratX k) ^ halfDegCeil g * ((ratX k)⁻¹) ^ n₂) * ((ratX k)⁻¹) ^ (n - n₂) := by ring
        _ = a₂.1 * ((ratX k)⁻¹) ^ (n - n₂) := by rw [h2]

/-- Two-chart `SubringGlueData k (HyperCurveField g)` for the smooth hyperelliptic curve `y² = g(x)`. -/
def smoothHyperellipticGlueData (g : k[X]) (hg_mon : g.Monic) (hg_sep : g.Separable)
    (hg_deg : 1 ≤ g.natDegree) :
    let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
    SubringGlueData k (HyperCurveField g) :=
  let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
  { J := ULift.{u} Bool
    A := fun b => if b.down then hyperInfSubalgebra g else hyperA1Subalgebra g
    loc := fun b₁ b₂ =>
      if h : b₁.down = b₂.down then 1
      else if hb : b₁.down then
        ⟨⟨(ratX k)⁻¹, 0⟩, by rw [ite_eq_left hb]; exact ⟨Algebra.subset_adjoin (Set.mem_singleton _), by simp [zero_mem]⟩⟩
      else
        ⟨⟨ratX k, 0⟩, by rw [ite_eq_right hb]; exact ⟨Algebra.subset_adjoin (Set.mem_singleton _), zero_mem _⟩⟩
    isLoc := fun b₁ b₂ => by
      rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩
      · dsimp; exact isLocalization_away_one_sup_self (hyperA1Subalgebra g)
      · dsimp; exact isLoc_hyperA1_hyperInf g
      · dsimp; exact isLoc_hyperInf_hyperA1 g
      · dsimp; exact isLocalization_away_one_sup_self (hyperInfSubalgebra g) }

/-- Ring inclusion `DP.A b →+* DC.A b` for `b : ULift Bool`. -/
def hyperCoverChartHom (g : k[X]) (hg_mon : g.Monic) (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree)
    (b : ULift.{u} Bool) :
    (p1GlueData k).A b →+* (smoothHyperellipticGlueData g hg_mon hg_sep hg_deg).A b :=
  { toFun := fun a =>
      ⟨⟨a.1, 0⟩, by
        rcases b with ⟨_ | _⟩ <;> dsimp only [smoothHyperellipticGlueData, p1GlueData] at a ⊢
        · exact ⟨a.2, zero_mem _⟩
        · exact ⟨a.2, by simp [zero_mem]⟩⟩
    map_one' := Subtype.ext (by ext <;> simp)
    map_mul' := fun x y => Subtype.ext (by ext <;> simp)
    map_zero' := Subtype.ext (by ext <;> simp)
    map_add' := fun x y => Subtype.ext (by ext <;> simp) }

set_option backward.isDefEq.respectTransparency false in
lemma smoothHyperellipticGlueCover_compat (g : k[X]) (hg_mon : g.Monic) (hg_sep : g.Separable)
    (hg_deg : 1 ≤ g.natDegree) :
    let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
    let DC := smoothHyperellipticGlueData g hg_mon hg_sep hg_deg
    let DP := p1GlueData k
    ∀ p : (MultispanShape.prod DC.toSchemeGlueData.J).L,
      DC.toSchemeGlueData.diagram.fst p ≫
          (Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg
            ((MultispanShape.prod DC.toSchemeGlueData.J).fst p))) ≫
            DP.ι ((MultispanShape.prod DC.toSchemeGlueData.J).fst p)) =
        DC.toSchemeGlueData.diagram.snd p ≫
          (Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg
            ((MultispanShape.prod DC.toSchemeGlueData.J).snd p))) ≫
            DP.ι ((MultispanShape.prod DC.toSchemeGlueData.J).snd p)) := by
  intro _ DC DP p
  rcases p with ⟨b₁, b₂⟩
  let M : Subalgebra k (HyperCurveField g) := DC.A b₁ ⊔ DC.A b₂
  let φ12 : (DP.A b₁ ⊔ DP.A b₂ : Subalgebra k (RatFunc k)) →+* M :=
    { toFun := fun a => ⟨⟨a.1, 0⟩, by
        let S : Subalgebra k (RatFunc k) :=
          { carrier := { x | (⟨x, 0⟩ : HyperCurveField g) ∈ M }
            mul_mem' := fun {x y} hx hy => by
              have h : (⟨x, 0⟩ : HyperCurveField g) * ⟨y, 0⟩ ∈ M := M.mul_mem hx hy
              have heq : (⟨x, 0⟩ : HyperCurveField g) * ⟨y, 0⟩ = ⟨x * y, 0⟩ := by ext <;> simp
              rwa [heq] at h
            one_mem' := M.one_mem
            add_mem' := fun {x y} hx hy => by
              have h : (⟨x, 0⟩ : HyperCurveField g) + ⟨y, 0⟩ ∈ M := M.add_mem hx hy
              have heq : (⟨x, 0⟩ : HyperCurveField g) + ⟨y, 0⟩ = ⟨x + y, 0⟩ := by ext <;> simp
              rwa [heq] at h
            zero_mem' := M.zero_mem
            algebraMap_mem' := fun c => M.algebraMap_mem c }
        have hL1 : DC.A b₁ ≤ M := le_sup_left
        have hR2 : DC.A b₂ ≤ M := le_sup_right
        have hS1 : DP.A b₁ ≤ S := fun x hx => hL1 (hyperCoverChartHom g hg_mon hg_sep hg_deg b₁ ⟨x, hx⟩).2
        have hS2 : DP.A b₂ ≤ S := fun x hx => hR2 (hyperCoverChartHom g hg_mon hg_sep hg_deg b₂ ⟨x, hx⟩).2
        exact sup_le hS1 hS2 a.2⟩
      map_one' := Subtype.ext (by ext <;> simp)
      map_mul' := fun x y => Subtype.ext (by ext <;> simp)
      map_zero' := Subtype.ext (by ext <;> simp)
      map_add' := fun x y => Subtype.ext (by ext <;> simp) }
  have hL : DC.toSchemeGlueData.f b₁ b₂ ≫
      Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg b₁)) =
      Spec.map (CommRingCat.ofHom φ12) ≫ DP.toSchemeGlueData.f b₁ b₂ := by
    dsimp only [SubringGlueData.toSchemeGlueData]
    rw [← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl))
  have hR : DC.toSchemeGlueData.t b₁ b₂ ≫ DC.toSchemeGlueData.f b₂ b₁ ≫
      Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg b₂)) =
      Spec.map (CommRingCat.ofHom φ12) ≫ DP.toSchemeGlueData.t b₁ b₂ ≫ DP.toSchemeGlueData.f b₂ b₁ := by
    dsimp only [SubringGlueData.toSchemeGlueData]
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl))
  change DC.toSchemeGlueData.f b₁ b₂ ≫
      (Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg b₁)) ≫ DP.ι b₁) =
    (DC.toSchemeGlueData.t b₁ b₂ ≫ DC.toSchemeGlueData.f b₂ b₁) ≫
      (Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg b₂)) ≫ DP.ι b₂)
  have h1 : DC.toSchemeGlueData.f b₁ b₂ ≫
      (Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg b₁)) ≫ DP.ι b₁) =
      (Spec.map (CommRingCat.ofHom φ12) ≫ DP.toSchemeGlueData.f b₁ b₂) ≫ DP.ι b₁ :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ DP.ι b₁) hL)
  have h2 : (Spec.map (CommRingCat.ofHom φ12) ≫ DP.toSchemeGlueData.f b₁ b₂) ≫ DP.ι b₁ =
      Spec.map (CommRingCat.ofHom φ12) ≫
        (DP.toSchemeGlueData.t b₁ b₂ ≫ DP.toSchemeGlueData.f b₂ b₁ ≫ DP.ι b₂) :=
    (Category.assoc _ _ _).trans (congrArg (Spec.map (CommRingCat.ofHom φ12) ≫ ·)
      (DP.toSchemeGlueData.glue_condition b₁ b₂).symm)
  have h3 : Spec.map (CommRingCat.ofHom φ12) ≫
        (DP.toSchemeGlueData.t b₁ b₂ ≫ DP.toSchemeGlueData.f b₂ b₁ ≫ DP.ι b₂) =
      (Spec.map (CommRingCat.ofHom φ12) ≫
        DP.toSchemeGlueData.t b₁ b₂ ≫ DP.toSchemeGlueData.f b₂ b₁) ≫ DP.ι b₂ :=
    (congrArg (Spec.map (CommRingCat.ofHom φ12) ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm
  have h4 : (Spec.map (CommRingCat.ofHom φ12) ≫
        DP.toSchemeGlueData.t b₁ b₂ ≫ DP.toSchemeGlueData.f b₂ b₁) ≫ DP.ι b₂ =
      (DC.toSchemeGlueData.t b₁ b₂ ≫ DC.toSchemeGlueData.f b₂ b₁ ≫
        Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg b₂))) ≫ DP.ι b₂ :=
    congrArg (· ≫ DP.ι b₂) hR.symm
  have h5 : (DC.toSchemeGlueData.t b₁ b₂ ≫ DC.toSchemeGlueData.f b₂ b₁ ≫
        Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg b₂))) ≫ DP.ι b₂ =
      (DC.toSchemeGlueData.t b₁ b₂ ≫ DC.toSchemeGlueData.f b₂ b₁) ≫
        (Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg b₂)) ≫ DP.ι b₂) :=
    (congrArg (· ≫ DP.ι b₂) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _)
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Glued degree-2 cover `smoothHyperellipticGlueCover : DC.glued ⟶ (p1GlueData k).glued`. -/
def smoothHyperellipticGlueCover (g : k[X]) (hg_mon : g.Monic) (hg_sep : g.Separable)
    (hg_deg : 1 ≤ g.natDegree) :
    let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
    (smoothHyperellipticGlueData g hg_mon hg_sep hg_deg).glued ⟶ (p1GlueData k).glued :=
  let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
  let DC := smoothHyperellipticGlueData g hg_mon hg_sep hg_deg
  let DP := p1GlueData k
  Multicoequalizer.desc DC.toSchemeGlueData.diagram _
    (fun b => Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg b)) ≫ DP.ι b)
    (smoothHyperellipticGlueCover_compat g hg_mon hg_sep hg_deg)

lemma ι_smoothHyperellipticGlueCover (g : k[X]) (hg_mon : g.Monic) (hg_sep : g.Separable)
    (hg_deg : 1 ≤ g.natDegree) (b : ULift.{u} Bool) :
    let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
    (smoothHyperellipticGlueData g hg_mon hg_sep hg_deg).ι b ≫
        smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg =
      Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg b)) ≫
        (p1GlueData k).ι b :=
  let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
  Multicoequalizer.π_desc (smoothHyperellipticGlueData g hg_mon hg_sep hg_deg).toSchemeGlueData.diagram _ _ _ b

set_option backward.isDefEq.respectTransparency false in
/-- Each chart square `Spec (DC.A b) → DC.glued` over `Spec (DP.A b) → DP.glued` is Cartesian. -/
lemma isPullback_chart_smoothHyperellipticGlueCover (g : k[X]) (hg_mon : g.Monic)
    (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree) (b : ULift.{u} Bool) :
    let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
    IsPullback ((smoothHyperellipticGlueData g hg_mon hg_sep hg_deg).ι b)
      (Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg b)))
      (smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg)
      ((p1GlueData k).ι b) := by
  let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
  let DC := smoothHyperellipticGlueData g hg_mon hg_sep hg_deg
  let DP := p1GlueData k
  let π := smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg
  have _ : IsOpenImmersion (DC.ι b) := DC.toSchemeGlueData.ι_isOpenImmersion b
  have _ : IsOpenImmersion (DP.ι b) := DP.toSchemeGlueData.ι_isOpenImmersion b
  refine ⟨⟨ι_smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg b⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s m hm1 _ => ?_)⟩⟩
  · refine IsOpenImmersion.lift (DC.ι b) s.fst ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨b', q, hq⟩ := DC.toSchemeGlueData.ι_jointly_surjective (s.fst z)
    by_cases hbb' : b' = b
    · subst hbb'; exact ⟨q, hq⟩
    · have hcomm : π (s.fst z) = DP.ι b (s.snd z) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, s.condition]
      rw [← hq, ← Scheme.Hom.comp_apply] at hcomm
      change (DC.ι b' ≫ π) q = DP.ι b (s.snd z) at hcomm
      rw [ι_smoothHyperellipticGlueCover, Scheme.Hom.comp_apply] at hcomm
      let p : PrimeSpectrum (DP.A b') :=
        (Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg b'))) q
      have hpb_DP : IsPullback (DP.toSchemeGlueData.f b' b)
          (DP.toSchemeGlueData.t b' b ≫ DP.toSchemeGlueData.f b b') (DP.ι b') (DP.ι b) :=
        ⟨⟨by simp⟩, ⟨DP.toSchemeGlueData.vPullbackConeIsLimit b' b⟩⟩
      obtain ⟨u, hu1, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := DP.ι b') (g := DP.ι b) p (s.snd z) hcomm
      let r := hpb_DP.isoPullback.inv u
      have hr : DP.toSchemeGlueData.f b' b r = p := by
        rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]; exact hu1
      have hloc_not_p : DP.loc b' b ∉ p.asIdeal := by
        let _ : Algebra (DP.A b') (DP.A b' ⊔ DP.A b : Subalgebra k (RatFunc k)) :=
          (Subalgebra.inclusion le_sup_left).toAlgebra
        have _ : IsLocalization.Away (DP.loc b' b) (DP.A b' ⊔ DP.A b : Subalgebra k (RatFunc k)) :=
          DP.isLoc b' b
        rw [← hr]
        intro hmem
        have hmem' : algebraMap (DP.A b') (DP.A b' ⊔ DP.A b : Subalgebra k (RatFunc k)) (DP.loc b' b) ∈ r.asIdeal :=
          hmem
        have hu : IsUnit (algebraMap (DP.A b') (DP.A b' ⊔ DP.A b : Subalgebra k (RatFunc k)) (DP.loc b' b)) :=
          IsLocalization.Away.algebraMap_isUnit (DP.loc b' b)
        exact r.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem' hu)
      have hloc_eq : hyperCoverChartHom g hg_mon hg_sep hg_deg b' (DP.loc b' b) = DC.loc b' b := by
        rcases b' with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
        · exact absurd rfl hbb'
        · exact Subtype.ext rfl
        · exact Subtype.ext rfl
        · exact absurd rfl hbb'
      have hloc_not_q : DC.loc b' b ∉ q.asIdeal := by
        rw [← hloc_eq]; exact hloc_not_p
      let _ : Algebra (DC.A b') (DC.A b' ⊔ DC.A b : Subalgebra k (HyperCurveField g)) :=
        (Subalgebra.inclusion le_sup_left).toAlgebra
      have _ : IsLocalization.Away (DC.loc b' b) (DC.A b' ⊔ DC.A b : Subalgebra k (HyperCurveField g)) :=
        DC.isLoc b' b
      let q_loc_sub :=
        (IsLocalization.orderIsoOfPrime (Submonoid.powers (DC.loc b' b))
          (DC.A b' ⊔ DC.A b : Subalgebra k (HyperCurveField g))).symm
          ⟨q.asIdeal, q.isPrime, Set.disjoint_left.mpr fun x hx hxq => by
            obtain ⟨n, rfl⟩ := hx; exact hloc_not_q (q.isPrime.mem_of_pow_mem n hxq)⟩
      let q_loc : PrimeSpectrum (DC.A b' ⊔ DC.A b : Subalgebra k (HyperCurveField g)) :=
        ⟨q_loc_sub.1, q_loc_sub.2⟩
      have hq_loc_map : DC.toSchemeGlueData.f b' b q_loc = q := by
        apply PrimeSpectrum.ext
        exact congrArg Subtype.val
          ((IsLocalization.orderIsoOfPrime (Submonoid.powers (DC.loc b' b))
            (DC.A b' ⊔ DC.A b : Subalgebra k (HyperCurveField g))).apply_symm_apply _)
      refine ⟨(DC.toSchemeGlueData.t b' b ≫ DC.toSchemeGlueData.f b b') q_loc, ?_⟩
      have h1 : (DC.ι b) ((DC.toSchemeGlueData.t b' b ≫ DC.toSchemeGlueData.f b b') q_loc) =
          ((DC.toSchemeGlueData.t b' b ≫ DC.toSchemeGlueData.f b b') ≫ DC.toSchemeGlueData.ι b) q_loc :=
        (Scheme.Hom.comp_apply (DC.toSchemeGlueData.t b' b ≫ DC.toSchemeGlueData.f b b')
          (DC.toSchemeGlueData.ι b) q_loc).symm
      have h2 : (DC.toSchemeGlueData.t b' b ≫ DC.toSchemeGlueData.f b b') ≫ DC.toSchemeGlueData.ι b =
          DC.toSchemeGlueData.f b' b ≫ DC.toSchemeGlueData.ι b' :=
        (Category.assoc _ _ _).trans (DC.toSchemeGlueData.glue_condition b' b)
      have h3 : (DC.toSchemeGlueData.f b' b ≫ DC.toSchemeGlueData.ι b') q_loc =
          (DC.toSchemeGlueData.ι b') ((DC.toSchemeGlueData.f b' b) q_loc) :=
        Scheme.Hom.comp_apply _ _ _
      exact h1.trans ((congrArg (fun ψ => ψ q_loc) h2).trans
        (h3.trans ((congrArg (DC.toSchemeGlueData.ι b') hq_loc_map).trans hq)))
  · exact IsOpenImmersion.lift_fac _ _ _
  · rw [← cancel_mono (DP.ι b), Category.assoc, ← ι_smoothHyperellipticGlueCover,
      IsOpenImmersion.lift_fac_assoc, s.condition]
  · rw [← cancel_mono (DC.ι b), IsOpenImmersion.lift_fac]; exact hm1

private lemma hyperA1_module_props (g : k[X]) (f : p1A1Ring k →+* hyperA1Subalgebra g)
    (hf : ∀ a, (f a : HyperCurveField g) = ⟨a.1, 0⟩) :
    let _ : Algebra (p1A1Ring k) (hyperA1Subalgebra g) := f.toAlgebra
    Nonempty (hyperA1Subalgebra g ≃ₗ[p1A1Ring k] p1A1Ring k × p1A1Ring k) ∧
      Algebra.FinitePresentation (p1A1Ring k) (hyperA1Subalgebra g) := by
  intro _
  have hsmul : ∀ (a : p1A1Ring k) (z : hyperA1Subalgebra g),
      (a • z : hyperA1Subalgebra g).1 = ⟨a.1 * z.1.fst, a.1 * z.1.snd⟩ := fun a z => by
    rw [Algebra.smul_def, Subalgebra.coe_mul]
    change (f a : HyperCurveField g) * z.1 = _
    rw [hf a]
    apply QuadExt.ext
    · rw [quadExt_mul_fst, mul_zero, zero_mul, add_zero]
    · rw [quadExt_mul_snd, zero_mul, add_zero]
  refine ⟨⟨{
    toFun := fun z => (⟨z.1.fst, z.2.1⟩, ⟨z.1.snd, z.2.2⟩)
    invFun := fun p => ⟨⟨p.1.1, p.2.1⟩, p.1.2, p.2.2⟩
    left_inv := fun z => Subtype.ext (QuadExt.ext rfl rfl)
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun a z => Prod.ext
      (Subtype.ext (congrArg QuadExt.fst (hsmul a z)))
      (Subtype.ext (congrArg QuadExt.snd (hsmul a z))) }⟩, ?_⟩
  let φ : (p1A1Ring k)[X] →ₐ[p1A1Ring k] hyperA1Subalgebra g :=
    Polynomial.aeval (⟨⟨0, 1⟩, zero_mem _, one_mem _⟩ : hyperA1Subalgebra g)
  have hsurj : Function.Surjective φ := fun z =>
    ⟨Polynomial.C ⟨z.1.fst, z.2.1⟩ + Polynomial.C ⟨z.1.snd, z.2.2⟩ * Polynomial.X,
      Subtype.ext (by
        dsimp only [φ]
        rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
          Subalgebra.coe_add, Subalgebra.coe_mul]
        change (f ⟨z.1.fst, z.2.1⟩ : HyperCurveField g) +
            (f ⟨z.1.snd, z.2.2⟩ : HyperCurveField g) * ⟨0, 1⟩ = z.1
        rw [hf, hf]
        apply QuadExt.ext
        · simp only [quadExt_add_fst, quadExt_mul_fst, mul_zero, zero_mul, add_zero]
        · rw [quadExt_add_snd, quadExt_mul_snd, mul_one, zero_mul, add_zero, zero_add])⟩
  have hker : RingHom.ker φ.toRingHom =
      Ideal.span {Polynomial.X ^ 2 - Polynomial.C (polyEquivP1A1Ring k g)} := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    let q : (p1A1Ring k)[X] := Polynomial.X ^ 2 - Polynomial.C (polyEquivP1A1Ring k g)
    have hqm : q.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
    have hq_deg : q.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
    have hq_ne_one : q ≠ 1 := fun h1 => by
      have hd := congrArg Polynomial.natDegree h1
      rw [hq_deg, Polynomial.natDegree_one] at hd
      omega
    have hq0 : φ q = 0 := Subtype.ext (by
      have hfg : ((polyEquivP1A1Ring k g : p1A1Ring k) : RatFunc k) = fRat 1 g := by
        rw [polyEquivP1A1Ring_coe_eq, fRat_eq_algebraMap, map_one, one_mul]
      dsimp only [φ, q]
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sq,
        Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_zero]
      change (⟨0, 1⟩ : HyperCurveField g) * ⟨0, 1⟩ - (f (polyEquivP1A1Ring k g) : HyperCurveField g) = 0
      rw [hf]
      apply QuadExt.ext
      · rw [quadExt_sub_fst, quadExt_mul_fst, mul_zero, zero_add, mul_one, mul_one, hfg, sub_self]; rfl
      · rw [quadExt_sub_snd, quadExt_mul_snd, zero_mul, mul_zero, add_zero, sub_self]; rfl)
    constructor
    · intro hp0
      have hdiv : p %ₘ q + q * (p /ₘ q) = p := Polynomial.modByMonic_add_div p q
      have hr_deg : (p %ₘ q).natDegree < 2 := by
        have := Polynomial.natDegree_modByMonic_lt p hqm hq_ne_one
        rwa [hq_deg] at this
      have hr_eq : p %ₘ q = Polynomial.C ((p %ₘ q).coeff 0) + Polynomial.C ((p %ₘ q).coeff 1) * Polynomial.X := by
        simpa [Finset.sum_range_succ, Finset.sum_range_zero] using
          Polynomial.as_sum_range_C_mul_X_pow' (p %ₘ q) hr_deg
      have hr0 : φ (p %ₘ q) = 0 := by
        have := congrArg φ hdiv; rw [map_add, map_mul, hq0, zero_mul, add_zero] at this; exact this.trans hp0
      rw [hr_eq, map_add, map_mul] at hr0
      dsimp only [φ] at hr0
      rw [Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X] at hr0
      have hr0' : ((f ((p %ₘ q).coeff 0) : HyperCurveField g) +
          (f ((p %ₘ q).coeff 1) : HyperCurveField g) * ⟨0, 1⟩) = 0 := by
        have h := congrArg Subtype.val hr0
        rwa [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_zero] at h
      rw [hf, hf] at hr0'
      have hc0 : (p %ₘ q).coeff 0 = 0 := Subtype.ext (by
        have h0 := congrArg QuadExt.fst hr0'
        simp only [quadExt_add_fst, quadExt_mul_fst, quadExt_zero_fst, mul_zero, zero_mul, add_zero] at h0
        exact h0)
      have hc1 : (p %ₘ q).coeff 1 = 0 := Subtype.ext (by
        have h1 := congrArg QuadExt.snd hr0'
        rw [quadExt_add_snd, quadExt_mul_snd, quadExt_zero_snd, mul_one, zero_mul, add_zero, zero_add] at h1
        exact h1)
      rw [hc0, hc1, map_zero, zero_mul, add_zero] at hr_eq
      rw [hr_eq, zero_add] at hdiv
      exact ⟨p /ₘ q, hdiv.symm⟩
    · rintro ⟨s, rfl⟩; change φ (q * s) = 0; rw [map_mul, hq0, zero_mul]
  exact Algebra.FinitePresentation.of_surjective hsurj
    (by rw [hker]; exact Submodule.fg_span_singleton _)

private lemma hyperInf_module_props (g : k[X]) (f : p1InfRing k →+* hyperInfSubalgebra g)
    (hf : ∀ a, (f a : HyperCurveField g) = ⟨a.1, 0⟩) :
    let _ : Algebra (p1InfRing k) (hyperInfSubalgebra g) := f.toAlgebra
    Nonempty (hyperInfSubalgebra g ≃ₗ[p1InfRing k] p1InfRing k × p1InfRing k) ∧
      Algebra.FinitePresentation (p1InfRing k) (hyperInfSubalgebra g) := by
  intro _
  have hx0 : ratX k ≠ 0 := ratX_ne_zero k
  have hxm_ne : (ratX k) ^ halfDegCeil g ≠ 0 := pow_ne_zero _ hx0
  have hsmul : ∀ (a : p1InfRing k) (z : hyperInfSubalgebra g),
      (a • z : hyperInfSubalgebra g).1 = ⟨a.1 * z.1.fst, a.1 * z.1.snd⟩ := fun a z => by
    rw [Algebra.smul_def, Subalgebra.coe_mul]
    change (f a : HyperCurveField g) * z.1 = _
    rw [hf a]
    apply QuadExt.ext
    · rw [quadExt_mul_fst, mul_zero, zero_mul, add_zero]
    · rw [quadExt_mul_snd, zero_mul, add_zero]
  refine ⟨⟨{
    toFun := fun z => (⟨z.1.fst, z.2.1⟩, ⟨z.1.snd * (ratX k) ^ halfDegCeil g, z.2.2⟩)
    invFun := fun p => ⟨⟨p.1.1, p.2.1 / (ratX k) ^ halfDegCeil g⟩, p.1.2, by
      rw [div_mul_cancel₀ _ hxm_ne]; exact p.2.2⟩
    left_inv := fun z => Subtype.ext (QuadExt.ext rfl (mul_div_cancel_right₀ _ hxm_ne))
    right_inv := fun p => Prod.ext rfl (Subtype.ext (div_mul_cancel₀ _ hxm_ne))
    map_add' := fun x y => Prod.ext rfl (Subtype.ext (by
      change (x.1.snd + y.1.snd) * (ratX k) ^ halfDegCeil g = _
      exact add_mul _ _ _))
    map_smul' := fun a z => Prod.ext
      (Subtype.ext (congrArg QuadExt.fst (hsmul a z)))
      (Subtype.ext (by
        change (a • z : hyperInfSubalgebra g).1.snd * (ratX k) ^ halfDegCeil g =
          a.1 * (z.1.snd * (ratX k) ^ halfDegCeil g)
        rw [congrArg QuadExt.snd (hsmul a z), mul_assoc])) }⟩, ?_⟩
  let gen : hyperInfSubalgebra g := ⟨⟨0, ((ratX k) ^ halfDegCeil g)⁻¹⟩, zero_mem _, by
    rw [inv_mul_cancel₀ hxm_ne]; exact one_mem _⟩
  let φ : (p1InfRing k)[X] →ₐ[p1InfRing k] hyperInfSubalgebra g := Polynomial.aeval gen
  have hsurj : Function.Surjective φ := fun z =>
    ⟨Polynomial.C ⟨z.1.fst, z.2.1⟩ + Polynomial.C ⟨z.1.snd * (ratX k) ^ halfDegCeil g, z.2.2⟩ * Polynomial.X,
      Subtype.ext (by
        dsimp only [φ]
        rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
          Subalgebra.coe_add, Subalgebra.coe_mul]
        change (f ⟨z.1.fst, z.2.1⟩ : HyperCurveField g) +
            (f ⟨z.1.snd * (ratX k) ^ halfDegCeil g, z.2.2⟩ : HyperCurveField g) *
              ⟨0, ((ratX k) ^ halfDegCeil g)⁻¹⟩ = z.1
        rw [hf, hf]
        apply QuadExt.ext
        · simp only [quadExt_add_fst, quadExt_mul_fst, mul_zero, zero_mul, add_zero]
        · rw [quadExt_add_snd, quadExt_mul_snd, zero_mul, add_zero, zero_add,
            mul_assoc, mul_inv_cancel₀ hxm_ne, mul_one])⟩
  have hker : RingHom.ker φ.toRingHom =
      Ideal.span {Polynomial.X ^ 2 - Polynomial.C (polyEquivP1InfRing k (hyperellipticInfPoly g))} := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    let q : (p1InfRing k)[X] := Polynomial.X ^ 2 - Polynomial.C (polyEquivP1InfRing k (hyperellipticInfPoly g))
    have hqm : q.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
    have hq_deg : q.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
    have hq_ne_one : q ≠ 1 := fun h1 => by
      have hd := congrArg Polynomial.natDegree h1
      rw [hq_deg, Polynomial.natDegree_one] at hd
      omega
    have hq0 : φ q = 0 := Subtype.ext (by
      have hfg : ((polyEquivP1InfRing k (hyperellipticInfPoly g) : p1InfRing k) : RatFunc k) =
          ((ratX k)⁻¹) ^ (2 * halfDegCeil g) * fRat 1 g := by
        rw [polyEquivP1InfRing_coe_eq, hyperellipticInfPoly_eval_inv]
      dsimp only [φ, q]
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sq,
        Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_zero]
      change (⟨0, ((ratX k) ^ halfDegCeil g)⁻¹⟩ : HyperCurveField g) * ⟨0, ((ratX k) ^ halfDegCeil g)⁻¹⟩ -
          (f (polyEquivP1InfRing k (hyperellipticInfPoly g)) : HyperCurveField g) = 0
      rw [hf]
      apply QuadExt.ext
      · rw [quadExt_sub_fst, quadExt_mul_fst, mul_zero, zero_add, hfg, inv_pow,
          show (ratX k) ^ (2 * halfDegCeil g) = (ratX k) ^ halfDegCeil g * (ratX k) ^ halfDegCeil g by
            rw [← pow_add, two_mul], mul_inv]
        change fRat 1 g * ((ratX k) ^ halfDegCeil g)⁻¹ * ((ratX k) ^ halfDegCeil g)⁻¹ -
            (((ratX k) ^ halfDegCeil g)⁻¹ * ((ratX k) ^ halfDegCeil g)⁻¹) * fRat 1 g = 0
        ring
      · rw [quadExt_sub_snd, quadExt_mul_snd, zero_mul, mul_zero, add_zero, sub_self]; rfl)
    constructor
    · intro hp0
      have hdiv : p %ₘ q + q * (p /ₘ q) = p := Polynomial.modByMonic_add_div p q
      have hr_deg : (p %ₘ q).natDegree < 2 := by
        have := Polynomial.natDegree_modByMonic_lt p hqm hq_ne_one
        rwa [hq_deg] at this
      have hr_eq : p %ₘ q = Polynomial.C ((p %ₘ q).coeff 0) + Polynomial.C ((p %ₘ q).coeff 1) * Polynomial.X := by
        simpa [Finset.sum_range_succ, Finset.sum_range_zero] using
          Polynomial.as_sum_range_C_mul_X_pow' (p %ₘ q) hr_deg
      have hr0 : φ (p %ₘ q) = 0 := by
        have := congrArg φ hdiv; rw [map_add, map_mul, hq0, zero_mul, add_zero] at this; exact this.trans hp0
      rw [hr_eq, map_add, map_mul] at hr0
      dsimp only [φ] at hr0
      rw [Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X] at hr0
      have hr0' : ((f ((p %ₘ q).coeff 0) : HyperCurveField g) +
          (f ((p %ₘ q).coeff 1) : HyperCurveField g) * ⟨0, ((ratX k) ^ halfDegCeil g)⁻¹⟩) = 0 := by
        have h := congrArg Subtype.val hr0
        rwa [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_zero] at h
      rw [hf, hf] at hr0'
      have hc0 : (p %ₘ q).coeff 0 = 0 := Subtype.ext (by
        have h0 := congrArg QuadExt.fst hr0'
        simp only [quadExt_add_fst, quadExt_mul_fst, quadExt_zero_fst, mul_zero, zero_mul, add_zero] at h0
        exact h0)
      have hc1 : (p %ₘ q).coeff 1 = 0 := Subtype.ext (by
        have h1 := congrArg QuadExt.snd hr0'
        rw [quadExt_add_snd, quadExt_mul_snd, quadExt_zero_snd, zero_mul, add_zero, zero_add] at h1
        exact (mul_eq_zero.mp h1).resolve_right (inv_ne_zero hxm_ne))
      rw [hc0, hc1, map_zero, zero_mul, add_zero] at hr_eq
      rw [hr_eq, zero_add] at hdiv
      exact ⟨p /ₘ q, hdiv.symm⟩
    · rintro ⟨s, rfl⟩; change φ (q * s) = 0; rw [map_mul, hq0, zero_mul]
  exact Algebra.FinitePresentation.of_surjective hsurj
    (by rw [hker]; exact Submodule.fg_span_singleton _)

private lemma hyperCoverChartHom_module_props (g : k[X]) (hg_mon : g.Monic) (hg_sep : g.Separable)
    (hg_deg : 1 ≤ g.natDegree) (b : ULift.{u} Bool) :
    let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
    let DC := smoothHyperellipticGlueData g hg_mon hg_sep hg_deg
    let DP := p1GlueData k
    let _ : Algebra (DP.A b) (DC.A b) := (hyperCoverChartHom g hg_mon hg_sep hg_deg b).toAlgebra
    Nonempty (DC.A b ≃ₗ[DP.A b] DP.A b × DP.A b) ∧ Algebra.FinitePresentation (DP.A b) (DC.A b) := by
  rcases b with ⟨_ | _⟩
  · exact hyperA1_module_props g (hyperCoverChartHom g hg_mon hg_sep hg_deg ⟨false⟩) (fun _ => rfl)
  · exact hyperInf_module_props g (hyperCoverChartHom g hg_mon hg_sep hg_deg ⟨true⟩) (fun _ => rfl)

set_option backward.isDefEq.respectTransparency false in
lemma smoothHyperellipticGlueCover_properties (g : k[X]) (hg_mon : g.Monic) (hg_sep : g.Separable)
    (hg_deg : 1 ≤ g.natDegree) :
    let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
    let π := smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg
    IsFinite π ∧ Flat π ∧ LocallyOfFinitePresentation π ∧
      ∀ y : (p1GlueData k).glued, π.finrank y = 2 := by
  let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
  let DC := smoothHyperellipticGlueData g hg_mon hg_sep hg_deg
  let DP := p1GlueData k
  let π := smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg
  have hfin : IsFinite π := by
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite) DP.toSchemeGlueData.openCover]
    intro (b : ULift.{u} Bool)
    dsimp only [Scheme.Cover.pullbackHom]
    change IsFinite (pullback.snd π (DP.ι b))
    have hpb := isPullback_chart_smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg b
    let e_pb := hpb.isoPullback
    have hfac : e_pb.hom ≫ pullback.snd π (DP.ι b) =
        Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg b)) := hpb.isoPullback_hom_snd
    rw [← MorphismProperty.cancel_left_of_respectsIso @IsFinite e_pb.hom, hfac, IsFinite.SpecMap_iff]
    let _ : Algebra (DP.A b) (DC.A b) := (hyperCoverChartHom g hg_mon hg_sep hg_deg b).toAlgebra
    obtain ⟨⟨eLin⟩, _⟩ := hyperCoverChartHom_module_props g hg_mon hg_sep hg_deg b
    change (algebraMap (DP.A b) (DC.A b)).Finite
    exact RingHom.finite_algebraMap.mpr (Module.Finite.equiv eLin.symm)
  have hflat : Flat π := by
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @Flat) DP.toSchemeGlueData.openCover]
    intro (b : ULift.{u} Bool)
    dsimp only [Scheme.Cover.pullbackHom]
    change Flat (pullback.snd π (DP.ι b))
    have hpb := isPullback_chart_smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg b
    let e_pb := hpb.isoPullback
    have hfac : e_pb.hom ≫ pullback.snd π (DP.ι b) =
        Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg b)) := hpb.isoPullback_hom_snd
    rw [← MorphismProperty.cancel_left_of_respectsIso @Flat e_pb.hom, hfac, Flat.SpecMap_iff]
    let _ : Algebra (DP.A b) (DC.A b) := (hyperCoverChartHom g hg_mon hg_sep hg_deg b).toAlgebra
    obtain ⟨⟨eLin⟩, _⟩ := hyperCoverChartHom_module_props g hg_mon hg_sep hg_deg b
    change (algebraMap (DP.A b) (DC.A b)).Flat
    exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_linearEquiv eLin)
  have hlfp : LocallyOfFinitePresentation π := by
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @LocallyOfFinitePresentation) DP.toSchemeGlueData.openCover]
    intro (b : ULift.{u} Bool)
    dsimp only [Scheme.Cover.pullbackHom]
    change LocallyOfFinitePresentation (pullback.snd π (DP.ι b))
    have hpb := isPullback_chart_smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg b
    let e_pb := hpb.isoPullback
    have hfac : e_pb.hom ≫ pullback.snd π (DP.ι b) =
        Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg b)) := hpb.isoPullback_hom_snd
    rw [← MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation e_pb.hom, hfac,
      LocallyOfFinitePresentation.SpecMap_iff]
    let _ : Algebra (DP.A b) (DC.A b) := (hyperCoverChartHom g hg_mon hg_sep hg_deg b).toAlgebra
    obtain ⟨_, hfp⟩ := hyperCoverChartHom_module_props g hg_mon hg_sep hg_deg b
    change (algebraMap (DP.A b) (DC.A b)).FinitePresentation
    exact RingHom.finitePresentation_algebraMap.mpr hfp
  have _ : IsFinite π := hfin
  have _ : Flat π := hflat
  have _ : LocallyOfFinitePresentation π := hlfp
  refine ⟨hfin, hflat, hlfp, fun y => ?_⟩
  let y₀ : DP.glued := (DP.ι ⟨false⟩) ⟨⊥, Ideal.isPrime_bot⟩
  have hconst : π.finrank y = π.finrank y₀ :=
    (Scheme.Hom.isLocallyConstant_finrank π).apply_eq_of_isPreconnected
      (isPreconnected_univ : _root_.IsPreconnected (Set.univ : Set DP.glued)) trivial trivial
  rw [hconst]
  have hpb0 := isPullback_chart_smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg ⟨false⟩
  rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb0]
  let _ : Algebra (DP.A ⟨false⟩) (DC.A ⟨false⟩) := (hyperCoverChartHom g hg_mon hg_sep hg_deg ⟨false⟩).toAlgebra
  obtain ⟨⟨eLin⟩, _⟩ := hyperCoverChartHom_module_props g hg_mon hg_sep hg_deg ⟨false⟩
  have _ : Module.Finite (DP.A ⟨false⟩) (DC.A ⟨false⟩) := Module.Finite.equiv eLin.symm
  have _ : Module.Flat (DP.A ⟨false⟩) (DC.A ⟨false⟩) := Module.Flat.of_linearEquiv eLin
  have _ : Nontrivial (DP.A ⟨false⟩) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  change (Spec.map (CommRingCat.ofHom (algebraMap (DP.A ⟨false⟩) (DC.A ⟨false⟩)))).finrank ⟨⊥, Ideal.isPrime_bot⟩ = 2
  rw [Scheme.Hom.finrank_SpecMap_algebraMap (DP.A ⟨false⟩) (DC.A ⟨false⟩),
    Module.rankAtStalk_eq_of_equiv eLin,
    Module.rankAtStalk_prod (DP.A ⟨false⟩) (DP.A ⟨false⟩),
    Pi.add_apply, Module.rankAtStalk_self, Pi.one_apply]
  rfl

end SmoothHyperellipticGluing

end SimplyBranched.Conductors.DDMM
