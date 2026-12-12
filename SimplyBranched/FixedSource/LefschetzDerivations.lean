/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.FixedSource.CurveFoundations
public import SimplyBranched.FixedSource.IncidenceVariety
public import SimplyBranched.FixedSource.LefschetzSection
public import SimplyBranched.PadicTopology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Cover.Directed
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sets.Closeds
public import StacksFrontier.AlgebraicGeometry.Ample.NonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Charts
public import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Generation
public import StacksFrontier.AlgebraicGeometry.GrassmannianScheme.ChartMatrix
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.DedekindBase
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseFiber
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseMorphism
public import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.FibrewiseCriterion
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.FiniteIffQuasiFinite
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.StalkDimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.Normal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.OpenLocus
public import StacksFrontier.AlgebraicGeometry.ProjectiveCurve.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.BaseChange
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.StandardAffineChart
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.CrossMultiplication
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Grassmannian
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OverBase
public import StacksFrontier.AlgebraicGeometry.Recovery27.GrassmannianScheme
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Pullback
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections
public import StacksFrontier.AlgebraicGeometry.Variety.MiracleFlatEtale
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedIrreducible
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
public import StacksFrontier.NumberTheory.Drinfeld.CurveFunctionField
public import StacksFrontier.RingTheory.Kaehler.Separable
public import StacksFrontier.RingTheory.TranscendenceDegree.FractionRing
public import StacksFrontier.Topology.Dimension.DimensionLEOne
public import StacksFrontier.Topology.Dimension.LocalKrullDim

/-! ## Lefschetz pencil existence: derivations, uniformizer ratios, and field specialization -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry Stacks.ProjectiveSpaceModuli Stacks.ProjectiveFromSections Stacks.Ample
open scoped Cardinal TensorProduct

universe u

namespace SimplyBranched

section LefschetzDerivations

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

private def DualLiftTarget (R : Type u) : Type u := DualNumber R

private instance {R : Type u} [CommRing R] : CommRing (DualLiftTarget R) :=
  inferInstanceAs (CommRing (DualNumber R))

private def dualLiftEquiv (R : Type u) [CommRing R] : DualLiftTarget R ≃+* DualNumber R :=
  RingEquiv.refl _

/-- Every transcendence-degree-1 extension `F / k` in characteristic `0` with transcendence basis
`{t}` admits a `k`-derivation `F →ₐ[k] DualNumber F` with `D(t) = 1`. -/
lemma exists_derivation_of_trdeg_one {k F : Type u} [Field k] [Field F] [CharZero k]
    [Algebra k F] (t : F) (ht_trans : Transcendental k t)
    (ht_alg : Algebra.IsAlgebraic (IntermediateField.adjoin k {t}) F) :
    ∃ liftD : F →ₐ[k] DualNumber F,
      (∀ z : F, (liftD z).fst = z) ∧ (liftD t).snd = 1 := by
  let K₁ := IntermediateField.adjoin k {t}
  let ψ_poly : Polynomial k →ₐ[k] DualNumber F :=
    Polynomial.aeval (TrivSqZeroExt.inl t + TrivSqZeroExt.inr 1 : DualNumber F)
  let fst_ring : DualNumber F →+* F :=
    { toFun := TrivSqZeroExt.fst
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  let fst_alg_k : DualNumber F →ₐ[k] F :=
    { toRingHom := fst_ring
      commutes' := fun c => rfl }
  have hfst_poly : ∀ p : Polynomial k, (ψ_poly p).fst = Polynomial.aeval t p := fun p => by
    have hcomp : fst_alg_k.comp ψ_poly = Polynomial.aeval t := by
      apply Polynomial.algHom_ext
      rw [AlgHom.comp_apply, Polynomial.aeval_X, Polynomial.aeval_X]
      change TrivSqZeroExt.fst (TrivSqZeroExt.inl t + TrivSqZeroExt.inr 1) = t
      rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    exact AlgHom.congr_fun hcomp p
  have hψ_unit : ∀ p : Polynomial k, p ≠ 0 → IsUnit (ψ_poly p) := fun p hp => by
    have hne : (ψ_poly p).fst ≠ 0 := by
      rw [hfst_poly p]
      intro h0
      exact ht_trans ⟨p, hp, h0⟩
    refine isUnit_iff_exists_inv.mpr ⟨TrivSqZeroExt.inl (ψ_poly p).fst⁻¹ +
      TrivSqZeroExt.inr (-(ψ_poly p).fst⁻¹ * (ψ_poly p).fst⁻¹ * (ψ_poly p).snd), ?_⟩
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero]
      exact mul_inv_cancel₀ hne
    · rw [TrivSqZeroExt.snd_one, DualNumber.snd_mul]
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      field_simp [hne]
      ring
  let L_rat : IntermediateField k F :=
    { carrier := { z | ∃ a b : Polynomial k, b ≠ 0 ∧ z = Polynomial.aeval t a / Polynomial.aeval t b }
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        have hb₁' : Polynomial.aeval t b₁ ≠ 0 := fun h0 => ht_trans ⟨b₁, hb₁, h0⟩
        have hb₂' : Polynomial.aeval t b₂ ≠ 0 := fun h0 => ht_trans ⟨b₂, hb₂, h0⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        simp only [map_add, map_mul]
        field_simp [hb₁', hb₂']
      mul_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        simp only [map_mul]
        ring
      inv_mem' := by
        rintro z ⟨a, b, hb, rfl⟩
        by_cases ha : a = 0
        · subst ha; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨b, a, ha, by simp [inv_div]⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩ }
  have hK₁_le : K₁ ≤ L_rat := IntermediateField.adjoin_le_iff.mpr fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  have h_rep : ∀ z : K₁, ∃ ab : Polynomial k × Polynomial k,
      ab.2 ≠ 0 ∧ z.1 * Polynomial.aeval t ab.2 = Polynomial.aeval t ab.1 := fun z => by
    obtain ⟨a, b, hb, hzeq⟩ := hK₁_le z.2
    have hb' : Polynomial.aeval t b ≠ 0 := fun h0 => ht_trans ⟨b, hb, h0⟩
    refine ⟨(a, b), hb, ?_⟩
    rw [hzeq, div_mul_cancel₀ _ hb']
  have h_welldef : ∀ {a₁ b₁ a₂ b₂ : Polynomial k} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
      (h : Polynomial.aeval t a₁ * Polynomial.aeval t b₂ = Polynomial.aeval t a₂ * Polynomial.aeval t b₁),
      ψ_poly a₁ * ↑(hψ_unit b₁ hb₁).unit⁻¹ = ψ_poly a₂ * ↑(hψ_unit b₂ hb₂).unit⁻¹ := by
    intro a₁ b₁ a₂ b₂ hb₁ hb₂ h
    have hpoly : a₁ * b₂ = a₂ * b₁ := by
      rw [← sub_eq_zero]
      by_contra hne
      apply ht_trans ⟨a₁ * b₂ - a₂ * b₁, hne, ?_⟩
      simp only [map_sub, map_mul]
      exact sub_eq_zero.mpr h
    have hψ_eq := congrArg ψ_poly hpoly
    rw [map_mul, map_mul] at hψ_eq
    apply (hψ_unit b₁ hb₁).mul_right_cancel
    apply (hψ_unit b₂ hb₂).mul_right_cancel
    calc
      ψ_poly a₁ * ↑(hψ_unit b₁ hb₁).unit⁻¹ * ψ_poly b₁ * ψ_poly b₂
          = ψ_poly a₁ * (↑(hψ_unit b₁ hb₁).unit⁻¹ * ψ_poly b₁) * ψ_poly b₂ := by ring
      _ = ψ_poly a₁ * ψ_poly b₂ := by rw [(hψ_unit b₁ hb₁).val_inv_mul, mul_one]
      _ = ψ_poly a₂ * ψ_poly b₁ := hψ_eq
      _ = ψ_poly a₂ * (↑(hψ_unit b₂ hb₂).unit⁻¹ * ψ_poly b₂) * ψ_poly b₁ := by
        rw [(hψ_unit b₂ hb₂).val_inv_mul, mul_one]
      _ = ψ_poly a₂ * ↑(hψ_unit b₂ hb₂).unit⁻¹ * ψ_poly b₁ * ψ_poly b₂ := by ring
  let ψ_K₁_fun : K₁ → DualNumber F := fun z =>
    ψ_poly (h_rep z).choose.1 * ↑(hψ_unit (h_rep z).choose.2 (h_rep z).choose_spec.1).unit⁻¹
  have hψ_K₁_spec : ∀ (z : K₁) (a b : Polynomial k) (hb : b ≠ 0),
      z.1 * Polynomial.aeval t b = Polynomial.aeval t a →
      ψ_K₁_fun z = ψ_poly a * ↑(hψ_unit b hb).unit⁻¹ := fun z a b hb hz => by
    refine h_welldef (h_rep z).choose_spec.1 hb ?_
    have hz0 := (h_rep z).choose_spec.2
    calc
      Polynomial.aeval t (h_rep z).choose.1 * Polynomial.aeval t b
          = (z.1 * Polynomial.aeval t (h_rep z).choose.2) * Polynomial.aeval t b := by rw [← hz0]
      _ = (z.1 * Polynomial.aeval t b) * Polynomial.aeval t (h_rep z).choose.2 := by ring
      _ = Polynomial.aeval t a * Polynomial.aeval t (h_rep z).choose.2 := by rw [hz]
  let ψ_K₁ : K₁ →ₐ[k] DualNumber F :=
    { toFun := ψ_K₁_fun
      map_one' := by
        rw [hψ_K₁_spec 1 1 1 one_ne_zero (by simp)]
        simp [map_one]
      map_zero' := by
        rw [hψ_K₁_spec 0 0 1 one_ne_zero (by simp)]
        simp [map_zero]
      map_add' := fun x y => by
        obtain ⟨⟨a₁, b₁⟩, hb₁, h₁⟩ := h_rep x
        obtain ⟨⟨a₂, b₂⟩, hb₂, h₂⟩ := h_rep y
        rw [hψ_K₁_spec x a₁ b₁ hb₁ h₁, hψ_K₁_spec y a₂ b₂ hb₂ h₂,
          hψ_K₁_spec (x + y) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) (mul_ne_zero hb₁ hb₂) (by
            change (x.1 + y.1) * Polynomial.aeval t (b₁ * b₂) = _
            rw [map_add, map_mul, map_mul, map_mul]
            linear_combination (Polynomial.aeval t b₂) * h₁ + (Polynomial.aeval t b₁) * h₂)]
        apply (hψ_unit b₁ hb₁).mul_right_cancel
        apply (hψ_unit b₂ hb₂).mul_right_cancel
        have h12 : ψ_poly (b₁ * b₂) * ↑(hψ_unit (b₁ * b₂) (mul_ne_zero hb₁ hb₂)).unit⁻¹ = 1 :=
          (hψ_unit (b₁ * b₂) (mul_ne_zero hb₁ hb₂)).mul_val_inv
        have h12' : ψ_poly b₁ * ψ_poly b₂ * ↑(hψ_unit (b₁ * b₂) (mul_ne_zero hb₁ hb₂)).unit⁻¹ = 1 := by
          rw [← map_mul]; exact h12
        rw [show ψ_poly (a₁ * b₂ + a₂ * b₁) =
          ψ_poly a₁ * ψ_poly b₂ + ψ_poly a₂ * ψ_poly b₁ from by simp only [map_add, map_mul]]
        calc
          (ψ_poly a₁ * ψ_poly b₂ + ψ_poly a₂ * ψ_poly b₁) *
              ↑(hψ_unit (b₁ * b₂) (mul_ne_zero hb₁ hb₂)).unit⁻¹ * ψ_poly b₁ * ψ_poly b₂
              = (ψ_poly a₁ * ψ_poly b₂ + ψ_poly a₂ * ψ_poly b₁) *
                  (ψ_poly b₁ * ψ_poly b₂ * ↑(hψ_unit (b₁ * b₂) (mul_ne_zero hb₁ hb₂)).unit⁻¹) := by
                ring
          _ = ψ_poly a₁ * ψ_poly b₂ + ψ_poly a₂ * ψ_poly b₁ := by rw [h12', mul_one]
          _ = ψ_poly a₁ * (↑(hψ_unit b₁ hb₁).unit⁻¹ * ψ_poly b₁) * ψ_poly b₂ +
                ψ_poly a₂ * (↑(hψ_unit b₂ hb₂).unit⁻¹ * ψ_poly b₂) * ψ_poly b₁ := by
              rw [(hψ_unit b₁ hb₁).val_inv_mul, (hψ_unit b₂ hb₂).val_inv_mul, mul_one, mul_one]
          _ = (ψ_poly a₁ * ↑(hψ_unit b₁ hb₁).unit⁻¹ +
                ψ_poly a₂ * ↑(hψ_unit b₂ hb₂).unit⁻¹) * ψ_poly b₁ * ψ_poly b₂ := by ring
      map_mul' := fun x y => by
        obtain ⟨⟨a₁, b₁⟩, hb₁, h₁⟩ := h_rep x
        obtain ⟨⟨a₂, b₂⟩, hb₂, h₂⟩ := h_rep y
        rw [hψ_K₁_spec x a₁ b₁ hb₁ h₁, hψ_K₁_spec y a₂ b₂ hb₂ h₂,
          hψ_K₁_spec (x * y) (a₁ * a₂) (b₁ * b₂) (mul_ne_zero hb₁ hb₂) (by
            change (x.1 * y.1) * Polynomial.aeval t (b₁ * b₂) = _
            rw [map_mul, map_mul]
            calc
              x.1 * y.1 * (Polynomial.aeval t b₁ * Polynomial.aeval t b₂)
                  = (x.1 * Polynomial.aeval t b₁) * (y.1 * Polynomial.aeval t b₂) := by ring
              _ = Polynomial.aeval t a₁ * Polynomial.aeval t a₂ := by rw [h₁, h₂])]
        apply (hψ_unit b₁ hb₁).mul_right_cancel
        apply (hψ_unit b₂ hb₂).mul_right_cancel
        have h12 : ψ_poly (b₁ * b₂) * ↑(hψ_unit (b₁ * b₂) (mul_ne_zero hb₁ hb₂)).unit⁻¹ = 1 :=
          (hψ_unit (b₁ * b₂) (mul_ne_zero hb₁ hb₂)).mul_val_inv
        have h12' : ψ_poly b₁ * ψ_poly b₂ * ↑(hψ_unit (b₁ * b₂) (mul_ne_zero hb₁ hb₂)).unit⁻¹ = 1 := by
          rw [← map_mul]; exact h12
        rw [show ψ_poly (a₁ * a₂) = ψ_poly a₁ * ψ_poly a₂ from map_mul _ _ _]
        calc
          ψ_poly a₁ * ψ_poly a₂ * ↑(hψ_unit (b₁ * b₂) (mul_ne_zero hb₁ hb₂)).unit⁻¹ *
              ψ_poly b₁ * ψ_poly b₂
              = ψ_poly a₁ * ψ_poly a₂ *
                  (ψ_poly b₁ * ψ_poly b₂ * ↑(hψ_unit (b₁ * b₂) (mul_ne_zero hb₁ hb₂)).unit⁻¹) := by
                ring
          _ = ψ_poly a₁ * ψ_poly a₂ := by rw [h12', mul_one]
          _ = ψ_poly a₁ * (↑(hψ_unit b₁ hb₁).unit⁻¹ * ψ_poly b₁) *
                (ψ_poly a₂ * (↑(hψ_unit b₂ hb₂).unit⁻¹ * ψ_poly b₂)) := by
              rw [(hψ_unit b₁ hb₁).val_inv_mul, (hψ_unit b₂ hb₂).val_inv_mul, mul_one, mul_one]
          _ = ψ_poly a₁ * ↑(hψ_unit b₁ hb₁).unit⁻¹ * (ψ_poly a₂ * ↑(hψ_unit b₂ hb₂).unit⁻¹) *
                ψ_poly b₁ * ψ_poly b₂ := by ring
      commutes' := fun c => by
        rw [hψ_K₁_spec (algebraMap k K₁ c) (Polynomial.C c) 1 one_ne_zero (by simp)]
        have h1_inv : (↑(hψ_unit 1 one_ne_zero).unit⁻¹ : DualNumber F) = 1 := by
          apply (hψ_unit 1 one_ne_zero).mul_left_cancel
          rw [(hψ_unit 1 one_ne_zero).mul_val_inv, mul_one, map_one]
        rw [h1_inv, mul_one, ← Polynomial.algebraMap_eq, AlgHom.commutes] }
  have hfst_K₁ : ∀ z : K₁, (ψ_K₁ z).fst = z.1 := fun z => by
    obtain ⟨⟨a, b⟩, hb, hz⟩ := h_rep z
    have h1 := hψ_K₁_spec z a b hb hz
    have hmul : ψ_K₁ z * ψ_poly b = ψ_poly a := by
      change ψ_K₁_fun z * ψ_poly b = ψ_poly a
      rw [h1, mul_assoc, (hψ_unit b hb).val_inv_mul, mul_one]
    have hfst_mul := congrArg TrivSqZeroExt.fst hmul
    change (ψ_K₁ z).fst * (ψ_poly b).fst = (ψ_poly a).fst at hfst_mul
    rw [hfst_poly a, hfst_poly b, ← hz] at hfst_mul
    have hb0 : Polynomial.aeval t b ≠ 0 := fun h0 => ht_trans ⟨b, hb, h0⟩
    exact mul_right_cancel₀ hb0 hfst_mul
  let ψ_K₁' : K₁ →+* DualLiftTarget F := (dualLiftEquiv F).symm.toRingHom.comp ψ_K₁.toRingHom
  let _ : Algebra K₁ (DualLiftTarget F) := ψ_K₁'.toAlgebra
  let fstAlg : DualLiftTarget F →ₐ[K₁] F :=
    { toRingHom := fst_ring.comp (dualLiftEquiv F).toRingHom
      commutes' := fun z => hfst_K₁ z }
  let I : Ideal (DualLiftTarget F) := RingHom.ker fstAlg.toRingHom
  have hI : I ^ 2 = ⊥ := by
    rw [sq, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    rw [Ideal.mem_bot]
    change TrivSqZeroExt.fst (dualLiftEquiv F a) = 0 at ha
    change TrivSqZeroExt.fst (dualLiftEquiv F b) = 0 at hb
    apply (dualLiftEquiv F).injective
    rw [map_mul, map_zero]
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_zero, ha, zero_mul]
    · rw [DualNumber.snd_mul, TrivSqZeroExt.snd_zero, ha, hb, zero_mul, mul_zero, add_zero]
  let e_quot : (DualLiftTarget F ⧸ I) ≃ₐ[K₁] F :=
    Ideal.quotientKerAlgEquivOfSurjective (f := fstAlg) fun y =>
      ⟨(dualLiftEquiv F).symm (TrivSqZeroExt.inl y), rfl⟩
  have _ : CharZero K₁ := charZero_of_injective_algebraMap (RingHom.injective (algebraMap k K₁))
  have _ : Algebra.IsIntegral K₁ F := ⟨fun z => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral⟩
  have _ : Algebra.IsSeparable K₁ F := inferInstance
  have _ : Algebra.FormallyEtale K₁ F := Algebra.FormallyEtale.of_isSeparable K₁ F
  obtain ⟨liftD_K₁, hlift⟩ := (Algebra.FormallyEtale.comp_bijective K₁ F I hI).2
    e_quot.symm.toAlgHom
  let liftD : F →ₐ[k] DualNumber F :=
    { toRingHom := (dualLiftEquiv F).toRingHom.comp liftD_K₁.toRingHom
      commutes' := fun c => by
        have hc := liftD_K₁.commutes (algebraMap k K₁ c)
        have h1 := congrArg (dualLiftEquiv F) hc
        change (dualLiftEquiv F) (liftD_K₁ (algebraMap k F c)) = ψ_K₁ (algebraMap k K₁ c) at h1
        exact h1.trans (ψ_K₁.commutes c) }
  refine ⟨liftD, fun z => ?_, ?_⟩
  · have hq := AlgHom.congr_fun hlift z
    have he := congrArg e_quot hq
    change e_quot (Ideal.Quotient.mk I (liftD_K₁ z)) = e_quot (e_quot.symm z) at he
    rw [e_quot.apply_symm_apply] at he
    exact he
  · let tK : K₁ := ⟨t, IntermediateField.mem_adjoin_simple_self k t⟩
    have hcomp : liftD_K₁ tK.1 = algebraMap K₁ (DualLiftTarget F) tK := liftD_K₁.commutes tK
    have hcomp' := congrArg (dualLiftEquiv F) hcomp
    change liftD t = ψ_K₁_fun tK at hcomp'
    rw [hcomp', hψ_K₁_spec tK Polynomial.X 1 one_ne_zero (by simp [tK])]
    have h1_inv : (↑(hψ_unit 1 one_ne_zero).unit⁻¹ : DualNumber F) = 1 := by
      apply (hψ_unit 1 one_ne_zero).mul_right_cancel
      rw [(hψ_unit 1 one_ne_zero).val_inv_mul, one_mul, map_one]
    rw [h1_inv, mul_one]
    dsimp [ψ_poly]
    rw [Polynomial.aeval_X, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add]

/-- Two `k`-algebra lifts `F →ₐ[k] DualNumber B` of `p : F →ₐ[k] B` over a transcendence-degree-1
characteristic-`0` extension `F / k(t)` coincide once they agree on `t`. -/
lemma derivation_lift_unique {k F B : Type u} [Field k] [Field F] [Field B] [CharZero k]
    [Algebra k F] [Algebra k B] (t : F) (ht_trans : Transcendental k t)
    (ht_alg : Algebra.IsAlgebraic (IntermediateField.adjoin k {t}) F)
    (p : F →ₐ[k] B) (f₁ f₂ : F →ₐ[k] DualNumber B)
    (hf₁ : ∀ z, (f₁ z).fst = p z) (hf₂ : ∀ z, (f₂ z).fst = p z) (ht_eq : f₁ t = f₂ t) :
    f₁ = f₂ := by
  let K₁ := IntermediateField.adjoin k {t}
  have hK₁_eq : ∀ z ∈ K₁, f₁ z = f₂ z := fun z hz => by
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ht_eq
    | algebraMap c => rw [f₁.commutes, f₂.commutes]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
    | inv x _ hx =>
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hne : (f₁ x).fst ≠ 0 := by
          rw [hf₁ x]; exact map_ne_zero_iff p (RingHom.injective p.toRingHom) |>.mpr hx0
        have hu : IsUnit (f₁ x) := by
          refine isUnit_iff_exists_inv.mpr ⟨TrivSqZeroExt.inl (f₁ x).fst⁻¹ +
            TrivSqZeroExt.inr (-(f₁ x).fst⁻¹ * (f₁ x).fst⁻¹ * (f₁ x).snd), ?_⟩
          apply TrivSqZeroExt.ext
          · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
              TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_one]
            exact mul_inv_cancel₀ hne
          · rw [TrivSqZeroExt.snd_one, DualNumber.snd_mul]
            simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
              add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
              zero_add]
            field_simp [hne]; ring
        apply hu.mul_right_cancel
        rw [← map_mul, inv_mul_cancel₀ hx0, map_one, hx, ← map_mul, inv_mul_cancel₀ hx0, map_one]
  let _ : Algebra K₁ (DualNumber B) := (f₁.toRingHom.comp K₁.val.toRingHom).toAlgebra
  let _ : Algebra K₁ B := (p.toRingHom.comp K₁.val.toRingHom).toAlgebra
  let g₁ : F →ₐ[K₁] DualNumber B :=
    { toRingHom := f₁.toRingHom
      commutes' := fun _ => rfl }
  let g₂ : F →ₐ[K₁] DualNumber B :=
    { toRingHom := f₂.toRingHom
      commutes' := fun z => (hK₁_eq z.1 z.2).symm }
  let fst_ring : DualNumber B →+* B :=
    { toFun := TrivSqZeroExt.fst
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  let fstAlg : DualNumber B →ₐ[K₁] B :=
    { toRingHom := fst_ring
      commutes' := fun z => hf₁ z.1 }
  let I : Ideal (DualNumber B) := RingHom.ker fstAlg.toRingHom
  have hI : I ^ 2 = ⊥ := by
    rw [sq, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    rw [Ideal.mem_bot]
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_zero, ha, zero_mul]
    · rw [DualNumber.snd_mul, TrivSqZeroExt.snd_zero, ha, hb, zero_mul, mul_zero, add_zero]
  have _ : CharZero K₁ := charZero_of_injective_algebraMap (RingHom.injective (algebraMap k K₁))
  have _ : Algebra.IsIntegral K₁ F := ⟨fun z => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral⟩
  have _ : Algebra.IsSeparable K₁ F := inferInstance
  have _ : Algebra.FormallyEtale K₁ F := Algebra.FormallyEtale.of_isSeparable K₁ F
  have _ : Algebra.FormallyUnramified K₁ F := inferInstance
  have hg_eq : g₁ = g₂ := Algebra.FormallyUnramified.comp_injective I hI (by
    ext z
    apply Ideal.Quotient.eq.mpr
    change fstAlg (g₁ z - g₂ z) = 0
    rw [map_sub]
    change (f₁ z).fst - (f₂ z).fst = 0
    rw [hf₁ z, hf₂ z, sub_self])
  exact AlgHom.ext fun z => AlgHom.congr_fun hg_eq z

private lemma isAlgClosed_residueField_surjective {K : Type u} [Field K] [IsAlgClosed K]
    (C : SmoothCurve K) (z : C.toScheme) (hz_ne : z ≠ genericPoint C.toScheme)
    {U : C.toScheme.Opens} (hU : IsAffineOpen U) (hzU : z ∈ U) :
    let A := Γ(C.toScheme, U)
    let S_z := C.toScheme.presheaf.stalk z
    let _ : Algebra K A :=
      ((C.str.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom).toAlgebra
    let _ : Algebra A S_z := C.toScheme.presheaf.algebra_section_stalk ⟨z, hzU⟩
    let _ : Algebra K S_z := ((algebraMap A S_z).comp (algebraMap K A)).toAlgebra
    let _ : Algebra K (C.toScheme.residueField z) :=
      ((C.toScheme.residue z).hom.comp ((algebraMap A S_z).comp (algebraMap K A))).toAlgebra
    Function.Surjective (algebraMap K (C.toScheme.residueField z)) := by
  intro A S_z _ _ _ _ w
  have hcl_z : IsClosed ({z} : Set C.toScheme) :=
    (isClosed_and_isDVR_stalk_of_ne_genericPoint C z hz_ne).1
  have _ : LocallyOfFiniteType C.str := by
    have _ : Smooth C.str := SmoothOfRelativeDimension.smooth 1 _
    infer_instance
  have hft_KA : Algebra.FiniteType K A := by
    have hft_C : (C.str.appLE ⊤ U le_top).hom.FiniteType :=
      HasRingHomProperty.appLE @LocallyOfFiniteType C.str inferInstance ⟨⊤, isAffineOpen_top _⟩
        ⟨U, hU⟩ le_top
    have hft_iso : (Scheme.ΓSpecIso (.of K)).inv.hom.FiniteType :=
      RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.surjective
    exact RingHom.finiteType_algebraMap.mp (hft_C.comp hft_iso)
  let pz := hU.primeIdealOf ⟨z, hzU⟩
  have hpz_max : pz.asIdeal.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨z, hzU⟩ hcl_z
  let Qz := A ⧸ pz.asIdeal
  let _ : Algebra K Qz := Ideal.Quotient.algebra K
  let _ : Field Qz := Ideal.Quotient.field pz.asIdeal
  have _ : Algebra.FiniteType K Qz := Algebra.FiniteType.of_surjective _
    (Ideal.Quotient.mkₐ_surjective K pz.asIdeal)
  have _ : Module.Finite K Qz := finite_of_finite_type_of_isJacobsonRing K Qz
  have _ : Algebra.IsIntegral K Qz := Algebra.IsIntegral.of_finite K Qz
  have hbij_Qz : Function.Bijective (algebraMap K Qz) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := Qz)
  have hloc_z : IsLocalization.AtPrime S_z pz.asIdeal := hU.isLocalization_stalk ⟨z, hzU⟩
  obtain ⟨s, hs⟩ := IsLocalRing.residue_surjective (R := S_z) w
  obtain ⟨⟨a, b⟩, hs_mk⟩ := IsLocalization.mk'_surjective pz.asIdeal.primeCompl s
  dsimp only at hs_mk
  have hb_ne : Ideal.Quotient.mk pz.asIdeal b.1 ≠ 0 :=
    fun h0 => b.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨ca, hca⟩ := hbij_Qz.2 (Ideal.Quotient.mk pz.asIdeal a)
  obtain ⟨cb, hcb⟩ := hbij_Qz.2 (Ideal.Quotient.mk pz.asIdeal b.1)
  have hcb_ne : cb ≠ 0 := fun h0 => hb_ne (by rw [← hcb, h0, map_zero])
  refine ⟨ca / cb, ?_⟩
  have hres_eq : ∀ (r : A) (cr : K),
      algebraMap K Qz cr = Ideal.Quotient.mk pz.asIdeal r →
      (C.toScheme.residue z).hom (algebraMap A S_z r) =
        algebraMap K (C.toScheme.residueField z) cr := fun r cr hcr => by
    have hdiff : r - algebraMap K A cr ∈ pz.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub]; change Ideal.Quotient.mk pz.asIdeal r - algebraMap K Qz cr = 0; rw [hcr, sub_self])
    have hloc_mem : algebraMap A S_z (r - algebraMap K A cr) ∈ IsLocalRing.maximalIdeal S_z := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := S_z) pz.asIdeal]
      exact Ideal.mem_map_of_mem _ hdiff
    have hres0 := (IsLocalRing.residue_eq_zero_iff _).mpr hloc_mem
    change (C.toScheme.residue z).hom (algebraMap A S_z (r - algebraMap K A cr)) = 0 at hres0
    rw [map_sub, map_sub, sub_eq_zero] at hres0
    exact hres0
  have ha_res := hres_eq a ca hca
  have hb_res := hres_eq b.1 cb hcb
  have hmk_eq : s * algebraMap A S_z b.1 = algebraMap A S_z a := by
    rw [← hs_mk]
    exact IsLocalization.mk'_spec S_z a b
  apply mul_right_cancel₀ (show algebraMap K (C.toScheme.residueField z) cb ≠ 0 from by
    simpa [map_eq_zero] using hcb_ne)
  rw [← map_mul, div_mul_cancel₀ _ hcb_ne, ← hs]
  change (algebraMap K (C.toScheme.residueField z)) ca =
    (C.toScheme.residue z).hom s * algebraMap K (C.toScheme.residueField z) cb
  rw [← ha_res, ← hb_res, ← map_mul, hmk_eq]

private lemma str_appLE_comp_germ {K : Type u} [Field K] (C : SmoothCurve K)
    (V : C.toScheme.Opens) (z : C.toScheme) (hzV : z ∈ V) :
    C.str.appLE ⊤ V le_top ≫ C.toScheme.presheaf.germ V z hzV =
      C.str.appTop ≫ C.toScheme.presheaf.germ ⊤ z trivial := by
  have htop : C.str.appLE ⊤ ⊤ le_top = C.str.appTop :=
    SimplyBranched.Padic.appLE_top_top_eq C.str le_top
  rw [← htop, ← Scheme.Hom.appLE_map C.str (le_top : ⊤ ≤ C.str ⁻¹ᵁ ⊤) (homOfLE (le_top : V ≤ ⊤)).op,
    Category.assoc, C.toScheme.presheaf.germ_res]

/-- The ring of sections of a nonempty open `U` on a `SmoothCurve k` is an integral domain. -/
lemma isDomain_of_mem_isAffineOpen {k : Type u} [Field k] {C : SmoothCurve k}
    {U : C.toScheme.Opens} {z : C.toScheme} (hz : z ∈ U) :
    IsDomain Γ(C.toScheme, U) := by
  have _ : Nonempty U.toScheme := ⟨⟨z, hz⟩⟩
  have _ : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  exact U.topIso.symm.commRingCatIsoToRingEquiv.toMulEquiv.isDomain Γ(U.toScheme, ⊤)

/-- The ring of sections of a nontrivial affine open `U` on a `SmoothCurve k` is a domain. -/
lemma isDomain_of_nontrivial_isAffineOpen {k : Type u} [Field k] {C : SmoothCurve k}
    {U : C.toScheme.Opens} (hU : IsAffineOpen U) [Nontrivial Γ(C.toScheme, U)] :
    IsDomain Γ(C.toScheme, U) := by
  obtain ⟨m, hm_max⟩ := Ideal.exists_maximal Γ(C.toScheme, U)
  exact isDomain_of_mem_isAffineOpen (hU.isoSpec.inv ⟨m, hm_max.isPrime⟩).2

/-- A curve cover `π : C ⟶ D` over an algebraically closed field `K` is unramified at a closed
point `z` whenever the stalk map pushes forward `𝔪_{D, π(z)}` onto `𝔪_{C, z}`. -/
lemma unramifiedAt_of_map_maximalIdeal_eq {K : Type u} [Field K] [IsAlgClosed K]
    {C D : SmoothCurve K} (π : CurveCover K C D) (z : C.toScheme)
    (hz_ne : z ≠ genericPoint C.toScheme)
    (hmap : Ideal.map (π.toHom.stalkMap z).hom
        (IsLocalRing.maximalIdeal (D.toScheme.presheaf.stalk (π.toHom z))) =
      IsLocalRing.maximalIdeal (C.toScheme.presheaf.stalk z)) :
    UnramifiedAt π.toHom z := by
  let y := π.toHom z
  have hcl_z : IsClosed ({z} : Set C.toScheme) :=
    (isClosed_and_isDVR_stalk_of_ne_genericPoint C z hz_ne).1
  have _ : IsProper π.toHom := inferInstance
  have hcl_y : IsClosed ({y} : Set D.toScheme) := by
    have himg : ({y} : Set D.toScheme) = π.toHom.base '' {z} := (Set.image_singleton).symm
    rw [himg]
    exact π.toHom.isClosedMap _ hcl_z
  have hy_ne : y ≠ genericPoint D.toScheme := by
    intro heq
    have huniv : ({y} : Set D.toScheme) = Set.univ := by
      rw [← hcl_y.closure_eq, heq, genericPoint_closure D.toScheme]
    have hsub : Subsingleton D.toScheme := ⟨fun a b => by
      have ha : a ∈ ({y} : Set D.toScheme) := huniv ▸ Set.mem_univ a
      have hb : b ∈ ({y} : Set D.toScheme) := huniv ▸ Set.mem_univ b
      rw [Set.mem_singleton_iff] at ha hb
      exact ha.trans hb.symm⟩
    have h0 : topologicalKrullDim D.toScheme = 0 := by
      apply le_antisymm
      · refine iSup_le fun s => ?_
        have hlen : s.length = 0 := by
          by_contra hpos
          have h1 : 0 < s.length := Nat.pos_of_ne_zero hpos
          have hlt := s.strictMono (Fin.mk_lt_mk.mpr Nat.zero_lt_one :
            (⟨0, Nat.zero_lt_succ _⟩ : Fin (s.length + 1)) < ⟨1, Nat.succ_lt_succ h1⟩)
          have heq' : s ⟨0, Nat.zero_lt_succ _⟩ = s ⟨1, Nat.succ_lt_succ h1⟩ := by
            apply SetLike.coe_injective
            change (s ⟨0, Nat.zero_lt_succ _⟩).carrier = (s ⟨1, Nat.succ_lt_succ h1⟩).carrier
            have h1w : (s ⟨1, Nat.succ_lt_succ h1⟩).carrier = Set.univ := by
              rw [Set.eq_univ_iff_forall]; intro u
              obtain ⟨v, _⟩ := (s ⟨1, Nat.succ_lt_succ h1⟩).isIrreducible.nonempty
              rwa [Subsingleton.elim u v]
            have h0w : (s ⟨0, Nat.zero_lt_succ _⟩).carrier = Set.univ := by
              rw [Set.eq_univ_iff_forall]; intro u
              obtain ⟨v, _⟩ := (s ⟨0, Nat.zero_lt_succ _⟩).isIrreducible.nonempty
              rwa [Subsingleton.elim u v]
            rw [h0w, h1w]
          exact hlt.ne heq'
        simp [hlen]
      · let ser0 : LTSeries (IrreducibleCloseds D.toScheme) :=
          ⟨0, fun _ => ⟨{y}, isIrreducible_singleton, hcl_y⟩, fun i => Fin.elim0 i⟩
        exact le_iSup (fun s : LTSeries (IrreducibleCloseds D.toScheme) => (s.length : WithBot ℕ∞)) ser0
    rw [smoothCurve_topologicalKrullDim_eq_one D] at h0
    norm_num at h0
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  have _ : IsAffineHom π.toHom := inferInstanceAs (IsAffineHom π.toHom)
  let U : C.toScheme.Opens := π.toHom ⁻¹ᵁ V
  have hU : IsAffineOpen U := hV.preimage π.toHom
  have hzU : z ∈ U := hyV
  let R := Γ(D.toScheme, V)
  let A := Γ(C.toScheme, U)
  let S_y := D.toScheme.presheaf.stalk y
  let S_z := C.toScheme.presheaf.stalk z
  let _ : Algebra R A := (π.toHom.appLE V U le_rfl).hom.toAlgebra
  let _ : Algebra R S_y := D.toScheme.presheaf.algebra_section_stalk ⟨y, hyV⟩
  let _ : Algebra A S_z := C.toScheme.presheaf.algebra_section_stalk ⟨z, hzU⟩
  let _ : Algebra S_y S_z := (π.toHom.stalkMap z).hom.toAlgebra
  have hcomm_RS : ∀ r : R, algebraMap S_y S_z (algebraMap R S_y r) =
      algebraMap A S_z (algebraMap R A r) := fun r => by
    have hg : D.toScheme.presheaf.germ V (π.toHom z) hyV ≫ π.toHom.stalkMap z =
        π.toHom.appLE V U le_rfl ≫ C.toScheme.presheaf.germ U z hzU := by
      rw [π.toHom.germ_stalkMap V z hyV, Scheme.Hom.appLE_eq_app]
    exact congrArg (fun φ : Γ(D.toScheme, V) ⟶ C.toScheme.presheaf.stalk z => φ r) hg
  let _ : Algebra K A :=
    ((C.str.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom).toAlgebra
  let _ : Algebra K R :=
    ((D.str.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom).toAlgebra
  let _ : Algebra K S_y :=
    ((D.toScheme.presheaf.germ V y hyV).hom.comp (algebraMap K R)).toAlgebra
  let _ : Algebra K S_z :=
    ((C.toScheme.presheaf.germ U z hzU).hom.comp (algebraMap K A)).toAlgebra
  have hKS_alg : ∀ c : K, algebraMap S_y S_z (algebraMap K S_y c) = algebraMap K S_z c := fun c => by
    rw [show algebraMap K S_y c = (D.toScheme.presheaf.germ V y hyV).hom (algebraMap K R c) from rfl,
      show algebraMap K S_z c = (C.toScheme.presheaf.germ U z hzU).hom (algebraMap K A c) from rfl]
    change (π.toHom.stalkMap z).hom ((D.toScheme.presheaf.germ V y hyV).hom (algebraMap K R c)) = _
    rw [show (π.toHom.stalkMap z).hom ((D.toScheme.presheaf.germ V y hyV).hom (algebraMap K R c)) =
        algebraMap S_y S_z (algebraMap R S_y (algebraMap K R c)) from rfl, hcomm_RS]
    congr 1
    have hcomp_app : D.str.appLE ⊤ V le_top ≫ π.toHom.appLE V U le_rfl = C.str.appLE ⊤ U le_top := by
      rw [π.toHom.appLE_comp_appLE D.str ⊤ V U le_top le_rfl]
      change (π.toHom ≫ D.str).app ⊤ ≫ C.toScheme.presheaf.map _ =
        C.str.app ⊤ ≫ C.toScheme.presheaf.map _
      rw [Scheme.Hom.congr_app π.over ⊤, Category.assoc, ← C.toScheme.presheaf.map_comp]
      exact congrArg (C.str.app ⊤ ≫ ·)
        (congrArg C.toScheme.presheaf.map (Subsingleton.elim _ _))
    exact congrArg (fun φ : Γ(Spec (.of K), ⊤) ⟶ CommRingCat.of A =>
      φ ((Scheme.ΓSpecIso (.of K)).inv c)) hcomp_app
  have _ : LocallyOfFiniteType π.toHom := by
    have _ : LocallyOfFiniteType (π.toHom ≫ D.str) := by
      rw [π.over]
      have _ : Smooth C.str := SmoothOfRelativeDimension.smooth 1 _
      infer_instance
    exact locallyOfFiniteType_of_comp π.toHom D.str
  have hft_RA : Algebra.FiniteType R A := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.appLE @LocallyOfFiniteType π.toHom inferInstance ⟨V, hV⟩ ⟨U, hU⟩ le_rfl)
  let _ : Algebra K (C.toScheme.residueField z) :=
    ((C.toScheme.residue z).hom.comp ((algebraMap A S_z).comp (algebraMap K A))).toAlgebra
  have hsurj_res : Function.Surjective (algebraMap K (C.toScheme.residueField z)) :=
    isAlgClosed_residueField_surjective C z hz_ne hU hzU
  have hw_decomp : ∀ w : S_z, ∃ c : K, w - algebraMap K S_z c ∈ IsLocalRing.maximalIdeal S_z := by
    intro w
    obtain ⟨c, hc⟩ := hsurj_res ((C.toScheme.residue z).hom w)
    refine ⟨c, ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff]
    change (C.toScheme.residue z).hom (w - algebraMap K S_z c) = 0
    rw [map_sub, ← hc]
    exact sub_self _
  obtain ⟨n, f, fsurj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft_RA
  let M_sub : Submodule S_z Ω[S_z ⁄ S_y] :=
    Submodule.span S_z (Set.range fun i : Fin n =>
      KaehlerDifferential.D S_y S_z (algebraMap A S_z (f (MvPolynomial.X i))))
  have hM_sub_A : ∀ a : A, KaehlerDifferential.D S_y S_z (algebraMap A S_z a) ∈ M_sub := by
    intro a
    obtain ⟨P, rfl⟩ := fsurj a
    induction P using MvPolynomial.induction_on with
    | C r =>
      have h0 : f (MvPolynomial.C r) = algebraMap R A r := AlgHom.commutes f r
      rw [h0, ← hcomm_RS, Derivation.map_algebraMap]
      exact Submodule.zero_mem _
    | add p q hp hq =>
      rw [map_add, map_add, Derivation.map_add]
      exact Submodule.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul, Derivation.leibniz]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ hp)
      exact Submodule.subset_span ⟨i, rfl⟩
  let pz := hU.primeIdealOf ⟨z, hzU⟩
  have hloc_z : IsLocalization.AtPrime S_z pz.asIdeal := hU.isLocalization_stalk ⟨z, hzU⟩
  have hM_sub_top : M_sub = ⊤ := by
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    obtain ⟨⟨a, b⟩, hw⟩ := IsLocalization.mk'_surjective pz.asIdeal.primeCompl w
    dsimp only at hw
    have hu : IsUnit (algebraMap A S_z b.1) := IsLocalization.map_units S_z b
    have hmul : w * algebraMap A S_z b.1 = algebraMap A S_z a := by
      rw [← hw]
      exact IsLocalization.mk'_spec S_z a b
    have hder := congrArg (KaehlerDifferential.D S_y S_z) hmul
    rw [Derivation.leibniz] at hder
    have hEq : KaehlerDifferential.D S_y S_z w =
        (↑hu.unit⁻¹ : S_z) • (KaehlerDifferential.D S_y S_z (algebraMap A S_z a) -
          w • KaehlerDifferential.D S_y S_z (algebraMap A S_z b.1)) := by
      have hsub : (algebraMap A S_z b.1) • KaehlerDifferential.D S_y S_z w =
          KaehlerDifferential.D S_y S_z (algebraMap A S_z a) -
          w • KaehlerDifferential.D S_y S_z (algebraMap A S_z b.1) := by
        rw [← hder, add_sub_cancel_left]
      rw [← hsub, smul_smul, hu.val_inv_mul, one_smul]
    rw [hEq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hM_sub_A a) (Submodule.smul_mem _ _ (hM_sub_A b.1)))
  have hFG : (⊤ : Submodule S_z Ω[S_z ⁄ S_y]).FG := by
    rw [← hM_sub_top]
    exact Submodule.fg_span (Set.finite_range _)
  have hle_smul : (⊤ : Submodule S_z Ω[S_z ⁄ S_y]) ≤
      IsLocalRing.maximalIdeal S_z • (⊤ : Submodule S_z Ω[S_z ⁄ S_y]) := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    obtain ⟨c, hc⟩ := hw_decomp w
    have hw_eq : w = algebraMap K S_z c + (w - algebraMap K S_z c) := by ring
    rw [hw_eq, Derivation.map_add, ← hKS_alg c, Derivation.map_algebraMap, zero_add]
    have hm_mem : w - algebraMap S_y S_z (algebraMap K S_y c) ∈
        Ideal.map (π.toHom.stalkMap z).hom (IsLocalRing.maximalIdeal S_y) := by
      rw [hKS_alg c]; exact hmap ▸ hc
    generalize w - algebraMap S_y S_z (algebraMap K S_y c) = u at hm_mem ⊢
    refine Submodule.span_induction (p := fun u _ =>
        KaehlerDifferential.D S_y S_z u ∈
          IsLocalRing.maximalIdeal S_z • Submodule.span S_z (Set.range (KaehlerDifferential.D S_y S_z)))
      ?_ ?_ ?_ ?_ hm_mem
    · rintro _ ⟨m, _, rfl⟩
      change KaehlerDifferential.D S_y S_z (algebraMap S_y S_z m) ∈ _
      rw [Derivation.map_algebraMap]
      exact Submodule.zero_mem _
    · rw [Derivation.map_zero]; exact Submodule.zero_mem _
    · intro x₁ x₂ _ _ hx₁ hx₂; rw [Derivation.map_add]; exact Submodule.add_mem _ hx₁ hx₂
    · intro s x hx_mem hx_ind
      rw [smul_eq_mul, Derivation.leibniz]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ hx_ind) ?_
      exact Submodule.smul_mem_smul (hmap ▸ hx_mem) (Submodule.subset_span ⟨s, rfl⟩)
  have hbot : (⊤ : Submodule S_z Ω[S_z ⁄ S_y]) = ⊥ := by
    have hjac : IsLocalRing.maximalIdeal S_z ≤ Ideal.jacobson (⊥ : Ideal S_z) := by
      rw [Ideal.jacobson]
      refine le_sInf fun M ⟨_, hM⟩ => ?_
      exact (IsLocalRing.eq_maximalIdeal hM).symm.le
    exact (Submodule.eq_smul_of_le_smul_of_le_jacobson hFG hle_smul hjac).trans
      (by simp)
  have _ : Subsingleton Ω[S_z ⁄ S_y] :=
    (subsingleton_iff_forall_eq 0).mpr fun x =>
      (Submodule.mem_bot (R := S_z)).mp (hbot ▸ Submodule.mem_top)
  have _ : Algebra.FormallyUnramified S_y S_z := ⟨inferInstance⟩
  have hstalk_unram : (π.toHom.stalkMap z).hom.FormallyUnramified :=
    RingHom.formallyUnramified_algebraMap.mpr inferInstance
  have hqz_unram : Algebra.IsUnramifiedAt R pz.asIdeal :=
    (AlgebraicGeometry.formallyUnramified_stalkMap_iff V hV U hU le_rfl hzU).mp hstalk_unram
  obtain ⟨f_u, hfu, hur⟩ := Algebra.exists_unramified_of_isUnramifiedAt (R := R) pz.asIdeal
  let W : C.toScheme.Opens := C.toScheme.basicOpen f_u
  have hW : IsAffineOpen W := hU.basicOpen f_u
  have hzW : z ∈ W := by
    change (⟨z, hzU⟩ : U).1 ∈ C.toScheme.basicOpen f_u
    rw [← hU.fromSpec_primeIdealOf ⟨z, hzU⟩]
    change pz ∈ hU.fromSpec ⁻¹ᵁ C.toScheme.basicOpen f_u
    rw [hU.fromSpec_preimage_basicOpen]
    exact hfu
  have hWV : W ≤ π.toHom ⁻¹ᵁ V := C.toScheme.basicOpen_le f_u
  have _ := hU.isLocalization_basicOpen f_u
  let _ : Algebra R Γ(C.toScheme, W) := (π.toHom.appLE V W hWV).hom.toAlgebra
  have hft_W : (π.toHom.appLE V W hWV).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType π.toHom inferInstance ⟨V, hV⟩ ⟨W, hW⟩ hWV
  have _ : Algebra.FiniteType R Γ(C.toScheme, W) := RingHom.finiteType_algebraMap.mp hft_W
  have hunram_W : Algebra.Unramified R Γ(C.toScheme, W) := by
    let eLoc := IsLocalization.algEquiv (.powers f_u) (Localization.Away f_u) Γ(C.toScheme, W)
    have hfun : Algebra.FormallyUnramified R Γ(C.toScheme, W) := by
      have _ : IsScalarTower R A Γ(C.toScheme, W) := IsScalarTower.of_algebraMap_eq fun r =>
        DFunLike.congr_fun
          (CommRingCat.hom_ext_iff.mp (π.toHom.appLE_map (U := V) (V := U) (V' := W) le_rfl
            (homOfLE (C.toScheme.basicOpen_le f_u)).op).symm) r
      have _ : Algebra.FormallyUnramified R (Localization.Away f_u) := hur.formallyUnramified
      let eLocR : Localization.Away f_u ≃ₐ[R] Γ(C.toScheme, W) :=
        { eLoc with
          commutes' := fun r => by
            change eLoc (algebraMap R (Localization.Away f_u) r) = algebraMap R Γ(C.toScheme, W) r
            rw [IsScalarTower.algebraMap_apply R A (Localization.Away f_u),
              IsScalarTower.algebraMap_apply R A Γ(C.toScheme, W), eLoc.commutes] }
      exact Algebra.FormallyUnramified.of_equiv eLocR
    exact ⟨hfun, inferInstance⟩
  exact ⟨W, hW, hzW, V, hV, hWV, hunram_W⟩

private lemma mem_intermediateField_adjoin_iff_div {k Ω : Type u} [Field k] [Field Ω]
    [Algebra k Ω] (S : Set Ω) {y : Ω} :
    y ∈ IntermediateField.adjoin k S →
      ∃ a b : Algebra.adjoin k S, b ≠ 0 ∧ y * b.1 = a.1 := by
  let R := Algebra.adjoin k S
  let L_rat : IntermediateField k Ω :=
    { carrier := { z | ∃ a b : R, b ≠ 0 ∧ z = a.1 / b.1 }
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        have hb₁' : b₁.1 ≠ 0 := fun h0 => hb₁ (Subtype.ext h0)
        have hb₂' : b₂.1 ≠ 0 := fun h0 => hb₂ (Subtype.ext h0)
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
        field_simp [hb₁', hb₂']
      mul_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        simp only [Subalgebra.coe_mul]
        ring
      inv_mem' := by
        rintro z ⟨a, b, hb, rfl⟩
        by_cases ha : a = 0
        · subst ha; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨b, a, ha, by simp [inv_div]⟩
      algebraMap_mem' := fun c => ⟨algebraMap k R c, 1, one_ne_zero, by simp⟩ }
  have hle : IntermediateField.adjoin k S ≤ L_rat := IntermediateField.adjoin_le_iff.mpr fun x hx =>
    ⟨⟨x, Algebra.subset_adjoin hx⟩, 1, one_ne_zero, by simp⟩
  intro hy
  obtain ⟨a, b, hb, hdiv⟩ := hle hy
  have hb' : b.1 ≠ 0 := fun h0 => hb (Subtype.ext h0)
  exact ⟨a, b, hb, by rw [hdiv, div_mul_cancel₀ _ hb']⟩

/-- An algebraically independent family of `n + 1` elements cannot all be algebraic over a
subextension generated by at most `n` elements. -/
lemma not_forall_isAlgebraic_of_algebraicIndependent {k Ω : Type u} [Field k] [Field Ω]
    [Algebra k Ω] {n : ℕ} (a : Fin (n + 1) → Ω) (ha : AlgebraicIndependent k a)
    (S : Finset Ω) (hS : S.card ≤ n) :
    ¬ ∀ j : Fin (n + 1), IsAlgebraic (IntermediateField.adjoin k (S : Set Ω)) (a j) := by
  classical
  intro halg
  let K_S := IntermediateField.adjoin k (S : Set Ω)
  let E := IntermediateField.adjoin k ((S : Set Ω) ∪ Set.range a)
  let AlgSet : IntermediateField k Ω :=
    { carrier := { x : Ω | IsAlgebraic K_S x }
      zero_mem' := isAlgebraic_zero
      one_mem' := isAlgebraic_one
      add_mem' := fun hx hy => hx.add hy
      mul_mem' := fun hx hy => hx.mul hy
      inv_mem' := fun _ hx => hx.inv
      algebraMap_mem' := fun c => isAlgebraic_algebraMap (algebraMap k K_S c) }
  have hE_le : E ≤ AlgSet := IntermediateField.adjoin_le_iff.mpr fun x hx => by
    rcases hx with hxS | ⟨j, rfl⟩
    · exact isAlgebraic_algebraMap (⟨x, IntermediateField.subset_adjoin k _ hxS⟩ : K_S)
    · exact halg j
  let S_E : Finset E := S.attach.image fun x =>
    ⟨x.1, IntermediateField.subset_adjoin k _ (Or.inl x.2)⟩
  let a_E : Fin (n + 1) → E := fun j =>
    ⟨a j, IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩)⟩
  let R_E := Algebra.adjoin k (S_E : Set E)
  have hK_S_in_E : ∀ x : K_S, x.1 ∈ E := fun x =>
    (IntermediateField.adjoin.mono k _ _ Set.subset_union_left) x.2
  have hR_map : ∀ x : Algebra.adjoin k (S : Set Ω),
      (⟨x.1, (IntermediateField.adjoin.mono k _ _ Set.subset_union_left)
        (IntermediateField.algebra_adjoin_le_adjoin k (S : Set Ω) x.2)⟩ : E) ∈ R_E := by
    intro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩,
        Finset.mem_attach _ _, rfl⟩))
    | algebraMap c => exact Subalgebra.algebraMap_mem R_E c
    | add x y _ _ hx hy => exact R_E.add_mem hx hy
    | mul x y _ _ hx hy => exact R_E.mul_mem hx hy
  have hE_alg_R : Algebra.IsAlgebraic R_E E := by
    refine ⟨fun z => ?_⟩
    obtain ⟨P, hP0, hPa⟩ := hE_le z.2
    have hcoeff_rep : ∀ i : ℕ, ∃ ab : R_E × R_E, ab.2 ≠ 0 ∧
        (P.coeff i).1 * ab.2.1.1 = ab.1.1.1 := fun i => by
      obtain ⟨a₀, b₀, hb₀, hmul⟩ := mem_intermediateField_adjoin_iff_div (S : Set Ω) (P.coeff i).2
      refine ⟨(⟨⟨a₀.1, (IntermediateField.adjoin.mono k _ _ Set.subset_union_left)
          (IntermediateField.algebra_adjoin_le_adjoin k (S : Set Ω) a₀.2)⟩, hR_map a₀⟩,
        ⟨⟨b₀.1, (IntermediateField.adjoin.mono k _ _ Set.subset_union_left)
          (IntermediateField.algebra_adjoin_le_adjoin k (S : Set Ω) b₀.2)⟩, hR_map b₀⟩),
        fun h0 => hb₀ (Subtype.ext (congrArg (fun u : R_E => u.1.1) h0)), hmul⟩
    let a_c : ℕ → R_E := fun i => (hcoeff_rep i).choose.1
    let b_c : ℕ → R_E := fun i => (hcoeff_rep i).choose.2
    have hb_ne : ∀ i, b_c i ≠ 0 := fun i => (hcoeff_rep i).choose_spec.1
    have hmul_c : ∀ i, (P.coeff i).1 * (b_c i).1.1 = (a_c i).1.1 :=
      fun i => (hcoeff_rep i).choose_spec.2
    let Q : Polynomial R_E := ∑ i ∈ P.support,
      Polynomial.C (a_c i * ∏ j ∈ P.support.erase i, b_c j) * Polynomial.X ^ i
    have hQ0 : Q ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hP0
      intro h0
      have hcoeff := congrArg (fun q : Polynomial R_E => q.coeff i₀) h0
      have hQi₀ : Q.coeff i₀ = a_c i₀ * ∏ j ∈ P.support.erase i₀, b_c j := by
        dsimp [Q]
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
        · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
        · intro i _ hii₀
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hii₀.symm, ↓reduceIte, mul_zero]
        · intro hmem; exact (hmem hi₀).elim
      rw [hQi₀, Polynomial.coeff_zero, mul_eq_zero] at hcoeff
      rcases hcoeff with ha0 | hprod0
      · have hp0 : (P.coeff i₀).1 * (b_c i₀).1.1 = 0 := by
          rw [hmul_c i₀, ha0]; rfl
        rcases mul_eq_zero.mp hp0 with hPc | hbc
        · exact Polynomial.mem_support_iff.mp hi₀ (Subtype.ext hPc)
        · exact hb_ne i₀ (Subtype.ext (Subtype.ext hbc))
      · rw [Finset.prod_eq_zero_iff] at hprod0
        obtain ⟨j, _, hbj⟩ := hprod0
        exact hb_ne j hbj
    refine ⟨Q, hQ0, ?_⟩
    apply Subtype.ext
    change (Polynomial.aeval z Q).1 = 0
    dsimp [Q]
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    have hterm : ∀ i ∈ P.support,
        ((Polynomial.aeval z (Polynomial.C (a_c i * ∏ j ∈ P.support.erase i, b_c j) *
          Polynomial.X ^ i) : E) : Ω) =
        (∏ j ∈ P.support, (b_c j).1.1) * ((P.coeff i).1 * z.1 ^ i) := fun i hi => by
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      have hcast : ((algebraMap R_E E (a_c i * ∏ j ∈ P.support.erase i, b_c j) * z ^ i : E) : Ω) =
          ((a_c i).1.1 * (∏ j ∈ P.support.erase i, (b_c j).1.1)) * z.1 ^ i := by
        push_cast; rfl
      rw [hcast]
      have hprod : ∏ j ∈ P.support, (b_c j).1.1 =
          (b_c i).1.1 * ∏ j ∈ P.support.erase i, (b_c j).1.1 :=
        (Finset.mul_prod_erase P.support (fun j => (b_c j).1.1) hi).symm
      rw [hprod, ← hmul_c i]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hPa' : (∑ i ∈ P.support, (P.coeff i).1 * z.1 ^ i) = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] using hPa
    rw [hPa', mul_zero]
  have _ : Algebra.IsAlgebraic (Algebra.adjoin k (S_E : Set E)) E := hE_alg_R
  have htr_le : Algebra.trdeg k E ≤ #(S_E : Set E) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk k (S_E : Set E)
  have ha_E_ind : AlgebraicIndependent k a_E := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply (algebraicIndependent_iff.mp ha) p
    have hcomp : E.val.comp (MvPolynomial.aeval a_E) = MvPolynomial.aeval a := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [a_E]
    have h1 := congrArg E.val hp
    rw [map_zero, ← AlgHom.comp_apply, hcomp] at h1
    exact h1
  have ha_ind : AlgebraicIndepOn k id (Set.range a_E) := by
    rw [AlgebraicIndepOn]
    exact (algebraicIndependent_subtype_range ha_E_ind.injective).mpr ha_E_ind
  have _ : Algebra.IsAlgebraic (Algebra.adjoin k (Set.univ : Set E)) E :=
    ⟨fun x => isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin (Set.mem_univ x)⟩ :
      Algebra.adjoin k (Set.univ : Set E))⟩
  obtain ⟨u, hau, -, hu_basis⟩ :=
    exists_isTranscendenceBasis_between (Set.range a_E) Set.univ (Set.subset_univ _) ha_ind
  have hcard_a : Cardinal.lift.{u, 0} #(Fin (n + 1)) ≤ #(Set.range a_E) := by
    have h1 := (Cardinal.mk_range_eq_of_injective ha_E_ind.injective).symm.le
    simpa using h1
  have hle1 : Cardinal.lift.{u, 0} #(Fin (n + 1)) ≤ #u :=
    hcard_a.trans (Cardinal.mk_le_mk_of_subset hau)
  have hu_eq : #u = Algebra.trdeg k E := hu_basis.cardinalMk_eq_trdeg
  have hS_le : #(S_E : Set E) ≤ (n : Cardinal.{u}) := by
    change #S_E ≤ (n : Cardinal.{u})
    rw [Cardinal.mk_coe_finset]
    have hcard_SE : S_E.card ≤ S.card :=
      Finset.card_image_le.trans (by rw [Finset.card_attach])
    exact_mod_cast hcard_SE.trans hS
  have hcontr : ((n + 1 : ℕ) : Cardinal.{u}) ≤ (n : Cardinal.{u}) := by
    calc
      ((n + 1 : ℕ) : Cardinal.{u}) = Cardinal.lift.{u, 0} #(Fin (n + 1)) := by simp
      _ ≤ #u := hle1
      _ = Algebra.trdeg k E := hu_eq
      _ ≤ #(S_E : Set E) := htr_le
      _ ≤ (n : Cardinal.{u}) := hS_le
  have hnat : n + 1 ≤ n := Nat.cast_le.mp hcontr
  omega

/-- Every nonzero element of a DVR is a unit times a power of a uniformizer `ϖ`. -/
lemma dvr_eq_unit_mul_pow {S : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] {ϖ : S} (hϖ : IsLocalRing.maximalIdeal S = Ideal.span {ϖ})
    {x : S} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : Sˣ), x = u.1 * ϖ ^ n :=
  IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mpr hϖ)

/-- The residue field at a closed point of a `SmoothCurve K` over an algebraically closed field
`K` is isomorphic to `K` compatibly with the structure morphism. -/
lemma isAlgClosed_residueField_equiv {K : Type u} [Field K] [IsAlgClosed K]
    (C : SmoothCurve K) (z : C.toScheme) (hz_ne : z ≠ genericPoint C.toScheme) :
    ∃ e : C.toScheme.residueField z ≃+* K,
      ∀ (U : C.toScheme.Opens) (hzU : z ∈ U) (c : K),
        e ((C.toScheme.residue z).hom ((C.toScheme.presheaf.germ U z hzU).hom
          ((C.str.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of K)).inv c)))) = c := by
  obtain ⟨U, hU, hzU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
  let S_z := C.toScheme.presheaf.stalk z
  let A := Γ(C.toScheme, U)
  let _ : Algebra K A :=
    ((C.str.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom).toAlgebra
  let _ : Algebra A S_z := C.toScheme.presheaf.algebra_section_stalk ⟨z, hzU⟩
  let _ : Algebra K S_z := ((algebraMap A S_z).comp (algebraMap K A)).toAlgebra
  let _ : Algebra K (C.toScheme.residueField z) :=
    ((C.toScheme.residue z).hom.comp ((algebraMap A S_z).comp (algebraMap K A))).toAlgebra
  have hsurj_res : Function.Surjective (algebraMap K (C.toScheme.residueField z)) :=
    isAlgClosed_residueField_surjective C z hz_ne hU hzU
  have hbij_res : Function.Bijective (algebraMap K (C.toScheme.residueField z)) :=
    ⟨RingHom.injective _, hsurj_res⟩
  let e := (RingEquiv.ofBijective _ hbij_res).symm
  refine ⟨e, fun V hzV c => ?_⟩
  have hcompat : (C.toScheme.presheaf.germ V z hzV).hom
      ((C.str.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (.of K)).inv c)) =
      (C.toScheme.presheaf.germ U z hzU).hom
        ((C.str.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of K)).inv c)) :=
    congrArg (fun φ : Γ(Spec (.of K), ⊤) ⟶ CommRingCat.of S_z =>
      φ ((Scheme.ΓSpecIso (.of K)).inv c))
      ((str_appLE_comp_germ C V z hzV).trans (str_appLE_comp_germ C U z hzU).symm)
  rw [hcompat]
  change e (e.symm c) = c
  exact e.apply_symm_apply c

private lemma ringEquiv_map_maximalIdeal {R₁ S₁ : Type*} [CommRing R₁] [CommRing S₁]
    [IsLocalRing R₁] [IsLocalRing S₁] (e : R₁ ≃+* S₁) :
    Ideal.map e.toRingHom (IsLocalRing.maximalIdeal R₁) = IsLocalRing.maximalIdeal S₁ := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    by_contra hnot
    have him := IsLocalRing.notMem_maximalIdeal.mpr
      ((IsLocalRing.notMem_maximalIdeal.mp hnot).map e.symm.toRingHom)
    change e.symm (e x) ∉ IsLocalRing.maximalIdeal R₁ at him
    rw [e.symm_apply_apply] at him
    exact him hx
  · intro y hy
    rw [← e.apply_symm_apply y]
    refine Ideal.mem_map_of_mem _ ?_
    by_contra hnot
    have him := IsLocalRing.notMem_maximalIdeal.mpr
      ((IsLocalRing.notMem_maximalIdeal.mp hnot).map e.toRingHom)
    change e (e.symm y) ∉ IsLocalRing.maximalIdeal S₁ at him
    rw [e.apply_symm_apply] at him
    exact him hy

private lemma one_tmul_ne_zero {k₀ Ω A : Type u} [Field k₀] [Ring Ω] [Nontrivial Ω]
    [Algebra k₀ Ω] [AddCommGroup A] [Module k₀ A] {t : A} (ht : t ≠ 0) :
    (1 : Ω) ⊗ₜ[k₀] t ≠ 0 := by
  obtain ⟨C_k₀, hC_k₀⟩ := Submodule.exists_isCompl (Submodule.span k₀ {(1 : Ω)})
  let φ := (LinearMap.toSpanSingleton k₀ Ω (1 : Ω)).codRestrict
    (Submodule.span k₀ {(1 : Ω)})
    (fun a => Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _))
  let l : Ω →ₗ[k₀] k₀ :=
    (LinearEquiv.ofBijective φ
      ⟨fun a b hab => by
        have h1 : (a - b) • (1 : Ω) = 0 := by
          rw [sub_smul, sub_eq_zero]
          exact congrArg Subtype.val hab
        rcases smul_eq_zero.mp h1 with h0 | h10
        · exact sub_eq_zero.mp h0
        · exact (one_ne_zero h10).elim,
       fun y => by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.2
        exact ⟨c, Subtype.ext hc⟩⟩).symm.toLinearMap.comp
      (Submodule.projectionOnto _ C_k₀ hC_k₀)
  have hl1 : l 1 = 1 := by
    dsimp [l]
    rw [Submodule.projectionOnto_apply_left hC_k₀ ⟨_, Submodule.mem_span_singleton_self _⟩]
    exact (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext (by simp [φ, LinearMap.toSpanSingleton]))
  intro h0
  have h1 := congrArg ((TensorProduct.lid k₀ A).toLinearMap.comp (LinearMap.rTensor A l)) h0
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, hl1, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, one_smul, map_zero] at h1
  exact ht h1

private lemma isAffineOpen_top_primeIdealOf {X : Scheme.{u}} [IsAffine X] (x : X) :
    (isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩ = X.isoSpec.hom x := by
  have hfrom : X.isoSpec.inv ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩) = x := by
    rw [← IsAffineOpen.fromSpec_top, IsAffineOpen.fromSpec_primeIdealOf]
  have h2 := congrArg X.isoSpec.hom hfrom
  change (X.isoSpec.inv ≫ X.isoSpec.hom) ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩) =
    X.isoSpec.hom x at h2
  rw [X.isoSpec.inv_hom_id] at h2
  exact h2

private lemma isAffineOpen_top_primeIdealOf_Spec {R : Type u} [CommRing R] (p : Spec (.of R)) :
    (isAffineOpen_top (Spec (.of R))).primeIdealOf ⟨p, trivial⟩ =
      p.comap (Scheme.ΓSpecIso (.of R)).hom.hom := by
  rw [isAffineOpen_top_primeIdealOf, Scheme.isoSpec_Spec_hom]
  rfl

private lemma baseChange_tensor_prime_eq_map {k₀ Ω : Type u} [Field k₀] [IsAlgClosed k₀]
    [Field Ω] [Algebra k₀ Ω] (C₀ : SmoothCurve k₀)
    (Wz : C₀.toScheme.Opens) [hWz : IsAffine Wz.toScheme]
    [Algebra k₀ Γ(Wz.toScheme, ⊤)]
    (hAlg_Wz : ∀ c : k₀, algebraMap k₀ Γ(Wz.toScheme, ⊤) c =
      (Scheme.Opens.topIso Wz).inv ((C₀.str.appLE ⊤ Wz le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c)))
    (z₀ : C₀.toScheme) (hz₀ : z₀ ∈ Wz)
    (hz₀_ne : z₀ ≠ genericPoint C₀.toScheme)
    (p_A : Spec (.of Γ(Wz.toScheme, ⊤)))
    (hpA_def : p_A = Wz.toScheme.isoSpec.hom ⟨z₀, hz₀⟩)
    (p_Ω : Spec (.of (Ω ⊗[k₀] Γ(Wz.toScheme, ⊤))))
    (hp_map : (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight :
        Γ(Wz.toScheme, ⊤) →ₐ[k₀] Ω ⊗[k₀] Γ(Wz.toScheme, ⊤)).toRingHom)) p_Ω = p_A) :
    (∃ φ_A : Γ(Wz.toScheme, ⊤) →ₐ[k₀] k₀, p_A.asIdeal = RingHom.ker φ_A.toRingHom) ∧
      p_Ω.asIdeal = Ideal.map
        (Algebra.TensorProduct.includeRight :
          Γ(Wz.toScheme, ⊤) →ₐ[k₀] Ω ⊗[k₀] Γ(Wz.toScheme, ⊤)).toRingHom p_A.asIdeal := by
  let A := Γ(Wz.toScheme, ⊤)
  let z_W : Wz.toScheme := ⟨z₀, hz₀⟩
  let incR : A →+* Ω ⊗[k₀] A :=
    (Algebra.TensorProduct.includeRight : A →ₐ[k₀] Ω ⊗[k₀] A).toRingHom
  obtain ⟨e_κ, he_κ⟩ := isAlgClosed_residueField_equiv C₀ z₀ hz₀_ne
  let r_p : A →+* C₀.toScheme.residueField z₀ :=
    (C₀.toScheme.residue z₀).hom.comp
      ((C₀.toScheme.presheaf.germ Wz z₀ hz₀).hom.comp (Scheme.Opens.topIso Wz).hom.hom)
  let φ_A : A →ₐ[k₀] k₀ :=
    { toRingHom := e_κ.toRingHom.comp r_p
      commutes' := fun c => by
        change e_κ ((C₀.toScheme.residue z₀).hom ((C₀.toScheme.presheaf.germ Wz z₀ hz₀).hom
          ((Scheme.Opens.topIso Wz).hom (algebraMap k₀ A c)))) = c
        rw [hAlg_Wz c, (Scheme.Opens.topIso Wz).inv_hom_id_apply]
        exact he_κ Wz hz₀ c }
  have hpA_eq_ker : p_A.asIdeal = RingHom.ker φ_A.toRingHom := by
    have h1 : p_A = (isAffineOpen_top Wz.toScheme).primeIdealOf ⟨z_W, trivial⟩ := by
      rw [hpA_def, isAffineOpen_top_primeIdealOf]
    have hcl_z0 : IsClosed ({z₀} : Set C₀.toScheme) :=
      (isClosed_and_isDVR_stalk_of_ne_genericPoint C₀ z₀ hz₀_ne).1
    have hcl_Wz : IsClosed ({z_W} : Set Wz.toScheme) := by
      rw [show ({z_W} : Set Wz.toScheme) = Wz.ι ⁻¹' {z₀} from by
        ext x; exact Subtype.ext_iff]
      exact hcl_z0.preimage Wz.ι.continuous
    have hpA_max : p_A.asIdeal.IsMaximal := by
      rw [h1]
      exact (isAffineOpen_top Wz.toScheme).primeIdealOf_isMaximal_of_isClosed ⟨z_W, trivial⟩ hcl_Wz
    have hle : p_A.asIdeal ≤ RingHom.ker φ_A.toRingHom := by
      intro a ha
      rw [RingHom.mem_ker]
      change e_κ ((C₀.toScheme.residue z₀).hom ((C₀.toScheme.presheaf.germ Wz z₀ hz₀).hom
        ((Scheme.Opens.topIso Wz).hom a))) = 0
      rw [RingEquiv.map_eq_zero_iff]
      change (IsLocalRing.residue (C₀.toScheme.presheaf.stalk z₀)) _ = 0
      rw [IsLocalRing.residue_eq_zero_iff]
      let _ : Algebra A (Wz.toScheme.presheaf.stalk z_W) :=
        Wz.toScheme.presheaf.algebra_section_stalk (⟨z_W, trivial⟩ : (⊤ : Wz.toScheme.Opens))
      have hloc_Wz : IsLocalization.AtPrime (Wz.toScheme.presheaf.stalk z_W) p_A.asIdeal := by
        rw [h1]
        exact (isAffineOpen_top Wz.toScheme).isLocalization_stalk ⟨z_W, trivial⟩
      have ha_Wz : (Wz.toScheme.presheaf.germ ⊤ z_W trivial).hom a ∈
          IsLocalRing.maximalIdeal (Wz.toScheme.presheaf.stalk z_W) := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal
          (Rₚ := Wz.toScheme.presheaf.stalk z_W) p_A.asIdeal]
        exact Ideal.mem_map_of_mem _ ha
      have hgerm : (Wz.ι.stalkMap z_W).hom
          ((C₀.toScheme.presheaf.germ Wz z₀ hz₀).hom ((Scheme.Opens.topIso Wz).hom a)) =
          (Wz.toScheme.presheaf.germ ⊤ z_W trivial).hom a := by
        rw [← Wz.stalkIso_inv z_W]
        have hg_top : (Scheme.Opens.topIso Wz).hom ≫
            C₀.toScheme.presheaf.germ Wz z₀ hz₀ ≫
              (Wz.stalkIso z_W).inv =
            Wz.toScheme.presheaf.germ ⊤ z_W trivial := by
          dsimp [Scheme.Opens.topIso]
          change C₀.toScheme.presheaf.map (eqToIso Wz.ι_image_top.symm).op.hom ≫
              C₀.toScheme.presheaf.germ Wz z₀ hz₀ ≫ (Wz.stalkIso z_W).inv =
            Wz.toScheme.presheaf.germ ⊤ z_W trivial
          rw [show (eqToIso Wz.ι_image_top.symm).op.hom =
            (homOfLE Wz.ι_image_top.ge).op from Subsingleton.elim _ _,
            ← Category.assoc, C₀.toScheme.presheaf.germ_res]
          exact Wz.germ_stalkIso_inv ⊤ z_W trivial
        exact congrArg (fun φ : Γ(Wz.toScheme, ⊤) ⟶ CommRingCat.of _ => φ.hom a) hg_top
      have _ : IsIso (Wz.ι.stalkMap z_W) := inferInstance
      let eSt := (asIso (Wz.ι.stalkMap z_W)).commRingCatIsoToRingEquiv
      have h_im : eSt ((C₀.toScheme.presheaf.germ Wz z₀ hz₀).hom
          ((Scheme.Opens.topIso Wz).hom a)) ∈
          IsLocalRing.maximalIdeal (Wz.toScheme.presheaf.stalk z_W) := by
        change (Wz.ι.stalkMap z_W).hom
            ((C₀.toScheme.presheaf.germ Wz z₀ hz₀).hom ((Scheme.Opens.topIso Wz).hom a)) ∈ _
        rw [hgerm]
        exact ha_Wz
      intro hu
      exact IsLocalRing.notMem_maximalIdeal.mpr (hu.map eSt.toRingHom) h_im
    exact hpA_max.eq_of_le (RingHom.ker_ne_top _) hle
  let φ_tens : (Ω ⊗[k₀] A) →ₐ[Ω] Ω :=
    Algebra.TensorProduct.lift (AlgHom.id Ω Ω) ((Algebra.ofId k₀ Ω).comp φ_A) (fun _ _ => Commute.all _ _)
  let P_Ω : Ideal (Ω ⊗[k₀] A) := Ideal.map incR p_A.asIdeal
  have hker_tens : RingHom.ker φ_tens.toRingHom = P_Ω := by
    apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker] at hx
      have hsub : ∀ y : Ω ⊗[k₀] A, y - algebraMap Ω (Ω ⊗[k₀] A) (φ_tens y) ∈ P_Ω := fun y => by
        induction y using TensorProduct.inductionOn with
        | tmul w a =>
          have ha_mem : a - algebraMap k₀ A (φ_A a) ∈ p_A.asIdeal := by
            rw [hpA_eq_ker, RingHom.mem_ker, map_sub]
            change φ_A a - φ_A (algebraMap k₀ A (φ_A a)) = 0
            rw [AlgHom.commutes]
            exact sub_self _
          have htmul : w ⊗ₜ[k₀] a - algebraMap Ω (Ω ⊗[k₀] A) (φ_tens (w ⊗ₜ[k₀] a)) =
              (w ⊗ₜ[k₀] (1 : A)) * incR (a - algebraMap k₀ A (φ_A a)) := by
            change w ⊗ₜ[k₀] a - (w * algebraMap k₀ Ω (φ_A a)) ⊗ₜ[k₀] (1 : A) =
              (w ⊗ₜ[k₀] (1 : A)) * ((1 : Ω) ⊗ₜ[k₀] (a - algebraMap k₀ A (φ_A a)))
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.tmul_sub]
            congr 1
            rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
          rw [htmul]
          exact Ideal.mul_mem_left P_Ω _ (Ideal.mem_map_of_mem incR ha_mem)
        | add u v hu hv =>
          rw [map_add, map_add, show (u + v) - (algebraMap Ω _ (φ_tens u) +
              algebraMap Ω _ (φ_tens v)) = (u - algebraMap Ω _ (φ_tens u)) +
              (v - algebraMap Ω _ (φ_tens v)) from by ring]
          exact P_Ω.add_mem hu hv
      have hsubx := hsub x
      change φ_tens x = 0 at hx
      rw [hx, map_zero, sub_zero] at hsubx
      exact hsubx
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker]
      have ha0 : φ_A a = 0 := by
        rw [← RingHom.mem_ker]
        change a ∈ RingHom.ker φ_A.toRingHom
        rw [← hpA_eq_ker]
        exact ha
      change (1 : Ω) * algebraMap k₀ Ω (φ_A a) = 0
      rw [one_mul, ha0, map_zero]
  have hP_max : P_Ω.IsMaximal := by
    rw [← hker_tens]
    exact RingHom.ker_isMaximal_of_surjective φ_tens.toRingHom fun w =>
      ⟨w ⊗ₜ[k₀] 1, by simp [φ_tens]⟩
  have hP_le : P_Ω ≤ p_Ω.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    exact le_of_eq (congrArg PrimeSpectrum.asIdeal hp_map.symm)
  exact ⟨⟨φ_A, hpA_eq_ker⟩, (hP_max.eq_of_le p_Ω.isPrime.ne_top hP_le).symm⟩

private lemma baseChange_spec_stalk_map {k₀ Ω A : Type u} [Field k₀] [Field Ω] [CommRing A]
    [Algebra k₀ Ω] [Algebra k₀ A]
    {p_A : Spec (.of A)} {p_Ω : Spec (.of (Ω ⊗[k₀] A))}
    (incR : A →+* Ω ⊗[k₀] A)
    (hp_map : (Spec.map (CommRingCat.ofHom incR)) p_Ω = p_A)
    (hpΩ_eq : p_Ω.asIdeal = Ideal.map incR p_A.asIdeal) :
    Ideal.map ((Spec.map (CommRingCat.ofHom incR)).stalkMap p_Ω).hom
        (IsLocalRing.maximalIdeal ((Spec (.of A)).presheaf.stalk
          ((Spec.map (CommRingCat.ofHom incR)) p_Ω))) =
      IsLocalRing.maximalIdeal ((Spec (.of (Ω ⊗[k₀] A))).presheaf.stalk p_Ω) := by
  let S_A := (Spec (.of A)).presheaf.stalk p_A
  let S_Ω := (Spec (.of (Ω ⊗[k₀] A))).presheaf.stalk p_Ω
  let _ : Algebra Γ(Spec (.of A), ⊤) S_A :=
    (Spec (.of A)).presheaf.algebra_section_stalk (⟨p_A, trivial⟩ : (⊤ : (Spec (.of A)).Opens))
  let _ : Algebra Γ(Spec (.of (Ω ⊗[k₀] A)), ⊤) S_Ω :=
    (Spec (.of (Ω ⊗[k₀] A))).presheaf.algebra_section_stalk
      (⟨p_Ω, trivial⟩ : (⊤ : (Spec (.of (Ω ⊗[k₀] A))).Opens))
  let _ := (isAffineOpen_top (Spec (.of A))).isLocalization_stalk
    (⟨p_A, trivial⟩ : (⊤ : (Spec (.of A)).Opens))
  let _ := (isAffineOpen_top (Spec (.of (Ω ⊗[k₀] A)))).isLocalization_stalk
    (⟨p_Ω, trivial⟩ : (⊤ : (Spec (.of (Ω ⊗[k₀] A))).Opens))
  have hmap_germ : ∀ a : A, ((Spec.map (CommRingCat.ofHom incR)).stalkMap p_Ω).hom
      ((Spec (.of A)).presheaf.germ ⊤ ((Spec.map (CommRingCat.ofHom incR)) p_Ω) trivial
        ((Scheme.ΓSpecIso (.of A)).inv a)) =
      ((Spec (.of (Ω ⊗[k₀] A))).presheaf.germ ⊤ p_Ω trivial
        ((Scheme.ΓSpecIso (.of (Ω ⊗[k₀] A))).inv (incR a))) := fun a => by
    have hg := (Spec.map (CommRingCat.ofHom incR)).germ_stalkMap ⊤ p_Ω trivial
    have h1 := congrArg (fun φ : Γ(Spec (.of A), ⊤) ⟶ CommRingCat.of S_Ω =>
      φ ((Scheme.ΓSpecIso (.of A)).inv a)) hg
    have hnat := congrArg (fun φ : CommRingCat.of A ⟶ Γ(Spec (.of (Ω ⊗[k₀] A)), ⊤) => φ a)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom incR))
    change (Scheme.ΓSpecIso (.of (Ω ⊗[k₀] A))).inv (incR a) =
      (Spec.map (CommRingCat.ofHom incR)).appTop ((Scheme.ΓSpecIso (.of A)).inv a) at hnat
    have hres : (Spec (.of (Ω ⊗[k₀] A))).presheaf.germ
          ((Spec.map (CommRingCat.ofHom incR)) ⁻¹ᵁ ⊤) p_Ω trivial =
        (Spec (.of (Ω ⊗[k₀] A))).presheaf.map (homOfLE (le_top :
            (⊤ : (Spec (.of (Ω ⊗[k₀] A))).Opens) ≤
              (Spec.map (CommRingCat.ofHom incR)) ⁻¹ᵁ ⊤)).op ≫
          (Spec (.of (Ω ⊗[k₀] A))).presheaf.germ ⊤ p_Ω trivial :=
      ((Spec (.of (Ω ⊗[k₀] A))).presheaf.germ_res (homOfLE (le_top :
        (⊤ : (Spec (.of (Ω ⊗[k₀] A))).Opens) ≤
          (Spec.map (CommRingCat.ofHom incR)) ⁻¹ᵁ ⊤)) p_Ω trivial).symm
    have happ_top : (Spec.map (CommRingCat.ofHom incR)).app ⊤ ≫
        (Spec (.of (Ω ⊗[k₀] A))).presheaf.map (homOfLE (le_top :
            (⊤ : (Spec (.of (Ω ⊗[k₀] A))).Opens) ≤
              (Spec.map (CommRingCat.ofHom incR)) ⁻¹ᵁ ⊤)).op =
        (Spec.map (CommRingCat.ofHom incR)).appTop :=
      SimplyBranched.Padic.appLE_top_top_eq (Spec.map (CommRingCat.ofHom incR)) le_top
    have hcomp_app : ((Spec.map (CommRingCat.ofHom incR)).app ⊤ ≫
          (Spec (.of (Ω ⊗[k₀] A))).presheaf.germ
            ((Spec.map (CommRingCat.ofHom incR)) ⁻¹ᵁ ⊤) p_Ω trivial) =
        (Spec.map (CommRingCat.ofHom incR)).appTop ≫
          (Spec (.of (Ω ⊗[k₀] A))).presheaf.germ ⊤ p_Ω trivial :=
      (congrArg ((Spec.map (CommRingCat.ofHom incR)).app ⊤ ≫ ·) hres).trans
        (((Category.assoc _ _ _).symm).trans (congrArg (· ≫ _) happ_top))
    have h2 := congrArg (fun φ : Γ(Spec (.of A), ⊤) ⟶ CommRingCat.of S_Ω =>
      φ ((Scheme.ΓSpecIso (.of A)).inv a)) hcomp_app
    dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h1 h2
    exact h1.trans (h2.trans (congrArg
      (fun x => (Spec (.of (Ω ⊗[k₀] A))).presheaf.germ ⊤ p_Ω trivial x) hnat.symm))
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rw [Ideal.mem_comap]
    have _ : IsLocalHom ((Spec.map (CommRingCat.ofHom incR)).stalkMap p_Ω).hom := inferInstance
    by_contra hnot
    exact (IsLocalRing.notMem_maximalIdeal.mpr
      (IsLocalHom.map_nonunit _ (IsLocalRing.notMem_maximalIdeal.mp hnot))) hs
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := S_Ω)
        ((isAffineOpen_top (Spec (.of (Ω ⊗[k₀] A)))).primeIdealOf
          (⟨p_Ω, trivial⟩ : (⊤ : (Spec (.of (Ω ⊗[k₀] A))).Opens))).asIdeal]
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap]
    rw [isAffineOpen_top_primeIdealOf_Spec] at hr
    have hr' : (Scheme.ΓSpecIso (.of (Ω ⊗[k₀] A))).hom r ∈ p_Ω.asIdeal := hr
    rw [hpΩ_eq] at hr'
    have h_img_mem : ∀ x ∈ Ideal.map incR p_A.asIdeal,
        (Spec (.of (Ω ⊗[k₀] A))).presheaf.germ ⊤ p_Ω trivial
          ((Scheme.ΓSpecIso (.of (Ω ⊗[k₀] A))).inv x) ∈
        Ideal.map ((Spec.map (CommRingCat.ofHom incR)).stalkMap p_Ω).hom
          (IsLocalRing.maximalIdeal ((Spec (.of A)).presheaf.stalk
            ((Spec.map (CommRingCat.ofHom incR)) p_Ω))) := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, ha, rfl⟩
        rw [← hmap_germ a]
        refine Ideal.mem_map_of_mem _ ?_
        have ha_loc : (Spec (.of A)).presheaf.germ ⊤ ((Spec.map (CommRingCat.ofHom incR)) p_Ω)
            trivial ((Scheme.ΓSpecIso (.of A)).inv a) ∈
            IsLocalRing.maximalIdeal ((Spec (.of A)).presheaf.stalk
              ((Spec.map (CommRingCat.ofHom incR)) p_Ω)) := by
          rw [hp_map]
          rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := S_A)
            ((isAffineOpen_top (Spec (.of A))).primeIdealOf
              (⟨p_A, trivial⟩ : (⊤ : (Spec (.of A)).Opens))).asIdeal]
          refine Ideal.mem_map_of_mem _ ?_
          rw [isAffineOpen_top_primeIdealOf_Spec]
          change (Scheme.ΓSpecIso (.of A)).hom ((Scheme.ΓSpecIso (.of A)).inv a) ∈ p_A.asIdeal
          rw [(Scheme.ΓSpecIso (.of A)).inv_hom_id_apply]
          exact ha
        exact ha_loc
      · rw [map_zero, map_zero]; exact Ideal.zero_mem _
      · intro u v _ _ hu hv; rw [map_add, map_add]; exact Ideal.add_mem _ hu hv
      · intro s u _ hu
        rw [smul_eq_mul, map_mul, map_mul]
        exact Ideal.mul_mem_left _ _ hu
    have hfin := h_img_mem ((Scheme.ΓSpecIso (.of (Ω ⊗[k₀] A))).hom r) hr'
    rw [(Scheme.ΓSpecIso (.of (Ω ⊗[k₀] A))).hom_inv_id_apply] at hfin
    exact hfin

private lemma open_genericPoint_closure {X : Scheme.{u}} [IsIntegral X]
    (U : X.Opens) (x : X) (hx : x ∈ U) :
    IsGenericPoint (⟨genericPoint X, (genericPoint_specializes x).mem_open U.isOpen hx⟩ :
      U.toScheme) Set.univ := by
  rw [isGenericPoint_def]
  apply Set.eq_univ_iff_forall.mpr
  intro ⟨w, hw⟩
  have hmem : w ∈ closure {genericPoint X} := by
    rw [genericPoint_closure X]; exact Set.mem_univ w
  have hgen_U : genericPoint X ∈ U := (genericPoint_specializes x).mem_open U.isOpen hx
  have hsub_cl := U.isOpenEmbedding'.isInducing.closure_eq_preimage_closure_image
    {⟨genericPoint X, hgen_U⟩}
  have h_in : (⟨w, hw⟩ : _) ∈ Subtype.val ⁻¹' closure (Subtype.val '' {⟨genericPoint X, hgen_U⟩}) := by
    rw [Set.mem_preimage, Set.image_singleton]
    exact hmem
  exact hsub_cl.symm.subset h_in

private lemma homeomorph_iso_genericPoint_eq_bot {X : Scheme.{u}} [IsIntegral X]
    (U : X.Opens) (x : X) (hx : x ∈ U) {R : Type u} [CommRing R] [IsDomain R]
    (e : U.toScheme ≅ Spec (.of R)) :
    e.hom ⟨genericPoint X, (genericPoint_specializes x).mem_open U.isOpen hx⟩ =
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) := by
  let pt : U.toScheme := ⟨genericPoint X, (genericPoint_specializes x).mem_open U.isOpen hx⟩
  have hW_gen : closure ({pt} : Set U.toScheme) = Set.univ :=
    isGenericPoint_def.mp (open_genericPoint_closure U x hx)
  have hp_gen : IsGenericPoint (e.hom pt) Set.univ := by
    rw [isGenericPoint_def]
    have hcl := e.hom.homeomorph.image_closure ({pt} : Set U.toScheme)
    rw [Set.image_singleton, hW_gen, Set.image_univ, e.hom.homeomorph.surjective.range_eq] at hcl
    exact hcl.symm
  have hw0_gen : IsGenericPoint (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) Set.univ := by
    rw [isGenericPoint_def, PrimeSpectrum.closure_singleton]
    exact PrimeSpectrum.zeroLocus_bot
  exact hp_gen.eq hw0_gen

set_option backward.isDefEq.respectTransparency false in
/-- Base change of a smooth curve `C₀ / k₀` (`k₀` algebraically closed) to `Ω / k₀` preserves
closed points and maps uniformizers of `C₀` to uniformizers of `C₀ ×_{k₀} Ω`. -/
lemma baseChange_preserve_uniformizer {k₀ Ω : Type u} [Field k₀] [IsAlgClosed k₀]
    [Field Ω] [Algebra k₀ Ω] (C₀ : SmoothCurve k₀) (z : (C₀.baseChange Ω).toScheme)
    (hz₀_ne : pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))) C₀.str z ≠
      genericPoint C₀.toScheme) :
    z ≠ genericPoint (C₀.baseChange Ω).toScheme ∧
      Ideal.map
        ((pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))) C₀.str).stalkMap z).hom
        (IsLocalRing.maximalIdeal (C₀.toScheme.presheaf.stalk
          (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))) C₀.str z))) =
      IsLocalRing.maximalIdeal ((C₀.baseChange Ω).toScheme.presheaf.stalk z) := by
  let φ_Ω : Spec (.of Ω) ⟶ Spec (.of k₀) := Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))
  let CΩ := C₀.baseChange Ω
  let q_C : CΩ.toScheme ⟶ C₀.toScheme := pullback.snd φ_Ω C₀.str
  obtain ⟨Wz, hWz, hz₀, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := q_C z) (U := ⊤) trivial
  let WΩ : CΩ.toScheme.Opens := q_C ⁻¹ᵁ Wz
  have hzW : z ∈ WΩ := hz₀
  have _ : IsAffineHom q_C := MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsAffineHom φ_Ω))
  have hWΩ : IsAffineOpen WΩ := hWz.preimage q_C
  let _ : IsAffine Wz.toScheme := hWz
  let _ : IsAffine WΩ.toScheme := hWΩ
  let A := Γ(Wz.toScheme, ⊤)
  let _ : Algebra k₀ A :=
    ((Scheme.ΓSpecIso (.of k₀)).inv ≫ C₀.str.appLE ⊤ Wz le_top ≫
      (Scheme.Opens.topIso Wz).inv).hom.toAlgebra
  have hWz_over : Wz.toScheme.isoSpec.inv ≫ Wz.ι ≫ C₀.str =
      Spec.map (CommRingCat.ofHom (algebraMap k₀ A)) := by
    have hnat : Wz.toScheme.isoSpec.hom ≫ Spec.map ((Wz.ι ≫ C₀.str).appTop) =
        (Wz.ι ≫ C₀.str) ≫ (Spec (.of k₀)).isoSpec.hom :=
      ΓSpec.adjunction.unit_naturality (Wz.ι ≫ C₀.str)
    have hinv : Wz.toScheme.isoSpec.inv ≫ Wz.ι ≫ C₀.str =
        Spec.map ((Wz.ι ≫ C₀.str).appTop) ≫ (Spec (.of k₀)).isoSpec.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hinv, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    congr 1
    ext c
    dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    change ((Wz.ι ≫ C₀.str).appTop) ((Scheme.ΓSpecIso (.of k₀)).inv c) = algebraMap k₀ A c
    have hpre_Wz : (⊤ : Wz.toScheme.Opens) ≤ Wz.ι ⁻¹ᵁ Wz := fun p _ => p.2
    have hcomp : C₀.str.appLE ⊤ Wz le_top ≫ Wz.ι.appLE Wz ⊤ hpre_Wz =
        (Wz.ι ≫ C₀.str).appLE ⊤ ⊤ le_top :=
      Wz.ι.appLE_comp_appLE C₀.str ⊤ Wz ⊤ le_top hpre_Wz
    have h_appTop : (Wz.ι ≫ C₀.str).appLE ⊤ ⊤ le_top = (Wz.ι ≫ C₀.str).appTop :=
      SimplyBranched.Padic.appLE_top_top_eq (Wz.ι ≫ C₀.str) le_top
    have h_topInv : Wz.ι.appLE Wz ⊤ hpre_Wz = (Scheme.Opens.topIso Wz).inv := by
      rw [Scheme.Opens.ι_appLE]
      dsimp [Scheme.Opens.topIso]
      exact congrArg C₀.toScheme.presheaf.map (Subsingleton.elim _ _)
    rw [h_appTop, h_topInv] at hcomp
    have h1 := congrArg (fun φ : Γ(Spec (.of k₀), ⊤) ⟶ A => φ ((Scheme.ΓSpecIso (.of k₀)).inv c)) hcomp
    exact h1.symm
  let q_W : WΩ.toScheme ⟶ Wz.toScheme :=
    IsOpenImmersion.lift Wz.ι (WΩ.ι ≫ q_C) (by rintro _ ⟨w, rfl⟩; exact ⟨⟨q_C w.1, w.2⟩, rfl⟩)
  have hq_W : q_W ≫ Wz.ι = WΩ.ι ≫ q_C := IsOpenImmersion.lift_fac _ _ _
  have hcond_pb : (WΩ.ι ≫ CΩ.str) ≫ φ_Ω = q_W ≫ Wz.ι ≫ C₀.str := by
    rw [← Category.assoc q_W, hq_W, Category.assoc, Category.assoc]
    exact congrArg (WΩ.ι ≫ ·) pullback.condition
  let P_W : Scheme := Limits.pullback φ_Ω (Wz.ι ≫ C₀.str)
  have hcond_lift : pullback.fst φ_Ω (Wz.ι ≫ C₀.str) ≫ φ_Ω =
      (pullback.snd φ_Ω (Wz.ι ≫ C₀.str) ≫ Wz.ι) ≫ C₀.str := by
    rw [pullback.condition, Category.assoc]
  let liftW : P_W ⟶ CΩ.toScheme :=
    pullback.lift (pullback.fst φ_Ω (Wz.ι ≫ C₀.str))
      (pullback.snd φ_Ω (Wz.ι ≫ C₀.str) ≫ Wz.ι) hcond_lift
  have hmem_liftW : Set.range liftW ⊆ Set.range WΩ.ι := by
    rintro _ ⟨w, rfl⟩
    refine ⟨⟨_, ?_⟩, rfl⟩
    have hsnd := congrArg (fun f : P_W ⟶ C₀.toScheme => f w)
      (pullback.lift_snd (pullback.fst φ_Ω (Wz.ι ≫ C₀.str))
        (pullback.snd φ_Ω (Wz.ι ≫ C₀.str) ≫ Wz.ι) hcond_lift)
    change q_C (liftW w) = Wz.ι ((pullback.snd φ_Ω (Wz.ι ≫ C₀.str)) w) at hsnd
    change q_C (liftW w) ∈ Wz
    rw [hsnd]
    exact ((pullback.snd φ_Ω (Wz.ι ≫ C₀.str)) w).2
  let eW_pb : WΩ.toScheme ≅ P_W :=
    { hom := pullback.lift (WΩ.ι ≫ CΩ.str) q_W hcond_pb
      inv := IsOpenImmersion.lift WΩ.ι liftW hmem_liftW
      hom_inv_id := by
        apply (cancel_mono WΩ.ι).mp
        rw [Category.assoc, IsOpenImmersion.lift_fac, Category.id_comp]
        apply pullback.hom_ext
        · calc
            (pullback.lift (WΩ.ι ≫ CΩ.str) q_W hcond_pb ≫ liftW) ≫ CΩ.str
                = pullback.lift (WΩ.ι ≫ CΩ.str) q_W hcond_pb ≫ (liftW ≫ CΩ.str) :=
                    Category.assoc _ _ _
            _ = pullback.lift (WΩ.ι ≫ CΩ.str) q_W hcond_pb ≫
                  pullback.fst φ_Ω (Wz.ι ≫ C₀.str) := by
                    congr 1
                    exact pullback.lift_fst (pullback.fst φ_Ω (Wz.ι ≫ C₀.str))
                      (pullback.snd φ_Ω (Wz.ι ≫ C₀.str) ≫ Wz.ι) hcond_lift
            _ = WΩ.ι ≫ CΩ.str := pullback.lift_fst (WΩ.ι ≫ CΩ.str) q_W hcond_pb
        · calc
            (pullback.lift (WΩ.ι ≫ CΩ.str) q_W hcond_pb ≫ liftW) ≫ q_C
                = pullback.lift (WΩ.ι ≫ CΩ.str) q_W hcond_pb ≫ (liftW ≫ q_C) :=
                    Category.assoc _ _ _
            _ = pullback.lift (WΩ.ι ≫ CΩ.str) q_W hcond_pb ≫
                  (pullback.snd φ_Ω (Wz.ι ≫ C₀.str) ≫ Wz.ι) := by
                    congr 1
                    exact pullback.lift_snd (pullback.fst φ_Ω (Wz.ι ≫ C₀.str))
                      (pullback.snd φ_Ω (Wz.ι ≫ C₀.str) ≫ Wz.ι) hcond_lift
            _ = (pullback.lift (WΩ.ι ≫ CΩ.str) q_W hcond_pb ≫
                  pullback.snd φ_Ω (Wz.ι ≫ C₀.str)) ≫ Wz.ι :=
                    (Category.assoc _ _ _).symm
            _ = q_W ≫ Wz.ι := by
                    congr 1
                    exact pullback.lift_snd (WΩ.ι ≫ CΩ.str) q_W hcond_pb
            _ = WΩ.ι ≫ q_C := hq_W
      inv_hom_id := by
        apply pullback.hom_ext
        · calc
            (IsOpenImmersion.lift WΩ.ι liftW hmem_liftW ≫
                pullback.lift (WΩ.ι ≫ CΩ.str) q_W hcond_pb) ≫ pullback.fst φ_Ω (Wz.ι ≫ C₀.str)
                = IsOpenImmersion.lift WΩ.ι liftW hmem_liftW ≫
                    (pullback.lift (WΩ.ι ≫ CΩ.str) q_W hcond_pb ≫ pullback.fst φ_Ω (Wz.ι ≫ C₀.str)) :=
                    Category.assoc _ _ _
            _ = IsOpenImmersion.lift WΩ.ι liftW hmem_liftW ≫ (WΩ.ι ≫ CΩ.str) := by
                    congr 1
                    exact pullback.lift_fst (WΩ.ι ≫ CΩ.str) q_W hcond_pb
            _ = (IsOpenImmersion.lift WΩ.ι liftW hmem_liftW ≫ WΩ.ι) ≫ CΩ.str :=
                    (Category.assoc _ _ _).symm
            _ = liftW ≫ CΩ.str := by
                    congr 1
                    exact IsOpenImmersion.lift_fac WΩ.ι liftW hmem_liftW
            _ = pullback.fst φ_Ω (Wz.ι ≫ C₀.str) :=
                    pullback.lift_fst (pullback.fst φ_Ω (Wz.ι ≫ C₀.str))
                      (pullback.snd φ_Ω (Wz.ι ≫ C₀.str) ≫ Wz.ι) hcond_lift
            _ = 𝟙 (Limits.pullback φ_Ω (Wz.ι ≫ C₀.str)) ≫ pullback.fst φ_Ω (Wz.ι ≫ C₀.str) :=
                    (Category.id_comp _).symm
        · apply (cancel_mono Wz.ι).mp
          calc
            ((IsOpenImmersion.lift WΩ.ι liftW hmem_liftW ≫
                pullback.lift (WΩ.ι ≫ CΩ.str) q_W hcond_pb) ≫ pullback.snd φ_Ω (Wz.ι ≫ C₀.str)) ≫ Wz.ι
                = IsOpenImmersion.lift WΩ.ι liftW hmem_liftW ≫
                    ((pullback.lift (WΩ.ι ≫ CΩ.str) q_W hcond_pb ≫
                      pullback.snd φ_Ω (Wz.ι ≫ C₀.str)) ≫ Wz.ι) := by
                    simp only [Category.assoc]
            _ = IsOpenImmersion.lift WΩ.ι liftW hmem_liftW ≫ (q_W ≫ Wz.ι) := by
                    congr 2
                    exact pullback.lift_snd (WΩ.ι ≫ CΩ.str) q_W hcond_pb
            _ = (IsOpenImmersion.lift WΩ.ι liftW hmem_liftW ≫ WΩ.ι) ≫ q_C := by
                    rw [hq_W, Category.assoc]
            _ = liftW ≫ q_C := by
                    congr 1
                    exact IsOpenImmersion.lift_fac WΩ.ι liftW hmem_liftW
            _ = pullback.snd φ_Ω (Wz.ι ≫ C₀.str) ≫ Wz.ι :=
                    pullback.lift_snd (pullback.fst φ_Ω (Wz.ι ≫ C₀.str))
                      (pullback.snd φ_Ω (Wz.ι ≫ C₀.str) ≫ Wz.ι) hcond_lift
            _ = (𝟙 (Limits.pullback φ_Ω (Wz.ι ≫ C₀.str)) ≫
                  pullback.snd φ_Ω (Wz.ι ≫ C₀.str)) ≫ Wz.ι := by
                    rw [Category.id_comp] }
  let eW_spec : Limits.pullback φ_Ω (Wz.ι ≫ C₀.str) ≅
      Limits.pullback φ_Ω (Spec.map (CommRingCat.ofHom (algebraMap k₀ A))) :=
    { hom := pullback.map φ_Ω (Wz.ι ≫ C₀.str) φ_Ω (Spec.map (CommRingCat.ofHom (algebraMap k₀ A)))
        (𝟙 _) Wz.toScheme.isoSpec.hom (𝟙 _) (by simp) (by
          rw [Category.comp_id, ← hWz_over, ← Category.assoc, Iso.hom_inv_id, Category.id_comp])
      inv := pullback.map φ_Ω (Spec.map (CommRingCat.ofHom (algebraMap k₀ A))) φ_Ω (Wz.ι ≫ C₀.str)
        (𝟙 _) Wz.toScheme.isoSpec.inv (𝟙 _) (by simp) (by
          rw [Category.comp_id, hWz_over])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let eW : WΩ.toScheme ≅ Spec (.of (Ω ⊗[k₀] A)) :=
    eW_pb.trans (eW_spec.trans (pullbackSpecIso k₀ Ω A))
  have heW_comm : eW.hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : A →ₐ[k₀] Ω ⊗[k₀] A).toRingHom) =
      q_W ≫ Wz.toScheme.isoSpec.hom := by
    dsimp [eW]
    rw [Category.assoc, Category.assoc, pullbackSpecIso_hom_snd, ← Category.assoc]
    calc
      (eW_pb.hom ≫ eW_spec.hom) ≫ pullback.snd _ _
          = eW_pb.hom ≫ (eW_spec.hom ≫ pullback.snd _ _) := Category.assoc _ _ _
      _ = eW_pb.hom ≫ pullback.snd _ _ ≫ Wz.toScheme.isoSpec.hom := by
          dsimp [eW_spec]; rw [pullback.lift_snd]
      _ = (eW_pb.hom ≫ pullback.snd _ _) ≫ Wz.toScheme.isoSpec.hom := (Category.assoc _ _ _).symm
      _ = q_W ≫ Wz.toScheme.isoSpec.hom := by dsimp [eW_pb]; rw [pullback.lift_snd]
  let p_A : Spec (.of A) := Wz.toScheme.isoSpec.hom ⟨q_C z, hz₀⟩
  let p_Ω : Spec (.of (Ω ⊗[k₀] A)) := eW.hom ⟨z, hzW⟩
  have hp_map : (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : A →ₐ[k₀] Ω ⊗[k₀] A).toRingHom)) p_Ω = p_A := by
    have h1 := congrArg (fun f : WΩ.toScheme ⟶ Spec (.of A) => f ⟨z, hzW⟩) heW_comm
    change _ = Wz.toScheme.isoSpec.hom (q_W ⟨z, hzW⟩) at h1
    have hq_pt : q_W ⟨z, hzW⟩ = ⟨q_C z, hz₀⟩ := by
      apply Subtype.ext
      exact congrArg (fun f : WΩ.toScheme ⟶ C₀.toScheme => f ⟨z, hzW⟩) hq_W
    rw [hq_pt] at h1
    exact h1
  let incR : A →+* Ω ⊗[k₀] A :=
    (Algebra.TensorProduct.includeRight : A →ₐ[k₀] Ω ⊗[k₀] A).toRingHom
  obtain ⟨⟨φ_A, hpA_eq_ker⟩, hpΩ_eq⟩ :=
    baseChange_tensor_prime_eq_map C₀ Wz (fun _ => rfl) (q_C z) hz₀ hz₀_ne p_A rfl p_Ω hp_map
  have _ : Nonempty Wz.toScheme := ⟨⟨q_C z, hz₀⟩⟩
  have _ : IsIntegral Wz.toScheme := isIntegral_of_isOpenImmersion Wz.ι
  have _ : IsDomain A := inferInstance
  have _ : Nonempty WΩ.toScheme := ⟨⟨z, hzW⟩⟩
  have _ : IsIntegral WΩ.toScheme := isIntegral_of_isOpenImmersion WΩ.ι
  have _ : IsIso eW.inv.appTop := inferInstance
  have _ : IsDomain (Ω ⊗[k₀] A) :=
    ((asIso eW.inv.appTop ≪≫ Scheme.ΓSpecIso (.of (Ω ⊗[k₀] A))).symm.commRingCatIsoToRingEquiv
      ).toMulEquiv.isDomain Γ(WΩ.toScheme, ⊤)
  constructor
  · intro hz_eq
    have hpA_ne_bot : p_A.asIdeal ≠ ⊥ := by
      intro hbot
      let eWz : Wz.toScheme ≅ Spec (.of A) := Wz.toScheme.isoSpec
      have hgen_pA := homeomorph_iso_genericPoint_eq_bot Wz (q_C z) hz₀ eWz
      have heq_pt := eWz.hom.homeomorph.injective
        (PrimeSpectrum.ext (hbot.trans (congrArg PrimeSpectrum.asIdeal hgen_pA).symm))
      exact hz₀_ne (congrArg (fun p : Wz.toScheme => p.1) heq_pt)
    obtain ⟨t, ht_mem, ht_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpA_ne_bot
    have htmul_ne : (1 : Ω) ⊗ₜ[k₀] t ≠ 0 := one_tmul_ne_zero ht_ne
    have ht_pΩ : incR t ∈ p_Ω.asIdeal := by rw [hpΩ_eq]; exact Ideal.mem_map_of_mem incR ht_mem
    have hpΩ_ne_bot : p_Ω.asIdeal ≠ ⊥ := fun hbot => htmul_ne (Ideal.mem_bot.mp (hbot ▸ ht_pΩ))
    have hgen_WΩ : genericPoint CΩ.toScheme ∈ WΩ :=
      (genericPoint_specializes z).mem_open WΩ.isOpen hzW
    have hgen_pΩ := homeomorph_iso_genericPoint_eq_bot WΩ z hzW eW
    apply hpΩ_ne_bot
    change (eW.hom ⟨z, hzW⟩).asIdeal = ⊥
    rw [show (⟨z, hzW⟩ : WΩ.toScheme) = ⟨genericPoint CΩ.toScheme, hgen_WΩ⟩ from Subtype.ext hz_eq,
      hgen_pΩ]
  · have hspec_map : Ideal.map ((Spec.map (CommRingCat.ofHom incR)).stalkMap p_Ω).hom
        (IsLocalRing.maximalIdeal ((Spec (.of A)).presheaf.stalk
          ((Spec.map (CommRingCat.ofHom incR)) p_Ω))) =
        IsLocalRing.maximalIdeal ((Spec (.of (Ω ⊗[k₀] A))).presheaf.stalk p_Ω) :=
      baseChange_spec_stalk_map incR hp_map hpΩ_eq
    have hW_map : Ideal.map (q_W.stalkMap ⟨z, hzW⟩).hom
        (IsLocalRing.maximalIdeal (Wz.toScheme.presheaf.stalk (q_W ⟨z, hzW⟩))) =
        IsLocalRing.maximalIdeal (WΩ.toScheme.presheaf.stalk ⟨z, hzW⟩) := by
      have _ : IsIso (eW.hom.stalkMap ⟨z, hzW⟩) := inferInstance
      have _ : IsIso (Wz.toScheme.isoSpec.hom.stalkMap (q_W ⟨z, hzW⟩)) := inferInstance
      let eCongrA_iso := (Spec (.of A)).presheaf.stalkCongr
        (.of_eq (congrArg (fun f : WΩ.toScheme ⟶ Spec (.of A) => f ⟨z, hzW⟩) heW_comm))
      let eCongrA := eCongrA_iso.commRingCatIsoToRingEquiv
      let e1 := (asIso (Wz.toScheme.isoSpec.hom.stalkMap (q_W ⟨z, hzW⟩))).commRingCatIsoToRingEquiv
      let e2 := (asIso (eW.hom.stalkMap ⟨z, hzW⟩)).commRingCatIsoToRingEquiv
      have hm1 : Ideal.map (eCongrA.trans e1).toRingHom
          (IsLocalRing.maximalIdeal ((Spec (.of A)).presheaf.stalk
            ((Spec.map (CommRingCat.ofHom incR)) p_Ω))) =
          IsLocalRing.maximalIdeal (Wz.toScheme.presheaf.stalk (q_W ⟨z, hzW⟩)) :=
        ringEquiv_map_maximalIdeal (eCongrA.trans e1)
      have hm2 : Ideal.map e2.toRingHom
          (IsLocalRing.maximalIdeal ((Spec (.of (Ω ⊗[k₀] A))).presheaf.stalk p_Ω)) =
          IsLocalRing.maximalIdeal (WΩ.toScheme.presheaf.stalk ⟨z, hzW⟩) :=
        ringEquiv_map_maximalIdeal e2
      have hc := Scheme.Hom.stalkMap_congr_hom _ _ heW_comm ⟨z, hzW⟩
      rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp, ← Category.assoc] at hc
      have hc' : e2.toRingHom.comp ((Spec.map (CommRingCat.ofHom incR)).stalkMap p_Ω).hom =
          (q_W.stalkMap ⟨z, hzW⟩).hom.comp (eCongrA.trans e1).toRingHom :=
        congrArg CommRingCat.Hom.hom hc
      have h_eq : Ideal.map (q_W.stalkMap ⟨z, hzW⟩).hom (Ideal.map (eCongrA.trans e1).toRingHom
          (IsLocalRing.maximalIdeal ((Spec (.of A)).presheaf.stalk
            ((Spec.map (CommRingCat.ofHom incR)) p_Ω)))) =
          Ideal.map e2.toRingHom (Ideal.map ((Spec.map (CommRingCat.ofHom incR)).stalkMap p_Ω).hom
            (IsLocalRing.maximalIdeal ((Spec (.of A)).presheaf.stalk
              ((Spec.map (CommRingCat.ofHom incR)) p_Ω)))) := by
        rw [Ideal.map_map, Ideal.map_map, ← hc']
      rw [← hm1, h_eq, hspec_map, hm2]
    have hc_base := Scheme.Hom.stalkMap_congr_hom _ _ hq_W ⟨z, hzW⟩
    rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at hc_base
    have _ : IsIso (WΩ.ι.stalkMap ⟨z, hzW⟩) := inferInstance
    have _ : IsIso (Wz.ι.stalkMap (q_W ⟨z, hzW⟩)) := inferInstance
    let eCongrC_iso := C₀.toScheme.presheaf.stalkCongr
      (.of_eq (congrArg (fun f : WΩ.toScheme ⟶ C₀.toScheme => f ⟨z, hzW⟩) hq_W))
    let eCongrC := eCongrC_iso.commRingCatIsoToRingEquiv
    let eWz := (asIso (Wz.ι.stalkMap (q_W ⟨z, hzW⟩))).commRingCatIsoToRingEquiv
    let eWΩ := (asIso (WΩ.ι.stalkMap ⟨z, hzW⟩)).commRingCatIsoToRingEquiv
    have hm_Wz : Ideal.map (eCongrC.symm.trans eWz).toRingHom
        (IsLocalRing.maximalIdeal (C₀.toScheme.presheaf.stalk (q_C z))) =
        IsLocalRing.maximalIdeal (Wz.toScheme.presheaf.stalk (q_W ⟨z, hzW⟩)) :=
      ringEquiv_map_maximalIdeal (eCongrC.symm.trans eWz)
    have hm_WΩ : Ideal.map eWΩ.toRingHom (IsLocalRing.maximalIdeal (CΩ.toScheme.presheaf.stalk z)) =
        IsLocalRing.maximalIdeal (WΩ.toScheme.presheaf.stalk ⟨z, hzW⟩) :=
      ringEquiv_map_maximalIdeal eWΩ
    have hc_base_inv : (eCongrC_iso.inv ≫ Wz.ι.stalkMap (q_W ⟨z, hzW⟩)) ≫ q_W.stalkMap ⟨z, hzW⟩ =
        q_C.stalkMap z ≫ WΩ.ι.stalkMap ⟨z, hzW⟩ := by
      rw [Category.assoc, hc_base, ← Category.assoc, eCongrC_iso.inv_hom_id, Category.id_comp]
      rfl
    have hcomp_hom : eWΩ.toRingHom.comp (q_C.stalkMap z).hom =
        (q_W.stalkMap ⟨z, hzW⟩).hom.comp (eCongrC.symm.trans eWz).toRingHom :=
      (congrArg CommRingCat.Hom.hom hc_base_inv).symm
    have hstep : Ideal.map eWΩ.toRingHom (Ideal.map (q_C.stalkMap z).hom
        (IsLocalRing.maximalIdeal (C₀.toScheme.presheaf.stalk (q_C z)))) =
        Ideal.map eWΩ.toRingHom (IsLocalRing.maximalIdeal (CΩ.toScheme.presheaf.stalk z)) := by
      rw [Ideal.map_map, hcomp_hom, ← Ideal.map_map, hm_Wz, hW_map, hm_WΩ]
    let eWΩ' : ↑(CΩ.toScheme.presheaf.stalk z) ≃+* ↑(WΩ.toScheme.presheaf.stalk ⟨z, hzW⟩) := eWΩ
    have hstep' : Ideal.map eWΩ'.toRingHom (Ideal.map (q_C.stalkMap z).hom
        (IsLocalRing.maximalIdeal (C₀.toScheme.presheaf.stalk (q_C z)))) =
        Ideal.map eWΩ'.toRingHom (IsLocalRing.maximalIdeal (CΩ.toScheme.presheaf.stalk z)) :=
      hstep
    have hc_symm := congrArg (Ideal.comap eWΩ'.toRingHom) hstep'
    rwa [Ideal.comap_map_of_bijective eWΩ'.toRingHom eWΩ'.bijective,
      Ideal.comap_map_of_bijective eWΩ'.toRingHom eWΩ'.bijective] at hc_symm

private lemma pointsOfHom_toProjectiveSpaceAtUniverse_aux {X : Scheme.{u}} {n : ℕ}
    {L : X.Modules} [IsInvertibleModule X L]
    (s : Fin (n + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s) :
    pointsOfHom (toProjectiveSpaceAtUniverse s hs) = ⟦GeneratingTuple.mk' L s hs⟧ :=
  Quotient.sound (isomorphic_tautological_of_isPinned fun i => ι_toProjectiveSpaceAtUniverse s hs i)

private lemma hom_comp_toIntegral_eq {X S : Scheme.{u}} {n : ℕ}
    (g : X ⟶ projectiveSpaceOver n S) :
    g ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      toProjectiveSpaceAtUniverse
        (pullbackTuple g (tautological (projectiveSpaceOver.toIntegralAtUniverse n S))).coord
        (pullbackTuple g (tautological (projectiveSpaceOver.toIntegralAtUniverse n S))).generates := by
  let t₀ := tautological (projectiveSpaceOver.toIntegralAtUniverse n S)
  apply pointsOfHom_injective
  have hpin := isPinned_tautological (projectiveSpaceOver.toIntegralAtUniverse n S)
  have heq : pointsOfHom (projectiveSpaceOver.toIntegralAtUniverse n S) = ⟦t₀⟧ :=
    Quotient.sound (isomorphic_tautological_of_isPinned hpin)
  rw [pointsOfHom_comp, heq, pullbackPoints_mk]
  exact (pointsOfHom_toProjectiveSpaceAtUniverse_aux (pullbackTuple g t₀).coord
    (pullbackTuple g t₀).generates).symm

private lemma fromSpecStalk_preimage_eq_top {X : Scheme.{u}} {x : X} {U : X.Opens} (hxU : x ∈ U) :
    X.fromSpecStalk x ⁻¹ᵁ U = ⊤ := by
  refine eq_top_iff.mpr fun p _ => ?_
  have hr : (X.fromSpecStalk x) p ∈ Set.range (X.fromSpecStalk x) := ⟨p, rfl⟩
  rw [Scheme.range_fromSpecStalk] at hr
  exact hr.mem_open U.isOpen hxU

private lemma fromSpecStalk_appLE_germ {X : Scheme.{u}} {x : X} {U : X.Opens} (hxU : x ∈ U) :
    (X.fromSpecStalk x).appLE U ⊤ (fromSpecStalk_preimage_eq_top hxU).ge =
      X.presheaf.germ U x hxU ≫ (Scheme.ΓSpecIso (X.presheaf.stalk x)).inv := by
  dsimp [Scheme.Hom.appLE]
  rw [X.fromSpecStalk_app hxU, Category.assoc, Category.assoc,
    ← (Spec (X.presheaf.stalk x)).presheaf.map_comp,
    show (homOfLE le_top).op ≫ (homOfLE (fromSpecStalk_preimage_eq_top hxU).ge).op =
      (𝟙 (op ⊤) : op (⊤ : (Spec (X.presheaf.stalk x)).Opens) ⟶ _) from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id, Category.comp_id]

private lemma spec_map_comp_fromSpecStalk_appLE_apply {X : Scheme.{u}} {x : X} {U : X.Opens}
    (hxU : x ∈ U) {R' : Type u} [CommRing R'] (φ : X.presheaf.stalk x ⟶ CommRingCat.of R')
    (hpre : (Spec.map φ ≫ X.fromSpecStalk x) ⁻¹ᵁ U = ⊤) (a : Γ(X, U)) :
    (Spec.map φ ≫ X.fromSpecStalk x).appLE U ⊤ hpre.ge a =
      (Scheme.ΓSpecIso (.of R')).inv (φ.hom ((X.presheaf.germ U x hxU).hom a)) := by
  have hcomp := (Spec.map φ).appLE_comp_appLE (X.fromSpecStalk x)
    U ⊤ ⊤ (fromSpecStalk_preimage_eq_top hxU).ge le_rfl
  have h1 := congrArg (fun ψ : Γ(X, U) ⟶ Γ(Spec (.of R'), ⊤) => ψ a) hcomp
  change _ = (Spec.map φ ≫ X.fromSpecStalk x).appLE U ⊤ hpre.ge a at h1
  rw [← h1, fromSpecStalk_appLE_germ hxU]
  dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  have hmap_spec : ((Spec.map φ).appLE ⊤ ⊤ (by simp)) = (Spec.map φ).appTop := by
    change (Spec.map φ).app ⊤ ≫ (Spec (.of R')).presheaf.map (homOfLE (by simp)).op =
      (Spec.map φ).app ⊤ ≫
        (Spec (.of R')).presheaf.map (eqToHom (Scheme.Hom.preimage_top _).symm).op
    exact congrArg ((Spec.map φ).app ⊤ ≫ ·)
      (congrArg (Spec (.of R')).presheaf.map (Subsingleton.elim _ _))
  rw [hmap_spec]
  have hnat := congrArg (fun ψ : X.presheaf.stalk x ⟶ Γ(Spec (.of R'), ⊤) =>
    ψ.hom ((X.presheaf.germ U x hxU).hom a)) (Scheme.ΓSpecIso_inv_naturality φ)
  change ((Scheme.ΓSpecIso (X.presheaf.stalk x)).inv ≫ (Spec.map φ).appTop).hom
    ((X.presheaf.germ U x hxU).hom a) = _
  exact hnat.symm

private lemma fromSpecResidueField_appLE {K : Type u} [Field K] {X : Scheme.{u}}
    (y : X) (U : X.Opens) (hyU : y ∈ U) (φ_y : X.residueField y ⟶ CommRingCat.of K)
    (hpre : (Spec.map φ_y ≫ X.fromSpecResidueField y) ⁻¹ᵁ U = ⊤) (a : Γ(X, U)) :
    (Spec.map φ_y ≫ X.fromSpecResidueField y).appLE U ⊤ hpre.ge a =
      (Scheme.ΓSpecIso (.of K)).inv (φ_y.hom ((X.residue y).hom ((X.presheaf.germ U y hyU).hom a))) := by
  have hfrom : Spec.map φ_y ≫ X.fromSpecResidueField y =
      Spec.map (X.residue y ≫ φ_y) ≫ X.fromSpecStalk y := by
    change Spec.map φ_y ≫ Spec.map (X.residue y) ≫ X.fromSpecStalk y = _
    rw [← Category.assoc, ← Spec.map_comp]
  revert hpre
  rw [hfrom]
  intro hpre'
  exact spec_map_comp_fromSpecStalk_appLE_apply hyU (X.residue y ≫ φ_y) hpre' a

private lemma eq_of_crossMultiplies_spec_field {K : Type u} [Field K]
    {L₁ L₂ : (Spec (.of K)).Modules}
    [IsInvertibleModule (Spec (.of K)) L₁] [IsInvertibleModule (Spec (.of K)) L₂]
    {u_i u_j : Γ(L₁, ⊤)} {v_i v_j : Γ(L₂, ⊤)}
    (hnu : nvOpen L₁ u_i = ⊤) (hnv : nvOpen L₂ v_i = ⊤)
    {r₁ r₂ : Γ(Spec (.of K), ⊤)}
    (hu_j : u_j = r₁ • u_i) (hv_j : v_j = r₂ • v_i)
    (hcross : (L₁.presheaf.Γgerm default).hom u_i ⊗ₜ[(Spec (.of K)).presheaf.stalk default]
        (L₂.presheaf.Γgerm default).hom v_j =
      (L₁.presheaf.Γgerm default).hom u_j ⊗ₜ[(Spec (.of K)).presheaf.stalk default]
        (L₂.presheaf.Γgerm default).hom v_i) :
    r₁ = r₂ := by
  let R_pt := (Spec (.of K)).presheaf.stalk default
  have hcl : ∃ iso : R_pt ≅ CommRingCat.of K,
      (Spec (.of K)).presheaf.germ ⊤ default trivial ≫ iso.hom = (Scheme.ΓSpecIso (.of K)).hom := by
    have haux : ∀ (p : Spec (.of K)) (h : p = IsLocalRing.closedPoint (CommRingCat.of K)),
        ∃ iso : (Spec (.of K)).presheaf.stalk p ≅ CommRingCat.of K,
          (Spec (.of K)).presheaf.germ ⊤ p trivial ≫ iso.hom = (Scheme.ΓSpecIso (.of K)).hom := by
      rintro p rfl
      exact ⟨stalkClosedPointIso (.of K), germ_stalkClosedPointIso_hom (.of K)⟩
    exact haux default (Subsingleton.elim _ _)
  obtain ⟨iso_pt, hiso_pt⟩ := hcl
  have _ : IsField R_pt :=
    iso_pt.commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField K)
  let _ : Field R_pt := IsField.toField ‹IsField R_pt›
  have hgerm_inj : Function.Injective ((Spec (.of K)).presheaf.germ ⊤ default trivial).hom := by
    have hcomp2 : (iso_pt.hom.hom).comp ((Spec (.of K)).presheaf.germ ⊤ default trivial).hom =
        (Scheme.ΓSpecIso (.of K)).hom.hom :=
      congrArg CommRingCat.Hom.hom hiso_pt
    exact Function.Injective.of_comp (by
      rw [← RingHom.coe_comp, hcomp2]
      exact (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.injective)
  have hg1_ne : (L₁.presheaf.Γgerm default).hom u_i ≠ 0 := by
    have hnv1 : default ∈ nvOpen L₁ u_i := hnu ▸ trivial
    rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff] at hnv1
    intro h0; apply hnv1; rw [h0]; exact Submodule.zero_mem _
  have hg2_ne : (L₂.presheaf.Γgerm default).hom v_i ≠ 0 := by
    have hnv2 : default ∈ nvOpen L₂ v_i := hnv ▸ trivial
    rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff] at hnv2
    intro h0; apply hnv2; rw [h0]; exact Submodule.zero_mem _
  let g₁ := (L₁.presheaf.Γgerm default).hom u_i
  let g₂ := (L₂.presheaf.Γgerm default).hom v_i
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl (Submodule.span R_pt {g₁})
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl (Submodule.span R_pt {g₂})
  let φ₁ := (LinearMap.toSpanSingleton R_pt (L₁.presheaf.stalk default) g₁).codRestrict
    (Submodule.span R_pt {g₁})
    (fun a => Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _))
  let φ₂ := (LinearMap.toSpanSingleton R_pt (L₂.presheaf.stalk default) g₂).codRestrict
    (Submodule.span R_pt {g₂})
    (fun a => Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _))
  let l₁ : L₁.presheaf.stalk default →ₗ[R_pt] R_pt :=
    (LinearEquiv.ofBijective φ₁ ⟨fun a b hab => by
        by_contra hne
        have hzero : (a - b) • g₁ = 0 := by
          rw [sub_smul, sub_eq_zero]
          exact congrArg Subtype.val hab
        rcases smul_eq_zero.mp hzero with hz | hz
        · exact hne (sub_eq_zero.mp hz)
        · exact (hg1_ne hz).elim, fun v => by
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.2
          exact ⟨c, Subtype.ext hc⟩⟩).symm.toLinearMap.comp
      (Submodule.projectionOnto _ C₁ hC₁)
  let l₂ : L₂.presheaf.stalk default →ₗ[R_pt] R_pt :=
    (LinearEquiv.ofBijective φ₂ ⟨fun a b hab => by
        by_contra hne
        have hzero : (a - b) • g₂ = 0 := by
          rw [sub_smul, sub_eq_zero]
          exact congrArg Subtype.val hab
        rcases smul_eq_zero.mp hzero with hz | hz
        · exact hne (sub_eq_zero.mp hz)
        · exact (hg2_ne hz).elim, fun v => by
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.2
          exact ⟨c, Subtype.ext hc⟩⟩).symm.toLinearMap.comp
      (Submodule.projectionOnto _ C₂ hC₂)
  have hl1 : l₁ g₁ = 1 := by
    dsimp [l₁]
    rw [Submodule.projectionOnto_apply_left hC₁ ⟨g₁, Submodule.mem_span_singleton_self g₁⟩]
    exact (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext (by simp [φ₁, LinearMap.toSpanSingleton]))
  have hl2 : l₂ g₂ = 1 := by
    dsimp [l₂]
    rw [Submodule.projectionOnto_apply_left hC₂ ⟨g₂, Submodule.mem_span_singleton_self g₂⟩]
    exact (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext (by simp [φ₂, LinearMap.toSpanSingleton]))
  let lTen := (TensorProduct.rid R_pt R_pt).toLinearMap.comp (TensorProduct.map l₁ l₂)
  have hg1_smul : (L₁.presheaf.Γgerm default).hom u_j =
      ((Spec (.of K)).presheaf.germ ⊤ default trivial).hom r₁ • g₁ := by
    rw [hu_j, Stacks.ModuleStalk.Γgerm_smul]; rfl
  have hg2_smul : (L₂.presheaf.Γgerm default).hom v_j =
      ((Spec (.of K)).presheaf.germ ⊤ default trivial).hom r₂ • g₂ := by
    rw [hv_j, Stacks.ModuleStalk.Γgerm_smul]; rfl
  have hcm := hcross
  change g₁ ⊗ₜ[R_pt] (L₂.presheaf.Γgerm default).hom v_j =
    (L₁.presheaf.Γgerm default).hom u_j ⊗ₜ[R_pt] g₂ at hcm
  rw [hg2_smul, hg1_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul'] at hcm
  have hcm_app := congrArg lTen hcm
  simp only [map_smul, lTen, LinearMap.comp_apply, TensorProduct.map_tmul, hl1, hl2,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul, smul_eq_mul, mul_one, one_mul] at hcm_app
  exact (hgerm_inj hcm_app).symm

private lemma pullbackSectionHom_resT_top {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    {U : Y.Opens} (hU : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U) (t : Γ(M, ⊤)) :
    pullbackSectionHom f M U ⊤ hU (resT U t) = pullbackGlobalSections f M t := by
  have htop_top : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤ := le_top.trans_eq (by simp)
  have h1 := pullbackSectionHom_map f M ⊤ U le_top ⊤ hU htop_top t
  rw [Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection,
    ← Stacks.AlgebraicGeometry.ProjChartRatioPullback.pullbackSectionHom_top f M t]
  exact h1

private lemma pullbackGlobalSections_of_smul {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    [IsInvertibleModule Y M] {U : Y.Opens} (hf : f ⁻¹ᵁ U = ⊤) {r : Γ(Y, U)} {s₁ s₂ : Γ(M, ⊤)}
    (hsm : r • resT U s₁ = resT U s₂) :
    pullbackGlobalSections f M s₂ = (f.appLE U ⊤ hf.ge r) • pullbackGlobalSections f M s₁ := by
  have hpb := congrArg (pullbackSectionHom f M U ⊤ hf.ge) hsm
  rw [pullbackSectionHom_smul, pullbackSectionHom_resT_top, pullbackSectionHom_resT_top] at hpb
  exact hpb.symm

private lemma pullbackGlobalSections_div_smul {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    [IsInvertibleModule Y M] {s₀ t : Γ(M, ⊤)} {U : Y.Opens} (hU : U ≤ nvOpen M s₀)
    (hf : f ⁻¹ᵁ U = ⊤) :
    (f.appLE U ⊤ hf.ge (div s₀ hU (resT U t))) • pullbackGlobalSections f M s₀ =
      pullbackGlobalSections f M t :=
  (pullbackGlobalSections_of_smul f M hf (div_smul s₀ hU (resT U t))).symm

private lemma projOne_hom_ext_of_ratio_eq {K : Type u} [Field K] {X : Scheme.{u}}
    (f₁ f₂ : X ⟶ projectiveSpaceOver 1 (Spec (.of K))) (i j : Fin 2) (hij : i ≠ j)
    (hstr : f₁ ≫ (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K)) =
      f₂ ≫ (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K)))
    (hf₁ : f₁ ⁻¹ᵁ projectiveSpaceOver.standardChart 1 (Spec (.of K)) i = ⊤)
    (hf₂ : f₂ ⁻¹ᵁ projectiveSpaceOver.standardChart 1 (Spec (.of K)) i = ⊤)
    (hr_eq : f₁.appLE (projectiveSpaceOver.standardChart 1 (Spec (.of K)) i) ⊤ hf₁.ge
        (resO (nvOpen_pullbackCoordSection
          (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K))) i).symm.le
          (ratio (tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K)))).coord i j)) =
      f₂.appLE (projectiveSpaceOver.standardChart 1 (Spec (.of K)) i) ⊤ hf₂.ge
        (resO (nvOpen_pullbackCoordSection
          (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K))) i).symm.le
          (ratio (tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K)))).coord i j))) :
    f₁ = f₂ := by
  let P1 := projectiveSpaceOver 1 (Spec (.of K))
  let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K)))
  let V := projectiveSpaceOver.standardChart 1 (Spec (.of K)) i
  have hpre_V : V = nvOpen t₀_proj.bundle (t₀_proj.coord i) :=
    (nvOpen_pullbackCoordSection (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K))) i).symm
  let r_ij : Γ(P1, V) := resO hpre_V.le (ratio t₀_proj.coord i j)
  apply pullback.hom_ext
  · exact hstr
  · rw [hom_comp_toIntegral_eq f₁, hom_comp_toIntegral_eq f₂]
    refine toProjectiveSpaceAtUniverse_eq_of_crossMultiplies _ _ fun p => ?_
    let L₁ := (Scheme.Modules.pullback f₁).obj t₀_proj.bundle
    let L₂ := (Scheme.Modules.pullback f₂).obj t₀_proj.bundle
    let _ : IsInvertibleModule X L₁ := inferInstance
    let _ : IsInvertibleModule X L₂ := inferInstance
    let u_i := pullbackGlobalSections f₁ t₀_proj.bundle (t₀_proj.coord i)
    let u_j := pullbackGlobalSections f₁ t₀_proj.bundle (t₀_proj.coord j)
    let w_i := pullbackGlobalSections f₂ t₀_proj.bundle (t₀_proj.coord i)
    let w_j := pullbackGlobalSections f₂ t₀_proj.bundle (t₀_proj.coord j)
    let c := f₁.appLE V ⊤ hf₁.ge r_ij
    have hu_j : u_j = c • u_i :=
      pullbackGlobalSections_of_smul f₁ t₀_proj.bundle hf₁
        (Stacks.ProjectiveFromSections.resO_ratio_smul t₀_proj.coord hpre_V.le j)
    have hw_j : w_j = c • w_i := by
      dsimp [c]
      have hr_eq' : f₁.appLE V ⊤ hf₁.ge r_ij = f₂.appLE V ⊤ hf₂.ge r_ij := hr_eq
      rw [hr_eq']
      exact pullbackGlobalSections_of_smul f₂ t₀_proj.bundle hf₂
        (Stacks.ProjectiveFromSections.resO_ratio_smul t₀_proj.coord hpre_V.le j)
    have hfin2 : ∀ a : Fin 2, a = i ∨ a = j := fun a => by
      fin_cases i <;> fin_cases j <;> simp_all <;> fin_cases a <;> simp
    intro a b
    rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
    · rfl
    · change (L₁.presheaf.Γgerm p).hom u_i ⊗ₜ[X.presheaf.stalk p] (L₂.presheaf.Γgerm p).hom w_j =
        (L₁.presheaf.Γgerm p).hom u_j ⊗ₜ[X.presheaf.stalk p] (L₂.presheaf.Γgerm p).hom w_i
      rw [hu_j, hw_j, Stacks.ModuleStalk.Γgerm_smul, Stacks.ModuleStalk.Γgerm_smul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    · change (L₁.presheaf.Γgerm p).hom u_j ⊗ₜ[X.presheaf.stalk p] (L₂.presheaf.Γgerm p).hom w_i =
        (L₁.presheaf.Γgerm p).hom u_i ⊗ₜ[X.presheaf.stalk p] (L₂.presheaf.Γgerm p).hom w_j
      rw [hu_j, hw_j, Stacks.ModuleStalk.Γgerm_smul, Stacks.ModuleStalk.Γgerm_smul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    · rfl

private lemma exists_spec_nonvanishing_module (K : Type u) [Field K] (i : Fin 2) :
    ∃ (M₀ : (Spec (.of K)).Modules) (_ : IsInvertibleModule (Spec (.of K)) M₀)
      (e₀ : Γ(M₀, ⊤)), nvOpen M₀ e₀ = ⊤ := by
  let P1 := projectiveSpaceOver 1 (Spec (.of K))
  let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K)))
  let _ : IsInvertibleModule P1 t₀_proj.bundle := t₀_proj.isInvertible
  let V : P1.Opens := projectiveSpaceOver.standardChart 1 (Spec (.of K)) i
  have hpre_V : V = nvOpen t₀_proj.bundle (t₀_proj.coord i) :=
    (nvOpen_pullbackCoordSection (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K))) i).symm
  let e_i : ULift.{u} (Fin 1) ≃ {a : Fin 2 // a ≠ i} :=
    Equiv.ulift.trans (finSuccAboveEquiv i)
  let s₀_aff : Spec (.of K) ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of K)) :=
    pullback.lift (𝟙 (Spec (.of K)))
      ((AffineSpace.toSpecMvPolyIntEquiv (ULift.{u} (Fin 1))).symm 0) (by simp)
  let s₀ : Spec (.of K) ⟶ P1 :=
    s₀_aff ≫ (projectiveSpaceOver.standardChartIso 1 i e_i (Spec (.of K))).hom ≫ V.ι
  have hs₀_mem : s₀ default ∈ V :=
    (s₀_aff ≫ (projectiveSpaceOver.standardChartIso 1 i e_i (Spec (.of K))).hom) default |>.2
  let M₀ := (Scheme.Modules.pullback s₀).obj t₀_proj.bundle
  let _ : IsInvertibleModule (Spec (.of K)) M₀ := inferInstance
  let e₀ : Γ(M₀, ⊤) := pullbackGlobalSections s₀ t₀_proj.bundle (t₀_proj.coord i)
  have he₀_nv : nvOpen M₀ e₀ = ⊤ := by
    dsimp [e₀]
    rw [Stacks.RatioPullback.nvOpen_pullbackGlobalSections, ← hpre_V]
    exact eq_top_iff.mpr fun w _ => Subsingleton.elim w default ▸ hs₀_mem
  exact ⟨M₀, inferInstance, e₀, he₀_nv⟩

private lemma exists_spec_section_ratio_eq {K : Type u} [Field K] {i j : Fin 2} (hij : i ≠ j) :
    let P1 := projectiveSpaceOver 1 (Spec (.of K))
    let V := projectiveSpaceOver.standardChart 1 (Spec (.of K)) i
    let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K)))
    let r_ij : Γ(P1, V) :=
      resO (nvOpen_pullbackCoordSection
        (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K))) i).symm.le
        (ratio t₀_proj.coord i j)
    ∃ y_direct : K → (Spec (.of K) ⟶ P1),
      (∀ t : K, y_direct t ≫ (P1 ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) ∧
      (∀ t : K, y_direct t ⁻¹ᵁ V = ⊤) ∧
      (∀ (t : K) (ht : y_direct t ⁻¹ᵁ V = ⊤),
        (y_direct t).appLE V ⊤ ht.ge r_ij = (Scheme.ΓSpecIso (.of K)).inv t) := by
  classical
  let P1 := projectiveSpaceOver 1 (Spec (.of K))
  let t₀_proj := universalTupleOver 1 (Spec (.of K))
  let _ : IsInvertibleModule P1 t₀_proj.bundle := t₀_proj.isInvertible
  let V : P1.Opens := projectiveSpaceOver.standardChart 1 (Spec (.of K)) i
  have hpre_V : V = nvOpen t₀_proj.bundle (t₀_proj.coord i) :=
    (nvOpen_pullbackCoordSection (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K))) i).symm
  let r_ij : Γ(P1, V) := resO hpre_V.le (ratio t₀_proj.coord i j)
  obtain ⟨M₀, _, e₀, he₀_nv⟩ := exists_spec_nonvanishing_module K i
  let σ_y : K → Fin 2 → Γ(M₀, ⊤) := fun t a =>
    if a = i then e₀ else ((Scheme.ΓSpecIso (.of K)).inv t) • e₀
  have hσ_y_gen : ∀ t : K, GeneratesStalks (σ_y t) := fun t => by
    refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun w => ?_
    refine ⟨i, ?_⟩
    change w ∈ nvOpen M₀ (σ_y t i)
    simp only [σ_y, ↓reduceIte, he₀_nv]
    trivial
  let y_direct : K → (Spec (.of K) ⟶ P1) := fun t =>
    toProjectiveSpaceOver (σ_y t) (hσ_y_gen t) (𝟙 (Spec (.of K)))
  have hy_mem_V : ∀ t : K, y_direct t default ∈ V := fun t => by
    have hpre : y_direct t ⁻¹ᵁ V = nvOpen M₀ (σ_y t i) :=
      Stacks.AmpleImmersionReduction.preimage_standardChart (σ_y t) (hσ_y_gen t) (y_direct t)
        (fun a => ι_toProjectiveSpaceOver (σ_y t) (hσ_y_gen t) (𝟙 _) a) i
    change default ∈ y_direct t ⁻¹ᵁ V
    rw [hpre]
    simp only [σ_y, ↓reduceIte, he₀_nv]
    trivial
  have hy_pre_V : ∀ t : K, y_direct t ⁻¹ᵁ V = ⊤ := fun t =>
    eq_top_iff.mpr fun w _ => Subsingleton.elim w default ▸ hy_mem_V t
  have hy_app_rij : ∀ (t : K) (ht : y_direct t ⁻¹ᵁ V = ⊤),
      (y_direct t).appLE V ⊤ ht.ge r_ij = (Scheme.ΓSpecIso (.of K)).inv t := fun t ht => by
    let L_y := (Scheme.Modules.pullback (y_direct t)).obj t₀_proj.bundle
    let _ : IsInvertibleModule (Spec (.of K)) L_y := inferInstance
    let u_i := pullbackGlobalSections (y_direct t) t₀_proj.bundle (t₀_proj.coord i)
    let u_j := pullbackGlobalSections (y_direct t) t₀_proj.bundle (t₀_proj.coord j)
    have hu_i_nv : nvOpen L_y u_i = ⊤ := by
      dsimp [u_i]
      rw [Stacks.RatioPullback.nvOpen_pullbackGlobalSections, ← hpre_V]
      exact ht
    have hu_j_eq : u_j = ((y_direct t).appLE V ⊤ ht.ge r_ij) • u_i :=
      pullbackGlobalSections_of_smul (y_direct t) t₀_proj.bundle ht
        (Stacks.ProjectiveFromSections.resO_ratio_smul t₀_proj.coord hpre_V.le j)
    have hiso : Isomorphic (pullbackTuple (y_direct t) t₀_proj)
        (GeneratingTuple.mk' M₀ (σ_y t) (hσ_y_gen t)) :=
      (isomorphic_pullbackTuple_universalTupleOver_iff
        (GeneratingTuple.mk' M₀ (σ_y t) (hσ_y_gen t)) (y_direct t)).mpr
        ((toProjectiveSpaceOver_snd (σ_y t) (hσ_y_gen t) (𝟙 _)).trans
          (pointsEquiv_symm_mk' (σ_y t) (hσ_y_gen t)).symm)
    have hcross : CrossMultiplies (pullbackTuple (y_direct t) t₀_proj).coord
        (GeneratingTuple.mk' M₀ (σ_y t) (hσ_y_gen t)).coord :=
      crossMultiplies_of_isomorphic hiso
    have hcmij := hcross default i j
    have hσj : σ_y t j = ((Scheme.ΓSpecIso (.of K)).inv t) • e₀ := by
      dsimp [σ_y]; simp [hij.symm]
    have hσi : σ_y t i = e₀ := by
      dsimp [σ_y]; simp
    change ((pullbackTuple (y_direct t) t₀_proj).bundle.presheaf.Γgerm default).hom u_i ⊗ₜ
        (M₀.presheaf.Γgerm default).hom (σ_y t j) =
      ((pullbackTuple (y_direct t) t₀_proj).bundle.presheaf.Γgerm default).hom u_j ⊗ₜ
        (M₀.presheaf.Γgerm default).hom (σ_y t i) at hcmij
    rw [hσi, hσj] at hcmij
    exact eq_of_crossMultiplies_spec_field hu_i_nv he₀_nv hu_j_eq rfl hcmij
  exact ⟨y_direct, fun t => toProjectiveSpaceOver_fst _ _ _, hy_pre_V, hy_app_rij⟩

private lemma dualNumber_mem_span_eps_iff {k₀ : Type u} [Field k₀] (a : DualNumber k₀) :
    a ∈ Ideal.span ({DualNumber.eps} : Set (DualNumber k₀)) ↔ a.fst = 0 := by
  constructor
  · intro ha
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp ha
    change a = DualNumber.eps * q at hq
    rw [hq]
    simp
  · intro h0
    rw [Ideal.mem_span_singleton]
    refine ⟨TrivSqZeroExt.inl a.snd, ?_⟩
    apply TrivSqZeroExt.ext
    · exact h0.trans (by simp)
    · simp

private lemma dualNumber_prime_asIdeal {k₀ : Type u} [Field k₀]
    (p : PrimeSpectrum (DualNumber k₀)) :
    p.asIdeal = Ideal.span ({DualNumber.eps} : Set (DualNumber k₀)) := by
  apply le_antisymm
  · intro a ha
    by_contra ha_mem
    have ha_fst : a.fst ≠ 0 := fun h0 =>
      ha_mem ((dualNumber_mem_span_eps_iff a).mpr h0)
    have ha_unit : IsUnit a := by
      refine isUnit_iff_exists_inv.mpr
        ⟨TrivSqZeroExt.inl a.fst⁻¹ + TrivSqZeroExt.inr (-a.fst⁻¹ * a.fst⁻¹ * a.snd), ?_⟩
      apply TrivSqZeroExt.ext
      · simp [mul_inv_cancel₀ ha_fst]
      · rw [DualNumber.snd_mul]
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
          TrivSqZeroExt.snd_one, add_zero, zero_add]
        field_simp
        ring
    exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem ha ha_unit)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact p.isPrime.mem_of_pow_mem 2 (by simp [sq])

private lemma fromSpecResidueField_over_spec {K : Type u} [Field K] {X : Scheme.{u}}
    (str : X ⟶ Spec (.of K)) (y : X) (V : X.Opens) (hyV : y ∈ V)
    (e_κ : X.residueField y ≃+* K)
    (he_κ : ∀ (U : X.Opens) (hzU : y ∈ U) (c : K),
      e_κ ((X.residue y).hom ((X.presheaf.germ U y hzU).hom
        ((str.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of K)).inv c)))) = c) :
    let φ_y : X.residueField y ⟶ CommRingCat.of K := CommRingCat.ofHom e_κ.toRingHom
    let y_pt : Spec (.of K) ⟶ X := Spec.map φ_y ≫ X.fromSpecResidueField y
    ∃ hy_pt_pre : y_pt ⁻¹ᵁ V = ⊤,
      y_pt default = y ∧
      y_pt ≫ str = 𝟙 (Spec (.of K)) ∧
      ∀ r : Γ(X, V), y_pt.appLE V ⊤ hy_pt_pre.ge r =
        (Scheme.ΓSpecIso (.of K)).inv
          (e_κ ((X.residue y).hom ((X.presheaf.germ V y hyV).hom r))) := by
  let φ_y : X.residueField y ⟶ CommRingCat.of K := CommRingCat.ofHom e_κ.toRingHom
  let y_pt : Spec (.of K) ⟶ X := Spec.map φ_y ≫ X.fromSpecResidueField y
  have hy_pt_def : y_pt default = y := by
    change (X.fromSpecResidueField y) (Spec.map φ_y default) = y
    rw [Subsingleton.elim (Spec.map φ_y default) default, X.fromSpecResidueField_apply]
  have hy_pt_mem : y_pt default ∈ V := hy_pt_def ▸ hyV
  have hy_pt_pre : y_pt ⁻¹ᵁ V = ⊤ :=
    eq_top_iff.mpr fun w _ => Subsingleton.elim w default ▸ hy_pt_mem
  have hy_pt_app : ∀ r : Γ(X, V), y_pt.appLE V ⊤ hy_pt_pre.ge r =
      (Scheme.ΓSpecIso (.of K)).inv
        (e_κ ((X.residue y).hom ((X.presheaf.germ V y hyV).hom r))) := by
    intro r
    rw [fromSpecResidueField_appLE y V hyV φ_y hy_pt_pre r]
    rfl
  have hy_pt_str : y_pt ≫ str = 𝟙 (Spec (.of K)) := by
    apply ext_of_isAffine
    apply (cancel_epi (Scheme.ΓSpecIso (.of K)).inv).mp
    ext k_c
    have hcomp := y_pt.appLE_comp_appLE str ⊤ V ⊤ le_top hy_pt_pre.ge
    have h1 := congrArg (fun φ : Γ(Spec (.of K), ⊤) ⟶ Γ(Spec (.of K), ⊤) =>
      φ ((Scheme.ΓSpecIso (.of K)).inv k_c)) hcomp
    have htop : (y_pt ≫ str).appLE ⊤ ⊤ le_top = (y_pt ≫ str).appTop :=
      SimplyBranched.Padic.appLE_top_top_eq (y_pt ≫ str) le_top
    rw [htop] at h1
    change y_pt.appLE V ⊤ hy_pt_pre.ge
        ((str.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (.of K)).inv k_c)) =
      (y_pt ≫ str).appTop ((Scheme.ΓSpecIso (.of K)).inv k_c) at h1
    rw [hy_pt_app, he_κ V hyV k_c] at h1
    dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    rw [Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply]
    exact h1.symm
  exact ⟨hy_pt_pre, hy_pt_def, hy_pt_str, hy_pt_app⟩

set_option backward.isDefEq.respectTransparency false in
private lemma projectiveLine_stalk_maximalIdeal_span_ratio {K : Type u} [Field K] [IsAlgClosed K]
    {i j : Fin 2} (hij : i ≠ j) (y : (projectiveLine K).toScheme)
    (hyV : y ∈ projectiveSpaceOver.standardChart 1 (Spec (.of K)) i)
    (hy_ne : y ≠ genericPoint (projectiveLine K).toScheme)
    (hV : IsAffineOpen (projectiveSpaceOver.standardChart 1 (Spec (.of K)) i))
    (e_κ : (projectiveLine K).toScheme.residueField y ≃+* K)
    (he_κ : ∀ (U : (projectiveLine K).toScheme.Opens) (hzU : y ∈ U) (c : K),
      e_κ (((projectiveLine K).toScheme.residue y).hom
        (((projectiveLine K).toScheme.presheaf.germ U y hzU).hom
          (((projectiveLine K).str.appLE ⊤ U le_top).hom
            ((Scheme.ΓSpecIso (.of K)).inv c)))) = c) :
    let P1 := projectiveSpaceOver 1 (Spec (.of K))
    let V := projectiveSpaceOver.standardChart 1 (Spec (.of K)) i
    let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K)))
    let r_ij : Γ(P1, V) :=
      resO (nvOpen_pullbackCoordSection
        (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K))) i).symm.le
        (ratio t₀_proj.coord i j)
    let _ : Algebra K Γ(P1, V) :=
      (((P1 ↘ Spec (.of K)).appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom).toAlgebra
    let _ : Algebra K (P1.presheaf.stalk y) :=
      ((P1.presheaf.germ V y hyV).hom.comp (algebraMap K Γ(P1, V))).toAlgebra
    let c : K := e_κ ((P1.residue y).hom ((P1.presheaf.germ V y hyV).hom r_ij))
    let u_y : P1.presheaf.stalk y := (P1.presheaf.germ V y hyV).hom (r_ij - algebraMap K Γ(P1, V) c)
    IsLocalRing.maximalIdeal (P1.presheaf.stalk y) = Ideal.span {u_y} := by
  classical
  let P1 := projectiveSpaceOver 1 (Spec (.of K))
  let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K)))
  let V : P1.Opens := projectiveSpaceOver.standardChart 1 (Spec (.of K)) i
  let r_ij : Γ(P1, V) :=
    resO (nvOpen_pullbackCoordSection
      (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K))) i).symm.le
      (ratio t₀_proj.coord i j)
  let _ : Algebra K Γ(P1, V) :=
    (((P1 ↘ Spec (.of K)).appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom).toAlgebra
  let _ : Algebra K (P1.presheaf.stalk y) :=
    ((P1.presheaf.germ V y hyV).hom.comp (algebraMap K Γ(P1, V))).toAlgebra
  let c : K := e_κ ((P1.residue y).hom ((P1.presheaf.germ V y hyV).hom r_ij))
  let u_ring : Γ(P1, V) := r_ij - algebraMap K Γ(P1, V) c
  let u_y : P1.presheaf.stalk y := (P1.presheaf.germ V y hyV).hom u_ring
  have hres0 : (P1.residue y).hom u_y = 0 := by
    dsimp [u_y, u_ring]
    rw [map_sub, map_sub]
    apply e_κ.injective
    have hc_alg : e_κ ((P1.residue y).hom ((P1.presheaf.germ V y hyV).hom
        (algebraMap K Γ(P1, V) c))) = c := he_κ V hyV c
    rw [map_sub, map_zero, hc_alg]
    exact sub_self c
  have hu_mem : u_y ∈ IsLocalRing.maximalIdeal (P1.presheaf.stalk y) :=
    (IsLocalRing.residue_eq_zero_iff _).mp hres0
  let y_pt : Spec (.of K) ⟶ P1 :=
    Spec.map (CommRingCat.ofHom e_κ.toRingHom) ≫ (projectiveLine K).toScheme.fromSpecResidueField y
  obtain ⟨hy_pt_pre, -, hy_pt_str, hy_pt_app⟩ :=
    fromSpecResidueField_over_spec (projectiveLine K).str y V hyV e_κ he_κ
  have hy_pt_pre' : y_pt ⁻¹ᵁ V = ⊤ := hy_pt_pre
  have hy_pt_str' : y_pt ≫ (P1 ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := hy_pt_str
  have hy_pt_app' : ∀ r : Γ(P1, V), y_pt.appLE V ⊤ hy_pt_pre'.ge r =
      (Scheme.ΓSpecIso (.of K)).inv (e_κ ((P1.residue y).hom ((P1.presheaf.germ V y hyV).hom r))) :=
    fun r => hy_pt_app r
  let S_y := P1.presheaf.stalk y
  have hDVR_y : IsDiscreteValuationRing S_y :=
    (isClosed_and_isDVR_stalk_of_ne_genericPoint (projectiveLine K) y hy_ne).2
  let π₀ : S_y →+* K := e_κ.toRingHom.comp (P1.residue y).hom
  have hπ₀_alg : ∀ c' : K, π₀ (algebraMap K S_y c') = c' := fun c' => he_κ V hyV c'
  have hker_π₀ : RingHom.ker π₀ = IsLocalRing.maximalIdeal S_y := by
    ext s
    rw [RingHom.mem_ker]
    change e_κ ((P1.residue y).hom s) = 0 ↔ _
    rw [RingEquiv.map_eq_zero_iff]
    exact IsLocalRing.residue_eq_zero_iff _
  obtain ⟨ϖ, hϖ_span⟩ := IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal S_y)
  have hϖ_ne : ϖ ≠ 0 := by
    intro h0
    apply IsDiscreteValuationRing.not_isField S_y
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hϖ_span, h0, Submodule.span_singleton_eq_bot]
  have hq_exists : ∀ a : S_y, ∃ q : S_y, a - algebraMap K S_y (π₀ a) = ϖ * q := fun a => by
    have ha_ker : a - algebraMap K S_y (π₀ a) ∈ IsLocalRing.maximalIdeal S_y := by
      rw [← hker_π₀, RingHom.mem_ker, map_sub, hπ₀_alg, sub_self]
    rw [hϖ_span] at ha_ker
    exact Ideal.mem_span_singleton.mp ha_ker
  let q_part : S_y → S_y := fun a => (hq_exists a).choose
  have hq_part : ∀ a : S_y, a - algebraMap K S_y (π₀ a) = ϖ * q_part a :=
    fun a => (hq_exists a).choose_spec
  have hq_alg : ∀ c' : K, q_part (algebraMap K S_y c') = 0 := fun c' => by
    apply mul_left_cancel₀ hϖ_ne
    rw [← hq_part, hπ₀_alg, sub_self, mul_zero]
  let φ_dual : S_y →ₐ[K] DualNumber K :=
    { toFun := fun a => TrivSqZeroExt.inl (π₀ a) + TrivSqZeroExt.inr (π₀ (q_part a))
      map_one' := by
        have hq1 : q_part 1 = 0 := by simpa [map_one] using hq_alg 1
        apply TrivSqZeroExt.ext <;> simp [map_one, hq1]
      map_zero' := by
        have hq0 : q_part 0 = 0 := by simpa [map_zero] using hq_alg 0
        apply TrivSqZeroExt.ext <;> simp [map_zero, hq0]
      map_add' := fun a b => by
        have hq_add : q_part (a + b) = q_part a + q_part b := by
          apply mul_left_cancel₀ hϖ_ne
          rw [mul_add, ← hq_part, ← hq_part, ← hq_part, map_add, map_add]; ring
        apply TrivSqZeroExt.ext <;> simp [map_add, hq_add]
      map_mul' := fun a b => by
        have hq_mul : ϖ * (q_part (a * b) - (algebraMap K S_y (π₀ a) * q_part b +
            algebraMap K S_y (π₀ b) * q_part a)) = ϖ * (ϖ * (q_part a * q_part b)) := by
          have ha := hq_part a; have hb := hq_part b; have hab := hq_part (a * b)
          rw [map_mul, map_mul] at hab
          linear_combination -hab + b * ha + (algebraMap K S_y (π₀ a) + ϖ * q_part a) * hb
        have hq_eq : q_part (a * b) = algebraMap K S_y (π₀ a) * q_part b +
            algebraMap K S_y (π₀ b) * q_part a + ϖ * (q_part a * q_part b) := by
          have := mul_left_cancel₀ hϖ_ne hq_mul; linear_combination this
        have hπ_ϖ : π₀ ϖ = 0 := by
          rw [← RingHom.mem_ker, hker_π₀, hϖ_span]; exact Ideal.subset_span rfl
        apply TrivSqZeroExt.ext
        · simp [map_mul]
        · simp [map_mul, hq_eq, map_add, hπ₀_alg, hπ_ϖ]; ring
      commutes' := fun c' => by
        have hc' : q_part (algebraMap K S_y c') = 0 := hq_alg c'
        apply TrivSqZeroExt.ext
        · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            add_zero, hπ₀_alg, TrivSqZeroExt.algebraMap_eq_inl]
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add, hc', map_zero, TrivSqZeroExt.algebraMap_eq_inl] }
  have hφ_ϖ : φ_dual ϖ = DualNumber.eps := by
    have hπ_ϖ : π₀ ϖ = 0 := by
      rw [← RingHom.mem_ker, hker_π₀, hϖ_span]; exact Ideal.subset_span rfl
    have hq_ϖ : q_part ϖ = 1 := by
      apply mul_left_cancel₀ hϖ_ne
      rw [← hq_part, hπ_ϖ, map_zero, sub_zero, mul_one]
    apply TrivSqZeroExt.ext <;> simp [φ_dual, hπ_ϖ, hq_ϖ]
  obtain ⟨d_u, hdu⟩ : ∃ d_u : S_y, (u_y : S_y) = ϖ * d_u := by
    rw [hϖ_span] at hu_mem
    exact Ideal.mem_span_singleton.mp hu_mem
  by_cases hdu_unit : IsUnit d_u
  · have h_id : Ideal.span {ϖ} = Ideal.span {ϖ * d_u} := by
      apply le_antisymm
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        exact ⟨↑hdu_unit.unit⁻¹, by rw [mul_assoc, hdu_unit.mul_val_inv, mul_one]⟩
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        exact ⟨d_u, rfl⟩
    have h_res : IsLocalRing.maximalIdeal S_y = Ideal.span {(u_y : S_y)} :=
      (hϖ_span.trans h_id).trans (congrArg (fun x : S_y => Ideal.span {x}) hdu.symm)
    exact h_res
  · exfalso
    have hd_max : d_u ∈ IsLocalRing.maximalIdeal S_y :=
      (IsLocalRing.mem_maximalIdeal _).mpr hdu_unit
    have hd_π0 : π₀ d_u = 0 := RingHom.mem_ker.mp (hker_π₀ ▸ hd_max)
    have hφ_uy : φ_dual u_y = 0 := by
      rw [hdu, map_mul, hφ_ϖ]
      have hd_eq : φ_dual d_u = TrivSqZeroExt.inr (π₀ (q_part d_u)) := by
        apply TrivSqZeroExt.ext <;> simp [φ_dual, hd_π0]
      rw [hd_eq, DualNumber.inr_eq_smul_eps]
      apply TrivSqZeroExt.ext <;> simp
    let Dk := DualNumber K
    let t_dual : Spec (.of Dk) ⟶ P1 :=
      Spec.map (CommRingCat.ofHom φ_dual.toRingHom) ≫ P1.fromSpecStalk y
    let φDk : Spec (.of Dk) ⟶ Spec (.of K) :=
      Spec.map (CommRingCat.ofHom (algebraMap K Dk))
    have ht_str : t_dual ≫ (P1 ↘ Spec (.of K)) = φDk := by
      apply ext_of_isAffine
      apply (cancel_epi (Scheme.ΓSpecIso (.of K)).inv).mp
      ext c'
      change (t_dual ≫ (P1 ↘ Spec (.of K))).appTop ((Scheme.ΓSpecIso (.of K)).inv c') =
        φDk.appTop ((Scheme.ΓSpecIso (.of K)).inv c')
      have ht_pre_from : t_dual ⁻¹ᵁ V = ⊤ := by
        rw [Scheme.Hom.comp_preimage, fromSpecStalk_preimage_eq_top hyV]; rfl
      have hcomp := t_dual.appLE_comp_appLE (P1 ↘ Spec (.of K)) ⊤ V ⊤ le_top ht_pre_from.ge
      have h1 := congrArg (fun φ : Γ(Spec (.of K), ⊤) ⟶ Γ(Spec (.of Dk), ⊤) =>
        φ ((Scheme.ΓSpecIso (.of K)).inv c')) hcomp
      rw [SimplyBranched.Padic.appLE_top_top_eq (t_dual ≫ (P1 ↘ Spec (.of K))) le_top] at h1
      change t_dual.appLE V ⊤ ht_pre_from.ge
          (((P1 ↘ Spec (.of K)).appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (.of K)).inv c')) =
        (t_dual ≫ (P1 ↘ Spec (.of K))).appTop ((Scheme.ΓSpecIso (.of K)).inv c') at h1
      rw [spec_map_comp_fromSpecStalk_appLE_apply hyV (CommRingCat.ofHom φ_dual.toRingHom)
        ht_pre_from] at h1
      change (Scheme.ΓSpecIso (.of Dk)).inv (φ_dual (algebraMap K S_y c')) =
        (t_dual ≫ (P1 ↘ Spec (.of K))).appTop ((Scheme.ΓSpecIso (.of K)).inv c') at h1
      have hnat := congrArg (fun φ : CommRingCat.of K ⟶ Γ(Spec (.of Dk), ⊤) => φ c')
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K Dk)))
      change (Scheme.ΓSpecIso (.of Dk)).inv (algebraMap K Dk c') =
        φDk.appTop ((Scheme.ΓSpecIso (.of K)).inv c') at hnat
      rw [φ_dual.commutes] at h1
      exact h1.symm.trans hnat
    have ht_pt : ∀ p : Spec (.of Dk), t_dual p = y := fun p => by
      have hp_map : (Spec.map (CommRingCat.ofHom φ_dual.toRingHom)) p = IsLocalRing.closedPoint S_y := by
        apply PrimeSpectrum.ext
        ext s
        change φ_dual s ∈ p.asIdeal ↔ s ∈ IsLocalRing.maximalIdeal S_y
        rw [dualNumber_prime_asIdeal p, dualNumber_mem_span_eps_iff, ← hker_π₀, RingHom.mem_ker]
        change (TrivSqZeroExt.inl (π₀ s) + TrivSqZeroExt.inr (π₀ (q_part s))).fst = 0 ↔
          π₀ s = 0
        rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      change (P1.fromSpecStalk y) ((Spec.map (CommRingCat.ofHom φ_dual.toRingHom)) p) = y
      rw [hp_map, P1.fromSpecStalk_closedPoint]
    have ht_pre_V : t_dual ⁻¹ᵁ V = ⊤ :=
      eq_top_iff.mpr fun p _ => by change t_dual p ∈ V; rw [ht_pt p]; exact hyV
    have ht_app_rij : t_dual.appLE V ⊤ ht_pre_V.ge r_ij =
        (Scheme.ΓSpecIso (.of Dk)).inv (algebraMap K Dk c) := by
      rw [spec_map_comp_fromSpecStalk_appLE_apply hyV (CommRingCat.ofHom φ_dual.toRingHom)
        ht_pre_V r_ij]
      have hrij_eq : φ_dual ((P1.presheaf.germ V y hyV).hom r_ij) = algebraMap K Dk c := by
        have hu_sub := congrArg φ_dual
          ((P1.presheaf.germ V y hyV).hom.map_sub r_ij (algebraMap K Γ(P1, V) c))
        have hu_eq : (P1.presheaf.germ V y hyV).hom (r_ij - algebraMap K Γ(P1, V) c) = u_y := rfl
        have hc_eq : (P1.presheaf.germ V y hyV).hom (algebraMap K Γ(P1, V) c) =
            algebraMap K S_y c := rfl
        rw [hu_eq, hc_eq, hφ_uy, map_sub, φ_dual.commutes] at hu_sub
        exact sub_eq_zero.mp hu_sub.symm
      exact congrArg (Scheme.ΓSpecIso (.of Dk)).inv hrij_eq
    have ht_eq_y : t_dual = φDk ≫ y_pt := by
      have hpb_pre_V : (φDk ≫ y_pt) ⁻¹ᵁ V = ⊤ := by
        rw [Scheme.Hom.comp_preimage, hy_pt_pre']; rfl
      refine projOne_hom_ext_of_ratio_eq t_dual (φDk ≫ y_pt) i j hij ?_ ht_pre_V hpb_pre_V ?_
      · rw [ht_str, Category.assoc, hy_pt_str', Category.comp_id]
      · rw [ht_app_rij]
        have hcomp := φDk.appLE_comp_appLE y_pt V ⊤ ⊤ hy_pt_pre'.ge le_rfl
        have h1 := congrArg (fun φ : Γ(P1, V) ⟶ Γ(Spec (.of Dk), ⊤) => φ r_ij) hcomp
        have hmap_spec : φDk.appLE ⊤ ⊤ le_rfl = φDk.appTop :=
          SimplyBranched.Padic.appLE_top_top_eq φDk le_rfl
        rw [hmap_spec] at h1
        change φDk.appTop (y_pt.appLE V ⊤ hy_pt_pre'.ge r_ij) =
          (φDk ≫ y_pt).appLE V ⊤ hpb_pre_V.ge r_ij at h1
        change (Scheme.ΓSpecIso (.of Dk)).inv (algebraMap K Dk c) =
          (φDk ≫ y_pt).appLE V ⊤ hpb_pre_V.ge r_ij
        rw [← h1, hy_pt_app' r_ij]
        have hnat := congrArg (fun φ : CommRingCat.of K ⟶ Γ(Spec (.of Dk), ⊤) => φ c)
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K Dk)))
        change (Scheme.ΓSpecIso (.of Dk)).inv (algebraMap K Dk c) =
          φDk.appTop ((Scheme.ΓSpecIso (.of K)).inv c) at hnat
        exact hnat
    have hpb_pre_V : (φDk ≫ y_pt) ⁻¹ᵁ V = ⊤ := by
      rw [Scheme.Hom.comp_preimage, hy_pt_pre']; rfl
    have hφ_germ_snd : ∀ a : Γ(P1, V),
        (φ_dual ((P1.presheaf.germ V y hyV).hom a)).snd = 0 := fun a => by
      have heq_app : t_dual.appLE V ⊤ ht_pre_V.ge a =
          (φDk ≫ y_pt).appLE V ⊤ hpb_pre_V.ge a := by
        clear ht_app_rij
        revert ht_pre_V
        rw [ht_eq_y]
        intro _
        rfl
      have hlhs : t_dual.appLE V ⊤ ht_pre_V.ge a =
          (Scheme.ΓSpecIso (.of Dk)).inv (φ_dual ((P1.presheaf.germ V y hyV).hom a)) :=
        spec_map_comp_fromSpecStalk_appLE_apply hyV (CommRingCat.ofHom φ_dual.toRingHom) ht_pre_V a
      have hrhs : (φDk ≫ y_pt).appLE V ⊤ hpb_pre_V.ge a =
          (Scheme.ΓSpecIso (.of Dk)).inv (algebraMap K Dk ((Scheme.ΓSpecIso (.of K)).hom
            (y_pt.appLE V ⊤ hy_pt_pre'.ge a))) := by
        have hcomp := φDk.appLE_comp_appLE y_pt V ⊤ ⊤ hy_pt_pre'.ge le_rfl
        have h1 := congrArg (fun φ : Γ(P1, V) ⟶ Γ(Spec (.of Dk), ⊤) => φ a) hcomp
        have hmap_spec : φDk.appLE ⊤ ⊤ (by simp) = φDk.appTop :=
          SimplyBranched.Padic.appLE_top_top_eq φDk (by simp)
        rw [hmap_spec] at h1
        change φDk.appTop (y_pt.appLE V ⊤ hy_pt_pre'.ge a) =
          (φDk ≫ y_pt).appLE V ⊤ hpb_pre_V.ge a at h1
        rw [← h1]
        have hnat := congrArg (fun φ : CommRingCat.of K ⟶ Γ(Spec (.of Dk), ⊤) =>
          φ ((Scheme.ΓSpecIso (.of K)).hom (y_pt.appLE V ⊤ hy_pt_pre'.ge a)))
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K Dk)))
        dsimp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
          Function.comp_apply] at hnat
        rw [(Scheme.ΓSpecIso (.of K)).hom_inv_id_apply] at hnat
        exact hnat.symm
      rw [hlhs, hrhs] at heq_app
      have hinj := (Scheme.ΓSpecIso (.of Dk)).commRingCatIsoToRingEquiv.symm.injective heq_app
      rw [hinj]
      dsimp only [Dk]
      rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl]
    let py := hV.primeIdealOf ⟨y, hyV⟩
    let _ : Algebra Γ(P1, V) S_y := P1.presheaf.algebra_section_stalk ⟨y, hyV⟩
    have _ : IsLocalization.AtPrime S_y py.asIdeal := by
      dsimp [S_y, py]; exact hV.isLocalization_stalk ⟨y, hyV⟩
    obtain ⟨⟨aϖ, bϖ⟩, hmk_ϖ⟩ := IsLocalization.mk'_surjective py.asIdeal.primeCompl ϖ
    have hb_not_max : algebraMap Γ(P1, V) S_y bϖ.1 ∉ IsLocalRing.maximalIdeal S_y := by
      intro hmem
      exact IsLocalRing.notMem_maximalIdeal.mpr (IsLocalization.map_units S_y bϖ) hmem
    have hmul_ϖ : ϖ * algebraMap Γ(P1, V) S_y bϖ.1 = algebraMap Γ(P1, V) S_y aϖ := by
      rw [← hmk_ϖ]
      exact IsLocalization.mk'_spec S_y aϖ bϖ
    have hprod_snd := congrArg TrivSqZeroExt.snd (congrArg φ_dual hmul_ϖ)
    rw [map_mul, DualNumber.snd_mul, hφ_ϖ] at hprod_snd
    change 0 * _ + 1 * (φ_dual ((P1.presheaf.germ V y hyV).hom bϖ.1)).fst =
      (φ_dual ((P1.presheaf.germ V y hyV).hom aϖ)).snd at hprod_snd
    rw [zero_mul, zero_add, one_mul, hφ_germ_snd aϖ] at hprod_snd
    change (TrivSqZeroExt.inl (π₀ ((P1.presheaf.germ V y hyV).hom bϖ.1)) +
      TrivSqZeroExt.inr (π₀ (q_part ((P1.presheaf.germ V y hyV).hom bϖ.1)))).fst = 0 at hprod_snd
    rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero] at hprod_snd
    change π₀ (algebraMap Γ(P1, V) S_y bϖ.1) = 0 at hprod_snd
    rw [← RingHom.mem_ker, hker_π₀] at hprod_snd
    exact hb_not_max hprod_snd

set_option backward.isDefEq.respectTransparency false in
/-- On a standard affine chart `V_i ⊆ ℙ¹_K` over an algebraically closed field `K`, shifting the
affine ratio coordinate `r_{ij}` by its value at a closed point `y` gives a uniformizer at `y`. -/
lemma projectiveLine_ratio_uniformizer {K : Type u} [Field K] [IsAlgClosed K]
    {i j : Fin 2} (hij : i ≠ j) (y : (projectiveLine K).toScheme)
    (hyV : y ∈ projectiveSpaceOver.standardChart 1 (Spec (.of K)) i)
    (hy_ne : y ≠ genericPoint (projectiveLine K).toScheme) :
    let P1 := projectiveSpaceOver 1 (Spec (.of K))
    let V := projectiveSpaceOver.standardChart 1 (Spec (.of K)) i
    let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K)))
    let r_ij : Γ(P1, V) :=
      resO (nvOpen_pullbackCoordSection
        (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K))) i).symm.le
        (ratio t₀_proj.coord i j)
    let _ : Algebra K Γ(P1, V) :=
      (((P1 ↘ Spec (.of K)).appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom).toAlgebra
    let _ : Algebra K (P1.presheaf.stalk y) :=
      ((P1.presheaf.germ V y hyV).hom.comp (algebraMap K Γ(P1, V))).toAlgebra
    ∃ c : K,
      let u_ring : Γ(P1, V) := r_ij - algebraMap K Γ(P1, V) c
      let u_y : P1.presheaf.stalk y := (P1.presheaf.germ V y hyV).hom u_ring
      (P1.residue y).hom u_y = 0 ∧
      IsLocalRing.maximalIdeal (P1.presheaf.stalk y) = Ideal.span {u_y} ∧
      (∀ hV' : IsAffineOpen V, (hV'.primeIdealOf ⟨y, hyV⟩).asIdeal = Ideal.span {u_ring}) := by
  -- Note `isAffineOpen_of_isAffine V.toScheme` needs `IsAffine V.toScheme`!
  classical
  let P1 := projectiveSpaceOver 1 (Spec (.of K))
  let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K)))
  let _ : IsInvertibleModule P1 t₀_proj.bundle := t₀_proj.isInvertible
  let V : P1.Opens := projectiveSpaceOver.standardChart 1 (Spec (.of K)) i
  have hpre_V : V = nvOpen t₀_proj.bundle (t₀_proj.coord i) :=
    (nvOpen_pullbackCoordSection (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K))) i).symm
  let r_ij : Γ(P1, V) := resO hpre_V.le (ratio t₀_proj.coord i j)
  let _ : Algebra K Γ(P1, V) :=
    (((P1 ↘ Spec (.of K)).appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom).toAlgebra
  let _ : Algebra K (P1.presheaf.stalk y) :=
    ((P1.presheaf.germ V y hyV).hom.comp (algebraMap K Γ(P1, V))).toAlgebra
  let e_i : ULift.{u} (Fin 1) ≃ {a : Fin 2 // a ≠ i} :=
    Equiv.ulift.trans (finSuccAboveEquiv i)
  have _ : IsAffine V.toScheme :=
    IsAffine.of_isIso (projectiveSpaceOver.standardChartIso 1 i e_i (Spec (.of K))).inv
  let hV : IsAffineOpen V := ‹IsAffine V.toScheme›
  obtain ⟨e_κ, he_κ⟩ := isAlgClosed_residueField_equiv (projectiveLine K) y hy_ne
  let c : K := e_κ ((P1.residue y).hom ((P1.presheaf.germ V y hyV).hom r_ij))
  let u_ring : Γ(P1, V) := r_ij - algebraMap K Γ(P1, V) c
  let u_y : P1.presheaf.stalk y := (P1.presheaf.germ V y hyV).hom u_ring
  have hres0 : (P1.residue y).hom u_y = 0 := by
    dsimp [u_y, u_ring]
    rw [map_sub, map_sub]
    apply e_κ.injective
    have hc_alg : e_κ ((P1.residue y).hom ((P1.presheaf.germ V y hyV).hom
        (algebraMap K Γ(P1, V) c))) = c := he_κ V hyV c
    rw [map_sub, map_zero, hc_alg]
    exact sub_self c
  have hu_mem : u_y ∈ IsLocalRing.maximalIdeal (P1.presheaf.stalk y) :=
    (IsLocalRing.residue_eq_zero_iff _).mp hres0
  obtain ⟨y_direct, hy_over_all, hy_pre_V, hy_app_rij⟩ :=
    exists_spec_section_ratio_eq (K := K) hij
  have ⟨hu_gen, hpy_eq⟩ : IsLocalRing.maximalIdeal (P1.presheaf.stalk y) = Ideal.span {u_y} ∧
      (hV.primeIdealOf ⟨y, hyV⟩).asIdeal = Ideal.span {u_ring} := by
    let φ_y : P1.residueField y ⟶ CommRingCat.of K := CommRingCat.ofHom e_κ.toRingHom
    let y_pt : Spec (.of K) ⟶ P1 := Spec.map φ_y ≫ P1.fromSpecResidueField y
    obtain ⟨hy_pt_pre, hy_pt_def, hy_pt_str, hy_pt_app⟩ :=
      fromSpecResidueField_over_spec (projectiveLine K).str y V hyV e_κ he_κ
    let S_y := P1.presheaf.stalk y
    have hu_gen : IsLocalRing.maximalIdeal S_y = Ideal.span {u_y} :=
      projectiveLine_stalk_maximalIdeal_span_ratio hij y hyV hy_ne hV e_κ he_κ
    refine ⟨hu_gen, ?_⟩
    -- Prove `hV.primeIdealOf ⟨y, hyV⟩.asIdeal = Ideal.span {u_ring}`!
    let I_y := Ideal.span {u_ring}
    let py := hV.primeIdealOf ⟨y, hyV⟩
    have hI_le : I_y ≤ py.asIdeal := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      let _ : Algebra Γ(P1, V) (P1.presheaf.stalk (⟨y, hyV⟩ : V).1) :=
        P1.presheaf.algebra_section_stalk ⟨y, hyV⟩
      have hloc_y : IsLocalization.AtPrime (P1.presheaf.stalk (⟨y, hyV⟩ : V).1) py.asIdeal :=
        hV.isLocalization_stalk ⟨y, hyV⟩
      change u_ring ∈ py.asIdeal
      by_contra hnot
      have hu_unit : IsUnit (algebraMap Γ(P1, V) (P1.presheaf.stalk (⟨y, hyV⟩ : V).1) u_ring) :=
        IsLocalization.map_units _ (⟨u_ring, hnot⟩ : py.asIdeal.primeCompl)
      change IsUnit u_y at hu_unit
      exact IsLocalRing.notMem_maximalIdeal.mpr hu_unit hu_mem
    have hu_ring_ne : u_ring ≠ 0 := by
      intro h0
      have happ := congrArg ((y_direct (c + 1)).appLE V ⊤ (hy_pre_V (c + 1)).ge) h0
      rw [map_zero, map_sub] at happ
      dsimp only [V, r_ij, t₀_proj, P1] at happ
      erw [hy_app_rij (c + 1) (hy_pre_V (c + 1))] at happ
      have hy_over : y_direct (c + 1) ≫ (P1 ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) :=
        hy_over_all (c + 1)
      have hcomp := (y_direct (c + 1)).appLE_comp_appLE (P1 ↘ Spec (.of K)) ⊤ V ⊤ le_top
        (hy_pre_V (c + 1)).ge
      have hid : (y_direct (c + 1) ≫ (P1 ↘ Spec (.of K))).appLE ⊤ ⊤ le_top = 𝟙 _ := by
        rw [hy_over, SimplyBranched.Padic.appLE_top_top_eq _ le_top, Scheme.Hom.id_appTop]
      have h' := congrArg (fun φ : Γ(Spec (.of K), ⊤) ⟶ Γ(Spec (.of K), ⊤) =>
        φ ((Scheme.ΓSpecIso (.of K)).inv c)) (hcomp.trans hid)
      change (y_direct (c + 1)).appLE V ⊤ (hy_pre_V (c + 1)).ge (algebraMap K Γ(P1, V) c) =
        (Scheme.ΓSpecIso (.of K)).inv c at h'
      rw [h', ← map_sub] at happ
      have hc1 := congrArg (Scheme.ΓSpecIso (.of K)).hom happ
      rw [(Scheme.ΓSpecIso (.of K)).inv_hom_id_apply, map_zero] at hc1
      have h10 : (1 : K) = 0 := add_left_cancel (by
        rw [add_zero]
        exact sub_eq_zero.mp hc1)
      exact one_ne_zero h10
    have hunique_prime : ∀ q : Ideal Γ(P1, V), q.IsPrime → I_y ≤ q → q = py.asIdeal := by
      intro q hq_prime hIq
      have hq_ne_bot : q ≠ ⊥ := fun hbot => hu_ring_ne (Ideal.mem_bot.mp (hbot ▸ hIq (Ideal.subset_span rfl)))
      let y' : P1 := (hV.isoSpec.inv ⟨q, hq_prime⟩).1
      have hy'V : y' ∈ V := (hV.isoSpec.inv ⟨q, hq_prime⟩).2
      have hq_eq : hV.primeIdealOf ⟨y', hy'V⟩ = ⟨q, hq_prime⟩ := by
        dsimp [IsAffineOpen.primeIdealOf]
        exact congrArg (fun φ : Spec Γ(P1, V) ⟶ Spec Γ(P1, V) => φ { asIdeal := q, isPrime := hq_prime })
          hV.isoSpec.inv_hom_id
      have hy'_ne : y' ≠ genericPoint P1 := by
        intro heq
        have _ : Nonempty V.toScheme := ⟨⟨y', hy'V⟩⟩
        have _ : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
        have _ : IsDomain Γ(P1, V) := isDomain_of_mem_isAffineOpen (C := projectiveLine K) hy'V
        have h_bot := homeomorph_iso_genericPoint_eq_bot V y' hy'V hV.isoSpec
        have h1 : (⟨q, hq_prime⟩ : PrimeSpectrum Γ(P1, V)) = ⊥ := by
          rw [← hq_eq]
          dsimp [IsAffineOpen.primeIdealOf]
          change hV.isoSpec.hom ⟨y', hy'V⟩ = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(P1, V))
          rw [show (⟨y', hy'V⟩ : V.toScheme) =
            ⟨genericPoint P1, (genericPoint_specializes y').mem_open V.isOpen hy'V⟩ from Subtype.ext heq]
          exact h_bot
        exact hq_ne_bot (congrArg PrimeSpectrum.asIdeal h1)
      obtain ⟨e_κ', he_κ'⟩ := isAlgClosed_residueField_equiv (projectiveLine K) y' hy'_ne
      have hu'_mem : (P1.presheaf.germ V y' hy'V).hom u_ring ∈
          IsLocalRing.maximalIdeal (P1.presheaf.stalk y') := by
        let _ : Algebra Γ(P1, V) (P1.presheaf.stalk y') :=
          P1.presheaf.algebra_section_stalk ⟨y', hy'V⟩
        have hloc' : IsLocalization.AtPrime (P1.presheaf.stalk y') q := by
          simpa [hq_eq] using hV.isLocalization_stalk ⟨y', hy'V⟩
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := P1.presheaf.stalk y') q]
        exact Ideal.mem_map_of_mem _ (hIq (Ideal.subset_span rfl))
      have hres'_0 : (P1.residue y').hom ((P1.presheaf.germ V y' hy'V).hom u_ring) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr hu'_mem
      have hc'_eq : e_κ' ((P1.residue y').hom ((P1.presheaf.germ V y' hy'V).hom r_ij)) = c := by
        dsimp [u_ring] at hres'_0
        rw [map_sub, map_sub] at hres'_0
        have he0 := congrArg e_κ' hres'_0
        have hc'_alg : e_κ' ((P1.residue y').hom ((P1.presheaf.germ V y' hy'V).hom
            (algebraMap K Γ(P1, V) c))) = c := he_κ' V hy'V c
        rw [map_sub, map_zero, hc'_alg] at he0
        exact sub_eq_zero.mp he0
      obtain ⟨hy'_pt_pre, hy'_pt_def, hy'_pt_str, hy'_pt_app⟩ :=
        fromSpecResidueField_over_spec (projectiveLine K).str y' V hy'V e_κ' he_κ'
      have hy'_pt_app_c : ((Spec.map (CommRingCat.ofHom e_κ'.toRingHom) ≫
          P1.fromSpecResidueField y').appLE V ⊤ hy'_pt_pre.ge) r_ij =
          (Scheme.ΓSpecIso (.of K)).inv c :=
        (hy'_pt_app r_ij).trans (congrArg (Scheme.ΓSpecIso (.of K)).inv hc'_eq)
      have hy_pt_eq : y_pt = Spec.map (CommRingCat.ofHom e_κ'.toRingHom) ≫
          P1.fromSpecResidueField y' :=
        projOne_hom_ext_of_ratio_eq _ _ i j hij (hy_pt_str.trans hy'_pt_str.symm)
          hy_pt_pre hy'_pt_pre ((hy_pt_app r_ij).trans hy'_pt_app_c.symm)
      have hy'_eq : y' = y :=
        hy'_pt_def.symm.trans ((congrArg (fun φ : Spec (.of K) ⟶ P1 => φ default) hy_pt_eq).symm.trans
          hy_pt_def)
      exact (congrArg PrimeSpectrum.asIdeal hq_eq).symm.trans (by congr 2; exact Subtype.ext hy'_eq)
    apply le_antisymm _ hI_le
    intro a ha
    let J : Ideal Γ(P1, V) :=
      { carrier := { r | r * a ∈ I_y }
        zero_mem' := by simp
        add_mem' := fun {r₁ r₂} hr₁ hr₂ => by
          change (r₁ + r₂) * a ∈ I_y
          rw [add_mul]
          exact I_y.add_mem hr₁ hr₂
        smul_mem' := fun s {r} hr => by
          change (s * r) * a ∈ I_y
          rw [mul_assoc]
          exact I_y.mul_mem_left s hr }
    by_contra ha_not
    have hJ_ne_top : J ≠ ⊤ := fun htop => ha_not (by
      have h1 : (1 : Γ(P1, V)) ∈ J := htop ▸ Submodule.mem_top
      simpa [J] using h1)
    obtain ⟨m, hm_max, hJm⟩ := Ideal.exists_le_maximal J hJ_ne_top
    by_cases hm_eq : m = py.asIdeal
    · let _ : Algebra Γ(P1, V) (P1.presheaf.stalk (⟨y, hyV⟩ : V).1) :=
        P1.presheaf.algebra_section_stalk ⟨y, hyV⟩
      have hloc_y : IsLocalization.AtPrime (P1.presheaf.stalk (⟨y, hyV⟩ : V).1) py.asIdeal :=
        hV.isLocalization_stalk ⟨y, hyV⟩
      have ha_loc : algebraMap Γ(P1, V) (P1.presheaf.stalk (⟨y, hyV⟩ : V).1) a ∈
          IsLocalRing.maximalIdeal S_y := by
        have hm := IsLocalization.AtPrime.map_eq_maximalIdeal
          (Rₚ := P1.presheaf.stalk (⟨y, hyV⟩ : V).1) py.asIdeal
        change Ideal.map (algebraMap Γ(P1, V) (P1.presheaf.stalk (⟨y, hyV⟩ : V).1)) py.asIdeal =
          IsLocalRing.maximalIdeal S_y at hm
        rw [← hm]
        exact Ideal.mem_map_of_mem _ ha
      have ha_loc' : algebraMap Γ(P1, V) (P1.presheaf.stalk (⟨y, hyV⟩ : V).1) a ∈
          (Ideal.span {u_y} : Ideal S_y) := by
        rw [hu_gen] at ha_loc
        exact ha_loc
      rw [Ideal.mem_span_singleton'] at ha_loc'
      obtain ⟨s_loc, hs_loc⟩ := ha_loc'
      obtain ⟨⟨p_s, q_s⟩, hmk_s⟩ := IsLocalization.mk'_surjective py.asIdeal.primeCompl s_loc
      have hmul : algebraMap Γ(P1, V) (P1.presheaf.stalk (⟨y, hyV⟩ : V).1) (a * q_s.1) =
          algebraMap Γ(P1, V) (P1.presheaf.stalk (⟨y, hyV⟩ : V).1) (p_s * u_ring) := by
        rw [map_mul, map_mul]
        have hu_eq : algebraMap Γ(P1, V) (P1.presheaf.stalk (⟨y, hyV⟩ : V).1) u_ring = u_y := rfl
        rw [hu_eq, ← hs_loc, ← hmk_s]
        calc
          IsLocalization.mk' (P1.presheaf.stalk (⟨y, hyV⟩ : V).1) p_s q_s * u_y *
              algebraMap Γ(P1, V) (P1.presheaf.stalk (⟨y, hyV⟩ : V).1) q_s.1
              = (IsLocalization.mk' (P1.presheaf.stalk (⟨y, hyV⟩ : V).1) p_s q_s *
                  algebraMap Γ(P1, V) (P1.presheaf.stalk (⟨y, hyV⟩ : V).1) q_s.1) * u_y := by ring
          _ = algebraMap Γ(P1, V) (P1.presheaf.stalk (⟨y, hyV⟩ : V).1) p_s * u_y := by
                rw [IsLocalization.mk'_spec]
      obtain ⟨t_s, ht_s⟩ := (IsLocalization.eq_iff_exists py.asIdeal.primeCompl
        (P1.presheaf.stalk (⟨y, hyV⟩ : V).1)).mp hmul
      have hts_mem : t_s.1 * q_s.1 ∈ J := by
        change (t_s.1 * q_s.1) * a ∈ I_y
        have heq : (t_s.1 * q_s.1) * a = t_s.1 * p_s * u_ring := by linear_combination ht_s
        rw [heq]
        exact Ideal.mul_mem_left I_y (t_s.1 * p_s) (Ideal.subset_span rfl)
      have hts_m : t_s.1 * q_s.1 ∈ m := hJm hts_mem
      rw [hm_eq] at hts_m
      exact (py.asIdeal.primeCompl.mul_mem t_s.2 q_s.2) hts_m
    · have hu_in_J : u_ring ∈ J := by
        change u_ring * a ∈ I_y
        exact Ideal.mul_mem_right a I_y (Ideal.subset_span rfl)
      have hI_le_m : I_y ≤ m := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact hJm hu_in_J
      exact hm_eq (hunique_prime m hm_max.isPrime hI_le_m)
  exact ⟨c, hres0, hu_gen, fun hV' => by
    rw [show (hV'.primeIdealOf ⟨y, hyV⟩).asIdeal = (hV.primeIdealOf ⟨y, hyV⟩).asIdeal from rfl]
    exact hpy_eq⟩

/-- Pullback of the affine ratio coordinate `r_{ij}` on `ℙ¹_K` along a pencil morphism
`toProjectiveSpaceOver s` equals the germ of the section ratio `s_j / s_i` at `z`. -/
lemma pencil_stalk_ratio_eq {K : Type u} [Field K] {C : SmoothCurve K}
    {L : C.toScheme.Modules} [IsInvertibleModule C.toScheme L]
    {s : Fin 2 → Γ(L, ⊤)} (hs_gen : GeneratesStalks s)
    (i j : Fin 2) (z : C.toScheme) (V_z : C.toScheme.Opens) (hzV : z ∈ V_z)
    (hV_le : V_z ≤ nvOpen L (s i)) [IsDomain (C.toScheme.presheaf.stalk z)] :
    let π := toProjectiveSpaceOver s hs_gen C.str
    let P1 := projectiveSpaceOver 1 (Spec (.of K))
    let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K)))
    let V_i := projectiveSpaceOver.standardChart 1 (Spec (.of K)) i
    let r_ij : Γ(P1, V_i) :=
      resO (nvOpen_pullbackCoordSection
        (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K))) i).symm.le
        (ratio t₀_proj.coord i j)
    let hyV : π z ∈ V_i := by
      have hpre : π ⁻¹ᵁ V_i = nvOpen L (s i) :=
        Stacks.AmpleImmersionReduction.preimage_standardChart s hs_gen π
          (fun a => ι_toProjectiveSpaceOver s hs_gen C.str a) i
      change z ∈ π ⁻¹ᵁ V_i
      rw [hpre]
      exact hV_le hzV
    (π.stalkMap z).hom ((P1.presheaf.germ V_i (π z) hyV).hom r_ij) =
      (C.toScheme.presheaf.germ V_z z hzV).hom (div (s i) hV_le (resT V_z (s j))) := by
  let π := toProjectiveSpaceOver s hs_gen C.str
  let P1 := projectiveSpaceOver 1 (Spec (.of K))
  let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K)))
  let _ : IsInvertibleModule P1 t₀_proj.bundle := t₀_proj.isInvertible
  let V_i := projectiveSpaceOver.standardChart 1 (Spec (.of K)) i
  let r_ij : Γ(P1, V_i) :=
    resO (nvOpen_pullbackCoordSection
      (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K))) i).symm.le
      (ratio t₀_proj.coord i j)
  have hpi_pre : π ⁻¹ᵁ V_i = nvOpen L (s i) :=
    Stacks.AmpleImmersionReduction.preimage_standardChart s hs_gen π
      (fun a => ι_toProjectiveSpaceOver s hs_gen C.str a) i
  have hV_le_pi : V_z ≤ π ⁻¹ᵁ V_i := by rw [hpi_pre]; exact hV_le
  let S_z := C.toScheme.presheaf.stalk z
  let K_z := FractionRing S_z
  let _ : Field K_z := IsFractionRing.toField S_z (K := K_z)
  let η_z : Spec (.of K_z) ⟶ C.toScheme :=
    Spec.map (CommRingCat.ofHom (algebraMap S_z K_z)) ≫ C.toScheme.fromSpecStalk z
  have hη_mem_Vz : η_z default ∈ V_z := by
    have hr : η_z default ∈ Set.range (C.toScheme.fromSpecStalk z) :=
      ⟨(Spec.map (CommRingCat.ofHom (algebraMap S_z K_z))) default, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hr
    exact hr.mem_open V_z.isOpen hzV
  have hη_pre_Vz : η_z ⁻¹ᵁ V_z = ⊤ := eq_top_iff.mpr fun p _ => Subsingleton.elim p default ▸ hη_mem_Vz
  have hηpi_pre : (η_z ≫ π) ⁻¹ᵁ V_i = ⊤ :=
    eq_top_iff.mpr fun p _ => Subsingleton.elim p default ▸ hV_le_pi hη_mem_Vz
  apply IsFractionRing.injective S_z K_z
  let φ_pi := η_z ≫ π
  let L_pb := (Scheme.Modules.pullback φ_pi).obj t₀_proj.bundle
  let _ : IsInvertibleModule (Spec (.of K_z)) L_pb := inferInstance
  let w_i := pullbackGlobalSections φ_pi t₀_proj.bundle (t₀_proj.coord i)
  let w_j := pullbackGlobalSections φ_pi t₀_proj.bundle (t₀_proj.coord j)
  have hpre_V : V_i = nvOpen t₀_proj.bundle (t₀_proj.coord i) :=
    (nvOpen_pullbackCoordSection (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K))) i).symm
  have hw_i_nv : nvOpen L_pb w_i = ⊤ := by
    dsimp [w_i]
    rw [Stacks.RatioPullback.nvOpen_pullbackGlobalSections, ← hpre_V]
    exact hηpi_pre
  have hw_j_eq : w_j = (φ_pi.appLE V_i ⊤ hηpi_pre.ge r_ij) • w_i :=
    pullbackGlobalSections_of_smul φ_pi t₀_proj.bundle hηpi_pre
      (Stacks.ProjectiveFromSections.resO_ratio_smul t₀_proj.coord hpre_V.le j)
  let M_pb := (Scheme.Modules.pullback η_z).obj L
  let _ : IsInvertibleModule (Spec (.of K_z)) M_pb := inferInstance
  let s_i_pb := pullbackGlobalSections η_z L (s i)
  let s_j_pb := pullbackGlobalSections η_z L (s j)
  have hs_i_nv : nvOpen M_pb s_i_pb = ⊤ := by
    dsimp [s_i_pb]; rw [Stacks.RatioPullback.nvOpen_pullbackGlobalSections]
    exact eq_top_iff.mpr fun p _ => Subsingleton.elim p default ▸ hV_le hη_mem_Vz
  have hs_j_eq : s_j_pb = (η_z.appLE V_z ⊤ hη_pre_Vz.ge (div (s i) hV_le (resT V_z (s j)))) • s_i_pb :=
    (pullbackGlobalSections_div_smul η_z L hV_le hη_pre_Vz).symm
  have hcross : CrossMultiplies (pullbackTuple φ_pi t₀_proj).coord
      (pullbackTuple η_z ⟨L, inferInstance, s, hs_gen⟩).coord := by
    have hcomp : φ_pi ≫ projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K)) =
        η_z ≫ toProjectiveSpaceAtUniverse s hs_gen := by
      dsimp [φ_pi, π]; rw [Category.assoc, toProjectiveSpaceOver_snd]
    have hs_pb : GeneratesStalks fun a => pullbackGlobalSections η_z L (s a) :=
      (pullbackTuple η_z ⟨L, inferInstance, s, hs_gen⟩).generates
    have hs_eq : η_z ≫ toProjectiveSpaceAtUniverse s hs_gen =
        toProjectiveSpaceAtUniverse (fun a => pullbackGlobalSections η_z L (s a)) hs_pb :=
      comp_toProjectiveSpaceAtUniverse s hs_gen η_z hs_pb
    have hiso : Isomorphic (pullbackTuple φ_pi (universalTupleOver 1 (Spec (.of K))))
        (GeneratingTuple.mk' M_pb (fun a => pullbackGlobalSections η_z L (s a)) hs_pb) :=
      (isomorphic_pullbackTuple_universalTupleOver_iff
        (GeneratingTuple.mk' M_pb (fun a => pullbackGlobalSections η_z L (s a)) hs_pb) φ_pi).mpr
        ((hcomp.trans hs_eq).trans (pointsEquiv_symm_mk' _ _).symm)
    exact crossMultiplies_of_isomorphic hiso
  have happ_eq : φ_pi.appLE V_i ⊤ hηpi_pre.ge r_ij =
      η_z.appLE V_z ⊤ hη_pre_Vz.ge (div (s i) hV_le (resT V_z (s j))) :=
    eq_of_crossMultiplies_spec_field hw_i_nv hs_i_nv hw_j_eq hs_j_eq (hcross default i j)
  have hη_app : ∀ a : Γ(C.toScheme, V_z),
      η_z.appLE V_z ⊤ hη_pre_Vz.ge a =
        (Scheme.ΓSpecIso (.of K_z)).inv (algebraMap S_z K_z
          ((C.toScheme.presheaf.germ V_z z hzV).hom a)) := fun a =>
    spec_map_comp_fromSpecStalk_appLE_apply hzV (CommRingCat.ofHom (algebraMap S_z K_z))
      hη_pre_Vz a
  have hphi_app : φ_pi.appLE V_i ⊤ hηpi_pre.ge r_ij =
      (Scheme.ΓSpecIso (.of K_z)).inv (algebraMap S_z K_z ((π.stalkMap z).hom
        ((P1.presheaf.germ V_i (π z) (hV_le_pi hzV)).hom r_ij))) := by
    have hcomp := η_z.appLE_comp_appLE π V_i V_z ⊤ hV_le_pi hη_pre_Vz.ge
    have h1 := congrArg (fun φ : Γ(P1, V_i) ⟶ Γ(Spec (.of K_z), ⊤) => φ r_ij) hcomp
    change η_z.appLE V_z ⊤ hη_pre_Vz.ge (π.appLE V_i V_z hV_le_pi r_ij) =
      φ_pi.appLE V_i ⊤ hηpi_pre.ge r_ij at h1
    rw [← h1, hη_app]
    congr 2
    have hgst := π.germ_stalkMap V_i z (hV_le_pi hzV)
    have h2 := congrArg (fun φ : Γ(P1, V_i) ⟶ CommRingCat.of S_z => φ r_ij) hgst
    have hr2 : (π.app V_i ≫ C.toScheme.presheaf.germ (π ⁻¹ᵁ V_i) z (hV_le_pi hzV)) r_ij =
        (C.toScheme.presheaf.germ V_z z hzV).hom (π.appLE V_i V_z hV_le_pi r_ij) := by
      dsimp [Scheme.Hom.appLE, CommRingCat.hom_comp]
      rw [← C.toScheme.presheaf.germ_res (homOfLE hV_le_pi) z hzV]
      rfl
    exact (h2.trans hr2).symm
  rw [hphi_app, hη_app] at happ_eq
  exact (Scheme.ΓSpecIso (.of K_z)).commRingCatIsoToRingEquiv.symm.injective happ_eq

/-- If `a` is transcendental over `k₀` and `b` is transcendental over `k₀(a)`, then `![a, b]`
is algebraically independent over `k₀`. -/
lemma algebraicIndependent_pair_of_not_isAlgebraic {k₀ F₀ : Type*} [Field k₀] [Field F₀]
    [Algebra k₀ F₀] {a b : F₀} (ha : Transcendental k₀ a)
    (hb : ¬ IsAlgebraic (IntermediateField.adjoin k₀ {a}) b) :
    AlgebraicIndependent k₀ ![a, b] := by
  rw [algebraicIndependent_iff]
  intro P hP
  let K := IntermediateField.adjoin k₀ {a}
  let φ₀ : MvPolynomial (Fin 1) k₀ →ₐ[k₀] K :=
    MvPolynomial.aeval (fun _ : Fin 1 => (⟨a, IntermediateField.mem_adjoin_simple_self k₀ a⟩ : K))
  let ψ : MvPolynomial (Fin 1) k₀ →ₐ[k₀] Polynomial k₀ :=
    MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial k₀))
  let ψ_inv : Polynomial k₀ →ₐ[k₀] MvPolynomial (Fin 1) k₀ :=
    Polynomial.aeval (MvPolynomial.X 0)
  have hψ_inv : ∀ q, ψ_inv (ψ q) = q := fun q => by
    change (ψ_inv.comp ψ) q = AlgHom.id k₀ _ q
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    simp [ψ_inv, ψ, Fin.eq_zero i]
  have hφ₀_inj : Function.Injective φ₀ := by
    intro q₁ q₂ hq
    rw [← sub_eq_zero] at hq ⊢
    rw [← map_sub] at hq
    have hq_val : Polynomial.aeval a (ψ (q₁ - q₂)) = 0 := by
      have hev : ((IsScalarTower.toAlgHom k₀ K F₀).comp φ₀) (q₁ - q₂) =
          ((Polynomial.aeval a).comp ψ) (q₁ - q₂) := by
        congr 1
        apply MvPolynomial.algHom_ext
        intro i
        simp [φ₀, ψ]
      change ((Polynomial.aeval a).comp ψ) (q₁ - q₂) = 0
      rw [← hev, AlgHom.comp_apply, hq, map_zero]
    have hψ0 : ψ (q₁ - q₂) = 0 := by
      by_contra hne
      exact ha ⟨ψ (q₁ - q₂), hne, hq_val⟩
    rw [← hψ_inv (q₁ - q₂), hψ0, map_zero]
  let P' : MvPolynomial (Fin 2) k₀ := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P
  let Q : Polynomial (MvPolynomial (Fin 1) k₀) := MvPolynomial.finSuccEquiv k₀ 1 P'
  have hQ_eval : Polynomial.aeval b (Q.map φ₀.toRingHom) = 0 := by
    let ev_poly : Polynomial (MvPolynomial (Fin 1) k₀) →ₐ[k₀] F₀ :=
      { toFun := fun f => Polynomial.aeval b (f.map φ₀.toRingHom)
        map_one' := by simp
        map_mul' := fun f g => by simp [Polynomial.map_mul]
        map_zero' := by simp
        map_add' := fun f g => by simp [Polynomial.map_add]
        commutes' := fun c => by
          rw [IsScalarTower.algebraMap_apply k₀ (MvPolynomial (Fin 1) k₀)
            (Polynomial (MvPolynomial (Fin 1) k₀)) c, Polynomial.algebraMap_eq,
            Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
            Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply k₀ K F₀] }
    have hcomp : ev_poly.comp ((MvPolynomial.finSuccEquiv k₀ 1).toAlgHom.comp
        (MvPolynomial.renameEquiv k₀ (Equiv.swap (0 : Fin 2) 1)).toAlgHom) =
        MvPolynomial.aeval ![a, b] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Matrix.cons_val_zero,
          MvPolynomial.aeval_X]
        rw [show Equiv.swap (0 : Fin 2) 1 0 = Fin.succ (0 : Fin 1) from rfl,
          MvPolynomial.finSuccEquiv_X_succ]
        change Polynomial.aeval b ((Polynomial.C (MvPolynomial.X 0)).map φ₀.toRingHom) = a
        rw [Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
          Polynomial.aeval_C]
        rfl
      · simp only [Fin.mk_one, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Matrix.cons_val_one,
          Matrix.cons_val_zero, MvPolynomial.aeval_X]
        rw [show Equiv.swap (0 : Fin 2) 1 1 = (0 : Fin 2) from rfl,
          MvPolynomial.finSuccEquiv_X_zero]
        change Polynomial.aeval b ((Polynomial.X).map φ₀.toRingHom) = b
        rw [Polynomial.map_X, Polynomial.aeval_X]
    have happ := AlgHom.congr_fun hcomp P
    simpa [ev_poly, Q, P', MvPolynomial.renameEquiv_apply] using happ.trans hP
  have hQ_map0 : Q.map φ₀.toRingHom = 0 := by
    by_contra hne
    exact hb ⟨Q.map φ₀.toRingHom, hne, hQ_eval⟩
  have hQ0 : Q = 0 := by
    apply Polynomial.ext
    intro i
    apply hφ₀_inj
    have hcoeff := congrArg (fun f : Polynomial K => f.coeff i) hQ_map0
    simpa [Polynomial.coeff_map] using hcoeff
  have hP'0 : P' = 0 := (MvPolynomial.finSuccEquiv k₀ 1).injective (hQ0.trans (map_zero _).symm)
  exact MvPolynomial.rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective
    (hP'0.trans (map_zero _).symm)

private lemma mvPoly_strict_chain_primes (k₀ : Type u) [Field k₀] {s : ℕ} (hs2 : 2 ≤ s) :
    ∃ P₀ P₁ P₂ : Ideal (MvPolynomial (Fin s) k₀),
      P₀ = ⊥ ∧ P₀.IsPrime ∧ P₁.IsPrime ∧ P₂.IsPrime ∧ P₀ < P₁ ∧ P₁ < P₂ := by
  let Mv := MvPolynomial (Fin s) k₀
  let P₀ : Ideal Mv := ⊥
  have hP0 : P₀.IsPrime := Ideal.isPrime_bot
  let x0 : Mv := MvPolynomial.X ⟨0, by omega⟩
  let x1 : Mv := MvPolynomial.X ⟨1, by omega⟩
  let ev₁ : Mv →ₐ[k₀] Mv :=
    MvPolynomial.aeval fun i => if i = ⟨0, by omega⟩ then 0 else MvPolynomial.X i
  let P₁ : Ideal Mv := RingHom.ker ev₁.toRingHom
  have hP1 : P₁.IsPrime := RingHom.ker_isPrime _
  let ev₂ : Mv →ₐ[k₀] k₀ := MvPolynomial.aeval (0 : Fin s → k₀)
  let P₂ : Ideal Mv := RingHom.ker ev₂.toRingHom
  have hP2 : P₂.IsPrime := RingHom.ker_isPrime _
  have hx0_ne : x0 ≠ 0 := MvPolynomial.X_ne_zero _
  have hx1_ne : x1 ≠ 0 := MvPolynomial.X_ne_zero _
  have hP01 : P₀ < P₁ := by
    refine lt_of_le_of_ne bot_le fun h01 => hx0_ne ?_
    change x0 ∈ P₀
    rw [h01, RingHom.mem_ker]
    dsimp [ev₁, x0]
    rw [MvPolynomial.aeval_X]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  have hP12 : P₁ < P₂ := by
    refine lt_of_le_of_ne (fun f hf => ?_) fun h12 => hx1_ne ?_
    · rw [RingHom.mem_ker] at hf ⊢
      have hcomp : ev₂.comp ev₁ = ev₂ := by
        apply MvPolynomial.algHom_ext
        intro i
        change ev₂ (ev₁ (MvPolynomial.X i)) = ev₂ (MvPolynomial.X i)
        dsimp [ev₁]
        rw [MvPolynomial.aeval_X]
        split_ifs
        · rw [map_zero]
          dsimp [ev₂]
          rw [MvPolynomial.aeval_X, Pi.zero_apply]
        · rfl
      have h1 := congrArg ev₂ hf
      rw [map_zero] at h1
      change ev₂ (ev₁ f) = 0 at h1
      rw [← AlgHom.comp_apply, hcomp] at h1
      exact h1
    · have hmem2 : x1 ∈ P₂ := by
        rw [RingHom.mem_ker]
        dsimp [ev₂, x1]
        rw [MvPolynomial.aeval_X, Pi.zero_apply]
      rw [← h12, RingHom.mem_ker] at hmem2
      have h01 : (⟨1, by omega⟩ : Fin s) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
      dsimp [ev₁, x1] at hmem2
      rw [MvPolynomial.aeval_X] at hmem2
      split_ifs at hmem2 with heq
      · exact absurd heq h01
      · exact hmem2
  exact ⟨P₀, P₁, P₂, rfl, hP0, hP1, hP2, hP01, hP12⟩

private lemma curve_mvPolynomial_le_one {k₀ : Type u} [Field k₀] (C₀ : SmoothCurve k₀)
    (U₀ : C₀.toScheme.Opens) (hU₀ : IsAffineOpen U₀)
    [Algebra k₀ Γ(C₀.toScheme, U₀)] [IsDomain Γ(C₀.toScheme, U₀)]
    {s : ℕ} (g : MvPolynomial (Fin s) k₀ →ₐ[k₀] Γ(C₀.toScheme, U₀))
    (hinj_g : Function.Injective g) (hint_g : g.IsIntegral) : s ≤ 1 := by
  by_contra hlt
  have hs2 : 2 ≤ s := by omega
  let A₀ := Γ(C₀.toScheme, U₀)
  let Mv := MvPolynomial (Fin s) k₀
  obtain ⟨P₀, P₁, P₂, hP0_eq, hP0_prime, hP1_prime, hP2_prime, hP01, hP12⟩ :=
    mvPoly_strict_chain_primes k₀ hs2
  let _ : Algebra Mv A₀ := g.toRingHom.toAlgebra
  have _ : Algebra.IsIntegral Mv A₀ := ⟨hint_g⟩
  let Q₀ : Ideal A₀ := ⊥
  have _ : Q₀.IsPrime := Ideal.isPrime_bot
  have hQ0_under : Q₀.under Mv = P₀ := by
    rw [hP0_eq, Ideal.under_def, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp hinj_g
  obtain ⟨Q₁, hQ01_le, hQ₁_prime, hQ₁_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime P₁ Q₀
      (by rw [hQ0_under, hP0_eq]; exact bot_le)
  obtain ⟨Q₂, hQ12_le, hQ₂_prime, hQ₂_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime P₂ Q₁
      (by rw [hQ₁_under]; exact hP12.le)
  have hQ01 : Q₀ < Q₁ := lt_of_le_of_ne hQ01_le fun h =>
    hP01.ne (hQ0_under.symm.trans (by rw [h]; exact hQ₁_under))
  have hQ12 : Q₁ < Q₂ := lt_of_le_of_ne hQ12_le fun h =>
    hP12.ne (hQ₁_under.symm.trans (by rw [h]; exact hQ₂_under))
  let p₀ : Spec Γ(C₀.toScheme, U₀) := ⟨Q₀, inferInstance⟩
  let p₁ : Spec Γ(C₀.toScheme, U₀) := ⟨Q₁, hQ₁_prime⟩
  let p₂ : Spec Γ(C₀.toScheme, U₀) := ⟨Q₂, hQ₂_prime⟩
  let w₀ : C₀.toScheme := U₀.ι (hU₀.isoSpec.inv p₀)
  let w₁ : C₀.toScheme := U₀.ι (hU₀.isoSpec.inv p₁)
  let w₂ : C₀.toScheme := U₀.ι (hU₀.isoSpec.inv p₂)
  let X₀ : IrreducibleCloseds C₀.toScheme :=
    ⟨closure {w₀}, isIrreducible_singleton.closure, isClosed_closure⟩
  let X₁ : IrreducibleCloseds C₀.toScheme :=
    ⟨closure {w₁}, isIrreducible_singleton.closure, isClosed_closure⟩
  let X₂ : IrreducibleCloseds C₀.toScheme :=
    ⟨closure {w₂}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hspec : ∀ {a b : Spec Γ(C₀.toScheme, U₀)}, a.asIdeal ≤ b.asIdeal →
      closure ({U₀.ι (hU₀.isoSpec.inv b)} : Set C₀.toScheme) ≤
      closure ({U₀.ι (hU₀.isoSpec.inv a)} : Set C₀.toScheme) := by
    intro a b hab
    let a' : PrimeSpectrum Γ(C₀.toScheme, U₀) := a
    let b' : PrimeSpectrum Γ(C₀.toScheme, U₀) := b
    have hba_cl : b' ∈ closure ({a'} : Set (PrimeSpectrum Γ(C₀.toScheme, U₀))) := by
      rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus]
      exact hab
    have hba_cl' : b ∈ closure ({a} : Set (Spec Γ(C₀.toScheme, U₀))) := hba_cl
    have hU_cl : (hU₀.isoSpec.inv.homeomorph) b ∈
        closure ({(hU₀.isoSpec.inv.homeomorph) a} : Set U₀.toScheme) := by
      have himg := hU₀.isoSpec.inv.homeomorph.image_closure ({a} : Set (Spec Γ(C₀.toScheme, U₀)))
      rw [Set.image_singleton] at himg
      rw [← himg]
      exact ⟨b, hba_cl', rfl⟩
    have hC_cl : U₀.ι (hU₀.isoSpec.inv b) ∈
        closure (U₀.ι '' ({(hU₀.isoSpec.inv.homeomorph) a} : Set U₀.toScheme)) :=
      image_closure_subset_closure_image U₀.ι.continuous ⟨_, hU_cl, rfl⟩
    rw [Set.image_singleton] at hC_cl
    exact closure_minimal (Set.singleton_subset_iff.mpr hC_cl) isClosed_closure
  have hlt_lt : ∀ {a b : Spec Γ(C₀.toScheme, U₀)}, a.asIdeal < b.asIdeal →
      (⟨closure {U₀.ι (hU₀.isoSpec.inv b)}, isIrreducible_singleton.closure, isClosed_closure⟩ :
        IrreducibleCloseds C₀.toScheme) <
      ⟨closure {U₀.ι (hU₀.isoSpec.inv a)}, isIrreducible_singleton.closure, isClosed_closure⟩ := by
    intro a b hab
    refine lt_of_le_of_ne (hspec hab.le) fun heq => ?_
    have hmem : U₀.ι (hU₀.isoSpec.inv a) ∈ closure ({U₀.ι (hU₀.isoSpec.inv b)} : Set C₀.toScheme) := by
      have hcar := congrArg IrreducibleCloseds.carrier heq
      dsimp only at hcar
      rw [hcar]
      exact subset_closure rfl
    have hU_mem : (hU₀.isoSpec.inv.homeomorph) a ∈
        closure ({(hU₀.isoSpec.inv.homeomorph) b} : Set U₀.toScheme) := by
      have hsub_cl := U₀.isOpenEmbedding'.isInducing.closure_eq_preimage_closure_image
        {⟨(hU₀.isoSpec.inv b).1, (hU₀.isoSpec.inv b).2⟩}
      have h_in : (⟨(hU₀.isoSpec.inv a).1, (hU₀.isoSpec.inv a).2⟩ : _) ∈
          Subtype.val ⁻¹' closure (Subtype.val ''
            {⟨(hU₀.isoSpec.inv b).1, (hU₀.isoSpec.inv b).2⟩}) := by
        rw [Set.mem_preimage, Set.image_singleton]
        exact hmem
      exact hsub_cl.symm.subset h_in
    have ha_cl : a ∈ closure ({b} : Set (Spec Γ(C₀.toScheme, U₀))) := by
      have himg := hU₀.isoSpec.inv.homeomorph.image_closure ({b} : Set (Spec Γ(C₀.toScheme, U₀)))
      rw [Set.image_singleton] at himg
      rw [← himg] at hU_mem
      obtain ⟨x, hx, hfx⟩ := hU_mem
      have hxa : x = a := hU₀.isoSpec.inv.homeomorph.injective hfx
      exact hxa ▸ hx
    let a' : PrimeSpectrum Γ(C₀.toScheme, U₀) := a
    let b' : PrimeSpectrum Γ(C₀.toScheme, U₀) := b
    have ha_cl' : a' ∈ closure ({b'} : Set (PrimeSpectrum Γ(C₀.toScheme, U₀))) := ha_cl
    rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus] at ha_cl'
    exact hab.not_ge ha_cl'
  let ser : LTSeries (IrreducibleCloseds C₀.toScheme) :=
    ⟨2, ![X₂, X₁, X₀], fun i => by fin_cases i <;> [exact hlt_lt hQ12; exact hlt_lt hQ01]⟩
  have h2 : (2 : WithBot ℕ∞) ≤ topologicalKrullDim C₀.toScheme :=
    le_iSup (fun s : LTSeries (IrreducibleCloseds C₀.toScheme) => (s.length : WithBot ℕ∞)) ser
  rw [smoothCurve_topologicalKrullDim_eq_one C₀] at h2
  norm_num at h2

/-- Constructs a nonvanishing `k₀`-derivation on the function field of a non-degenerate embedded
smooth curve `C₀ ↪ ℙ^r_{k₀}` (`r ≥ 2`) together with a ratio coordinate having nonzero second
derivative. -/
lemma curve_affine_derivation {k₀ : Type u} [Field k₀] [IsAlgClosed k₀] [CharZero k₀]
    {r : ℕ} (hr : 2 ≤ r) {C₀ : SmoothCurve k₀} {L₀ : C₀.toScheme.Modules}
    [IsInvertibleModule C₀.toScheme L₀] (b : Fin (r + 1) → Γ(L₀, ⊤))
    (hU₀ : IsAffineOpen (nvOpen L₀ (b 0)))
    (hx_indep :
      let _ : Algebra k₀ Γ(C₀.toScheme, nvOpen L₀ (b 0)) :=
        ((C₀.str.appLE ⊤ (nvOpen L₀ (b 0)) le_top).hom.comp
          (Scheme.ΓSpecIso (.of k₀)).inv.hom).toAlgebra
      LinearIndependent k₀ (fun a : Fin (r + 1) =>
        div (b 0) le_rfl (resT (nvOpen L₀ (b 0)) (b a)))) :
    let U₀ := nvOpen L₀ (b 0)
    let A₀ := Γ(C₀.toScheme, U₀)
    let _ : Algebra k₀ A₀ :=
      ((C₀.str.appLE ⊤ U₀ le_top).hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom).toAlgebra
    let _ : IsDomain A₀ := @isDomain_of_nontrivial_isAffineOpen k₀ _ C₀ U₀ hU₀
      ⟨⟨div (b 0) le_rfl (resT U₀ (b 0)), 0, hx_indep.ne_zero 0⟩⟩
    let F₀ := FractionRing A₀
    let _ : Field F₀ := IsFractionRing.toField A₀ (K := F₀)
    let xF : Fin (r + 1) → F₀ := fun a =>
      algebraMap A₀ F₀ (div (b 0) le_rfl (resT U₀ (b a)))
    Transcendental k₀ (xF ⟨1, by omega⟩) ∧
    Algebra.IsAlgebraic (IntermediateField.adjoin k₀ {xF ⟨1, by omega⟩}) F₀ ∧
    ∃ liftDual : F₀ →ₐ[k₀] DualNumber F₀,
      (∀ z, (liftDual z).fst = z) ∧
      (liftDual (xF ⟨1, by omega⟩)).snd = 1 ∧
      (∀ w : F₀, (liftDual w).snd = 0 → w ∈ Set.range (algebraMap k₀ F₀)) ∧
      ((liftDual ((liftDual (xF ⟨2, by omega⟩)).snd)).snd ≠ 0) := by
  let U₀ := nvOpen L₀ (b 0)
  let A₀ := Γ(C₀.toScheme, U₀)
  let _ : Algebra k₀ A₀ :=
    ((C₀.str.appLE ⊤ U₀ le_top).hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom).toAlgebra
  have _ : Nontrivial A₀ := ⟨⟨div (b 0) le_rfl (resT U₀ (b 0)), 0, hx_indep.ne_zero 0⟩⟩
  let _ : IsDomain A₀ := isDomain_of_nontrivial_isAffineOpen hU₀
  let F₀ := FractionRing A₀
  let _ : Field F₀ := IsFractionRing.toField A₀ (K := F₀)
  let _ : CharZero F₀ := charZero_of_injective_algebraMap (RingHom.injective (algebraMap k₀ F₀))
  let x : Fin (r + 1) → A₀ := fun a => div (b 0) le_rfl (resT U₀ (b a))
  let xF : Fin (r + 1) → F₀ := fun a => algebraMap A₀ F₀ (x a)
  have hx0 : x 0 = 1 := by
    refine eq_of_smul_eq_smul (b 0) le_rfl ?_
    rw [div_smul (b 0) le_rfl, one_smul]
  have hxF0 : xF 0 = 1 := by dsimp [xF]; rw [hx0, map_one]
  have hxF_indep : LinearIndependent k₀ xF :=
    hx_indep.map' (IsScalarTower.toAlgHom k₀ A₀ F₀).toLinearMap
      (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective A₀ F₀))
  have hx1_trans : Transcendental k₀ (xF ⟨1, by omega⟩) := by
    intro halg
    let K₁ := IntermediateField.adjoin k₀ {xF ⟨1, by omega⟩}
    have _ : FiniteDimensional k₀ K₁ := IntermediateField.adjoin.finiteDimensional halg.isIntegral
    have _ : Algebra.IsIntegral k₀ K₁ := Algebra.IsIntegral.of_finite k₀ K₁
    have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k₀) (K := K₁)
    obtain ⟨c, hc⟩ := hbij.2 ⟨xF ⟨1, by omega⟩, IntermediateField.mem_adjoin_simple_self k₀ _⟩
    have hcx : algebraMap k₀ F₀ c = xF ⟨1, by omega⟩ := congrArg Subtype.val hc
    have hlin : (∑ a : Fin (r + 1), (if a = 0 then c else if a = ⟨1, by omega⟩ then -1 else 0) •
        xF a) = 0 := by
      have h01 : (0 : Fin (r + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (r + 1))),
        ← Finset.add_sum_erase (Finset.univ.erase (0 : Fin (r + 1))) _
          (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ a ∈ (Finset.univ.erase (0 : Fin (r + 1))).erase ⟨1, by omega⟩,
          (if a = 0 then c else if a = ⟨1, by omega⟩ then -1 else 0) • xF a = 0 :=
        Finset.sum_eq_zero fun a ha => by
          obtain ⟨ha1, ha0⟩ := Finset.mem_erase.mp ha
          obtain ⟨ha0', -⟩ := Finset.mem_erase.mp ha0
          simp [ha0', ha1]
      rw [hrest, add_zero]
      have hf0 : (if (0 : Fin (r + 1)) = 0 then c
          else if (0 : Fin (r + 1)) = ⟨1, by omega⟩ then -1 else 0) = c := by
        split_ifs with h
        · rfl
        · exact absurd rfl h
      have hf1 : (if (⟨1, by omega⟩ : Fin (r + 1)) = 0 then c
          else if (⟨1, by omega⟩ : Fin (r + 1)) = ⟨1, by omega⟩ then -1 else 0) = -1 := by
        split_ifs with ha ha'
        · exact absurd ha h01.symm
        · rfl
        · exact absurd rfl ha'
      change (if (0 : Fin (r + 1)) = 0 then c else if (0 : Fin (r + 1)) = ⟨1, by omega⟩ then -1 else 0) •
            xF 0 +
          (if (⟨1, by omega⟩ : Fin (r + 1)) = 0 then c
            else if (⟨1, by omega⟩ : Fin (r + 1)) = ⟨1, by omega⟩ then -1 else 0) •
            xF ⟨1, by omega⟩ = 0
      rw [hf0, hf1, hxF0, Algebra.smul_def, mul_one, neg_smul, one_smul, hcx, add_neg_cancel]
    have hzero := (Fintype.linearIndependent_iff.mp hxF_indep) _ hlin ⟨1, by omega⟩
    have h01 : (⟨1, by omega⟩ : Fin (r + 1)) ≠ 0 := by simp [Fin.ext_iff]
    simp [h01] at hzero
  have _ : LocallyOfFiniteType C₀.str := by
    have _ : Smooth C₀.str := SmoothOfRelativeDimension.smooth 1 _
    infer_instance
  have hft_A0 : Algebra.FiniteType k₀ A₀ := by
    have hft_C : (C₀.str.appLE ⊤ U₀ le_top).hom.FiniteType :=
      HasRingHomProperty.appLE @LocallyOfFiniteType C₀.str inferInstance ⟨⊤, isAffineOpen_top _⟩
        ⟨U₀, hU₀⟩ le_top
    have hft_iso : (Scheme.ΓSpecIso (.of k₀)).inv.hom.FiniteType :=
      RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of k₀)).commRingCatIsoToRingEquiv.symm.surjective
    exact RingHom.finiteType_algebraMap.mp (hft_C.comp hft_iso)
  obtain ⟨s, g, hinj_g, hint_g⟩ := exists_integral_inj_algHom_of_fg k₀ A₀
  have hs_le_one : s ≤ 1 := curve_mvPolynomial_le_one C₀ U₀ hU₀ g hinj_g hint_g
  have hK₁_alg : Algebra.IsAlgebraic (IntermediateField.adjoin k₀ {xF ⟨1, by omega⟩}) F₀ := by
    classical
    refine ⟨fun y => ?_⟩
    by_contra hnot
    let g_F : MvPolynomial (Fin s) k₀ →ₐ[k₀] F₀ := (IsScalarTower.toAlgHom k₀ A₀ F₀).comp g
    let S : Finset F₀ := Finset.univ.image fun i : Fin s => g_F (MvPolynomial.X i)
    have hS : S.card ≤ 1 := Finset.card_image_le.trans (by simp [hs_le_one])
    let K_S := IntermediateField.adjoin k₀ (S : Set F₀)
    have hF_alg_S : ∀ z : F₀, IsAlgebraic K_S z := by
      have hA_alg_S : ∀ a : A₀, IsAlgebraic K_S (algebraMap A₀ F₀ a) := fun a => by
        obtain ⟨P, hP_monic, hPa⟩ := hint_g a
        let g_KS : MvPolynomial (Fin s) k₀ →+* K_S :=
          { toFun := fun m => ⟨g_F m, by
              induction m using MvPolynomial.induction_on with
              | C c => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; exact K_S.algebraMap_mem c
              | add p q hp hq => rw [map_add]; exact K_S.add_mem hp hq
              | mul_X p i hp =>
                rw [map_mul]
                exact K_S.mul_mem hp (IntermediateField.subset_adjoin k₀ _
                  (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))⟩
            map_one' := Subtype.ext (map_one g_F)
            map_mul' := fun x y => Subtype.ext (map_mul g_F x y)
            map_zero' := Subtype.ext (map_zero g_F)
            map_add' := fun x y => Subtype.ext (map_add g_F x y) }
        have hcomp_g : (algebraMap K_S F₀).comp g_KS = g_F.toRingHom :=
          RingHom.ext fun _ => rfl
        let _ : Algebra (MvPolynomial (Fin s) k₀) A₀ := g.toRingHom.toAlgebra
        have hPa' : Polynomial.eval₂ g.toRingHom a P = 0 := hPa
        have hP_K : Polynomial.aeval (algebraMap A₀ F₀ a) (P.map g_KS) = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp_g,
            show g_F.toRingHom = (algebraMap A₀ F₀).comp g.toRingHom from rfl,
            ← Polynomial.hom_eval₂, hPa', map_zero]
        refine ⟨P.map g_KS, (hP_monic.map g_KS).ne_zero, hP_K⟩
      intro z
      obtain ⟨⟨a, b⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A₀) z
      have hmul : z * algebraMap A₀ F₀ b.1 = algebraMap A₀ F₀ a := by
        rw [← hmk]
        exact IsLocalization.mk'_spec F₀ a b
      have hb0 : algebraMap A₀ F₀ b.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
      have hz_eq :=
        (@eq_mul_inv_iff_mul_eq₀ F₀ (@DivisionRing.toDivisionSemiring F₀ _).toGroupWithZero
          _ _ _ hb0).mpr hmul
      rw [hz_eq]
      exact ((hA_alg_S a).isIntegral.mul (hA_alg_S b.1).isIntegral.inv).isAlgebraic
    have hpair_ind : AlgebraicIndependent k₀ ![xF ⟨1, by omega⟩, y] :=
      algebraicIndependent_pair_of_not_isAlgebraic hx1_trans hnot
    exact not_forall_isAlgebraic_of_algebraicIndependent ![xF ⟨1, by omega⟩, y] hpair_ind S hS
      fun j => hF_alg_S _
  obtain ⟨liftDual, hfst, hDx1⟩ :=
    exists_derivation_of_trdeg_one (xF ⟨1, by omega⟩) hx1_trans hK₁_alg
  let D : F₀ → F₀ := fun z => (liftDual z).snd
  have hD_add : ∀ a b, D (a + b) = D a + D b := fun a b => by
    dsimp [D]; rw [map_add]; rfl
  have hD_mul : ∀ a b, D (a * b) = a * D b + D a * b := fun a b => by
    dsimp [D]; rw [map_mul, DualNumber.snd_mul, hfst a, hfst b]
  have hD_alg : ∀ c : k₀, D (algebraMap k₀ F₀ c) = 0 := fun c => by
    dsimp [D]
    rw [liftDual.commutes, IsScalarTower.algebraMap_apply k₀ F₀ (DualNumber F₀),
      TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl]
  have hD_inv : ∀ {a b : F₀}, a * b = 1 → D a = 0 → D b = 0 := fun {a b} hab hDa => by
    have h1 := hD_mul a b
    rw [hab, show (1 : F₀) = algebraMap k₀ F₀ 1 from (map_one _).symm,
      hD_alg 1, hDa, zero_mul, add_zero] at h1
    have ha0 : a ≠ 0 := fun h0 => by rw [h0, zero_mul] at hab; exact zero_ne_one hab
    exact (mul_eq_zero.mp h1.symm).resolve_left ha0
  have hD_ker : ∀ w : F₀, D w = 0 → w ∈ Set.range (algebraMap k₀ F₀) := by
    intro w hDw
    by_cases halg_w : IsAlgebraic k₀ w
    · let K_w := IntermediateField.adjoin k₀ {w}
      have _ : FiniteDimensional k₀ K_w := IntermediateField.adjoin.finiteDimensional halg_w.isIntegral
      have _ : Algebra.IsIntegral k₀ K_w := Algebra.IsIntegral.of_finite k₀ K_w
      obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k₀) (K := K_w)).2
        ⟨w, IntermediateField.mem_adjoin_simple_self k₀ w⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    · have hw_trans : Transcendental k₀ w := halg_w
      have hKw_alg : Algebra.IsAlgebraic (IntermediateField.adjoin k₀ {w}) F₀ := by
        refine ⟨fun z => ?_⟩
        by_contra hz_trans
        have hpair : AlgebraicIndependent k₀ ![w, z] :=
          algebraicIndependent_pair_of_not_isAlgebraic hw_trans hz_trans
        exact not_forall_isAlgebraic_of_algebraicIndependent ![w, z] hpair {xF ⟨1, by omega⟩} (by simp)
          fun j => by
            rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
            · have h0 : ![w, z] 0 = w := rfl
              rw [h0, Finset.coe_singleton]
              exact hK₁_alg.1 w
            · have h1 : ![w, z] 1 = z := rfl
              rw [h1, Finset.coe_singleton]
              exact hK₁_alg.1 z
      let K_w := IntermediateField.adjoin k₀ {w}
      have hD_Kw : ∀ z ∈ K_w, D z = 0 := fun z hz => by
        induction hz using IntermediateField.adjoin_induction with
        | mem u hu => rw [Set.mem_singleton_iff] at hu; subst hu; exact hDw
        | algebraMap c => exact hD_alg c
        | add u v _ _ hu hv => rw [hD_add, hu, hv, add_zero]
        | mul u v _ _ hu hv => rw [hD_mul, hu, hv, mul_zero, zero_mul, add_zero]
        | inv u _ hu =>
          let d₀ : DivisionSemiring F₀ := inferInstance
          by_cases hu0 : u = 0
          · subst hu0
            have h0 : (@Inv.inv F₀ d₀.toGroupWithZero.toInv 0) = 0 :=
              @inv_zero F₀ d₀.toGroupWithZero
            change D (@Inv.inv F₀ d₀.toGroupWithZero.toInv 0) = 0
            rw [h0]
            dsimp [D]
            rw [map_zero]
            rfl
          · exact hD_inv (@mul_inv_cancel₀ F₀ d₀.toGroupWithZero u hu0) hu
      have hx_alg_w : IsIntegral K_w (xF ⟨1, by omega⟩) := (hKw_alg.1 (xF ⟨1, by omega⟩)).isIntegral
      let P : Polynomial K_w := minpoly K_w (xF ⟨1, by omega⟩)
      have hP_monic : P.Monic := minpoly.monic hx_alg_w
      have hP_pos : 0 < P.natDegree := minpoly.natDegree_pos hx_alg_w
      have hP_eval : Polynomial.aeval (xF ⟨1, by omega⟩) P = 0 := minpoly.aeval K_w _
      have hlift_P : ∀ Q : Polynomial K_w, (liftDual (Polynomial.aeval (xF ⟨1, by omega⟩) Q)).snd =
          Polynomial.aeval (xF ⟨1, by omega⟩) (Polynomial.derivative Q) := fun Q => by
        induction Q using Polynomial.induction_on with
        | C c =>
          simp only [Polynomial.aeval_C, Polynomial.derivative_C, map_zero]
          exact hD_Kw c.1 c.2
        | add p q hp hq =>
          rw [Polynomial.aeval_add, Polynomial.derivative_add, Polynomial.aeval_add]
          have hp' : D (Polynomial.aeval (xF ⟨1, by omega⟩) p) =
              Polynomial.aeval (xF ⟨1, by omega⟩) (Polynomial.derivative p) := hp
          have hq' : D (Polynomial.aeval (xF ⟨1, by omega⟩) q) =
              Polynomial.aeval (xF ⟨1, by omega⟩) (Polynomial.derivative q) := hq
          change D (Polynomial.aeval (xF ⟨1, by omega⟩) p + Polynomial.aeval (xF ⟨1, by omega⟩) q) =
            Polynomial.aeval (xF ⟨1, by omega⟩) (Polynomial.derivative p) +
              Polynomial.aeval (xF ⟨1, by omega⟩) (Polynomial.derivative q)
          rw [hD_add, hp', hq']
        | monomial n c hn =>
          rw [pow_succ, ← mul_assoc, Polynomial.aeval_mul, Polynomial.aeval_X,
            Polynomial.derivative_mul, Polynomial.derivative_X, mul_one,
            Polynomial.aeval_add,
            Polynomial.aeval_mul (p := Polynomial.derivative (Polynomial.C c * Polynomial.X ^ n))
              (q := Polynomial.X),
            Polynomial.aeval_X]
          change D (Polynomial.aeval (xF ⟨1, by omega⟩) (Polynomial.C c * Polynomial.X ^ n) *
              xF ⟨1, by omega⟩) =
            Polynomial.aeval (xF ⟨1, by omega⟩) (Polynomial.derivative (Polynomial.C c * Polynomial.X ^ n)) *
              xF ⟨1, by omega⟩ + Polynomial.aeval (xF ⟨1, by omega⟩) (Polynomial.C c * Polynomial.X ^ n)
          rw [hD_mul]
          dsimp only [D]
          rw [hDx1, hn, mul_one, add_comm]
      have hder_0 : Polynomial.aeval (xF ⟨1, by omega⟩) (Polynomial.derivative P) = 0 := by
        rw [← hlift_P P, hP_eval, map_zero]; rfl
      have hder_ne : Polynomial.derivative P ≠ 0 := by
        have _ : CharZero K_w :=
          charZero_of_injective_algebraMap (RingHom.injective (algebraMap k₀ K_w))
        exact Polynomial.derivative_ne_zero.mpr hP_pos.ne'
      have hder_lt : (Polynomial.derivative P).natDegree < P.natDegree :=
        Polynomial.natDegree_derivative_lt hP_pos.ne'
      have hmin := minpoly.degree_le_of_ne_zero K_w (xF ⟨1, by omega⟩) hder_ne hder_0
      rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, Polynomial.degree_eq_natDegree hder_ne]
        at hmin
      exact absurd hmin (not_le_of_gt (WithBot.coe_lt_coe.mpr hder_lt))
  have hDDx2 : D (D (xF ⟨2, by omega⟩)) ≠ 0 := by
    intro h0
    obtain ⟨c₁, hc₁⟩ := hD_ker _ h0
    have hD_sub : D (xF ⟨2, by omega⟩ - c₁ • xF ⟨1, by omega⟩) = 0 := by
      have hDx1' : D (xF ⟨1, by omega⟩) = 1 := hDx1
      rw [show xF ⟨2, by omega⟩ - c₁ • xF ⟨1, by omega⟩ =
          xF ⟨2, by omega⟩ + (-algebraMap k₀ F₀ c₁) * xF ⟨1, by omega⟩ from by
        rw [Algebra.smul_def]; ring]
      rw [hD_add, hD_mul, hDx1', mul_one, show (-algebraMap k₀ F₀ c₁) = algebraMap k₀ F₀ (-c₁) from
        (map_neg _ _).symm, hD_alg (-c₁), zero_mul, add_zero, ← hc₁, ← map_add, add_neg_cancel,
        map_zero]
    obtain ⟨c₀, hc₀⟩ := hD_ker _ hD_sub
    have hlin : (∑ a : Fin (r + 1), (if a = ⟨2, by omega⟩ then (1 : k₀) else
        if a = ⟨1, by omega⟩ then -c₁ else if a = 0 then -c₀ else 0) • xF a) = 0 := by
      have h01 : (0 : Fin (r + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have h02 : (0 : Fin (r + 1)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      have h12 : (⟨1, by omega⟩ : Fin (r + 1)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      have heq : (∑ a : Fin (r + 1), (if a = ⟨2, by omega⟩ then (1 : k₀) else
          if a = ⟨1, by omega⟩ then -c₁ else if a = 0 then -c₀ else 0) • xF a) =
          xF ⟨2, by omega⟩ - c₁ • xF ⟨1, by omega⟩ - c₀ • xF 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨2, by omega⟩ : Fin (r + 1)))]
        rw [← Finset.add_sum_erase (Finset.univ.erase (⟨2, by omega⟩ : Fin (r + 1))) _
          (Finset.mem_erase.mpr ⟨h12, Finset.mem_univ _⟩)]
        rw [← Finset.add_sum_erase
          ((Finset.univ.erase (⟨2, by omega⟩ : Fin (r + 1))).erase (⟨1, by omega⟩ : Fin (r + 1))) _
          (Finset.mem_erase.mpr ⟨h01, Finset.mem_erase.mpr ⟨h02, Finset.mem_univ _⟩⟩)]
        have hrest : (∑ a ∈ (((Finset.univ : Finset (Fin (r + 1))).erase
            (⟨2, by omega⟩ : Fin (r + 1))).erase (⟨1, by omega⟩ : Fin (r + 1))).erase 0,
            (if a = ⟨2, by omega⟩ then (1 : k₀) else
              if a = ⟨1, by omega⟩ then -c₁ else if a = 0 then -c₀ else 0) • xF a) = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
          have ha1 : a ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          have ha2 : a ≠ ⟨2, by omega⟩ :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2).1
          simp [ha0, ha1, ha2]
        rw [hrest, add_zero]
        have hf2 : (if (⟨2, by omega⟩ : Fin (r + 1)) = ⟨2, by omega⟩ then (1 : k₀)
            else if (⟨2, by omega⟩ : Fin (r + 1)) = ⟨1, by omega⟩ then -c₁
            else if (⟨2, by omega⟩ : Fin (r + 1)) = 0 then -c₀ else 0) = 1 := by simp
        have hf1 : (if (⟨1, by omega⟩ : Fin (r + 1)) = ⟨2, by omega⟩ then (1 : k₀)
            else if (⟨1, by omega⟩ : Fin (r + 1)) = ⟨1, by omega⟩ then -c₁
            else if (⟨1, by omega⟩ : Fin (r + 1)) = 0 then -c₀ else 0) = -c₁ := by simp [h12]
        have hf0 : (if (0 : Fin (r + 1)) = ⟨2, by omega⟩ then (1 : k₀)
            else if (0 : Fin (r + 1)) = ⟨1, by omega⟩ then -c₁
            else if (0 : Fin (r + 1)) = 0 then -c₀ else 0) = -c₀ := by simp [h02, h01]
        rw [hf2, hf1, hf0, one_smul, neg_smul, neg_smul]
        abel
      rw [heq, hxF0, Algebra.smul_def c₀, mul_one, hc₀, sub_self]
    have hzero := (Fintype.linearIndependent_iff.mp hxF_indep) _ hlin ⟨2, by omega⟩
    simp at hzero
  exact ⟨hx1_trans, hK₁_alg, liftDual, hfst, hDx1, hD_ker, hDDx2⟩

/-- Given `k` linearly independent linear relations over `K_sub` among `(a_i)_{i ∈ ι}`, there is a
`k`-element subset `S ⊆ ι` whose entries are generated over `K_sub` by the remaining entries. -/
lemma exists_elim_subset {k₀ Ω : Type u} [Field k₀] [Field Ω] [Algebra k₀ Ω]
    (K_sub : IntermediateField k₀ Ω) (k : ℕ) :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      (u : Fin k → ι → K_sub) (a : ι → Ω),
      LinearIndependent (↥K_sub) u →
      (∀ b : Fin k, (∑ j : ι, (u b j).1 * a j) = 0) →
      ∃ S : Finset ι, S.card = k ∧
        ∀ i : ι, a i ∈ IntermediateField.adjoin k₀
          ((K_sub : Set Ω) ∪ a '' ↑(Finset.univ \ S : Finset ι)) := by
  induction k with
  | zero =>
    intro ι _ _ u a _ _
    refine ⟨∅, Finset.card_empty, fun i => ?_⟩
    exact IntermediateField.subset_adjoin k₀ _
      (Set.mem_union_right _ ⟨i, by simp, rfl⟩)
  | succ k ih =>
    intro ι _ _ u a hu h_orth
    have hu0_ne : u 0 ≠ 0 := hu.ne_zero 0
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0_ne
    let ι' := {j : ι // j ≠ i₀}
    let u' : Fin k → ι' → K_sub := fun b j =>
      u b.succ j.1 - (u b.succ i₀ / u 0 i₀) * u 0 j.1
    let a' : ι' → Ω := fun j => a j.1
    have hu' : LinearIndependent (↥K_sub) u' := by
      rw [Fintype.linearIndependent_iff] at hu ⊢
      intro c hc m
      let α : K_sub := - ∑ b : Fin k, c b * (u b.succ i₀ / u 0 i₀)
      have hcomb : (∑ b : Fin (k + 1), (Fin.cons α c : Fin (k + 1) → K_sub) b • u b) = 0 := by
        funext j
        rw [Finset.sum_apply, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        by_cases hj : j = i₀
        · subst j
          dsimp [α]
          calc
            (-∑ b : Fin k, c b * (u b.succ i₀ / u 0 i₀)) * u 0 i₀ +
                ∑ b : Fin k, c b * u b.succ i₀
                = -(∑ b : Fin k, c b * (u b.succ i₀ / u 0 i₀) * u 0 i₀) +
                    ∑ b : Fin k, c b * u b.succ i₀ := by
                  rw [neg_mul, Finset.sum_mul]
            _ = -(∑ b : Fin k, c b * u b.succ i₀) + ∑ b : Fin k, c b * u b.succ i₀ := by
                  congr 2; refine Finset.sum_congr rfl fun b _ => ?_; rw [mul_assoc, div_mul_cancel₀ _ hi₀]
            _ = 0 := neg_add_cancel _
        · have hcj := congrFun hc ⟨j, hj⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u'] at hcj
          have hexp : ∑ b : Fin k, c b * (u b.succ j - (u b.succ i₀ / u 0 i₀) * u 0 j) =
              (∑ b : Fin k, c b * u b.succ j) -
                (∑ b : Fin k, c b * (u b.succ i₀ / u 0 i₀)) * u 0 j := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
          rw [hexp, sub_eq_zero] at hcj
          dsimp [α]
          rw [neg_mul, hcj, neg_add_cancel]
      simpa using hu (Fin.cons α c) hcomb m.succ
    have h_orth' : ∀ b : Fin k, (∑ j : ι', (u' b j).1 * a' j) = 0 := by
      intro b
      let f : ι → Ω := fun j =>
        (u b.succ j - (u b.succ i₀ / u 0 i₀) * u 0 j).1 * a j
      have hf_i0 : f i₀ = 0 := by
        dsimp [f]
        have hsub0 : u b.succ i₀ - (u b.succ i₀ / u 0 i₀) * u 0 i₀ = 0 := by
          rw [div_mul_cancel₀ _ hi₀, sub_self]
        change ((u b.succ i₀ - (u b.succ i₀ / u 0 i₀) * u 0 i₀ : K_sub) : Ω) * a i₀ = 0
        rw [hsub0, ZeroMemClass.coe_zero, zero_mul]
      have hsum_full : (∑ j : ι, f j) = 0 := by
        have h1 : (∑ j : ι, (u b.succ j).1 * a j) = 0 := h_orth b.succ
        have h2 : (∑ j : ι, (u 0 j).1 * a j) = 0 := h_orth 0
        calc
          (∑ j : ι, f j) = ∑ j : ι, ((u b.succ j).1 * a j -
              (u b.succ i₀ / u 0 i₀).1 * ((u 0 j).1 * a j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [f]; ring
          _ = (∑ j : ι, (u b.succ j).1 * a j) -
              (u b.succ i₀ / u 0 i₀).1 * ∑ j : ι, (u 0 j).1 * a j := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = 0 - _ * 0 := by rw [h1, h2]
          _ = 0 := by ring
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀), hf_i0, zero_add] at hsum_full
      have h_eq : (∑ j : ι', (u' b j).1 * a' j) = ∑ j ∈ Finset.univ.erase i₀, f j := by
        have heq_sub : (∑ j : ι', (u' b j).1 * a' j) =
            ∑ j : {j : ι // j ∈ Finset.univ.erase i₀}, f j.1 := by
          refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun j => ?_) _ _ (fun _ => rfl)
          simp [Finset.mem_erase]
        rw [heq_sub, Finset.sum_subtype (Finset.univ.erase i₀) (fun _ => Iff.rfl) f]
      exact h_eq.trans hsum_full
    obtain ⟨S', hS'_card, hS'_mem⟩ := ih u' a' hu' h_orth'
    let S : Finset ι := insert i₀ (S'.map ⟨Subtype.val, Subtype.val_injective⟩)
    have hi₀_not : i₀ ∉ S'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
      exact j.2 hj
    refine ⟨S, by rw [Finset.card_insert_of_notMem hi₀_not, Finset.card_map, hS'_card], ?_⟩
    let L_S := IntermediateField.adjoin k₀ ((K_sub : Set Ω) ∪ a '' ↑(Finset.univ \ S : Finset ι))
    have ha_ne : ∀ j : ι, j ≠ i₀ → a j ∈ L_S := fun j hj => by
      have h1 := hS'_mem ⟨j, hj⟩
      have hsub : IntermediateField.adjoin k₀
          ((K_sub : Set Ω) ∪ a' '' ↑(Finset.univ \ S' : Finset ι')) ≤ L_S := by
        refine IntermediateField.adjoin.mono k₀ _ _ (Set.union_subset Set.subset_union_left ?_)
        rintro y ⟨x, hx, rfl⟩
        refine Set.mem_union_right _ ⟨x.1, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_sdiff] at hx ⊢
        refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
        rcases Finset.mem_insert.mp hmem with hx0 | hxm
        · exact x.2 hx0
        · obtain ⟨w, hw, hw_eq⟩ := Finset.mem_map.mp hxm
          have hxw : w = x := Subtype.ext hw_eq
          exact hx.2 (hxw ▸ hw)
      exact hsub h1
    intro i
    by_cases hi : i = i₀
    · subst hi
      have h0 := h_orth 0
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h0
      have hi_val : a i = -(∑ j ∈ Finset.univ.erase i, (u 0 j).1 * a j) / (u 0 i).1 := by
        have hne : (u 0 i).1 ≠ 0 := fun hzero => hi₀ (Subtype.ext hzero)
        have hmul : (u 0 i).1 * a i = -(∑ j ∈ Finset.univ.erase i, (u 0 j).1 * a j) :=
          eq_neg_of_add_eq_zero_left h0
        rw [← hmul, mul_div_cancel_left₀ _ hne]
      rw [hi_val]
      refine L_S.div_mem (L_S.neg_mem (L_S.sum_mem fun j hj => ?_))
        (IntermediateField.subset_adjoin k₀ _ (Set.mem_union_left _ (u 0 i).2))
      exact L_S.mul_mem
        (IntermediateField.subset_adjoin k₀ _ (Set.mem_union_left _ (u 0 j).2))
        (ha_ne j (Finset.mem_erase.mp hj).1)
    · exact ha_ne i hi

/-- If every element of `K_sub` is algebraic over `k₀(T)`, then every element of `k₀(K_sub ∪ R)`
is algebraic over `k₀(T ∪ R)`. -/
lemma isAlgebraic_adjoin_of_isAlgebraic {k₀ Ω : Type u} [Field k₀] [Field Ω]
    [Algebra k₀ Ω] (K_sub : IntermediateField k₀ Ω) (T R : Set Ω)
    (hK_alg : ∀ u ∈ K_sub, IsAlgebraic (IntermediateField.adjoin k₀ T) u) :
    ∀ z ∈ IntermediateField.adjoin k₀ ((K_sub : Set Ω) ∪ R),
      IsAlgebraic (IntermediateField.adjoin k₀ (T ∪ R)) z := by
  intro z hz
  let M := IntermediateField.adjoin k₀ (T ∪ R)
  have hTM : IntermediateField.adjoin k₀ T ≤ M :=
    IntermediateField.adjoin.mono k₀ _ _ Set.subset_union_left
  let _ : Algebra (IntermediateField.adjoin k₀ T) M :=
    (IntermediateField.inclusion hTM).toRingHom.toAlgebra
  have _ : IsScalarTower (IntermediateField.adjoin k₀ T) M Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hz_int : IsIntegral M z := by
    induction hz using IntermediateField.adjoin_induction with
    | mem u hu =>
      rcases hu with huK | huR
      · exact (hK_alg u huK).isIntegral.tower_top
      · have huM : u ∈ M := IntermediateField.subset_adjoin k₀ _ (Set.mem_union_right _ huR)
        exact show IsIntegral M (algebraMap M Ω ⟨u, huM⟩) from isIntegral_algebraMap
    | algebraMap c =>
      have hcM : algebraMap k₀ Ω c ∈ M := M.algebraMap_mem c
      exact show IsIntegral M (algebraMap M Ω ⟨algebraMap k₀ Ω c, hcM⟩) from isIntegral_algebraMap
    | add u v _ _ hu hv => exact hu.add hv
    | mul u v _ _ hu hv => exact hu.mul hv
    | inv u _ hu => exact hu.inv
  exact hz_int.isAlgebraic

/-- Every maximal ideal of a finite product of commutative rings omits at least one factor
idempotent `Pi.single m 1`. -/
lemma maximalSpectrum_exists_single {S : Type*} [Fintype S] [DecidableEq S]
    (F : S → Type*) [∀ m, CommRing (F m)] (I : MaximalSpectrum (∀ m : S, F m)) :
    ∃ m : S, Pi.single m (1 : F m) ∉ I.asIdeal := by
  by_contra hnone
  have hmem : ∀ m : S, Pi.single m (1 : F m) ∈ I.asIdeal := fun m =>
    not_not.mp fun h => hnone ⟨m, h⟩
  have h1 : (1 : ∀ m : S, F m) ∈ I.asIdeal := by
    rw [show (1 : ∀ m : S, F m) = ∑ m : S, Pi.single m (1 : F m) by ext j; simp]
    exact I.asIdeal.sum_mem fun m _ => hmem m
  exact I.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- The maximal ideal of `∀ m : S, F m` obtained by pulling back the maximal ideal of the local
factor `F m`. -/
def maximalSpectrumPi_invFun {S : Type*} [Fintype S] [DecidableEq S]
    (F : S → Type*) [∀ m, CommRing (F m)] [∀ m, IsLocalRing (F m)] (m : S) :
    MaximalSpectrum (∀ m : S, F m) :=
  ⟨Ideal.comap (Pi.evalRingHom F m) (IsLocalRing.maximalIdeal (F m)), by
    have hsurj : Function.Surjective ((IsLocalRing.residue (F m)).comp (Pi.evalRingHom F m)) :=
      (IsLocalRing.residue_surjective (R := F m)).comp (Function.surjective_eval m)
    have hker : RingHom.ker ((IsLocalRing.residue (F m)).comp (Pi.evalRingHom F m)) =
        Ideal.comap (Pi.evalRingHom F m) (IsLocalRing.maximalIdeal (F m)) := by
      ext x
      simp [RingHom.mem_ker, IsLocalRing.residue_eq_zero_iff]
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective _ hsurj⟩

/-- Canonical bijection `MaximalSpectrum (∀ m : S, F m) ≃ S` for a finite product of local rings. -/
def maximalSpectrumPiEquiv {S : Type*} [Fintype S] [DecidableEq S]
    (F : S → Type*) [∀ m, CommRing (F m)] [∀ m, IsLocalRing (F m)] :
    MaximalSpectrum (∀ m : S, F m) ≃ S where
  toFun I := Classical.choose (maximalSpectrum_exists_single F I)
  invFun m := maximalSpectrumPi_invFun F m
  left_inv I := by
    classical
    let m := Classical.choose (maximalSpectrum_exists_single F I)
    have hm : Pi.single m (1 : F m) ∉ I.asIdeal :=
      Classical.choose_spec (maximalSpectrum_exists_single F I)
    apply MaximalSpectrum.ext
    refine (I.isMaximal.eq_of_le (by
      intro htop
      have h1 : (1 : ∀ j : S, F j) ∈ (maximalSpectrumPi_invFun F m).asIdeal := by
        rw [htop]; trivial
      exact (IsLocalRing.maximalIdeal.isMaximal (F m)).ne_top
        ((Ideal.eq_top_iff_one _).mpr h1)) ?_).symm
    intro x hx
    change x m ∈ IsLocalRing.maximalIdeal (F m)
    by_contra hnot
    obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hnot
    have hprod : Pi.single m (↑u⁻¹ : F m) * (x * Pi.single m (1 : F m)) =
        Pi.single m (1 : F m) := by
      ext j
      by_cases hj : j = m
      · subst hj; simp [← hu]
      · simp [hj]
    exact hm (hprod ▸ I.asIdeal.mul_mem_left _ (I.asIdeal.mul_mem_right _ hx))
  right_inv m := by
    classical
    by_contra hne
    have hspec : Pi.single (Classical.choose (maximalSpectrum_exists_single F
        (maximalSpectrumPi_invFun F m))) (1 : F _) ∉
        (maximalSpectrumPi_invFun F m).asIdeal :=
      Classical.choose_spec (maximalSpectrum_exists_single F (maximalSpectrumPi_invFun F m))
    have hzero : (Pi.single (Classical.choose (maximalSpectrum_exists_single F
        (maximalSpectrumPi_invFun F m))) (1 : F _) : ∀ j, F j) m = 0 :=
      Pi.single_eq_of_ne (Ne.symm hne) _
    change ¬ ((Pi.single (Classical.choose (maximalSpectrum_exists_single F
        (maximalSpectrumPi_invFun F m))) _ : ∀ j, F j) m ∈ IsLocalRing.maximalIdeal (F m)) at hspec
    rw [hzero] at hspec
    exact hspec (Ideal.zero_mem _)

private lemma pointsOfHom_comp_toProjectiveSpaceAtUniverse
    {X Y : Scheme.{u}} {r : ℕ} (L₀ : Y.Modules) [IsInvertibleModule Y L₀]
    (b : Fin (r + 1) → Γ(L₀, ⊤)) (hb_gen : GeneratesStalks b) (q : X ⟶ Y) :
    Stacks.ProjectiveSpaceModuli.pointsOfHom (q ≫ toProjectiveSpaceAtUniverse b hb_gen) =
      ⟦Stacks.ProjectiveSpaceModuli.pullbackTuple q (GeneratingTuple.mk' L₀ b hb_gen)⟧ := by
  rw [Stacks.ProjectiveSpaceModuli.pointsOfHom_comp,
    pointsOfHom_toProjectiveSpaceAtUniverse_aux b hb_gen,
    Stacks.ProjectiveSpaceModuli.pullbackPoints_mk]

private lemma eq_comp_toProjectiveSpaceAtUniverse_of_crossMultiplies
    {X Y : Scheme.{u}} {r : ℕ} (L₀ : Y.Modules) [IsInvertibleModule Y L₀]
    (b : Fin (r + 1) → Γ(L₀, ⊤)) (hb_gen : GeneratesStalks b)
    (p₁ p₂ : X ⟶ Y)
    (_hs1_gen : GeneratesStalks fun a => pullbackGlobalSections p₁ L₀ (b a))
    (_hs2_gen : GeneratesStalks fun a => pullbackGlobalSections p₂ L₀ (b a))
    (hcross : Stacks.ProjectiveSpaceModuli.CrossMultiplies
      (fun a => pullbackGlobalSections p₁ L₀ (b a))
      (fun a => pullbackGlobalSections p₂ L₀ (b a))) :
    p₁ ≫ toProjectiveSpaceAtUniverse b hb_gen =
      p₂ ≫ toProjectiveSpaceAtUniverse b hb_gen := by
  apply Stacks.ProjectiveSpaceModuli.pointsOfHom_injective
  rw [pointsOfHom_comp_toProjectiveSpaceAtUniverse L₀ b hb_gen p₁,
    pointsOfHom_comp_toProjectiveSpaceAtUniverse L₀ b hb_gen p₂]
  exact Quotient.sound (Stacks.ProjectiveSpaceModuli.isomorphic_of_crossMultiplies
    (t := Stacks.ProjectiveSpaceModuli.pullbackTuple p₁ (GeneratingTuple.mk' L₀ b hb_gen))
    (t' := Stacks.ProjectiveSpaceModuli.pullbackTuple p₂ (GeneratingTuple.mk' L₀ b hb_gen))
    hcross)

set_option backward.isDefEq.respectTransparency false in
/-- Two `k₀`-algebra homomorphisms from the affine chart `D_+(b_0)` of a closed curve embedding
agree once they agree on all section ratios `b_j / b_0`. -/
lemma spec_eq_of_eq_on_ratios {k₀ : Type u} [Field k₀]
    {r : ℕ} {C₀ : SmoothCurve k₀} {L₀ : C₀.toScheme.Modules} [IsInvertibleModule C₀.toScheme L₀]
    {b : Fin (r + 1) → Γ(L₀, ⊤)} (hb_gen : GeneratesStalks b)
    (hb_closed : IsClosedImmersion (toProjectiveSpaceOver b hb_gen C₀.str))
    (hU₀ : IsAffineOpen (nvOpen L₀ (b 0)))
    {R : Type u} [CommRing R]
    {f₁ f₂ : Γ(C₀.toScheme, nvOpen L₀ (b 0)) →+* R}
    (hf_base : ∀ c : k₀,
      f₁ ((C₀.str.appLE ⊤ (nvOpen L₀ (b 0)) le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c)) =
      f₂ ((C₀.str.appLE ⊤ (nvOpen L₀ (b 0)) le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c)))
    (h : ∀ a : Fin (r + 1), f₁ (div (b 0) le_rfl (resT (nvOpen L₀ (b 0)) (b a))) =
      f₂ (div (b 0) le_rfl (resT (nvOpen L₀ (b 0)) (b a)))) :
    f₁ = f₂ := by
  let U₀ := nvOpen L₀ (b 0)
  let A₀ := Γ(C₀.toScheme, U₀)
  let p₁ : Spec (.of R) ⟶ C₀.toScheme := Spec.map (CommRingCat.ofHom f₁) ≫ hU₀.fromSpec
  let p₂ : Spec (.of R) ⟶ C₀.toScheme := Spec.map (CommRingCat.ofHom f₂) ≫ hU₀.fromSpec
  have hp_pre : ∀ (f : A₀ →+* R), (Spec.map (CommRingCat.ofHom f) ≫ hU₀.fromSpec) ⁻¹ᵁ U₀ = ⊤ :=
    fun f => by
      ext w
      exact ⟨fun _ => trivial, fun _ => by
        change Spec.map (CommRingCat.ofHom f) w ∈ hU₀.fromSpec ⁻¹ᵁ U₀
        rw [hU₀.fromSpec_preimage_self]
        trivial⟩
  have hfs : hU₀.fromSpec.appLE U₀ ⊤ hU₀.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso A₀).inv := by
    change hU₀.fromSpec.app U₀ ≫ (Spec A₀).presheaf.map (homOfLE _).op =
      (Scheme.ΓSpecIso A₀).inv
    rw [hU₀.fromSpec_app_self, Category.assoc, ← CategoryTheory.Functor.map_comp,
      show (eqToHom hU₀.fromSpec_preimage_self).op ≫ (homOfLE _).op =
        (𝟙 (op (⊤ : (Spec A₀).Opens))) from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hp_app : ∀ (f : A₀ →+* R) (hp : (Spec.map (CommRingCat.ofHom f) ≫ hU₀.fromSpec) ⁻¹ᵁ U₀ = ⊤)
      (a : A₀), ((Spec.map (CommRingCat.ofHom f) ≫ hU₀.fromSpec).appLE U₀ ⊤ hp.ge) a =
      (Scheme.ΓSpecIso (.of R)).inv (f a) := fun f hp a => by
    have hcomp := Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom f)) hU₀.fromSpec
      U₀ ⊤ ⊤ hU₀.fromSpec_preimage_self.ge le_rfl
    rw [← hcomp]
    have hsp : (Spec.map (CommRingCat.ofHom f)).appLE ⊤ ⊤ le_rfl =
        (Spec.map (CommRingCat.ofHom f)).appTop := by
      change (Spec.map (CommRingCat.ofHom f)).app ⊤ ≫
        (Spec (.of R)).presheaf.map (homOfLE le_rfl).op =
        (Spec.map (CommRingCat.ofHom f)).app ⊤ ≫
          (Spec (.of R)).presheaf.map (eqToHom (Scheme.Hom.preimage_top _).symm).op
      exact congrArg ((Spec.map (CommRingCat.ofHom f)).app ⊤ ≫ ·)
        (congrArg (Spec (.of R)).presheaf.map (Subsingleton.elim _ _))
    rw [hfs, hsp]
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)
    have hval := congrArg (fun φ : A₀ ⟶ Γ(Spec (.of R), ⊤) => φ a) hnat
    change ((Scheme.ΓSpecIso A₀).inv ≫ (Spec.map (CommRingCat.ofHom f)).appTop).hom a = _
    exact hval.symm
  have hU₀_over : hU₀.fromSpec ≫ C₀.str =
      Spec.map (CommRingCat.ofHom
        ((C₀.str.appLE ⊤ U₀ le_top).hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom)) := by
    have hnat : (Spec A₀).isoSpec.hom ≫ Spec.map ((hU₀.fromSpec ≫ C₀.str).appTop) =
        (hU₀.fromSpec ≫ C₀.str) ≫ (Spec (.of k₀)).isoSpec.hom :=
      ΓSpec.adjunction.unit_naturality (hU₀.fromSpec ≫ C₀.str)
    have hinv : (hU₀.fromSpec ≫ C₀.str) =
        (Spec A₀).isoSpec.hom ≫ Spec.map ((hU₀.fromSpec ≫ C₀.str).appTop) ≫
          (Spec (.of k₀)).isoSpec.inv := by
      rw [← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hcomp := hU₀.fromSpec.appLE_comp_appLE C₀.str ⊤ U₀ ⊤ le_top
      hU₀.fromSpec_preimage_self.ge
    have htop_eq : (hU₀.fromSpec ≫ C₀.str).appLE ⊤ ⊤ le_rfl =
        (hU₀.fromSpec ≫ C₀.str).appTop := by
      change (hU₀.fromSpec ≫ C₀.str).app ⊤ ≫ (Spec A₀).presheaf.map (homOfLE le_rfl).op =
        (hU₀.fromSpec ≫ C₀.str).app ⊤ ≫
          (Spec A₀).presheaf.map (eqToHom (Scheme.Hom.preimage_top _).symm).op
      exact congrArg ((hU₀.fromSpec ≫ C₀.str).app ⊤ ≫ ·)
        (congrArg (Spec A₀).presheaf.map (Subsingleton.elim _ _))
    rw [hfs, htop_eq] at hcomp
    rw [hinv, Scheme.isoSpec_Spec_hom, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    rw [Category.assoc, ← hcomp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have hp_over : p₁ ≫ C₀.str = p₂ ≫ C₀.str := by
    dsimp [p₁, p₂]
    rw [Category.assoc, Category.assoc, hU₀_over, ← Spec.map_comp, ← Spec.map_comp]
    exact Spec.map_inj.mpr (CommRingCat.hom_ext (RingHom.ext fun c => hf_base c))
  let s₁ := fun a => pullbackGlobalSections p₁ L₀ (b a)
  let s₂ := fun a => pullbackGlobalSections p₂ L₀ (b a)
  have hp1_nv : ∀ a : Fin (r + 1), s₁ a =
      (p₁.appLE U₀ ⊤ (hp_pre f₁).ge (div (b 0) le_rfl (resT U₀ (b a)))) • s₁ 0 := fun a =>
    (pullbackGlobalSections_div_smul p₁ L₀ le_rfl (hp_pre f₁)).symm
  have hp2_nv : ∀ a : Fin (r + 1), s₂ a =
      (p₂.appLE U₀ ⊤ (hp_pre f₂).ge (div (b 0) le_rfl (resT U₀ (b a)))) • s₂ 0 := fun a =>
    (pullbackGlobalSections_div_smul p₂ L₀ le_rfl (hp_pre f₂)).symm
  have hs1_gen : GeneratesStalks s₁ :=
    AlgebraicGeometry.generatesStalks_pullbackGlobalSections' p₁ L₀ b hb_gen
  have hs2_gen : GeneratesStalks s₂ :=
    AlgebraicGeometry.generatesStalks_pullbackGlobalSections' p₂ L₀ b hb_gen
  have hcross : Stacks.ProjectiveSpaceModuli.CrossMultiplies s₁ s₂ := by
    refine Stacks.ProjectiveSpaceModuli.crossMultiplies_of_tensorSection fun i j => ?_
    rw [hp1_nv i, hp2_nv j, hp1_nv j, hp2_nv i]
    have hti : (p₁.appLE U₀ ⊤ (hp_pre f₁).ge) (div (b 0) le_rfl (resT U₀ (b i))) =
        (p₂.appLE U₀ ⊤ (hp_pre f₂).ge) (div (b 0) le_rfl (resT U₀ (b i))) := by
      rw [hp_app f₁ (hp_pre f₁), hp_app f₂ (hp_pre f₂), h i]
    have htj : (p₁.appLE U₀ ⊤ (hp_pre f₁).ge) (div (b 0) le_rfl (resT U₀ (b j))) =
        (p₂.appLE U₀ ⊤ (hp_pre f₂).ge) (div (b 0) le_rfl (resT U₀ (b j))) := by
      rw [hp_app f₁ (hp_pre f₁), hp_app f₂ (hp_pre f₂), h j]
    rw [Stacks.SectionTensorFormula.tensorSection_smul_left,
      Stacks.SectionTensorFormula.tensorSection_smul_right,
      Stacks.SectionTensorFormula.tensorSection_smul_left,
      Stacks.SectionTensorFormula.tensorSection_smul_right,
      smul_smul, smul_smul, hti, htj, mul_comm]
  have hpi_at : p₁ ≫ toProjectiveSpaceAtUniverse b hb_gen =
      p₂ ≫ toProjectiveSpaceAtUniverse b hb_gen :=
    eq_comp_toProjectiveSpaceAtUniverse_of_crossMultiplies L₀ b hb_gen p₁ p₂ hs1_gen hs2_gen hcross
  have hpi : p₁ ≫ toProjectiveSpaceOver b hb_gen C₀.str =
      p₂ ≫ toProjectiveSpaceOver b hb_gen C₀.str := by
    apply pullback.hom_ext
    · rw [Category.assoc, toProjectiveSpaceOver_fst]
      conv_rhs => rw [Category.assoc, toProjectiveSpaceOver_fst]
      exact hp_over
    · rw [Category.assoc, toProjectiveSpaceOver_snd]
      conv_rhs => rw [Category.assoc, toProjectiveSpaceOver_snd]
      exact hpi_at
  have _ : Mono (toProjectiveSpaceOver b hb_gen C₀.str) :=
    ((IsClosedImmersion.iff_isFinite_and_mono _).mp hb_closed).2
  have hp_eq : p₁ = p₂ := (cancel_mono (toProjectiveSpaceOver b hb_gen C₀.str)).mp hpi
  have hspec_eq : Spec.map (CommRingCat.ofHom f₁) = Spec.map (CommRingCat.ofHom f₂) :=
    (cancel_mono hU₀.fromSpec).mp hp_eq
  rw [Spec.map_inj] at hspec_eq
  exact congrArg CommRingCat.Hom.hom hspec_eq

/-- Nullstellensatz for `Ω ⊗[k₀] A₀` (`Ω` algebraically closed, `A₀` finite type over `k₀`):
every maximal ideal `m` is the kernel of a surjective `Ω`-algebra homomorphism onto `Ω`. -/
lemma quotientMaximalEquivField_tensor {k₀ Ω A₀ : Type u} [Field k₀] [Field Ω]
    [IsAlgClosed Ω] [CommRing A₀] [Algebra k₀ Ω] [Algebra k₀ A₀]
    (hft : Algebra.FiniteType k₀ A₀) (m : Ideal (Ω ⊗[k₀] A₀)) [hm : m.IsMaximal] :
    ∃ q : (Ω ⊗[k₀] A₀) →ₐ[Ω] Ω,
      RingHom.ker q.toRingHom = m ∧ Function.Surjective q := by
  classical
  let B := Ω ⊗[k₀] A₀
  have hft_B : Algebra.FiniteType Ω B := by
    obtain ⟨S, hS⟩ := hft.out
    have hmem_B : ∀ y : B, y ∈ Algebra.adjoin Ω
        (S.image (fun a : A₀ => (1 : Ω) ⊗ₜ[k₀] a) : Set B) := fun y => by
      induction y using TensorProduct.inductionOn with
      | tmul ω a =>
        have ha : a ∈ Algebra.adjoin k₀ (S : Set A₀) := by rw [hS]; trivial
        have h1a : (1 : Ω) ⊗ₜ[k₀] a ∈ Algebra.adjoin Ω
            (S.image (fun a : A₀ => (1 : Ω) ⊗ₜ[k₀] a) : Set B) := by
          induction ha using Algebra.adjoin_induction with
          | mem y hy =>
            exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
          | algebraMap c =>
            rw [show (1 : Ω) ⊗ₜ[k₀] algebraMap k₀ A₀ c =
                algebraMap Ω B (algebraMap k₀ Ω c) from by
              rw [Algebra.algebraMap_eq_smul_one c, ← TensorProduct.smul_tmul,
                ← Algebra.algebraMap_eq_smul_one c, Algebra.TensorProduct.algebraMap_apply,
                Algebra.algebraMap_eq_smul_one (algebraMap k₀ Ω c), smul_eq_mul, mul_one]]
            exact Subalgebra.algebraMap_mem _ _
          | add u v _ _ hu hv =>
            rw [TensorProduct.tmul_add]; exact add_mem hu hv
          | mul u v _ _ hu hv =>
            rw [show (1 : Ω) ⊗ₜ[k₀] (u * v) = ((1 : Ω) ⊗ₜ[k₀] u) * ((1 : Ω) ⊗ₜ[k₀] v) by
              simp [Algebra.TensorProduct.tmul_mul_tmul]]
            exact mul_mem hu hv
        rw [show ω ⊗ₜ[k₀] a = ω • ((1 : Ω) ⊗ₜ[k₀] a) by simp [TensorProduct.smul_tmul']]
        exact Subalgebra.smul_mem _ h1a ω
      | add x y hx hy => exact add_mem hx hy
    exact ⟨⟨S.image (fun a : A₀ => (1 : Ω) ⊗ₜ[k₀] a), eq_top_iff.mpr fun y _ => hmem_B y⟩⟩
  let Q := B ⧸ m
  let _ : Algebra Ω Q := Ideal.Quotient.algebra Ω
  let _ : Field Q := Ideal.Quotient.field m
  have _ : Algebra.FiniteType Ω Q :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective Ω m)
  have _ : Module.Finite Ω Q := finite_of_finite_type_of_isJacobsonRing Ω Q
  have _ : Algebra.IsIntegral Ω Q := Algebra.IsIntegral.of_finite Ω Q
  let e : Ω ≃ₐ[Ω] Q :=
    AlgEquiv.ofBijective (Algebra.ofId Ω Q)
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Ω) (K := Q))
  let q : B →ₐ[Ω] Ω := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ Ω m)
  refine ⟨q, ?_, e.symm.surjective.comp Ideal.Quotient.mk_surjective⟩
  ext x
  change q x = 0 ↔ x ∈ m
  rw [show q x = e.symm (Ideal.Quotient.mk m x) from rfl, EmbeddingLike.map_eq_zero_iff,
    Ideal.Quotient.eq_zero_iff_mem]

/-- Every element in the image of a `k₀`-embedding `ι : F₀ →ₐ[k₀] Ω` of a curve function field
`F₀` algebraic over `k₀(t₀)` is algebraic over `k₀(ι t₀)`. -/
lemma isAlgebraic_range_of_curve_embedding {k₀ F₀ Ω : Type u} [Field k₀] [Field F₀]
    [Field Ω] [Algebra k₀ F₀] [Algebra k₀ Ω] {t₀ : F₀}
    (ht_alg : Algebra.IsAlgebraic (IntermediateField.adjoin k₀ {t₀}) F₀)
    (ι : F₀ →ₐ[k₀] Ω) :
    ∀ u ∈ ι.fieldRange, IsAlgebraic (IntermediateField.adjoin k₀ {ι t₀}) u := by
  rintro u ⟨w, rfl⟩
  let K_F := IntermediateField.adjoin k₀ {t₀}
  let K_Ω := IntermediateField.adjoin k₀ {ι t₀}
  have him_mem : ∀ z ∈ K_F, ι z ∈ K_Ω := fun z hz => by
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact IntermediateField.mem_adjoin_simple_self k₀ (ι t₀)
    | algebraMap c =>
      rw [AlgHom.commutes]
      exact K_Ω.algebraMap_mem c
    | add u₁ u₂ _ _ hu₁ hu₂ => rw [map_add]; exact K_Ω.add_mem hu₁ hu₂
    | mul u₁ u₂ _ _ hu₁ hu₂ => rw [map_mul]; exact K_Ω.mul_mem hu₁ hu₂
    | inv u₁ _ hu₁ => rw [map_inv₀]; exact K_Ω.inv_mem hu₁
  let ι_K : K_F →+* K_Ω :=
    { toFun := fun z => ⟨ι z.1, him_mem z.1 z.2⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun a b => Subtype.ext (map_mul ι a.1 b.1)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun a b => Subtype.ext (map_add ι a.1 b.1) }
  have hι_K_inj : Function.Injective ι_K := fun a b hab =>
    Subtype.ext (ι.injective (congrArg Subtype.val hab))
  obtain ⟨P, hP_ne, hPw⟩ := ht_alg.1 w
  refine ⟨P.map ι_K, ?_, ?_⟩
  · intro h0
    apply hP_ne
    apply Polynomial.ext
    intro i
    apply hι_K_inj
    have := congrArg (fun f : Polynomial K_Ω => f.coeff i) h0
    simpa [Polynomial.coeff_map] using this
  · have hcomp : (algebraMap K_Ω Ω).comp ι_K = ι.toRingHom.comp (algebraMap K_F F₀) :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂,
      show P.eval₂ (algebraMap K_F F₀) w = 0 from hPw, map_zero]

end LefschetzDerivations

end SimplyBranched
