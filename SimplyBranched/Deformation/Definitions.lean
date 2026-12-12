/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import StacksFrontier.AlgebraicGeometry.Conormal.SquareFlatIso
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FirstOrderThickeningConormalConverse
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FirstOrderThickeningConormalMap
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Relative
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
public import StacksFrontier.AlgebraicGeometry.Thickenings.BaseChange
public import StacksFrontier.AlgebraicGeometry.Thickenings.FirstOrderConormalInclusion
public import StacksFrontier.AlgebraicGeometry.Thickenings.SquareZeroExtension.OfFirstOrderThickening
public import StacksFrontier.AlgebraicGeometry.Thickenings.SquareZeroExtension.Realization
public import StacksFrontier.Cotangent.SheavesOfRings.RingedSpaceExt
public import StacksFrontier.Deformation.RingedSpaceThickening.CotangentDeformationClassesTorsor
public import StacksFrontier.Deformation.RingedSpaceThickening.CotangentObstruction
public import StacksFrontier.Deformation.RingedSpaceThickening.CotangentObstructionCriterion
public import StacksFrontier.Deformation.RingedSpaceThickening.DeformationDiagram
public import StacksFrontier.Deformation.RingedSpaceThickening.FirstOrderIdealMapIso
public import StacksFrontier.Deformation.RingedSpaceThickening.SolutionAlgebraExtensionBridge
public import StacksFrontier.Deformation.RingedSpaceThickening.SolutionClasses

/-!
# Infinitesimal deformation definitions and Proposition 2.2

This file contains Sections 1–3 of the deformation theory of curve covers:
* **Section 1**: `SmallExtension`, `TruncPoly`, Artinian point uniqueness.
* **Section 2 (Definition 2.1)**: `constCurve`, `DeformationOver`, `LiftOfDeformation`.
* **Section 3 (Proposition 2.2)**: `prop_2_2_obstruction`, `prop_2_2_obstruction_eq_zero_iff`,
  `prop_2_2_classesEquivSolutionClasses`, and `prop_2_2_torsor` (Illusie III.2.1.2.3 & III.2.1.3.3).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

/-! ### Section 1: Small Artinian extensions and truncated polynomial algebras -/

/-- A small extension of local Artinian `k`-algebras with residue field `k`: a surjection
`proj : A' →ₐ[k] A` whose kernel `I` is annihilated by the maximal ideal `ker aug'` of `A'`
(in particular `I ^ 2 = ⊥`). -/
structure SmallExtension (k A' A : Type u) [Field k] [CommRing A'] [CommRing A]
    [Algebra k A'] [Algebra k A] [IsLocalRing A'] [IsLocalRing A]
    [IsArtinianRing A'] [IsArtinianRing A] where
  /-- Residue map `A' →ₐ[k] k`. -/
  aug' : A' →ₐ[k] k
  /-- Residue map `A →ₐ[k] k`. -/
  aug : A →ₐ[k] k
  /-- Quotient projection `A' →ₐ[k] A`. -/
  proj : A' →ₐ[k] A
  /-- Surjectivity of `proj`. -/
  proj_surj : Function.Surjective proj
  /-- Compatibility with residue maps to `k`. -/
  comp_aug : aug.comp proj = aug'
  /-- Smallness condition: `𝔪_{A'} · ker(proj) = 0`. -/
  small : ∀ x ∈ RingHom.ker aug'.toRingHom, ∀ y ∈ RingHom.ker proj.toRingHom, x * y = 0

namespace SmallExtension

variable {k A' A : Type u} [Field k] [CommRing A'] [CommRing A]
  [Algebra k A'] [Algebra k A] [IsLocalRing A'] [IsLocalRing A]
  [IsArtinianRing A'] [IsArtinianRing A]

/-- The kernel of `E.proj` is contained in the maximal ideal `RingHom.ker E.aug'.toRingHom`. -/
theorem ker_proj_le_ker_aug' (E : SmallExtension k A' A) :
    RingHom.ker E.proj.toRingHom ≤ RingHom.ker E.aug'.toRingHom := by
  intro y hy
  rw [RingHom.mem_ker, ← E.comp_aug]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply]
  rw [show (E.proj y) = 0 from RingHom.mem_ker.mp hy, map_zero]

/-- In a small extension `E`, the kernel of `E.proj` has square zero. -/
theorem ker_sq_eq_bot (E : SmallExtension k A' A) :
    (RingHom.ker E.proj.toRingHom) ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  exact E.small x (E.ker_proj_le_ker_aug' hx) y hy

/-- The kernel of `E.aug'` equals the unique maximal ideal of `A'`. -/
theorem ker_aug'_eq_maximalIdeal (E : SmallExtension k A' A) :
    RingHom.ker E.aug'.toRingHom = IsLocalRing.maximalIdeal A' := by
  have hsurj : Function.Surjective E.aug'.toRingHom := fun c =>
    ⟨algebraMap k A' c, E.aug'.commutes c⟩
  have hmax : (RingHom.ker E.aug'.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective E.aug'.toRingHom hsurj
  exact IsLocalRing.eq_maximalIdeal hmax

/-- The kernel of `E.proj` as a finite-dimensional `k`-vector space. -/
def kernel (E : SmallExtension k A' A) : Type u :=
  ↥(RingHom.ker E.proj.toRingHom)

instance (E : SmallExtension k A' A) : AddCommGroup E.kernel :=
  inferInstanceAs (AddCommGroup ↥(RingHom.ker E.proj.toRingHom))

instance (E : SmallExtension k A' A) : Module A' E.kernel :=
  inferInstanceAs (Module A' ↥(RingHom.ker E.proj.toRingHom))

instance (E : SmallExtension k A' A) : Module k E.kernel :=
  Module.compHom E.kernel (algebraMap k A')

/-- The spectrum morphism induced by a small extension is a first-order thickening of schemes. -/
theorem isFirstOrderThickening_specProj (E : SmallExtension k A' A) :
    Stacks.Thickenings.IsFirstOrderThickening
      (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) := by
  have hsurj : Function.Surjective (CommRingCat.ofHom E.proj.toRingHom).hom := E.proj_surj
  have hci : IsClosedImmersion (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom E.proj.toRingHom) hsurj
  refine ⟨hci, ?_⟩
  let φ : CommRingCat.of A' ⟶ CommRingCat.of A := CommRingCat.ofHom E.proj.toRingHom
  have hkerApp : RingHom.ker (Spec.map φ).appTop.hom =
      (RingHom.ker φ.hom).comap (Scheme.ΓSpecIso (CommRingCat.of A')).hom.hom := by
    ext x
    simp only [RingHom.mem_ker, Ideal.mem_comap]
    have hn := congrArg (fun g : CommRingCat.Hom _ _ => g.hom x)
      (Scheme.ΓSpecIso_naturality φ)
    change (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom ((Spec.map φ).appTop.hom x) =
        φ.hom ((Scheme.ΓSpecIso (CommRingCat.of A')).hom.hom x) at hn
    constructor
    · intro hx
      change φ.hom ((Scheme.ΓSpecIso (CommRingCat.of A')).hom.hom x) = 0
      rw [← hn, hx, map_zero]
    · intro hx
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).hom).1
      rwa [map_zero, hn]
  have htop : RingHom.ker (Spec.map φ).appTop.hom ^ 2 = ⊥ := by
    rw [hkerApp, eq_bot_iff, pow_two]
    refine Submodule.mul_le.mpr fun a ha b hb => ?_
    rw [Ideal.mem_bot]
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A')).hom).1
    rw [map_mul, map_zero]
    rw [Ideal.mem_comap] at ha hb
    have hsq := Ideal.mul_mem_mul ha hb
    rw [← pow_two, show RingHom.ker φ.hom = RingHom.ker E.proj.toRingHom from rfl,
      E.ker_sq_eq_bot, Ideal.mem_bot] at hsq
    exact hsq
  apply (Scheme.IdealSheafData.equivOfIsAffine (X := Spec (CommRingCat.of A'))).injective
  simp only [map_pow, Scheme.ker_of_isAffine]
  rw [← Scheme.IdealSheafData.equivOfIsAffine_symm_apply]
  exact (congrArg (· ^ 2) (EquivLike.right_inv
    (Scheme.IdealSheafData.equivOfIsAffine (X := Spec (CommRingCat.of A'))) _)).trans htop

end SmallExtension

/-- Any local Artinian `k`-algebra `(A, aug)` whose augmentation ideal is nonzero admits a
factorization through a nontrivial small extension `A ↠ A ⧸ I`. -/
theorem exists_smallExtension_step {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    [IsLocalRing A] [IsArtinianRing A] (aug : A →ₐ[k] k)
    (hne : RingHom.ker aug.toRingHom ≠ ⊥) :
    ∃ (I : Ideal A), I ≠ ⊥ ∧ I ≤ RingHom.ker aug.toRingHom ∧
      (∀ x ∈ RingHom.ker aug.toRingHom, ∀ y ∈ I, x * y = 0) := by
  let S : Set (Ideal A) := { J : Ideal A | J ≠ ⊥ ∧ J ≤ RingHom.ker aug.toRingHom }
  have hS : S.Nonempty := ⟨RingHom.ker aug.toRingHom, hne, le_rfl⟩
  obtain ⟨I, ⟨hI_ne, hI_le⟩, hmin⟩ :=
    IsArtinian.set_has_minimal (R := A) (M := A) S hS
  have hmax : RingHom.ker aug.toRingHom = IsLocalRing.maximalIdeal A := by
    have hsurj : Function.Surjective aug.toRingHom := fun c => ⟨algebraMap k A c, aug.commutes c⟩
    exact IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hsurj)
  have hnil : ∃ N : ℕ, (IsLocalRing.maximalIdeal A) ^ N = ⊥ :=
    (@IsArtinianRing.isNilpotent_jacobson_bot A _ _).imp fun N hN => by
      rwa [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hN
  obtain ⟨N, hN⟩ := hnil
  have hmul : RingHom.ker aug.toRingHom * I = ⊥ := by
    by_contra hmul_ne
    have hmul_le : RingHom.ker aug.toRingHom * I ≤ RingHom.ker aug.toRingHom :=
      Ideal.mul_le_left
    have hmul_mem : RingHom.ker aug.toRingHom * I ∈ S := ⟨hmul_ne, hmul_le⟩
    have hle_I : RingHom.ker aug.toRingHom * I ≤ I := Ideal.mul_le_right
    have heq : RingHom.ker aug.toRingHom * I = I := by
      by_contra hne_I
      exact hmin _ hmul_mem (lt_of_le_of_ne hle_I hne_I)
    have hpow : ∀ n : ℕ, (RingHom.ker aug.toRingHom) ^ n * I = I := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_assoc, heq, ih]
    have hbot := hpow N
    rw [hmax, hN, Ideal.bot_mul] at hbot
    exact hI_ne hbot.symm
  refine ⟨I, hI_ne, hI_le, fun x hx y hy => ?_⟩
  rw [← Ideal.mem_bot, ← hmul]
  exact Ideal.mul_mem_mul hx hy

/-- The truncated polynomial algebra `k[t]/(t^{n+1})`. -/
abbrev TruncPoly (k : Type u) [Field k] (n : ℕ) : Type u :=
  Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)}

namespace TruncPoly

variable {k : Type u} [Field k]

/-- The residue `k`-algebra map `k[t]/(t^{n+1}) →ₐ[k] k` given by `t ↦ 0`. -/
def aug (n : ℕ) : TruncPoly k n →ₐ[k] k :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)}) (Polynomial.aeval (0 : k))
    (fun f hf => by
      rw [Ideal.mem_span_singleton] at hf
      obtain ⟨q, rfl⟩ := hf
      simp [map_mul, map_pow])

theorem aug_surjective (n : ℕ) : Function.Surjective (aug (k := k) n) :=
  fun c => ⟨algebraMap k (TruncPoly k n) c, (aug (k := k) n).commutes c⟩

/-- Every element outside `ker (aug n)` is a unit in `k[t]/(t^{n+1})`. -/
theorem isUnit_of_aug_ne_zero (n : ℕ) (x : TruncPoly k n) (hx : aug n x ≠ 0) :
    IsUnit x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  let a : k := f.eval 0
  have ha : a ≠ 0 := by simpa [aug, a] using hx
  let q := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)})
  have hu : f.eval 0 = a := rfl
  have hX : q Polynomial.X ^ (n + 1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hmem : q Polynomial.X ∣ q (Polynomial.C a⁻¹ * f - 1) := by
    have hdiv : Polynomial.X ∣ Polynomial.C a⁻¹ * f - 1 :=
      Polynomial.X_dvd_iff.mpr (by simp [Polynomial.coeff_zero_eq_eval_zero, ha, hu])
    obtain ⟨g, hg⟩ := hdiv
    exact ⟨q g, by rw [← map_mul, ← hg]⟩
  obtain ⟨z, hz⟩ := hmem
  have hnil : IsNilpotent (q (Polynomial.C a⁻¹ * f - 1)) := by
    rw [hz]
    refine ⟨n + 1, ?_⟩
    rw [mul_pow, hX, zero_mul]
  have h1u : IsUnit (1 + q (Polynomial.C a⁻¹ * f - 1)) := hnil.isUnit_one_add
  have hmul : q (Polynomial.C a⁻¹) * q f = 1 + q (Polynomial.C a⁻¹ * f - 1) := by
    rw [← map_mul, map_sub, map_one, add_sub_cancel]
  rw [← hmul] at h1u
  exact isUnit_of_mul_isUnit_right h1u

instance instNontrivial (n : ℕ) : Nontrivial (TruncPoly k n) :=
  (aug (k := k) n).toRingHom.domain_nontrivial

instance instIsLocalRing (n : ℕ) : IsLocalRing (TruncPoly k n) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self ?_
  intro x
  by_cases hx : aug n x = 0
  · right
    refine isUnit_of_aug_ne_zero n (1 - x) ?_
    rw [map_sub, map_one, hx, sub_zero]
    exact one_ne_zero
  · left
    exact isUnit_of_aug_ne_zero n x hx

instance instFiniteDimensional (n : ℕ) : FiniteDimensional k (TruncPoly k n) := by
  let φ : ↥(Polynomial.degreeLT k (n + 1)) →ₗ[k] TruncPoly k n :=
    (Ideal.Quotient.mkₐ k (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)})).toLinearMap.comp
      (Polynomial.degreeLT k (n + 1)).subtype
  refine Module.Finite.of_surjective φ ?_
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hmon : (Polynomial.X ^ (n + 1) : Polynomial k).Monic := Polynomial.monic_X_pow (n + 1)
  refine ⟨⟨f %ₘ Polynomial.X ^ (n + 1), Polynomial.mem_degreeLT.mpr ?_⟩, ?_⟩
  · by_cases h0 : f %ₘ Polynomial.X ^ (n + 1) = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0]
      exact_mod_cast (Polynomial.natDegree_modByMonic_lt f hmon
        (fun h => by have hd := congrArg Polynomial.natDegree h; simp at hd)).trans_eq (by simp)
  · dsimp [φ]
    rw [Ideal.Quotient.eq]
    nth_rw 2 [← Polynomial.modByMonic_add_div f (Polynomial.X ^ (n + 1))]
    rw [show f %ₘ Polynomial.X ^ (n + 1) -
        (f %ₘ Polynomial.X ^ (n + 1) + Polynomial.X ^ (n + 1) * (f /ₘ Polynomial.X ^ (n + 1))) =
        -(Polynomial.X ^ (n + 1) * (f /ₘ Polynomial.X ^ (n + 1))) by ring]
    exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))

instance instIsArtinianRing (n : ℕ) : IsArtinianRing (TruncPoly k n) :=
  isArtinian_of_tower k inferInstance

/-- The canonical projection `k[t]/(t^{m+1}) →ₐ[k] k[t]/(t^{n+1})` for `n ≤ m`. -/
def proj {m n : ℕ} (h : n ≤ m) : TruncPoly k m →ₐ[k] TruncPoly k n :=
  Ideal.Quotient.factorₐ k (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow (Polynomial.X : Polynomial k) (Nat.add_le_add_right h 1))

theorem proj_surjective {m n : ℕ} (h : n ≤ m) : Function.Surjective (proj (k := k) h) :=
  Ideal.Quotient.factor_surjective (S := Ideal.span {(Polynomial.X : Polynomial k) ^ (m + 1)})
    (T := Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)}) (by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact pow_dvd_pow (Polynomial.X : Polynomial k) (Nat.add_le_add_right h 1))

theorem comp_aug {m n : ℕ} (h : n ≤ m) : (aug (k := k) n).comp (proj (k := k) h) = aug (k := k) m := by
  ext f
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  simp [aug, proj]

/-- The small extension `k[t]/(t^{n+2}) ↠ k[t]/(t^{n+1})`. -/
def smallExtension (n : ℕ) : SmallExtension k (TruncPoly k (n + 1)) (TruncPoly k n) where
  aug' := aug (n + 1)
  aug := aug n
  proj := proj (Nat.le_succ n)
  proj_surj := proj_surjective (Nat.le_succ n)
  comp_aug := comp_aug (Nat.le_succ n)
  small := fun x hx y hy => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hf0 : f.eval 0 = 0 := by simpa [aug] using RingHom.mem_ker.mp hx
    have hdvd_f : Polynomial.X ∣ f :=
      Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hf0)
    have hy' : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)}) g = 0 := by
      rw [RingHom.mem_ker] at hy
      exact hy
    have hdvd_g : Polynomial.X ^ (n + 1) ∣ g :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy')
    let qm := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1 + 1)})
    change qm f * qm g = 0
    rw [← map_mul]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ?_)
    have hpow : (Polynomial.X : Polynomial k) ^ (n + 1 + 1) =
        (Polynomial.X : Polynomial k) * (Polynomial.X : Polynomial k) ^ (n + 1) := by ring
    rw [hpow]
    exact mul_dvd_mul hdvd_f hdvd_g

end TruncPoly

/-- Over a local Artinian `k`-algebra `(A, aug)` with residue field `k`, every morphism from
`Spec K` over `Spec k` factors through `Spec.map aug : Spec k ⟶ Spec A`. -/
theorem specMap_eq_of_isLocalArtinian {k K A : Type u} [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] [IsLocalRing A] [IsArtinianRing A] (aug : A →ₐ[k] k)
    (y : Spec (.of K) ⟶ Spec (.of A))
    (hy : y ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    y = Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫
      Spec.map (CommRingCat.ofHom aug.toRingHom) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective y
  rw [← hφ] at hy ⊢
  simp only [← Spec.map_comp, Spec.map_inj] at hy ⊢
  have hmax : RingHom.ker aug.toRingHom = IsLocalRing.maximalIdeal A := by
    have hsurj : Function.Surjective aug.toRingHom := fun c => ⟨algebraMap k A c, aug.commutes c⟩
    exact IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hsurj)
  have hnil : ∃ N : ℕ, (IsLocalRing.maximalIdeal A) ^ N = ⊥ :=
    (@IsArtinianRing.isNilpotent_jacobson_bot A _ _).imp fun N hN => by
      rwa [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hN
  obtain ⟨N, hN⟩ := hnil
  ext a
  have ha_mem : a - algebraMap k A (aug a) ∈ RingHom.ker aug.toRingHom := by
    rw [RingHom.mem_ker, map_sub]
    change aug a - aug (algebraMap k A (aug a)) = 0
    rw [aug.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  rw [hmax] at ha_mem
  have hpow0 : (a - algebraMap k A (aug a)) ^ N = 0 := by
    rw [← Ideal.mem_bot, ← hN]
    exact Ideal.pow_mem_pow ha_mem N
  have hφ_pow : (φ.hom (a - algebraMap k A (aug a))) ^ N = 0 := by
    rw [← map_pow, hpow0, map_zero]
  have hsub0 : φ.hom a - φ.hom (algebraMap k A (aug a)) = 0 := by
    rw [← map_sub]
    exact eq_zero_of_pow_eq_zero hφ_pow
  have halg : φ.hom (algebraMap k A (aug a)) = algebraMap k K (aug a) := by
    have hcongr := congrArg (fun m : CommRingCat.of k ⟶ CommRingCat.of K => m.hom (aug a)) hy
    simpa using hcongr
  exact (sub_eq_zero.mp hsub0).trans halg

/-! ### Section 2: Deformations of a curve cover (Definition 2.1) -/

/-- The canonical morphism `Spec A ⟶ Spec k` from a `k`-algebra `A`. -/
abbrev baseSpecMap (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    Spec (.of A) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

/-- The constant relative smooth curve `D ×_k Spec A` over `Spec A`. -/
def constCurve {k : Type u} [Field k] (D : SmoothCurve k) (A : Type u)
    [CommRing A] [Algebra k A] : RelativeSmoothCurve (Spec (.of A)) :=
  D.toRelativeSmoothCurve.baseChange (baseSpecMap k A)

/-- The base point `Spec k ⟶ Spec A` attached to an augmentation `aug : A →ₐ[k] k`. -/
def reductionPoint {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) : Spec (.of k) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom aug.toRingHom)

/-- Composing `reductionPoint aug` with `Spec.map (algebraMap k A)` is `𝟙 (Spec (.of k))`. -/
theorem reductionPoint_comp_algebraMap {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) :
    reductionPoint aug ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = 𝟙 (Spec (.of k)) := by
  rw [reductionPoint, ← Spec.map_comp]
  convert Spec.map_id (CommRingCat.of k)
  ext x
  exact aug.commutes x

/-- Compatibility of `pullback.map` with the second projection `pullback.snd`. -/
theorem pullback_map_snd {W X Y Z S T : Scheme.{u}}
    {f : X ⟶ Z} {g : Y ⟶ Z} {f' : W ⟶ T} {g' : S ⟶ T}
    {i₁ : X ⟶ W} {i₂ : Y ⟶ S} {i₃ : Z ⟶ T}
    {eq₁ : f ≫ i₃ = i₁ ≫ f'} {eq₂ : g ≫ i₃ = i₂ ≫ g'} :
    pullback.map f g f' g' i₁ i₂ i₃ eq₁ eq₂ ≫ pullback.snd f' g' =
      pullback.snd f g ≫ i₂ := by
  dsimp only [pullback.map]
  exact pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The canonical isomorphism `(D ×_k Spec A) ×_{Spec A} Spec k ≅ D` over `Spec k`. -/
def constCurveFibreIso {k : Type u} [Field k] (D : SmoothCurve k) {A : Type u}
    [CommRing A] [Algebra k A] (aug : A →ₐ[k] k) :
    ((constCurve D A).fibre (reductionPoint aug)).toScheme ≅ D.toScheme where
  hom := pullback.snd (reductionPoint aug) (constCurve D A).str ≫
    pullback.snd (baseSpecMap k A) D.toRelativeSmoothCurve.str
  inv := pullback.lift D.toRelativeSmoothCurve.str
    (pullback.lift (D.toRelativeSmoothCurve.str ≫ reductionPoint aug) (𝟙 D.toScheme) (by
      rw [Category.assoc, reductionPoint_comp_algebraMap, Category.comp_id, Category.id_comp]))
    (by
      change D.toRelativeSmoothCurve.str ≫ reductionPoint aug =
        pullback.lift (D.toRelativeSmoothCurve.str ≫ reductionPoint aug) (𝟙 D.toScheme) _ ≫
          pullback.fst (baseSpecMap k A) D.toRelativeSmoothCurve.str
      rw [pullback.lift_fst])
  hom_inv_id := by
    dsimp only [RelativeSmoothCurve.fibre]
    have hfst : pullback.fst (baseSpecMap k A) D.toRelativeSmoothCurve.str = (constCurve D A).str :=
      rfl
    have hDA : pullback.snd (baseSpecMap k A) D.toRelativeSmoothCurve.str ≫
          D.toRelativeSmoothCurve.str =
        (constCurve D A).str ≫ baseSpecMap k A := by
      change pullback.snd _ _ ≫ _ = pullback.fst _ _ ≫ _
      exact pullback.condition.symm
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, Category.assoc, hDA,
        ← Category.assoc, ← pullback.condition, Category.assoc,
        reductionPoint_comp_algebraMap, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pullback.lift_fst,
          ← Category.assoc (pullback.snd (baseSpecMap k A) D.toRelativeSmoothCurve.str)
            D.toRelativeSmoothCurve.str,
          hDA, ← Category.assoc (pullback.snd (reductionPoint aug) (constCurve D A).str),
          ← Category.assoc (pullback.snd (reductionPoint aug) (constCurve D A).str),
          ← pullback.condition, Category.assoc _ (reductionPoint aug),
          reductionPoint_comp_algebraMap, Category.comp_id,
          pullback.condition, hfst]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.comp_id]
  inv_hom_id := by
    dsimp only [RelativeSmoothCurve.fibre]
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_snd]

set_option backward.isDefEq.respectTransparency false in
theorem constCurveFibreIso_hom_str {k : Type u} [Field k] (D : SmoothCurve k) {A : Type u}
    [CommRing A] [Algebra k A] (aug : A →ₐ[k] k) :
    (constCurveFibreIso D aug).hom ≫ D.str =
      ((constCurve D A).fibre (reductionPoint aug)).str := by
  dsimp only [constCurveFibreIso]
  have hDA : pullback.snd (baseSpecMap k A) D.toRelativeSmoothCurve.str ≫
        D.toRelativeSmoothCurve.str =
      (constCurve D A).str ≫ baseSpecMap k A := by
    change pullback.snd _ _ ≫ _ = pullback.fst _ _ ≫ _
    exact pullback.condition.symm
  change (pullback.snd (reductionPoint aug) (constCurve D A).str ≫
      pullback.snd (baseSpecMap k A) D.toRelativeSmoothCurve.str) ≫
      D.toRelativeSmoothCurve.str = _
  rw [Category.assoc, hDA, ← Category.assoc, ← pullback.condition, Category.assoc,
    reductionPoint_comp_algebraMap, Category.comp_id]
  rfl

/-- **Definition 2.1**: A deformation of `π : C ⟶ D` over `(A, aug)` (typically a local Artinian
`k`-algebra with residue field `k`) consists of a relative smooth curve `C_A` over `Spec A`,
a finite flat degree-`d` cover `C_A ⟶ D ×_k Spec A`, and a reduction isomorphism `C_A|_k ≅ C`
compatible with `π`. -/
structure DeformationOver {k : Type u} [Field k] {C D : SmoothCurve k}
    (π : CurveCover k C D) {A : Type u} [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) where
  /-- The deformed curve over `Spec A`. -/
  C_A : RelativeSmoothCurve (Spec (.of A))
  /-- The deformed cover `C_A ⟶ D ×_k Spec A`. -/
  cover : RelativeCurveCover (Spec (.of A)) C_A (constCurve D A)
  /-- Equality of degree with `π.deg`. -/
  deg_eq : cover.deg = π.deg
  /-- Reduction isomorphism `C_A ×_{Spec A} Spec k ≅ C`. -/
  redIso : (C_A.fibre (reductionPoint aug)).toScheme ≅ C.toScheme
  /-- Compatibility of `redIso` with structure morphisms to `Spec k`. -/
  redIso_str : redIso.hom ≫ C.str = (C_A.fibre (reductionPoint aug)).str
  /-- Compatibility of `redIso` with `cover` and `π`. -/
  redIso_cover : (cover.fibre (reductionPoint aug)).toHom ≫ (constCurveFibreIso D aug).hom =
    redIso.hom ≫ π.toHom

namespace DeformationOver

variable {k : Type u} [Field k] {C D : SmoothCurve k} {π : CurveCover k C D}
  {A : Type u} [CommRing A] [Algebra k A] {aug : A →ₐ[k] k}

/-- A morphism of deformations over `(A, aug)` is a scheme isomorphism `C_{A,1} ≅ C_{A,2}` over
`D ×_k Spec A` compatible with the chosen reduction isomorphisms to `C`. -/
structure Isomorphic (𝒟₁ 𝒟₂ : DeformationOver π aug) : Prop where
  /-- Existence of a compatible scheme isomorphism over `D ×_k Spec A` reducing to `id_C`. -/
  exists_iso : ∃ (e : 𝒟₁.C_A.toScheme ≅ 𝒟₂.C_A.toScheme),
    e.hom ≫ 𝒟₂.cover.toHom = 𝒟₁.cover.toHom ∧
    ∃ (e₀ : (𝒟₁.C_A.fibre (reductionPoint aug)).toScheme ≅
      (𝒟₂.C_A.fibre (reductionPoint aug)).toScheme),
      e₀.hom ≫ pullback.snd (reductionPoint aug) 𝒟₂.C_A.str =
        pullback.snd (reductionPoint aug) 𝒟₁.C_A.str ≫ e.hom ∧
      e₀.hom ≫ 𝒟₂.redIso.hom = 𝒟₁.redIso.hom

set_option backward.isDefEq.respectTransparency false in
theorem isomorphic_refl (𝒟 : DeformationOver π aug) : Isomorphic 𝒟 𝒟 :=
  ⟨⟨Iso.refl _, by simp, Iso.refl _, by simp, by simp⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem isomorphic_symm {𝒟₁ 𝒟₂ : DeformationOver π aug} (h : Isomorphic 𝒟₁ 𝒟₂) :
    Isomorphic 𝒟₂ 𝒟₁ := by
  obtain ⟨e, he, e₀, he₀, hred⟩ := h.exists_iso
  refine ⟨e.symm, ?_, e₀.symm, ?_, ?_⟩
  · rw [Iso.symm_hom, Iso.inv_comp_eq, he]
  · dsimp only [RelativeSmoothCurve.fibre]
    rw [Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, he₀, Category.assoc, Iso.symm_hom,
      Iso.hom_inv_id, Category.comp_id]
  · rw [Iso.symm_hom, Iso.inv_comp_eq, hred]

set_option backward.isDefEq.respectTransparency false in
theorem isomorphic_trans {𝒟₁ 𝒟₂ 𝒟₃ : DeformationOver π aug}
    (h₁₂ : Isomorphic 𝒟₁ 𝒟₂) (h₂₃ : Isomorphic 𝒟₂ 𝒟₃) : Isomorphic 𝒟₁ 𝒟₃ := by
  obtain ⟨e₁, he₁, e₀₁, he₀₁, hred₁⟩ := h₁₂.exists_iso
  obtain ⟨e₂, he₂, e₀₂, he₀₂, hred₂⟩ := h₂₃.exists_iso
  refine ⟨e₁ ≪≫ e₂, ?_, e₀₁ ≪≫ e₀₂, ?_, ?_⟩
  · simp [Category.assoc, he₂, he₁]
  · dsimp only [Iso.trans_hom, RelativeSmoothCurve.fibre]
    rw [Category.assoc, he₀₂, ← Category.assoc, he₀₁, Category.assoc]
  · simp [Category.assoc, hred₂, hred₁]

/-- Setoid of isomorphism of deformations over `(A, aug)`. -/
def setoid (π : CurveCover k C D) (aug : A →ₐ[k] k) : Setoid (DeformationOver π aug) where
  r := Isomorphic
  iseqv := ⟨isomorphic_refl, isomorphic_symm, isomorphic_trans⟩

/-- Isomorphism classes of deformations of `π` over `(A, aug)`. -/
abbrev Classes (π : CurveCover k C D) (aug : A →ₐ[k] k) : Type _ :=
  Quotient (setoid π aug)

/-- View a `CurveCover k C D` as a `RelativeCurveCover` over `Spec k`. -/
def toRelativeCurveCover (π : CurveCover k C D) :
    RelativeCurveCover (Spec (.of k)) C.toRelativeSmoothCurve D.toRelativeSmoothCurve where
  toHom := π.toHom
  «over» := π.over
  finite := π.finite
  flat := π.flat
  lfp := π.lfp
  deg := π.deg
  deg_pos := π.deg_pos
  finrank_eq := π.finrank_eq

set_option backward.isDefEq.respectTransparency false in
/-- The trivial deformation `C ×_k Spec A ⟶ D ×_k Spec A` over `(A, aug)`. -/
def trivial (π : CurveCover k C D) (aug : A →ₐ[k] k) : DeformationOver π aug where
  C_A := constCurve C A
  cover := (toRelativeCurveCover π).baseChange (baseSpecMap k A)
  deg_eq := rfl
  redIso := constCurveFibreIso C aug
  redIso_str := constCurveFibreIso_hom_str C aug
  redIso_cover := by
    dsimp only [RelativeCurveCover.fibre, RelativeCurveCover.baseChange, constCurveFibreIso]
    rw [← Category.assoc, pullback_map_snd, Category.assoc, pullback_map_snd, ← Category.assoc]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pullback compatibility isomorphism `((constCurve D A).baseChange spec(φ)).toScheme ≅ (constCurve D B).toScheme`
for a `k`-algebra map `φ : A →ₐ[k] B`. -/
def constCurveBaseChangeIso (D : SmoothCurve k) {A B : Type u} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) :
    ((constCurve D A).baseChange (Spec.map (CommRingCat.ofHom φ.toRingHom))).toScheme ≅
      (constCurve D B).toScheme where
  hom := pullback.lift (pullback.fst _ _)
    (pullback.snd (Spec.map (CommRingCat.ofHom φ.toRingHom)) (constCurve D A).str ≫
      pullback.snd (baseSpecMap k A) D.str)
    (by
      dsimp only [constCurve, RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str,
        SmoothCurve.toRelativeSmoothCurve]
      have hcomp : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ baseSpecMap k A = baseSpecMap k B := by
        rw [← Spec.map_comp]
        congr 1
        apply CommRingCat.hom_ext
        ext x
        simp
      rw [← hcomp, ← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
        Category.assoc])
  inv := pullback.lift (pullback.fst _ _)
    (pullback.lift
      (pullback.fst (baseSpecMap k B) D.str ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
      (pullback.snd (baseSpecMap k B) D.str)
      (by
        dsimp only [constCurve, RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str,
          SmoothCurve.toRelativeSmoothCurve]
        rw [Category.assoc]
        have hcomp : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ baseSpecMap k A = baseSpecMap k B := by
          rw [← Spec.map_comp]
          congr 1
          apply CommRingCat.hom_ext
          ext x
          simp
        rw [hcomp, pullback.condition]))
    (by
      dsimp only [constCurve, RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str,
        SmoothCurve.toRelativeSmoothCurve]
      simp)
  hom_inv_id := by
    dsimp only [constCurve, RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str,
      SmoothCurve.toRelativeSmoothCurve]
    apply pullback.hom_ext
    · simp
    · apply pullback.hom_ext
      · simp [pullback.condition]
      · simp
  inv_hom_id := by
    dsimp only [constCurve, RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str,
      SmoothCurve.toRelativeSmoothCurve]
    apply pullback.hom_ext
    · simp
    · simp

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem constCurveBaseChangeIso_hom_fst (D : SmoothCurve k) {A B : Type u} [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) :
    (constCurveBaseChangeIso D φ).hom ≫ (constCurve D B).str =
      ((constCurve D A).baseChange (Spec.map (CommRingCat.ofHom φ.toRingHom))).str := by
  dsimp only [constCurveBaseChangeIso, constCurve, RelativeSmoothCurve.baseChange,
    RelativeSmoothCurve.str, SmoothCurve.toRelativeSmoothCurve]
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Base change of a deformation along a `k`-algebra map `φ : A →ₐ[k] B` compatible with
residue maps. -/
def baseChange (𝒟 : DeformationOver π aug) {B : Type u} [CommRing B] [Algebra k B]
    {augB : B →ₐ[k] k} (φ : A →ₐ[k] B) (haug : augB.comp φ = aug) :
    DeformationOver π augB where
  C_A := 𝒟.C_A.baseChange (Spec.map (CommRingCat.ofHom φ.toRingHom))
  cover :=
    let b := 𝒟.cover.baseChange (Spec.map (CommRingCat.ofHom φ.toRingHom))
    let e := constCurveBaseChangeIso D φ
    { toHom := b.toHom ≫ e.hom
      «over» := by
        dsimp only [e, b]
        rw [Category.assoc, constCurveBaseChangeIso_hom_fst]
        exact b.over
      finite := by
        exact MorphismProperty.comp_mem _ b.toHom e.hom b.finite inferInstance
      flat := by
        exact MorphismProperty.comp_mem _ b.toHom e.hom b.flat inferInstance
      lfp := by
        exact MorphismProperty.comp_mem _ b.toHom e.hom b.lfp inferInstance
      deg := b.deg
      deg_pos := b.deg_pos
      finrank_eq := fun y => by
        have hpb : IsPullback (𝟙 _) b.toHom (b.toHom ≫ e.hom) e.hom :=
          IsPullback.of_horiz_isIso ⟨by simp⟩
        let y₀ : (RelativeSmoothCurve.baseChange (Spec.map (CommRingCat.ofHom φ.toRingHom))
            (constCurve D A)).toScheme := e.inv y
        have hy : y = e.hom y₀ := by
          rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
          rfl
        change Scheme.Hom.finrank (b.toHom ≫ e.hom) y = b.deg
        rw [hy, ← Scheme.Hom.finrank_of_isPullback (𝟙 _) b.toHom (b.toHom ≫ e.hom) e.hom hpb y₀,
          b.finrank_eq] }
  deg_eq := 𝒟.deg_eq
  redIso :=
    { hom := pullback.lift (pullback.fst _ _)
        (pullback.snd _ _ ≫ pullback.snd _ _)
        (by
          dsimp only [RelativeSmoothCurve.fibre, RelativeSmoothCurve.baseChange,
            RelativeSmoothCurve.str]
          have hred : reductionPoint augB ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) =
              reductionPoint aug := by
            rw [reductionPoint, ← Spec.map_comp]
            congr 1
            apply CommRingCat.hom_ext
            ext x
            exact RingHom.congr_fun (congrArg AlgHom.toRingHom haug) x
          rw [← hred, ← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
            Category.assoc])
      inv := pullback.lift (pullback.fst _ _)
        (pullback.lift
          (pullback.fst (reductionPoint aug) 𝒟.C_A.str ≫ reductionPoint augB)
          (pullback.snd (reductionPoint aug) 𝒟.C_A.str)
          (by
            have hred : reductionPoint augB ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) =
                reductionPoint aug := by
              rw [reductionPoint, ← Spec.map_comp]
              congr 1
              apply CommRingCat.hom_ext
              ext x
              exact RingHom.congr_fun (congrArg AlgHom.toRingHom haug) x
            rw [Category.assoc, hred, pullback.condition]))
        (by
          dsimp only [RelativeSmoothCurve.fibre, RelativeSmoothCurve.baseChange,
            RelativeSmoothCurve.str]
          simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · dsimp only [RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str]
            simp [pullback.condition]
          · simp
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · simp } ≪≫ 𝒟.redIso
  redIso_str := by
    simp only [Iso.trans_hom, Category.assoc, 𝒟.redIso_str]
    change _ ≫ (pullback.fst _ _) = _
    dsimp only [RelativeSmoothCurve.fibre, RelativeSmoothCurve.str]
    simp
  redIso_cover := by
    simp only [Iso.trans_hom, Category.assoc, ← 𝒟.redIso_cover]
    trans (pullback.snd (reductionPoint augB)
          (𝒟.C_A.baseChange (Spec.map (CommRingCat.ofHom φ.toRingHom))).str ≫
        pullback.snd (Spec.map (CommRingCat.ofHom φ.toRingHom)) 𝒟.C_A.str ≫
        𝒟.cover.toHom ≫ pullback.snd (baseSpecMap k A) D.toRelativeSmoothCurve.str)
    · dsimp only [RelativeCurveCover.fibre, RelativeCurveCover.baseChange, constCurveFibreIso]
      rw [← Category.assoc, pullback_map_snd, Category.assoc, Category.assoc]
      dsimp only [constCurveBaseChangeIso]
      erw [pullback.lift_snd]
      rw [← Category.assoc (pullback.map _ _ _ _ _ 𝒟.cover.toHom _ _ _), pullback_map_snd,
        Category.assoc]
      rfl
    · dsimp only [RelativeCurveCover.fibre, RelativeCurveCover.baseChange, constCurveFibreIso]
      rw [← Category.assoc (pullback.map _ _ _ _ _ 𝒟.cover.toHom _ _ _), pullback_map_snd,
        Category.assoc (pullback.snd (reductionPoint aug) _), ← Category.assoc (pullback.lift _ _ _),
        pullback.lift_snd, Category.assoc]

end DeformationOver

/-! ### Base thickening of `D` and lifts along a small extension -/

set_option backward.isDefEq.respectTransparency false in
/-- The closed immersion `D ×_k Spec A ⟶ D ×_k Spec A'` induced by `E : SmallExtension k A' A`. -/
def baseThickening {k A' A : Type u} [Field k] [CommRing A'] [CommRing A]
    [Algebra k A'] [Algebra k A] [IsLocalRing A'] [IsLocalRing A]
    [IsArtinianRing A'] [IsArtinianRing A] (E : SmallExtension k A' A) (D : SmoothCurve k) :
    (constCurve D A).toScheme ⟶ (constCurve D A').toScheme :=
  pullback.map (baseSpecMap k A) D.str (baseSpecMap k A') D.str
    (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) (𝟙 D.toScheme) (𝟙 (Spec (.of k)))
    (by
      rw [Category.comp_id, baseSpecMap, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      ext x
      simp)
    (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical pullback square for `baseThickening E D`. -/
theorem isPullback_baseThickening {k A' A : Type u} [Field k] [CommRing A'] [CommRing A]
    [Algebra k A'] [Algebra k A] [IsLocalRing A'] [IsLocalRing A]
    [IsArtinianRing A'] [IsArtinianRing A] (E : SmallExtension k A' A) (D : SmoothCurve k) :
    IsPullback (baseThickening E D) (constCurve D A).str (constCurve D A').str
      (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) := by
  have hsq : IsPullback (pullback.snd (baseSpecMap k A) D.str) (constCurve D A).str
      D.str (baseSpecMap k A) := (IsPullback.of_hasPullback (baseSpecMap k A) D.str).flip
  have hbot : IsPullback (pullback.snd (baseSpecMap k A') D.str) (constCurve D A').str
      D.str (baseSpecMap k A') := (IsPullback.of_hasPullback (baseSpecMap k A') D.str).flip
  have hcomp : Spec.map (CommRingCat.ofHom E.proj.toRingHom) ≫ baseSpecMap k A' =
      baseSpecMap k A := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext x
    simp
  have h12 : baseThickening E D ≫ pullback.snd (baseSpecMap k A') D.str =
      pullback.snd (baseSpecMap k A) D.str := by
    dsimp only [baseThickening]
    simp
  have hp : baseThickening E D ≫ (constCurve D A').str =
      (constCurve D A).str ≫ Spec.map (CommRingCat.ofHom E.proj.toRingHom) := by
    dsimp only [baseThickening, constCurve, RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str,
      SmoothCurve.toRelativeSmoothCurve]
    simp
  exact IsPullback.of_right
    (by rw [h12, hcomp]; exact (IsPullback.of_hasPullback (baseSpecMap k A) D.str).flip)
    hp
    (IsPullback.of_hasPullback (baseSpecMap k A') D.str).flip

/-- `baseThickening E D` is a first-order thickening of schemes. -/
theorem isFirstOrderThickening_baseThickening {k A' A : Type u} [Field k] [CommRing A']
    [CommRing A] [Algebra k A'] [Algebra k A] [IsLocalRing A'] [IsLocalRing A]
    [IsArtinianRing A'] [IsArtinianRing A] (E : SmallExtension k A' A) (D : SmoothCurve k) :
    Stacks.Thickenings.IsFirstOrderThickening (baseThickening E D) :=
  Stacks.Thickenings.isFirstOrderThickening_of_isPullback (isPullback_baseThickening E D)
    E.isFirstOrderThickening_specProj

/-- `baseThickening E D` induces a first-order thickening of ringed spaces. -/
theorem isFirstOrderThickening_sh_baseThickening {k A' A : Type u} [Field k] [CommRing A']
    [CommRing A] [Algebra k A'] [Algebra k A] [IsLocalRing A'] [IsLocalRing A]
    [IsArtinianRing A'] [IsArtinianRing A] (E : SmallExtension k A' A) (D : SmoothCurve k) :
    AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening
      (baseThickening E D).toLRSHom.toShHom :=
  let h := isFirstOrderThickening_baseThickening E D
  @Stacks.Thickenings.isFirstOrderThickening_toShHom _ _ (baseThickening E D) h.1 h.2

/-- A lift of a deformation `𝒟` over `(A, aug)` along a small extension `E : SmallExtension k A' A`. -/
structure LiftOfDeformation {k : Type u} [Field k] {C D : SmoothCurve k}
    (π : CurveCover k C D) {A' A : Type u} [CommRing A'] [CommRing A]
    [Algebra k A'] [Algebra k A] [IsLocalRing A'] [IsLocalRing A]
    [IsArtinianRing A'] [IsArtinianRing A]
    (E : SmallExtension k A' A) (𝒟 : DeformationOver π E.aug) where
  /-- The lifted deformation over `A'`. -/
  𝒟' : DeformationOver π E.aug'
  /-- The closed immersion `C_A ⟶ C_A'` exhibiting `C_A` as the reduction of `C_A'`. -/
  i : 𝒟.C_A.toScheme ⟶ 𝒟'.C_A.toScheme
  /-- Compatibility of `i` with `cover` and `cover'`. -/
  i_cover : i ≫ 𝒟'.cover.toHom = 𝒟.cover.toHom ≫ baseThickening E D
  /-- `C_A` is the pullback of `C_A'` along `Spec A ⟶ Spec A'`. -/
  isPullback_str : IsPullback i 𝒟.C_A.str 𝒟'.C_A.str
    (Spec.map (CommRingCat.ofHom E.proj.toRingHom))
  /-- Compatibility of reduction isomorphisms to `C`. -/
  red_compat : ∃ (e₀ : (𝒟.C_A.fibre (reductionPoint E.aug)).toScheme ≅
      (𝒟'.C_A.fibre (reductionPoint E.aug')).toScheme),
    e₀.hom ≫ pullback.snd (reductionPoint E.aug') 𝒟'.C_A.str =
      pullback.snd (reductionPoint E.aug) 𝒟.C_A.str ≫ i ∧
    e₀.hom ≫ 𝒟'.redIso.hom = 𝒟.redIso.hom

namespace LiftOfDeformation

variable {k : Type u} [Field k] {C D : SmoothCurve k} {π : CurveCover k C D}
  {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
  [IsLocalRing A'] [IsLocalRing A] [IsArtinianRing A'] [IsArtinianRing A]
  {E : SmallExtension k A' A} {𝒟 : DeformationOver π E.aug}

/-- The pullback square on the curve covers underlying a `LiftOfDeformation`. -/
theorem isPullback_cover (L : LiftOfDeformation π E 𝒟) :
    IsPullback L.i 𝒟.cover.toHom L.𝒟'.cover.toHom (baseThickening E D) :=
  IsPullback.of_bot
    (by
      rw [𝒟.cover.over, L.𝒟'.cover.over]
      exact L.isPullback_str)
    L.i_cover
    (isPullback_baseThickening E D)

/-- Isomorphism of lifts of a deformation `𝒟` along `E` (fixing `𝒟`). -/
structure Isomorphic (L₁ L₂ : LiftOfDeformation π E 𝒟) : Prop where
  /-- Existence of an isomorphism over `D ×_k Spec A'` fixing `C_A`. -/
  exists_iso : ∃ (e : L₁.𝒟'.C_A.toScheme ≅ L₂.𝒟'.C_A.toScheme),
    e.hom ≫ L₂.𝒟'.cover.toHom = L₁.𝒟'.cover.toHom ∧
    L₁.i ≫ e.hom = L₂.i

theorem isomorphic_refl (L : LiftOfDeformation π E 𝒟) : Isomorphic L L :=
  ⟨⟨Iso.refl _, by simp, by simp⟩⟩

theorem isomorphic_symm {L₁ L₂ : LiftOfDeformation π E 𝒟} (h : Isomorphic L₁ L₂) :
    Isomorphic L₂ L₁ := by
  obtain ⟨e, hc, hi⟩ := h.exists_iso
  refine ⟨⟨e.symm, ?_, ?_⟩⟩
  · rw [Iso.symm_hom, Iso.inv_comp_eq, hc]
  · rw [Iso.symm_hom, Iso.comp_inv_eq, hi]

theorem isomorphic_trans {L₁ L₂ L₃ : LiftOfDeformation π E 𝒟}
    (h₁₂ : Isomorphic L₁ L₂) (h₂₃ : Isomorphic L₂ L₃) : Isomorphic L₁ L₃ := by
  obtain ⟨e₁, hc₁, hi₁⟩ := h₁₂.exists_iso
  obtain ⟨e₂, hc₂, hi₂⟩ := h₂₃.exists_iso
  exact ⟨⟨e₁ ≪≫ e₂, by simp [Category.assoc, hc₂, hc₁], by simp [← Category.assoc, hi₁, hi₂]⟩⟩

/-- Setoid on `LiftOfDeformation π E 𝒟`. -/
def setoid (π : CurveCover k C D) (E : SmallExtension k A' A)
    (𝒟 : DeformationOver π E.aug) : Setoid (LiftOfDeformation π E 𝒟) where
  r := Isomorphic
  iseqv := ⟨isomorphic_refl, isomorphic_symm, isomorphic_trans⟩

/-- Isomorphism classes of lifts of `𝒟` along `E`. -/
abbrev Classes (π : CurveCover k C D) (E : SmallExtension k A' A)
    (𝒟 : DeformationOver π E.aug) : Type _ :=
  Quotient (setoid π E 𝒟)

end LiftOfDeformation

/-! ### Section 3: Obstruction class and Ext¹ torsor (Proposition 2.2) -/

section Prop22

attribute [local instance] HasDerivedCategory.standard

open AlgebraicGeometry.RingedSpaceThickening
open RingedSpaceModuleAdjunction
open Stacks.Sheaves.RingedSpaceCotangent

variable {k : Type u} [Field k] {C D : SmoothCurve k} {π : CurveCover k C D}
  {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
  [IsLocalRing A'] [IsLocalRing A] [IsArtinianRing A'] [IsArtinianRing A]

/-- The pulled-back kernel ideal sheaf `f^* t^* 𝒥` on `𝒟.C_A`. -/
abbrev pulledIdeal (E : SmallExtension k A' A) (𝒟 : DeformationOver π E.aug) :
    𝒟.C_A.toScheme.Modules :=
  (modulePullback 𝒟.cover.toHom.toLRSHom.toShHom).obj
    ((modulePullback (baseThickening E D).toLRSHom.toShHom).obj
      (AlgebraicGeometry.SheafOfModules.idealSheaf (baseThickening E D).toLRSHom.toShHom))

/-- The pulled-back ideal sheaf `pulledIdeal E 𝒟` is quasi-coherent. -/
instance isQuasicoherent_pulledIdeal (E : SmallExtension k A' A)
    (𝒟 : DeformationOver π E.aug) : (pulledIdeal E 𝒟).IsQuasicoherent := by
  have hcl : IsClosedImmersion (baseThickening E D) :=
    (isFirstOrderThickening_baseThickening E D).1
  have hq0 : (Stacks.ClosedImmersion.idealSheaf
      (baseThickening E D).toLRSHom.toShHom).IsQuasicoherent :=
    @Stacks.Conormal.isQuasicoherent_idealSheaf _ _ (baseThickening E D) hcl
  have hq1 : ((Scheme.Modules.pullback (baseThickening E D)).obj
      (Stacks.ClosedImmersion.idealSheaf
        (baseThickening E D).toLRSHom.toShHom)).IsQuasicoherent :=
    Stacks.Modules.isQuasicoherent_pullback (baseThickening E D) _ hq0
  exact Stacks.Modules.isQuasicoherent_pullback 𝒟.cover.toHom _ hq1

theorem isImmersion_of_isClosedImmersion {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : IsClosedImmersion f) : IsImmersion f :=
  { __ := (IsClosedImmersion.iff_isPreimmersion.mp hf).1
    isLocallyClosed_range := hf.isClosedEmbedding.2.isLocallyClosed }

set_option backward.isDefEq.respectTransparency false in
/-- The first-order ideal map attached to a `LiftOfDeformation` is an isomorphism. -/
theorem LiftOfDeformation.isIso_conormalSheafMap {E : SmallExtension k A' A}
    {𝒟 : DeformationOver π E.aug} (L : LiftOfDeformation π E 𝒟) :
    IsIso (Stacks.ClosedImmersion.conormalSheafMap
      (Stacks.Immersion.toShHom_square L.i_cover)) := by
  have hi_pb := L.isPullback_cover
  have hbot := isFirstOrderThickening_baseThickening E D
  have htop : Stacks.Thickenings.IsFirstOrderThickening L.i :=
    Stacks.Thickenings.isFirstOrderThickening_of_isPullback hi_pb hbot
  have hcl_i : IsClosedImmersion L.i := htop.1
  have hcl_t : IsClosedImmersion (baseThickening E D) := hbot.1
  have hflat : Flat L.𝒟'.cover.toHom := L.𝒟'.cover.flat
  have hiso := @Stacks.Immersion.isIso_immersionConormalSheafMap_of_flat _ _ _ _
    L.i (baseThickening E D) (isImmersion_of_isClosedImmersion hcl_i)
    (isImmersion_of_isClosedImmersion hcl_t)
    𝒟.cover.toHom L.𝒟'.cover.toHom hflat hi_pb
  rw [Stacks.Immersion.immersionConormalSheafMap] at hiso
  let eTop := @Stacks.Immersion.conormalSheafSelfIso _ _ L.i
    (isImmersion_of_isClosedImmersion hcl_i)
  let eBot := @Stacks.Immersion.conormalSheafSelfIso _ _ (baseThickening E D)
    (isImmersion_of_isClosedImmersion hcl_t)
  have hcomp : IsIso (Stacks.ClosedImmersion.conormalSheafMap
      (Stacks.Immersion.toShHom_square L.i_cover) ≫ eTop.hom) := by
    have hmul : IsIso ((modulePullback 𝒟.cover.toHom.toLRSHom.toShHom).map eBot.hom ≫
        ((modulePullback 𝒟.cover.toHom.toLRSHom.toShHom).map eBot.inv ≫
          Stacks.ClosedImmersion.conormalSheafMap (Stacks.Immersion.toShHom_square L.i_cover) ≫
          eTop.hom)) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _
        (Functor.map_isIso (modulePullback 𝒟.cover.toHom.toLRSHom.toShHom) eBot.hom)
        (by simpa only [Category.assoc] using hiso)
    rw [← Category.assoc, ← Functor.map_comp, eBot.hom_inv_id] at hmul
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at hmul
    exact hmul
  have hmul2 : IsIso ((Stacks.ClosedImmersion.conormalSheafMap
      (Stacks.Immersion.toShHom_square L.i_cover) ≫ eTop.hom) ≫ eTop.inv) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hcomp eTop.isIso_inv
  rwa [Category.assoc, eTop.hom_inv_id, Category.comp_id] at hmul2

set_option backward.isDefEq.respectTransparency false in
/-- A `LiftOfDeformation` yields a `DeformationSolution` in the ringed space thickening sense. -/
def LiftOfDeformation.toSolution {E : SmallExtension k A' A}
    {𝒟 : DeformationOver π E.aug} (L : LiftOfDeformation π E 𝒟) :
    DeformationSolution (baseThickening E D).toLRSHom.toShHom
      (isFirstOrderThickening_sh_baseThickening E D)
      𝒟.cover.toHom.toLRSHom.toShHom (pulledIdeal E 𝒟) (𝟙 _) :=
  let hbot := isFirstOrderThickening_baseThickening E D
  let htop : Stacks.Thickenings.IsFirstOrderThickening L.i :=
    Stacks.Thickenings.isFirstOrderThickening_of_isPullback L.isPullback_cover hbot
  let hi : RingedSpaceThickening.IsFirstOrderThickening L.i.toLRSHom.toShHom :=
    @Stacks.Thickenings.isFirstOrderThickening_toShHom _ _ L.i htop.1 htop.2
  let ht := isFirstOrderThickening_sh_baseThickening E D
  let comm : L.i.toLRSHom.toShHom ≫ L.𝒟'.cover.toHom.toLRSHom.toShHom =
      𝒟.cover.toHom.toLRSHom.toShHom ≫ (baseThickening E D).toLRSHom.toShHom :=
    Stacks.Immersion.toShHom_square L.i_cover
  let hc := L.isIso_conormalSheafMap
  let hD := @MorphismOfThickenings.isIso_firstOrderIdealMap_of_isIso
    (thickeningSquare ht L.i.toLRSHom.toShHom L.𝒟'.cover.toHom.toLRSHom.toShHom hi comm)
    hi ht hc
  @DeformationSolution.ofIsIso _ _ _ _ ht 𝒟.cover.toHom.toLRSHom.toShHom (pulledIdeal E 𝒟)
    (𝟙 _) _ L.i.toLRSHom.toShHom L.𝒟'.cover.toHom.toLRSHom.toShHom hi comm hD (inferInstance)

/-- Helper: `RingHom.Finite` lifts along a square-zero kernel `I = J · B'` (algebra version). -/
theorem ringHom_finite_of_squareZero_ideal_map_alg {R' B' R B : Type u}
    [CommRing R'] [CommRing B'] [CommRing R] [CommRing B] [Algebra R' B'] [Algebra R B]
    (i : B' →+* B) (j : R' →+* R)
    (comm : ∀ r : R', i (algebraMap R' B' r) = algebraMap R B (j r))
    (hi : Function.Surjective i) (hj : Function.Surjective j)
    (hI2 : (RingHom.ker i) ^ 2 = ⊥)
    (hIJ : RingHom.ker i = Ideal.map (algebraMap R' B') (RingHom.ker j))
    (hJfg : (RingHom.ker j).FG)
    (hc : (algebraMap R B).Finite) : (algebraMap R' B').Finite := by
  rw [RingHom.finite_algebraMap]
  have hBfin : Module.Finite R B := RingHom.finite_algebraMap.mp hc
  obtain ⟨sB, hsB⟩ := hBfin.fg_top
  obtain ⟨sJ, hsJ⟩ := hJfg
  have hliftB : ∀ b : B, ∃ b' : B', i b' = b := hi
  let liftB : B → B' := fun b => Classical.choose (hliftB b)
  have hliftB_eq : ∀ b : B, i (liftB b) = b := fun b => Classical.choose_spec (hliftB b)
  have hliftR : ∀ r : R, ∃ r' : R', j r' = r := hj
  let liftR : R → R' := fun r => Classical.choose (hliftR r)
  have hliftR_eq : ∀ r : R, j (liftR r) = r := fun r => Classical.choose_spec (hliftR r)
  classical
  let genFin : Finset B' :=
    sB.image liftB ∪ sJ.biUnion fun y => sB.image fun b => algebraMap R' B' y * liftB b
  refine ⟨⟨genFin, eq_top_iff.mpr fun b' _ => ?_⟩⟩
  have hrepr : ∀ x : B', ∃ g : sB → R',
      x - ∑ b : sB, g b • liftB b.1 ∈ RingHom.ker i := by
    intro x
    have hxB : i x ∈ (⊤ : Submodule R B) := Submodule.mem_top
    rw [← hsB, Submodule.mem_span_finset] at hxB
    obtain ⟨g, -, hg⟩ := hxB
    refine ⟨fun b => liftR (g b.1), ?_⟩
    rw [RingHom.mem_ker, map_sub, map_sum]
    have hsum : ∑ b : sB, i (liftR (g b.1) • liftB b.1) = i x := by
      calc ∑ b : sB, i (liftR (g b.1) • liftB b.1)
          = ∑ b : sB, i (algebraMap R' B' (liftR (g b.1)) * liftB b.1) := by
              simp only [Algebra.smul_def]
        _ = ∑ b : sB, algebraMap R B (j (liftR (g b.1))) * i (liftB b.1) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [map_mul, comm]
        _ = ∑ b : sB, g b.1 • b.1 := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [hliftR_eq, hliftB_eq, Algebra.smul_def]
        _ = ∑ b ∈ sB, g b • b := Finset.sum_coe_sort sB (fun b => g b • b)
        _ = i x := hg
    change i x - ∑ b : sB, i (liftR (g b.1) • liftB b.1) = 0
    rw [hsum, sub_self]
  obtain ⟨g₀, hg₀⟩ := hrepr b'
  have hpart1 : ∑ b : sB, g₀ b • liftB b.1 ∈ Submodule.span R' (genFin : Set B') := by
    refine Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp [genFin]
    exact Or.inl ⟨b.1, b.2, rfl⟩
  have hg₀' : b' - ∑ b : sB, g₀ b • liftB b.1 ∈
      Ideal.span (algebraMap R' B' '' (sJ : Set R')) := by
    rw [hIJ, ← hsJ, Ideal.map_span] at hg₀
    exact hg₀
  have hg₀'' : b' - ∑ b : sB, g₀ b • liftB b.1 ∈
      Submodule.span B' (algebraMap R' B' '' (sJ : Set R')) := hg₀'
  rw [Submodule.mem_span_iff_exists_finset_subset] at hg₀''
  obtain ⟨cB, t, ht_sub, _, hrem_eq⟩ := hg₀''
  have hpart2 : b' - ∑ b : sB, g₀ b • liftB b.1 ∈ Submodule.span R' (genFin : Set B') := by
    rw [← hrem_eq]
    refine Submodule.sum_mem _ fun z hz => ?_
    obtain ⟨y, hyJ, rfl⟩ := ht_sub (Finset.mem_coe.mpr hz)
    have hy_ker : y ∈ RingHom.ker j := by
      rw [← hsJ]
      exact Ideal.subset_span hyJ
    have hfy_ker : algebraMap R' B' y ∈ RingHom.ker i := by
      rw [RingHom.mem_ker, comm, RingHom.mem_ker.mp hy_ker, map_zero]
    obtain ⟨gb, hgb⟩ := hrepr (cB (algebraMap R' B' y))
    have hkill : (cB (algebraMap R' B' y) - ∑ b : sB, gb b • liftB b.1) *
        algebraMap R' B' y = 0 := by
      rw [← Ideal.mem_bot, ← hI2, pow_two]
      exact Ideal.mul_mem_mul hgb hfy_ker
    have heq : cB (algebraMap R' B' y) • algebraMap R' B' y =
        ∑ b : sB, gb b • (algebraMap R' B' y * liftB b.1) := by
      have h0 : cB (algebraMap R' B' y) * algebraMap R' B' y =
          (∑ b : sB, gb b • liftB b.1) * algebraMap R' B' y :=
        sub_eq_zero.mp (by rw [← sub_mul]; exact hkill)
      change cB (algebraMap R' B' y) * algebraMap R' B' y = _
      rw [h0, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Algebra.smul_def]
      ring
    rw [heq]
    refine Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp only [Finset.mem_coe, genFin, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
    exact Or.inr ⟨y, hyJ, b.1, b.2, rfl⟩
  have hsum_mem := Submodule.add_mem _ hpart1 hpart2
  simpa using hsum_mem

/-- Helper: `RingHom.Finite` lifts along a square-zero kernel `I = J · B'`. -/
theorem ringHom_finite_of_squareZero_ideal_map {R' B' R B : Type u}
    [CommRing R'] [CommRing B'] [CommRing R] [CommRing B]
    (f' : R' →+* B') (i : B' →+* B) (j : R' →+* R) (c : R →+* B)
    (comm : ∀ r : R', i (f' r) = c (j r))
    (hi : Function.Surjective i) (hj : Function.Surjective j)
    (hI2 : (RingHom.ker i) ^ 2 = ⊥)
    (hIJ : RingHom.ker i = Ideal.map f' (RingHom.ker j))
    (hJfg : (RingHom.ker j).FG)
    (hc : c.Finite) : f'.Finite :=
  @ringHom_finite_of_squareZero_ideal_map_alg R' B' R B _ _ _ _ f'.toAlgebra c.toAlgebra
    i j comm hi hj hI2 hIJ hJfg hc

/-- Helper comparing `Module.rank` of Kähler differentials along a fibre pushout and étale
stalk localizations to deduce `Algebra.IsStandardSmoothOfRelativeDimension 1`. -/
theorem isStandardSmoothOfRelDim_one_of_fibre_pushout
    {A' k R C_V W₁ Sx : Type u} [CommRing A'] [Field k] [CommRing R] [CommRing C_V]
    [CommRing W₁] [CommRing Sx] [Nontrivial R] [Nontrivial W₁] [Nontrivial Sx]
    [Algebra A' k] [Algebra A' R] [Algebra k C_V] [Algebra R C_V] [Algebra A' C_V]
    [IsScalarTower A' k C_V] [IsScalarTower A' R C_V] [Algebra.IsPushout A' k R C_V]
    [Algebra C_V Sx] [Algebra R Sx] [Algebra A' Sx] [Algebra k Sx]
    [IsScalarTower R C_V Sx] [IsScalarTower k C_V Sx] [IsScalarTower A' R Sx]
    [Algebra.FormallyEtale C_V Sx]
    [Algebra k W₁] [Algebra W₁ Sx] [IsScalarTower k W₁ Sx] [Algebra.FormallyEtale W₁ Sx]
    [Algebra.IsStandardSmooth A' R] [Algebra.IsStandardSmoothOfRelativeDimension 1 k W₁]
    [Algebra.IsStandardSmooth k W₁] :
    Algebra.IsStandardSmoothOfRelativeDimension 1 A' R := by
  let B₁ := Module.Free.chooseBasis R Ω[R⁄A']
  let B₂ := Module.Free.chooseBasis W₁ Ω[W₁⁄k]
  have e₁ : Sx ⊗[R] Ω[R⁄A'] ≃ₗ[Sx] Ω[Sx⁄k] := by
    refine (TensorProduct.AlgebraTensorModule.cancelBaseChange R C_V Sx Sx Ω[R⁄A']).symm ≪≫ₗ ?_
    refine TensorProduct.AlgebraTensorModule.congr (.refl Sx Sx)
      (KaehlerDifferential.tensorKaehlerEquiv A' k R C_V) ≪≫ₗ ?_
    exact KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k C_V Sx
  have e₂ : Sx ⊗[W₁] Ω[W₁⁄k] ≃ₗ[Sx] Ω[Sx⁄k] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k W₁ Sx
  have h1 : Module.rank R Ω[R⁄A'] = Module.rank Sx Ω[Sx⁄k] := by
    rw [← B₁.mk_eq_rank'', (B₁.baseChange Sx).mk_eq_rank'', e₁.rank_eq]
  have h2 : Module.rank W₁ Ω[W₁⁄k] = Module.rank Sx Ω[Sx⁄k] := by
    rw [← B₂.mk_eq_rank'', (B₂.baseChange Sx).mk_eq_rank'', e₂.rank_eq]
  refine (Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth 1).mpr ?_
  rw [h1, ← h2]
  exact Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1

section SolutionRealize

variable {E : SmallExtension k A' A} {𝒟 : DeformationOver π E.aug}
  (Q : DeformationSolution (baseThickening E D).toLRSHom.toShHom
    (isFirstOrderThickening_sh_baseThickening E D)
    𝒟.cover.toHom.toLRSHom.toShHom (pulledIdeal E 𝒟) (𝟙 _))

theorem opens_op_eq {T : TopCat.{u}} {U V : (Opens T)ᵒᵖ} (p q : U ⟶ V) : p = q :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

theorem presheafOfModules_map_comp_eq {T : TopCat.{u}} {R : TopCat.Presheaf RingCat.{u} T}
    (P : PresheafOfModules R) {U V W : (Opens T)ᵒᵖ} (f : U ⟶ V) (g : V ⟶ W)
    (f' : U ⟶ W) (x : P.obj U) :
    P.map g (P.map f x) = P.map f' x := by
  rw [← PresheafOfModules.map_comp_apply]
  exact P.congr_map_apply (opens_op_eq (f ≫ g) f') x

theorem presheafOfModules_map_comp_id {T : TopCat.{u}} {R : TopCat.Presheaf RingCat.{u} T}
    (P : PresheafOfModules R) {U V : (Opens T)ᵒᵖ} (f : U ⟶ V) (g : V ⟶ U)
    (x : P.obj U) :
    P.map g (P.map f x) = x := by
  rw [← PresheafOfModules.map_comp_apply]
  exact (P.congr_map_apply (opens_op_eq (f ≫ g) (𝟙 U)) x).trans (by simp; rfl)

/-- The thickened sheaf of `Q`, read on `|𝒟.C_A|`. -/
def solutionSheaf : TopCat.Sheaf CommRingCat.{u} 𝒟.C_A.toScheme :=
  (TopCat.Sheaf.pushforward CommRingCat.{u} Q.baseIso.inv).obj Q.X'.sheaf

/-- The reduction `𝒪_{X'} ⟶ 𝒪_{C_A}` read on `|𝒟.C_A|`. -/
def solutionReduction : solutionSheaf Q ⟶ 𝒟.C_A.toScheme.sheaf where
  hom := Q.thickenedReduction

/-- The closed inclusion of `𝒟.C_A` into `(|C_A|, 𝒪_{X'})`. -/
def solutionInclusion :
    𝒟.C_A.toScheme.toSheafedSpace ⟶
      Stacks.Thickenings.thickenedSpace 𝒟.C_A.toScheme (solutionSheaf Q) :=
  InducedCategory.homMk { base := 𝟙 (𝒟.C_A.toScheme : TopCat), c := Q.thickenedReduction }

/-- Isomorphism `Q.X' ≅ (|C_A|, 𝒪_{X'})` of sheafed spaces. -/
def solutionSheafedIso :
    Q.X' ≅ Stacks.Thickenings.thickenedSpace 𝒟.C_A.toScheme (solutionSheaf Q) :=
  SheafedSpace.isoMk (PresheafedSpace.isoOfComponents Q.baseIso.symm (Iso.refl _))

set_option backward.isDefEq.respectTransparency false in
theorem i_comp_solutionSheafedIso :
    Q.i ≫ (solutionSheafedIso Q).hom = solutionInclusion Q := by
  apply SheafedSpace.ext _ _ Q.baseIso.hom_inv_id
  refine NatTrans.ext (funext fun U => ?_)
  rw [NatTrans.comp_app]
  change (𝟙 _ ≫ Q.i.hom.c.app _) ≫ 𝒟.C_A.toScheme.presheaf.map _ = Q.thickenedReduction.app U
  rw [Category.id_comp]
  have heq : Q.thickenedReduction.app U =
      Q.i.hom.c.app ((Opens.map Q.baseIso.inv).op.obj U) ≫
        𝒟.C_A.toScheme.presheaf.map (Q.roundTripHom U) := by
    ext x; exact Q.thickenedReduction_app U x
  rw [heq]
  exact congrArg (fun f => Q.i.hom.c.app ((Opens.map Q.baseIso.inv).op.obj U) ≫
    𝒟.C_A.toScheme.presheaf.map f) (opens_op_eq _ _)

/-- The morphism to `(constCurve D A')`, read on `(|C_A|, 𝒪_{X'})`. -/
def solutionToBase :
    Stacks.Thickenings.thickenedSpace 𝒟.C_A.toScheme (solutionSheaf Q) ⟶
      (constCurve D A').toScheme.toSheafedSpace :=
  (solutionSheafedIso Q).inv ≫ Q.f'

theorem solutionInclusion_comp_toBase :
    solutionInclusion Q ≫ solutionToBase Q =
      (𝒟.cover.toHom ≫ baseThickening E D).toLRSHom.toShHom := by
  rw [solutionToBase, ← i_comp_solutionSheafedIso, Category.assoc, Iso.hom_inv_id_assoc]
  exact Q.comm

abbrev solutionAscendHom (U : (Opens 𝒟.C_A.toScheme.carrier)ᵒᵖ) :
    U ⟶ (Opens.map Q.baseIso.hom).op.obj ((Opens.map Q.baseIso.inv).op.obj U) :=
  eqToHom (congrArg op (Q.opens_roundTrip U.unop).symm)

set_option backward.isDefEq.respectTransparency false in
def solutionKernelInclusion (U : (Opens 𝒟.C_A.toScheme.carrier)ᵒᵖ) :
    (pulledIdeal E 𝒟).val.obj U →+ (solutionSheaf Q).presheaf.obj U :=
  ((Q.idealInclusion.val.app ((Opens.map Q.baseIso.inv).op.obj U)).hom.toAddMonoidHom).comp
    ((pulledIdeal E 𝒟).val.map (solutionAscendHom Q U)).hom.toAddMonoidHom

theorem solutionKernelInclusion_naturality {U V : (Opens 𝒟.C_A.toScheme.carrier)ᵒᵖ} (g : U ⟶ V)
    (x : (pulledIdeal E 𝒟).val.obj U) :
    solutionKernelInclusion Q V ((pulledIdeal E 𝒟).val.map g x) =
      (solutionSheaf Q).presheaf.map g (solutionKernelInclusion Q U x) := by
  change Q.incl _ = (Q.X'.presheaf.map ((Opens.map Q.baseIso.inv).op.map g)).hom (Q.incl _)
  rw [← Q.incl_naturality]
  refine congrArg Q.incl ?_
  exact presheafOfModules_map_comp_eq (pulledIdeal E 𝒟).val g (solutionAscendHom Q V)
    (solutionAscendHom Q U ≫ (Opens.map Q.baseIso.hom).op.map ((Opens.map Q.baseIso.inv).op.map g))
    x |>.trans
    (presheafOfModules_map_comp_eq (pulledIdeal E 𝒟).val (solutionAscendHom Q U)
      ((Opens.map Q.baseIso.hom).op.map ((Opens.map Q.baseIso.inv).op.map g))
      (solutionAscendHom Q U ≫
        (Opens.map Q.baseIso.hom).op.map ((Opens.map Q.baseIso.inv).op.map g)) x).symm

set_option backward.isDefEq.respectTransparency false in
theorem solutionKernelInclusion_mem_kernel (U : (Opens 𝒟.C_A.toScheme.carrier)ᵒᵖ)
    (x : (pulledIdeal E 𝒟).val.obj U) :
    (solutionReduction Q).hom.app U (solutionKernelInclusion Q U x) = 0 := by
  change (Q.thickenedReduction.app U).hom (Q.incl _) = 0
  rw [Q.thickenedReduction_app]
  change (𝒟.C_A.toScheme.presheaf.map (Q.roundTripHom U)).hom (Q.reduction (Q.incl _)) = 0
  rw [Q.reduction_incl]
  exact map_zero _

theorem solutionKernelInclusion_square_zero (U : (Opens 𝒟.C_A.toScheme.carrier)ᵒᵖ)
    (x y : (pulledIdeal E 𝒟).val.obj U) :
    solutionKernelInclusion Q U x * solutionKernelInclusion Q U y = 0 :=
  Q.incl_mul_incl _ _

theorem solutionKernelInclusion_exact (U : (Opens 𝒟.C_A.toScheme.carrier)ᵒᵖ)
    (a : (solutionSheaf Q).presheaf.obj U) (ha : (solutionReduction Q).hom.app U a = 0) :
    ∃! x, solutionKernelInclusion Q U x = a := by
  have h0 := Q.comorphism_eq_zero_of_thickenedReduction_eq_zero a ha
  obtain ⟨g, hg⟩ := Q.exists_incl a h0
  refine ⟨(pulledIdeal E 𝒟).val.map (Q.roundTripHom U) g, ?_, ?_⟩
  · refine (congrArg Q.incl ?_).trans hg
    exact presheafOfModules_map_comp_id (pulledIdeal E 𝒟).val (Q.roundTripHom U)
      (solutionAscendHom Q U) g
  · intro y hy
    have hy' : Q.incl ((pulledIdeal E 𝒟).val.map (solutionAscendHom Q U) y) = Q.incl g :=
      hy.trans hg.symm
    have heq := Q.incl_injective hy'
    have hround : (pulledIdeal E 𝒟).val.map (Q.roundTripHom U)
        ((pulledIdeal E 𝒟).val.map (solutionAscendHom Q U) y) = y :=
      presheafOfModules_map_comp_id (pulledIdeal E 𝒟).val (solutionAscendHom Q U)
        (Q.roundTripHom U) y
    exact hround.symm.trans (congrArg ((pulledIdeal E 𝒟).val.map (Q.roundTripHom U)) heq)

theorem solutionKernelInclusion_smul (U : (Opens 𝒟.C_A.toScheme.carrier)ᵒᵖ)
    (a : (solutionSheaf Q).presheaf.obj U) (x : (pulledIdeal E 𝒟).val.obj U) :
    solutionKernelInclusion Q U
      ((((pulledIdeal E 𝒟).val.obj U).smul ((solutionReduction Q).hom.app U a)).asHom.hom x) =
      a * solutionKernelInclusion Q U x := by
  have hc : 𝒟.C_A.toScheme.ringCatSheaf.obj.map (solutionAscendHom Q U)
      ((solutionReduction Q).hom.app U a) =
      Q.i.hom.c.app ((Opens.map Q.baseIso.inv).op.obj U) a := by
    change (𝒟.C_A.toScheme.presheaf.map (solutionAscendHom Q U)).hom
      ((Q.thickenedReduction.app U).hom a) = _
    refine (congrArg _ (Q.thickenedReduction_app U a)).trans ?_
    change ((𝒟.C_A.toScheme.presheaf.map (Q.roundTripHom U) ≫
      𝒟.C_A.toScheme.presheaf.map (solutionAscendHom Q U))).hom _ = _
    rw [← 𝒟.C_A.toScheme.presheaf.map_comp,
      opens_op_eq (Q.roundTripHom U ≫ solutionAscendHom Q U) (𝟙 _),
      𝒟.C_A.toScheme.presheaf.map_id]
    rfl
  change Q.incl _ = (show Q.X'.presheaf.obj ((Opens.map Q.baseIso.inv).op.obj U) from a) *
    Q.incl _
  refine Eq.trans (congrArg Q.incl ?_) (Q.mul_incl _ _).symm
  exact ((pulledIdeal E 𝒟).val.map_smul (solutionAscendHom Q U)
    ((solutionReduction Q).hom.app U a) x).trans (congrArg (· • _) hc)

/-- The `Stacks.Thickenings.SquareZeroExtension` realizing `Q`. -/
def solutionSquareZeroExtension :
    Stacks.Thickenings.SquareZeroExtension (𝒟.cover.toHom ≫ baseThickening E D) where
  A := solutionSheaf Q
  π := solutionReduction Q
  locallySurjective_π := Q.isLocallySurjective_thickenedReduction
  inclusion := solutionInclusion Q
  inclusion_base := rfl
  inclusion_sheaf := HEq.rfl
  toBase := solutionToBase Q
  over_base := solutionInclusion_comp_toBase Q
  I := pulledIdeal E 𝒟
  quasicoherent := isQuasicoherent_pulledIdeal E 𝒟
  ι := solutionKernelInclusion Q
  naturality := solutionKernelInclusion_naturality Q
  mem_kernel := solutionKernelInclusion_mem_kernel Q
  exact_kernel := solutionKernelInclusion_exact Q
  smul_lift := solutionKernelInclusion_smul Q
  square_zero := solutionKernelInclusion_square_zero Q

/-- Any open subset of `squareZeroExtensionScheme` matching an affine open of `X` is affine. -/
theorem isAffineOpen_of_thickened {X S : Scheme.{u}} {f : X ⟶ S}
    (sq : Stacks.Thickenings.SquareZeroExtension f)
    (hchart : ∀ (U : X.Opens), IsAffineOpen U →
      IsIso (Stacks.Thickenings.thickenedAffineChartToSpec sq U))
    (U : X.Opens) (hU : IsAffineOpen U)
    (U' : (Stacks.Thickenings.squareZeroExtensionScheme sq hchart).Opens)
    (hUU' : (U' : Set (Stacks.Thickenings.squareZeroExtensionScheme sq hchart)) = (U : Set X)) :
    IsAffineOpen U' := by
  change IsAffine U'.toScheme
  let e : U'.toScheme.toLocallyRingedSpace ≅ Stacks.Thickenings.thickenedAffineChart sq U :=
    LocallyRingedSpace.isoOfSheafedSpaceIso
      (SheafedSpace.isoMk (PresheafedSpace.isoOfComponents
        (TopCat.isoOfHomeo (Homeomorph.setCongr hUU'))
        (NatIso.ofComponents (fun W => eqToIso (congrArg sq.A.presheaf.obj (congrArg Opposite.op (by
          ext x
          exact ⟨fun ⟨y, hy, hxy⟩ => ⟨⟨y.1, hUU'.le y.2⟩, hy, hxy⟩,
            fun ⟨z, hz, hzx⟩ => ⟨⟨z.1, hUU'.symm.le z.2⟩, hz, hzx⟩⟩))))
          (fun {_ _} _ => by
            erw [eqToIso.hom, eqToIso.hom, ← eqToHom_map sq.A.presheaf,
              ← eqToHom_map sq.A.presheaf]
            show sq.A.presheaf.map _ ≫ sq.A.presheaf.map _ =
              sq.A.presheaf.map _ ≫ sq.A.presheaf.map _
            erw [← Functor.map_comp, ← Functor.map_comp]
            exact congrArg sq.A.presheaf.map (opens_op_eq _ _)
            all_goals exact congrArg Opposite.op (by
              ext x
              exact ⟨fun ⟨y, hy, hxy⟩ => ⟨⟨y.1, hUU'.le y.2⟩, hy, hxy⟩,
                fun ⟨z, hz, hzx⟩ => ⟨⟨z.1, hUU'.symm.le z.2⟩, hz, hzx⟩⟩)))))
  have hisoLRS : IsIso (LocallyRingedSpace.toΓSpec U'.toScheme.toLocallyRingedSpace) := by
    have hisoC : IsIso (LocallyRingedSpace.toΓSpec (Stacks.Thickenings.thickenedAffineChart sq U)) :=
      hchart U hU
    have hnat := AlgebraicGeometry.ΓSpec.locallyRingedSpaceAdjunction.unit.naturality e.inv
    have hspec_iso :
        IsIso (Spec.toLocallyRingedSpace.map (LocallyRingedSpace.Γ.map e.inv.op).op) :=
      Functor.map_isIso Spec.toLocallyRingedSpace _
    have heq : LocallyRingedSpace.toΓSpec U'.toScheme.toLocallyRingedSpace =
        e.hom ≫ Stacks.Thickenings.thickenedAffineChartToSpec sq U ≫
          Spec.toLocallyRingedSpace.map (LocallyRingedSpace.Γ.map e.inv.op).op := by
      have h0 : LocallyRingedSpace.toΓSpec U'.toScheme.toLocallyRingedSpace =
          e.hom ≫ e.inv ≫ LocallyRingedSpace.toΓSpec U'.toScheme.toLocallyRingedSpace := by
        rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
      exact h0.trans (congrArg (e.hom ≫ ·) hnat)
    rw [heq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hisoC hspec_iso)
  have hisoSch : IsIso (Scheme.forgetToLocallyRingedSpace.map U'.toScheme.toSpecΓ) := hisoLRS
  exact ⟨isIso_of_reflects_iso U'.toScheme.toSpecΓ Scheme.forgetToLocallyRingedSpace⟩

/-- A `CommRingCat` morphism out of a prime of an Artinian local ring `A'` to a field `K`
factors through `aug' : A' →ₐ[k] k`. -/
theorem ringHom_eq_of_isLocalArtinian {k A' K : Type u} [Field k] [CommRing A'] [Algebra k A']
    [IsLocalRing A'] [IsArtinianRing A'] (aug' : A' →ₐ[k] k) [Field K] (φ : A' →+* K) :
    ∃ ψ : k →+* K, φ = ψ.comp aug'.toRingHom := by
  have hker : RingHom.ker aug'.toRingHom ≤ RingHom.ker φ := by
    have hmax : RingHom.ker aug'.toRingHom = IsLocalRing.maximalIdeal A' := by
      have hsurj : Function.Surjective aug'.toRingHom := fun c => ⟨algebraMap k A' c, aug'.commutes c⟩
      exact IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hsurj)
    have hnil : ∃ N : ℕ, (IsLocalRing.maximalIdeal A') ^ N = ⊥ :=
      (@IsArtinianRing.isNilpotent_jacobson_bot A' _ _).imp fun N hN => by
        rwa [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hN
    obtain ⟨N, hN⟩ := hnil
    intro a ha
    rw [hmax] at ha
    have haN : a ^ N = 0 := Ideal.mem_bot.mp (hN ▸ Ideal.pow_mem_pow ha N)
    rw [RingHom.mem_ker]
    exact eq_zero_of_pow_eq_zero (by rw [← map_pow, haN, map_zero])
  have hsurj : Function.Surjective aug'.toRingHom := fun c => ⟨algebraMap k A' c, aug'.commutes c⟩
  let q := Ideal.quotientKerAlgEquivOfSurjective (f := aug') hsurj
  let ψ : k →+* K := (Ideal.Quotient.lift (RingHom.ker aug'.toRingHom) φ hker).comp
    q.symm.toAlgHom.toRingHom
  refine ⟨ψ, RingHom.ext fun a => ?_⟩
  change φ a = (Ideal.Quotient.lift (RingHom.ker aug'.toRingHom) φ hker) (q.symm (aug' a))
  have hq : q.symm (aug' a) = Ideal.Quotient.mk (RingHom.ker aug'.toRingHom) a := by
    apply q.injective
    rw [q.apply_symm_apply]
    rfl
  rw [hq]
  rfl

/-- Every `Spec (.of A')` has a single topological point (the maximal ideal), so any open set
containing a point equals `⊤`. -/
theorem opens_eq_top_of_nonempty_isLocalArtinian {A' : Type u} [CommRing A'] [IsLocalRing A']
    [IsArtinianRing A'] (V : (Spec (.of A')).Opens)
    (hV : (V : Set (Spec (.of A'))).Nonempty) : V = ⊤ := by
  ext p
  simp only [Opens.coe_top, Set.mem_univ, iff_true]
  obtain ⟨q, hq⟩ := hV
  have hmaxp : p.asIdeal = IsLocalRing.maximalIdeal A' :=
    IsLocalRing.eq_maximalIdeal ((IsArtinianRing.isPrime_iff_isMaximal p.asIdeal).mp p.isPrime)
  have hmaxq : q.asIdeal = IsLocalRing.maximalIdeal A' :=
    IsLocalRing.eq_maximalIdeal ((IsArtinianRing.isPrime_iff_isMaximal q.asIdeal).mp q.isPrime)
  have hpq : p = q := PrimeSpectrum.ext (hmaxp.trans hmaxq.symm)
  rwa [hpq]

set_option backward.isDefEq.respectTransparency false in
/-- Every `DeformationSolution` over `baseThickening E D` lifts `𝒟` to a `LiftOfDeformation`. -/
theorem exists_lift_of_solution :
    ∃ L : LiftOfDeformation π E 𝒟, Isomorphic L.toSolution Q := by
  let sq := solutionSquareZeroExtension Q
  let hchart := fun U hU => Stacks.Thickenings.squareZero_affineChartToSpec_isIso sq U hU
  let X' : Scheme.{u} := Stacks.Thickenings.squareZeroExtensionScheme sq hchart
  let i' : 𝒟.C_A.toScheme ⟶ X' := Stacks.Thickenings.squareZeroExtensionImmersion sq hchart
  let f' : X' ⟶ (constCurve D A').toScheme :=
    Stacks.Thickenings.squareZeroExtensionToBase sq hchart
  have comm_scheme : i' ≫ f' = 𝒟.cover.toHom ≫ baseThickening E D :=
    Stacks.Thickenings.squareZeroExtensionImmersion_comp_toBase sq hchart
  have hi_cl : IsClosedImmersion i' :=
    Stacks.Thickenings.squareZeroExtensionImmersion_isClosedImmersion sq hchart
  have hi_sq : i'.ker ^ 2 = ⊥ :=
    Stacks.Thickenings.squareZeroExtensionImmersion_ker_sq sq hchart
  have hiS : Stacks.Thickenings.IsFirstOrderThickening i' := ⟨hi_cl, hi_sq⟩
  have hi : AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening i'.toLRSHom.toShHom :=
    @Stacks.Thickenings.isFirstOrderThickening_toShHom _ _ i' hi_cl hi_sq
  have ht := isFirstOrderThickening_sh_baseThickening E D
  have commRS : i'.toLRSHom.toShHom ≫ f'.toLRSHom.toShHom =
      𝒟.cover.toHom.toLRSHom.toShHom ≫ (baseThickening E D).toLRSHom.toShHom :=
    congrArg (fun m => m.toLRSHom.toShHom) comm_scheme
  let e : X'.toSheafedSpace ≅ Q.X' := (solutionSheafedIso Q).symm
  have th0 : i'.toLRSHom.toShHom ≫ e.hom = Q.i := by
    change solutionInclusion Q ≫ (solutionSheafedIso Q).inv = Q.i
    rw [← i_comp_solutionSheafedIso Q, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have bh0 : e.hom ≫ Q.f' = f'.toLRSHom.toShHom := rfl
  have th : Q.i ≫ e.inv = i'.toLRSHom.toShHom := by
    rw [← th0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have bh : e.inv ≫ f'.toLRSHom.toShHom = Q.f' := by
    rw [← bh0, Iso.inv_hom_id_assoc]
  have hQ := @DeformationSolution.isIso_firstOrderIdealMap _ _ _ _ ht
    𝒟.cover.toHom.toLRSHom.toShHom (pulledIdeal E 𝒟) (𝟙 _) inferInstance Q
  have hY : IsIso ((thickeningSquare ht i'.toLRSHom.toShHom f'.toLRSHom.toShHom hi
      commRS).firstOrderIdealMap hi ht).1 :=
    @isIso_firstOrderIdealMap_of_iso _ _ _ _ ht 𝒟.cover.toHom.toLRSHom.toShHom
      _ _ Q.i Q.f' Q.i_firstOrder Q.comm i'.toLRSHom.toShHom f'.toLRSHom.toShHom hi commRS
      e.inv inferInstance th bh hQ
  have hc := @MorphismOfThickenings.isIso_conormalSheafMap_of_isIso
    (thickeningSquare ht i'.toLRSHom.toShHom f'.toLRSHom.toShHom hi commRS) hi ht hY
  have hbot := isFirstOrderThickening_baseThickening E D
  have hiso : IsIso (@Stacks.Immersion.immersionConormalSheafMap _ _ _ _ i' (baseThickening E D)
      𝒟.cover.toHom f' (isImmersion_of_isClosedImmersion hi_cl)
      (isImmersion_of_isClosedImmersion hbot.1)
      (Stacks.Immersion.toShHom_square comm_scheme)) := by
    rw [Stacks.Immersion.immersionConormalSheafMap]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _
      (Functor.map_isIso (modulePullback 𝒟.cover.toHom.toLRSHom.toShHom)
        (@Stacks.Immersion.conormalSheafSelfIso _ _ (baseThickening E D)
          (isImmersion_of_isClosedImmersion hbot.1)).inv)
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hc
        (Iso.isIso_hom (@Stacks.Immersion.conormalSheafSelfIso _ _ i'
          (isImmersion_of_isClosedImmersion hi_cl))))
  have hcov_pb_flat := @Stacks.Thickenings.flat_and_isPullback_of_isIso_immersionConormalSheafMap
    _ _ _ _ i' (baseThickening E D) hi_cl hbot.1 𝒟.cover.toHom f' comm_scheme 𝒟.cover.flat
    hi_sq hbot.2 hiso
  have hflat_f' : Flat f' := hcov_pb_flat.1
  have hpb_f' : IsPullback i' 𝒟.cover.toHom f' (baseThickening E D) := hcov_pb_flat.2
  have hpb_str : IsPullback i' 𝒟.C_A.str (f' ≫ (constCurve D A').str)
      (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) := by
    rw [← 𝒟.cover.over]
    exact hpb_f'.paste_vert (isPullback_baseThickening E D)
  have htD_cl : IsClosedImmersion (baseThickening E D) := hbot.1
  have hnoeth_A' : IsNoetherianRing A' := inferInstance
  have hnoeth_specA' : IsLocallyNoetherian (Spec (.of A')) := inferInstance
  have hlft_DA' : LocallyOfFiniteType (constCurve D A').str := inferInstance
  have hnoeth_DA' : IsLocallyNoetherian (constCurve D A').toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (constCurve D A').str
  have hfin_f' : IsFinite f' := by
    rw [show IsFinite f' ↔ targetAffineLocally (affineAnd RingHom.Finite) f' from
        congr($(HasAffineProperty.eq_targetAffineLocally @IsFinite) f').to_iff,
      targetAffineLocally_affineAnd_iff RingHom.finite_respectsIso]
    intro V hV
    have hV₀ : IsAffineOpen (baseThickening E D ⁻¹ᵁ V) :=
      hV.preimage (baseThickening E D)
    have hU₀ : IsAffineOpen (𝒟.cover.toHom ⁻¹ᵁ (baseThickening E D ⁻¹ᵁ V)) :=
      hV₀.preimage 𝒟.cover.toHom
    let U₀ : 𝒟.C_A.toScheme.Opens := 𝒟.cover.toHom ⁻¹ᵁ (baseThickening E D ⁻¹ᵁ V)
    have hpre_eq : (f' ⁻¹ᵁ V : Set X') = (U₀ : Set 𝒟.C_A.toScheme) := by
      have hi_base : ∀ x : 𝒟.C_A.toScheme, i'.base x = x := fun _ => rfl
      ext x
      change f'.base x ∈ V ↔ x ∈ U₀
      rw [← hi_base x]
      change (i' ≫ f').base x ∈ V ↔ _
      rw [comm_scheme]
      rfl
    have haff_pre : IsAffineOpen (f' ⁻¹ᵁ V) :=
      isAffineOpen_of_thickened sq hchart U₀ hU₀ (f' ⁻¹ᵁ V) hpre_eq
    refine ⟨haff_pre, ?_⟩
    have hcon_eq := @Stacks.Thickenings.ideal_eq_and_flat_of_isIso_immersionConormalSheafMap
      _ _ _ _ i' (baseThickening E D) hi_cl htD_cl 𝒟.cover.toHom f' comm_scheme 𝒟.cover.flat
      hi_sq hbot.2 hiso V hV (f' ⁻¹ᵁ V) haff_pre le_rfl
    have hJfg : ((baseThickening E D).ker.ideal ⟨V, hV⟩).FG :=
      (IsLocallyNoetherian.component_noetherian ⟨V, hV⟩).noetherian _
    have hc_fin_raw : (𝒟.cover.toHom.app (baseThickening E D ⁻¹ᵁ V)).hom.Finite := by
      have hfin_cov : targetAffineLocally (affineAnd RingHom.Finite) 𝒟.cover.toHom :=
        congr($(HasAffineProperty.eq_targetAffineLocally @IsFinite) 𝒟.cover.toHom).mp
          𝒟.cover.finite
      exact ((targetAffineLocally_affineAnd_iff RingHom.finite_respectsIso 𝒟.cover.toHom).mp
        hfin_cov (baseThickening E D ⁻¹ᵁ V) hV₀).2
    have hpre_u : 𝒟.cover.toHom ⁻¹ᵁ (baseThickening E D ⁻¹ᵁ V) = i' ⁻¹ᵁ (f' ⁻¹ᵁ V) := by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, comm_scheme]
    have hc_fin : (𝒟.cover.toHom.appLE (baseThickening E D ⁻¹ᵁ V) (i' ⁻¹ᵁ (f' ⁻¹ᵁ V))
        hpre_u.ge).hom.Finite := by
      rw [Scheme.Hom.appLE]
      change ((𝒟.C_A.toScheme.presheaf.map (homOfLE hpre_u.ge).op).hom.comp
        (𝒟.cover.toHom.app (baseThickening E D ⁻¹ᵁ V)).hom).Finite
      have hiso_map : IsIso (𝒟.C_A.toScheme.presheaf.map (homOfLE hpre_u.ge).op) := by
        rw [show (homOfLE hpre_u.ge : i' ⁻¹ᵁ (f' ⁻¹ᵁ V) ⟶ _).op =
            (eqToHom hpre_u.symm).op from opens_op_eq _ _]
        infer_instance
      exact RingHom.Finite.comp
        (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2)
        hc_fin_raw
    have hi_surj : Function.Surjective (i'.app (f' ⁻¹ᵁ V)).hom :=
      Scheme.Hom.app_surjective i' (f' ⁻¹ᵁ V) haff_pre
    have hj_surj : Function.Surjective ((baseThickening E D).app V).hom :=
      Scheme.Hom.app_surjective (baseThickening E D) V hV
    have hkerI : RingHom.ker (i'.app (f' ⁻¹ᵁ V)).hom = i'.ker.ideal ⟨f' ⁻¹ᵁ V, haff_pre⟩ :=
      (Scheme.Hom.ker_apply i' ⟨f' ⁻¹ᵁ V, haff_pre⟩).symm
    have hkerJ : RingHom.ker ((baseThickening E D).app V).hom =
        (baseThickening E D).ker.ideal ⟨V, hV⟩ :=
      (Scheme.Hom.ker_apply (baseThickening E D) ⟨V, hV⟩).symm
    exact ringHom_finite_of_squareZero_ideal_map (f'.app V).hom (i'.app (f' ⁻¹ᵁ V)).hom
      ((baseThickening E D).app V).hom
      (𝒟.cover.toHom.appLE (baseThickening E D ⁻¹ᵁ V) (i' ⁻¹ᵁ (f' ⁻¹ᵁ V)) hpre_u.ge).hom
      (fun r => by
        have hm : f'.app V ≫ i'.app (f' ⁻¹ᵁ V) =
            (baseThickening E D).app V ≫ 𝒟.cover.toHom.appLE (baseThickening E D ⁻¹ᵁ V)
              (i' ⁻¹ᵁ (f' ⁻¹ᵁ V)) hpre_u.ge := by
          rw [Scheme.Hom.appLE, ← Category.assoc]
          change (i' ≫ f').app V =
            (𝒟.cover.toHom ≫ baseThickening E D).app V ≫
              𝒟.C_A.toScheme.presheaf.map (homOfLE hpre_u.ge).op
          rw [Scheme.Hom.congr_app comm_scheme V]
          exact congrArg (_ ≫ 𝒟.C_A.toScheme.presheaf.map ·) (opens_op_eq _ _)
        exact congrArg (fun m : CommRingCat.of _ ⟶ CommRingCat.of _ => m.hom r) hm)
      hi_surj hj_surj (Stacks.Thickenings.ker_app_sq_eq_bot i' hi_sq (f' ⁻¹ᵁ V))
      (by
        rw [hkerI, hkerJ]
        have h1 := hcon_eq.1
        rwa [Scheme.Hom.appLE_preimage_self] at h1)
      (by rwa [hkerJ]) hc_fin
  have hlfp_f' : LocallyOfFinitePresentation f' := inferInstance
  have hprop_f' : IsProper f' := inferInstance
  let p' : X' ⟶ Spec (.of A') := f' ≫ (constCurve D A').str
  have hflat_p' : Flat p' := MorphismProperty.comp_mem _ f' _ hflat_f' inferInstance
  have hlfp_p' : LocallyOfFinitePresentation p' :=
    MorphismProperty.comp_mem _ f' _ hlfp_f' inferInstance
  have hprop_p' : IsProper p' :=
    MorphismProperty.comp_mem _ f' _ hprop_f' inferInstance
  -- Reduction pullback C ⟶ X' over Spec k ⟶ Spec A'
  let cToA : C.toScheme ⟶ 𝒟.C_A.toScheme :=
    𝒟.redIso.inv ≫ pullback.snd (reductionPoint E.aug) 𝒟.C_A.str
  have hpb_cToA : IsPullback cToA C.str 𝒟.C_A.str (reductionPoint E.aug) := by
    have hpb0 := (IsPullback.of_hasPullback (reductionPoint E.aug) 𝒟.C_A.str).flip
    have hst : C.str = 𝒟.redIso.inv ≫ (𝒟.C_A.fibre (reductionPoint E.aug)).str := by
      rw [← 𝒟.redIso_str, ← Category.assoc, 𝒟.redIso.inv_hom_id, Category.id_comp]
    exact IsPullback.of_iso hpb0 𝒟.redIso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by dsimp [cToA]; simp)
      (by rw [hst]; simp; rfl)
      (by simp) (by simp)
  let cToX' : C.toScheme ⟶ X' := cToA ≫ i'
  have hpb_red : IsPullback cToX' C.str p' (reductionPoint E.aug') := by
    have hcomp_red : reductionPoint E.aug ≫ Spec.map (CommRingCat.ofHom E.proj.toRingHom) =
        reductionPoint E.aug' := by
      rw [reductionPoint, reductionPoint, ← Spec.map_comp]
      congr 1; ext x; exact RingHom.congr_fun (congrArg AlgHom.toRingHom E.comp_aug) x
    rw [← hcomp_red]
    exact hpb_cToA.paste_horiz hpb_str
  have hcl_red : IsClosedImmersion (reductionPoint E.aug') :=
    IsClosedImmersion.spec_of_surjective _ (fun c => ⟨algebraMap k A' c, E.aug'.commutes c⟩)
  have hcl_cToX' : IsClosedImmersion cToX' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb_red.flip hcl_red
  have hsurj_red_pt : Surjective (reductionPoint E.aug') := ⟨fun q => by
    refine ⟨default, PrimeSpectrum.ext ?_⟩
    have hq_max := IsArtinianRing.isMaximal_of_isPrime q.asIdeal
    have h0_max := IsArtinianRing.isMaximal_of_isPrime ((reductionPoint E.aug').base default).asIdeal
    exact (@IsLocalRing.eq_maximalIdeal A' _ _ _ h0_max).trans
      (@IsLocalRing.eq_maximalIdeal A' _ _ _ hq_max).symm⟩
  have hsurj_cToX' : Surjective cToX' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb_red.flip hsurj_red_pt
  have hpb_fiber (s : Spec (.of A')) :
      ∃ (ψ : k →+* (Spec (.of A')).residueField s),
        IsPullback
          (pullback.snd (Spec.map (CommRingCat.ofHom ψ)) C.str ≫ cToX')
          (pullback.fst (Spec.map (CommRingCat.ofHom ψ)) C.str)
          p' ((Spec (.of A')).fromSpecResidueField s) := by
    obtain ⟨φ, hφ⟩ := Spec.map_surjective ((Spec (.of A')).fromSpecResidueField s)
    obtain ⟨ψ, hψ⟩ := ringHom_eq_of_isLocalArtinian E.aug' φ.hom
    have hfac : (Spec (.of A')).fromSpecResidueField s =
        Spec.map (CommRingCat.ofHom ψ) ≫ reductionPoint E.aug' := by
      rw [← hφ, reductionPoint, ← Spec.map_comp]
      congr 1; ext a; exact RingHom.congr_fun hψ a
    refine ⟨ψ, ?_⟩
    rw [hfac]
    exact ((IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom ψ)) C.str).flip).paste_horiz
      hpb_red
  have hsmooth_p' : Smooth p' := by
    refine Smooth.of_smooth_fiberToSpecResidueField p' fun s => ?_
    obtain ⟨ψ, hpb⟩ := hpb_fiber s
    let isoFiber : pullback (Spec.map (CommRingCat.ofHom ψ)) C.str ≅ p'.fiber s := hpb.isoPullback
    have hinv : isoFiber.inv ≫ pullback.fst (Spec.map (CommRingCat.ofHom ψ)) C.str =
        p'.fiberToSpecResidueField s := by
      rw [Iso.inv_comp_eq]
      exact hpb.isoPullback_hom_snd.symm
    have hsmBase : Smooth (pullback.fst (Spec.map (CommRingCat.ofHom ψ)) C.str) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := @Smooth) (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom ψ)) C.str).flip
        C.smoothRelDim.smooth
    have hsmRI : MorphismProperty.RespectsIso (@Smooth.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    rw [← hinv]
    exact (MorphismProperty.cancel_left_of_respectsIso (@Smooth.{u})
      isoFiber.inv (pullback.fst (Spec.map (CommRingCat.ofHom ψ)) C.str)).mpr hsmBase
  -- Relative dimension 1 of p'
  have hsmoothRelDim_p' : SmoothOfRelativeDimension 1 p' := by
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hU, V, hV, hxV, hVU, hst⟩ := AlgebraicGeometry.Smooth.exists_isStandardSmooth p' x
    have hUtop : U = ⊤ :=
      opens_eq_top_of_nonempty_isLocalArtinian U ⟨p'.base x, hVU hxV⟩
    subst hUtop
    refine ⟨⊤, isAffineOpen_top _, V, hV, hxV, le_top, ?_⟩
    obtain ⟨xC, hxC⟩ := hsurj_cToX'.surj x
    have hxCV : xC ∈ cToX' ⁻¹ᵁ V := by change cToX'.base xC ∈ V; rw [hxC]; exact hxV
    have hVk : IsAffineOpen (cToX' ⁻¹ᵁ V) := hV.preimage cToX'
    obtain ⟨U₁, hU₁, W₁, hW₁, hxW₁, hWU₁, hst₁⟩ :=
      C.smoothRelDim.exists_isStandardSmoothOfRelativeDimension xC
    have hU₁top : U₁ = ⊤ := by
      ext p
      simp only [Opens.coe_top, Set.mem_univ, iff_true]
      have hpq : p = C.str.base xC := Subsingleton.elim p (C.str.base xC)
      rw [hpq]
      exact hWU₁ hxW₁
    subst hU₁top
    have hpush0 : CategoryTheory.IsPushout
        (p'.appLE ⊤ V le_top)
        ((reductionPoint E.aug').appLE ⊤ ⊤ le_top)
        (cToX'.appLE V (cToX' ⁻¹ᵁ V ⊓ C.str ⁻¹ᵁ ⊤) inf_le_left)
        (C.str.appLE ⊤ (cToX' ⁻¹ᵁ V ⊓ C.str ⁻¹ᵁ ⊤) inf_le_right) :=
      (isIso_pushoutSection_iff hpb_red (le_top) (le_top) rfl).mp
        (isIso_pushoutSection_of_isAffineOpen hpb_red (le_top) (le_top) rfl
          (isAffineOpen_top _) (isAffineOpen_top _) hV)
    have hinf_eq : cToX' ⁻¹ᵁ V ⊓ C.str ⁻¹ᵁ ⊤ = cToX' ⁻¹ᵁ V := by ext z; simp
    let e4 : Γ(C.toScheme, cToX' ⁻¹ᵁ V) ≅ Γ(C.toScheme, cToX' ⁻¹ᵁ V ⊓ C.str ⁻¹ᵁ ⊤) :=
      C.toScheme.presheaf.mapIso (eqToIso hinf_eq).op
    let pA'R : A' →+* Γ(X', V) := ((Scheme.ΓSpecIso (.of A')).inv ≫ p'.appLE ⊤ V le_top).hom
    let pkCV : k →+* Γ(C.toScheme, cToX' ⁻¹ᵁ V) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ (cToX' ⁻¹ᵁ V) le_top).hom
    let pRCV : Γ(X', V) →+* Γ(C.toScheme, cToX' ⁻¹ᵁ V) := (cToX'.appLE V (cToX' ⁻¹ᵁ V) le_rfl).hom
    have hpushCat : CategoryTheory.IsPushout
        (CommRingCat.ofHom pA'R) (CommRingCat.ofHom E.aug'.toRingHom)
        (CommRingCat.ofHom pRCV) (CommRingCat.ofHom pkCV) := by
      refine hpush0.of_iso' (Scheme.ΓSpecIso (.of A')).symm (Iso.refl _)
        (Scheme.ΓSpecIso (.of k)).symm e4 ?_ ?_ ?_ ?_
      · rw [Iso.refl_hom, Category.comp_id]; rfl
      · have happ : (reductionPoint E.aug').appLE ⊤ ⊤ le_top =
            (reductionPoint E.aug').appTop := by
          rw [Scheme.Hom.appLE]
          change (reductionPoint E.aug').appTop ≫
              (Spec (.of k)).presheaf.map (𝟙 (Opposite.op ⊤)) =
            (reductionPoint E.aug').appTop
          rw [(Spec (.of k)).presheaf.map_id, Category.comp_id]
        rw [Iso.symm_hom, Iso.symm_hom, happ]
        exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom E.aug'.toRingHom)).symm
      · rw [Iso.refl_hom, Category.id_comp]
        dsimp only [e4, pRCV]
        exact (Scheme.Hom.appLE_map _ _ _).symm
      · dsimp only [e4, pkCV]
        rw [Iso.symm_hom]
        change (Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ (cToX' ⁻¹ᵁ V ⊓ C.str ⁻¹ᵁ ⊤)
            inf_le_right =
          ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ (cToX' ⁻¹ᵁ V) le_top) ≫
            C.toScheme.presheaf.map (eqToIso hinf_eq).op.hom
        rw [Category.assoc]
        exact congrArg (_ ≫ ·) (Scheme.Hom.appLE_map _ _ _).symm
    have hNT_V : Nontrivial Γ(X', V) :=
      ((C.toScheme.presheaf.germ (cToX' ⁻¹ᵁ V) xC hxCV).hom.comp pRCV).domain_nontrivial
    have hNT_W₁ : Nontrivial Γ(C.toScheme, W₁) :=
      (C.toScheme.presheaf.germ W₁ xC hxW₁).hom.domain_nontrivial
    let Sx := C.toScheme.presheaf.stalk xC
    have hNT_Sx : Nontrivial Sx := inferInstance
    let algA'k : Algebra A' k := E.aug'.toRingHom.toAlgebra
    let algA'R : Algebra A' Γ(X', V) := pA'R.toAlgebra
    let algkCV : Algebra k Γ(C.toScheme, cToX' ⁻¹ᵁ V) := pkCV.toAlgebra
    let algRCV : Algebra Γ(X', V) Γ(C.toScheme, cToX' ⁻¹ᵁ V) := pRCV.toAlgebra
    let algA'CV : Algebra A' Γ(C.toScheme, cToX' ⁻¹ᵁ V) :=
      (pkCV.comp E.aug'.toRingHom).toAlgebra
    have tower_A'kCV : @IsScalarTower A' k Γ(C.toScheme, cToX' ⁻¹ᵁ V)
        algA'k.toSMul algkCV.toSMul algA'CV.toSMul :=
      @IsScalarTower.of_algebraMap_eq A' k Γ(C.toScheme, cToX' ⁻¹ᵁ V) _ _ _
        algA'k algkCV algA'CV (fun _ => rfl)
    have tower_A'RCV : @IsScalarTower A' Γ(X', V) Γ(C.toScheme, cToX' ⁻¹ᵁ V)
        algA'R.toSMul algRCV.toSMul algA'CV.toSMul :=
      @IsScalarTower.of_algebraMap_eq A' Γ(X', V) Γ(C.toScheme, cToX' ⁻¹ᵁ V) _ _ _
        algA'R algRCV algA'CV (fun a =>
          (congrArg (fun m : CommRingCat.of A' ⟶ CommRingCat.of Γ(C.toScheme, cToX' ⁻¹ᵁ V) =>
            m.hom a) hpushCat.w).symm)
    have hAlgPush := (@CommRingCat.isPushout_iff_isPushout A' k _ _ algA'k
        ↥Γ(X', V) ↥Γ(C.toScheme, cToX' ⁻¹ᵁ V) _ _ algA'R algkCV algRCV algA'CV
        tower_A'RCV tower_A'kCV).mp hpushCat
    let algCVSx : Algebra Γ(C.toScheme, cToX' ⁻¹ᵁ V) Sx :=
      TopCat.Presheaf.algebra_section_stalk C.toScheme.presheaf ⟨xC, hxCV⟩
    let algRSx : Algebra Γ(X', V) Sx :=
      ((C.toScheme.presheaf.germ (cToX' ⁻¹ᵁ V) xC hxCV).hom.comp pRCV).toAlgebra
    let algA'Sx : Algebra A' Sx :=
      (((C.toScheme.presheaf.germ (cToX' ⁻¹ᵁ V) xC hxCV).hom.comp pRCV).comp pA'R).toAlgebra
    let algkSx : Algebra k Sx :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.app ⊤ ≫
        C.toScheme.presheaf.germ ⊤ xC trivial).hom.toAlgebra
    have hgerm_comm (U : C.toScheme.Opens) (hxU : xC ∈ U) :
        ((C.toScheme.presheaf.germ U xC hxU).hom.comp
          ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ U le_top).hom) =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.app ⊤ ≫
          C.toScheme.presheaf.germ ⊤ xC trivial).hom := by
      ext z
      have heq : (Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ U le_top ≫
          C.toScheme.presheaf.germ U xC hxU =
          (Scheme.ΓSpecIso (.of k)).inv ≫ C.str.app ⊤ ≫
            C.toScheme.presheaf.germ ⊤ xC trivial := by
        rw [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
        rfl
      exact congrArg (fun m : CommRingCat.of k ⟶ Sx => m.hom z) heq
    have tower_RCVSx : @IsScalarTower Γ(X', V) Γ(C.toScheme, cToX' ⁻¹ᵁ V) Sx
        algRCV.toSMul algCVSx.toSMul algRSx.toSMul :=
      @IsScalarTower.of_algebraMap_eq Γ(X', V) Γ(C.toScheme, cToX' ⁻¹ᵁ V) Sx _ _ _
        algRCV algCVSx algRSx (fun _ => rfl)
    have tower_kCVSx : @IsScalarTower k Γ(C.toScheme, cToX' ⁻¹ᵁ V) Sx
        algkCV.toSMul algCVSx.toSMul algkSx.toSMul :=
      @IsScalarTower.of_algebraMap_eq k Γ(C.toScheme, cToX' ⁻¹ᵁ V) Sx _ _ _
        algkCV algCVSx algkSx (fun c => (RingHom.congr_fun (hgerm_comm (cToX' ⁻¹ᵁ V) hxCV) c).symm)
    have tower_A'RSx : @IsScalarTower A' Γ(X', V) Sx
        algA'R.toSMul algRSx.toSMul algA'Sx.toSMul :=
      @IsScalarTower.of_algebraMap_eq A' Γ(X', V) Sx _ _ _
        algA'R algRSx algA'Sx (fun _ => rfl)
    have hetCVSx : @Algebra.FormallyEtale Γ(C.toScheme, cToX' ⁻¹ᵁ V) Sx _ _ algCVSx :=
      @Algebra.FormallyEtale.of_isLocalization Γ(C.toScheme, cToX' ⁻¹ᵁ V) Sx _ _
        (hVk.primeIdealOf ⟨xC, hxCV⟩).asIdeal.primeCompl algCVSx
        (hVk.isLocalization_stalk ⟨xC, hxCV⟩)
    let algkW : Algebra k Γ(C.toScheme, W₁) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ W₁ le_top).hom.toAlgebra
    let algWSx : Algebra Γ(C.toScheme, W₁) Sx :=
      TopCat.Presheaf.algebra_section_stalk C.toScheme.presheaf ⟨xC, hxW₁⟩
    have tower_kWSx : @IsScalarTower k Γ(C.toScheme, W₁) Sx
        algkW.toSMul algWSx.toSMul algkSx.toSMul :=
      @IsScalarTower.of_algebraMap_eq k Γ(C.toScheme, W₁) Sx _ _ _
        algkW algWSx algkSx (fun c => (RingHom.congr_fun (hgerm_comm W₁ hxW₁) c).symm)
    have hetWSx : @Algebra.FormallyEtale Γ(C.toScheme, W₁) Sx _ _ algWSx :=
      @Algebra.FormallyEtale.of_isLocalization Γ(C.toScheme, W₁) Sx _ _
        (hW₁.primeIdealOf ⟨xC, hxW₁⟩).asIdeal.primeCompl algWSx
        (hW₁.isLocalization_stalk ⟨xC, hxW₁⟩)
    have hstA' : @Algebra.IsStandardSmooth A' Γ(X', V) _ _ algA'R := by
      rw [← @RingHom.isStandardSmooth_algebraMap A' Γ(X', V) _ _ algA'R]
      exact (RingHom.isStandardSmooth_respectsIso.cancel_left_isIso
        (Scheme.ΓSpecIso (.of A')).inv (p'.appLE ⊤ V le_top)).mpr hst
    have hstW₁ : @Algebra.IsStandardSmoothOfRelativeDimension 1 k Γ(C.toScheme, W₁) _ _ algkW := by
      rw [← @RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1 k Γ(C.toScheme, W₁) _ _ algkW]
      exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.cancel_left_isIso
        (Scheme.ΓSpecIso (.of k)).inv (C.str.appLE ⊤ W₁ le_top)).mpr hst₁
    have hstW₁_sm : @Algebra.IsStandardSmooth k Γ(C.toScheme, W₁) _ _ algkW :=
      @Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 k Γ(C.toScheme, W₁) _ _ algkW
        hstW₁
    have hst1 : @Algebra.IsStandardSmoothOfRelativeDimension 1 A' Γ(X', V) _ _ algA'R :=
      @isStandardSmoothOfRelDim_one_of_fibre_pushout
        A' k Γ(X', V) (Γ(C.toScheme, cToX' ⁻¹ᵁ V)) (Γ(C.toScheme, W₁)) Sx
        _ _ _ _ _ _ hNT_V hNT_W₁ hNT_Sx
        algA'k algA'R algkCV algRCV algA'CV tower_A'kCV tower_A'RCV hAlgPush.symm
        algCVSx algRSx algA'Sx algkSx tower_RCVSx tower_kCVSx tower_A'RSx hetCVSx
        algkW algWSx tower_kWSx hetWSx hstA' hstW₁ hstW₁_sm
    exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.cancel_left_isIso
      (Scheme.ΓSpecIso (.of A')).inv (p'.appLE ⊤ V le_top)).mp
      ((@RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1 A' Γ(X', V) _ _ algA'R).mpr hst1)
  have hconn_p' : GeometricallyConnected p' := by
    rw [GeometricallyConnected.iff_geometricallyConnected_fiber]
    intro s
    obtain ⟨ψ, hpb⟩ := hpb_fiber s
    let isoFiber : pullback (Spec.map (CommRingCat.ofHom ψ)) C.str ≅ p'.fiber s := hpb.isoPullback
    have hinv : isoFiber.inv ≫ pullback.fst (Spec.map (CommRingCat.ofHom ψ)) C.str =
        p'.fiberToSpecResidueField s := by
      rw [Iso.inv_comp_eq]
      exact hpb.isoPullback_hom_snd.symm
    have hgcBase : GeometricallyConnected (pullback.fst (Spec.map (CommRingCat.ofHom ψ)) C.str) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom ψ)) C.str).flip
        C.geometricallyConnected
    have hgcRI : MorphismProperty.RespectsIso (@GeometricallyConnected.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    rw [← hinv]
    exact (MorphismProperty.cancel_left_of_respectsIso (@GeometricallyConnected.{u})
      isoFiber.inv (pullback.fst (Spec.map (CommRingCat.ofHom ψ)) C.str)).mpr hgcBase
  let X'_curve : RelativeSmoothCurve (Spec (.of A')) :=
    { toScheme := X'
      str := p'
      smoothRelDim := hsmoothRelDim_p'
      proper := hprop_p'
      geometricallyConnected := hconn_p' }
  have htD_homeo : IsHomeomorph (baseThickening E D).base :=
    (TopCat.isIso_iff_isHomeomorph (baseThickening E D).toLRSHom.toShHom.hom.base).mp ht.1.1
  let cover' : RelativeCurveCover (Spec (.of A')) X'_curve (constCurve D A') :=
    { toHom := f'
      «over» := rfl
      finite := hfin_f'
      flat := hflat_f'
      lfp := hlfp_f'
      deg := π.deg
      deg_pos := π.deg_pos
      finrank_eq := fun y => by
        obtain ⟨y₀, rfl⟩ := htD_homeo.surjective y
        change Scheme.Hom.finrank f' ((baseThickening E D) y₀) = π.deg
        rw [← Scheme.Hom.finrank_of_isPullback i' 𝒟.cover.toHom f' (baseThickening E D) hpb_f' y₀]
        exact 𝒟.deg_eq ▸ 𝒟.cover.finrank_eq y₀ }
  let redIso' : (X'_curve.fibre (reductionPoint E.aug')).toScheme ≅ C.toScheme :=
    hpb_red.flip.isoPullback.symm
  have redIso'_str : redIso'.hom ≫ C.str = (X'_curve.fibre (reductionPoint E.aug')).str := by
    change hpb_red.flip.isoPullback.inv ≫ C.str = pullback.fst (reductionPoint E.aug') p'
    rw [Iso.inv_comp_eq]
    exact (IsPullback.isoPullback_hom_fst hpb_red.flip).symm
  have redIso'_cover_aux :
      redIso'.inv ≫ (cover'.fibre (reductionPoint E.aug')).toHom ≫
          (constCurveFibreIso D E.aug').hom = π.toHom := by
    have hcov_snd :
        (cover'.fibre (reductionPoint E.aug')).toHom ≫
            pullback.snd (reductionPoint E.aug') (constCurve D A').str =
          pullback.snd (reductionPoint E.aug') p' ≫ f' := by
      dsimp only [RelativeCurveCover.fibre, RelativeCurveCover.baseChange]
      rw [pullback_map_snd]
    have hcf :
        (constCurveFibreIso D E.aug').hom =
          pullback.snd (reductionPoint E.aug') (constCurve D A').str ≫
            pullback.snd (baseSpecMap k A') D.str := rfl
    have hsnd : redIso'.inv ≫ pullback.snd (reductionPoint E.aug') p' = cToX' :=
      IsPullback.isoPullback_hom_snd hpb_red.flip
    have hbt_snd :
        baseThickening E D ≫ pullback.snd (baseSpecMap k A') D.str =
          pullback.snd (baseSpecMap k A) D.str := by
      dsimp only [baseThickening]
      rw [pullback_map_snd, Category.comp_id]
    have hcToA_snd :
        pullback.snd (reductionPoint E.aug) 𝒟.C_A.str ≫ 𝒟.cover.toHom =
          (𝒟.cover.fibre (reductionPoint E.aug)).toHom ≫
            pullback.snd (reductionPoint E.aug) (constCurve D A).str := by
      dsimp only [RelativeCurveCover.fibre, RelativeCurveCover.baseChange]
      exact pullback_map_snd.symm
    have hcToA :
        cToA ≫ 𝒟.cover.toHom =
          𝒟.redIso.inv ≫ (𝒟.cover.fibre (reductionPoint E.aug)).toHom ≫
            pullback.snd (reductionPoint E.aug) (constCurve D A).str := by
      dsimp only [cToA]
      rw [Category.assoc, hcToA_snd]
    rw [hcf, ← Category.assoc (cover'.fibre (reductionPoint E.aug')).toHom, hcov_snd,
      ← Category.assoc redIso'.inv, ← Category.assoc redIso'.inv, hsnd]
    calc (cToX' ≫ f') ≫ pullback.snd (baseSpecMap k A') D.str
        = (cToA ≫ (i' ≫ f')) ≫ pullback.snd (baseSpecMap k A') D.str := by
            dsimp only [cToX']; simp only [Category.assoc]
      _ = (cToA ≫ (𝒟.cover.toHom ≫ baseThickening E D)) ≫
            pullback.snd (baseSpecMap k A') D.str := by rw [comm_scheme]
      _ = (cToA ≫ 𝒟.cover.toHom) ≫ baseThickening E D ≫
            pullback.snd (baseSpecMap k A') D.str := by simp only [Category.assoc]
      _ = (cToA ≫ 𝒟.cover.toHom) ≫ pullback.snd (baseSpecMap k A) D.str := by rw [hbt_snd]
      _ = 𝒟.redIso.inv ≫ (𝒟.cover.fibre (reductionPoint E.aug)).toHom ≫
            (constCurveFibreIso D E.aug).hom := by
            have hcfA :
                (constCurveFibreIso D E.aug).hom =
                  pullback.snd (reductionPoint E.aug) (constCurve D A).str ≫
                    pullback.snd (baseSpecMap k A) D.str := rfl
            rw [hcToA, hcfA]
            simp only [Category.assoc]
      _ = π.toHom := by
            rw [𝒟.redIso_cover, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have redIso'_cover :
      (cover'.fibre (reductionPoint E.aug')).toHom ≫ (constCurveFibreIso D E.aug').hom =
        redIso'.hom ≫ π.toHom := by
    rw [← redIso'_cover_aux, ← Category.assoc, redIso'.hom_inv_id, Category.id_comp]
  let 𝒟' : DeformationOver π E.aug' :=
    { C_A := X'_curve
      cover := cover'
      deg_eq := rfl
      redIso := redIso'
      redIso_str := redIso'_str
      redIso_cover := redIso'_cover }
  let L : LiftOfDeformation π E 𝒟 :=
    { 𝒟' := 𝒟'
      i := i'
      i_cover := comm_scheme
      isPullback_str := hpb_str
      red_compat := ⟨𝒟.redIso ≪≫ redIso'.symm, by
        refine ⟨?_, by simp [Category.assoc]⟩
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        have hsnd : hpb_red.flip.isoPullback.hom ≫ pullback.snd (reductionPoint E.aug') p' = cToX' :=
          IsPullback.isoPullback_hom_snd hpb_red.flip
        change 𝒟.redIso.hom ≫ hpb_red.flip.isoPullback.hom ≫
          pullback.snd (reductionPoint E.aug') p' = _
        rw [hsnd]
        change 𝒟.redIso.hom ≫ (𝒟.redIso.inv ≫ pullback.snd (reductionPoint E.aug) 𝒟.C_A.str ≫ i') = _
        simp [← Category.assoc]⟩ }
  exact ⟨L, isomorphic_of_comm e.hom th0 bh0.symm⟩

end SolutionRealize

/-- The cohomological obstruction in `Ext²(L^•_{C_A/(D × Spec A)}, 𝒪_{C_A} ⊗_k I)` to lifting
`𝒟 : DeformationOver π E.aug` along `E : SmallExtension k A' A` (Proposition 2.2). -/
def prop_2_2_obstruction (E : SmallExtension k A' A) (𝒟 : DeformationOver π E.aug) :
    Stacks.Sheaves.RingedSpaceCotangent.cotangentExt 𝒟.cover.toHom.toLRSHom.toShHom
      (pulledIdeal E 𝒟) 2 :=
  cotangentObstruction 𝒟.cover.toHom.toLRSHom.toShHom (pulledIdeal E 𝒟)
    (isFirstOrderThickening_sh_baseThickening E D) (𝟙 _)

/-- **Proposition 2.2 (part 1, obstruction criterion; Illusie III.2.1.2.3)**:
a deformation `𝒟` lifts along the small Artinian extension `E : SmallExtension k A' A` if and only
if its obstruction class `prop_2_2_obstruction E 𝒟 ∈ Ext²(L^•_{C_A/D_A}, 𝒪_{C_A} ⊗_k I)`
vanishes. -/
theorem prop_2_2_obstruction_eq_zero_iff (E : SmallExtension k A' A)
    (𝒟 : DeformationOver π E.aug) :
    prop_2_2_obstruction E 𝒟 = 0 ↔ Nonempty (LiftOfDeformation π E 𝒟) := by
  rw [prop_2_2_obstruction, cotangentObstruction_eq_zero_iff]
  constructor
  · rintro ⟨Q⟩
    obtain ⟨L, _⟩ := exists_lift_of_solution Q
    exact ⟨L⟩
  · rintro ⟨L⟩
    exact ⟨L.toSolution⟩

/-- Two lifts of `𝒟` along `E` are isomorphic as `LiftOfDeformation` if and only if their
associated `DeformationSolution`s are isomorphic in `RingedSpaceThickening`. -/
theorem prop_2_2_liftIsomorphic_iff_solutionIsomorphic (E : SmallExtension k A' A)
    (𝒟 : DeformationOver π E.aug) (L₁ L₂ : LiftOfDeformation π E 𝒟) :
    LiftOfDeformation.Isomorphic L₁ L₂ ↔ Isomorphic L₁.toSolution L₂.toSolution := by
  constructor
  · intro h
    obtain ⟨e, hc, hi⟩ := h.exists_iso
    exact isomorphic_of_comm e.hom.toLRSHom.toShHom
      (congrArg (fun m => m.toLRSHom.toShHom) hi)
      (congrArg (fun m => m.toLRSHom.toShHom) hc)
  · intro ⟨s, hs⟩
    let eLRS : L₁.𝒟'.C_A.toScheme.toLocallyRingedSpace ≅
        L₂.𝒟'.C_A.toScheme.toLocallyRingedSpace :=
      LocallyRingedSpace.isoOfSheafedSpaceIso (@asIso _ _ _ _ s.hom hs)
    let e : L₁.𝒟'.C_A.toScheme ≅ L₂.𝒟'.C_A.toScheme :=
      Scheme.forgetToLocallyRingedSpace.preimageIso eLRS
    have he_lrs : e.hom.toLRSHom = eLRS.hom :=
      Scheme.forgetToLocallyRingedSpace.map_preimage eLRS.hom
    have he_sh : e.hom.toLRSHom.toShHom = s.hom := by
      rw [he_lrs]
      exact InducedCategory.Hom.ext rfl
    refine ⟨⟨e, Scheme.Hom.ext' (LocallyRingedSpace.Hom.ext' ?_),
      Scheme.Hom.ext' (LocallyRingedSpace.Hom.ext' ?_)⟩⟩
    · have hc : e.hom.toLRSHom.toShHom ≫ L₂.𝒟'.cover.toHom.toLRSHom.toShHom =
          L₁.𝒟'.cover.toHom.toLRSHom.toShHom := by
        rw [he_sh]
        exact s.base_comm
      exact congrArg InducedCategory.Hom.hom hc
    · have hi : L₁.i.toLRSHom.toShHom ≫ e.hom.toLRSHom.toShHom = L₂.i.toLRSHom.toShHom := by
        rw [he_sh]
        exact s.thickening_comm
      exact congrArg InducedCategory.Hom.hom hi

/-- Equivalence between isomorphism classes of lifts of `𝒟` and `SolutionClasses` of the
associated ringed space thickening deformation problem. -/
def prop_2_2_classesEquivSolutionClasses (E : SmallExtension k A' A)
    (𝒟 : DeformationOver π E.aug) :
    LiftOfDeformation.Classes π E 𝒟 ≃
      SolutionClasses (baseThickening E D).toLRSHom.toShHom
        (isFirstOrderThickening_sh_baseThickening E D)
        𝒟.cover.toHom.toLRSHom.toShHom (pulledIdeal E 𝒟) (𝟙 _) :=
  { toFun := Quotient.map LiftOfDeformation.toSolution fun L₁ L₂ h =>
      (prop_2_2_liftIsomorphic_iff_solutionIsomorphic E 𝒟 L₁ L₂).mp h
    invFun := Quotient.lift
      (fun Q => Quotient.mk (LiftOfDeformation.setoid π E 𝒟)
        (Classical.choose (exists_lift_of_solution Q)))
      fun Q₁ Q₂ hQ => Quotient.sound <| by
        have h1 := Classical.choose_spec (exists_lift_of_solution Q₁)
        have h2 := Classical.choose_spec (exists_lift_of_solution Q₂)
        let S := isomorphicSetoid
          (t := (baseThickening E D).toLRSHom.toShHom)
          (ht := isFirstOrderThickening_sh_baseThickening E D)
          (f := 𝒟.cover.toHom.toLRSHom.toShHom) (G := pulledIdeal E 𝒟) (c := 𝟙 _)
        change LiftOfDeformation.Isomorphic _ _
        rw [prop_2_2_liftIsomorphic_iff_solutionIsomorphic]
        exact S.trans (S.trans h1 hQ) (S.symm h2)
    left_inv := Quotient.ind fun L => Quotient.sound <| by
      change LiftOfDeformation.Isomorphic _ _
      rw [prop_2_2_liftIsomorphic_iff_solutionIsomorphic]
      exact Classical.choose_spec (exists_lift_of_solution L.toSolution)
    right_inv := Quotient.ind fun Q => Quotient.sound <|
      Classical.choose_spec (exists_lift_of_solution Q) }

/-- **Proposition 2.2 (part 2, Ext¹ torsor; Illusie III.2.1.3.3)**:
when a lift exists, the set `LiftOfDeformation.Classes π E 𝒟` of isomorphism classes of lifts is a
principal homogeneous space (torsor) under `Ext¹(L^•_{C_A/D_A}, 𝒪_{C_A} ⊗_k I)`. -/
@[instance_reducible]
def prop_2_2_torsor (E : SmallExtension k A' A) (𝒟 : DeformationOver π E.aug)
    (hne : Nonempty (LiftOfDeformation π E 𝒟)) :
    AddTorsor (cotangentExt 𝒟.cover.toHom.toLRSHom.toShHom (pulledIdeal E 𝒟) 1)
      (LiftOfDeformation.Classes π E 𝒟) :=
  @Deformation.ToposThickening.addTorsorCongr _ _ _ _ _ _
    (solutionClassesCotangentAddTorsor (baseThickening E D).toLRSHom.toShHom
      (isFirstOrderThickening_sh_baseThickening E D)
      𝒟.cover.toHom.toLRSHom.toShHom (pulledIdeal E 𝒟) (𝟙 _) ⟨hne.some.toSolution⟩)
    (AddEquiv.refl _) (prop_2_2_classesEquivSolutionClasses E 𝒟)

end Prop22

end SimplyBranched.Deformation
