/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.BranchPolynomial
public import SimplyBranched.Conductors.WildConductor
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.StandardAffineChart

/-!
# Hyperelliptic Affine Ring and Affine Model Definitions

Defines `HyperellipticAffineRing c f` as a plain `def` (NOT `abbrev`) equipped with the
canonical `Algebra (Polynomial K)` structure sending `X ↦ C X` (avoiding the Mathlib
`Polynomial.algebra` diamond that would otherwise map `X` to the outer `Y` variable).
Also defines `IsHyperellipticAffineModel`, `IsHyperellipticChartA1`, and affine `K̄`-point
helpers for `ℙ¹_K` without importing `MainApplication.lean`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u

/-! ## Section 1: Hyperelliptic Affine Ring `K[x][y] / (y² - c·f(x))` -/

/-- The quotient ideal `(Y² - c·f(X))` inside `(K[X])[Y]`. -/
def hyperellipticIdeal {K : Type u} [Field K] (c : K) (f : Polynomial K) :
    Ideal (Polynomial (Polynomial K)) :=
  Ideal.span {Polynomial.X ^ 2 - Polynomial.C (Polynomial.C c * f)}

/-- The affine coordinate ring `K[x][y] / (y² - c·f(x))` of a hyperelliptic curve.
Defined as a `def` (not `abbrev`) so its `Algebra (Polynomial K)` instance is unambiguously
the inclusion `x ↦ C x` rather than `Polynomial.algebra`. -/
def HyperellipticAffineRing {K : Type u} [Field K] (c : K) (f : Polynomial K) : Type u :=
  Polynomial (Polynomial K) ⧸ hyperellipticIdeal c f

instance instCommRingHyperellipticAffineRing {K : Type u} [Field K] (c : K) (f : Polynomial K) :
    CommRing (HyperellipticAffineRing c f) :=
  inferInstanceAs (CommRing (Polynomial (Polynomial K) ⧸ hyperellipticIdeal c f))

/-- Quotient map `(K[X])[Y] →+* HyperellipticAffineRing c f`. -/
def hyperellipticMk {K : Type u} [Field K] (c : K) (f : Polynomial K) :
    Polynomial (Polynomial K) →+* HyperellipticAffineRing c f :=
  Ideal.Quotient.mk (hyperellipticIdeal c f)

/-- Canonical base ring map `K[X] →+* HyperellipticAffineRing c f`, sending `p ↦ C p`. -/
def hyperellipticBaseMap {K : Type u} [Field K] (c : K) (f : Polynomial K) :
    Polynomial K →+* HyperellipticAffineRing c f :=
  (hyperellipticMk c f).comp Polynomial.C

/-- Canonical `K[X]`-algebra structure on `HyperellipticAffineRing c f` via `hyperellipticBaseMap`. -/
instance instAlgebraPolyHyperellipticAffineRing {K : Type u} [Field K] (c : K) (f : Polynomial K) :
    Algebra (Polynomial K) (HyperellipticAffineRing c f) :=
  (hyperellipticBaseMap c f).toAlgebra

/-- Canonical `K`-algebra structure on `HyperellipticAffineRing c f`. -/
instance instAlgebraFieldHyperellipticAffineRing {K : Type u} [Field K] (c : K) (f : Polynomial K) :
    Algebra K (HyperellipticAffineRing c f) :=
  ((hyperellipticBaseMap c f).comp Polynomial.C).toAlgebra

instance instIsScalarTowerHyperellipticAffineRing {K : Type u} [Field K] (c : K) (f : Polynomial K) :
    IsScalarTower K (Polynomial K) (HyperellipticAffineRing c f) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

@[simp]
lemma hyperelliptic_algebraMap_poly_eq {K : Type u} [Field K] (c : K) (f : Polynomial K)
    (p : Polynomial K) :
    algebraMap (Polynomial K) (HyperellipticAffineRing c f) p =
      hyperellipticMk c f (Polynomial.C p) :=
  rfl

/-- The coordinate `x` in `HyperellipticAffineRing c f`. -/
def hyperellipticX {K : Type u} [Field K] (c : K) (f : Polynomial K) :
    HyperellipticAffineRing c f :=
  algebraMap (Polynomial K) (HyperellipticAffineRing c f) Polynomial.X

/-- The coordinate `y` in `HyperellipticAffineRing c f`. -/
def hyperellipticY {K : Type u} [Field K] (c : K) (f : Polynomial K) :
    HyperellipticAffineRing c f :=
  hyperellipticMk c f Polynomial.X

lemma hyperellipticY_sq {K : Type u} [Field K] (c : K) (f : Polynomial K) :
    hyperellipticY c f ^ 2 =
      algebraMap (Polynomial K) (HyperellipticAffineRing c f) (Polynomial.C c * f) := by
  have hmem : Polynomial.X ^ 2 - Polynomial.C (Polynomial.C c * f) ∈ hyperellipticIdeal c f :=
    Ideal.subset_span (Set.mem_singleton _)
  have h0 : hyperellipticMk c f (Polynomial.X ^ 2 - Polynomial.C (Polynomial.C c * f)) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  rw [map_sub, map_pow] at h0
  exact sub_eq_zero.mp h0

/-- Universal property of `HyperellipticAffineRing c f` as a `K[X]`-algebra:
any `K[X]`-algebra `B` with an element `y : B` satisfying `y ^ 2 = algebraMap (K[X]) B (C c * f)`
admits a canonical `K[X]`-algebra homomorphism `HyperellipticAffineRing c f →ₐ[K[X]] B`. -/
def hyperellipticLift {K : Type u} [Field K] (c : K) (f : Polynomial K)
    {B : Type*} [CommRing B] [Algebra (Polynomial K) B]
    (y : B) (hy : y ^ 2 = algebraMap (Polynomial K) B (Polynomial.C c * f)) :
    HyperellipticAffineRing c f →ₐ[Polynomial K] B :=
  let φ : Polynomial (Polynomial K) →+* B := Polynomial.eval₂RingHom (algebraMap (Polynomial K) B) y
  let ψ : HyperellipticAffineRing c f →+* B :=
    Ideal.Quotient.lift (hyperellipticIdeal c f) φ (by
      intro q hq
      rw [hyperellipticIdeal, Ideal.mem_span_singleton] at hq
      obtain ⟨r, rfl⟩ := hq
      rw [map_mul, show φ (Polynomial.X ^ 2 - Polynomial.C (Polynomial.C c * f)) = 0 by
        simp [φ, hy], zero_mul])
  { toRingHom := ψ
    commutes' := fun p => by
      change Ideal.Quotient.lift _ φ _ (Ideal.Quotient.mk _ (Polynomial.C p)) = _
      simp [φ] }

@[simp]
lemma hyperellipticLift_Y {K : Type u} [Field K] (c : K) (f : Polynomial K)
    {B : Type*} [CommRing B] [Algebra (Polynomial K) B]
    (y : B) (hy : y ^ 2 = algebraMap (Polynomial K) B (Polynomial.C c * f)) :
    hyperellipticLift c f y hy (hyperellipticY c f) = y := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ Polynomial.X) = y
  simp

/-! ## Section 2: Hyperelliptic Affine Model Predicates -/

/-- A degree-2 cover `π : C → ℙ¹_k` admits an affine hyperelliptic model `y² = c·f(x)` over
`𝔸¹_k ⊆ ℙ¹_k`, with `c ≠ 0`, `f` monic separable of degree `≥ 1`. -/
def IsHyperellipticAffineModel {k : Type u} [Field k] {C : SmoothCurve k}
    (π : CurveCover k C (projectiveLine k)) (c : k) (f : Polynomial k) : Prop :=
  c ≠ 0 ∧ f.Monic ∧ Polynomial.Separable f ∧ 1 ≤ f.natDegree ∧
    Nonempty { e : (π.toHom ⁻¹ᵁ A1Open (Spec (.of k))).toScheme ≅
        Spec (.of (HyperellipticAffineRing c f)) //
      e.hom ≫ Spec.map (CommRingCat.ofHom
          (algebraMap (Polynomial k) (HyperellipticAffineRing c f))) =
        π.toHom.resLE (A1Open (Spec (.of k)))
          (π.toHom ⁻¹ᵁ A1Open (Spec (.of k))) le_rfl ≫
          (A1SpecIso k).hom }

/-- An affine hyperelliptic model with even degree `≥ 2` (which ensures the cover is étale at `∞`). -/
def IsHyperellipticChartA1 {K : Type u} [Field K] {H : SmoothCurve K}
    (π_H : CurveCover K H (projectiveLine K)) (c : K) (f : Polynomial K) : Prop :=
  IsHyperellipticAffineModel π_H c f ∧ Even f.natDegree ∧ 2 ≤ f.natDegree

/-! ## Section 3: Affine `K̄`-Points of `ℙ¹_K` (Local to DDMM) -/

/-- The canonical `K̄`-point at `∞` of `ℙ¹_K`. -/
def ddmmInfinityKBarPoint (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] : KBarPoint (projectiveLine K) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap K (NormedAlgCl K))) ≫ (infinityPoint K).1,
    by rw [Category.assoc, (infinityPoint K).2, Category.comp_id]⟩

set_option backward.isDefEq.respectTransparency false in
/-- `A1SpecIso K` is a morphism over `Spec K`. -/
lemma ddmmA1SpecIso_hom_over (K : Type u) [Field K] :
    (A1SpecIso K).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K K[X])) =
      (A1Open (Spec (.of K))).ι ≫ (projectiveLine K).str := by
  let e_mv :=
    (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso
  refine ((Iso.inv_comp_eq (A1SpecIso K)).mp ?_).symm
  dsimp only [A1SpecIso, A1Open, projectiveLine]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.op_inv, Category.assoc]
  change Spec.map e_mv.inv ≫ (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K)).inv ≫
      (projectiveSpaceOver.standardChartIso 1 0 e0 (Spec (.of K))).hom ≫
      (projectiveSpaceOver.standardChart 1 (Spec (.of K)) 0).ι ≫
      (projectiveSpaceOver 1 (Spec (.of K))) ↘ (Spec (.of K)) = _
  rw [projectiveSpaceOver.standardChartIso_hom_ι_over, AffineSpace.SpecIso_inv_over,
    ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; ext1 c
  exact (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).commutes c

set_option backward.isDefEq.respectTransparency false in
/-- The `K̄`-point of `𝔸¹(K̄) ⊆ ℙ¹(K̄)` with affine coordinate `α : NormedAlgCl K`. -/
def ddmmKBarPointOfAffineCoord (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (α : NormedAlgCl K) : KBarPoint (projectiveLine K) :=
  ⟨Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := K) α).toRingHom) ≫
      (A1SpecIso K).inv ≫ (A1Open (Spec (.of K))).ι, by
    have h_over : (A1SpecIso K).inv ≫ (A1Open (Spec (.of K))).ι ≫ (projectiveLine K).str =
        Spec.map (CommRingCat.ofHom (algebraMap K K[X])) :=
      (Iso.inv_comp_eq (A1SpecIso K)).mpr (ddmmA1SpecIso_hom_over K).symm
    rw [Category.assoc, Category.assoc, h_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext c; exact (Polynomial.aeval (R := K) α).commutes c⟩

lemma ddmmKBarPointOfAffineCoord_smul {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K]
    (σ : NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (α : NormedAlgCl K) :
    σ • ddmmKBarPointOfAffineCoord K α = ddmmKBarPointOfAffineCoord K (σ α) := by
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := K) α).toRingHom) ≫ _ =
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := K) (σ α)).toRingHom) ≫ _
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2
  exact congrArg CommRingCat.ofHom (RingHom.ext fun p => by
    change (σ.toAlgHom.comp (Polynomial.aeval (R := K) α)) p = Polynomial.aeval (R := K) (σ α) p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n c => simp [map_mul])

set_option backward.isDefEq.respectTransparency false in
lemma ddmmKBarPointOfAffineCoord_inj {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] :
    Function.Injective (ddmmKBarPointOfAffineCoord K) := fun α β h => by
  have h1 := congrArg Subtype.val h
  dsimp only [ddmmKBarPointOfAffineCoord] at h1
  rw [← Category.assoc, ← Category.assoc] at h1
  have h2 := (cancel_mono (A1Open (Spec (.of K))).ι).mp h1
  have h3 := congrArg (fun f : Spec (.of (NormedAlgCl K)) ⟶ (A1Open (Spec (.of K))).toScheme =>
    ((Scheme.ΓSpecIso (.of (NormedAlgCl K))).hom).hom
      ((f ≫ (A1SpecIso K).hom).appTop ((Scheme.ΓSpecIso (.of K[X])).inv Polynomial.X))) h2
  have hev : ∀ γ : NormedAlgCl K, ((Scheme.ΓSpecIso (.of (NormedAlgCl K))).hom).hom
      (((Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := K) γ).toRingHom) ≫
        (A1SpecIso K).inv) ≫ (A1SpecIso K).hom).appTop
        ((Scheme.ΓSpecIso (.of K[X])).inv Polynomial.X)) = γ := fun γ => by
    have hm : (Scheme.ΓSpecIso (.of K[X])).inv ≫
        (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := K) γ).toRingHom)).appTop ≫
        (Scheme.ΓSpecIso (.of (NormedAlgCl K))).hom =
        CommRingCat.ofHom (Polynomial.aeval (R := K) γ).toRingHom := by
      rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (congrArg (fun φ : CommRingCat.of K[X] ⟶ CommRingCat.of (NormedAlgCl K) =>
      φ.hom Polynomial.X) hm).trans (Polynomial.aeval_X γ)
  rw [hev α, hev β] at h3; exact h3

end SimplyBranched.Conductors.DDMM
