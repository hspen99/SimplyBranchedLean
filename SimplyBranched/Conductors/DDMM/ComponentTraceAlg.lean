/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HyperellipticInfChart
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Kaehler.Basic
public import StacksFrontier.RingTheory.Fitting.Basic

/-!
# Hyperelliptic Affine Ring Algebra and `ℙ¹` Infinity-Chart Transitions

Provides:
1. Algebra of `HyperellipticAffineRing c g`:
   - `hyperellipticBasis` (`{1, y}` over `k[X]`), coordinate decomposition and uniqueness,
   - `hyperellipticInvolution` (`y ↦ -y`),
   - `hyperellipticQuotYEquiv` (`R / (y) ≃ₐ[k] k[X] / (g)`),
   - `finrank_poly_quot_span` (`dim_k (k[X] / (p)) = p.natDegree`),
   - `hyperellipticKaehlerEquiv` (`Ω[R / k[X]] ≃ₗ R / (y)` when `2 ≠ 0`),
   - `fittingIdeal_hyperelliptic` (`fittingIdeal 0 Ω[R / k[X]] = Ideal.span {y}`).
2. Standard infinity chart `InfOpen`, `InfSpecIso`, `InfCoord` on `ℙ¹_k`, and the transition
   identities `A1Open_sup_InfOpen_eq_top`, `A1Coord_mul_InfCoord_eq_one`,
   `A1Open_inf_InfOpen_eq_basicOpen_InfCoord`, `A1Open_inf_InfOpen_eq_basicOpen_A1Coord`
   derived directly from `HyperellipticInfChart`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u

/-! ## Section 1: Hyperelliptic Affine Ring Algebra and Fitting Ideal -/

/-- Scheme isomorphism induces an isomorphism on global sections. -/
def schemeIsoAppTop {X Y : Scheme.{u}} (e : X ≅ Y) : Γ(Y, ⊤) ≅ Γ(X, ⊤) where
  hom := e.hom.appTop
  inv := e.inv.appTop
  hom_inv_id := by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  inv_hom_id := by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]

/-- Membership in a basic open of an affine open in terms of `primeIdealOf`. -/
lemma mem_basicOpen_iff_notMem_primeIdealOf {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (x : U) (s : Γ(X, U)) :
    x.1 ∈ X.basicOpen s ↔ s ∉ (hU.primeIdealOf x).asIdeal := by
  rw [← PrimeSpectrum.mem_basicOpen, ← hU.fromSpec_preimage_basicOpen s]
  change x.1 ∈ X.basicOpen s ↔ hU.fromSpec (hU.primeIdealOf x) ∈ X.basicOpen s
  rw [hU.fromSpec_primeIdealOf x]

/-- The defining monic quadratic polynomial `Y² - c·g(X)` over `k[X]`. -/
def hyperellipticPoly {k : Type u} [Field k] (c : k) (g : Polynomial k) :
    Polynomial (Polynomial k) :=
  Polynomial.X ^ 2 - Polynomial.C (Polynomial.C c * g)

lemma hyperellipticPoly_monic {k : Type u} [Field k] (c : k) (g : Polynomial k) :
    (hyperellipticPoly c g).Monic :=
  Polynomial.monic_X_pow_sub_C _ (by decide)

lemma hyperellipticPoly_natDegree {k : Type u} [Field k] (c : k) (g : Polynomial k) :
    (hyperellipticPoly c g).natDegree = 2 :=
  Polynomial.natDegree_X_pow_sub_C

/-- Canonical `k[X]`-algebra equivalence `HyperellipticAffineRing c g ≃ₐ[k[X]] AdjoinRoot (Y² - c·g)`. -/
def hyperellipticEquivAdjoinRoot {k : Type u} [Field k] (c : k) (g : Polynomial k) :
    HyperellipticAffineRing c g ≃ₐ[Polynomial k] AdjoinRoot (hyperellipticPoly c g) :=
  let hroot : AdjoinRoot.root (hyperellipticPoly c g) ^ 2 =
      algebraMap (Polynomial k) (AdjoinRoot (hyperellipticPoly c g)) (Polynomial.C c * g) := by
    have hr : Polynomial.aeval (AdjoinRoot.root (hyperellipticPoly c g))
        (hyperellipticPoly c g) = 0 :=
      (AdjoinRoot.aeval_eq (hyperellipticPoly c g)).trans AdjoinRoot.mk_self
    rw [hyperellipticPoly, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hr
    exact sub_eq_zero.mp hr
  let hY : Polynomial.eval₂ (Algebra.ofId (Polynomial k) (HyperellipticAffineRing c g))
      (hyperellipticY c g) (hyperellipticPoly c g) = 0 := by
    rw [hyperellipticPoly, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    exact sub_eq_zero.mpr (hyperellipticY_sq c g)
  let fwd := hyperellipticLift c g (AdjoinRoot.root (hyperellipticPoly c g)) hroot
  let bwd := AdjoinRoot.liftAlgHom (hyperellipticPoly c g)
    (Algebra.ofId (Polynomial k) (HyperellipticAffineRing c g)) (hyperellipticY c g) hY
  AlgEquiv.ofAlgHom fwd bwd
    (by apply AdjoinRoot.algHom_ext; simp [fwd, bwd, AdjoinRoot.liftAlgHom_root])
    (by
      apply AlgHom.toRingHom_injective
      refine Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext ?_ ?_)
      · intro p
        exact AlgHom.commutes (bwd.comp fwd) p
      · exact (congrArg bwd (hyperellipticLift_Y c g _ hroot)).trans
          (AdjoinRoot.liftAlgHom_root _ _ _ _))

lemma hyperellipticPoly_powerBasis_dim {k : Type u} [Field k] (c : k) (g : Polynomial k) :
    (AdjoinRoot.powerBasis' (hyperellipticPoly_monic c g)).dim = 2 := by
  rw [AdjoinRoot.powerBasis'_dim, hyperellipticPoly_natDegree]

/-- Explicit `k[X]`-basis `{1, y}` of `HyperellipticAffineRing c g`. -/
def hyperellipticBasis {k : Type u} [Field k] (c : k) (g : Polynomial k) :
    Module.Basis (Fin 2) (Polynomial k) (HyperellipticAffineRing c g) :=
  ((AdjoinRoot.powerBasis' (hyperellipticPoly_monic c g)).basis.reindex
    (finCongr (hyperellipticPoly_powerBasis_dim c g))).map
    (hyperellipticEquivAdjoinRoot c g).symm.toLinearEquiv

lemma hyperellipticBasis_zero {k : Type u} [Field k] (c : k) (g : Polynomial k) :
    hyperellipticBasis c g 0 = 1 := by
  simp only [hyperellipticBasis, Module.Basis.map_apply, Module.Basis.reindex_apply]
  have h0 : (AdjoinRoot.powerBasis' (hyperellipticPoly_monic c g)).basis
      ((finCongr (hyperellipticPoly_powerBasis_dim c g)).symm 0) = 1 := by
    rw [(AdjoinRoot.powerBasis' (hyperellipticPoly_monic c g)).basis_eq_pow,
      finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_zero, pow_zero]
  rw [h0]
  exact map_one (hyperellipticEquivAdjoinRoot c g).symm

lemma hyperellipticBasis_one {k : Type u} [Field k] (c : k) (g : Polynomial k) :
    hyperellipticBasis c g 1 = hyperellipticY c g := by
  simp only [hyperellipticBasis, Module.Basis.map_apply, Module.Basis.reindex_apply]
  have h1 : (AdjoinRoot.powerBasis' (hyperellipticPoly_monic c g)).basis
      ((finCongr (hyperellipticPoly_powerBasis_dim c g)).symm 1) =
      AdjoinRoot.root (hyperellipticPoly c g) := by
    rw [(AdjoinRoot.powerBasis' (hyperellipticPoly_monic c g)).basis_eq_pow,
      finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_one, pow_one, AdjoinRoot.powerBasis'_gen]
  rw [h1]
  apply (hyperellipticEquivAdjoinRoot c g).injective
  change (hyperellipticEquivAdjoinRoot c g)
    ((hyperellipticEquivAdjoinRoot c g).symm (AdjoinRoot.root (hyperellipticPoly c g))) =
    (hyperellipticEquivAdjoinRoot c g) (hyperellipticY c g)
  rw [AlgEquiv.apply_symm_apply]
  exact (hyperellipticLift_Y c g (AdjoinRoot.root (hyperellipticPoly c g)) (by
    have hr : Polynomial.aeval (AdjoinRoot.root (hyperellipticPoly c g))
        (hyperellipticPoly c g) = 0 :=
      (AdjoinRoot.aeval_eq (hyperellipticPoly c g)).trans AdjoinRoot.mk_self
    rw [hyperellipticPoly, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hr
    exact sub_eq_zero.mp hr)).symm

/-- Unique decomposition `z = a + b · y` in `HyperellipticAffineRing c g`. -/
lemma hyperelliptic_eq_add_mul_Y {k : Type u} [Field k] (c : k) (g : Polynomial k)
    (z : HyperellipticAffineRing c g) :
    z = algebraMap (Polynomial k) (HyperellipticAffineRing c g)
          ((hyperellipticBasis c g).repr z 0) +
        algebraMap (Polynomial k) (HyperellipticAffineRing c g)
          ((hyperellipticBasis c g).repr z 1) * hyperellipticY c g := by
  have h := ((hyperellipticBasis c g).sum_repr z).symm
  rw [Fin.sum_univ_two, hyperellipticBasis_zero, hyperellipticBasis_one,
    Algebra.smul_def, mul_one, Algebra.smul_def] at h
  exact h

/-- Uniqueness of coordinates in `HyperellipticAffineRing c g`. -/
lemma hyperelliptic_coords_inj {k : Type u} [Field k] (c : k) (g : Polynomial k)
    {a₁ b₁ a₂ b₂ : Polynomial k}
    (h : algebraMap (Polynomial k) (HyperellipticAffineRing c g) a₁ +
          algebraMap (Polynomial k) (HyperellipticAffineRing c g) b₁ * hyperellipticY c g =
        algebraMap (Polynomial k) (HyperellipticAffineRing c g) a₂ +
          algebraMap (Polynomial k) (HyperellipticAffineRing c g) b₂ * hyperellipticY c g) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hr : ∀ (a b : Polynomial k),
      (hyperellipticBasis c g).repr
        (algebraMap (Polynomial k) (HyperellipticAffineRing c g) a +
          algebraMap (Polynomial k) (HyperellipticAffineRing c g) b * hyperellipticY c g) =
        Finsupp.single 0 a + Finsupp.single 1 b := fun a b => by
    rw [show algebraMap (Polynomial k) (HyperellipticAffineRing c g) a =
          a • hyperellipticBasis c g 0 by rw [hyperellipticBasis_zero, Algebra.smul_def, mul_one],
      show algebraMap (Polynomial k) (HyperellipticAffineRing c g) b * hyperellipticY c g =
          b • hyperellipticBasis c g 1 by rw [hyperellipticBasis_one, Algebra.smul_def],
      map_add, map_smul, map_smul,
      Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.smul_single,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have hrep := congrArg (hyperellipticBasis c g).repr h
  rw [hr a₁ b₁, hr a₂ b₂] at hrep
  exact ⟨by simpa using congrArg (fun v => v 0) hrep,
    by simpa using congrArg (fun v => v 1) hrep⟩

lemma hyperelliptic_algebraMap_injective {k : Type u} [Field k] (c : k) (g : Polynomial k) :
    Function.Injective (algebraMap (Polynomial k) (HyperellipticAffineRing c g)) :=
  fun _ _ h => (hyperelliptic_coords_inj c g (b₁ := 0) (b₂ := 0) (by simpa using h)).1

lemma hyperellipticY_ne_zero {k : Type u} [Field k] (c : k) (g : Polynomial k) :
    hyperellipticY c g ≠ 0 := fun h =>
  one_ne_zero (hyperelliptic_coords_inj c g (a₁ := 0) (b₁ := 1) (a₂ := 0) (b₂ := 0)
    (by simpa using h)).2

/-- The hyperelliptic involution `y ↦ -y` on `HyperellipticAffineRing c g` over `k[X]`. -/
def hyperellipticInvolution {k : Type u} [Field k] (c : k) (g : Polynomial k) :
    HyperellipticAffineRing c g ≃ₐ[Polynomial k] HyperellipticAffineRing c g :=
  let φ : HyperellipticAffineRing c g →ₐ[Polynomial k] HyperellipticAffineRing c g :=
    hyperellipticLift c g (-hyperellipticY c g) (by rw [neg_sq, hyperellipticY_sq])
  have hcomp : φ.comp φ = AlgHom.id (Polynomial k) (HyperellipticAffineRing c g) := by
    apply AlgHom.toRingHom_injective
    refine Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext ?_ ?_)
    · intro p
      change φ (φ (algebraMap (Polynomial k) _ p)) = algebraMap (Polynomial k) _ p
      rw [AlgHom.commutes, AlgHom.commutes]
    · change φ (φ (hyperellipticY c g)) = hyperellipticY c g
      simp [φ, map_neg]
  AlgEquiv.ofAlgHom φ φ hcomp hcomp

@[simp]
lemma hyperellipticInvolution_Y {k : Type u} [Field k] (c : k) (g : Polynomial k) :
    hyperellipticInvolution c g (hyperellipticY c g) = -hyperellipticY c g :=
  hyperellipticLift_Y c g (-hyperellipticY c g) (by rw [neg_sq, hyperellipticY_sq])

/-- Quotienting `HyperellipticAffineRing c g` by `(y)` yields `k[X] / (g)` when `c ≠ 0`. -/
def hyperellipticQuotYEquiv {k : Type u} [Field k] {c : k} (hc : c ≠ 0) (g : Polynomial k) :
    (HyperellipticAffineRing c g ⧸ Ideal.span {hyperellipticY c g}) ≃ₐ[k]
      (Polynomial k ⧸ Ideal.span {g}) := by
  let qR := Ideal.Quotient.mkₐ k (Ideal.span {hyperellipticY c g})
  have hcg : Ideal.span {Polynomial.C c * g} = Ideal.span {g} :=
    Ideal.span_singleton_eq_span_singleton.mpr
      (Associated.symm ⟨(IsUnit.map Polynomial.C (Ne.isUnit hc)).unit, by simp [mul_comm]⟩)
  let toP : HyperellipticAffineRing c g →ₐ[Polynomial k] (Polynomial k ⧸ Ideal.span {g}) :=
    hyperellipticLift c g 0 (by
      rw [zero_pow (by decide), eq_comm]
      change Ideal.Quotient.mk (Ideal.span {g}) (Polynomial.C c * g) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, ← hcg]
      exact Ideal.subset_span (Set.mem_singleton _))
  let fwd : (HyperellipticAffineRing c g ⧸ Ideal.span {hyperellipticY c g}) →ₐ[k]
      (Polynomial k ⧸ Ideal.span {g}) :=
    Ideal.Quotient.liftₐ (Ideal.span {hyperellipticY c g}) (toP.restrictScalars k) (fun r hr => by
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hr
      change toP (hyperellipticY c g * t) = 0
      rw [map_mul, hyperellipticLift_Y, zero_mul])
  let bwd : (Polynomial k ⧸ Ideal.span {g}) →ₐ[k]
      (HyperellipticAffineRing c g ⧸ Ideal.span {hyperellipticY c g}) :=
    Ideal.Quotient.liftₐ (Ideal.span {g})
      (qR.comp (IsScalarTower.toAlgHom k (Polynomial k) (HyperellipticAffineRing c g)))
      (fun p hp => by
        rw [← hcg, Ideal.mem_span_singleton] at hp
        obtain ⟨t, rfl⟩ := hp
        change Ideal.Quotient.mk (Ideal.span {hyperellipticY c g})
          (algebraMap (Polynomial k) (HyperellipticAffineRing c g) (Polynomial.C c * g * t)) = 0
        rw [map_mul, ← hyperellipticY_sq, Ideal.Quotient.eq_zero_iff_mem, pow_two]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_singleton _))))
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext; intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change toP (algebraMap (Polynomial k) (HyperellipticAffineRing c g) p) = _
    rw [AlgHom.commutes]; rfl
  · apply AlgHom.ext; intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hyperelliptic_eq_add_mul_Y c g r]
    set a := (hyperellipticBasis c g).repr r 0
    set b := (hyperellipticBasis c g).repr r 1
    have hy0 : Ideal.Quotient.mk (Ideal.span {hyperellipticY c g}) (hyperellipticY c g) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    change bwd (toP (algebraMap (Polynomial k) _ a + algebraMap (Polynomial k) _ b *
        hyperellipticY c g)) =
      Ideal.Quotient.mk (Ideal.span {hyperellipticY c g})
        (algebraMap (Polynomial k) _ a + algebraMap (Polynomial k) _ b * hyperellipticY c g)
    rw [map_add, map_mul, hyperellipticLift_Y, mul_zero, add_zero, AlgHom.commutes,
      map_add, map_mul, hy0, mul_zero, add_zero]
    rfl

/-- `dim_k (k[X] / (p)) = p.natDegree` for any nonzero polynomial `p : k[X]`. -/
lemma finrank_poly_quot_span {k : Type u} [Field k] {p : Polynomial k} (hp : p ≠ 0) :
    Module.finrank k (Polynomial k ⧸ Ideal.span {p}) = p.natDegree := by
  let e : (Polynomial k ⧸ Ideal.span {p}) ≃ₐ[k] AdjoinRoot p :=
    AlgEquiv.ofAlgHom
      (Ideal.Quotient.liftₐ (Ideal.span {p})
        (Polynomial.aeval (AdjoinRoot.root p)) (fun q hq => by
          obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
          rw [map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]))
      (AdjoinRoot.liftAlgHom p (Algebra.ofId k (Polynomial k ⧸ Ideal.span {p}))
        (Ideal.Quotient.mk (Ideal.span {p}) Polynomial.X) (by
          have h1 : ∀ q : Polynomial k,
              Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {p}) Polynomial.X) q =
                Ideal.Quotient.mk (Ideal.span {p}) q := fun q => by
            induction q using Polynomial.induction_on' with
            | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
            | monomial n a =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
                Polynomial.aeval_X, map_mul, map_pow]; rfl
          change Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {p}) Polynomial.X) p = 0
          rw [h1 p, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (Set.mem_singleton _)))
      (by
        apply AdjoinRoot.algHom_ext
        simp only [AlgHom.comp_apply, AlgHom.id_apply, AdjoinRoot.liftAlgHom_root]
        exact Polynomial.aeval_X _)
      (by
        apply AlgHom.ext; intro x
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ h₁ h₂ =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | monomial n a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul, map_pow]
          have hC : Ideal.Quotient.liftₐ (Ideal.span {p}) (Polynomial.aeval (AdjoinRoot.root p))
              (fun q hq => by
                rw [Ideal.mem_span_singleton] at hq
                obtain ⟨r, rfl⟩ := hq
                rw [map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul])
              (Ideal.Quotient.mk (Ideal.span {p}) (Polynomial.C a)) =
              algebraMap k (AdjoinRoot p) a := Polynomial.aeval_C _ a
          have hX : Ideal.Quotient.liftₐ (Ideal.span {p}) (Polynomial.aeval (AdjoinRoot.root p))
              (fun q hq => by
                rw [Ideal.mem_span_singleton] at hq
                obtain ⟨r, rfl⟩ := hq
                rw [map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul])
              (Ideal.Quotient.mk (Ideal.span {p}) Polynomial.X) =
              AdjoinRoot.root p := Polynomial.aeval_X _
          rw [hC, hX, AlgHom.commutes, AdjoinRoot.liftAlgHom_root]
          rfl)
  rw [e.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis hp).finrank,
    AdjoinRoot.powerBasis_dim hp]

/-- When `(2 : k) ≠ 0`, `Ω[HyperellipticAffineRing c g / k[X]] ≃ₗ R / (y)`. -/
def hyperellipticKaehlerEquiv {k : Type u} [Field k] (h2 : (2 : k) ≠ 0)
    (c : k) (g : Polynomial k) :
    Ω[HyperellipticAffineRing c g ⁄ Polynomial k] ≃ₗ[HyperellipticAffineRing c g]
      (HyperellipticAffineRing c g ⧸ Ideal.span {hyperellipticY c g}) := by
  let R := HyperellipticAffineRing c g
  let I : Ideal R := Ideal.span {hyperellipticY c g}
  have hY0 : Ideal.Quotient.mk I (hyperellipticY c g) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let D : Derivation (Polynomial k) R (R ⧸ I) :=
    { toFun := fun z =>
        Ideal.Quotient.mk I (algebraMap (Polynomial k) R ((hyperellipticBasis c g).repr z 1))
      map_add' := fun z₁ z₂ => by simp [map_add]
      map_smul' := fun p z => by
        simp only [RingHom.id_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          map_mul]; rfl
      map_one_eq_zero' := by
        change Ideal.Quotient.mk I (algebraMap (Polynomial k) R
          ((hyperellipticBasis c g).repr (1 : R) 1)) = 0
        rw [show (1 : R) = hyperellipticBasis c g 0 from (hyperellipticBasis_zero c g).symm,
          Module.Basis.repr_self]; simp
      leibniz' := fun z₁ z₂ => by
        set a₁ := (hyperellipticBasis c g).repr z₁ 0
        set b₁ := (hyperellipticBasis c g).repr z₁ 1
        set a₂ := (hyperellipticBasis c g).repr z₂ 0
        set b₂ := (hyperellipticBasis c g).repr z₂ 1
        have hz₁ := hyperelliptic_eq_add_mul_Y c g z₁
        have hz₂ := hyperelliptic_eq_add_mul_Y c g z₂
        have hprod : z₁ * z₂ =
            algebraMap (Polynomial k) R (a₁ * a₂ + b₁ * b₂ * (Polynomial.C c * g)) +
            algebraMap (Polynomial k) R (a₁ * b₂ + b₁ * a₂) * hyperellipticY c g := by
          dsimp only [R] at *
          rw [hz₁, hz₂, map_add, map_add,
            map_mul (algebraMap (Polynomial k) _) a₁ a₂,
            map_mul (algebraMap (Polynomial k) _) (b₁ * b₂) (Polynomial.C c * g),
            map_mul (algebraMap (Polynomial k) _) b₁ b₂,
            map_mul (algebraMap (Polynomial k) _) a₁ b₂,
            map_mul (algebraMap (Polynomial k) _) b₁ a₂,
            ← hyperellipticY_sq]
          ring
        have hrepr : (hyperellipticBasis c g).repr (z₁ * z₂) 1 = a₁ * b₂ + b₁ * a₂ :=
          (hyperelliptic_coords_inj c g
            ((hyperelliptic_eq_add_mul_Y c g (z₁ * z₂)).symm.trans hprod)).2
        change Ideal.Quotient.mk I (algebraMap (Polynomial k) R
          ((hyperellipticBasis c g).repr (z₁ * z₂) 1)) =
          Ideal.Quotient.mk I z₁ * Ideal.Quotient.mk I (algebraMap (Polynomial k) R b₂) +
          Ideal.Quotient.mk I z₂ * Ideal.Quotient.mk I (algebraMap (Polynomial k) R b₁)
        rw [hrepr, hz₁, hz₂]; simp only [map_add, map_mul, hY0, mul_zero, add_zero]; ring }
  have hyD_zero : hyperellipticY c g • KaehlerDifferential.D (Polynomial k) R
      (hyperellipticY c g) = 0 := by
    have hsq : KaehlerDifferential.D (Polynomial k) R (hyperellipticY c g ^ 2) = 0 := by
      rw [hyperellipticY_sq, Derivation.map_algebraMap]
    rw [pow_two, Derivation.leibniz, ← two_smul ℕ] at hsq
    have h2y : (2 : k) • (hyperellipticY c g • KaehlerDifferential.D (Polynomial k) R
        (hyperellipticY c g)) = 0 := by
      have h2eq : (2 : k) • (hyperellipticY c g • KaehlerDifferential.D (Polynomial k) R
          (hyperellipticY c g)) =
          (2 : ℕ) • (hyperellipticY c g • KaehlerDifferential.D (Polynomial k) R
          (hyperellipticY c g)) := by
        rw [show (2 : k) = 1 + 1 by norm_num, add_smul, one_smul, two_smul]
      rw [h2eq, hsq]
    have := congrArg (fun v => (2 : k)⁻¹ • v) h2y
    simpa [smul_smul, inv_mul_cancel₀ h2] using this
  let bwd : (R ⧸ I) →ₗ[R] Ω[R ⁄ Polynomial k] :=
    I.liftQ (LinearMap.toSpanSingleton R Ω[R ⁄ Polynomial k]
      (KaehlerDifferential.D (Polynomial k) R (hyperellipticY c g))) (fun r hr => by
        obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hr
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, mul_comm, mul_smul,
          hyD_zero, smul_zero])
  refine LinearEquiv.ofLinearMap D.liftKaehlerDifferential bwd ?_ ?_
  · apply LinearMap.ext; intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change D.liftKaehlerDifferential (r • KaehlerDifferential.D (Polynomial k) R
      (hyperellipticY c g)) = Ideal.Quotient.mk I r
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]
    have hDY : D (hyperellipticY c g) = 1 := by
      dsimp only [D]
      rw [← hyperellipticBasis_one c g]
      change Ideal.Quotient.mk I (algebraMap (Polynomial k) R
        ((hyperellipticBasis c g).repr (hyperellipticBasis c g 1) 1)) = 1
      rw [Module.Basis.repr_self]; simp
    rw [hDY]; change Ideal.Quotient.mk I r * 1 = Ideal.Quotient.mk I r; rw [mul_one]
  · apply Derivation.liftKaehlerDifferential_unique; ext r
    change bwd (D.liftKaehlerDifferential (KaehlerDifferential.D (Polynomial k) R r)) =
      KaehlerDifferential.D (Polynomial k) R r
    rw [Derivation.liftKaehlerDifferential_comp_D]
    conv_rhs => rw [hyperelliptic_eq_add_mul_Y c g r]
    rw [map_add, Derivation.map_algebraMap, zero_add, Derivation.leibniz,
      Derivation.map_algebraMap, smul_zero, add_zero]; rfl

/-- The zeroth Fitting ideal of `Ω[HyperellipticAffineRing c g / k[X]]` is `(y)` when `2 ≠ 0`. -/
lemma fittingIdeal_hyperelliptic {k : Type u} [Field k] (h2 : (2 : k) ≠ 0)
    (c : k) (g : Polynomial k) :
    let _ : Module.Finite (HyperellipticAffineRing c g)
        Ω[HyperellipticAffineRing c g ⁄ Polynomial k] :=
      Module.Finite.equiv (hyperellipticKaehlerEquiv h2 c g).symm
    _root_.fittingIdeal (R := HyperellipticAffineRing c g)
      (M := Ω[HyperellipticAffineRing c g ⁄ Polynomial k]) 0 =
        Ideal.span {hyperellipticY c g} := by
  dsimp only
  let _ : Module.Finite (HyperellipticAffineRing c g)
      Ω[HyperellipticAffineRing c g ⁄ Polynomial k] :=
    Module.Finite.equiv (hyperellipticKaehlerEquiv h2 c g).symm
  rw [fittingIdeal_eq_of_linearEquiv_int (hyperellipticKaehlerEquiv h2 c g) 0]
  exact (fittingIdeal_quotient_and_prod (Ideal.span {hyperellipticY c g}) ⊥).1

/-! ## Section 2: Standard Chart at Infinity and Coordinate Transition on `ℙ¹_k` -/

/-- The standard open `D₊(T₁) ⊆ ℙ¹_S` around `∞ = [0 : 1]`. -/
def InfOpen (S : Scheme.{u}) : (projectiveSpaceOver 1 S).Opens :=
  projectiveSpaceOver.standardChart 1 S 1

/-- Canonical isomorphism `(InfOpen (Spec (.of k))).toScheme ≅ Spec (.of k[X])`. -/
def InfSpecIso (k : Type u) [Field k] : (InfOpen (Spec (.of k))).toScheme ≅ Spec (.of k[X]) :=
  (projectiveSpaceOver.standardChartIso 1 1 e1 (Spec (.of k))).symm ≪≫
    AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k) ≪≫
    Scheme.Spec.mapIso
      (MvPolynomial.uniqueAlgEquiv k (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.op

/-- The standard affine coordinate `U = T₀ / T₁` on `InfOpen (Spec (.of k)) ⊆ ℙ¹_k`. -/
def InfCoord (k : Type u) [Field k] : Γ((projectiveLine k).toScheme, InfOpen (Spec (.of k))) :=
  (InfOpen (Spec (.of k))).topIso.hom
    ((InfSpecIso k).hom.appTop ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X))

lemma isAffineOpen_A1Open (k : Type u) [Field k] : IsAffineOpen (A1Open (Spec (.of k))) := by
  rw [← A1Chart_opensRange]; exact isAffineOpen_opensRange (A1Chart (Spec (.of k)))

lemma isAffineOpen_InfOpen (k : Type u) [Field k] : IsAffineOpen (InfOpen (Spec (.of k))) := by
  rw [InfOpen, ← InfChart_opensRange]; exact isAffineOpen_opensRange (InfChart (Spec (.of k)))

lemma InfSpecIso_hom_over (k : Type u) [Field k] :
    (InfSpecIso k).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X])) =
      (InfOpen (Spec (.of k))).ι ≫ (projectiveLine k).str :=
  (standardChart_coord_pullback (K := k) 1 0 (by decide) e1 rfl).1

lemma A1Open_sup_InfOpen_eq_top (k : Type u) [Field k] :
    A1Open (Spec (.of k)) ⊔ InfOpen (Spec (.of k)) = ⊤ := by
  rw [InfOpen, ← InfChart_opensRange]; exact A1Open_sup_InfChart_eq_top (Spec (.of k))

/-- On `A1Open ⊓ InfOpen`, the two affine coordinates satisfy `X · U = 1`. -/
lemma A1Coord_mul_InfCoord_eq_one (k : Type u) [Field k] :
    let P := (projectiveLine k).toScheme
    let U0 := A1Open (Spec (.of k))
    let U1 := InfOpen (Spec (.of k))
    P.presheaf.map (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op (A1Coord k) *
      P.presheaf.map (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op (InfCoord k) = 1 := by
  intro P U0 U1
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)) :=
    MvPolynomial.gradedAlgebra
  let 𝒜 := Stacks.SectionsToProjectiveSpace.coordGrading.{u} 1
  let X0 : Stacks.SectionsToProjectiveSpace.coordRing.{u} 1 := MvPolynomial.X (0 : Fin 2)
  let X1 : Stacks.SectionsToProjectiveSpace.coordRing.{u} 1 := MvPolynomial.X (1 : Fin 2)
  let hX0 : X0 ∈ 𝒜 1 := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one (ULift.{u} ℤ) 1 0
  let hX1 : X1 ∈ 𝒜 1 := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one (ULift.{u} ℤ) 1 1
  let D0 := Proj.basicOpen 𝒜 X0
  let D1 := Proj.basicOpen 𝒜 X1
  let σ₁₀ := Proj.awayToSection 𝒜 X0 (HomogeneousLocalization.Away.isLocalizationElem hX0 hX1)
  let σ₀₁ := Proj.awayToSection 𝒜 X1 (HomogeneousLocalization.Away.isLocalizationElem hX1 hX0)
  let p : projectiveSpaceOver 1 (Spec (.of k)) ⟶ AlgebraicGeometry.Proj 𝒜 :=
    projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k))
  have hp1 := proj_overlap_reciprocal.{u}
  have hp2_0 := standardChart_coord_pullback (K := k) 0 1 (by decide) e0 rfl
  have hp2_1 := standardChart_coord_pullback (K := k) 1 0 (by decide) e1 rfl
  have hpD0 : p ⁻¹ᵁ D0 = U0 := rfl
  have hpD1 : p ⁻¹ᵁ D1 = U1 := rfl
  have hA1 : A1Coord k = p.appLE D0 U0 hpD0.symm.le σ₁₀ := hp2_0.2
  have hInf : InfCoord k = p.appLE D1 U1 hpD1.symm.le σ₀₁ := hp2_1.2
  have hle01 : U0 ⊓ U1 ≤ p ⁻¹ᵁ (D0 ⊓ D1) := by
    rw [Scheme.Hom.preimage_inf]; exact le_inf (inf_le_left.trans hpD0.symm.le)
      (inf_le_right.trans hpD1.symm.le)
  have hmor_f1 : p.appLE D0 U0 hpD0.symm.le ≫
        (projectiveSpaceOver 1 (Spec (.of k))).presheaf.map
          (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op =
      (AlgebraicGeometry.Proj 𝒜).presheaf.map (homOfLE (inf_le_left : D0 ⊓ D1 ≤ D0)).op ≫
        p.appLE (D0 ⊓ D1) (U0 ⊓ U1) hle01 := by
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  have hmor_f2 : p.appLE D1 U1 hpD1.symm.le ≫
        (projectiveSpaceOver 1 (Spec (.of k))).presheaf.map
          (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op =
      (AlgebraicGeometry.Proj 𝒜).presheaf.map (homOfLE (inf_le_right : D0 ⊓ D1 ≤ D1)).op ≫
        p.appLE (D0 ⊓ D1) (U0 ⊓ U1) hle01 := by
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  have hf1 : ((projectiveSpaceOver 1 (Spec (.of k))).presheaf.map
        (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op).hom (A1Coord k) =
      (p.appLE (D0 ⊓ D1) (U0 ⊓ U1) hle01).hom
        (((AlgebraicGeometry.Proj 𝒜).presheaf.map
          (homOfLE (inf_le_left : D0 ⊓ D1 ≤ D0)).op).hom σ₁₀) := by
    rw [hA1]; exact congrArg (fun φ => φ.hom σ₁₀) hmor_f1
  have hf2 : ((projectiveSpaceOver 1 (Spec (.of k))).presheaf.map
        (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op).hom (InfCoord k) =
      (p.appLE (D0 ⊓ D1) (U0 ⊓ U1) hle01).hom
        (((AlgebraicGeometry.Proj 𝒜).presheaf.map
          (homOfLE (inf_le_right : D0 ⊓ D1 ≤ D1)).op).hom σ₀₁) := by
    rw [hInf]; exact congrArg (fun φ => φ.hom σ₀₁) hmor_f2
  have h12 : (p.appLE (D0 ⊓ D1) (U0 ⊓ U1) hle01).hom
        (((AlgebraicGeometry.Proj 𝒜).presheaf.map
          (homOfLE (inf_le_left : D0 ⊓ D1 ≤ D0)).op).hom σ₁₀) *
      (p.appLE (D0 ⊓ D1) (U0 ⊓ U1) hle01).hom
        (((AlgebraicGeometry.Proj 𝒜).presheaf.map
          (homOfLE (inf_le_right : D0 ⊓ D1 ≤ D1)).op).hom σ₀₁) = 1 := by
    rw [← map_mul, hp1.2.2, map_one]
  dsimp only [P, projectiveLine]
  exact (congrArg₂ (· * ·) hf1 hf2).trans h12

/-- `A1Open ⊓ InfOpen = D(InfCoord k)` inside `ℙ¹_k`. -/
lemma A1Open_inf_InfOpen_eq_basicOpen_InfCoord (k : Type u) [Field k] :
    A1Open (Spec (.of k)) ⊓ InfOpen (Spec (.of k)) =
      (projectiveLine k).toScheme.basicOpen (InfCoord k) := by
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)) :=
    MvPolynomial.gradedAlgebra
  let 𝒜 := Stacks.SectionsToProjectiveSpace.coordGrading.{u} 1
  let X0 : Stacks.SectionsToProjectiveSpace.coordRing.{u} 1 := MvPolynomial.X (0 : Fin 2)
  let X1 : Stacks.SectionsToProjectiveSpace.coordRing.{u} 1 := MvPolynomial.X (1 : Fin 2)
  let hX0 : X0 ∈ 𝒜 1 := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one (ULift.{u} ℤ) 1 0
  let hX1 : X1 ∈ 𝒜 1 := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one (ULift.{u} ℤ) 1 1
  let D0 := Proj.basicOpen 𝒜 X0
  let D1 := Proj.basicOpen 𝒜 X1
  let σ₀₁ := Proj.awayToSection 𝒜 X1 (HomogeneousLocalization.Away.isLocalizationElem hX1 hX0)
  let p : projectiveSpaceOver 1 (Spec (.of k)) ⟶ AlgebraicGeometry.Proj 𝒜 :=
    projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k))
  have hp1 := proj_overlap_reciprocal.{u}
  have hp2_1 := standardChart_coord_pullback (K := k) 1 0 (by decide) e1 rfl
  have hpD0 : p ⁻¹ᵁ D0 = A1Open (Spec (.of k)) := rfl
  have hpD1 : p ⁻¹ᵁ D1 = InfOpen (Spec (.of k)) := rfl
  have hres : p.appLE D1 (InfOpen (Spec (.of k))) hpD1.symm.le =
      p.app D1 ≫ (projectiveSpaceOver 1 (Spec (.of k))).presheaf.map (eqToHom hpD1.symm).op := by
    rw [← Scheme.Hom.appLE_eq_app p (U := D1), Scheme.Hom.appLE_map]
  change A1Open (Spec (.of k)) ⊓ InfOpen (Spec (.of k)) =
    (projectiveSpaceOver 1 (Spec (.of k))).basicOpen (InfCoord k)
  rw [show InfCoord k = p.appLE D1 (InfOpen (Spec (.of k))) hpD1.symm.le σ₀₁ from hp2_1.2,
    hres, CommRingCat.comp_apply, Scheme.basicOpen_res_eq, ← Scheme.preimage_basicOpen,
    ← hp1.2.1, Scheme.Hom.preimage_inf, hpD0, hpD1]

/-- `A1Open ⊓ InfOpen = D(A1Coord k)` inside `ℙ¹_k`. -/
lemma A1Open_inf_InfOpen_eq_basicOpen_A1Coord (k : Type u) [Field k] :
    A1Open (Spec (.of k)) ⊓ InfOpen (Spec (.of k)) =
      (projectiveLine k).toScheme.basicOpen (A1Coord k) := by
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)) :=
    MvPolynomial.gradedAlgebra
  let 𝒜 := Stacks.SectionsToProjectiveSpace.coordGrading.{u} 1
  let X0 : Stacks.SectionsToProjectiveSpace.coordRing.{u} 1 := MvPolynomial.X (0 : Fin 2)
  let X1 : Stacks.SectionsToProjectiveSpace.coordRing.{u} 1 := MvPolynomial.X (1 : Fin 2)
  let hX0 : X0 ∈ 𝒜 1 := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one (ULift.{u} ℤ) 1 0
  let hX1 : X1 ∈ 𝒜 1 := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one (ULift.{u} ℤ) 1 1
  let D0 := Proj.basicOpen 𝒜 X0
  let D1 := Proj.basicOpen 𝒜 X1
  let σ₁₀ := Proj.awayToSection 𝒜 X0 (HomogeneousLocalization.Away.isLocalizationElem hX0 hX1)
  let p : projectiveSpaceOver 1 (Spec (.of k)) ⟶ AlgebraicGeometry.Proj 𝒜 :=
    projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k))
  have hp1 := proj_overlap_reciprocal.{u}
  have hp2_0 := standardChart_coord_pullback (K := k) 0 1 (by decide) e0 rfl
  have hpD0 : p ⁻¹ᵁ D0 = A1Open (Spec (.of k)) := rfl
  have hpD1 : p ⁻¹ᵁ D1 = InfOpen (Spec (.of k)) := rfl
  have hres : p.appLE D0 (A1Open (Spec (.of k))) hpD0.symm.le =
      p.app D0 ≫ (projectiveSpaceOver 1 (Spec (.of k))).presheaf.map (eqToHom hpD0.symm).op := by
    rw [← Scheme.Hom.appLE_eq_app p (U := D0), Scheme.Hom.appLE_map]
  change A1Open (Spec (.of k)) ⊓ InfOpen (Spec (.of k)) =
    (projectiveSpaceOver 1 (Spec (.of k))).basicOpen (A1Coord k)
  rw [show A1Coord k = p.appLE D0 (A1Open (Spec (.of k))) hpD0.symm.le σ₁₀ from hp2_0.2,
    hres, CommRingCat.comp_apply, Scheme.basicOpen_res_eq, ← Scheme.preimage_basicOpen,
    ← hp1.1, Scheme.Hom.preimage_inf, hpD0, hpD1]

end SimplyBranched.Conductors.DDMM
