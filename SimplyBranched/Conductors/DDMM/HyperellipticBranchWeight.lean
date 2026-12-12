/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HyperellipticModelDef
public import SimplyBranched.Conductors.BranchPolynomial
public import SimplyBranched.Conductors.ElladicInvariance
public import SimplyBranched.Conductors.WildConductor
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Hyperelliptic Wild Conductor Weight Equality (`w_K p π_H = w_K_poly p K f`)

Establishes that for a degree-2 cover `π_H : H → ℙ¹_K` over a finite extension `K / ℚ_[p]` (`p > 2`)
that is étale at `∞` and admits an affine hyperelliptic model `y² = c·f(x)` over `𝔸¹_K`
(`IsHyperellipticAffineModel π_H c f`), the geometric wild conductor weight `w_K p π_H` equals
the polynomial wild conductor weight `w_K_poly p K f`.

## Main Results
- `hyperelliptic_geomFibre_ringEquiv`: identifies global sections of the geometric fibre over
  `α ∈ NormedAlgCl K` with `(NormedAlgCl K)[X] ⧸ Ideal.span {X^2 - C (c_Kbar * aeval α f)}`.
- `deg_two_quad_fibre_ramification_sum`: computes `∑ r, ((π.ramificationIdx gp r : ℤ) - 1)` for
  any degree-2 cover whose geometric fibre has quadratic coordinate ring `Ω[X] / (X^2 - d)`.
- `w_K_eq_w_K_poly_of_branch_counts`: matches `w_K p π_H` and `w_K_poly p K f` orbit-by-orbit from
  étaleness at `∞`, separability of `f`, and affine branch counts.
- `w_K_eq_w_K_poly_of_hyperelliptic`: main public theorem combining the three lemmas.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Classical IntermediateField TensorProduct

universe u

/-! ## Section 1: Geometric Fibre Coordinate Ring over `𝔸¹(K̄)` -/

private lemma hyperellipticAffineRing_algHom_ext {K : Type u} [Field K]
    (c : K) (f : Polynomial K) {B : Type*} [CommRing B] [Algebra (Polynomial K) B]
    {φ ψ : HyperellipticAffineRing c f →ₐ[Polynomial K] B}
    (hY : φ (hyperellipticY c f) = ψ (hyperellipticY c f)) : φ = ψ := by
  refine AlgHom.ext fun z => ?_
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (I := hyperellipticIdeal c f) z
  change φ (hyperellipticMk c f q) = ψ (hyperellipticMk c f q)
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, h₁, h₂]
  | monomial n p =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    change φ (algebraMap (Polynomial K) (HyperellipticAffineRing c f) p *
        hyperellipticY c f ^ n) =
      ψ (algebraMap (Polynomial K) (HyperellipticAffineRing c f) p *
        hyperellipticY c f ^ n)
    rw [map_mul, map_mul, map_pow, map_pow, φ.commutes, ψ.commutes, hY]

/-- Opaque wrapper around `Ω[X] ⧸ Ideal.span {X² - C d}` so a local `Algebra (K[X])`
structure via evaluation `X ↦ α` can be equipped without colliding with
`Polynomial.algebraOfAlgebra`. -/
def QuadFibreQuot (Ω : Type u) [Field Ω] (d : Ω) : Type u :=
  Polynomial Ω ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C d}

instance instCommRingQuadFibreQuot (Ω : Type u) [Field Ω] (d : Ω) :
    CommRing (QuadFibreQuot Ω d) :=
  inferInstanceAs (CommRing (Polynomial Ω ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C d}))

instance instAlgebraQuadFibreQuot (Ω : Type u) [Field Ω] (d : Ω) :
    Algebra Ω (QuadFibreQuot Ω d) :=
  inferInstanceAs (Algebra Ω (Polynomial Ω ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C d}))

/-- Canonical ring equivalence between `QuadFibreQuot Ω d` and `Ω[X] ⧸ (X² - C d)`. -/
def quadFibreQuotEquiv (Ω : Type u) [Field Ω] (d : Ω) :
    QuadFibreQuot Ω d ≃+* Polynomial Ω ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C d} :=
  RingEquiv.refl _

set_option backward.isDefEq.respectTransparency false in
/-- Global sections of the geometric fibre of a hyperelliptic affine model over `α ∈ NormedAlgCl K`
are ring-isomorphic to `(NormedAlgCl K)[X] ⧸ (X² - C (c_Kbar * aeval α f))`. -/
lemma hyperelliptic_geomFibre_ringEquiv {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {H : SmoothCurve K}
    (π_H : CurveCover K H (projectiveLine K)) (c : K) (f : Polynomial K)
    (hmodel : IsHyperellipticAffineModel π_H c f) (α : NormedAlgCl K) :
    Nonempty ((geomFibre π_H.toHom (geomPointOfKBarPoint (ddmmKBarPointOfAffineCoord K α))).presheaf.obj
        (Opposite.op ⊤) ≃+*
      Polynomial (NormedAlgCl K) ⧸
        Ideal.span {Polynomial.X ^ 2 -
          Polynomial.C (algebraMap K (NormedAlgCl K) c * Polynomial.aeval α f)}) := by
  obtain ⟨_, _, _, _, ⟨⟨e, he⟩⟩⟩ := hmodel
  let Kbar := NormedAlgCl K
  let V : (projectiveLine K).toScheme.Opens := A1Open (Spec (.of K))
  let W : H.toScheme.Opens := π_H.toHom ⁻¹ᵁ V
  let R := HyperellipticAffineRing c f
  let gp := geomPointOfKBarPoint (ddmmKBarPointOfAffineCoord K α)
  let π_res : W.toScheme ⟶ V.toScheme := π_H.toHom.resLE V W le_rfl
  let y_V : Spec (.of Kbar) ⟶ V.toScheme :=
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := K) α).toRingHom) ≫ (A1SpecIso K).inv
  have hgp : gp.toHom = y_V ≫ V.ι := (Category.assoc _ _ _).symm
  let p1_lift : geomFibre π_H.toHom gp ⟶ W.toScheme :=
    IsOpenImmersion.lift W.ι (pullback.fst π_H.toHom gp.toHom) (by
      rintro _ ⟨z, rfl⟩
      have hc : π_H.toHom.base ((pullback.fst π_H.toHom gp.toHom).base z) =
          V.ι.base ((pullback.snd π_H.toHom gp.toHom ≫ y_V).base z) := by
        have hcond : (pullback.fst π_H.toHom gp.toHom ≫ π_H.toHom).base z =
            (pullback.snd π_H.toHom gp.toHom ≫ gp.toHom).base z :=
          congrArg
            (fun φ : geomFibre π_H.toHom gp ⟶ (projectiveLine K).toScheme => φ.base z)
            (pullback.condition (f := π_H.toHom) (g := gp.toHom))
        have hrhs : (pullback.snd π_H.toHom gp.toHom ≫ gp.toHom).base z =
            ((pullback.snd π_H.toHom gp.toHom ≫ y_V) ≫ V.ι).base z :=
          congrArg (fun φ : geomFibre π_H.toHom gp ⟶ (projectiveLine K).toScheme => φ.base z)
            (by rw [Category.assoc]; exact congrArg (pullback.snd π_H.toHom gp.toHom ≫ ·) hgp)
        exact hcond.trans hrhs
      refine ⟨⟨(pullback.fst π_H.toHom gp.toHom).base z, ?_⟩, rfl⟩
      change π_H.toHom.base ((pullback.fst π_H.toHom gp.toHom).base z) ∈ V
      rw [hc]
      exact ((pullback.snd π_H.toHom gp.toHom ≫ y_V).base z).2)
  have hp1_fac : p1_lift ≫ W.ι = pullback.fst π_H.toHom gp.toHom :=
    IsOpenImmersion.lift_fac _ _ _
  have hp1_sq : p1_lift ≫ π_res = pullback.snd π_H.toHom gp.toHom ≫ y_V := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι π_H.toHom le_rfl, ← Category.assoc, hp1_fac,
      pullback.condition, Category.assoc]
    exact congrArg (pullback.snd π_H.toHom gp.toHom ≫ ·) hgp
  let fwd : geomFibre π_H.toHom gp ⟶ pullback π_res y_V :=
    pullback.lift p1_lift (pullback.snd π_H.toHom gp.toHom) hp1_sq
  let bwd : pullback π_res y_V ⟶ geomFibre π_H.toHom gp :=
    pullback.lift (pullback.fst π_res y_V ≫ W.ι) (pullback.snd π_res y_V) (by
      rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι π_H.toHom le_rfl, ← Category.assoc,
        pullback.condition, Category.assoc, hgp])
  let e_pb1 : geomFibre π_H.toHom gp ≅ pullback π_res y_V :=
    { hom := fwd
      inv := bwd
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← Category.assoc,
            pullback.lift_fst, hp1_fac]
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp, pullback.lift_snd]
      inv_hom_id := by
        apply pullback.hom_ext
        · apply (cancel_mono W.ι).mp
          rw [Category.assoc bwd fwd (pullback.fst π_res y_V), pullback.lift_fst,
            Category.assoc, hp1_fac, pullback.lift_fst, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp] }
  let _ : Algebra K[X] Kbar := (Polynomial.aeval (R := K) α).toRingHom.toAlgebra
  let e_pb2 : pullback π_res y_V ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap K[X] R)))
        (Spec.map (CommRingCat.ofHom (algebraMap K[X] Kbar))) :=
    pullbackMapIso' e (Iso.refl (Spec (.of Kbar))) (A1SpecIso K) he.symm (by
      dsimp only [y_V]
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.refl_hom, Category.id_comp]
      rfl)
  let e_pb3 := Limits.pullbackSymmetry
    (Spec.map (CommRingCat.ofHom (algebraMap K[X] R)))
    (Spec.map (CommRingCat.ofHom (algebraMap K[X] Kbar)))
  let e_pb4 := pullbackSpecIso K[X] Kbar R
  let e_sch : geomFibre π_H.toHom gp ≅ Spec (.of (Kbar ⊗[K[X]] R)) :=
    e_pb1 ≪≫ e_pb2 ≪≫ e_pb3 ≪≫ e_pb4
  let e_ring1 : (geomFibre π_H.toHom gp).presheaf.obj (Opposite.op ⊤) ≃+* (Kbar ⊗[K[X]] R) :=
    ({ hom := e_sch.inv.appTop
       inv := e_sch.hom.appTop
       hom_inv_id := by
         rw [← Scheme.Hom.comp_appTop, e_sch.hom_inv_id, Scheme.Hom.id_appTop]
       inv_hom_id := by
         rw [← Scheme.Hom.comp_appTop, e_sch.inv_hom_id, Scheme.Hom.id_appTop] } ≪≫
      Scheme.ΓSpecIso (.of (Kbar ⊗[K[X]] R))).commRingCatIsoToRingEquiv
  let d : Kbar := algebraMap K Kbar c * Polynomial.aeval α f
  let J' : Ideal Kbar[X] := Ideal.span {Polynomial.X ^ 2 - Polynomial.C d}
  let Q := QuadFibreQuot Kbar d
  let _ : Algebra K[X] Q := ((algebraMap Kbar Q).comp (algebraMap K[X] Kbar)).toAlgebra
  have _ : IsScalarTower K[X] Kbar Q := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let yQ : Q := (quadFibreQuotEquiv Kbar d).symm (Ideal.Quotient.mk J' Polynomial.X)
  have hyQ : yQ ^ 2 = algebraMap K[X] Q (Polynomial.C c * f) := by
    have h0 : Ideal.Quotient.mk J' (Polynomial.X ^ 2 - Polynomial.C d) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub, map_pow] at h0
    have h1 : yQ ^ 2 = algebraMap Kbar Q d := by
      apply (quadFibreQuotEquiv Kbar d).injective
      rw [map_pow]
      exact sub_eq_zero.mp h0
    refine h1.trans ?_
    change algebraMap Kbar Q (algebraMap K Kbar c * Polynomial.aeval α f) =
      algebraMap Kbar Q (Polynomial.aeval (R := K) α (Polynomial.C c * f))
    congr 1
    rw [map_mul, Polynomial.aeval_C]
  let g_alg : R →ₐ[K[X]] Q := hyperellipticLift c f yQ hyQ
  let Φ : (Kbar ⊗[K[X]] R) →ₐ[Kbar] Q :=
    Algebra.TensorProduct.lift (Algebra.ofId Kbar Q) g_alg (fun _ _ => Commute.all _ _)
  let yT : Kbar ⊗[K[X]] R := (1 : Kbar) ⊗ₜ[K[X]] hyperellipticY c f
  have hyT : Polynomial.aeval yT (Polynomial.X ^ 2 - Polynomial.C d) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    have hsq : yT ^ 2 = d ⊗ₜ[K[X]] (1 : R) := by
      calc yT ^ 2
          = ((1 : Kbar) ^ 2) ⊗ₜ[K[X]] (hyperellipticY c f ^ 2) :=
            Algebra.TensorProduct.tmul_pow (1 : Kbar) (hyperellipticY c f) 2
        _ = (1 : Kbar) ⊗ₜ[K[X]] (algebraMap K[X] R (Polynomial.C c * f)) := by
            rw [one_pow, hyperellipticY_sq]
        _ = (1 : Kbar) ⊗ₜ[K[X]] ((Polynomial.C c * f) • (1 : R)) := by
            rw [Algebra.smul_def, mul_one]
        _ = ((Polynomial.C c * f) • (1 : Kbar)) ⊗ₜ[K[X]] (1 : R) :=
            (TensorProduct.smul_tmul (Polynomial.C c * f) (1 : Kbar) (1 : R)).symm
        _ = (algebraMap K[X] Kbar (Polynomial.C c * f)) ⊗ₜ[K[X]] (1 : R) := by
            rw [Algebra.smul_def, mul_one]
        _ = d ⊗ₜ[K[X]] (1 : R) := by
            change (Polynomial.aeval (R := K) α (Polynomial.C c * f)) ⊗ₜ[K[X]] (1 : R) = _
            rw [map_mul, Polynomial.aeval_C]
    rw [hsq, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, sub_self]
  let Ψ_raw : (Kbar[X] ⧸ J') →ₐ[Kbar] (Kbar ⊗[K[X]] R) :=
    Ideal.Quotient.liftₐ J' (Polynomial.aeval yT) fun q hq => by
      dsimp only [J'] at hq
      rw [Ideal.mem_span_singleton] at hq
      obtain ⟨r, rfl⟩ := hq
      rw [map_mul, hyT, zero_mul]
  let Ψ : Q →ₐ[Kbar] (Kbar ⊗[K[X]] R) :=
    { toRingHom := Ψ_raw.toRingHom.comp (quadFibreQuotEquiv Kbar d).toRingHom
      commutes' := fun a => Ψ_raw.commutes a }
  have hΨy : Ψ yQ = yT := Polynomial.aeval_X yT
  have hΦy : Φ yT = yQ := by
    dsimp only [Φ, yT]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact hyperellipticLift_Y c f yQ hyQ
  have hΦΨ : Φ.comp Ψ = AlgHom.id Kbar Q := by
    refine AlgHom.ext fun z => ?_
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (I := J') (quadFibreQuotEquiv Kbar d z)
    have hz : z = (quadFibreQuotEquiv Kbar d).symm (Ideal.Quotient.mk J' q) := by
      rw [hq]; rfl
    rw [hz]
    let mkQ : Kbar[X] →ₐ[Kbar] Q :=
      { toRingHom := (quadFibreQuotEquiv Kbar d).symm.toRingHom.comp (Ideal.Quotient.mk J')
        commutes' := fun _ => rfl }
    have hcomp : (Φ.comp Ψ).comp mkQ = (AlgHom.id Kbar Q).comp mkQ := by
      apply Polynomial.algHom_ext
      change Φ (Ψ yQ) = yQ
      rw [hΨy, hΦy]
    exact AlgHom.congr_fun hcomp q
  have hΨΦ : Ψ.comp Φ = AlgHom.id Kbar (Kbar ⊗[K[X]] R) := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext; intro a
      change Ψ (Φ (a ⊗ₜ[K[X]] (1 : R))) = a ⊗ₜ[K[X]] (1 : R)
      dsimp only [Φ]
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      change Ψ (algebraMap Kbar Q a) = algebraMap Kbar (Kbar ⊗[K[X]] R) a
      exact Ψ.commutes a
    · apply hyperellipticAffineRing_algHom_ext c f
      change Ψ (Φ yT) = yT
      rw [hΦy, hΨy]
  exact ⟨(e_ring1.trans (AlgEquiv.ofAlgHom Φ Ψ hΦΨ hΨΦ).toRingEquiv).trans
    (quadFibreQuotEquiv Kbar d)⟩

/-! ## Section 2: Quadratic Fibre Ramification Sum -/

/-- For a degree-2 cover `π : H → ℙ¹_K` and a geometric point `gp` of characteristic 0 whose
geometric fibre has coordinate ring `Ω[X] / (X² - C d)`, the ramification sum
`∑ r, (e_r - 1)` is `1` when `d = 0` and `0` when `d ≠ 0`. -/
lemma deg_two_quad_fibre_ramification_sum {K : Type u} [Field K] {H : SmoothCurve K}
    (π : CurveCover K H (projectiveLine K)) (hdeg : π.deg = 2)
    (gp : GeomPoint (projectiveLine K).toScheme) [CharZero gp.field] (d : gp.field)
    (heqv : Nonempty ((geomFibre π.toHom gp).presheaf.obj (Opposite.op ⊤) ≃+*
      Polynomial gp.field ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C d})) :
    let _ : Fintype (π.fibrePts gp) := Fintype.ofFinite _
    (d = 0 → (∑ r : π.fibrePts gp, ((π.ramificationIdx gp r : ℤ) - 1)) = 1) ∧
      (d ≠ 0 → (∑ r : π.fibrePts gp, ((π.ramificationIdx gp r : ℤ) - 1)) = 0) := by
  intro _
  let Ω := gp.field
  let I : Ideal (Polynomial Ω) := Ideal.span {Polynomial.X ^ 2 - Polynomial.C d}
  let S := Polynomial Ω ⧸ I
  obtain ⟨e⟩ := heqv
  let eMax : MaximalSpectrum Γ(geomFibre π.toHom gp, ⊤) ≃ MaximalSpectrum S :=
    { toFun := fun m => ⟨Ideal.comap e.symm.toRingHom m.asIdeal,
        Ideal.comap_isMaximal_of_surjective e.symm.toRingHom e.symm.surjective⟩
      invFun := fun m => ⟨Ideal.comap e.toRingHom m.asIdeal,
        Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective⟩
      left_inv := fun m => by
        ext x
        simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.symm_apply_apply]
      right_inv := fun m => by
        ext x
        simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.apply_symm_apply] }
  let ePts : π.fibrePts gp ≃ MaximalSpectrum S :=
    (π.fibrePtsEquivMaximalSpectrum gp).trans eMax
  have hsum : ∑ r : π.fibrePts gp, π.ramificationIdx gp r = 2 := by
    rw [π.sum_ramificationIdx_eq_deg gp, hdeg]
  constructor
  · intro hd0
    let mkS : Polynomial Ω →+* S := Ideal.Quotient.mk I
    have hX2 : mkS (Polynomial.X ^ 2) = 0 := by
      have h0 : mkS (Polynomial.X ^ 2 - Polynomial.C d) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rwa [hd0, Polynomial.C_0, sub_zero] at h0
    let ev0 : S →+* Ω :=
      Ideal.Quotient.lift I (Polynomial.evalRingHom (0 : Ω)) fun q hq => by
        dsimp only [I] at hq
        rw [Ideal.mem_span_singleton] at hq
        obtain ⟨r, rfl⟩ := hq
        simp [hd0]
    have _ : Nontrivial S := ⟨⟨1, 0, fun h10 => by
      have h := congrArg ev0 h10
      rw [map_one, map_zero] at h
      exact one_ne_zero h⟩⟩
    have hisUnit_of_coeff0 : ∀ P : Polynomial Ω, P.coeff 0 ≠ 0 → IsUnit (mkS P) := by
      intro P hP0
      let u := P.coeff 0
      let n := mkS (Polynomial.divX P * Polynomial.X)
      have hn2 : n ^ 2 = 0 := by
        dsimp only [n]
        rw [← map_pow, mul_pow, map_mul, hX2, mul_zero]
      have hP_eq : mkS P = n + mkS (Polynomial.C u) := by
        have hdiv := (Polynomial.divX_mul_X_add P).symm
        conv_lhs => rw [hdiv]
        rw [map_add]
      refine isUnit_iff_exists_inv.mpr ⟨mkS (Polynomial.C u⁻¹) - mkS (Polynomial.C (u⁻¹ * u⁻¹)) * n, ?_⟩
      have hcu : mkS (Polynomial.C u) * mkS (Polynomial.C u⁻¹) = 1 := by
        rw [← map_mul, ← Polynomial.C_mul, mul_inv_cancel₀ hP0, Polynomial.C_1, map_one]
      have hcu2 : mkS (Polynomial.C u) * mkS (Polynomial.C (u⁻¹ * u⁻¹)) = mkS (Polynomial.C u⁻¹) := by
        rw [← map_mul, ← Polynomial.C_mul, ← mul_assoc, mul_inv_cancel₀ hP0, one_mul]
      rw [hP_eq]
      calc (n + mkS (Polynomial.C u)) * (mkS (Polynomial.C u⁻¹) - mkS (Polynomial.C (u⁻¹ * u⁻¹)) * n)
          = mkS (Polynomial.C u) * mkS (Polynomial.C u⁻¹) +
              n * mkS (Polynomial.C u⁻¹) -
              (mkS (Polynomial.C u) * mkS (Polynomial.C (u⁻¹ * u⁻¹))) * n -
              mkS (Polynomial.C (u⁻¹ * u⁻¹)) * n ^ 2 := by ring
        _ = 1 := by rw [hcu, hcu2, hn2]; ring
    have _ : IsLocalRing S := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun z => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) z
      by_cases ha : P.coeff 0 = 0
      · right
        have h1P : (1 - P).coeff 0 ≠ 0 := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, ha, sub_zero]
          exact one_ne_zero
        have hsub : 1 - mkS P = mkS (1 - P) := by rw [map_sub, map_one]
        change IsUnit (1 - mkS P)
        rw [hsub]
        exact hisUnit_of_coeff0 (1 - P) h1P
      · left
        change IsUnit (mkS P)
        exact hisUnit_of_coeff0 P ha
    have _ : Subsingleton (MaximalSpectrum S) := ⟨fun m₁ m₂ =>
      MaximalSpectrum.ext ((IsLocalRing.eq_maximalIdeal m₁.isMaximal).trans
        (IsLocalRing.eq_maximalIdeal m₂.isMaximal).symm)⟩
    have _ : Subsingleton (π.fibrePts gp) := ePts.injective.subsingleton
    have hnePts : Nonempty (π.fibrePts gp) := by
      by_contra h
      have hemp : IsEmpty (π.fibrePts gp) := not_nonempty_iff.mp h
      rw [Finset.sum_eq_zero (fun r _ => (hemp.false r).elim)] at hsum
      omega
    obtain ⟨r₀⟩ := hnePts
    have huniv : (Finset.univ : Finset (π.fibrePts gp)) = {r₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ r₀, fun r _ => Subsingleton.elim r r₀⟩
    rw [huniv, Finset.sum_singleton] at hsum ⊢
    rw [hsum]
    norm_num
  · intro hdne
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq d Nat.zero_lt_two
    have hs0 : s ≠ 0 := fun h0 => hdne (by rw [← hs, h0, zero_pow (by norm_num)])
    have h2s : (2 : Ω) * s ≠ 0 := mul_ne_zero (by norm_num) hs0
    let ev1 : S →+* Ω :=
      Ideal.Quotient.lift I (Polynomial.evalRingHom s) fun q hq => by
        dsimp only [I] at hq
        rw [Ideal.mem_span_singleton] at hq
        obtain ⟨r, rfl⟩ := hq
        simp [hs]
    let ev2 : S →+* Ω :=
      Ideal.Quotient.lift I (Polynomial.evalRingHom (-s)) fun q hq => by
        dsimp only [I] at hq
        rw [Ideal.mem_span_singleton] at hq
        obtain ⟨r, rfl⟩ := hq
        simp [hs]
    have hev1_surj : Function.Surjective ev1 := fun a =>
      ⟨Ideal.Quotient.mk I (Polynomial.C a), Polynomial.eval_C⟩
    have hev2_surj : Function.Surjective ev2 := fun a =>
      ⟨Ideal.Quotient.mk I (Polynomial.C a), Polynomial.eval_C⟩
    let m1 : MaximalSpectrum S := ⟨RingHom.ker ev1, RingHom.ker_isMaximal_of_surjective ev1 hev1_surj⟩
    let m2 : MaximalSpectrum S := ⟨RingHom.ker ev2, RingHom.ker_isMaximal_of_surjective ev2 hev2_surj⟩
    have hm12 : m1 ≠ m2 := by
      intro heq
      have hmem1 : Ideal.Quotient.mk I (Polynomial.X - Polynomial.C s) ∈ m1.asIdeal := by
        change Polynomial.eval s (Polynomial.X - Polynomial.C s) = 0
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
      rw [heq] at hmem1
      change Polynomial.eval (-s) (Polynomial.X - Polynomial.C s) = 0 at hmem1
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hmem1
      apply h2s
      linear_combination -hmem1
    let r1 : π.fibrePts gp := ePts.symm m1
    let r2 : π.fibrePts gp := ePts.symm m2
    have hr12 : r1 ≠ r2 := fun h => hm12 (ePts.symm.injective h)
    have hsum1 := hsum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r1)] at hsum1
    have hr2_mem : r2 ∈ (Finset.univ : Finset (π.fibrePts gp)).erase r1 :=
      Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_univ r2⟩
    rw [← Finset.add_sum_erase _ _ hr2_mem] at hsum1
    have h1 := π.one_le_ramificationIdx gp r1
    have h2 := π.one_le_ramificationIdx gp r2
    have hrest : ∑ r ∈ ((Finset.univ : Finset (π.fibrePts gp)).erase r1).erase r2,
        π.ramificationIdx gp r = 0 := by omega
    have hall1 : ∀ r : π.fibrePts gp, π.ramificationIdx gp r = 1 := by
      intro r
      by_cases hr1 : r = r1
      · subst hr1; omega
      · by_cases hr2 : r = r2
        · subst hr2; omega
        · exfalso
          have hrmem : r ∈ ((Finset.univ : Finset (π.fibrePts gp)).erase r1).erase r2 :=
            Finset.mem_erase.mpr ⟨hr2, Finset.mem_erase.mpr ⟨hr1, Finset.mem_univ r⟩⟩
          have hge1 := π.one_le_ramificationIdx gp r
          have hle0 := Finset.single_le_sum (fun x _ => Nat.zero_le (π.ramificationIdx gp x)) hrmem
          omega
    exact Finset.sum_eq_zero fun r _ => by rw [hall1 r]; simp

/-! ## Section 3: Galois-Orbit Matching (`w_K = w_K_poly`) -/

private lemma ddmm_isGalois_normedAlgCl (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K] :
    IsGalois K (NormedAlgCl K) := by
  have _ : Algebra.IsAlgebraic K (NormedAlgCl K) := inferInstance
  have _ : Algebra.IsIntegral K (NormedAlgCl K) := Algebra.IsAlgebraic.isIntegral
  have _ : Algebra.IsSeparable K (NormedAlgCl K) :=
    Algebra.IsSeparable.of_integral K (NormedAlgCl K)
  have _ : Normal K (NormedAlgCl K) := ⟨fun _ => IsAlgClosed.splits _⟩
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
private lemma ddmm_kBarPoint_dichotomy {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (x : KBarPoint (projectiveLine K)) :
    x = ddmmInfinityKBarPoint K ∨ ∃ α : NormedAlgCl K, x = ddmmKBarPointOfAffineCoord K α := by
  by_cases hx : x.1.base (SimplyBranched.Padic.specFieldPoint (NormedAlgCl K)) ∈ A1Open (Spec (.of K))
  · right
    let g := IsOpenImmersion.lift (A1Open (Spec (.of K))).ι x.1 (by
      rintro _ ⟨z, rfl⟩
      exact ⟨⟨x.1.base z, by
        rw [Subsingleton.elim z (SimplyBranched.Padic.specFieldPoint (NormedAlgCl K))]
        exact hx⟩, rfl⟩)
    have hg : g ≫ (A1Open (Spec (.of K))).ι = x.1 := IsOpenImmersion.lift_fac _ _ _
    let Φ : CommRingCat.of K[X] ⟶ CommRingCat.of (NormedAlgCl K) :=
      (Scheme.ΓSpecIso (.of K[X])).inv ≫ (g ≫ (A1SpecIso K).hom).appTop ≫
        (Scheme.ΓSpecIso (.of (NormedAlgCl K))).hom
    let φ : K[X] →+* NormedAlgCl K := Φ.hom
    have hg_spec : g ≫ (A1SpecIso K).hom = Spec.map (CommRingCat.ofHom φ) := by
      apply AlgebraicGeometry.ext_of_isAffine
      rw [← cancel_mono (Scheme.ΓSpecIso (.of (NormedAlgCl K))).hom, Scheme.ΓSpecIso_naturality]
      change _ = (Scheme.ΓSpecIso (.of K[X])).hom ≫ Φ
      simp only [Φ, Iso.hom_inv_id_assoc]
    have hstr : Spec.map (CommRingCat.ofHom φ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K K[X])) =
        Spec.map (CommRingCat.ofHom (algebraMap K (NormedAlgCl K))) := by
      rw [← hg_spec, Category.assoc, ddmmA1SpecIso_hom_over, ← Category.assoc, hg, x.2]
    have hcomm : ∀ c : K, φ (algebraMap K K[X] c) = algebraMap K (NormedAlgCl K) c := fun c => by
      have h1 := congrArg (fun f : Spec (.of (NormedAlgCl K)) ⟶ Spec (.of K) =>
        ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫
          (Scheme.ΓSpecIso (.of (NormedAlgCl K))).hom).hom c) hstr
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at h1
      simpa only [← Category.assoc _ (Spec.map _).appTop, ← Scheme.ΓSpecIso_inv_naturality,
        Category.assoc _ (Scheme.ΓSpecIso _).inv, Iso.inv_hom_id, Category.comp_id,
        CommRingCat.hom_ofHom, RingHom.comp_apply] using h1
    let φ_alg : K[X] →ₐ[K] NormedAlgCl K := { toRingHom := φ, commutes' := hcomm }
    have hφ_eq : φ = (Polynomial.aeval (R := K) (φ Polynomial.X)).toRingHom :=
      congrArg AlgHom.toRingHom (Polynomial.algHom_ext
        (show φ_alg Polynomial.X = Polynomial.aeval (φ Polynomial.X) Polynomial.X from
          (Polynomial.aeval_X (φ Polynomial.X)).symm))
    refine ⟨φ Polynomial.X, Subtype.ext ?_⟩
    rw [← hg, ← Iso.hom_inv_id_assoc (A1SpecIso K) (A1Open (Spec (.of K))).ι,
      ← Category.assoc g (A1SpecIso K).hom, hg_spec]
    conv_lhs => rw [hφ_eq]
    rfl
  · left
    exact Subtype.ext ((notMem_A1Open_iff_eq_infinity x.1 x.2).mp hx)

private lemma ddmm_fieldOfKBarPoint_kBarPointOfAffineCoord {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (α : NormedAlgCl K) :
    fieldOfKBarPoint (ddmmKBarPointOfAffineCoord K α) = K⟮α⟯ := by
  have _ := ddmm_isGalois_normedAlgCl K
  have hstab : MulAction.stabilizer (NormedAlgCl K ≃ₐ[K] NormedAlgCl K)
      (ddmmKBarPointOfAffineCoord K α) = K⟮α⟯.fixingSubgroup := by
    ext σ
    rw [MulAction.mem_stabilizer_iff, ddmmKBarPointOfAffineCoord_smul,
      ddmmKBarPointOfAffineCoord_inj.eq_iff, IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun h y hy => ?_, fun h => h α (IntermediateField.mem_adjoin_simple_self K α)⟩
    have hadj : K⟮α⟯ ≤ IntermediateField.fixedField (Subgroup.closure {σ}) :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => by
        rw [Set.mem_singleton_iff.mp hz]
        rintro ⟨τ, hτ⟩
        change τ α = α
        induction hτ using Subgroup.closure_induction with
        | mem _ hg => rw [Set.mem_singleton_iff.mp hg]; exact h
        | one => rfl
        | mul _ _ _ _ hx hy => simp [AlgEquiv.mul_apply, hx, hy]
        | inv g _ hx => exact ((Equiv.eq_symm_apply g.toEquiv).mpr hx).symm
    exact hadj hy ⟨σ, Subgroup.subset_closure rfl⟩
  dsimp only [fieldOfKBarPoint]
  rw [hstab, InfiniteGalois.fixedField_fixingSubgroup]

private def ddmm_fieldOfKBarPoint_smulEquiv {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {D : SmoothCurve K}
    (σ : NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (x : KBarPoint D) :
    fieldOfKBarPoint x ≃ₐ[K] fieldOfKBarPoint (σ • x) where
  toFun y := ⟨σ y.1, fun τ => by
    have hc : σ⁻¹ * τ.1 * σ ∈ MulAction.stabilizer (NormedAlgCl K ≃ₐ[K] NormedAlgCl K) x := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, MulAction.mem_stabilizer_iff.mp τ.2,
        ← mul_smul, inv_mul_cancel, one_smul]
    change τ.1 (σ y.1) = σ y.1
    calc τ.1 (σ y.1) = σ ((σ⁻¹ * τ.1 * σ) y.1) := by simp [AlgEquiv.mul_apply]
      _ = σ y.1 := congrArg σ (y.2 ⟨_, hc⟩)⟩
  invFun y := ⟨σ⁻¹ y.1, fun τ => by
    have hc : σ * τ.1 * σ⁻¹ ∈ MulAction.stabilizer (NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (σ • x) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← mul_smul σ⁻¹ σ x, inv_mul_cancel,
        one_smul, MulAction.mem_stabilizer_iff.mp τ.2]
    change τ.1 (σ⁻¹ y.1) = σ⁻¹ y.1
    calc τ.1 (σ⁻¹ y.1) = σ⁻¹ ((σ * τ.1 * σ⁻¹) y.1) := by simp [AlgEquiv.mul_apply]
      _ = σ⁻¹ y.1 := by
        have hy := y.2 ⟨σ * τ.1 * σ⁻¹, hc⟩
        change (σ * τ.1 * σ⁻¹) y.1 = y.1 at hy
        exact congrArg (fun z => σ⁻¹ z) hy⟩
  left_inv y := Subtype.ext (σ.symm_apply_apply y.1)
  right_inv y := Subtype.ext (σ.apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul σ _ _)
  map_add' _ _ := Subtype.ext (map_add σ _ _)
  commutes' c := Subtype.ext (σ.commutes c)

set_option backward.isDefEq.respectTransparency false in
private lemma ddmm_fibre_ramificationIdx_smul {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (σ : NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (x : KBarPoint D) :
    let _ : Fintype (π.fibrePts (geomPointOfKBarPoint (σ • x))) := Fintype.ofFinite _
    let _ : Fintype (π.fibrePts (geomPointOfKBarPoint x)) := Fintype.ofFinite _
    ∃ e : π.fibrePts (geomPointOfKBarPoint (σ • x)) ≃ π.fibrePts (geomPointOfKBarPoint x),
      ∀ r, π.ramificationIdx (geomPointOfKBarPoint x) (e r) =
        π.ramificationIdx (geomPointOfKBarPoint (σ • x)) r := by
  intro _ _
  let eSpec := Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op
  let y₁ : GeomPoint D.toScheme := ⟨NormedAlgCl K, (σ • x).1⟩
  let y₂ : GeomPoint D.toScheme := ⟨NormedAlgCl K, x.1⟩
  let F₁ := geomFibre π.toHom y₁
  let F₂ := geomFibre π.toHom y₂
  let p₁ : F₁ ⟶ Spec (.of (NormedAlgCl K)) := pullback.snd π.toHom y₁.toHom
  let p₂ : F₂ ⟶ Spec (.of (NormedAlgCl K)) := pullback.snd π.toHom y₂.toHom
  let eF : F₁ ≅ F₂ := pullbackMapIso' (Iso.refl _) eSpec (Iso.refl _) (by simp)
    (by dsimp [y₁, y₂]; rw [Category.comp_id]; rfl)
  have heF : eF.hom ≫ p₂ = p₁ ≫ eSpec.hom := by
    dsimp [eF, pullbackMapIso', p₁, p₂]; rw [pullback.map_snd]
  refine ⟨eF.hom.homeomorph.toEquiv, fun r => ?_⟩
  let r' : (F₁ : Scheme) := r
  let _ : Algebra (NormedAlgCl K) (F₁.presheaf.stalk r') := geomFibreStalkAlgebra π.toHom y₁ r'
  let _ : Algebra (NormedAlgCl K) (F₂.presheaf.stalk (eF.hom.base r')) :=
    geomFibreStalkAlgebra π.toHom y₂ (eF.hom.base r')
  let j : F₂.presheaf.stalk (eF.hom.base r') ≃+* F₁.presheaf.stalk r' :=
    (asIso (eF.hom.stalkMap r')).commRingCatIsoToRingEquiv
  have hj_comm : (algebraMap (NormedAlgCl K) (F₁.presheaf.stalk r')).comp σ.toRingHom =
      j.toRingHom.comp (algebraMap (NormedAlgCl K) (F₂.presheaf.stalk (eF.hom.base r'))) := by
    ext c
    have hmor : CommRingCat.ofHom σ.toRingEquiv.toRingHom ≫
          (Scheme.ΓSpecIso (.of (NormedAlgCl K))).inv ≫ p₁.appTop ≫
          F₁.presheaf.germ ⊤ r' (Set.mem_univ _) =
        (Scheme.ΓSpecIso (.of (NormedAlgCl K))).inv ≫ p₂.appTop ≫
          F₂.presheaf.germ ⊤ (eF.hom.base r') (Set.mem_univ _) ≫ eF.hom.stalkMap r' := by
      have happ : p₂.appTop ≫ eF.hom.appTop = eSpec.hom.appTop ≫ p₁.appTop := by
        rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, heF]
      have hnat : (Scheme.ΓSpecIso (.of (NormedAlgCl K))).inv ≫ eSpec.hom.appTop =
          CommRingCat.ofHom σ.toRingEquiv.toRingHom ≫
            (Scheme.ΓSpecIso (.of (NormedAlgCl K))).inv :=
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ.toRingEquiv.toRingHom)).symm
      have hgerm : F₂.presheaf.germ ⊤ (eF.hom.base r') (Set.mem_univ _) ≫ eF.hom.stalkMap r' =
          eF.hom.appTop ≫ F₁.presheaf.germ ⊤ r' (Set.mem_univ _) :=
        Scheme.Hom.germ_stalkMap eF.hom ⊤ r' (Set.mem_univ _)
      rw [hgerm, ← Category.assoc _ p₂.appTop, ← Category.assoc _ eF.hom.appTop,
        Category.assoc (Scheme.ΓSpecIso _).inv, happ,
        ← Category.assoc (Scheme.ΓSpecIso _).inv eSpec.hom.appTop, hnat,
        Category.assoc, Category.assoc]
    exact congrArg (fun φ : CommRingCat.of (NormedAlgCl K) ⟶ F₁.presheaf.stalk r' => φ.hom c) hmor
  change Module.finrank (NormedAlgCl K) (F₂.presheaf.stalk (eF.hom.base r')) =
    Module.finrank (NormedAlgCl K) (F₁.presheaf.stalk r')
  exact Algebra.finrank_eq_of_equiv_equiv σ.toRingEquiv j hj_comm

private lemma ddmm_w_K_term_eq_of_smul (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C D : SmoothCurve K} (π : CurveCover K C D)
    (σ : NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (x : KBarPoint D) :
    (if hfin : FiniteDimensional K (fieldOfKBarPoint (σ • x)) then
      let _ : Fintype (π.fibrePts (geomPointOfKBarPoint (σ • x))) := Fintype.ofFinite _
      ∑ r : π.fibrePts (geomPointOfKBarPoint (σ • x)),
        ((π.ramificationIdx (geomPointOfKBarPoint (σ • x)) r : ℤ) - 1) *
          @localWildTerm p _ K (fieldOfKBarPoint (σ • x)) _ _ _ _ _ _ _ hfin
    else 0) =
    (if hfin : FiniteDimensional K (fieldOfKBarPoint x) then
      let _ : Fintype (π.fibrePts (geomPointOfKBarPoint x)) := Fintype.ofFinite _
      ∑ r : π.fibrePts (geomPointOfKBarPoint x),
        ((π.ramificationIdx (geomPointOfKBarPoint x) r : ℤ) - 1) *
          @localWildTerm p _ K (fieldOfKBarPoint x) _ _ _ _ _ _ _ hfin
    else 0) := by
  let e_field := ddmm_fieldOfKBarPoint_smulEquiv σ x
  have hfin_iff : FiniteDimensional K (fieldOfKBarPoint (σ • x)) ↔
      FiniteDimensional K (fieldOfKBarPoint x) :=
    ⟨fun _ => Module.Finite.equiv e_field.symm.toLinearEquiv,
      fun _ => Module.Finite.equiv e_field.toLinearEquiv⟩
  by_cases hfin : FiniteDimensional K (fieldOfKBarPoint x)
  · have hfin' : FiniteDimensional K (fieldOfKBarPoint (σ • x)) := hfin_iff.mpr hfin
    rw [dite_eq_left hfin', dite_eq_left hfin, localWildTerm_congr p K e_field.symm]
    obtain ⟨e, he⟩ := ddmm_fibre_ramificationIdx_smul π σ x
    exact Finset.sum_equiv e (by simp) fun r _ => by rw [he r]
  · rw [dite_eq_right (mt hfin_iff.mp hfin), dite_eq_right hfin]

/-- If `π_H : H → ℙ¹_K` is étale at `∞`, `f ∈ K[X]` is monic separable, and the affine
ramification sum at `α ∈ NormedAlgCl K` is `1` when `f(α) = 0` and `0` otherwise, then
`w_K p π_H = w_K_poly p K f`. -/
lemma w_K_eq_w_K_poly_of_branch_counts (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (hinf : π_H.isEtaleAtGeomPoint (infinityGeomPoint K))
    (f : Polynomial K) (hf_monic : f.Monic) (hf_sep : Polynomial.Separable f)
    (hcount : ∀ α : NormedAlgCl K,
      let gp := geomPointOfKBarPoint (ddmmKBarPointOfAffineCoord K α)
      let _ : Fintype (π_H.fibrePts gp) := Fintype.ofFinite _
      (Polynomial.aeval α f = 0 →
        (∑ r : π_H.fibrePts gp, ((π_H.ramificationIdx gp r : ℤ) - 1)) = 1) ∧
      (Polynomial.aeval α f ≠ 0 →
        (∑ r : π_H.fibrePts gp, ((π_H.ramificationIdx gp r : ℤ) - 1)) = 0)) :
    w_K p π_H = w_K_poly p K f := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have _ := ddmm_isGalois_normedAlgCl K
  let Kbar := NormedAlgCl K
  have hnodup : (f.aroots Kbar).Nodup :=
    Polynomial.nodup_roots (hf_sep.map (f := algebraMap K Kbar))
  apply Int.cast_injective (α := ℚ)
  let s_roots : Finset Kbar := (f.aroots Kbar).toFinset
  let π_orb : Kbar → Quotient (MulAction.orbitRel (Kbar ≃ₐ[K] Kbar) (KBarPoint (projectiveLine K))) :=
    fun α => ⟦ddmmKBarPointOfAffineCoord K α⟧
  let B_fin := s_roots.image π_orb
  let term : Quotient (MulAction.orbitRel (Kbar ≃ₐ[K] Kbar) (KBarPoint (projectiveLine K))) → ℤ :=
    fun b =>
      let x := Quotient.out b
      if hfin : FiniteDimensional K (fieldOfKBarPoint x) then
        let _ : Fintype (π_H.fibrePts (geomPointOfKBarPoint x)) := Fintype.ofFinite _
        ∑ r : π_H.fibrePts (geomPointOfKBarPoint x),
          ((π_H.ramificationIdx (geomPointOfKBarPoint x) r : ℤ) - 1) *
            @localWildTerm p _ K (fieldOfKBarPoint x) _ _ _ _ _ _ _ hfin
      else 0
  have hsupp : Function.support term ⊆ (B_fin : Set _) := by
    intro b hb
    generalize hx_def : Quotient.out b = x
    rcases ddmm_kBarPoint_dichotomy x with hinf_eq | ⟨α, hα_eq⟩
    · subst hinf_eq
      exfalso; apply hb
      dsimp only [term]; rw [hx_def]; split_ifs with hfin
      · exact Finset.sum_eq_zero fun r _ => by
          change ((π_H.ramificationIdx (infinityGeomPoint K) r : ℤ) - 1) * _ = 0
          rw [hinf r]; simp
      · rfl
    · subst hα_eq
      rw [(Quotient.out_eq b).symm.trans (congrArg Quotient.mk'' hx_def)]
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr ?_, rfl⟩)
      by_contra hnot
      have hne0 : Polynomial.aeval α f ≠ 0 := fun h0 =>
        hnot (Polynomial.mem_aroots.mpr ⟨hf_monic.ne_zero, h0⟩)
      have hsum0 := (hcount α).2 hne0
      apply hb
      dsimp only [term]; rw [hx_def]; split_ifs with hfin
      · let _ : Fintype (π_H.fibrePts (geomPointOfKBarPoint (ddmmKBarPointOfAffineCoord K α))) :=
          Fintype.ofFinite _
        rw [← Finset.sum_mul, hsum0, zero_mul]
      · rfl
  rw [show w_K p π_H = ∑ b ∈ B_fin, term b from finsum_eq_sum_of_support_subset _ hsupp,
    Int.cast_sum, w_K_poly_eq_sum_aroots p K hf_monic.ne_zero, Finset.sum_multiset_map_count,
    ← Finset.sum_fiberwise_of_maps_to (s := s_roots) (t := B_fin) (g := π_orb)
      (fun _ hα => Finset.mem_image_of_mem _ hα)]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨α₀, hα₀, rfl⟩ := Finset.mem_image.mp hb
  have hfin_α₀ : FiniteDimensional K K⟮α₀⟯ :=
    IntermediateField.adjoin.finiteDimensional (IsGalois.integral K α₀)
  have hfin_x : FiniteDimensional K (fieldOfKBarPoint (ddmmKBarPointOfAffineCoord K α₀)) := by
    rw [ddmm_fieldOfKBarPoint_kBarPointOfAffineCoord]; exact hfin_α₀
  let _ : Fintype (K⟮α₀⟯ →ₐ[K] Kbar) :=
    IntermediateField.fintypeOfAlgHomAdjoinIntegral K (IsGalois.integral K α₀)
  let eval_α : (K⟮α₀⟯ →ₐ[K] Kbar) → Kbar :=
    fun φ => φ ⟨α₀, IntermediateField.mem_adjoin_simple_self K α₀⟩
  have hcard_eq : (s_roots.filter (fun α => π_orb α = π_orb α₀)).card =
      Fintype.card (K⟮α₀⟯ →ₐ[K] Kbar) := by
    symm; rw [← Finset.card_univ]; refine Finset.card_nbij eval_α ?_ ?_ ?_
    · intro φ _
      simp only [Finset.mem_coe, Finset.mem_filter, s_roots, Multiset.mem_toFinset,
        Polynomial.mem_aroots]
      let σ : Kbar ≃ₐ[K] Kbar :=
        AlgEquiv.ofBijective (φ.liftNormal Kbar) (AlgHom.normal_bijective K Kbar Kbar _)
      have hσα : σ α₀ = eval_α φ := by
        simpa [σ, eval_α] using AlgHom.liftNormal_commutes φ Kbar ⟨α₀, _⟩
      have hrt0 : Polynomial.aeval α₀ f = 0 :=
        (Polynomial.mem_aroots.mp (Multiset.mem_toFinset.mp hα₀)).2
      refine ⟨⟨hf_monic.ne_zero, ?_⟩,
        Quotient.sound ⟨σ, by dsimp only; rw [ddmmKBarPointOfAffineCoord_smul, hσα]⟩⟩
      change Polynomial.aeval (eval_α φ) f = 0
      rw [← hσα, Polynomial.aeval_algHom_apply σ α₀ f, hrt0, map_zero]
    · intro φ₁ _ φ₂ _ h12
      exact IntermediateField.adjoin_algHom_ext K fun z hz => by
        obtain rfl := Set.mem_singleton_iff.mp hz; exact h12
    · intro α hα
      rw [Finset.mem_coe, Finset.mem_filter] at hα
      obtain ⟨σ, hσ⟩ := Quotient.exact hα.2
      dsimp only at hσ
      exact ⟨σ.toAlgHom.comp (IsScalarTower.toAlgHom K K⟮α₀⟯ Kbar), by simp,
        ddmmKBarPointOfAffineCoord_inj (by
          dsimp only [eval_α, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom]
          rw [IntermediateField.algebraMap_apply, ← ddmmKBarPointOfAffineCoord_smul]
          exact hσ)⟩
  have hfin_card : (Fintype.card (K⟮α₀⟯ →ₐ[K] Kbar) : ℚ) = (Module.finrank K K⟮α₀⟯ : ℚ) := by
    rw [← Nat.card_eq_fintype_card,
      IntermediateField.card_algHom_adjoin_integral K (IsGalois.integral K α₀)
        (IsGalois.separable K α₀) (IsGalois.splits K α₀),
      IntermediateField.adjoin.finrank (IsGalois.integral K α₀)]
  have hcnt1 : ∀ α ∈ s_roots, (f.aroots Kbar).count α = 1 := fun α hα =>
    Multiset.nodup_iff_count_eq_one.mp hnodup α (Multiset.mem_toFinset.mp hα)
  have hterm_const : ∀ α ∈ s_roots.filter (fun α => π_orb α = π_orb α₀),
      ((f.aroots Kbar).count α) • ((localWildTerm p K K⟮α⟯ : ℚ) / (Module.finrank K K⟮α⟯ : ℚ)) =
      (localWildTerm p K K⟮α₀⟯ : ℚ) / (Module.finrank K K⟮α₀⟯ : ℚ) := fun α hα => by
    obtain ⟨σ, hσ⟩ := Quotient.exact (Finset.mem_filter.mp hα).2
    have hσα : σ α₀ = α :=
      ddmmKBarPointOfAffineCoord_inj (by rw [← ddmmKBarPointOfAffineCoord_smul]; exact hσ)
    have _ : FiniteDimensional K K⟮α⟯ :=
      IntermediateField.adjoin.finiteDimensional (IsGalois.integral K α)
    let e_f : K⟮α₀⟯ ≃ₐ[K] K⟮α⟯ :=
      (IntermediateField.equivOfEq (ddmm_fieldOfKBarPoint_kBarPointOfAffineCoord α₀).symm).trans
        ((ddmm_fieldOfKBarPoint_smulEquiv σ (ddmmKBarPointOfAffineCoord K α₀)).trans
          (IntermediateField.equivOfEq (by
            rw [ddmmKBarPointOfAffineCoord_smul, hσα, ddmm_fieldOfKBarPoint_kBarPointOfAffineCoord])))
    rw [hcnt1 α (Finset.mem_filter.mp hα).1, one_nsmul,
      localWildTerm_congr p K e_f.symm, e_f.toLinearEquiv.finrank_eq]
  rw [Finset.sum_congr rfl hterm_const, Finset.sum_const, nsmul_eq_mul, hcard_eq, hfin_card,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
  obtain ⟨σ₀, hσ₀⟩ := Quotient.exact (Quotient.out_eq (π_orb α₀))
  have hterm₀ : term (π_orb α₀) =
      let gp := geomPointOfKBarPoint (ddmmKBarPointOfAffineCoord K α₀)
      let _ : Fintype (π_H.fibrePts gp) := Fintype.ofFinite _
      ∑ r : π_H.fibrePts gp, ((π_H.ramificationIdx gp r : ℤ) - 1) *
        @localWildTerm p _ K (fieldOfKBarPoint (ddmmKBarPointOfAffineCoord K α₀)) _ _ _ _ _ _ _ hfin_x := by
    have hsm := ddmm_w_K_term_eq_of_smul p π_H σ₀ (ddmmKBarPointOfAffineCoord K α₀)
    dsimp only at hσ₀
    rw [hσ₀] at hsm
    exact hsm.trans (dite_eq_left hfin_x)
  let _ : Fintype (π_H.fibrePts (geomPointOfKBarPoint (ddmmKBarPointOfAffineCoord K α₀))) :=
    Fintype.ofFinite _
  have hrt₀ : Polynomial.aeval α₀ f = 0 :=
    (Polynomial.mem_aroots.mp (Multiset.mem_toFinset.mp hα₀)).2
  have hsum_int := (hcount α₀).1 hrt₀
  have _ := hfin_x
  rw [hterm₀, ← Finset.sum_mul, hsum_int, one_mul,
    localWildTerm_congr p K
      (IntermediateField.equivOfEq (ddmm_fieldOfKBarPoint_kBarPointOfAffineCoord α₀)).symm]

/-! ## Section 4: Main Theorem -/

/-- For a degree-2 cover `π_H : H → ℙ¹_K` over a finite extension `K / ℚ_[p]` that is
étale at `∞` and admits an affine hyperelliptic model `y² = c·f(x)` over `𝔸¹_K`,
`w_K p π_H = w_K_poly p K f`. -/
theorem w_K_eq_w_K_poly_of_hyperelliptic (p : ℕ) [Fact p.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (hdeg : π_H.deg = 2) (hinf : π_H.isEtaleAtGeomPoint (infinityGeomPoint K))
    (c : K) (f : Polynomial K) (hmodel : IsHyperellipticAffineModel π_H c f) :
    w_K p π_H = w_K_poly p K f := by
  have hmodel' := hmodel
  obtain ⟨hc0, hf_monic, hf_sep, _, _⟩ := hmodel'
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hcharBar : CharZero (NormedAlgCl K) :=
    charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K (NormedAlgCl K))
  refine w_K_eq_w_K_poly_of_branch_counts p π_H hinf f hf_monic hf_sep fun α => ?_
  have heqv := hyperelliptic_geomFibre_ringEquiv π_H c f hmodel α
  have hsum := @deg_two_quad_fibre_ramification_sum K _ H π_H hdeg
    (geomPointOfKBarPoint (ddmmKBarPointOfAffineCoord K α)) hcharBar
    (algebraMap K (NormedAlgCl K) c * Polynomial.aeval α f) heqv
  have hc_ne : algebraMap K (NormedAlgCl K) c ≠ 0 := fun h0 =>
    hc0 ((FaithfulSMul.algebraMap_injective K (NormedAlgCl K)) (h0.trans (map_zero _).symm))
  refine ⟨fun h0 => hsum.1 ?_, fun hne => hsum.2 ?_⟩
  · change algebraMap K (NormedAlgCl K) c * Polynomial.aeval α f = 0
    rw [h0, mul_zero]
  · change algebraMap K (NormedAlgCl K) c * Polynomial.aeval α f ≠ 0
    exact mul_ne_zero hc_ne hne

end SimplyBranched.Conductors.DDMM
