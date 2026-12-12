/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreCoverHelpers
public import SimplyBranched.Conductors.DDMM.SpecialFibreAnFactors
public import SimplyBranched.Conductors.DDMM.ClusterCoverGeneric

/-!
# Special-Fibre Cover Chart Isomorphisms (`coverRing S i ⊗[𝒪_L] k̄`)

Identifies the geometric special-fibre ring `coverRing S i ⊗[𝒪_L] k̄` for the even/smooth chart types:
1. `∞`-chart (`coverChartInfEquiv`): `≃ₐ[k̄] QuadExt (Away denomInfBar) (hyperellipticInfPoly (compPoly R₀))`.
2. `s^{sm}`-chart (`coverChartSmEquiv`): `≃ₐ[k̄] QuadExt (Away (denomSmBar s)) (compPoly s)`.
3. Even `t^{an}`-chart (`coverChartAnEvenEquiv`): `≃ₐ[k̄] AlgFiberProd (evAnEvenParent t) (evAnEvenChild t)`
   over `k̄ × k̄` (2 nodes!).
Generic `QuadExt`/fiber-product/nodal-disjointness helpers live in `SpecialFibreCoverHelpers.lean`
and are publicly re-exported via `public import`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory
open scoped Polynomial TensorProduct IntermediateField

universe u

section SpecialFibreCoverCharts

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])

/-! ## Section 1: `∞`-Chart Cover Isomorphism -/

/-- Unit factor `uInfBar` in `Localization.Away denomInfBar` for `denomInfBar_factorization`. -/
def infUnitPoly (hR2 : 2 ≤ (polyRootSetIn L f).card) : (residueAlgCl L)[X] :=
  ∏ t ∈ properChildren f (rootProper f hR2),
    (1 - Polynomial.C (childCenterBar ϖ hϖ f (rootProper f hR2) t) * Polynomial.X) ^ (t.card / 2)

omit [FiniteDimensional K L] in
lemma infUnitPoly_isUnit (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    IsUnit (algebraMap (residueAlgCl L)[X] (Localization.Away (denomInfBar ϖ hϖ f hR2))
      (infUnitPoly ϖ hϖ f hR2)) := by
  have hfac : denomInfBar ϖ hϖ f hR2 =
      hyperellipticInfPoly (compPoly ϖ hϖ f (rootProper f hR2)) * (infUnitPoly ϖ hϖ f hR2) ^ 2 :=
    denomInfBar_factorization ϖ hϖ f hf_sep hf_even hf_splits hR2
  have hu : IsUnit (algebraMap (residueAlgCl L)[X] (Localization.Away (denomInfBar ϖ hϖ f hR2))
      (hyperellipticInfPoly (compPoly ϖ hϖ f (rootProper f hR2)) * (infUnitPoly ϖ hϖ f hR2) ^ 2)) := by
    rw [← hfac]; exact IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, map_pow] at hu
  exact (isUnit_pow_iff (by norm_num : 2 ≠ 0)).mp (isUnit_of_mul_isUnit_right hu)

def coverInfScale (S : ClusterScaling (p := p) ϖ hϖ c f) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    RatFunc L :=
  (zInfCoord ϖ hϖ f hR2) ^ (f.natDegree / 2) / ratC (S.β (rootProper f hR2))

lemma coverInfScale_ne_zero (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    coverInfScale (p := p) ϖ hϖ c f S hR2 ≠ 0 := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hz_ne : zInfCoord ϖ hϖ f hR2 ≠ 0 :=
    inv_ne_zero (div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)))
  exact div_ne_zero (pow_ne_zero _ hz_ne) ((map_ne_zero _).mpr (S.β_ne (rootProper f hR2)))

lemma coverInf_hsq_mem (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (coverInfScale (p := p) ϖ hϖ c f S hR2) ^ 2 *
      fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈ ringInf ϖ hϖ f hR2 :=
  (coverRingInf_sq_eq (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2).symm ▸
    ringInfPre_le_ringInf ϖ hϖ f hR2 (denomInf_mem_ringInfPre ϖ hϖ f hR2)

def coverInfQuadEquiv (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2 ≃ₐ[normRingOfIntegers L]
      QuadExt (ringInf ϖ hϖ f hR2)
        ⟨(coverInfScale (p := p) ϖ hϖ c f S hR2) ^ 2 *
          fRat (algebraMap K L c) (f.map (algebraMap K L)),
          coverInf_hsq_mem (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2⟩ :=
  AlgEquiv.ofRingEquiv
    (f := (quadCoverEquivQuadExt c f (ringInf ϖ hϖ f hR2)
      (coverInfScale (p := p) ϖ hϖ c f S hR2)
      (coverInfScale_ne_zero (p := p) ϖ hϖ c f S hR2)
      (coverInf_hsq_mem (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2)).symm)
    (fun _ => QuadExt.ext rfl (Subtype.ext (zero_div _)))

lemma coverInf_he_h (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let A := Localization.Away (denomInfBar ϖ hϖ f hR2)
    chartBaseInfEquiv ϖ hϖ f hR2
      ((⟨(coverInfScale (p := p) ϖ hϖ c f S hR2) ^ 2 *
        fRat (algebraMap K L c) (f.map (algebraMap K L)),
        coverInf_hsq_mem (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2⟩ : ringInf ϖ hϖ f hR2)
        ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      (infUnitPoly_isUnit ϖ hϖ f hf_sep hf_even hf_splits hR2).unit.1 ^ 2 *
        algebraMap (residueAlgCl L)[X] A (hyperellipticInfPoly (compPoly ϖ hϖ f (rootProper f hR2))) := by
  intro _ A
  have hhA : (⟨(coverInfScale (p := p) ϖ hϖ c f S hR2) ^ 2 *
        fRat (algebraMap K L c) (f.map (algebraMap K L)),
        coverInf_hsq_mem (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2⟩ : ringInf ϖ hϖ f hR2) =
      ⟨denomInf ϖ hϖ f hR2, ringInfPre_le_ringInf ϖ hϖ f hR2 (denomInf_mem_ringInfPre ϖ hϖ f hR2)⟩ :=
    Subtype.ext (coverRingInf_sq_eq (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2)
  have hfac : denomInfBar ϖ hϖ f hR2 =
      hyperellipticInfPoly (compPoly ϖ hϖ f (rootProper f hR2)) * (infUnitPoly ϖ hϖ f hR2) ^ 2 :=
    denomInfBar_factorization ϖ hϖ f hf_sep hf_even hf_splits hR2
  rw [hhA, chartBaseInfEquiv_denomInf ϖ hϖ f hR2]
  exact (congrArg (algebraMap (residueAlgCl L)[X] A) hfac).trans
    (by rw [map_mul, map_pow, mul_comm, (infUnitPoly_isUnit ϖ hϖ f hf_sep hf_even hf_splits hR2).unit_spec])

/-- Exact special-fibre cover isomorphism on `∞`-chart. -/
def coverChartInfEquiv (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2 ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    let A := Localization.Away (denomInfBar ϖ hϖ f hR2)
    let _ : Algebra (residueAlgCl L) A := ((algebraMap (residueAlgCl L)[X] A).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L) (QuadExt A (algebraMap (residueAlgCl L)[X] A
        (hyperellipticInfPoly (compPoly ϖ hϖ f (rootProper f hR2))))) :=
      ((algebraMap A _).comp (algebraMap (residueAlgCl L) A)).toAlgebra
    (coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2 ⊗[normRingOfIntegers L] residueAlgCl L)
      ≃ₐ[residueAlgCl L]
    QuadExt A (algebraMap (residueAlgCl L)[X] A (hyperellipticInfPoly (compPoly ϖ hϖ f (rootProper f hR2)))) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let A := Localization.Away (denomInfBar ϖ hϖ f hR2)
  let _ : Algebra (residueAlgCl L) A := ((algebraMap (residueAlgCl L)[X] A).comp Polynomial.C).toAlgebra
  coverQuadChartEquiv
    (coverInfQuadEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2)
    (chartBaseInfEquiv ϖ hϖ f hR2)
    (coverInf_he_h (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2)

lemma coverChartInfEquiv_tmul_one (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (x : coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let A := Localization.Away (denomInfBar ϖ hϖ f hR2)
    let g : RatFunc L := (zInfCoord ϖ hϖ f hR2) ^ (f.natDegree / 2) / ratC (S.β (rootProper f hR2))
    coverChartInfEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2
        (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨chartBaseInfEquiv ϖ hϖ f hR2 ((⟨x.1.fst, x.2.1⟩ : ringInf ϖ hϖ f hR2) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)),
       algebraMap (residueAlgCl L)[X] A (infUnitPoly ϖ hϖ f hR2) *
         chartBaseInfEquiv ϖ hϖ f hR2 ((⟨x.1.snd / g, x.2.2⟩ : ringInf ϖ hϖ f hR2) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))⟩ := by
  intro _ A g
  let _ : Algebra (residueAlgCl L) A := ((algebraMap (residueAlgCl L)[X] A).comp Polynomial.C).toAlgebra
  exact coverQuadChartEquiv_tmul_one_eq
    (coverInfQuadEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2)
    (chartBaseInfEquiv ϖ hϖ f hR2)
    (coverInf_he_h (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2)
    x rfl rfl (infUnitPoly_isUnit ϖ hϖ f hf_sep hf_even hf_splits hR2).unit_spec

/-! ## Section 2: `s^{sm}`-Chart Cover Isomorphism -/

/-- Unit factor `uSmBar s` in `Localization.Away (denomSmBar s)` for `smPolyBar_factorization`. -/
def smUnitPoly (s : ProperCluster L f) : (residueAlgCl L)[X] :=
  ∏ t ∈ properChildren f s, (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f s t)) ^ (t.card / 2)

omit [FiniteDimensional K L] in
lemma smUnitPoly_isUnit (s : ProperCluster L f) :
    IsUnit (algebraMap (residueAlgCl L)[X] (Localization.Away (denomSmBar ϖ hϖ f s))
      (smUnitPoly ϖ hϖ f s)) := by
  have hdvd : (smUnitPoly ϖ hϖ f s) ^ 2 ∣ denomSmBar ϖ hϖ f s := by
    dsimp only [smUnitPoly, denomSmBar]
    rw [← Finset.prod_pow]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun t _ => ?_
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  obtain ⟨q, hq⟩ := hdvd
  have hu : IsUnit (algebraMap (residueAlgCl L)[X] (Localization.Away (denomSmBar ϖ hϖ f s))
      ((smUnitPoly ϖ hϖ f s) ^ 2 * q)) := by
    rw [← hq]; exact IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, map_pow] at hu
  exact (isUnit_pow_iff (by norm_num : 2 ≠ 0)).mp (isUnit_of_mul_isUnit_left hu)

lemma coverSm_hsq_mem (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (s : ProperCluster L f) :
    ((ratC (S.β s))⁻¹) ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈ ringSm ϖ hϖ f s :=
  (coverRingSm_sq_eq (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s).symm ▸
    mul_mem (ringSmPre_le_ringSm ϖ hϖ f s (singPolySm_mem_ringSmPre ϖ hϖ f s))
      (ringSmPre_le_ringSm ϖ hϖ f s (denomSm_mem_ringSmPre ϖ hϖ f s))

def coverSmQuadEquiv (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (s : ProperCluster L f) :
    coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s ≃ₐ[normRingOfIntegers L]
      QuadExt (ringSm ϖ hϖ f s)
        ⟨((ratC (S.β s))⁻¹) ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)),
          coverSm_hsq_mem (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s⟩ :=
  AlgEquiv.ofRingEquiv
    (f := (quadCoverEquivQuadExt c f (ringSm ϖ hϖ f s) (ratC (S.β s))⁻¹
      (inv_ne_zero ((map_ne_zero _).mpr (S.β_ne s)))
      (coverSm_hsq_mem (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s)).symm)
    (fun _ => QuadExt.ext rfl (Subtype.ext (zero_div _)))

lemma coverSm_he_h (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (s : ProperCluster L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let A := Localization.Away (denomSmBar ϖ hϖ f s)
    chartBaseSmEquiv ϖ hϖ f s
      ((⟨((ratC (S.β s))⁻¹) ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)),
        coverSm_hsq_mem (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s⟩ : ringSm ϖ hϖ f s)
        ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      (smUnitPoly_isUnit ϖ hϖ f s).unit.1 ^ 2 * algebraMap (residueAlgCl L)[X] A (compPoly ϖ hϖ f s) := by
  intro _ A
  let _ : Algebra (residueAlgCl L) A := ((algebraMap (residueAlgCl L)[X] A).comp Polynomial.C).toAlgebra
  have hhA : (⟨((ratC (S.β s))⁻¹) ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)),
        coverSm_hsq_mem (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s⟩ : ringSm ϖ hϖ f s) =
      (⟨_, ringSmPre_le_ringSm ϖ hϖ f s (singPolySm_mem_ringSmPre ϖ hϖ f s)⟩ : ringSm ϖ hϖ f s) *
      ⟨denomSm ϖ hϖ f s, ringSmPre_le_ringSm ϖ hϖ f s (denomSm_mem_ringSmPre ϖ hϖ f s)⟩ :=
    Subtype.ext (coverRingSm_sq_eq (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s)
  let singBar : (residueAlgCl L)[X] :=
    ∏ r ∈ (singChildRoots f s).attach,
      (Polynomial.X - Polynomial.C (resBar L ⟨rootOffset ϖ hϖ f s r.1,
        mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (Finset.mem_sdiff.mp r.2).1)⟩))
  have hfac : singBar * denomSmBar ϖ hϖ f s = compPoly ϖ hϖ f s * (smUnitPoly ϖ hϖ f s) ^ 2 :=
    smPolyBar_factorization ϖ hϖ f s
  calc chartBaseSmEquiv ϖ hϖ f s
        ((⟨((ratC (S.β s))⁻¹) ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)),
          coverSm_hsq_mem (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s⟩ : ringSm ϖ hϖ f s)
          ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))
      = chartBaseSmEquiv ϖ hϖ f s
          ((⟨_, ringSmPre_le_ringSm ϖ hϖ f s (singPolySm_mem_ringSmPre ϖ hϖ f s)⟩ : ringSm ϖ hϖ f s)
            ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) *
        chartBaseSmEquiv ϖ hϖ f s
          ((⟨denomSm ϖ hϖ f s, ringSmPre_le_ringSm ϖ hϖ f s (denomSm_mem_ringSmPre ϖ hϖ f s)⟩ : ringSm ϖ hϖ f s)
            ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) :=
        algEquiv_tmul_one_mul (chartBaseSmEquiv ϖ hϖ f s) hhA
    _ = algebraMap (residueAlgCl L)[X] A singBar * algebraMap (residueAlgCl L)[X] A (denomSmBar ϖ hϖ f s) :=
        congrArg₂ (· * ·) (chartBaseSmEquiv_singPolySm ϖ hϖ f s) (chartBaseSmEquiv_denomSm ϖ hϖ f s)
    _ = algebraMap (residueAlgCl L)[X] A (singBar * denomSmBar ϖ hϖ f s) :=
        ((algebraMap (residueAlgCl L)[X] A).map_mul singBar (denomSmBar ϖ hϖ f s)).symm
    _ = algebraMap (residueAlgCl L)[X] A (compPoly ϖ hϖ f s * (smUnitPoly ϖ hϖ f s) ^ 2) :=
        congrArg (algebraMap (residueAlgCl L)[X] A) hfac
    _ = (smUnitPoly_isUnit ϖ hϖ f s).unit.1 ^ 2 * algebraMap (residueAlgCl L)[X] A (compPoly ϖ hϖ f s) := by
        rw [(smUnitPoly_isUnit ϖ hϖ f s).unit_spec, (algebraMap (residueAlgCl L)[X] A).map_mul,
          (algebraMap (residueAlgCl L)[X] A).map_pow, mul_comm]

/-- Exact special-fibre cover isomorphism on `s^{sm}`-chart. -/
def coverChartSmEquiv (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (s : ProperCluster L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    let A := Localization.Away (denomSmBar ϖ hϖ f s)
    let _ : Algebra (residueAlgCl L) A := ((algebraMap (residueAlgCl L)[X] A).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L) (QuadExt A (algebraMap (residueAlgCl L)[X] A (compPoly ϖ hϖ f s))) :=
      ((algebraMap A _).comp (algebraMap (residueAlgCl L) A)).toAlgebra
    (coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s ⊗[normRingOfIntegers L] residueAlgCl L)
      ≃ₐ[residueAlgCl L]
    QuadExt A (algebraMap (residueAlgCl L)[X] A (compPoly ϖ hϖ f s)) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let A := Localization.Away (denomSmBar ϖ hϖ f s)
  let _ : Algebra (residueAlgCl L) A := ((algebraMap (residueAlgCl L)[X] A).comp Polynomial.C).toAlgebra
  coverQuadChartEquiv
    (coverSmQuadEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s)
    (chartBaseSmEquiv ϖ hϖ f s)
    (coverSm_he_h (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s)

lemma coverChartSmEquiv_tmul_one (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (s : ProperCluster L f)
    (x : coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let A := Localization.Away (denomSmBar ϖ hϖ f s)
    let g : RatFunc L := (ratC (S.β s))⁻¹
    coverChartSmEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s
        (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨chartBaseSmEquiv ϖ hϖ f s ((⟨x.1.fst, x.2.1⟩ : ringSm ϖ hϖ f s) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)),
       algebraMap (residueAlgCl L)[X] A (smUnitPoly ϖ hϖ f s) *
         chartBaseSmEquiv ϖ hϖ f s ((⟨x.1.snd / g, x.2.2⟩ : ringSm ϖ hϖ f s) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))⟩ := by
  intro _ A g
  let _ : Algebra (residueAlgCl L) A := ((algebraMap (residueAlgCl L)[X] A).comp Polynomial.C).toAlgebra
  exact coverQuadChartEquiv_tmul_one_eq
    (coverSmQuadEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s)
    (chartBaseSmEquiv ϖ hϖ f s)
    (coverSm_he_h (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s)
    x rfl rfl (smUnitPoly_isUnit ϖ hϖ f s).unit_spec

/-! ## Section 3: Even Annulus Cover Isomorphism (`coverRingAn S t ⊗[𝒪_L] k̄`) -/

/-- Parent-side 2-node evaluation `QuadExt AU (compPoly s) →ₐ[k̄] k̄ × k̄` for even `|t|`. -/
def evAnEvenParent (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    let s := parentProper f t
    let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
    let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L) (QuadExt AU (algebraMap (residueAlgCl L)[X] AU (compPoly ϖ hϖ f s))) :=
      ((algebraMap AU _).comp (algebraMap (residueAlgCl L) AU)).toAlgebra
    QuadExt AU (algebraMap (residueAlgCl L)[X] AU (compPoly ϖ hϖ f s)) →ₐ[residueAlgCl L]
      residueAlgCl L × residueAlgCl L :=
  let s := parentProper f t
  let α := childCenterBar ϖ hϖ f s t.1.1
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  have hU : (denomAnUxBar ϖ hϖ f t).eval α ≠ 0 := by
    rw [denomAnUxBar_eval_center]; exact anNodeConstBar_ne_zero ϖ hϖ f t
  let a_t : (residueAlgCl L)ˣ := Units.mk0 (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t)
    (anScaleBar_ne_zero (p := p) ϖ hϖ f hp hc S heven_d t)
  let uP_ev : (residueAlgCl L)ˣ := Units.mk0 ((anParentUnitPoly ϖ hϖ f t).eval α)
    (anParentUnitPoly_eval_center_ne_zero ϖ hϖ f t)
  have hsq : (a_t * uP_ev⁻¹).1 ^ 2 = evalLocAt α hU (algebraMap (residueAlgCl L)[X] AU (compPoly ϖ hϖ f s)) := by
    rw [evalLocAt_algebraMap]
    change (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t * ((anParentUnitPoly ϖ hϖ f t).eval α)⁻¹) ^ 2 =
      (compPoly ϖ hϖ f s).eval α
    have hu_ne : (anParentUnitPoly ϖ hϖ f t).eval α ≠ 0 := anParentUnitPoly_eval_center_ne_zero ϖ hϖ f t
    have hfac : (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t) ^ 2 =
        (compPoly ϖ hϖ f s).eval α * ((anParentUnitPoly ϖ hϖ f t).eval α) ^ 2 := by
      have h := congrArg (Polynomial.eval α) (anEvenParent_factorization ϖ hϖ f t hev)
      rw [denomAnUxBar_eval_center, Polynomial.eval_mul, Polynomial.eval_pow,
        ← anScaleBar_sq (p := p) ϖ hϖ f hp hc S heven_d t] at h
      exact h
    rw [mul_pow, inv_pow, hfac, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hu_ne), mul_one]
  quadExtEvalTwo (evalLocAt α hU) (a_t * uP_ev⁻¹) hsq

/-- Child-side 2-node evaluation `QuadExt AV (hyperellipticInfPoly (compPoly t)) →ₐ[k̄] k̄ × k̄` for even `|t|`. -/
def evAnEvenChild (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
    let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L) (QuadExt AV (algebraMap (residueAlgCl L)[X] AV
        (hyperellipticInfPoly (compPoly ϖ hϖ f t.1)))) :=
      ((algebraMap AV _).comp (algebraMap (residueAlgCl L) AV)).toAlgebra
    QuadExt AV (algebraMap (residueAlgCl L)[X] AV (hyperellipticInfPoly (compPoly ϖ hϖ f t.1))) →ₐ[residueAlgCl L]
      residueAlgCl L × residueAlgCl L :=
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  have hV : (denomAnVBar ϖ hϖ f t).eval 0 ≠ 0 := by
    rw [denomAnVBar_eval_zero]; exact anNodeConstBar_ne_zero ϖ hϖ f t
  have hsq : (1 : (residueAlgCl L)ˣ).1 ^ 2 =
      evalLocAt 0 hV (algebraMap (residueAlgCl L)[X] AV (hyperellipticInfPoly (compPoly ϖ hϖ f t.1))) := by
    rw [evalLocAt_algebraMap, Units.val_one, one_pow]
    have hfac := congrArg (Polynomial.eval 0) (anEvenChild_factorization ϖ hϖ f t hev)
    rw [denomAnVBar_eval_zero, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, anChildUnitPoly_eval_zero, one_pow, mul_one] at hfac
    exact mul_left_cancel₀ (anNodeConstBar_ne_zero ϖ hϖ f t) (by rw [mul_one]; exact hfac)
  quadExtEvalTwo (evalLocAt 0 hV) 1 hsq

lemma evAnEvenParent_surjective (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    Function.Surjective (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev) := by
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  dsimp only [evAnEvenParent]
  exact quadExtEvalTwo_surjective (resBar_two_ne_zero (L := L) hp) _ _ _

lemma evAnEvenChild_surjective (hp : 2 < p)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    Function.Surjective (evAnEvenChild ϖ hϖ f t hev) := by
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  dsimp only [evAnEvenChild]
  exact quadExtEvalTwo_surjective (resBar_two_ne_zero (L := L) hp) _ _ _

def coverAnEvenScale (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) : RatFunc L :=
  (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose *
    (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹

lemma coverAnEvenScale_ne_zero (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    coverAnEvenScale (p := p) ϖ hϖ c f hp S t ≠ 0 := by
  have hγ_ne := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.1
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hu_ne : uCoord ϖ hϖ f t ≠ 0 :=
    div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  exact inv_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hγ_ne) (pow_ne_zero _ hu_ne))

lemma coverAnEven_hsq_mem (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    (coverAnEvenScale (p := p) ϖ hϖ c f hp S t) ^ 2 *
      fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈ ringAn ϖ hϖ f t :=
  (coverRingAn_even_sq_eq (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hev).symm ▸
    ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)

lemma coverRingAn_eq_even (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t =
      quadCoverSubalgebra c f (ringAn ϖ hϖ f t)
        (coverAnEvenScale (p := p) ϖ hϖ c f hp S t)
        (coverAnEvenScale_ne_zero (p := p) ϖ hϖ c f hp S t)
        (coverAnEven_hsq_mem (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hev) := by
  dsimp only [coverRingAn, coverAnEvenScale]; rw [dite_eq_left hev]

def coverAnEvenQuadEquiv (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ≃ₐ[normRingOfIntegers L]
      QuadExt (ringAn ϖ hϖ f t)
        ⟨(coverAnEvenScale (p := p) ϖ hϖ c f hp S t) ^ 2 *
          fRat (algebraMap K L c) (f.map (algebraMap K L)),
          coverAnEven_hsq_mem (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hev⟩ :=
  AlgEquiv.ofRingEquiv
    (f := (RingEquiv.subsemiringCongr
        (congrArg Subalgebra.toSubsemiring
          (coverRingAn_eq_even (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hev))).trans
      (quadCoverEquivQuadExt c f (ringAn ϖ hϖ f t)
        (coverAnEvenScale (p := p) ϖ hϖ c f hp S t)
        (coverAnEvenScale_ne_zero (p := p) ϖ hϖ c f hp S t)
        (coverAnEven_hsq_mem (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hev)).symm)
    (fun _ => QuadExt.ext rfl (Subtype.ext (zero_div _)))

omit [FiniteDimensional K L] in
lemma coverAnEven_hU (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (denomAnUxBar ϖ hϖ f t).eval (childCenterBar ϖ hϖ f (parentProper f t) t.1.1) ≠ 0 := by
  rw [denomAnUxBar_eval_center]; exact anNodeConstBar_ne_zero ϖ hϖ f t

omit [FiniteDimensional K L] in
lemma coverAnEven_hV (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (denomAnVBar ϖ hϖ f t).eval 0 ≠ 0 := by
  rw [denomAnVBar_eval_zero]; exact anNodeConstBar_ne_zero ϖ hϖ f t

def coverAnEven_hFP (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
    let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
    let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
    AlgFiberProd (evalLocAt (childCenterBar ϖ hϖ f (parentProper f t) t.1.1) (coverAnEven_hU ϖ hϖ f t))
      (evalLocAt 0 (coverAnEven_hV ϖ hϖ f t)) :=
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  ⟨(algebraMap (residueAlgCl L)[X] AU (denomAnUxBar ϖ hϖ f t),
    algebraMap (residueAlgCl L)[X] AV (denomAnVBar ϖ hϖ f t)), by
    show evalLocAt (childCenterBar ϖ hϖ f (parentProper f t) t.1.1) (coverAnEven_hU ϖ hϖ f t)
        (algebraMap (residueAlgCl L)[X] AU (denomAnUxBar ϖ hϖ f t)) =
      evalLocAt 0 (coverAnEven_hV ϖ hϖ f t) (algebraMap (residueAlgCl L)[X] AV (denomAnVBar ϖ hϖ f t))
    rw [evalLocAt_algebraMap, evalLocAt_algebraMap, denomAnUxBar_eval_center, denomAnVBar_eval_zero]⟩

lemma coverAnEven_he_h (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    chartBaseAnEquiv ϖ hϖ f t
      ((⟨(coverAnEvenScale (p := p) ϖ hϖ c f hp S t) ^ 2 *
        fRat (algebraMap K L c) (f.map (algebraMap K L)),
        coverAnEven_hsq_mem (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hev⟩ : ringAn ϖ hϖ f t)
        ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      coverAnEven_hFP ϖ hϖ f t := by
  intro _
  have hhA : (⟨(coverAnEvenScale (p := p) ϖ hϖ c f hp S t) ^ 2 *
        fRat (algebraMap K L c) (f.map (algebraMap K L)),
        coverAnEven_hsq_mem (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hev⟩ : ringAn ϖ hϖ f t) =
      ⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩ :=
    Subtype.ext (coverRingAn_even_sq_eq (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hev)
  exact (congrArg (fun z : ringAn ϖ hϖ f t =>
      chartBaseAnEquiv ϖ hϖ f t (z ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))) hhA).trans
    (Subtype.ext (chartBaseAnEquiv_denomAn ϖ hϖ f t))

def coverAnEven_aUnit (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) : (residueAlgCl L)ˣ :=
  Units.mk0 (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t)
    (anScaleBar_ne_zero (p := p) ϖ hϖ f hp hc S heven_d t)

lemma coverAnEven_ha_sq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (coverAnEven_aUnit (p := p) ϖ hϖ c f hp hc S heven_d t).1 ^ 2 =
      evalLocAt (childCenterBar ϖ hϖ f (parentProper f t) t.1.1) (coverAnEven_hU ϖ hϖ f t)
        (coverAnEven_hFP ϖ hϖ f t).1.1 := by
  change (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t) ^ 2 =
    evalLocAt (childCenterBar ϖ hϖ f (parentProper f t) t.1.1) (coverAnEven_hU ϖ hϖ f t)
      (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t)) (denomAnUxBar ϖ hϖ f t))
  rw [evalLocAt_algebraMap, denomAnUxBar_eval_center, anScaleBar_sq]

def coverAnEven_uC (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (Localization.Away (denomAnVBar ϖ hϖ f t))ˣ :=
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  (Units.map (algebraMap (residueAlgCl L) AV).toMonoidHom
    (coverAnEven_aUnit (p := p) ϖ hϖ c f hp hc S heven_d t)) *
    (anChildUnitPoly_isUnit ϖ hϖ f t).unit

lemma coverAnEven_uC_val (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
    (coverAnEven_uC (p := p) ϖ hϖ c f hp hc S heven_d t).1 =
      algebraMap (residueAlgCl L)[X] AV
        (Polynomial.C (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t) * anChildUnitPoly ϖ hϖ f t) := by
  intro AV
  dsimp only [coverAnEven_uC]
  rw [(algebraMap (residueAlgCl L)[X] AV).map_mul]
  exact congrArg₂ (· * ·) rfl (anChildUnitPoly_isUnit ϖ hϖ f t).unit_spec

omit [FiniteDimensional K L] in
lemma coverAnEven_hP_eq (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
    (coverAnEven_hFP ϖ hϖ f t).1.1 =
      (anParentUnitPoly_isUnit ϖ hϖ f t).unit.1 ^ 2 *
        algebraMap (residueAlgCl L)[X] AU (compPoly ϖ hϖ f (parentProper f t)) := by
  intro AU
  exact (congrArg (algebraMap (residueAlgCl L)[X] AU) (anEvenParent_factorization ϖ hϖ f t hev)).trans
    (by rw [map_mul, map_pow, mul_comm, (anParentUnitPoly_isUnit ϖ hϖ f t).unit_spec])

lemma coverAnEven_hC_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
    (coverAnEven_hFP ϖ hϖ f t).1.2 =
      (coverAnEven_uC (p := p) ϖ hϖ c f hp hc S heven_d t).1 ^ 2 *
        algebraMap (residueAlgCl L)[X] AV (hyperellipticInfPoly (compPoly ϖ hϖ f t.1)) := by
  intro AV
  have hpoly : denomAnVBar ϖ hϖ f t =
      (Polynomial.C (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t) * anChildUnitPoly ϖ hϖ f t) ^ 2 *
        hyperellipticInfPoly (compPoly ϖ hϖ f t.1) := by
    rw [anEvenChild_factorization ϖ hϖ f t hev, ← anScaleBar_sq (p := p) ϖ hϖ f hp hc S heven_d t,
      Polynomial.C_pow]; ring
  rw [coverAnEven_uC_val (p := p) ϖ hϖ c f hp hc S heven_d t,
    ← (algebraMap (residueAlgCl L)[X] AV).map_pow, ← (algebraMap (residueAlgCl L)[X] AV).map_mul]
  exact congrArg (algebraMap (residueAlgCl L)[X] AV) hpoly

private lemma quadExtEvalTwo_rescale {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (π : A →ₐ[k] k) {h₁ h₂ : A} (u : A) (a₁ a₂ : kˣ)
    (hsq₁ : a₁.1 ^ 2 = π h₁) (hsq₂ : a₂.1 ^ 2 = π h₂)
    (hmul : a₁.1 * π u = a₂.1) (z : QuadExt A h₂) :
    quadExtEvalTwo π a₁ hsq₁ (⟨z.fst, u * z.snd⟩ : QuadExt A h₁) =
      quadExtEvalTwo π a₂ hsq₂ z := by
  ext <;>
  · dsimp only [quadExtEvalTwo, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_mul π, ← mul_assoc, hmul]

lemma coverAnEven_h1 (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    let α := childCenterBar ϖ hϖ f (parentProper f t) t.1.1
    let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
    let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L) (QuadExt AU (coverAnEven_hFP ϖ hϖ f t).1.1) :=
      ((algebraMap AU _).comp (algebraMap (residueAlgCl L) AU)).toAlgebra
    ∀ z : QuadExt AU (coverAnEven_hFP ϖ hϖ f t).1.1,
      evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev
          ⟨z.fst, (anParentUnitPoly_isUnit ϖ hϖ f t).unit.1 * z.snd⟩ =
        quadExtEvalTwo (evalLocAt α (coverAnEven_hU ϖ hϖ f t))
          (coverAnEven_aUnit (p := p) ϖ hϖ c f hp hc S heven_d t)
          (coverAnEven_ha_sq (p := p) ϖ hϖ c f hp hc S heven_d t) z := by
  intro α AU _ _ z
  have huP : evalLocAt α (coverAnEven_hU ϖ hϖ f t) (anParentUnitPoly_isUnit ϖ hϖ f t).unit.1 =
      (anParentUnitPoly ϖ hϖ f t).eval α := by
    rw [(anParentUnitPoly_isUnit ϖ hϖ f t).unit_spec]
    exact evalLocAt_algebraMap α (coverAnEven_hU ϖ hϖ f t) (anParentUnitPoly ϖ hϖ f t)
  have hmul : (coverAnEven_aUnit (p := p) ϖ hϖ c f hp hc S heven_d t *
      (Units.mk0 ((anParentUnitPoly ϖ hϖ f t).eval α)
        (anParentUnitPoly_eval_center_ne_zero ϖ hϖ f t))⁻¹).1 *
      evalLocAt α (coverAnEven_hU ϖ hϖ f t) (anParentUnitPoly_isUnit ϖ hϖ f t).unit.1 =
      (coverAnEven_aUnit (p := p) ϖ hϖ c f hp hc S heven_d t).1 := by
    rw [huP, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, mul_assoc,
      inv_mul_cancel₀ (anParentUnitPoly_eval_center_ne_zero ϖ hϖ f t), mul_one]
  dsimp only [evAnEvenParent]
  exact quadExtEvalTwo_rescale (evalLocAt α (coverAnEven_hU ϖ hϖ f t))
    (anParentUnitPoly_isUnit ϖ hϖ f t).unit.1 _ _ _ _ hmul z

lemma coverAnEven_h2 (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
    let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L) (QuadExt AV (coverAnEven_hFP ϖ hϖ f t).1.2) :=
      ((algebraMap AV _).comp (algebraMap (residueAlgCl L) AV)).toAlgebra
    ∀ z : QuadExt AV (coverAnEven_hFP ϖ hϖ f t).1.2,
      evAnEvenChild ϖ hϖ f t hev
          ⟨z.fst, (coverAnEven_uC (p := p) ϖ hϖ c f hp hc S heven_d t).1 * z.snd⟩ =
        quadExtEvalTwo (evalLocAt 0 (coverAnEven_hV ϖ hϖ f t))
          (coverAnEven_aUnit (p := p) ϖ hϖ c f hp hc S heven_d t)
          ((coverAnEven_ha_sq (p := p) ϖ hϖ c f hp hc S heven_d t).trans (coverAnEven_hFP ϖ hϖ f t).2) z := by
  intro AV _ _ z
  have huC : (1 : (residueAlgCl L)ˣ).1 * evalLocAt 0 (coverAnEven_hV ϖ hϖ f t)
      (coverAnEven_uC (p := p) ϖ hϖ c f hp hc S heven_d t).1 =
      (coverAnEven_aUnit (p := p) ϖ hϖ c f hp hc S heven_d t).1 := by
    rw [Units.val_one, one_mul, coverAnEven_uC_val (p := p) ϖ hϖ c f hp hc S heven_d t,
      evalLocAt_algebraMap, Polynomial.eval_mul, Polynomial.eval_C,
      anChildUnitPoly_eval_zero, mul_one]; rfl
  dsimp only [evAnEvenChild]
  exact quadExtEvalTwo_rescale (evalLocAt 0 (coverAnEven_hV ϖ hϖ f t))
    (coverAnEven_uC (p := p) ϖ hϖ c f hp hc S heven_d t).1 _ _ _ _ huC z

/-- Exact special-fibre cover isomorphism on an EVEN annulus `t^{an}` (`2` nodes). -/
def coverChartAnEvenEquiv (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L)
      ≃ₐ[residueAlgCl L]
    AlgFiberProd (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev) (evAnEvenChild ϖ hϖ f t hev) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  coverAnEvenChartEquiv (resBar_two_ne_zero (L := L) hp)
    (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev)
    (evAnEvenChild ϖ hϖ f t hev)
    (coverAnEvenQuadEquiv (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hev)
    (chartBaseAnEquiv ϖ hϖ f t)
    (coverAnEven_he_h (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hev)
    (coverAnEven_ha_sq (p := p) ϖ hϖ c f hp hc S heven_d t)
    (coverAnEven_hP_eq ϖ hϖ f t hev)
    (coverAnEven_hC_eq (p := p) ϖ hϖ c f hp hc S heven_d t hev)
    (coverAnEven_h1 (p := p) ϖ hϖ c f hp hc S heven_d t hev)
    (coverAnEven_h2 (p := p) ϖ hϖ c f hp hc S heven_d t hev)

lemma coverChartAnEvenEquiv_tmul_one_fst (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card)
    (x : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t)
    (a b : ringAn ϖ hϖ f t)
    (ha : x.1.fst = a.1)
    (hb : x.1.snd / (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose *
      (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹ = b.1) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
    (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev
        (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1 =
      ⟨(chartBaseAnEquiv ϖ hϖ f t (a ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1,
       algebraMap (residueAlgCl L)[X] AU (anParentUnitPoly ϖ hϖ f t) *
         (chartBaseAnEquiv ϖ hϖ f t (b ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1⟩ := by
  intro _ AU
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) (Localization.Away (denomAnVBar ϖ hϖ f t)) :=
    ((algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnVBar ϖ hϖ f t))).comp Polynomial.C).toAlgebra
  exact coverAnEvenChartEquiv_tmul_one_fst_eq (resBar_two_ne_zero (L := L) hp)
    (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev)
    (evAnEvenChild ϖ hϖ f t hev)
    (coverAnEvenQuadEquiv (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hev)
    (chartBaseAnEquiv ϖ hϖ f t)
    (coverAnEven_he_h (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hev)
    (coverAnEven_ha_sq (p := p) ϖ hϖ c f hp hc S heven_d t)
    (coverAnEven_hP_eq ϖ hϖ f t hev)
    (coverAnEven_hC_eq (p := p) ϖ hϖ c f hp hc S heven_d t hev)
    (coverAnEven_h1 (p := p) ϖ hϖ c f hp hc S heven_d t hev)
    (coverAnEven_h2 (p := p) ϖ hϖ c f hp hc S heven_d t hev)
    x (Subtype.ext ha) (Subtype.ext hb) (anParentUnitPoly_isUnit ϖ hϖ f t).unit_spec

lemma coverChartAnEvenEquiv_tmul_one_snd (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card)
    (x : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t)
    (a b : ringAn ϖ hϖ f t)
    (ha : x.1.fst = a.1)
    (hb : x.1.snd / (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose *
      (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹ = b.1) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
    (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev
        (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.2 =
      ⟨(chartBaseAnEquiv ϖ hϖ f t (a ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.2,
       algebraMap (residueAlgCl L)[X] AV (Polynomial.C (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t) *
         anChildUnitPoly ϖ hϖ f t) *
         (chartBaseAnEquiv ϖ hϖ f t (b ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.2⟩ := by
  intro _ AV
  let _ : Algebra (residueAlgCl L) (Localization.Away (denomAnUxBar ϖ hϖ f t)) :=
    ((algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t))).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  exact coverAnEvenChartEquiv_tmul_one_snd_eq (resBar_two_ne_zero (L := L) hp)
    (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev)
    (evAnEvenChild ϖ hϖ f t hev)
    (coverAnEvenQuadEquiv (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hev)
    (chartBaseAnEquiv ϖ hϖ f t)
    (coverAnEven_he_h (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hev)
    (coverAnEven_ha_sq (p := p) ϖ hϖ c f hp hc S heven_d t)
    (coverAnEven_hP_eq ϖ hϖ f t hev)
    (coverAnEven_hC_eq (p := p) ϖ hϖ c f hp hc S heven_d t hev)
    (coverAnEven_h1 (p := p) ϖ hϖ c f hp hc S heven_d t hev)
    (coverAnEven_h2 (p := p) ϖ hϖ c f hp hc S heven_d t hev)
    x (Subtype.ext ha) (Subtype.ext hb) (coverAnEven_uC_val (p := p) ϖ hϖ c f hp hc S heven_d t)

end SpecialFibreCoverCharts

end SimplyBranched.Conductors.DDMM
