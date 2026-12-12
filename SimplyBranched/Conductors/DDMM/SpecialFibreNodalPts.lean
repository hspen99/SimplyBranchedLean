/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreChartTransport

/-!
# Special-Fibre Open Cover, Reducedness, Nodal Points, and `nodeIso`

Constructs the affine open cover `specChartX₀ i : Spec (DH.A i ⊗[𝒪_L] k̄) ⟶ X₀` of the geometric
special fibre `X₀ := specialFibreOf L (clusterCoverStr ...)`, and proves:
1. `specChartX₀_isOpenImmersion`, `specChartX₀_jointly_surjective`, `specChartX₀OpenCover`.
2. `specialFibre_isReduced : IsReduced X₀`.
3. `clusterNodePt : ClusterEdge L f → X₀` (mapping `Sum.inl t` to the unique node of odd `t^{an}`
   and `Sum.inr (t, b)` to the `b`-node of even `t^{an}`).
4. `clusterNodePt_isNodalPoint`, `clusterNodePt_injective`, `specialFibre_point_dichotomy`.
5. `clusterNodeIso : ClusterEdge L f ≃ { x : X₀ // IsNodalPoint k̄ X₀ x }` and
   `clusterSpecialFiberNodal`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial TensorProduct IntermediateField

universe u

section SpecialFibreNodalPts

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])

/-! ## Section 1: Affine Open Cover `specChartX₀` and Reducedness of `X₀` -/

/-- Special-fibre chart immersion `Spec (coverRing S i ⊗[𝒪_L] k̄) ⟶ X₀` for each `i : ChartIdx L f`. -/
def specChartX₀ (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) (i : ChartIdx L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    Spec (.of (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L)) ⟶
      specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  subringGlueBaseChart (k := residueAlgCl L) (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) i

lemma specChartX₀_isOpenImmersion (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) (i : ChartIdx L f) :
    IsOpenImmersion (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  subringGlueBaseChart_isOpenImmersion (k := residueAlgCl L)
    (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) i

lemma specChartX₀_fst (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) (i : ChartIdx L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ≫ pullback.fst DH.str (closedPointMorph L) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := normRingOfIntegers L)
        (A := DH.A i) (B := residueAlgCl L))) ≫ DH.ι i :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  subringGlueBaseChart_fst (k := residueAlgCl L) (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) i

lemma specChartX₀_snd (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) (i : ChartIdx L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ≫ pullback.snd DH.str (closedPointMorph L) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := normRingOfIntegers L)
        (A := DH.A i) (B := residueAlgCl L)).toRingHom) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  subringGlueBaseChart_snd (k := residueAlgCl L) (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) i

lemma specChartX₀_jointly_surjective (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (x : specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    ∃ (i : ChartIdx L f)
      (P : Spec (.of (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L))),
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).base P = x :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  subringGlueBaseChart_jointly_surjective (k := residueAlgCl L)
    (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) x

/-- Affine open cover of `X₀` by `{ specChartX₀ i }`. -/
def specChartX₀OpenCover (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)).OpenCover :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  subringGlueBaseChartOpenCover (k := residueAlgCl L)
    (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)

/-- Every special-fibre chart ring `coverRing S i ⊗[𝒪_L] k̄` is reduced, so `IsReduced X₀`. -/
lemma specialFibre_isReduced (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    IsReduced (specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)) := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  have h2 := resBar_two_ne_zero (L := L) hp
  rw [IsReduced.iff_of_openCover _ (specChartX₀OpenCover (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)]
  intro i
  change IsReduced (Spec (.of (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L)))
  suffices hred : _root_.IsReduced (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L) from inferInstance
  rcases i with ⟨⟨⟩⟩ | s | t
  · let _ : Algebra (residueAlgCl L) (coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2 ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    let e := coverChartInfEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2
    have _ : _root_.IsReduced _ := quadExt_loc_poly_isReduced h2 (denomInfBar_ne_zero ϖ hϖ f hR2) (hyperellipticInfPoly_ne_zero (compPoly_monic ϖ hϖ f (rootProper f hR2)))
    exact isReduced_of_injective e.toRingEquiv.toRingHom e.injective
  · let _ : Algebra (residueAlgCl L) (coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    let e := coverChartSmEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s
    have _ : _root_.IsReduced _ := quadExt_loc_poly_isReduced h2 (denomSmBar_ne_zero ϖ hϖ f s) (compPoly_monic ϖ hϖ f s).ne_zero
    exact isReduced_of_injective e.toRingEquiv.toRingHom e.injective
  · let _ : Algebra (residueAlgCl L) (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    by_cases hev : Even t.1.1.card
    · let e := coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev
      have _ : _root_.IsReduced _ := quadExt_loc_poly_isReduced h2 (denomAnUxBar_ne_zero ϖ hϖ f t) (compPoly_monic ϖ hϖ f (parentProper f t)).ne_zero
      have _ : _root_.IsReduced _ := quadExt_loc_poly_isReduced h2 (denomAnVBar_ne_zero ϖ hϖ f t) (hyperellipticInfPoly_ne_zero (compPoly_monic ϖ hϖ f t.1))
      have _ : _root_.IsReduced _ := algFiberProd_isReduced (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev) (evAnEvenChild ϖ hϖ f t hev)
      exact isReduced_of_injective e.toRingEquiv.toRingHom e.injective
    · have hodd := Nat.not_even_iff_odd.mp hev
      let e := coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd
      have _ : _root_.IsReduced _ := quadExt_loc_poly_isReduced h2 (denomAnUxBar_ne_zero ϖ hϖ f t) (compPoly_monic ϖ hϖ f (parentProper f t)).ne_zero
      have _ : _root_.IsReduced _ := quadExt_loc_poly_isReduced h2 (denomAnVBar_ne_zero ϖ hϖ f t) (hyperellipticInfPoly_ne_zero (compPoly_monic ϖ hϖ f t.1))
      have _ : _root_.IsReduced _ := algFiberProd_isReduced (evAnOddParent ϖ hϖ f t hodd) (evAnOddChild ϖ hϖ f t hodd)
      exact isReduced_of_injective e.toRingEquiv.toRingHom e.injective

/-! ## Section 2: Nodal Points `clusterNodePt`, Disjointness, and `clusterNodeIso` -/

/-- Underlying nodal point `clusterNodePt e : X₀` for every edge `e : ClusterEdge L f`. -/
def clusterNodePt (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    ClusterEdge L f → specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
  | Sum.inl t =>
      let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t.1, t.2.1⟩
      let _ : Algebra (residueAlgCl L) (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
      let e := coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' t.2.2
      let P : PrimeSpectrum _ := ⟨nodeIdeal1 (evAnOddParent ϖ hϖ f t' t.2.2) (evAnOddChild ϖ hϖ f t' t.2.2), (nodeIdeal1_isMaximal _ _).isPrime⟩
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t'))).base
        ((Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)).base P)
  | Sum.inr (t, b) =>
      let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t.1, t.2.1⟩
      let _ : Algebra (residueAlgCl L) (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
      let e := coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' t.2.2
      let P : PrimeSpectrum _ := ⟨nodeIdeal2 (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' t.2.2) (evAnEvenChild ϖ hϖ f t' t.2.2) b,
        (nodeIdeal2_isMaximal _ _ (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t' t.2.2)
          (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t' t.2.2) b).isPrime⟩
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t'))).base
        ((Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)).base P)

omit [FiniteDimensional K L] in
lemma hyperellipticInfPoly_compPoly_separable (s : ProperCluster L f) :
    (hyperellipticInfPoly (compPoly ϖ hϖ f s)).Separable := by
  by_cases hdeg : 1 ≤ (compPoly ϖ hϖ f s).natDegree
  · exact hyperellipticInfPoly_separable (compPoly_monic ϖ hϖ f s) (compPoly_separable ϖ hϖ f s) hdeg
  · rw [Polynomial.eq_one_of_monic_natDegree_zero (compPoly_monic ϖ hϖ f s) (by omega), hyperellipticInfPoly_one]
    exact Polynomial.separable_one

lemma clusterNodePt_isNodalPoint (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) (e : ClusterEdge L f) :
    IsNodalPoint (residueAlgCl L)
      (specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2))
      (clusterNodePt (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e) := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  have h2 := resBar_two_ne_zero (L := L) hp
  rcases e with t | ⟨t, b⟩
  · let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t.1, t.2.1⟩
    let _ : Algebra (residueAlgCl L) (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    have _ := specChartX₀_isOpenImmersion (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t'))
    exact isNodalPoint_of_algFiberProd1_chart h2 (denomAnUxBar_ne_zero ϖ hϖ f t')
      (compPoly_monic ϖ hϖ f (parentProper f t')).ne_zero (compPoly_separable ϖ hϖ f (parentProper f t'))
      (denomAnVBar_ne_zero ϖ hϖ f t') (hyperellipticInfPoly_ne_zero (compPoly_monic ϖ hϖ f t'.1))
      (hyperellipticInfPoly_compPoly_separable ϖ hϖ f t'.1) (evAnOddParent ϖ hϖ f t' t.2.2) (evAnOddChild ϖ hϖ f t' t.2.2)
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t')))
      (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' t.2.2).toRingEquiv
  · let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t.1, t.2.1⟩
    let _ : Algebra (residueAlgCl L) (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    have _ := specChartX₀_isOpenImmersion (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t'))
    exact isNodalPoint_of_algFiberProd2_chart h2 (denomAnUxBar_ne_zero ϖ hϖ f t')
      (compPoly_monic ϖ hϖ f (parentProper f t')).ne_zero (compPoly_separable ϖ hϖ f (parentProper f t'))
      (denomAnVBar_ne_zero ϖ hϖ f t') (hyperellipticInfPoly_ne_zero (compPoly_monic ϖ hϖ f t'.1))
      (hyperellipticInfPoly_compPoly_separable ϖ hϖ f t'.1)
      (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' t.2.2) (evAnEvenChild ϖ hϖ f t' t.2.2)
      (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t' t.2.2) (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t' t.2.2) b
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t')))
      (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' t.2.2).toRingEquiv

omit [FiniteDimensional K L] in
/-- On any two distinct annuli `t₁ ≠ t₂`, the join `ringAn t₁ ⊔ ringAn t₂` inverts `uCoord t₁`,
`vCoord t₁`, or `ϖ`. -/
lemma ringAn_sup_inverts_node_coord
    {t₁ t₂ : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }} (hne : t₁ ≠ t₂) :
    (uCoord ϖ hϖ f t₁)⁻¹ ∈ ringAn ϖ hϖ f t₁ ⊔ ringAn ϖ hϖ f t₂ ∨
    (vCoord ϖ hϖ f t₁)⁻¹ ∈ ringAn ϖ hϖ f t₁ ⊔ ringAn ϖ hϖ f t₂ ∨
    ratC ((ϖ : L)⁻¹) ∈ ringAn ϖ hϖ f t₁ ⊔ ringAn ϖ hϖ f t₂ := by
  let s₁ := parentProper f t₁; let s₂ := parentProper f t₂
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have ht_ne : t₁.1.1 ≠ t₂.1.1 := fun h => hne (Subtype.ext (Subtype.ext h))
  have hq_t : ∀ (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) {r : L}, r ∈ t.1.1 →
      ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1) / (ratX L - ratC r) ∈ ringAn ϖ hϖ f t := fun t r hr => by
    rw [show ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1) / (ratX L - ratC r) =
      vCoord ϖ hϖ f t * (1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t)⁻¹ by
      rw [one_sub_rootOffset_mul_vCoord, inv_div]; dsimp only [vCoord]
      field_simp [ratX_sub_ratC_ne_zero r, ratX_sub_ratC_ne_zero (finsetCenter t.1.1)]]
    exact mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      ((inv_anFactors_mem_ringAn ϖ hϖ f t).1 r hr)
  have hq_st : ∀ (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) {r : L}, r ∈ (parentProper f t).1 \ t.1.1 →
      ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) / (ratX L - ratC r) ∈ ringAn ϖ hϖ f t := fun t r hr => by
    rw [show ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) / (ratX L - ratC r) =
      (uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)))⁻¹ by
      rw [uCoord_sub_offset, inv_div]]
    exact (inv_anFactors_mem_ringAn ϖ hϖ f t).2.1 r hr
  have hq_ext : ∀ (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) {r : L}, r ∈ (polyRootSetIn L f) \ (parentProper f t).1 →
      ratC (finsetCenter t.1.1 - r) / (ratX L - ratC r) ∈ ringAn ϖ hϖ f t := fun t r hr => by
    rw [show ratC (finsetCenter t.1.1 - r) / (ratX L - ratC r) =
      (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t) / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t)⁻¹ by
      rw [one_add_ext_mul_uCoord ϖ hϖ f t (Finset.mem_sdiff.mp hr).2, inv_div]]
    exact (inv_anFactors_mem_ringAn ϖ hϖ f t).2.2 r hr
  have hvarpi : ∀ {r a b : L}, a ≠ 0 → ‖a‖ < ‖b‖ →
      (ratX L - ratC r) / ratC a ∈ ringAn ϖ hϖ f t₁ ⊔ ringAn ϖ hϖ f t₂ →
      ratC b / (ratX L - ratC r) ∈ ringAn ϖ hϖ f t₁ ⊔ ringAn ϖ hϖ f t₂ →
      ratC ((ϖ : L)⁻¹) ∈ ringAn ϖ hϖ f t₁ ⊔ ringAn ϖ hϖ f t₂ := fun {r a b} ha hlt h1 h2 => by
    have hgt : 1 < ‖b / a‖ := by rw [norm_div]; exact (one_lt_div (norm_pos_iff.mpr ha)).mpr hlt
    have hprod : ratC (b / a) = ((ratX L - ratC r) / ratC a) * (ratC b / (ratX L - ratC r)) := by
      rw [map_div₀]; field_simp [ratX_sub_ratC_ne_zero r, (map_ne_zero _).mpr ha]
    exact varpi_inv_mem_of_norm_gt_one ϖ hϖ hgt (hprod ▸ mul_mem h1 h2)
  have hdiam_lt : ∀ {a b : ProperCluster L f}, a.1 ⊂ b.1 →
      ‖(ϖ : L) ^ clusterDepth ϖ hϖ f a‖ < ‖(ϖ : L) ^ clusterDepth ϖ hϖ f b‖ := fun hab => by
    rw [norm_zpow, norm_zpow]
    exact zpow_lt_zpow_right_of_lt_one₀ (norm_varpi_pos ϖ hϖ) (norm_varpi_lt_one ϖ hϖ)
      (clusterDepth_lt_of_ssubset ϖ hϖ f hab)
  by_cases hsib : s₁ = s₂
  · left
    have hch1 := isChildCluster_clusterParent t₁.1.2.1 t₁.2
    have hch2 := isChildCluster_clusterParent t₂.1.2.1 t₂.2
    have hdisj := clusterChildren_pairwiseDisjoint (polyRootSetIn L f) s₂.1
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch1.2.1.1, hsib ▸ hch1⟩))
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch2.2.1.1, hch2⟩)) ht_ne
    rw [show (uCoord ϖ hϖ f t₁)⁻¹ = ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s₂) / (ratX L - ratC (finsetCenter t₁.1.1)) by
      dsimp only [uCoord]; rw [show parentProper f t₁ = s₂ from hsib, inv_div]]
    have hmem_s2 : finsetCenter t₁.1.1 ∈ (parentProper f t₂).1 := by
      rw [show (parentProper f t₂).1 = (parentProper f t₁).1 from congrArg Subtype.val hsib.symm]
      exact (Finset.ssubset_iff_subset_ne.mp hch1.2.2.1).1 (finsetCenter_mem t₁.1.2.1.2.1)
    exact mem_sup_right_subalg (hq_st t₂ (Finset.mem_sdiff.mpr
      ⟨hmem_s2, Finset.disjoint_left.mp hdisj (finsetCenter_mem t₁.1.2.1.2.1)⟩))
  · by_cases hpc12 : s₂ = t₁.1
    · right; left
      rw [show (vCoord ϖ hϖ f t₁)⁻¹ = uCoord ϖ hϖ f t₂ + ratC (rootOffset ϖ hϖ f t₁.1 (finsetCenter t₂.1.1)) by
        dsimp only [vCoord, uCoord, rootOffset]; rw [show parentProper f t₂ = t₁.1 from hpc12, inv_div, map_div₀, map_sub]
        field_simp [(map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)]; ring]
      exact add_mem (mem_sup_right_subalg (Algebra.subset_adjoin (Set.mem_insert _ _)))
        (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f t₁.1
          (hpc12 ▸ (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t₂.1.2.1 t₂.2).2.2.1).1
            (finsetCenter_mem t₂.1.2.1.2.1))) _)
    · by_cases hpc21 : s₁ = t₂.1
      · left
        rw [show (uCoord ϖ hϖ f t₁)⁻¹ = ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t₂.1) / (ratX L - ratC (finsetCenter t₁.1.1)) by
          dsimp only [uCoord]; rw [show parentProper f t₁ = t₂.1 from hpc21, inv_div]]
        exact mem_sup_right_subalg (hq_t t₂ (hpc21 ▸ (Finset.ssubset_iff_subset_ne.mp
          (isChildCluster_clusterParent t₁.1.2.1 t₁.2).2.2.1).1 (finsetCenter_mem t₁.1.2.1.2.1)))
      · right; right
        have hs12_ne : s₁.1 ≠ s₂.1 := fun h => hsib (Subtype.ext h)
        have hs2_ne_t1 : s₂.1 ≠ t₁.1.1 := fun h => hpc12 (Subtype.ext h)
        have hs1_ne_t2 : s₁.1 ≠ t₂.1.1 := fun h => hpc21 (Subtype.ext h)
        rcases isCluster_dichotomy t₁.1.2.1 t₂.1.2.1 with h12 | h21 | hdisj
        · have hss : s₁.1 ⊂ t₂.1.1 := by
            have hch := isChildCluster_clusterParent t₁.1.2.1 t₁.2
            rcases isCluster_dichotomy s₁.2.1 t₂.1.2.1 with ha | hb | hd
            · exact Finset.ssubset_iff_subset_ne.mpr ⟨ha, hs1_ne_t2⟩
            · exact absurd (hch.2.2.2 t₂.1.1 t₂.1.2.1 h12 (Finset.ssubset_iff_subset_ne.mpr ⟨hb, hs1_ne_t2.symm⟩)) ht_ne.symm
            · exact absurd hd (Finset.not_disjoint_iff.mpr ⟨finsetCenter t₁.1.1,
                (Finset.ssubset_iff_subset_ne.mp hch.2.2.1).1 (finsetCenter_mem t₁.1.2.1.2.1),
                h12 (finsetCenter_mem t₁.1.2.1.2.1)⟩)
          exact hvarpi (zpow_ne_zero _ hϖ_ne) (hdiam_lt hss)
            (mem_sup_left_subalg (Algebra.subset_adjoin (Set.mem_insert _ _)))
            (mem_sup_right_subalg (hq_t t₂ (h12 (finsetCenter_mem t₁.1.2.1.2.1))))
        · have hss : s₂.1 ⊂ t₁.1.1 := by
            have hch := isChildCluster_clusterParent t₂.1.2.1 t₂.2
            rcases isCluster_dichotomy s₂.2.1 t₁.1.2.1 with ha | hb | hd
            · exact Finset.ssubset_iff_subset_ne.mpr ⟨ha, hs2_ne_t1⟩
            · exact absurd (hch.2.2.2 t₁.1.1 t₁.1.2.1 h21 (Finset.ssubset_iff_subset_ne.mpr ⟨hb, hs2_ne_t1.symm⟩)) ht_ne
            · exact absurd hd (Finset.not_disjoint_iff.mpr ⟨finsetCenter t₂.1.1,
                (Finset.ssubset_iff_subset_ne.mp hch.2.2.1).1 (finsetCenter_mem t₂.1.2.1.2.1),
                h21 (finsetCenter_mem t₂.1.2.1.2.1)⟩)
          exact hvarpi (zpow_ne_zero _ hϖ_ne) (hdiam_lt hss)
            (mem_sup_right_subalg (Algebra.subset_adjoin (Set.mem_insert _ _)))
            (mem_sup_left_subalg (hq_t t₁ (h21 (finsetCenter_mem t₂.1.2.1.2.1))))
        · rcases isCluster_dichotomy s₁.2.1 s₂.2.1 with h1s | h2s | hdisj_s
          · exact hvarpi (zpow_ne_zero _ hϖ_ne) (hdiam_lt (Finset.ssubset_iff_subset_ne.mpr ⟨h1s, hs12_ne⟩))
              (mem_sup_left_subalg (Algebra.subset_adjoin (Set.mem_insert _ _)))
              (mem_sup_right_subalg (hq_st t₂ (Finset.mem_sdiff.mpr
                ⟨h1s ((Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t₁.1.2.1 t₁.2).2.2.1).1
                  (finsetCenter_mem t₁.1.2.1.2.1)), Finset.disjoint_left.mp hdisj (finsetCenter_mem t₁.1.2.1.2.1)⟩)))
          · exact hvarpi (zpow_ne_zero _ hϖ_ne) (hdiam_lt (Finset.ssubset_iff_subset_ne.mpr ⟨h2s, hs12_ne.symm⟩))
              (mem_sup_right_subalg (Algebra.subset_adjoin (Set.mem_insert _ _)))
              (mem_sup_left_subalg (hq_st t₁ (Finset.mem_sdiff.mpr
                ⟨h2s ((Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t₂.1.2.1 t₂.2).2.2.1).1
                  (finsetCenter_mem t₂.1.2.1.2.1)), Finset.disjoint_right.mp hdisj (finsetCenter_mem t₂.1.2.1.2.1)⟩)))
          · have hrt1_s1 := (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t₁.1.2.1 t₁.2).2.2.1).1
              (finsetCenter_mem t₁.1.2.1.2.1)
            have hrt2_s2 := (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t₂.1.2.1 t₂.2).2.2.1).1
              (finsetCenter_mem t₂.1.2.1.2.1)
            have hlt : ‖(ϖ : L) ^ clusterDepth ϖ hϖ f s₁‖ < ‖finsetCenter t₂.1.1 - finsetCenter t₁.1.1‖ := by
              rw [norm_zpow, norm_varpi_zpow_clusterDepth, norm_sub_rev]
              exact clusterDiam_lt_norm_sub_ext f s₁ hrt1_s1 (s₂.2.1.1 hrt2_s2) (Finset.disjoint_right.mp hdisj_s hrt2_s2)
            exact hvarpi (zpow_ne_zero _ hϖ_ne) hlt
              (mem_sup_left_subalg (Algebra.subset_adjoin (Set.mem_insert _ _)))
              (mem_sup_right_subalg (hq_ext t₂ (Finset.mem_sdiff.mpr ⟨s₁.2.1.1 hrt1_s1, Finset.disjoint_left.mp hdisj_s hrt1_s1⟩)))

private lemma clusterNodePt_inl_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    clusterNodePt (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨t.1, t.2, hodd⟩) =
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).base
        ((Spec.map (CommRingCat.ofHom
          (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd).toRingEquiv.toRingHom)).base
          ⟨nodeIdeal1 (evAnOddParent ϖ hϖ f t hodd) (evAnOddChild ϖ hϖ f t hodd), (nodeIdeal1_isMaximal _ _).isPrime⟩) := by
  rcases t with ⟨t0, ht0⟩; intro _ _; rfl

private lemma clusterNodePt_inr_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) (b : Bool) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    clusterNodePt (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (⟨t.1, t.2, hev⟩, b)) =
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).base
        ((Spec.map (CommRingCat.ofHom
          (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev).toRingEquiv.toRingHom)).base
          ⟨nodeIdeal2 (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev) (evAnEvenChild ϖ hϖ f t hev) b,
            (nodeIdeal2_isMaximal _ _ (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t hev)
              (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t hev) b).isPrime⟩) := by
  rcases t with ⟨t0, ht0⟩; intro _ _; rfl

private lemma clusterNodePt_odd_coord_mem (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card)
    (xu xv : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t)
    (hxu : xu.1 = ⟨uCoord ϖ hϖ f t, 0⟩) (hxv : xv.1 = ⟨vCoord ϖ hϖ f t, 0⟩) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    evAnOddParent ϖ hϖ f t hodd
      (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd
        (xu ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1 = 0 ∧
    evAnOddParent ϖ hϖ f t hodd
      (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd
        (xv ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1 = 0 := by
  intro _
  constructor
  · let u : ringAn ϖ hϖ f t := ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    have hu : (⟨u.1, 0⟩ : CoverAmbientField L c f) ∈
        coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t := hxu ▸ xu.2
    have hxu_eq : xu = ⟨⟨u.1, 0⟩, hu⟩ := Subtype.ext hxu
    subst hxu_eq
    have h1 := congrArg Prod.fst
      (coverChartAnOddEquiv_base (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd u hu)
    refine (congrArg (evAnOddParent ϖ hϖ f t hodd) h1).trans ?_
    have h2 : (chartBaseAnEquiv ϖ hϖ f t (u ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1 =
        algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t))
          (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f (parentProper f t) t.1.1)) :=
      congrArg Prod.fst (chartBaseAnEquiv_u ϖ hϖ f t)
    have h3 : (⟨(chartBaseAnEquiv ϖ hϖ f t (u ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1, 0⟩ :
        QuadExt (Localization.Away (denomAnUxBar ϖ hϖ f t))
          (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t))
            (compPoly ϖ hϖ f (parentProper f t)))) =
        ⟨algebraMap (residueAlgCl L)[X] _ (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f (parentProper f t) t.1.1)), 0⟩ :=
      QuadExt.ext h2 rfl
    refine (congrArg (evAnOddParent ϖ hϖ f t hodd) h3).trans ?_
    change evalLocAt (childCenterBar ϖ hϖ f (parentProper f t) t.1.1) (coverAnEven_hU ϖ hϖ f t)
      (algebraMap (residueAlgCl L)[X] _ (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f (parentProper f t) t.1.1))) = 0
    rw [evalLocAt_algebraMap]; simp
  · let v : ringAn ϖ hϖ f t := ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
    have hv : (⟨v.1, 0⟩ : CoverAmbientField L c f) ∈
        coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t := hxv ▸ xv.2
    have hxv_eq : xv = ⟨⟨v.1, 0⟩, hv⟩ := Subtype.ext hxv
    subst hxv_eq
    have h1 := congrArg Prod.fst
      (coverChartAnOddEquiv_base (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd v hv)
    refine (congrArg (evAnOddParent ϖ hϖ f t hodd) h1).trans ?_
    have h2 : (chartBaseAnEquiv ϖ hϖ f t (v ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1 = 0 :=
      congrArg Prod.fst (chartBaseAnEquiv_v ϖ hϖ f t)
    have h3 : (⟨(chartBaseAnEquiv ϖ hϖ f t (v ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1, 0⟩ :
        QuadExt (Localization.Away (denomAnUxBar ϖ hϖ f t))
          (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t))
            (compPoly ϖ hϖ f (parentProper f t)))) = ⟨0, 0⟩ :=
      QuadExt.ext h2 rfl
    refine (congrArg (evAnOddParent ϖ hϖ f t hodd) h3).trans ?_
    change evalLocAt _ (coverAnEven_hU ϖ hϖ f t) 0 = 0; exact map_zero _

private lemma clusterNodePt_even_coord_mem (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card)
    (xu xv : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t)
    (hxu : xu.1 = ⟨uCoord ϖ hϖ f t, 0⟩) (hxv : xv.1 = ⟨vCoord ϖ hϖ f t, 0⟩) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev
      (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev
        (xu ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1 = (0, 0) ∧
    evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev
      (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev
        (xv ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1 = (0, 0) := by
  intro _
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  have h0 : (chartBaseAnEquiv ϖ hϖ f t ((0 : ringAn ϖ hϖ f t) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1 = 0 :=
    (congrArg (fun z => (chartBaseAnEquiv ϖ hϖ f t z).1.1)
      (TensorProduct.zero_tmul (ringAn ϖ hϖ f t) (1 : residueAlgCl L))).trans
      (congrArg (fun z => z.1.1) (chartBaseAnEquiv ϖ hϖ f t).map_zero)
  have hmul0 : algebraMap (residueAlgCl L)[X] AU (anParentUnitPoly ϖ hϖ f t) *
      (chartBaseAnEquiv ϖ hϖ f t ((0 : ringAn ϖ hϖ f t) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1 = 0 :=
    (congrArg (algebraMap (residueAlgCl L)[X] AU (anParentUnitPoly ϖ hϖ f t) * ·) h0).trans (mul_zero _)
  constructor
  · have he_u : (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev
        (xu ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1 =
        ⟨algebraMap (residueAlgCl L)[X] AU (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f (parentProper f t) t.1.1)), 0⟩ :=
      (coverChartAnEvenEquiv_tmul_one_fst (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev
        xu ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ 0
        (congrArg QuadExt.fst hxu) (by rw [congrArg QuadExt.snd hxu, zero_div]; rfl)).trans
      (QuadExt.ext (congrArg Prod.fst (chartBaseAnEquiv_u ϖ hϖ f t)) hmul0)
    refine (congrArg (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev) he_u).trans ?_
    dsimp only [evAnEvenParent]
    exact quadExtEvalTwo_mk_zero_eq_zero _ _ _ (by rw [evalLocAt_algebraMap]; simp)
  · have he_v : (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev
        (xv ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1 = ⟨0, 0⟩ :=
      (coverChartAnEvenEquiv_tmul_one_fst (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev
        xv ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ 0
        (congrArg QuadExt.fst hxv) (by rw [congrArg QuadExt.snd hxv, zero_div]; rfl)).trans
      (QuadExt.ext (congrArg Prod.fst (chartBaseAnEquiv_v ϖ hϖ f t)) hmul0)
    refine (congrArg (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev) he_v).trans ?_
    dsimp only [evAnEvenParent]
    exact quadExtEvalTwo_mk_zero_eq_zero _ _ _ (map_zero _)

private lemma clusterNodePt_odd_preimage (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t0 : ProperCluster L f) (htne : t0.1 ≠ polyRootSetIn L f) (htodd : Odd t0.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t0, htne⟩
    let i : ChartIdx L f := Sum.inr (Sum.inr t')
    let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    ∃ P : Spec (.of (DH.A i ⊗[normRingOfIntegers L] residueAlgCl L)),
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).base P =
        clusterNodePt (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨t0, htne, htodd⟩) ∧
      chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
        ⟨uCoord ϖ hϖ f t', Algebra.subset_adjoin (Set.mem_insert _ _)⟩ ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L) ∈
          (P : PrimeSpectrum _).asIdeal ∧
      chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
        ⟨vCoord ϖ hϖ f t', Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L) ∈
          (P : PrimeSpectrum _).asIdeal ∧
      (algebraMap (normRingOfIntegers L) (DH.A i) ϖ) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L) ∈
          (P : PrimeSpectrum _).asIdeal := by
  intro _ t' i DH
  have hϖ0 : resBar L ϖ = 0 := (resBar_eq_zero_iff ϖ).mpr
    (mem_maximalIdeal_normRingOfIntegers_iff.mp (hϖ.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton _)))
  let _ : Algebra (residueAlgCl L)
      (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  let eqv := (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' htodd).toRingEquiv
  let P : Spec (.of (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L)) :=
    (Spec.map (CommRingCat.ofHom eqv.toRingHom)).base
      ⟨nodeIdeal1 (evAnOddParent ϖ hϖ f t' htodd) (evAnOddChild ϖ hϖ f t' htodd), (nodeIdeal1_isMaximal _ _).isPrime⟩
  have hm := clusterNodePt_odd_coord_mem (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' htodd
    (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
      ⟨uCoord ϖ hϖ f t', Algebra.subset_adjoin (Set.mem_insert _ _)⟩)
    (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
      ⟨vCoord ϖ hϖ f t', Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩) rfl rfl
  exact ⟨P, (clusterNodePt_inl_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t' htodd).symm,
    tmul_one_mem_comap_nodeIdeal1 eqv hm.1, tmul_one_mem_comap_nodeIdeal1 eqv hm.2,
    algebraMap_tmul_one_mem_of_map_eq_zero P hϖ0⟩

private lemma clusterNodePt_even_preimage (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t0 : ProperCluster L f) (htne : t0.1 ≠ polyRootSetIn L f) (htev : Even t0.1.card) (b : Bool) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t0, htne⟩
    let i : ChartIdx L f := Sum.inr (Sum.inr t')
    let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    ∃ P : Spec (.of (DH.A i ⊗[normRingOfIntegers L] residueAlgCl L)),
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).base P =
        clusterNodePt (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (⟨t0, htne, htev⟩, b)) ∧
      chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
        ⟨uCoord ϖ hϖ f t', Algebra.subset_adjoin (Set.mem_insert _ _)⟩ ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L) ∈
          (P : PrimeSpectrum _).asIdeal ∧
      chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
        ⟨vCoord ϖ hϖ f t', Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L) ∈
          (P : PrimeSpectrum _).asIdeal ∧
      (algebraMap (normRingOfIntegers L) (DH.A i) ϖ) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L) ∈
          (P : PrimeSpectrum _).asIdeal := by
  intro _ t' i DH
  have hϖ0 : resBar L ϖ = 0 := (resBar_eq_zero_iff ϖ).mpr
    (mem_maximalIdeal_normRingOfIntegers_iff.mp (hϖ.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton _)))
  let _ : Algebra (residueAlgCl L)
      (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  let eqv := (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' htev).toRingEquiv
  let P : Spec (.of (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L)) :=
    (Spec.map (CommRingCat.ofHom eqv.toRingHom)).base
      ⟨nodeIdeal2 (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' htev) (evAnEvenChild ϖ hϖ f t' htev) b,
        (nodeIdeal2_isMaximal _ _ (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t' htev)
          (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t' htev) b).isPrime⟩
  have hm := clusterNodePt_even_coord_mem (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' htev
    (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
      ⟨uCoord ϖ hϖ f t', Algebra.subset_adjoin (Set.mem_insert _ _)⟩)
    (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
      ⟨vCoord ϖ hϖ f t', Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩) rfl rfl
  exact ⟨P, (clusterNodePt_inr_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t' htev b).symm,
    tmul_one_mem_comap_nodeIdeal2 (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t' htev)
      (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t' htev) b eqv hm.1,
    tmul_one_mem_comap_nodeIdeal2 (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t' htev)
      (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t' htev) b eqv hm.2,
    algebraMap_tmul_one_mem_of_map_eq_zero P hϖ0⟩

private lemma clusterNodePt_even_bool_inj (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t10 : ProperCluster L f) (ht1ne : t10.1 ≠ polyRootSetIn L f) (ht1ev : Even t10.1.card)
    {b₁ b₂ : Bool}
    (heq : clusterNodePt (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (Sum.inr (⟨t10, ht1ne, ht1ev⟩, b₁)) =
      clusterNodePt (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (Sum.inr (⟨t10, ht1ne, ht1ev⟩, b₂))) :
    b₁ = b₂ := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t10, ht1ne⟩
  have _ := specChartX₀_isOpenImmersion (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t'))
  let _ : Algebra (residueAlgCl L)
      (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  have heq' := (clusterNodePt_inr_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t' ht1ev b₁).symm.trans
    (heq.trans (clusterNodePt_inr_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t' ht1ev b₂))
  have hP_eq := prime_asIdeal_eq_of_chart_equiv
    (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t')))
    (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' ht1ev).toRingEquiv heq'
  cases b₁ <;> cases b₂
  · rfl
  · exact False.elim (nodeIdeal2_false_ne_true (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' ht1ev)
      (evAnEvenChild ϖ hϖ f t' ht1ev)
      (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t' ht1ev)
      (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t' ht1ev) hP_eq)
  · exact False.elim (nodeIdeal2_false_ne_true (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' ht1ev)
      (evAnEvenChild ϖ hϖ f t' ht1ev)
      (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t' ht1ev)
      (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t' ht1ev) hP_eq.symm)
  · rfl

/-- `clusterNodePt : ClusterEdge L f → X₀` is injective. -/
lemma clusterNodePt_injective (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    Function.Injective (clusterNodePt (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  let edgeCluster : ClusterEdge L f → { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }
    | Sum.inl t => ⟨t.1, t.2.1⟩
    | Sum.inr (t, _) => ⟨t.1, t.2.1⟩
  intro e₁ e₂ heq
  have ht_eq : edgeCluster e₁ = edgeCluster e₂ := by
    by_contra hne
    let t₁ := edgeCluster e₁; let t₂ := edgeCluster e₂
    let i₁ : ChartIdx L f := Sum.inr (Sum.inr t₁)
    let i₂ : ChartIdx L f := Sum.inr (Sum.inr t₂)
    have hP_all : ∀ e : ClusterEdge L f,
        let t := edgeCluster e
        let i : ChartIdx L f := Sum.inr (Sum.inr t)
        ∃ P : Spec (.of (DH.A i ⊗[normRingOfIntegers L] residueAlgCl L)),
          (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).base P =
            clusterNodePt (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e ∧
          chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
            ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L) ∈
              (P : PrimeSpectrum _).asIdeal ∧
          chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
            ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L) ∈
              (P : PrimeSpectrum _).asIdeal ∧
          (algebraMap (normRingOfIntegers L) (DH.A i) ϖ) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L) ∈
              (P : PrimeSpectrum _).asIdeal := fun e => by
      rcases e with ⟨t0, htne, htodd⟩ | ⟨⟨t0, htne, htev⟩, b⟩
      · exact clusterNodePt_odd_preimage (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t0 htne htodd
      · exact clusterNodePt_even_preimage (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t0 htne htev b
    obtain ⟨P₁, hP₁, hQ1_mem⟩ := hP_all e₁
    obtain ⟨P₂, hP₂, _⟩ := hP_all e₂
    obtain ⟨R, hR⟩ := subringGlue_exists_sup_prime_of_baseChart_eq (k := residueAlgCl L) DH (hP₁.trans (heq.trans hP₂.symm))
    have hinj' : ∀ (g : RatFunc L) (hg_ne : g ≠ 0) (hg : g ∈ ringAn ϖ hϖ f t₁),
        g⁻¹ ∈ ringAn ϖ hϖ f t₁ ⊔ ringAn ϖ hϖ f t₂ →
        chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i₁ ⟨g, hg⟩
          ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L) ∈ (P₁ : PrimeSpectrum _).asIdeal →
        False := fun g hg_ne hg hinv hmem => by
      have hbase_le : ringAn ϖ hϖ f t₁ ⊔ ringAn ϖ hϖ f t₂ ≤
          (DH.A i₁ ⊔ DH.A i₂).comap
            (Algebra.ofId (RatFunc L) (CoverAmbientField L c f) |>.restrictScalars (normRingOfIntegers L)) :=
        sup_le
          (fun a ha => mem_sup_left_subalg
            (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i₁ ⟨a, ha⟩).2)
          (fun a ha => mem_sup_right_subalg
            (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i₂ ⟨a, ha⟩).2)
      have hinvH : (⟨g⁻¹, 0⟩ : CoverAmbientField L c f) ∈ (DH.A i₁ ⊔ DH.A i₂ : Subalgebra _ _) :=
        hbase_le hinv
      have hprod1 : (⟨⟨g⁻¹, 0⟩, hinvH⟩ : (DH.A i₁ ⊔ DH.A i₂ : Subalgebra _ _)) *
          ⟨⟨g, 0⟩, mem_sup_left_subalg (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i₁ ⟨g, hg⟩).2⟩ = 1 :=
        Subtype.ext (QuadExt.ext (by change g⁻¹ * g + _ = 1; rw [inv_mul_cancel₀ hg_ne]; simp) (by simp))
      exact not_mem_prime_of_mul_eq_one R hprod1 (hR _ hmem)
    have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    rcases ringAn_sup_inverts_node_coord ϖ hϖ f hne with hu | hv | hw
    · exact hinj' (uCoord ϖ hϖ f t₁)
        (div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))) _ hu hQ1_mem.1
    · exact hinj' (vCoord ϖ hϖ f t₁)
        (div_ne_zero ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)) (ratX_sub_ratC_ne_zero _)) _ hv hQ1_mem.2.1
    · exact hinj' (ratC (ϖ : L)) ((map_ne_zero _).mpr hϖ_ne) ((ringAn ϖ hϖ f t₁).algebraMap_mem ϖ)
        (by rwa [map_inv₀] at hw) hQ1_mem.2.2
  rcases e₁ with t₁ | ⟨t₁, b₁⟩ <;> rcases e₂ with t₂ | ⟨t₂, b₂⟩
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } => x.1) ht_eq))
  · exfalso; exact (Nat.not_even_iff_odd.mpr t₁.2.2) (congrArg (fun x => x.1.1.card) ht_eq ▸ t₂.2.2)
  · exfalso; exact (Nat.not_even_iff_odd.mpr t₂.2.2) (congrArg (fun x => x.1.1.card) ht_eq.symm ▸ t₁.2.2)
  · have ht12 : t₁ = t₂ := Subtype.ext (congrArg (fun x : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } => x.1) ht_eq)
    subst ht12
    rcases t₁ with ⟨t10, ht1ne, ht1ev⟩
    rw [clusterNodePt_even_bool_inj (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t10 ht1ne ht1ev heq]

/-- Complete point classification on `X₀`: any point not in the image of `clusterNodePt` is NOT nodal,
and if closed it is formally smooth (`IsSmoothPoint`). -/
lemma specialFibre_point_dichotomy (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (x : specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2))
    (hne : ∀ e : ClusterEdge L f, x ≠ clusterNodePt (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e) :
    ¬ IsNodalPoint (residueAlgCl L) _ x ∧
    (IsClosed ({x} : Set _) → IsSmoothPoint (residueAlgCl L) _ x) := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  have h2 := resBar_two_ne_zero (L := L) hp
  obtain ⟨i, P₀, hP₀⟩ := specChartX₀_jointly_surjective (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 x
  have _ := specChartX₀_isOpenImmersion (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  rcases i with ⟨⟨⟩⟩ | s | t
  · let _ : Algebra (residueAlgCl L) (coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2 ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    exact point_dichotomy_of_quadExt_chart h2 (denomInfBar_ne_zero ϖ hϖ f hR2)
      (hyperellipticInfPoly_ne_zero (compPoly_monic ϖ hϖ f (rootProper f hR2)))
      (hyperellipticInfPoly_compPoly_separable ϖ hϖ f (rootProper f hR2))
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩))
      (coverChartInfEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2).toRingEquiv hP₀
  · let _ : Algebra (residueAlgCl L) (coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    exact point_dichotomy_of_quadExt_chart h2 (denomSmBar_ne_zero ϖ hϖ f s)
      (compPoly_monic ϖ hϖ f s).ne_zero (compPoly_separable ϖ hϖ f s)
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s)))
      (coverChartSmEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s).toRingEquiv hP₀
  · let _ : Algebra (residueAlgCl L) (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    by_cases hev : Even t.1.1.card
    · exact point_dichotomy_of_algFiberProd2_chart h2 (denomAnUxBar_ne_zero ϖ hϖ f t)
        (compPoly_monic ϖ hϖ f (parentProper f t)).ne_zero (compPoly_separable ϖ hϖ f (parentProper f t))
        (denomAnVBar_ne_zero ϖ hϖ f t) (hyperellipticInfPoly_ne_zero (compPoly_monic ϖ hϖ f t.1))
        (hyperellipticInfPoly_compPoly_separable ϖ hϖ f t.1)
        (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev) (evAnEvenChild ϖ hϖ f t hev)
        (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t hev) (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t hev)
        (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)))
        (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev).toRingEquiv
        hP₀ (fun b h => hne (Sum.inr (⟨t.1, t.2, hev⟩, b))
          (h.trans (clusterNodePt_inr_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t hev b).symm))
    · have hodd := Nat.not_even_iff_odd.mp hev
      exact point_dichotomy_of_algFiberProd1_chart h2 (denomAnUxBar_ne_zero ϖ hϖ f t)
        (compPoly_monic ϖ hϖ f (parentProper f t)).ne_zero (compPoly_separable ϖ hϖ f (parentProper f t))
        (denomAnVBar_ne_zero ϖ hϖ f t) (hyperellipticInfPoly_ne_zero (compPoly_monic ϖ hϖ f t.1))
        (hyperellipticInfPoly_compPoly_separable ϖ hϖ f t.1) (evAnOddParent ϖ hϖ f t hodd) (evAnOddChild ϖ hϖ f t hodd)
        (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)))
        (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd).toRingEquiv
        hP₀ (fun h => hne (Sum.inl ⟨t.1, t.2, hodd⟩)
          (h.trans (clusterNodePt_inl_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t hodd).symm))

/-- Exact bijection `clusterNodeIso : ClusterEdge L f ≃ { x : X₀ // IsNodalPoint k̄ X₀ x }`. -/
def clusterNodeIso (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    ClusterEdge L f ≃
      { x : specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) //
        IsNodalPoint (residueAlgCl L) _ x } :=
  Equiv.ofBijective
    (fun e => ⟨clusterNodePt (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e,
      clusterNodePt_isNodalPoint (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e⟩)
    ⟨fun _ _ h => clusterNodePt_injective (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (congrArg Subtype.val h),
     fun ⟨x, hx⟩ => by
       by_contra hnot; push Not at hnot
       exact (specialFibre_point_dichotomy (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 x
         (fun e heq => hnot e (Subtype.ext heq.symm))).1 hx⟩

/-- Complete nodal special-fibre criterion (`specialFiberNodal`). -/
lemma clusterSpecialFiberNodal (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let X₀ := specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (∀ x : X₀, IsClosed ({x} : Set X₀) → IsSmoothPoint (residueAlgCl L) X₀ x ∨ IsNodalPoint (residueAlgCl L) X₀ x) ∧
    Nonempty (ClusterEdge L f ≃ { x : X₀ // IsNodalPoint (residueAlgCl L) X₀ x }) := by
  refine ⟨fun x hcl => ?_, ⟨clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2⟩⟩
  by_cases hnod : ∃ e : ClusterEdge L f,
      x = clusterNodePt (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e
  · obtain ⟨e, rfl⟩ := hnod
    exact Or.inr (clusterNodePt_isNodalPoint (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e)
  · push Not at hnod
    exact Or.inl ((specialFibre_point_dichotomy (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 x hnod).2 hcl)

end SpecialFibreNodalPts

end SimplyBranched.Conductors.DDMM
