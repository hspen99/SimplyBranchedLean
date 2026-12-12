/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreNormChartsHelpers

/-!
# Affine Open Covers and Chart Morphisms for the Normalization `∐ C_v ⟶ X₀`

For each vertex `v : ClusterVertex L f` of the dual graph, defines:
1. `CompChartIdx L f v` (finite affine cover index: `none` = `s^{sm}`, `some none` = `∞` or `s^{an}`,
   `some (some t)` = `t^{an}` for proper children `t` of `s`).
2. `compChartRing v α`, `compChartOpen v α : Spec (compChartRing v α) ⟶ (clusterCompCurve v).toScheme`,
   and proves `compChartOpenCover v` is an affine open cover of `clusterCompCurve v`.
3. `compChartRingHom v α : coverRing S (compChartToChartIdx v α) ⊗[𝒪_L] k̄ →ₐ[k̄] compChartRing v α`
   and `compChartToX₀ v α : Spec (compChartRing v α) ⟶ X₀` over `Spec k̄`.
4. `CompFuncField v`, `compChartToFuncField v α`, and `compChartToFuncField_open_dominant`!
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial TensorProduct IntermediateField

universe u

section SpecialFibreNormCharts

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])

/-! ## Section 1: Component Curve Chart Indices, Rings & Affine Open Covers -/

/-- Underlying proper cluster of a dual-graph vertex `v : ClusterVertex L f`. -/
def vertexCluster : ClusterVertex L f → ProperCluster L f
  | Sum.inl s => ⟨s.1, s.2.1, s.2.2.1⟩
  | Sum.inr (s, _) => ⟨s.1, s.2.1, s.2.2.1⟩

/-- Proper child clusters of a proper cluster `s`, packaged as non-root proper clusters. -/
abbrev ProperChildOf (s : ProperCluster L f) : Type u :=
  { t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } // t.1.1 ∈ properChildren f s }

omit [FiniteDimensional K L] [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma parentProper_of_mem_properChildren {s : ProperCluster L f} (t : ProperChildOf f s) :
    parentProper f t.1 = s := by
  have htc : IsChildCluster (polyRootSetIn L f) s.1 t.1.1.1 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp t.2).1).2
  apply Subtype.ext
  exact clusterParent_eq_of_isChildCluster htc

/-- Chart index for the affine open cover of `C_v`:
- `none` = `s^{sm}` (`D(denomSmBar s)` on `A¹`),
- `some none` = `∞` (if `s = R₀`) or `s^{an}` (if `s ≠ R₀`) on the `∞`-chart,
- `some (some t)` = `t^{an}` (`D(denomAnUxBar t)` on `A¹`) for each proper child `t` of `s`. -/
abbrev CompChartIdx (v : ClusterVertex L f) : Type u :=
  Option (Option (ProperChildOf f (vertexCluster f v)))

/-- Target `ChartIdx L f` in `ℋ` corresponding to `(v, α)`. -/
def compChartToChartIdx (_hR2 : 2 ≤ (polyRootSetIn L f).card) (v : ClusterVertex L f) :
    CompChartIdx f v → ChartIdx L f
  | none => Sum.inr (Sum.inl (vertexCluster f v))
  | some none =>
      if hne : (vertexCluster f v).1 = polyRootSetIn L f then Sum.inl ⟨()⟩
      else Sum.inr (Sum.inr ⟨vertexCluster f v, hne⟩)
  | some (some t) => Sum.inr (Sum.inr t.1)

/-- Denominator polynomial `d ∈ k̄[X]` for chart `(v, α)` (in `A¹` coordinate for `none`/`some (some t)`,
or in `∞` coordinate for `some none`). -/
def compChartDenom (hR2 : 2 ≤ (polyRootSetIn L f).card) (v : ClusterVertex L f) :
    CompChartIdx f v → (residueAlgCl L)[X]
  | none => denomSmBar ϖ hϖ f (vertexCluster f v)
  | some none =>
      if hne : (vertexCluster f v).1 = polyRootSetIn L f then denomInfBar ϖ hϖ f hR2
      else denomAnVBar ϖ hϖ f ⟨vertexCluster f v, hne⟩
  | some (some t) => denomAnUxBar ϖ hϖ f t.1

omit [FiniteDimensional K L] in
lemma compChartDenom_ne_zero (hR2 : 2 ≤ (polyRootSetIn L f).card) (v : ClusterVertex L f)
    (α : CompChartIdx f v) : compChartDenom ϖ hϖ f hR2 v α ≠ 0 := by
  rcases α with _ | (_ | t)
  · exact denomSmBar_ne_zero ϖ hϖ f _
  · dsimp only [compChartDenom]; split_ifs
    · exact denomInfBar_ne_zero ϖ hϖ f hR2
    · exact denomAnVBar_ne_zero ϖ hϖ f _
  · exact denomAnUxBar_ne_zero ϖ hϖ f t.1

/-- Equation polynomial `g ∈ k̄[X]` for chart `(v, α)` (`compPoly s` on `A¹`,
`hyperellipticInfPoly (compPoly s)` on `∞`). -/
def compChartPoly (v : ClusterVertex L f) : CompChartIdx f v → (residueAlgCl L)[X]
  | none => compPoly ϖ hϖ f (vertexCluster f v)
  | some none => hyperellipticInfPoly (compPoly ϖ hϖ f (vertexCluster f v))
  | some (some _) => compPoly ϖ hϖ f (vertexCluster f v)

/-- Coordinate ring of the affine open chart `(v, α)` on `C_v`:
- `QuadExt (Localization.Away d) (algebraMap k̄[X] _ g)` for non-über-even `v = Sum.inl s`,
- `Localization.Away d` for über-even `v = Sum.inr (s, b)`. -/
def compChartRing (hR2 : 2 ≤ (polyRootSetIn L f).card) (v : ClusterVertex L f)
    (α : CompChartIdx f v) : Type u :=
  match v, α with
  | Sum.inl s, α =>
      let d := compChartDenom ϖ hϖ f hR2 (Sum.inl s) α
      QuadExt (Localization.Away d)
        (algebraMap (residueAlgCl L)[X] (Localization.Away d) (compChartPoly ϖ hϖ f (Sum.inl s) α))
  | Sum.inr sb, α =>
      Localization.Away (compChartDenom ϖ hϖ f hR2 (Sum.inr sb) α)

instance instCommRingCompChartRing (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v) :
    CommRing (compChartRing ϖ hϖ f hR2 v α) := by
  cases v <;> dsimp only [compChartRing] <;> infer_instance

instance instAlgebraCompChartRing (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v) :
    Algebra (residueAlgCl L) (compChartRing ϖ hϖ f hR2 v α) := by
  cases v with
  | inl s =>
    dsimp only [compChartRing]
    let d := compChartDenom ϖ hϖ f hR2 (Sum.inl s) α
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    exact ((algebraMap (Localization.Away d)
      (QuadExt (Localization.Away d)
        (algebraMap (residueAlgCl L)[X] (Localization.Away d) (compChartPoly ϖ hϖ f (Sum.inl s) α)))).comp
      (algebraMap (residueAlgCl L) (Localization.Away d))).toAlgebra
  | inr sb =>
    dsimp only [compChartRing]
    exact ((algebraMap (residueAlgCl L)[X]
      (Localization.Away (compChartDenom ϖ hϖ f hR2 (Sum.inr sb) α))).comp Polynomial.C).toAlgebra

/-- Sheet projection `QuadExt A 1 →ₐ[k] A`: `false ↦ (a + b)` (`y = +1`), `true ↦ (a - b)` (`y = -1`). -/
def quadExtOneSheetProj {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] (b : Bool) :
    let _ : Algebra k (QuadExt A (1 : A)) := ((algebraMap A _).comp (algebraMap k A)).toAlgebra
    QuadExt A (1 : A) →ₐ[k] A :=
  let _ : Algebra k (QuadExt A (1 : A)) := ((algebraMap A _).comp (algebraMap k A)).toAlgebra
  { toFun := fun z => if b then z.fst - z.snd else z.fst + z.snd
    map_one' := by cases b <;> simp
    map_mul' := fun x y => by cases b <;> dsimp <;> ring
    map_zero' := by cases b <;> simp
    map_add' := fun x y => by cases b <;> dsimp <;> ring
    commutes' := fun r => by cases b <;> simp }

omit [FiniteDimensional K L] in
/-- Helper: on `s : UberEvenCluster L f`, `compPoly sp = 1` and `hyperellipticInfPoly (compPoly sp) = 1`. -/
lemma compChartPoly_eq_one_of_uberEven (s : UberEvenCluster L f) (b : Bool)
    (α : CompChartIdx f (Sum.inr (s, b))) :
    compChartPoly ϖ hϖ f (Sum.inr (s, b)) α = 1 := by
  have h1 : compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩ = 1 :=
    compPoly_eq_one_of_isUberEven ϖ hϖ f s
  rcases α with _ | (_ | _)
  · exact h1
  · change hyperellipticInfPoly (compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩) = 1
    rw [h1, hyperellipticInfPoly_one]
  · exact h1

/-- Canonical open immersion `Spec (compChartRing v α) ⟶ (clusterCompCurve v).toScheme`. -/
def compChartOpen (hp : 2 < p) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v) :
    Spec (.of (compChartRing ϖ hϖ f hR2 v α)) ⟶ (clusterCompCurve ϖ hϖ f hp v).toScheme :=
  match v, α with
  | Sum.inl s, none =>
      let sp : ProperCluster L f := ⟨s.1, s.2.1, s.2.2.1⟩
      let g := compPoly ϖ hϖ f sp
      let d := compChartDenom ϖ hϖ f hR2 (Sum.inl s) none
      let _ : Field (HyperCurveField g) :=
        quadExtRatFuncField one_ne_zero (compPoly_monic ϖ hϖ f sp)
          (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
      let DC := smoothHyperellipticGlueData g (compPoly_monic ϖ hϖ f sp)
        (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
      let R := HyperellipticAffineRing 1 g
      let S := Localization.Away (algebraMap (residueAlgCl L)[X] R d)
      let _ : Algebra (residueAlgCl L) S := ((algebraMap R S).comp (algebraMap (residueAlgCl L) R)).toAlgebra
      let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
        ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
      let _ : Algebra (residueAlgCl L) (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] (Localization.Away d) g)) :=
        ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) (Localization.Away d))).toAlgebra
      let φ : DC.A ⟨false⟩ →+* compChartRing ϖ hϖ f hR2 (Sum.inl s) none :=
        (quadExtAwayEquiv g d).symm.toRingHom.comp
          ((algebraMap R S).comp (hyperA1Equiv g).symm.toRingHom)
      Spec.map (CommRingCat.ofHom φ) ≫ DC.ι ⟨false⟩
  | Sum.inl s, some (some t) =>
      let sp : ProperCluster L f := ⟨s.1, s.2.1, s.2.2.1⟩
      let g := compPoly ϖ hϖ f sp
      let d := compChartDenom ϖ hϖ f hR2 (Sum.inl s) (some (some t))
      let _ : Field (HyperCurveField g) :=
        quadExtRatFuncField one_ne_zero (compPoly_monic ϖ hϖ f sp)
          (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
      let DC := smoothHyperellipticGlueData g (compPoly_monic ϖ hϖ f sp)
        (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
      let R := HyperellipticAffineRing 1 g
      let S := Localization.Away (algebraMap (residueAlgCl L)[X] R d)
      let _ : Algebra (residueAlgCl L) S := ((algebraMap R S).comp (algebraMap (residueAlgCl L) R)).toAlgebra
      let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
        ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
      let _ : Algebra (residueAlgCl L) (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] (Localization.Away d) g)) :=
        ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) (Localization.Away d))).toAlgebra
      let φ : DC.A ⟨false⟩ →+* compChartRing ϖ hϖ f hR2 (Sum.inl s) (some (some t)) :=
        (quadExtAwayEquiv g d).symm.toRingHom.comp
          ((algebraMap R S).comp (hyperA1Equiv g).symm.toRingHom)
      Spec.map (CommRingCat.ofHom φ) ≫ DC.ι ⟨false⟩
  | Sum.inl s, some none =>
      let sp : ProperCluster L f := ⟨s.1, s.2.1, s.2.2.1⟩
      let g := compPoly ϖ hϖ f sp
      let d := compChartDenom ϖ hϖ f hR2 (Sum.inl s) (some none)
      let _ : Field (HyperCurveField g) :=
        quadExtRatFuncField one_ne_zero (compPoly_monic ϖ hϖ f sp)
          (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
      let DC := smoothHyperellipticGlueData g (compPoly_monic ϖ hϖ f sp)
        (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
      let R := HyperellipticAffineRing 1 (hyperellipticInfPoly g)
      let S := Localization.Away (algebraMap (residueAlgCl L)[X] R d)
      let _ : Algebra (residueAlgCl L) S := ((algebraMap R S).comp (algebraMap (residueAlgCl L) R)).toAlgebra
      let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
        ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
      let _ : Algebra (residueAlgCl L)
          (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] (Localization.Away d) (hyperellipticInfPoly g))) :=
        ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) (Localization.Away d))).toAlgebra
      let φ : DC.A ⟨true⟩ →+* compChartRing ϖ hϖ f hR2 (Sum.inl s) (some none) :=
        (quadExtAwayEquiv (hyperellipticInfPoly g) d).symm.toRingHom.comp
          ((algebraMap R S).comp (hyperInfEquiv g).symm.toRingHom)
      Spec.map (CommRingCat.ofHom φ) ≫ DC.ι ⟨true⟩
  | Sum.inr (s, b), none =>
      let d := compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) none
      let φ : (p1GlueData (residueAlgCl L)).A ⟨false⟩ →+* compChartRing ϖ hϖ f hR2 (Sum.inr (s, b)) none :=
        (algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp
          (polyEquivP1A1Ring (residueAlgCl L)).symm.toRingHom
      Spec.map (CommRingCat.ofHom φ) ≫ (p1GlueData (residueAlgCl L)).ι ⟨false⟩ ≫
        (p1GlueIsoProjectiveLine (residueAlgCl L)).hom
  | Sum.inr (s, b), some (some t) =>
      let d := compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) (some (some t))
      let φ : (p1GlueData (residueAlgCl L)).A ⟨false⟩ →+* compChartRing ϖ hϖ f hR2 (Sum.inr (s, b)) (some (some t)) :=
        (algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp
          (polyEquivP1A1Ring (residueAlgCl L)).symm.toRingHom
      Spec.map (CommRingCat.ofHom φ) ≫ (p1GlueData (residueAlgCl L)).ι ⟨false⟩ ≫
        (p1GlueIsoProjectiveLine (residueAlgCl L)).hom
  | Sum.inr (s, b), some none =>
      let d := compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) (some none)
      let φ : (p1GlueData (residueAlgCl L)).A ⟨true⟩ →+* compChartRing ϖ hϖ f hR2 (Sum.inr (s, b)) (some none) :=
        (algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp
          (polyEquivP1InfRing (residueAlgCl L)).symm.toRingHom
      Spec.map (CommRingCat.ofHom φ) ≫ (p1GlueData (residueAlgCl L)).ι ⟨true⟩ ≫
        (p1GlueIsoProjectiveLine (residueAlgCl L)).hom

lemma compChartOpen_isOpenImmersion (hp : 2 < p) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v) :
    IsOpenImmersion (compChartOpen ϖ hϖ f hp hR2 v α) := by
  rcases v with s | ⟨s, b⟩ <;> rcases α with _ | (_ | t)
  · let sp : ProperCluster L f := ⟨s.1, s.2.1, s.2.2.1⟩
    let g := compPoly ϖ hϖ f sp
    let _ : Field (HyperCurveField g) :=
      quadExtRatFuncField one_ne_zero (compPoly_monic ϖ hϖ f sp)
        (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
    let DC := smoothHyperellipticGlueData g (compPoly_monic ϖ hϖ f sp)
      (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
    dsimp only [compChartOpen]
    exact @IsOpenImmersion.comp _ _ _ _ _
      (isOpenImmersion_hyper_loc g (compChartDenom ϖ hϖ f hR2 (Sum.inl s) none) (hyperA1Equiv g))
      (DC.toSchemeGlueData.ι_isOpenImmersion ⟨false⟩)
  · let sp : ProperCluster L f := ⟨s.1, s.2.1, s.2.2.1⟩
    let g := compPoly ϖ hϖ f sp
    let _ : Field (HyperCurveField g) :=
      quadExtRatFuncField one_ne_zero (compPoly_monic ϖ hϖ f sp)
        (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
    let DC := smoothHyperellipticGlueData g (compPoly_monic ϖ hϖ f sp)
      (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
    dsimp only [compChartOpen]
    exact @IsOpenImmersion.comp _ _ _ _ _
      (isOpenImmersion_hyper_loc (hyperellipticInfPoly g)
        (compChartDenom ϖ hϖ f hR2 (Sum.inl s) (some none)) (hyperInfEquiv g))
      (DC.toSchemeGlueData.ι_isOpenImmersion ⟨true⟩)
  · let sp : ProperCluster L f := ⟨s.1, s.2.1, s.2.2.1⟩
    let g := compPoly ϖ hϖ f sp
    let _ : Field (HyperCurveField g) :=
      quadExtRatFuncField one_ne_zero (compPoly_monic ϖ hϖ f sp)
        (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
    let DC := smoothHyperellipticGlueData g (compPoly_monic ϖ hϖ f sp)
      (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
    dsimp only [compChartOpen]
    exact @IsOpenImmersion.comp _ _ _ _ _
      (isOpenImmersion_hyper_loc g (compChartDenom ϖ hϖ f hR2 (Sum.inl s) (some (some t))) (hyperA1Equiv g))
      (DC.toSchemeGlueData.ι_isOpenImmersion ⟨false⟩)
  · dsimp only [compChartOpen]
    exact @IsOpenImmersion.comp _ _ _ _ _
      (isOpenImmersion_poly_loc (compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) none) (polyEquivP1A1Ring (residueAlgCl L)))
      (@IsOpenImmersion.comp _ _ _ _ _
        ((p1GlueData (residueAlgCl L)).toSchemeGlueData.ι_isOpenImmersion ⟨false⟩)
        (IsOpenImmersion.of_isIso (g := (p1GlueIsoProjectiveLine (residueAlgCl L)).hom)))
  · dsimp only [compChartOpen]
    exact @IsOpenImmersion.comp _ _ _ _ _
      (isOpenImmersion_poly_loc (compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) (some none)) (polyEquivP1InfRing (residueAlgCl L)))
      (@IsOpenImmersion.comp _ _ _ _ _
        ((p1GlueData (residueAlgCl L)).toSchemeGlueData.ι_isOpenImmersion ⟨true⟩)
        (IsOpenImmersion.of_isIso (g := (p1GlueIsoProjectiveLine (residueAlgCl L)).hom)))
  · dsimp only [compChartOpen]
    exact @IsOpenImmersion.comp _ _ _ _ _
      (isOpenImmersion_poly_loc (compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) (some (some t))) (polyEquivP1A1Ring (residueAlgCl L)))
      (@IsOpenImmersion.comp _ _ _ _ _
        ((p1GlueData (residueAlgCl L)).toSchemeGlueData.ι_isOpenImmersion ⟨false⟩)
        (IsOpenImmersion.of_isIso (g := (p1GlueIsoProjectiveLine (residueAlgCl L)).hom)))

omit [FiniteDimensional K L] in
/-- Every prime ideal of `k̄[X]` avoids either `denomSmBar s` or `denomAnUxBar t` for some proper child `t` of `s`. -/
lemma exists_denom_not_mem_a1 (s : ProperCluster L f) (P : PrimeSpectrum (residueAlgCl L)[X]) :
    denomSmBar ϖ hϖ f s ∉ P.asIdeal ∨
    ∃ t : ProperChildOf f s, denomAnUxBar ϖ hϖ f t.1 ∉ P.asIdeal := by
  by_cases hsm : denomSmBar ϖ hϖ f s ∉ P.asIdeal
  · exact Or.inl hsm
  · push Not at hsm
    right
    dsimp only [denomSmBar] at hsm
    obtain ⟨t0, ht0_mem, hpow⟩ := P.isPrime.prod_mem_iff.mp hsm
    have hlin : Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f s t0) ∈ P.asIdeal :=
      P.isPrime.mem_of_pow_mem _ hpow
    have htc := (Finset.mem_filter.mp (Finset.mem_filter.mp ht0_mem).1).2
    have ht2 := (Finset.mem_filter.mp ht0_mem).2
    have ht_ne : t0 ≠ polyRootSetIn L f := fun heq => by
      have hss := htc.2.2.1; rw [heq] at hss
      exact (Finset.ssubset_iff_subset_ne.mp hss).2
        (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hss).1 s.2.1.1)
    let t : ProperChildOf f s := ⟨⟨⟨t0, htc.2.1, ht2⟩, ht_ne⟩, ht0_mem⟩
    refine ⟨t, fun hmem => ?_⟩
    have hev : (denomAnUxBar ϖ hϖ f t.1).eval (childCenterBar ϖ hϖ f s t0) ≠ 0 := by
      have hpar := parentProper_of_mem_properChildren f t
      have h1 := denomAnUxBar_eval_center ϖ hϖ f t.1
      rw [hpar] at h1; rw [h1]; exact anNodeConstBar_ne_zero ϖ hϖ f t.1
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (show (denomAnUxBar ϖ hϖ f t.1 -
        Polynomial.C ((denomAnUxBar ϖ hϖ f t.1).eval (childCenterBar ϖ hϖ f s t0))).eval
          (childCenterBar ϖ hϖ f s t0) = 0 by simp)
    have hC : Polynomial.C ((denomAnUxBar ϖ hϖ f t.1).eval (childCenterBar ϖ hϖ f s t0)) ∈ P.asIdeal := by
      have hsub : Polynomial.C ((denomAnUxBar ϖ hϖ f t.1).eval (childCenterBar ϖ hϖ f s t0)) =
          denomAnUxBar ϖ hϖ f t.1 - (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f s t0)) * q := by
        rw [← hq]; ring
      rw [hsub]; exact P.asIdeal.sub_mem hmem (P.asIdeal.mul_mem_right q hlin)
    exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal hC ((isUnit_iff_ne_zero.mpr hev).map Polynomial.C))

omit [FiniteDimensional K L] in
lemma compChartDenom_inf_not_mem_of_X_mem (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (P : PrimeSpectrum (residueAlgCl L)[X]) (hX : Polynomial.X ∈ P.asIdeal) :
    compChartDenom ϖ hϖ f hR2 v (some none) ∉ P.asIdeal := fun hmem => by
  have hev : (compChartDenom ϖ hϖ f hR2 v (some none)).eval 0 ≠ 0 := by
    dsimp only [compChartDenom]; split_ifs
    · rw [denomInfBar_eval_zero]; exact one_ne_zero
    · rw [denomAnVBar_eval_zero]; exact anNodeConstBar_ne_zero ϖ hϖ f _
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (show (compChartDenom ϖ hϖ f hR2 v (some none) -
      Polynomial.C ((compChartDenom ϖ hϖ f hR2 v (some none)).eval 0)).eval 0 = 0 by simp)
  rw [map_zero, sub_zero] at hq
  have hC : Polynomial.C ((compChartDenom ϖ hϖ f hR2 v (some none)).eval 0) ∈ P.asIdeal := by
    have hsub : Polynomial.C ((compChartDenom ϖ hϖ f hR2 v (some none)).eval 0) =
        compChartDenom ϖ hϖ f hR2 v (some none) - Polynomial.X * q := by
      rw [← hq]; ring
    rw [hsub]; exact P.asIdeal.sub_mem hmem (P.asIdeal.mul_mem_right q hX)
  exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal hC ((isUnit_iff_ne_zero.mpr hev).map Polynomial.C))

lemma compChartOpen_jointly_surjective_nonUber (hp : 2 < p) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (s : NonUberEvenCluster L f) (x : (clusterCompCurve ϖ hϖ f hp (Sum.inl s)).toScheme) :
    ∃ (α : CompChartIdx f (Sum.inl s)) (P : Spec (.of (compChartRing ϖ hϖ f hR2 (Sum.inl s) α))),
      (compChartOpen ϖ hϖ f hp hR2 (Sum.inl s) α).base P = x := by
  let sp : ProperCluster L f := ⟨s.1, s.2.1, s.2.2.1⟩
  let g := compPoly ϖ hϖ f sp
  let _ : Field (HyperCurveField g) :=
    quadExtRatFuncField one_ne_zero (compPoly_monic ϖ hϖ f sp)
      (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
  let DC := smoothHyperellipticGlueData g (compPoly_monic ϖ hϖ f sp)
    (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
  have h_a1 : ∀ y : PrimeSpectrum (DC.A ⟨false⟩), (DC.ι ⟨false⟩).base y = x →
      ∃ (α : CompChartIdx f (Sum.inl s)) (P : Spec (.of (compChartRing ϖ hϖ f hR2 (Sum.inl s) α))),
        (compChartOpen ϖ hϖ f hp hR2 (Sum.inl s) α).base P = x := fun y hy => by
    let yR : PrimeSpectrum (HyperellipticAffineRing 1 g) :=
      (Spec.map (CommRingCat.ofHom (hyperA1Equiv g).toRingHom)).base y
    let yX : PrimeSpectrum (residueAlgCl L)[X] :=
      (Spec.map (CommRingCat.ofHom (algebraMap (residueAlgCl L)[X] (HyperellipticAffineRing 1 g)))).base yR
    rcases exists_denom_not_mem_a1 ϖ hϖ f sp yX with hsm | ⟨t, ht⟩
    · obtain ⟨Q, hQ⟩ := spec_comap_hyper_loc_lift g (compChartDenom ϖ hϖ f hR2 (Sum.inl s) none)
        (hyperA1Equiv g) y hsm
      exact ⟨none, Q, scheme_comp_base_eq _ (DC.ι ⟨false⟩) hQ hy⟩
    · obtain ⟨Q, hQ⟩ := spec_comap_hyper_loc_lift g (compChartDenom ϖ hϖ f hR2 (Sum.inl s) (some (some t)))
        (hyperA1Equiv g) y ht
      exact ⟨some (some t), Q, scheme_comp_base_eq _ (DC.ι ⟨false⟩) hQ hy⟩
  obtain ⟨⟨b⟩, y, hy⟩ := DC.toSchemeGlueData.ι_jointly_surjective x
  cases b
  · exact h_a1 y hy
  · let yR : PrimeSpectrum (HyperellipticAffineRing 1 (hyperellipticInfPoly g)) :=
      (Spec.map (CommRingCat.ofHom (hyperInfEquiv g).toRingHom)).base y
    let yV : PrimeSpectrum (residueAlgCl L)[X] :=
      (Spec.map (CommRingCat.ofHom
        (algebraMap (residueAlgCl L)[X] (HyperellipticAffineRing 1 (hyperellipticInfPoly g))))).base yR
    by_cases hV : Polynomial.X ∈ yV.asIdeal
    · have hdR : algebraMap (residueAlgCl L)[X] (HyperellipticAffineRing 1 (hyperellipticInfPoly g))
          (compChartDenom ϖ hϖ f hR2 (Sum.inl s) (some none)) ∉ yR.asIdeal :=
        compChartDenom_inf_not_mem_of_X_mem ϖ hϖ f hR2 (Sum.inl s) yV hV
      obtain ⟨Q, hQ⟩ := spec_comap_hyper_loc_lift (hyperellipticInfPoly g)
        (compChartDenom ϖ hϖ f hR2 (Sum.inl s) (some none)) (hyperInfEquiv g) y hdR
      exact ⟨some none, Q, scheme_comp_base_eq _ (DC.ι ⟨true⟩) hQ hy⟩
    · have hloc_not : DC.loc ⟨true⟩ ⟨false⟩ ∉ y.asIdeal := by
        rw [← hyperInfEquiv_X_eq_loc g (compPoly_monic ϖ hϖ f sp) (compPoly_separable ϖ hϖ f sp)
          (compPoly_natDegree_pos ϖ hϖ f s)]
        exact hV
      obtain ⟨y', hy'⟩ := subringGlue_exists_other_chart DC ⟨true⟩ ⟨false⟩ y hloc_not
      exact h_a1 y' (hy'.trans hy)

lemma compChartOpen_jointly_surjective_uber (hp : 2 < p) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (s : UberEvenCluster L f) (b : Bool) (x : (clusterCompCurve ϖ hϖ f hp (Sum.inr (s, b))).toScheme) :
    ∃ (α : CompChartIdx f (Sum.inr (s, b))) (P : Spec (.of (compChartRing ϖ hϖ f hR2 (Sum.inr (s, b)) α))),
      (compChartOpen ϖ hϖ f hp hR2 (Sum.inr (s, b)) α).base P = x := by
  let sp : ProperCluster L f := ⟨s.1, s.2.1, s.2.2.1⟩
  let P1 := p1GlueData (residueAlgCl L)
  let xP : (projectiveLine (residueAlgCl L)).toScheme := x
  let x' := (p1GlueIsoProjectiveLine (residueAlgCl L)).inv.base xP
  have hx' : (p1GlueIsoProjectiveLine (residueAlgCl L)).hom.base x' = x :=
    congrArg (fun m : (projectiveLine (residueAlgCl L)).toScheme ⟶ _ => m.base xP)
      (p1GlueIsoProjectiveLine (residueAlgCl L)).inv_hom_id
  have h_a1 : ∀ y : PrimeSpectrum (P1.A ⟨false⟩), (P1.ι ⟨false⟩).base y = x' →
      ∃ (α : CompChartIdx f (Sum.inr (s, b))) (P : Spec (.of (compChartRing ϖ hϖ f hR2 (Sum.inr (s, b)) α))),
        (compChartOpen ϖ hϖ f hp hR2 (Sum.inr (s, b)) α).base P = x := fun y hy => by
    let yX : PrimeSpectrum (residueAlgCl L)[X] :=
      (Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring (residueAlgCl L)).toRingHom)).base y
    rcases exists_denom_not_mem_a1 ϖ hϖ f sp yX with hsm | ⟨t, ht⟩
    · obtain ⟨Q, hQ⟩ := spec_comap_loc_lift (polyEquivP1A1Ring (residueAlgCl L)).toRingEquiv
        (compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) none) y hsm
      exact ⟨none, Q, scheme_comp_base_eq _ _ hQ (scheme_comp_base_eq _ _ hy hx')⟩
    · obtain ⟨Q, hQ⟩ := spec_comap_loc_lift (polyEquivP1A1Ring (residueAlgCl L)).toRingEquiv
        (compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) (some (some t))) y ht
      exact ⟨some (some t), Q, scheme_comp_base_eq _ _ hQ (scheme_comp_base_eq _ _ hy hx')⟩
  obtain ⟨⟨c0⟩, y, hy⟩ := P1.toSchemeGlueData.ι_jointly_surjective x'
  cases c0
  · exact h_a1 y hy
  · let yV : PrimeSpectrum (residueAlgCl L)[X] :=
      (Spec.map (CommRingCat.ofHom (polyEquivP1InfRing (residueAlgCl L)).toRingHom)).base y
    by_cases hV : Polynomial.X ∈ yV.asIdeal
    · obtain ⟨Q, hQ⟩ := spec_comap_loc_lift (polyEquivP1InfRing (residueAlgCl L)).toRingEquiv
        (compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) (some none)) y
        (compChartDenom_inf_not_mem_of_X_mem ϖ hϖ f hR2 (Sum.inr (s, b)) yV hV)
      exact ⟨some none, Q, scheme_comp_base_eq _ _ hQ (scheme_comp_base_eq _ _ hy hx')⟩
    · have hloc_not : P1.loc ⟨true⟩ ⟨false⟩ ∉ y.asIdeal := by
        have heq : (polyEquivP1InfRing (residueAlgCl L)) Polynomial.X = P1.loc ⟨true⟩ ⟨false⟩ :=
          Subtype.ext (polyEquivP1InfRing_X (residueAlgCl L))
        rw [← heq]
        exact hV
      obtain ⟨y', hy'⟩ := subringGlue_exists_other_chart P1 ⟨true⟩ ⟨false⟩ y hloc_not
      exact h_a1 y' (hy'.trans hy)

/-- The open charts `{ compChartOpen v α }` jointly cover `(clusterCompCurve v).toScheme`. -/
lemma compChartOpen_jointly_surjective (hp : 2 < p) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (x : (clusterCompCurve ϖ hϖ f hp v).toScheme) :
    ∃ (α : CompChartIdx f v) (P : Spec (.of (compChartRing ϖ hϖ f hR2 v α))),
      (compChartOpen ϖ hϖ f hp hR2 v α).base P = x := by
  cases v with
  | inl s => exact compChartOpen_jointly_surjective_nonUber ϖ hϖ f hp hR2 s x
  | inr sb => exact compChartOpen_jointly_surjective_uber ϖ hϖ f hp hR2 sb.1 sb.2 x

/-- Affine open cover of `(clusterCompCurve v).toScheme` by `{ compChartOpen v α }`. -/
def compChartOpenCover (hp : 2 < p) (hR2 : 2 ≤ (polyRootSetIn L f).card) (v : ClusterVertex L f) :
    (clusterCompCurve ϖ hϖ f hp v).toScheme.OpenCover where
  I₀ := CompChartIdx f v
  X α := Spec (.of (compChartRing ϖ hϖ f hR2 v α))
  f α := compChartOpen ϖ hϖ f hp hR2 v α
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun x => compChartOpen_jointly_surjective ϖ hϖ f hp hR2 v x,
      fun α => compChartOpen_isOpenImmersion ϖ hϖ f hp hR2 v α⟩

/-! ## Section 2: Chart Morphisms `compChartToX₀` and Generic-Point Embeddings -/

/-- Projection `QuadExt (Away d) g →ₐ[k̄] compChartRing v α` (identity for `inl`, sheet `b` for `inr`). -/
def compChartQuadProj (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v) :
    let d := compChartDenom ϖ hϖ f hR2 v α
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L)
        (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] _ (compChartPoly ϖ hϖ f v α))) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
    QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] (Localization.Away d) (compChartPoly ϖ hϖ f v α))
      →ₐ[residueAlgCl L] compChartRing ϖ hϖ f hR2 v α := by
  intro d _ _
  cases v with
  | inl s =>
    exact AlgHom.id (residueAlgCl L) (compChartRing ϖ hϖ f hR2 (Sum.inl s) α)
  | inr sb =>
    rcases sb with ⟨s, b⟩
    let A := Localization.Away (compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) α)
    let _ : Algebra (residueAlgCl L) A :=
      ((algebraMap (residueAlgCl L)[X] A).comp Polynomial.C).toAlgebra
    let hA : A := algebraMap (residueAlgCl L)[X] A (compChartPoly ϖ hϖ f (Sum.inr (s, b)) α)
    have h1 : hA = (1 : A) := by
      change algebraMap (residueAlgCl L)[X] A (compChartPoly ϖ hϖ f (Sum.inr (s, b)) α) = 1
      rw [compChartPoly_eq_one_of_uberEven ϖ hϖ f s b α, map_one]
    let _ : Algebra (residueAlgCl L) (QuadExt A (1 : A)) :=
      ((algebraMap A (QuadExt A (1 : A))).comp (algebraMap (residueAlgCl L) A)).toAlgebra
    exact (quadExtOneSheetProj (k := residueAlgCl L) b).comp
      (quadExtMapEquiv (AlgEquiv.refl (R := residueAlgCl L) (A₁ := A))
        (hA := hA) (hB := (1 : A)) h1).toAlgHom

/-- Child-side annulus projection for `compChartToQuad` (non-root cluster `t'`). -/
def compChartToQuad_anChild (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t'
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    let d := denomAnVBar ϖ hϖ f t'
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L)
        (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] _ (hyperellipticInfPoly (compPoly ϖ hϖ f t'.1)))) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
    (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t'
      ⊗[normRingOfIntegers L] residueAlgCl L) →ₐ[residueAlgCl L]
      QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] (Localization.Away d)
        (hyperellipticInfPoly (compPoly ϖ hϖ f t'.1))) := by
  intro _ _ d _ _
  by_cases hev : Even t'.1.1.card
  · let e := coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' hev
    let p2 : AlgFiberProd (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' hev)
        (evAnEvenChild ϖ hϖ f t' hev) →ₐ[residueAlgCl L] _ :=
      (AlgHom.snd (residueAlgCl L) _ _).comp (Subalgebra.val _)
    exact p2.comp e.toAlgHom
  · have hodd := Nat.not_even_iff_odd.mp hev
    let e := coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' hodd
    let p2 : AlgFiberProd (evAnOddParent ϖ hϖ f t' hodd) (evAnOddChild ϖ hϖ f t' hodd) →ₐ[residueAlgCl L] _ :=
      (AlgHom.snd (residueAlgCl L) _ _).comp (Subalgebra.val _)
    exact p2.comp e.toAlgHom

/-- Parent-side annulus projection for `compChartToQuad` (child cluster `t` of `v`). -/
def compChartToQuad_anParent (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (v : ClusterVertex L f) (t : ProperChildOf f (vertexCluster f v)) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t.1
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    let d := denomAnUxBar ϖ hϖ f t.1
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L)
        (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] _ (compPoly ϖ hϖ f (vertexCluster f v)))) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
    (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t.1
      ⊗[normRingOfIntegers L] residueAlgCl L) →ₐ[residueAlgCl L]
      QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] (Localization.Away d)
        (compPoly ϖ hϖ f (vertexCluster f v))) := by
  intro _ _ d _ _
  have hpar : parentProper f t.1 = vertexCluster f v := parentProper_of_mem_properChildren f t
  have heq_p : compPoly ϖ hϖ f (parentProper f t.1) = compPoly ϖ hϖ f (vertexCluster f v) := by rw [hpar]
  let A := Localization.Away (denomAnUxBar ϖ hϖ f t.1)
  let _ : Algebra (residueAlgCl L) A :=
    ((algebraMap (residueAlgCl L)[X] A).comp Polynomial.C).toAlgebra
  let h₁ : A := algebraMap (residueAlgCl L)[X] A (compPoly ϖ hϖ f (parentProper f t.1))
  let h₂ : A := algebraMap (residueAlgCl L)[X] A (compPoly ϖ hϖ f (vertexCluster f v))
  let _ : Algebra (residueAlgCl L) (QuadExt A h₁) :=
    ((algebraMap A (QuadExt A h₁)).comp (algebraMap (residueAlgCl L) A)).toAlgebra
  let _ : Algebra (residueAlgCl L) (QuadExt A h₂) :=
    ((algebraMap A (QuadExt A h₂)).comp (algebraMap (residueAlgCl L) A)).toAlgebra
  by_cases hev : Even t.1.1.1.card
  · let e := coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t.1 hev
    let p1 : AlgFiberProd (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t.1 hev)
        (evAnEvenChild ϖ hϖ f t.1 hev) →ₐ[residueAlgCl L] _ :=
      (AlgHom.fst (residueAlgCl L) _ _).comp (Subalgebra.val _)
    exact ((quadExtMapEquiv (AlgEquiv.refl (R := residueAlgCl L) (A₁ := A))
        (hA := h₁) (hB := h₂) (congrArg (algebraMap (residueAlgCl L)[X] A) heq_p)).toAlgHom.comp p1).comp
      e.toAlgHom
  · have hodd := Nat.not_even_iff_odd.mp hev
    let e := coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t.1 hodd
    let p1 : AlgFiberProd (evAnOddParent ϖ hϖ f t.1 hodd) (evAnOddChild ϖ hϖ f t.1 hodd) →ₐ[residueAlgCl L] _ :=
      (AlgHom.fst (residueAlgCl L) _ _).comp (Subalgebra.val _)
    exact ((quadExtMapEquiv (AlgEquiv.refl (R := residueAlgCl L) (A₁ := A))
        (hA := h₁) (hB := h₂) (congrArg (algebraMap (residueAlgCl L)[X] A) heq_p)).toAlgHom.comp p1).comp
      e.toAlgHom

/-- Pre-projection `k̄`-algebra hom `coverRing S (compChartToChartIdx v α) ⊗[𝒪_L] k̄ →ₐ[k̄] QuadExt (Away d) g`. -/
def compChartToQuad (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
          (compChartToChartIdx f hR2 v α) ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    let d := compChartDenom ϖ hϖ f hR2 v α
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L)
        (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] _ (compChartPoly ϖ hϖ f v α))) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
    (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v α) ⊗[normRingOfIntegers L] residueAlgCl L) →ₐ[residueAlgCl L]
      QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] (Localization.Away d) (compChartPoly ϖ hϖ f v α)) := by
  cases α with
  | none =>
    intro _ _ d _ _
    let _ : Algebra (residueAlgCl L)
        (coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v)
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    exact (coverChartSmEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v)).toAlgHom
  | some opt =>
    cases opt with
    | none =>
      dsimp only [compChartToChartIdx, compChartDenom, compChartPoly]
      let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      let aux : ∀ (dec : Decidable ((vertexCluster f v).1 = polyRootSetIn L f)),
          let _ : Algebra (residueAlgCl L)
              (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
                (@dite _ ((vertexCluster f v).1 = polyRootSetIn L f) dec
                  (fun _ => Sum.inl ⟨()⟩)
                  (fun hne => Sum.inr (Sum.inr ⟨vertexCluster f v, hne⟩)))
                ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
          let d := @dite _ ((vertexCluster f v).1 = polyRootSetIn L f) dec
            (fun _ => denomInfBar ϖ hϖ f hR2)
            (fun hne => denomAnVBar ϖ hϖ f ⟨vertexCluster f v, hne⟩)
          let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
            ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
          let _ : Algebra (residueAlgCl L)
              (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] (Localization.Away d)
                (hyperellipticInfPoly (compPoly ϖ hϖ f (vertexCluster f v))))) :=
            ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
          (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
              (@dite _ ((vertexCluster f v).1 = polyRootSetIn L f) dec
                (fun _ => Sum.inl ⟨()⟩)
                (fun hne => Sum.inr (Sum.inr ⟨vertexCluster f v, hne⟩)))
              ⊗[normRingOfIntegers L] residueAlgCl L) →ₐ[residueAlgCl L]
            QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] (Localization.Away d)
              (hyperellipticInfPoly (compPoly ϖ hϖ f (vertexCluster f v)))) := by
        intro dec
        cases dec with
        | isTrue hR =>
          intro _ d _ _
          let _ : Algebra (residueAlgCl L)
              (coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2
                ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
          have hs_eq : vertexCluster f v = rootProper f hR2 := Subtype.ext hR
          have heq_p : hyperellipticInfPoly (compPoly ϖ hϖ f (rootProper f hR2)) =
              hyperellipticInfPoly (compPoly ϖ hϖ f (vertexCluster f v)) := by rw [hs_eq]
          let A := Localization.Away (denomInfBar ϖ hϖ f hR2)
          let _ : Algebra (residueAlgCl L) A :=
            ((algebraMap (residueAlgCl L)[X] A).comp Polynomial.C).toAlgebra
          let h₁ : A := algebraMap (residueAlgCl L)[X] A
            (hyperellipticInfPoly (compPoly ϖ hϖ f (rootProper f hR2)))
          let h₂ : A := algebraMap (residueAlgCl L)[X] A
            (hyperellipticInfPoly (compPoly ϖ hϖ f (vertexCluster f v)))
          let _ : Algebra (residueAlgCl L) (QuadExt A h₁) :=
            ((algebraMap A (QuadExt A h₁)).comp (algebraMap (residueAlgCl L) A)).toAlgebra
          let _ : Algebra (residueAlgCl L) (QuadExt A h₂) :=
            ((algebraMap A (QuadExt A h₂)).comp (algebraMap (residueAlgCl L) A)).toAlgebra
          exact (quadExtMapEquiv (AlgEquiv.refl (R := residueAlgCl L) (A₁ := A))
              (hA := h₁) (hB := h₂) (congrArg (algebraMap (residueAlgCl L)[X] A) heq_p)).toAlgHom.comp
            (coverChartInfEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2).toAlgHom
        | isFalse hR =>
          intro _ d _ _
          exact compChartToQuad_anChild (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits ⟨vertexCluster f v, hR⟩
      exact aux _
    | some t =>
      intro _ _ d _ _
      exact compChartToQuad_anParent (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v t

/-- `k̄`-algebra homomorphism `coverRing S (compChartToChartIdx v α) ⊗[𝒪_L] k̄ →ₐ[k̄] compChartRing v α`. -/
def compChartRingHom (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
          (compChartToChartIdx f hR2 v α) ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v α) ⊗[normRingOfIntegers L] residueAlgCl L) →ₐ[residueAlgCl L]
      compChartRing ϖ hϖ f hR2 v α :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (compChartToChartIdx f hR2 v α) ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  let d := compChartDenom ϖ hϖ f hR2 v α
  let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
    ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L)
      (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] (Localization.Away d) (compChartPoly ϖ hϖ f v α))) :=
    ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) (Localization.Away d))).toAlgebra
  (compChartQuadProj ϖ hϖ f hR2 v α).comp
    (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α)

/-- Chart morphism `Spec (compChartRing v α) ⟶ X₀` over `Spec k̄`. -/
def compChartToX₀ (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v) :
    Spec (.of (compChartRing ϖ hϖ f hR2 v α)) ⟶
      specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (compChartToChartIdx f hR2 v α) ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  Spec.map (CommRingCat.ofHom (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α).toRingHom) ≫
    specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (compChartToChartIdx f hR2 v α)

lemma compChartToX₀_over (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v) :
    compChartToX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α ≫
        pullback.snd (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
          (closedPointMorph L) =
      compChartOpen ϖ hϖ f hp hR2 v α ≫ (clusterCompCurve ϖ hϖ f hp v).str := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (compChartToChartIdx f hR2 v α) ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  dsimp only [compChartToX₀]
  rw [Category.assoc, specChartX₀_snd]
  refine (spec_map_comp_includeRight
    (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α).toRingHom
    (fun r => (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α).commutes r)).trans ?_
  rcases v with s | ⟨s, b⟩ <;> rcases α with _ | (_ | t) <;> dsimp only [compChartOpen]
  · let sp : ProperCluster L f := ⟨s.1, s.2.1, s.2.2.1⟩
    let g := compPoly ϖ hϖ f sp
    let _ : Field (HyperCurveField g) :=
      quadExtRatFuncField one_ne_zero (compPoly_monic ϖ hϖ f sp)
        (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
    let DC := smoothHyperellipticGlueData g (compPoly_monic ϖ hϖ f sp)
      (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
    exact (spec_map_hyper_loc_comp_str DC ⟨false⟩ g (compChartDenom ϖ hϖ f hR2 (Sum.inl s) none)
      (hyperA1Equiv g)).symm.trans (Category.assoc _ _ _).symm
  · let sp : ProperCluster L f := ⟨s.1, s.2.1, s.2.2.1⟩
    let g := compPoly ϖ hϖ f sp
    let _ : Field (HyperCurveField g) :=
      quadExtRatFuncField one_ne_zero (compPoly_monic ϖ hϖ f sp)
        (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
    let DC := smoothHyperellipticGlueData g (compPoly_monic ϖ hϖ f sp)
      (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
    exact (spec_map_hyper_loc_comp_str DC ⟨true⟩ (hyperellipticInfPoly g)
      (compChartDenom ϖ hϖ f hR2 (Sum.inl s) (some none)) (hyperInfEquiv g)).symm.trans (Category.assoc _ _ _).symm
  · let sp : ProperCluster L f := ⟨s.1, s.2.1, s.2.2.1⟩
    let g := compPoly ϖ hϖ f sp
    let _ : Field (HyperCurveField g) :=
      quadExtRatFuncField one_ne_zero (compPoly_monic ϖ hϖ f sp)
        (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
    let DC := smoothHyperellipticGlueData g (compPoly_monic ϖ hϖ f sp)
      (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
    exact (spec_map_hyper_loc_comp_str DC ⟨false⟩ g (compChartDenom ϖ hϖ f hR2 (Sum.inl s) (some (some t)))
      (hyperA1Equiv g)).symm.trans (Category.assoc _ _ _).symm
  · exact ((spec_map_poly_loc_comp_str (p1GlueData (residueAlgCl L)) ⟨false⟩
      (compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) none) (polyEquivP1A1Ring (residueAlgCl L))).symm.trans
      (congrArg (_ ≫ (p1GlueData (residueAlgCl L)).ι ⟨false⟩ ≫ ·) (p1GlueIsoProjectiveLine_over (residueAlgCl L)).symm)).trans
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)
  · exact ((spec_map_poly_loc_comp_str (p1GlueData (residueAlgCl L)) ⟨true⟩
      (compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) (some none)) (polyEquivP1InfRing (residueAlgCl L))).symm.trans
      (congrArg (_ ≫ (p1GlueData (residueAlgCl L)).ι ⟨true⟩ ≫ ·) (p1GlueIsoProjectiveLine_over (residueAlgCl L)).symm)).trans
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)
  · exact ((spec_map_poly_loc_comp_str (p1GlueData (residueAlgCl L)) ⟨false⟩
      (compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) (some (some t))) (polyEquivP1A1Ring (residueAlgCl L))).symm.trans
      (congrArg (_ ≫ (p1GlueData (residueAlgCl L)).ι ⟨false⟩ ≫ ·) (p1GlueIsoProjectiveLine_over (residueAlgCl L)).symm)).trans
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)

/-- Function field `K(C_v)` of component curve `C_v`. -/
def CompFuncField (v : ClusterVertex L f) : Type u :=
  match v with
  | Sum.inl s => HyperCurveField (compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
  | Sum.inr _ => RatFunc (residueAlgCl L)

instance instFieldCompFuncField (v : ClusterVertex L f) : Field (CompFuncField ϖ hϖ f v) := by
  cases v with
  | inl s =>
    dsimp only [CompFuncField]
    exact quadExtRatFuncField one_ne_zero (compPoly_monic ϖ hϖ f _) (compPoly_separable ϖ hϖ f _)
      (compPoly_natDegree_pos ϖ hϖ f s)
  | inr _ => dsimp only [CompFuncField]; infer_instance

instance instAlgebraCompFuncField (v : ClusterVertex L f) :
    Algebra (residueAlgCl L) (CompFuncField ϖ hϖ f v) := by
  cases v with
  | inl s =>
    dsimp only [CompFuncField]
    exact ((algebraMap (RatFunc (residueAlgCl L)) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
  | inr _ => dsimp only [CompFuncField]; infer_instance

/-- Canonical `k̄`-algebra embedding `compChartRing v α →ₐ[k̄] CompFuncField v`. -/
def compChartToFuncField (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v) :
    compChartRing ϖ hϖ f hR2 v α →ₐ[residueAlgCl L] CompFuncField ϖ hϖ f v :=
  match v, α with
  | Sum.inl s, none =>
      quadExtA1LocToFuncField (compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
        (compChartDenom ϖ hϖ f hR2 (Sum.inl s) none)
        (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inl s) none)
  | Sum.inl s, some none =>
      quadExtInfLocToFuncField (compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
        (compChartDenom ϖ hϖ f hR2 (Sum.inl s) (some none))
        (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inl s) (some none))
  | Sum.inl s, some (some t) =>
      quadExtA1LocToFuncField (compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
        (compChartDenom ϖ hϖ f hR2 (Sum.inl s) (some (some t)))
        (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inl s) (some (some t)))
  | Sum.inr (s, b), none =>
      p1A1LocToFuncField (residueAlgCl L)
        (compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) none)
        (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inr (s, b)) none)
  | Sum.inr (s, b), some none =>
      p1InfLocToFuncField (residueAlgCl L)
        (compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) (some none))
        (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inr (s, b)) (some none))
  | Sum.inr (s, b), some (some t) =>
      p1A1LocToFuncField (residueAlgCl L)
        (compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) (some (some t)))
        (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inr (s, b)) (some (some t)))

lemma compChartToFuncField_open_eq_nonUber (hp : 2 < p) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (s : NonUberEvenCluster L f) (α : CompChartIdx f (Sum.inl s)) :
    Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 (Sum.inl s) α).toRingHom) ≫
        compChartOpen ϖ hϖ f hp hR2 (Sum.inl s) α =
      Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 (Sum.inl s) none).toRingHom) ≫
        compChartOpen ϖ hϖ f hp hR2 (Sum.inl s) none := by
  let sp : ProperCluster L f := ⟨s.1, s.2.1, s.2.2.1⟩
  let g := compPoly ϖ hϖ f sp
  let _ : Field (HyperCurveField g) :=
    quadExtRatFuncField one_ne_zero (compPoly_monic ϖ hϖ f sp)
      (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
  let DC := smoothHyperellipticGlueData g (compPoly_monic ϖ hϖ f sp)
    (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s)
  have h_a1_none :
      Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 (Sum.inl s) none).toRingHom) ≫
        compChartOpen ϖ hϖ f hp hR2 (Sum.inl s) none =
      Spec.map (CommRingCat.ofHom (Subalgebra.val (DC.A ⟨false⟩)).toRingHom) ≫ DC.ι ⟨false⟩ := by
    dsimp only [compChartOpen]
    exact spec_map_comp_eq_of_apply (DC.ι ⟨false⟩) _ _ _ fun z =>
      quadExtA1_loc_lift_hyperA1 g (compChartDenom ϖ hϖ f hR2 (Sum.inl s) none)
        (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inl s) none) z
  rcases α with _ | (_ | t)
  · rfl
  · rw [h_a1_none, ← subringGlue_val_comp_ι_eq DC ⟨true⟩ ⟨false⟩]
    dsimp only [compChartOpen]
    exact spec_map_comp_eq_of_apply (DC.ι ⟨true⟩) _ _ _ fun z =>
      quadExtInf_loc_lift_hyperInf g (compChartDenom ϖ hϖ f hR2 (Sum.inl s) (some none))
        (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inl s) (some none)) z
  · rw [h_a1_none]
    dsimp only [compChartOpen]
    exact spec_map_comp_eq_of_apply (DC.ι ⟨false⟩) _ _ _ fun z =>
      quadExtA1_loc_lift_hyperA1 g (compChartDenom ϖ hϖ f hR2 (Sum.inl s) (some (some t)))
        (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inl s) (some (some t))) z

lemma compChartToFuncField_open_eq_uber (hp : 2 < p) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (s : UberEvenCluster L f) (b : Bool) (α : CompChartIdx f (Sum.inr (s, b))) :
    Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 (Sum.inr (s, b)) α).toRingHom) ≫
        compChartOpen ϖ hϖ f hp hR2 (Sum.inr (s, b)) α =
      Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 (Sum.inr (s, b)) none).toRingHom) ≫
        compChartOpen ϖ hϖ f hp hR2 (Sum.inr (s, b)) none := by
  let P1 := p1GlueData (residueAlgCl L)
  let mA1 : (residueAlgCl L)[X] →+* RatFunc (residueAlgCl L) :=
    (Subalgebra.val (p1A1Ring (residueAlgCl L))).toRingHom.comp (polyEquivP1A1Ring (residueAlgCl L)).toRingHom
  let mInf : (residueAlgCl L)[X] →+* RatFunc (residueAlgCl L) :=
    (Subalgebra.val (p1InfRing (residueAlgCl L))).toRingHom.comp (polyEquivP1InfRing (residueAlgCl L)).toRingHom
  have h_a1_none :
      Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 (Sum.inr (s, b)) none).toRingHom) ≫
        compChartOpen ϖ hϖ f hp hR2 (Sum.inr (s, b)) none =
      Spec.map (CommRingCat.ofHom (Subalgebra.val (P1.A ⟨false⟩)).toRingHom) ≫
        P1.ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine (residueAlgCl L)).hom := by
    let d := compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) none
    have hmu : IsUnit (mA1 d) :=
      isUnit_polyEquivP1A1Ring_val (residueAlgCl L) d (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inr (s, b)) none)
    dsimp only [compChartOpen]
    exact spec_map_comp_eq_of_apply (P1.ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine (residueAlgCl L)).hom) _ _ _ fun z =>
      (IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := mA1) hmu
        ((polyEquivP1A1Ring (residueAlgCl L)).symm z)).trans
        (congrArg Subtype.val ((polyEquivP1A1Ring (residueAlgCl L)).apply_symm_apply z))
  rcases α with _ | (_ | t)
  · rfl
  · rw [h_a1_none, ← Category.assoc, ← subringGlue_val_comp_ι_eq P1 ⟨true⟩ ⟨false⟩, Category.assoc]
    let d := compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) (some none)
    have hmu : IsUnit (mInf d) :=
      isUnit_polyEquivP1InfRing_val (residueAlgCl L) d (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inr (s, b)) (some none))
    dsimp only [compChartOpen]
    exact spec_map_comp_eq_of_apply (P1.ι ⟨true⟩ ≫ (p1GlueIsoProjectiveLine (residueAlgCl L)).hom) _ _ _ fun z =>
      (IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := mInf) hmu
        ((polyEquivP1InfRing (residueAlgCl L)).symm z)).trans
        (congrArg Subtype.val ((polyEquivP1InfRing (residueAlgCl L)).apply_symm_apply z))
  · rw [h_a1_none]
    let d := compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) (some (some t))
    have hmu : IsUnit (mA1 d) :=
      isUnit_polyEquivP1A1Ring_val (residueAlgCl L) d (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inr (s, b)) (some (some t)))
    dsimp only [compChartOpen]
    exact spec_map_comp_eq_of_apply (P1.ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine (residueAlgCl L)).hom) _ _ _ fun z =>
      (IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := mA1) hmu
        ((polyEquivP1A1Ring (residueAlgCl L)).symm z)).trans
        (congrArg Subtype.val ((polyEquivP1A1Ring (residueAlgCl L)).apply_symm_apply z))

/-- All chart embeddings `Spec (CompFuncField v) ⟶ Spec (compChartRing v α) ⟶ C_v` agree and equal
the canonical generic point morphism of `C_v`. -/
lemma compChartToFuncField_open_eq (hp : 2 < p) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v) :
    Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v α).toRingHom) ≫
        compChartOpen ϖ hϖ f hp hR2 v α =
      Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v none).toRingHom) ≫
        compChartOpen ϖ hϖ f hp hR2 v none := by
  cases v with
  | inl s => exact compChartToFuncField_open_eq_nonUber ϖ hϖ f hp hR2 s α
  | inr sb => exact compChartToFuncField_open_eq_uber ϖ hϖ f hp hR2 sb.1 sb.2 α

/-- `Spec (CompFuncField v) ⟶ (clusterCompCurve v).toScheme` is dominant. -/
lemma compChartToFuncField_open_dominant (hp : 2 < p) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) :
    IsDominant (Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v none).toRingHom) ≫
      compChartOpen ϖ hϖ f hp hR2 v none) := by
  have _ : IsIntegral (clusterCompCurve ϖ hϖ f hp v).toScheme := SimplyBranched.smoothCurve_isIntegral _
  cases v with
  | inl s =>
    have _ := compChartOpen_isOpenImmersion ϖ hϖ f hp hR2 (Sum.inl s) none
    exact isDominant_spec_inj_comp_open (compChartOpen ϖ hϖ f hp hR2 (Sum.inl s) none)
      (compChartToFuncField ϖ hϖ f hR2 (Sum.inl s) none).toRingHom
      (quadExtA1LocToFuncField_injective (compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
        (compChartDenom ϖ hϖ f hR2 (Sum.inl s) none)
        (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inl s) none))
  | inr sb =>
    rcases sb with ⟨s, b⟩
    have _ := compChartOpen_isOpenImmersion ϖ hϖ f hp hR2 (Sum.inr (s, b)) none
    exact isDominant_spec_inj_comp_open (compChartOpen ϖ hϖ f hp hR2 (Sum.inr (s, b)) none)
      (compChartToFuncField ϖ hϖ f hR2 (Sum.inr (s, b)) none).toRingHom
      (p1A1LocToFuncField_injective (residueAlgCl L)
        (compChartDenom ϖ hϖ f hR2 (Sum.inr (s, b)) none)
        (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inr (s, b)) none))

end SpecialFibreNormCharts

end SimplyBranched.Conductors.DDMM
