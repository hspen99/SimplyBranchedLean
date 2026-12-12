/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.BranchPolynomial
public import SimplyBranched.Conductors.MainApplication
public import SimplyBranched.Deformation.FormalAlgRelativeSpec
public import SimplyBranched.Deformation.GoodLocus
public import SimplyBranched.Deformation.MainTheoremDescent
public import SimplyBranched.Deformation.MainTheoremGenericFibre
public import SimplyBranched.Deformation.MainTheoremGenericFibreFirstOrder
public import SimplyBranched.Deformation.Prop23

/-!
# Final assembly of Theorem 2.7, Theorem 1.1, and Corollary 1.3

Assembles the generic-fibre criterion `isSimplyBranched_genericFibre_of_charts`, the first-order
sign compatibility `firstOrderDeformationOfExtClass_smul_compat`, `exists_kRational_goodLocus`,
`exists_compatible_system_of_firstOrder`, `theorem_2_7_of_formal_deformation`, and
`corollary_1_3_of_theorem_1_1` downstream of a decoupled `Proposition2_8` interface (independent of
`FormalAlgebraisation.lean`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SimplyBranched.Deformation SimplyBranched.CurveCover

universe u

namespace SimplyBranched.Deformation

/-- Decoupled interface for **Spencer Proposition 2.8** (algebraisation of a compatible formal
system over `k[t]/(t^{n+1})` to a deformation over `k[[t]]`). -/
structure Proposition2_8 where
  algebraise :
    ∀ {k : Type u} [Field k] {C D : SmoothCurve k}
      (_hprojD : Stacks.HProjective.IsHProjective D.str)
      {π : CurveCover k C D} (sys : CompatibleFormalSystem π),
      ∃ 𝒟_inf : DeformationOver π (powerSeriesAug k),
        ∀ n : ℕ, DeformationOver.Isomorphic
          (𝒟_inf.baseChange (truncToTruncPoly k n) (aug_comp_truncToTruncPoly k n))
          (sys.defAt n)

/-- Any formal deformation `𝒟_inf` over `K[[t]]` whose first-order truncation matches
`firstOrderDeformationOfExtClass π ξ₀` for a good-locus class `ξ₀` has simply branched Laurent
generic fibre. -/
theorem isSimplyBranched_genericFibre_of_goodLocus_compat1
    {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (hgood : extPullbackMap π (AlgebraicClosure K) ξ₀ ∈ goodLocus π (AlgebraicClosure K))
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    (hcompat1 : DeformationOver.Isomorphic
      (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1))
      (firstOrderDeformationOfExtClass π ξ₀)) :
    (𝒟_inf.cover.fibre
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (LaurentSeries K))))).IsSimplyBranched := by
  let charts := Classical.choice (firstOrderDeformationOfExtClass_smul_compat π ξ₀ 𝒟_inf hcompat1)
  have hneg : extPullbackMap π (AlgebraicClosure K) (-ξ₀) =
      - extPullbackMap π (AlgebraicClosure K) ξ₀ := map_neg _ _
  have hgood' : extPullbackMap π (AlgebraicClosure K) (-ξ₀) ∈ goodLocus π (AlgebraicClosure K) := by
    rw [hneg]
    exact neg_mem_goodLocus π (AlgebraicClosure K) hgood
  have charts' : FormalDeformationCharts π 𝒟_inf (extPullbackMap π (AlgebraicClosure K) (-ξ₀)) := by
    rw [hneg]
    exact charts
  exact isSimplyBranched_genericFibre_of_charts π 𝒟_inf hgood' charts'

/-- **Spencer Theorem 2.7** assembled from a `Proposition2_8` witness. -/
theorem theorem_2_7_of_proposition_2_8 {K : Type u}
    [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    {C D : SmoothCurve K} (hprojD : Stacks.HProjective.IsHProjective D.str)
    (π : CurveCover K C D) (prop28 : Proposition2_8.{u}) :
    ∃ (T : Scheme.{u}) (strT : T ⟶ Spec (.of K)) (_instSm : Smooth strT)
      (_instGI : GeometricallyIntegral strT)
      (t₀ : SimplyBranched.Padic.KPointOver strT) (qT : RelativeSmoothCurve T)
      (covT : RelativeCurveCover T qT (D.toRelativeSmoothCurve.baseChange strT))
      (eC : (qT.fibre t₀.1).toScheme ≅ C.toScheme),
      eC.hom ≫ C.str = (qT.fibre t₀.1).str ∧
      (covT.fibre t₀.1).toHom ≫
        (pullback.snd t₀.1 (D.toRelativeSmoothCurve.baseChange strT).str ≫
          pullback.snd strT D.str) = eC.hom ≫ π.toHom ∧
      ∃ T' : T.Opens,
        (∀ t : SimplyBranched.Padic.KPointOver strT,
          t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ T' → (covT.fibre t.1).IsSimplyBranched) ∧
        (∀ W : Set (SimplyBranched.Padic.KPointOver strT),
          @IsOpen _ (SimplyBranched.Padic.padicTopology strT) W → t₀ ∈ W →
          ∃ t ∈ W, t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ T') := by
  let _ : CharZero (AlgebraicClosure K) :=
    charZero_of_ringHom_injective (algebraMap K (AlgebraicClosure K)) (RingHom.injective _)
  obtain ⟨ξ₀, hgood⟩ := exists_kRational_goodLocus π (AlgebraicClosure K)
  obtain ⟨𝒟, hD1, hL⟩ := exists_compatible_system_of_firstOrder (firstOrderDeformationOfExtClass π ξ₀)
  let sys := CompatibleFormalSystem.ofFirstOrderLiftSeq 𝒟 hL
  obtain ⟨𝒟_inf, hcompat⟩ := prop28.algebraise hprojD sys
  have hcompat1 : DeformationOver.Isomorphic
      (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1))
      (firstOrderDeformationOfExtClass π ξ₀) := by
    have h1 := hcompat 1
    change DeformationOver.Isomorphic _ (𝒟 1) at h1
    rwa [hD1] at h1
  exact theorem_2_7_of_formal_deformation π 𝒟_inf
    (isSimplyBranched_genericFibre_of_goodLocus_compat1 π hgood 𝒟_inf hcompat1)

/-- Construct the decoupled `Theorem1_1` interface from a `Proposition2_8` witness. -/
theorem theorem1_1_of_proposition_2_8 (p : ℕ) [Fact p.Prime] (prop28 : Proposition2_8.{u}) :
    SimplyBranched.Conductors.Theorem1_1.{u} p where
  exists_simplyBranched_family := by
    intro K _ _ _ _ _ C D hprojD π
    have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    obtain ⟨T, strT, _instSm, _instGI, t₀, qT, covT, eC, heC_str, heC_cov, T', hT'_sb, hT'_dense⟩ :=
      theorem_2_7_of_proposition_2_8 hprojD π prop28
    let _ : Smooth strT := _instSm
    let hLFT : LocallyOfFiniteType strT := inferInstance
    have heC_cov' : (covT.fibre t₀.1).toHom ≫ (SimplyBranched.Conductors.baseChangeFibreIso D t₀).hom =
        eC.hom ≫ π.toHom := by
      dsimp only [SimplyBranched.Conductors.baseChangeFibreIso, RelativeSmoothCurve.baseChange,
        SmoothCurve.toRelativeSmoothCurve]
      exact heC_cov
    exact ⟨T, strT, hLFT, t₀, qT, covT, eC, heC_str, heC_cov', T', hT'_sb, hT'_dense⟩

/-- **Spencer §1.2 Corollary 1.3** assembled from `Proposition2_8` and the cited degree-2 reduction
hypothesis `SimplyBranchedDegreeTwoReduction` (using the proved DDMM Theorem 11.3 and Kisin's local
constancy). -/
theorem corollary_1_3_of_proposition_2_8 (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (prop28 : Proposition2_8.{u})
    (hred : SimplyBranched.Conductors.SimplyBranchedDegreeTwoReduction.{u} p ℓ hpℓ)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C : SmoothCurve K}
    (π : CurveCover K C (SimplyBranched.projectiveLine K))
    (hdeg : π.deg < p)
    (hinf : π.isEtaleAtGeomPoint (SimplyBranched.Conductors.infinityGeomPoint K)) :
    SimplyBranched.WildConductor.wildConductorExponent p C ℓ =
      (SimplyBranched.WildConductor.w_K p π : ℝ) :=
  SimplyBranched.Conductors.corollary_1_3_of_theorem_1_1 p ℓ hpℓ
    (theorem1_1_of_proposition_2_8 p prop28) hred π hdeg hinf

end SimplyBranched.Deformation
