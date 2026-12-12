/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.MainTheoremGenericFibreBase
public import SimplyBranched.Deformation.MainTheoremGenericFibreCluster

/-!
# Generic fibre of a formal deformation over `K[[t]]`

Assembles `MainTheoremGenericFibreBase` and `MainTheoremGenericFibreCluster` to show that any
formal deformation `𝒟_inf` over `K[[t]]` admitting `goodLocus`-compatible local completion charts
has simply branched generic fibre over `LaurentSeries K`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace SimplyBranched.Deformation

/-- The two constructions of the geometric generic base point
`Spec (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))) ⟶ Spec K[[t]]` agree. -/
lemma geometricGenericBasePoint_eq (K : Type u) [Field K] :
    geometricGenericBasePoint K = Spec.map (CommRingCat.ofHom
      ((laurentSeriesToAlgClosure K).comp (algebraMap (PowerSeries K) (LaurentSeries K)))) :=
  congrArg Spec.map <| CommRingCat.hom_ext <| RingHom.ext fun f =>
    congrArg (algebraMap (LaurentSeries (AlgebraicClosure K))
        (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))))
      ((RingHom.congr_fun (laurentSeriesMapLocal_comp_algebraMap (algebraMap K (AlgebraicClosure K))
          (RingHom.injective _)) f).trans
        (RingHom.congr_fun (laurentSeriesMap_comp_algebraMap (algebraMap K (AlgebraicClosure K))
          (RingHom.injective _)) f).symm)

/-- A formal deformation `𝒟_inf` over `K[[t]]` admitting good-locus local completion charts
around every ramification point of `π_Ω` has simply branched Laurent generic fibre. -/
theorem isSimplyBranched_genericFibre_of_charts {K : Type u} [Field K] [CharZero K]
    {C D : SmoothCurve K} (π : CurveCover K C D) (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (hgood : extPullbackMap π (AlgebraicClosure K) ξ₀ ∈ goodLocus π (AlgebraicClosure K))
    (charts : FormalDeformationCharts π 𝒟_inf (extPullbackMap π (AlgebraicClosure K) ξ₀)) :
    (𝒟_inf.cover.fibre (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (LaurentSeries K))))).IsSimplyBranched := by
  let Ω := AlgebraicClosure K
  let Ω_η := AlgebraicClosure (LaurentSeries Ω)
  let π_Ω := CurveCover.baseChange Ω π
  have _ : CharZero Ω := charZero_of_ringHom_injective (algebraMap K Ω) (RingHom.injective _)
  have _ : CharZero Ω_η := charZero_laurentSeriesAlgClosureLocal K
  have hgeom : (𝒟_inf.cover.fibre (geometricGenericBasePoint K)).IsSimplyBranched := by
    obtain ⟨p, hp_ne, hp_inj, hp_ram, hp_branch_inj⟩ :=
      exists_ramifiedCluster_genericGeomFibre π 𝒟_inf (extPullbackMap π Ω ξ₀) hgood charts
    have hle_deg : totalRamificationDeg (𝒟_inf.cover.fibre (Spec.map (CommRingCat.ofHom
        ((laurentSeriesToAlgClosure K).comp (algebraMap (PowerSeries K) (LaurentSeries K)))))) ≤
        totalRamificationDeg (π.baseChange Ω) :=
      totalRamificationDeg_genericGeomFibre_le π 𝒟_inf
    have hle_geom : totalRamificationDeg (𝒟_inf.cover.fibre (geometricGenericBasePoint K)) ≤
        totalRamificationDeg (π.baseChange Ω) :=
      (congrArg (fun q => totalRamificationDeg (𝒟_inf.cover.fibre q) ≤
        totalRamificationDeg (π.baseChange Ω)) (geometricGenericBasePoint_eq K)).mpr hle_deg
    have hle : totalRamificationDeg (𝒟_inf.cover.fibre (geometricGenericBasePoint K)) ≤
        Fintype.card (ClusterIdx π_Ω) :=
      hle_geom.trans_eq (card_clusterIdx_eq π_Ω).symm
    exact isSimplyBranched_of_ramification_lower_bound (𝒟_inf.cover.fibre (geometricGenericBasePoint K))
      p hp_inj hp_ne hp_ram hp_branch_inj hle
  exact isSimplyBranched_laurentFibre_of_geom 𝒟_inf
    ((congrArg (fun q => (𝒟_inf.cover.fibre q).IsSimplyBranched) (geometricGenericBasePoint_eq K)).mp hgeom)

end SimplyBranched.Deformation
