/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.MainApplicationHelpers
public import SimplyBranched.Conductors.DDMM.MainTheorem
public import SimplyBranched.Conductors.Kisin.MainTheorem

/-!
# Main Application: Spencer §1.2 Corollary 1.3 (`w_K(π) = sw_K(H¹(C_{K̄}, ℚ_ℓ))`)

Establishes Corollary 1.3 decoupled from `Deformation/MainTheorem.lean` via two explicit
hypothesis structures:
- `Theorem1_1`: existence of a simply branched deformation family (Spencer, arXiv:2607.24454,
  Theorem 1.1), discharged unconditionally by `SimplyBranched.Deformation.theorem_1_1`.
- `SimplyBranchedDegreeTwoReduction`: reduction of wild conductor exponents of simply branched
  covers of degree `< p` to degree-2 covers with the same branch locus (cited in Spencer §1.2;
  taken as an external hypothesis and not proved in this repository).

Combined with the proved DDMM Theorem 11.3 (`DDMM.ddmm_theorem_11_3`) and Kisin's local constancy
(`Kisin.kisin_local_constancy`), these yield `corollary_1_3_of_theorem_1_1`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial
open scoped ContinuousMap Classical IntermediateField TensorProduct

universe u

namespace SimplyBranched.Conductors

open SimplyBranched.WildConductor

section Corollary1_3

/-- Decoupled interface for **Theorem 1.1** (Spencer, arXiv:2607.24454, Theorem 1.1: existence of a
simply branched deformation family; proved unconditionally in `SimplyBranched.Deformation.theorem_1_1`). -/
structure Theorem1_1 (p : ℕ) [Fact p.Prime] where
  exists_simplyBranched_family :
    ∀ {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
      [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
      {C D : SmoothCurve K} (_hprojD : Stacks.HProjective.IsHProjective D.str) (π : CurveCover K C D),
      ∃ (T : Scheme.{u}) (strT : T ⟶ Spec (.of K)) (_instLFT : LocallyOfFiniteType strT)
        (t₀ : SimplyBranched.Padic.KPointOver strT) (qT : RelativeSmoothCurve T)
        (covT : RelativeCurveCover T qT (D.toRelativeSmoothCurve.baseChange strT)) (eC : (qT.fibre t₀.1).toScheme ≅ C.toScheme),
        eC.hom ≫ C.str = (qT.fibre t₀.1).str ∧ (covT.fibre t₀.1).toHom ≫ (baseChangeFibreIso D t₀).hom = eC.hom ≫ π.toHom ∧
        ∃ T' : T.Opens, (∀ t : SimplyBranched.Padic.KPointOver strT, t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ T' → (covT.fibre t.1).IsSimplyBranched) ∧
          (∀ W : Set (SimplyBranched.Padic.KPointOver strT), @IsOpen _ (SimplyBranched.Padic.padicTopology strT) W → t₀ ∈ W →
            ∃ t ∈ W, t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ T')

/-- External hypothesis encapsulating the cited reduction of simply branched covers of degree `< p`
to degree-2 covers with the same branch locus and wild conductor exponent (Spencer §1.2, citing
Spencer's earlier Theorem 1.1). This reduction is assumed as an explicit hypothesis and is not
proved in this repository. -/
structure SimplyBranchedDegreeTwoReduction (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ) where
  reduce :
    ∀ {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
      {C : SmoothCurve K} (π : CurveCover K C (projectiveLine K)), π.IsSimplyBranched → π.isEtaleAtGeomPoint (infinityGeomPoint K) → π.deg < p →
      (π.deg = 1 → wildConductorExponent p C ℓ = 0) ∧
      (2 ≤ π.deg → ∃ (H : SmoothCurve K) (π_H : CurveCover K H (projectiveLine K)), π_H.deg = 2 ∧ π_H.isEtaleAtGeomPoint (infinityGeomPoint K) ∧
        (∀ y : GeomPoint (projectiveLine K).toScheme, π.isEtaleAtGeomPoint y ↔ π_H.isEtaleAtGeomPoint y) ∧ wildConductorExponent p C ℓ = wildConductorExponent p H ℓ)

/-- **Spencer §1.2 Corollary 1.3** (`sw_K(H¹(C_{K̄}, ℚ_ℓ)) = w_K(π)`), conditional on
`Theorem1_1` (discharged in `Deformation/MainTheorem.lean`) and the cited degree-2 reduction
`SimplyBranchedDegreeTwoReduction`. -/
theorem corollary_1_3_of_theorem_1_1 (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (thm1_1 : Theorem1_1.{u} p) (hred : SimplyBranchedDegreeTwoReduction.{u} p ℓ hpℓ)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C : SmoothCurve K} (π : CurveCover K C (projectiveLine K))
    (hdeg : π.deg < p) (hinf : π.isEtaleAtGeomPoint (infinityGeomPoint K)) : wildConductorExponent p C ℓ = (w_K p π : ℝ) := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨T, strT, _, t₀, qT, covT, eC, heC_str, heC_cov, T', hT'_sb, hT'_dense⟩ := thm1_1.exists_simplyBranched_family (isHProjective_projectiveLine K) π
  have _ : IsLocallyNoetherian T := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian strT
  let π₀ := coverToProjectiveLine covT t₀
  have hdeg₀_eq : π₀.deg = π.deg := deg_eq_of_isoCover π₀ π eC (Iso.refl _) (by dsimp only [π₀, coverToProjectiveLine]; rw [Iso.refl_hom, Category.comp_id]; exact heC_cov)
  have hinf₀ : π₀.isEtaleAtGeomPoint (infinityGeomPoint K) := by
    obtain ⟨eF, heF⟩ := geomFibreIsoOfIso π₀ π eC (Iso.refl _) (by dsimp only [π₀, coverToProjectiveLine]; rw [Iso.refl_hom, Category.comp_id]; exact heC_cov) (infinityGeomPoint K)
    exact ((CurveCover.fibre_properties_of_isoOver π₀ π _ _ eF heF).2.1).mpr hinf
  obtain ⟨data⟩ := exists_branchPolyData strT covT t₀ ((unramifiedAtInfinityOpen_iff_isEtaleAtInfinity strT covT t₀).mpr hinf₀)
  have hU_nhds : ∀ᶠ t in @nhds _ (@SimplyBranched.Padic.padicTopology K _ _ T strT) t₀, t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ data.U :=
    @IsOpen.mem_nhds _ (@SimplyBranched.Padic.padicTopology K _ _ T strT) _ _ (isOpen_padic_zariskiOpen strT data.U) data.ht₀
  have hw_loc := w_K_locally_constant_in_family p covT strT t₀ data.F data.F_ne_zero
    (hU_nhds.mono fun t ht => (data.F_natDegree_eq t ht).le) (fun i _ => data.continuousAt_coeff i)
    (fun α _ => by
      let _ : Fintype ((coverToProjectiveLine covT t₀).fibrePts (geomPointOfKBarPoint (kBarPointOfAffineCoord K α))) := Fintype.ofFinite _
      rw [branchPoly_aroots_count_eq data t₀ data.ht₀ α]; exact deg_ramification_sub_one_lt (coverToProjectiveLine covT t₀) _)
    (hdeg₀_eq ▸ hdeg)
    (hU_nhds.mono fun t ht => (w_K_eq_of_iso p (covT.fibre t.1) (coverToProjectiveLine covT t) (Iso.refl _)
      (baseChangeFibreIso (projectiveLine K) t) (baseChangeFibreIso_hom_over _ t) (by simp [coverToProjectiveLine])).trans
      (w_K_eq_w_K_poly_of_coverToProjectiveLine p data t ht))
  obtain ⟨W, hW_sub, hW_open, ht₀W⟩ := (@mem_nhds_iff _ (@SimplyBranched.Padic.padicTopology K _ _ T strT) _ _).mp (hU_nhds.and (hw_loc.and (Kisin.kisin_local_constancy p ℓ hpℓ qT t₀)))
  obtain ⟨t, htW, htT'⟩ := hT'_dense W hW_open ht₀W
  obtain ⟨htU, hwt, hkisin_t⟩ := hW_sub htW
  let π_t := coverToProjectiveLine covT t
  have hsb_t : π_t.IsSimplyBranched := CurveCover.isSimplyBranched_of_isoCover (covT.fibre t.1) π_t (Iso.refl _) (baseChangeFibreIso (projectiveLine K) t) (by simp [π_t, coverToProjectiveLine]) (hT'_sb t htT')
  have hinf_t : π_t.isEtaleAtGeomPoint (infinityGeomPoint K) := (unramifiedAtInfinityOpen_iff_isEtaleAtInfinity strT covT t).mp (data.hUinf htU)
  have hdeg_t : π_t.deg = π.deg := (show π_t.deg = π₀.deg from rfl).trans hdeg₀_eq
  have hsw_t : wildConductorExponent p (qT.fibre t.1) ℓ = (w_K p π_t : ℝ) := by
    have hsp := hred.reduce π_t hsb_t hinf_t (hdeg_t ▸ hdeg)
    rcases Nat.eq_or_lt_of_le π_t.deg_pos with h1 | hgt1
    · rw [hsp.1 h1.symm, w_K_deg_one p π_t h1.symm]; simp
    · obtain ⟨H, π_H, hdegH, hinfH, hsame, hsw_H⟩ := hsp.2 (Nat.succ_le_of_lt hgt1)
      rw [hsw_H, DDMM.ddmm_theorem_11_3 p ℓ hpℓ π_H hdegH hinfH (by omega), w_K_eq_of_same_branch_locus p π_t π_H hsb_t hdegH hsame]
  have hw₀ : w_K p π = w_K p (covT.fibre t₀.1) := (w_K_eq_of_iso p π₀ π eC (Iso.refl _) (by simp)
      (by dsimp only [π₀, coverToProjectiveLine]; rw [Iso.refl_hom, Category.comp_id]; exact heC_cov)).symm.trans <|
    (w_K_eq_of_iso p (covT.fibre t₀.1) π₀ (Iso.refl _) (baseChangeFibreIso (projectiveLine K) t₀) (baseChangeFibreIso_hom_over _ t₀) (by simp [π₀, coverToProjectiveLine])).symm
  have hwt_t : w_K p π_t = w_K p (covT.fibre t.1) := (w_K_eq_of_iso p (covT.fibre t.1) π_t (Iso.refl _) (baseChangeFibreIso (projectiveLine K) t) (baseChangeFibreIso_hom_over _ t) (by simp [π_t, coverToProjectiveLine])).symm
  calc wildConductorExponent p C ℓ = wildConductorExponent p (qT.fibre t₀.1) ℓ := (wildConductorExponent_eq_of_iso p eC heC_str ℓ).symm
    _ = wildConductorExponent p (qT.fibre t.1) ℓ := hkisin_t.symm
    _ = (w_K p π_t : ℝ) := hsw_t
    _ = (w_K p π : ℝ) := by rw [hwt_t, hwt, ← hw₀]

end Corollary1_3

end SimplyBranched.Conductors
