/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgebraisation
public import SimplyBranched.Deformation.MainTheoremAssembly

/-!
# Main theorems: Spencer Proposition 2.8, Theorem 2.7, Theorem 1.1, and Corollary 1.3

Combines the formal algebraisation construction (`SimplyBranched.Deformation.proposition_2_8`)
with the assembled generic-fibre and arithmetic descent pipeline (`MainTheoremAssembly`) to
export:

Unconditional main theorems (proved in this repository):
- `SimplyBranched.Deformation.proposition2_8` (packaged `Proposition2_8` witness wrapping `proposition_2_8`)
- `SimplyBranched.Deformation.theorem_2_7` (Spencer Theorem 2.7)
- `SimplyBranched.Deformation.theorem_1_1` (`SimplyBranched.Conductors.Theorem1_1`, Spencer Theorem 1.1)

Conditional application:
- `SimplyBranched.Deformation.corollary_1_3` (Spencer §1.2 Corollary 1.3), conditional on the cited
  degree-2 reduction hypothesis `SimplyBranched.Conductors.SimplyBranchedDegreeTwoReduction`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SimplyBranched.CurveCover

universe u

namespace SimplyBranched.Deformation

/-- Packaged `Proposition2_8` witness wrapping `proposition_2_8` (formal algebraisation over
`k[[t]]`). -/
theorem proposition2_8 : Proposition2_8.{u} where
  algebraise := @proposition_2_8.{u}

/-- **Spencer Theorem 2.7** (proved unconditionally via `proposition2_8`). -/
theorem theorem_2_7 {K : Type u}
    [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    {C D : SmoothCurve K} (hprojD : Stacks.HProjective.IsHProjective D.str)
    (π : CurveCover K C D) :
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
          ∃ t ∈ W, t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ T') :=
  theorem_2_7_of_proposition_2_8 hprojD π proposition2_8

/-- Unconditional witness of **Theorem 1.1** (`SimplyBranched.Conductors.Theorem1_1`). -/
theorem theorem_1_1 (p : ℕ) [Fact p.Prime] : SimplyBranched.Conductors.Theorem1_1.{u} p :=
  theorem1_1_of_proposition_2_8 p proposition2_8

/-- **Spencer §1.2 Corollary 1.3** (conditional on the cited degree-2 reduction hypothesis
`SimplyBranchedDegreeTwoReduction`): for a smooth proper curve `C` over a finite extension `K`
of `ℚ_[p]` with a degree `π.deg < p` finite flat cover `π : CurveCover K C (projectiveLine K)`
étale at `infinityGeomPoint K`, `wildConductorExponent p C ℓ = (w_K p π : ℝ)`. -/
theorem corollary_1_3 (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (hred : SimplyBranched.Conductors.SimplyBranchedDegreeTwoReduction.{u} p ℓ hpℓ)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C : SmoothCurve K}
    (π : CurveCover K C (SimplyBranched.projectiveLine K))
    (hdeg : π.deg < p)
    (hinf : π.isEtaleAtGeomPoint (SimplyBranched.Conductors.infinityGeomPoint K)) :
    SimplyBranched.WildConductor.wildConductorExponent p C ℓ =
      (SimplyBranched.WildConductor.w_K p π : ℝ) :=
  corollary_1_3_of_proposition_2_8 p ℓ hpℓ proposition2_8 hred
    π hdeg hinf

end SimplyBranched.Deformation
