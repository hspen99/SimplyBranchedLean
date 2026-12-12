/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.PadicTopology
public import SimplyBranched.FixedSource
public import SimplyBranched.Deformation.MainTheorem
public import SimplyBranched.Conductors.WildConductor
public import SimplyBranched.Conductors.ElladicInvariance
public import SimplyBranched.Conductors.DDMM.MainTheorem
public import SimplyBranched.Conductors.Kisin.MainTheorem
public import SimplyBranched.Conductors.MainApplication

/-!
# Main Results of "Simply Branched Covers of Curves and Wild Conductor Exponents"

Aggregates and re-exports the main theorems formalised in this repository (Harry Spencer,
arXiv:2607.24454), preserving strict isolation of the single external assumption
`SimplyBranched.Conductors.SimplyBranchedDegreeTwoReduction` used only in `corollary_1_3`:

1. `SimplyBranched.Deformation.theorem_1_1` (unconditional):
   Existence of a locally finite-type deformation family of any finite flat cover `π : C → D`
   over a finite extension `K / ℚ_p` (`D` projective) with simply branched fibres `p`-adically
   dense near the base point.
2. `SimplyBranched.proposition_1_2` (unconditional):
   `p`-adic density of simply branched pencils in `Gr(2, W)(K)` for a non-degenerate curve
   embedding `C ↪ ℙ^r_K` over a finite extension `K / ℚ_p`.
3. `SimplyBranched.Deformation.corollary_1_3` (conditional on `SimplyBranchedDegreeTwoReduction`):
   Wild conductor formula `sw_K(H¹_ét(C_{K̄}, ℚ_ℓ)) = w_K(π)` for degree `d < p` covers
   `π : C → ℙ¹_K` étale at `∞` (`p ≠ ℓ`).
4. `SimplyBranched.Deformation.theorem_2_7` (unconditional):
   Existence of a smooth, geometrically integral deformation family over any complete
   characteristic-0 nontrivially normed field `K` with simply branched fibres analytically dense
   near `t₀ ∈ T(K)`.
5. `SimplyBranched.Deformation.proposition_2_8` (unconditional):
   Formal algebraisation of compatible systems of deformations of curve covers over `k[[t]]`.
6. `SimplyBranched.isOpen_simplyBranched` (unconditional):
   Lemma 2.11 — Zariski openness of the simply branched locus in a relative family of covers
   over a locally Noetherian base in characteristic `0`.
7. `SimplyBranched.lemma_3_1` (unconditional):
   Zariski openness and non-emptiness (with a `k̄`-point) of the simply branched pencil locus
   `Ω_C ⊆ Gr(r - 2, ℙ^r_k)` in characteristic `0`.
8. `SimplyBranched.proposition_3_2` (unconditional):
   Analytic density of the dual simply branched locus `Ω' ⊆ Gr(2, W)(K)` over any
   characteristic-0 nontrivially normed field `K`.
9. `SimplyBranched.Conductors.DDMM.ddmm_theorem_11_3` (unconditional):
   Dokchitser–Doris–Muselli–Morgan Theorem 11.3 for degree-2 covers `π_H : H → ℙ¹_K` étale
   at `∞` (`p > 2`, `p ≠ ℓ`).
10. `SimplyBranched.Conductors.Kisin.kisin_local_constancy` (unconditional):
    Kisin's `p`-adic local constancy of wild conductor exponents in smooth proper curve families.
-/
