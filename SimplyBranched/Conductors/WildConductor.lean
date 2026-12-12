/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.WildConductor.LocalIntegers
public import SimplyBranched.Conductors.WildConductor.ElladicCohomology
public import SimplyBranched.Conductors.WildConductor.RamificationFiltration
public import SimplyBranched.Conductors.WildConductor.TameDifferent
public import SimplyBranched.Conductors.WildConductor.BranchOrbitWeight

/-!
# Wild Conductors and Local Constancy of `w_K` (Spencer §1.2 + Lemma 1.11)

Re-export hub for the five submodules of `SimplyBranched.WildConductor`:
1. `LocalIntegers`: ultrametric valuation rings and normed algebraic closures for `K / ℚ_[p]`.
2. `ElladicCohomology`: `H¹_ét(C_{K̄}, ℚ_ℓ)`, pro-étale isomorphism pullbacks, and `elladicH1Rep`.
3. `RamificationFiltration`: lower/upper ramification groups, Swan conductors, and `wildConductorExponent`.
4. `TameDifferent`: tame different exponent and the discriminant tower identity.
5. `BranchOrbitWeight`: `w_K`, `w_K_poly`, Example 1.6 arithmetic, and Spencer [18, Lemma 1.11].
-/
