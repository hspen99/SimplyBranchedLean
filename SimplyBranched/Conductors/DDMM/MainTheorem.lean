/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HyperellipticInfinity
public import SimplyBranched.Conductors.DDMM.HyperellipticBranchWeight
public import SimplyBranched.Conductors.DDMM.HyperellipticGenusZero
public import SimplyBranched.Conductors.DDMM.EllAdicTorsionBridge
public import SimplyBranched.Conductors.DDMM.ConductorDiscriminant
public import SimplyBranched.Conductors.DDMM.SwanTrace
public import SimplyBranched.Conductors.DDMM.HerbrandSurjectivity
public import SimplyBranched.Conductors.DDMM.SemistableHyperellipticModel
public import SimplyBranched.Conductors.DDMM.MonodromyTraceDecomposition
public import SimplyBranched.Conductors.DDMM.ComponentTrace

/-!
# Dokchitser–Doris–Muselli–Morgan Theorem 11.3 (`ddmm_theorem_11_3`)

Assembles all upstream DDMM tracks into the unconditional proof of Dokchitser–Doris Theorem 11.3
for degree-2 covers `π_H : H → ℙ¹_K` étale at `∞` over a `p`-adic local field `K` (`p > 2`, `p ≠ ℓ`):
```
wildConductorExponent p H ℓ = (w_K p π_H : ℝ)
```

## Proof Architecture
1. Extract a monic separable even-degree affine hyperelliptic chart `y² = c · f(x)` over `𝔸¹_K`
   (`exists_hyperelliptic_chart_A1`) with `w_K p π_H = w_K_poly p K f`
   (`w_K_eq_w_K_poly_of_hyperelliptic`).
2. **Genus-0 case (`f.natDegree = 2`, `ddmm_deg_two_case`)**: `H_{K̄} ≅ ℙ¹_{K̄}`
   (`geomBaseChange_iso_P1_of_deg_two`), so `H¹(H_{K̄}, ℚ_ℓ) = 0` via `elladicH1_torsion_bridge`
   and `etaleH1_projectiveLine_vanishing`, giving `sw_K = 0`; on the branch side, the `p`-group
   `G₁(L/K)` (`p > 2`) acts trivially on the 2 roots of `f`, so `w_K_poly p K f = 0` via
   `w_K_poly_eq_swanConductor_permRep`.
3. **Hyperelliptic case (`4 ≤ f.natDegree`, `ddmm_deg_ge_four_case`)**:
   - Construct the cluster-tree semistable model `(L, M, D)` (`exists_semistable_model_cluster_tree`).
   - Combine `semistable_specialization_and_PL_trace`, `smooth_hyperelliptic_etaleH1_rank_and_trace`, and
     `cluster_tree_model_rank_and_trace` at every torsion level `ℤ/ℓⁿ` and pass to `ℚ_ℓ` via
     `elladicH1_torsion_bridge` to prove `dim H¹(H_{K̄}, ℚ_ℓ) = deg f - 2`, `P_L`-triviality, and
     `dim H¹ - Tr(σ | H¹) = deg f - Tr(σ|_L | permRep)` for all `σ ∈ P_K`.
   - Conclude via `swanConductor_eq_swanConductorFinite_of_wild_trace_eq` and
     `w_K_poly_eq_swanConductor_permRep`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u

/-! ## Section 1: Auxiliary Lemmas -/

private lemma wildConductorExponent_eq_zero_of_finrank_zero (p ℓ : ℕ)
    [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {H : SmoothCurve K} [Module.Finite ℚ_[ℓ] (elladicH1 H ℓ)]
    (hrank0 : Module.finrank ℚ_[ℓ] (elladicH1 H ℓ) = 0) :
    wildConductorExponent p H ℓ = 0 := by
  have _ : Subsingleton (elladicH1 H ℓ) := Module.finrank_zero_iff.mp hrank0
  rw [wildConductorExponent, swanConductor]
  have hset : { s : ℝ | ∃ (n : ℕ) (q : Fin (n + 1) → ℚ),
      q 0 = 0 ∧ StrictMono q ∧
      s = ∑ k : Fin n, ((q k.succ - q k.castSucc : ℚ) : ℝ) *
        (Module.finrank ℚ_[ℓ]
          (elladicH1 H ℓ ⧸ fixedBySubgroup (elladicH1Rep H ℓ)
            (absUpperRamificationGroup p K (q k.succ : ℝ))) : ℝ) } = {0} := by
    ext s; constructor
    · rintro ⟨n, q, _, _, rfl⟩
      simp only [Set.mem_singleton_iff]
      refine Finset.sum_eq_zero fun k _ => ?_
      have _ : Subsingleton (elladicH1 H ℓ ⧸ fixedBySubgroup (elladicH1Rep H ℓ)
          (absUpperRamificationGroup p K (q k.succ : ℝ))) :=
        Function.Surjective.subsingleton (Submodule.mkQ_surjective _)
      rw [Module.finrank_zero_of_subsingleton]
      simp
    · intro hs
      rw [Set.mem_singleton_iff.mp hs]
      exact ⟨0, fun _ => 0, rfl, fun a b hab => absurd hab (by have := a.isLt; have := b.isLt; omega), by simp⟩
  rw [hset, csSup_singleton]

private lemma trace_permRep_polyRootSetIn (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (L : IntermediateField K (NormedAlgCl K)) (f : K[X]) (τ : L ≃ₐ[K] L) :
    LinearMap.trace ℚ_[ℓ] (polyRootSetIn L f → ℚ_[ℓ])
      (permRep (G := L ≃ₐ[K] L) (α := polyRootSetIn L f) ℚ_[ℓ] τ) =
    (Nat.card { r : polyRootSetIn L f // τ r.1 = r.1 } : ℚ_[ℓ]) := by
  classical
  let b := Pi.basisFun ℚ_[ℓ] (polyRootSetIn L f)
  rw [LinearMap.trace_eq_matrix_trace ℚ_[ℓ] b]
  dsimp only [Matrix.trace, Matrix.diag]
  have hdiag : ∀ r : polyRootSetIn L f,
      LinearMap.toMatrix b b
        (permRep (G := L ≃ₐ[K] L) (α := polyRootSetIn L f) ℚ_[ℓ] τ) r r =
      if τ r.1 = r.1 then (1 : ℚ_[ℓ]) else 0 := fun r => by
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
    change (Pi.basisFun ℚ_[ℓ] (polyRootSetIn L f) r) (τ⁻¹ • r) =
      if τ r.1 = r.1 then (1 : ℚ_[ℓ]) else 0
    rw [Pi.basisFun_apply]
    by_cases hr : τ r.1 = r.1
    · have hfix : τ⁻¹ • r = r := Subtype.ext <| by
        change τ⁻¹ r.1 = r.1
        exact (congrArg (fun a : L => τ⁻¹ a) hr.symm).trans (τ.symm_apply_apply r.1)
      rw [hfix, Pi.single_eq_same, ite_eq_left hr]
    · have hne : τ⁻¹ • r ≠ r := fun h => hr <| by
        have h1 : τ (τ⁻¹ r.1) = τ r.1 :=
          congrArg (fun x : polyRootSetIn L f => τ x.1) h
        have h2 : τ (τ⁻¹ r.1) = r.1 := τ.apply_symm_apply r.1
        exact h1.symm.trans h2
      rw [Pi.single_eq_of_ne hne, ite_eq_right hr]
  simp_rw [hdiag, Finset.sum_boole]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma card_fixed_roots_inv {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K]
    (L : IntermediateField K (NormedAlgCl K)) (f : K[X]) (τ : L ≃ₐ[K] L) :
    Nat.card { r : polyRootSetIn L f // τ⁻¹ r.1 = r.1 } =
    Nat.card { r : polyRootSetIn L f // τ r.1 = r.1 } :=
  Nat.card_congr
    { toFun := fun r => ⟨r.1, by
        have h1 : τ (τ⁻¹ r.1) = τ r.1 := congrArg τ r.2
        exact h1.symm.trans (τ.apply_symm_apply r.1)⟩
      invFun := fun r => ⟨r.1, by
        have h1 : τ⁻¹ (τ r.1) = τ⁻¹ r.1 := congrArg (fun a : L => τ⁻¹ a) r.2
        exact h1.symm.trans (τ.symm_apply_apply r.1)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

private lemma pGroup_action_trivial_of_card_eq_two {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {G α : Type*} [Group G] [Fintype α] [MulAction G α]
    (hcard : Fintype.card α = 2) (H : Subgroup G) (hpG : IsPGroup p H) :
    ∀ g ∈ H, ∀ x : α, g • x = x := by
  classical
  intro σ hσ r
  by_contra hne
  have hpair : ∀ x : α, x = r ∨ x = σ • r := by
    intro x
    by_contra hx
    push Not at hx
    have h1 : σ • r ∉ ({x} : Finset α) := by simp [hx.2.symm]
    have h2 : r ∉ ({σ • r, x} : Finset α) := by simp [Ne.symm hne, hx.1.symm]
    have hcard3 : ({r, σ • r, x} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_singleton]
    have hle : ({r, σ • r, x} : Finset α).card ≤ Fintype.card α := Finset.card_le_univ _
    omega
  have hsq : σ • (σ • r) = r := by
    rcases hpair (σ • (σ • r)) with h | h
    · exact h
    · have hcancel : σ • r = r := by
        have := congrArg (σ⁻¹ • ·) h
        simpa [inv_smul_smul] using this
      exact absurd hcancel hne
  have hpow_odd : ∀ k : ℕ, (σ ^ (2 * k + 1)) • r = σ • r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega,
        pow_add, mul_smul, ih, pow_two, mul_smul, hsq]
  obtain ⟨m, hm⟩ := hpG ⟨σ, hσ⟩
  have hσ_pow : σ ^ (p ^ m) = 1 := congrArg (Subtype.val : H → G) hm
  obtain ⟨k, hk⟩ := ((Fact.out : Nat.Prime p).odd_of_ne_two (by omega)).pow (n := m)
  have h1 : (σ ^ (p ^ m)) • r = r := by rw [hσ_pow, one_smul]
  rw [hk, hpow_odd k] at h1
  exact hne h1

private lemma sum_subtype_eq_sum_dite {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] (f : ∀ i, p i → M) :
    (∑ i : { i : ι // p i }, f i.1 i.2) = ∑ i : ι, if h : p i then f i h else 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype p (fun i => if h : p i then f i h else 0)]
  have h0 : ∑ i : { i : ι // ¬ p i }, (if h : p i.1 then f i.1 h else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => dite_eq_right i.2
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun i _ => (dite_eq_left i.2).symm

/-! ## Section 2: Genus-0 Case (`f.natDegree = 2`) -/

private lemma ddmm_deg_two_case (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hp : 2 < p)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [CharZero K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (hdeg : π_H.deg = 2) (hinf : π_H.isEtaleAtGeomPoint (infinityGeomPoint K))
    (c : K) (f : K[X]) (hmodel : IsHyperellipticAffineModel π_H c f)
    (hdeg2 : f.natDegree = 2) :
    wildConductorExponent p H ℓ = (w_K p π_H : ℝ) := by
  have ⟨_, hf_monic, hf_sep, _, _⟩ := hmodel
  have hw_eq : w_K p π_H = w_K_poly p K f :=
    w_K_eq_w_K_poly_of_hyperelliptic p π_H hdeg hinf c f hmodel
  obtain ⟨hfin_H, hrank_comp, _, _⟩ := elladicH1_torsion_bridge p ℓ H
  have _ : Module.Finite ℚ_[ℓ] (elladicH1 H ℓ) := hfin_H
  obtain ⟨e_P1⟩ := geomBaseChange_iso_P1_of_deg_two π_H c f hmodel hdeg2
  have _ : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K (AlgebraicClosure K))
  have hℓ_ne0 : (ℓ : AlgebraicClosure K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime ℓ).ne_zero
  have hrank0 : Module.finrank ℚ_[ℓ] (elladicH1 H ℓ) = 0 := by
    refine hrank_comp 0 fun n hn => ?_
    have h7 := etaleH1_projectiveLine_vanishing ℓ (AlgebraicClosure K) hℓ_ne0 n hn
      (geomBaseChange H) ⟨e_P1⟩
    exact ⟨h7.1, h7.2.1⟩
  have hwild0 : wildConductorExponent p H ℓ = 0 :=
    wildConductorExponent_eq_zero_of_finrank_zero p ℓ hrank0
  let L : IntermediateField K (NormedAlgCl K) := rootSplittingField f
  have hsf_L : Polynomial.IsSplittingField K L f :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have _ : FiniteDimensional K L := Polynomial.IsSplittingField.finiteDimensional L f
  have _ : Normal K L := Normal.of_isSplittingField f
  have _ : Algebra.IsSeparable K L := inferInstance
  have _ : IsGalois K L := ⟨⟩
  have hsplits_L : (f.map (algebraMap K L)).Splits := hsf_L.splits'
  have hw_fin : (w_K_poly p K f : ℚ) =
      swanConductorFinite p K L (permRep (G := L ≃ₐ[K] L) (α := polyRootSetIn L f) ℚ_[ℓ]) :=
    w_K_poly_eq_swanConductor_permRep p ℓ hf_monic hf_sep L hsplits_L
  have hcard_roots : (polyRootSetIn L f).card = 2 :=
    (polyRootSetIn_card L hf_sep hsplits_L).trans hdeg2
  have hpG : IsPGroup p (wildInertiaSubgroup p K L) :=
    lowerRamificationGroup_one_isPGroup p K L
  have htriv_wild : ∀ σ ∈ wildInertiaSubgroup p K L, ∀ r : polyRootSetIn L f, σ • r = r :=
    pGroup_action_trivial_of_card_eq_two hp (by rw [Fintype.card_coe, hcard_roots])
      (wildInertiaSubgroup p K L) hpG
  have hsw0 : swanConductorFinite p K L
      (permRep (G := L ≃ₐ[K] L) (α := polyRootSetIn L f) ℚ_[ℓ]) = 0 := by
    dsimp only [swanConductorFinite]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hle : @lowerRamificationGroup K L _ _ (FiniteDimensional.complete ℚ_[p] K) _ _ _
        (Algebra.IsAlgebraic.of_finite K L) i ≤ wildInertiaSubgroup p K L :=
      @lowerRamificationGroup_antitone K L _ _ (FiniteDimensional.complete ℚ_[p] K) _ _ _
        (Algebra.IsAlgebraic.of_finite K L) 1 i hi1
    have htop : fixedBySubgroup (permRep (G := L ≃ₐ[K] L) (α := polyRootSetIn L f) ℚ_[ℓ])
        (@lowerRamificationGroup K L _ _ (FiniteDimensional.complete ℚ_[p] K) _ _ _
          (Algebra.IsAlgebraic.of_finite K L) i) = ⊤ := by
      rw [eq_top_iff]
      intro v _ σ hσ
      ext r
      exact congrArg v (htriv_wild σ⁻¹ (Subgroup.inv_mem _ (hle hσ)) r)
    rw [htop, finrank_quotient_top_eq_zero]
    simp
  have hw_poly0 : w_K_poly p K f = 0 := Int.cast_eq_zero.mp (hw_fin.trans hsw0)
  rw [hwild0, hw_eq, hw_poly0]
  simp

/-! ## Section 3: Hyperelliptic Case (`4 ≤ f.natDegree`) -/

private lemma wild_trace_sum_reduction (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hp : 2 < p)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (H : SmoothCurve K) (c : K) (f : K[X])
    [CharP (residueAlgCl L) p] (hℓ_ne0_res : (ℓ : residueAlgCl L) ≠ 0)
    (M : SemistableModel p L H) (D : ClusterTreeModelData p L H c f M)
    (n : ℕ) (hn : 1 ≤ n) (σ_wild : wildInertiaSubgroup p K L) :
    let σ_I : inertiaSubgroup p K L := wildToInertia σ_wild
    ∑ v : { v : M.graph.V // M.graph.actionV.smul σ_I v = v },
      LinearMap.trace (ZMod (ℓ ^ n)) (etaleH1 (M.graph.C v.1).toScheme (ZMod (ℓ ^ n)))
        (etaleH1AutOfIso (M.graph.C v.1).toScheme (ZMod (ℓ ^ n)) (M.graph.compAut σ_I v.1 v.2)) =
    ∑ s : { s : NonUberEvenCluster L f //
        M.graph.actionV.smul σ_I (D.vertexEquiv.symm (Sum.inl s)) =
          D.vertexEquiv.symm (Sum.inl s) },
      (((Nat.card { α : residueAlgCl L //
          α ∈ (D.f_v s.1).aroots (residueAlgCl L) ∧
          Polynomial.eval α ((D.ψ_A1 σ_wild s.1 s.2) Polynomial.X) = α } : ℤ) +
        ((D.f_v s.1).natDegree % 2 : ℤ) - 2 : ℤ) : ZMod (ℓ ^ n)) := by
  intro σ_I
  let tr_v : M.graph.V → ZMod (ℓ ^ n) := fun v =>
    if hv : M.graph.actionV.smul σ_I v = v then
      LinearMap.trace (ZMod (ℓ ^ n)) (etaleH1 (M.graph.C v).toScheme (ZMod (ℓ ^ n)))
        (etaleH1AutOfIso (M.graph.C v).toScheme (ZMod (ℓ ^ n)) (M.graph.compAut σ_I v hv))
    else 0
  have hlhs_eq :
      ∑ v : { v : M.graph.V // M.graph.actionV.smul σ_I v = v },
        LinearMap.trace (ZMod (ℓ ^ n)) (etaleH1 (M.graph.C v.1).toScheme (ZMod (ℓ ^ n)))
          (etaleH1AutOfIso (M.graph.C v.1).toScheme (ZMod (ℓ ^ n))
            (M.graph.compAut σ_I v.1 v.2)) =
      ∑ v : M.graph.V, tr_v v :=
    sum_subtype_eq_sum_dite (fun v : M.graph.V => M.graph.actionV.smul σ_I v = v)
      (fun v hv => LinearMap.trace (ZMod (ℓ ^ n)) (etaleH1 (M.graph.C v).toScheme (ZMod (ℓ ^ n)))
        (etaleH1AutOfIso (M.graph.C v).toScheme (ZMod (ℓ ^ n)) (M.graph.compAut σ_I v hv)))
  have hrhs_eq :
      ∑ s : { s : NonUberEvenCluster L f //
          M.graph.actionV.smul σ_I (D.vertexEquiv.symm (Sum.inl s)) =
            D.vertexEquiv.symm (Sum.inl s) },
        (((Nat.card { α : residueAlgCl L //
            α ∈ (D.f_v s.1).aroots (residueAlgCl L) ∧
            Polynomial.eval α ((D.ψ_A1 σ_wild s.1 s.2) Polynomial.X) = α } : ℤ) +
          ((D.f_v s.1).natDegree % 2 : ℤ) - 2 : ℤ) : ZMod (ℓ ^ n)) =
      ∑ s : NonUberEvenCluster L f, tr_v (D.vertexEquiv.symm (Sum.inl s)) := by
    have hstep1 :
        ∑ s : { s : NonUberEvenCluster L f //
            M.graph.actionV.smul σ_I (D.vertexEquiv.symm (Sum.inl s)) =
              D.vertexEquiv.symm (Sum.inl s) },
          (((Nat.card { α : residueAlgCl L //
              α ∈ (D.f_v s.1).aroots (residueAlgCl L) ∧
              Polynomial.eval α ((D.ψ_A1 σ_wild s.1 s.2) Polynomial.X) = α } : ℤ) +
            ((D.f_v s.1).natDegree % 2 : ℤ) - 2 : ℤ) : ZMod (ℓ ^ n)) =
        ∑ s : { s : NonUberEvenCluster L f //
            M.graph.actionV.smul σ_I (D.vertexEquiv.symm (Sum.inl s)) =
              D.vertexEquiv.symm (Sum.inl s) },
          tr_v (D.vertexEquiv.symm (Sum.inl s.1)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have h7_2 := smooth_hyperelliptic_etaleH1_rank_and_trace p ℓ hp (residueAlgCl L)
        hℓ_ne0_res n hn (M.graph.C (D.vertexEquiv.symm (Sum.inl s.1))) (D.π_v s.1)
        (D.c_v s.1) (D.f_v s.1) (D.model_v s.1)
      have htr7 := h7_2.2.2.2
        (M.graph.compAut σ_I (D.vertexEquiv.symm (Sum.inl s.1)) s.2)
        (D.ψ_v σ_wild s.1 s.2)
        (D.ψ_A1 σ_wild s.1 s.2)
        (M.graph.compAut_over σ_I (D.vertexEquiv.symm (Sum.inl s.1)) s.2)
        (D.ψ_over σ_wild s.1 s.2)
        (D.φ_covers_ψ σ_wild s.1 s.2)
        (D.ψ_restrict_A1 σ_wild s.1 s.2)
        (D.φ_p_power_order σ_wild s.1 s.2)
      dsimp only [tr_v]; rw [dite_eq_left s.2]; exact htr7.symm
    exact hstep1.trans
      ((sum_subtype_eq_sum_dite
        (fun s : NonUberEvenCluster L f =>
          M.graph.actionV.smul σ_I (D.vertexEquiv.symm (Sum.inl s)) =
            D.vertexEquiv.symm (Sum.inl s))
        (fun s _ => tr_v (D.vertexEquiv.symm (Sum.inl s)))).trans
        (Finset.sum_congr rfl fun s _ => by dsimp only [tr_v]; split_ifs <;> rfl))
  rw [hlhs_eq, hrhs_eq]
  rw [Fintype.sum_equiv D.vertexEquiv tr_v (fun x => tr_v (D.vertexEquiv.symm x))
    (fun v => congrArg tr_v (D.vertexEquiv.symm_apply_apply v).symm)]
  rw [Fintype.sum_sum_type]
  have hzero_ub : ∑ p_ub : UberEvenCluster L f × Bool,
      tr_v (D.vertexEquiv.symm (Sum.inr p_ub)) = 0 := by
    refine Finset.sum_eq_zero fun p_ub _ => ?_
    dsimp only [tr_v]
    by_cases hv : M.graph.actionV.smul σ_I (D.vertexEquiv.symm (Sum.inr p_ub)) =
        D.vertexEquiv.symm (Sum.inr p_ub)
    · rw [dite_eq_left hv]
      obtain ⟨e_P1⟩ := D.uberEven_P1 (D.vertexEquiv.symm (Sum.inr p_ub)) p_ub.1 p_ub.2
        (D.vertexEquiv.apply_symm_apply _)
      have h7_1 := etaleH1_projectiveLine_vanishing ℓ (residueAlgCl L) hℓ_ne0_res n hn
        (M.graph.C (D.vertexEquiv.symm (Sum.inr p_ub))).toScheme ⟨e_P1⟩
      have _ : Subsingleton
          (etaleH1 (M.graph.C (D.vertexEquiv.symm (Sum.inr p_ub))).toScheme (ZMod (ℓ ^ n))) :=
        h7_1.2.2
      have hmap0 : etaleH1AutOfIso (M.graph.C (D.vertexEquiv.symm (Sum.inr p_ub))).toScheme
          (ZMod (ℓ ^ n)) (M.graph.compAut σ_I (D.vertexEquiv.symm (Sum.inr p_ub)) hv) = 0 :=
        Subsingleton.elim _ _
      rw [hmap0, map_zero]
    · rw [dite_eq_right hv]
  rw [hzero_ub, add_zero]

private lemma ddmm_deg_ge_four_case (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hp : 2 < p) (hpℓ : p ≠ ℓ)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (hdeg : π_H.deg = 2) (hinf : π_H.isEtaleAtGeomPoint (infinityGeomPoint K))
    (c : K) (f : K[X]) (hchart : IsHyperellipticChartA1 π_H c f)
    (hdeg4 : 4 ≤ f.natDegree) :
    wildConductorExponent p H ℓ = (w_K p π_H : ℝ) := by
  have ⟨hmodel, hf_even, _⟩ := hchart
  have ⟨_, hf_monic, hf_sep, _, _⟩ := hmodel
  have hw_eq : w_K p π_H = w_K_poly p K f :=
    w_K_eq_w_K_poly_of_hyperelliptic p π_H hdeg hinf c f hmodel
  obtain ⟨hfin_H, hrank_comp, htr_comp, htriv_comp⟩ := elladicH1_torsion_bridge p ℓ H
  have _ : Module.Finite ℚ_[ℓ] (elladicH1 H ℓ) := hfin_H
  obtain ⟨L, hfinL, hgalL, hsplitsL, M, ⟨D⟩⟩ :=
    exists_semistable_model_cluster_tree p hp π_H c f hchart
  have _ : FiniteDimensional K L := hfinL
  have _ : IsGalois K L := hgalL
  have hCharK_res : CharP (IsLocalRing.ResidueField (normRingOfIntegers K)) p :=
    (localFieldData_of_padicExt p K).2.2.2.2
  have _ : CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p :=
    @normRingOfIntegers_charP_residueField K L _ _ _ _ _ p hCharK_res
  have _ : CharP (residueAlgCl L) p :=
    charP_of_injective_algebraMap
      (algebraMap (IsLocalRing.ResidueField (normRingOfIntegers L)) (residueAlgCl L)).injective p
  have hℓ_ne0_res : (ℓ : residueAlgCl L) ≠ 0 := by
    intro h0
    have hdvd : p ∣ ℓ := (CharP.cast_eq_zero_iff (residueAlgCl L) p ℓ).mp h0
    have hprime : ℓ = p := (Nat.Prime.dvd_iff_eq (Fact.out : Nat.Prime ℓ)
      (Fact.out : Nat.Prime p).ne_one).mp hdvd
    exact hpℓ hprime.symm
  obtain ⟨hcluster_rank, hcluster_tr⟩ :=
    cluster_tree_model_rank_and_trace p L H c f hf_sep hsplitsL hf_even hdeg4 M D
  have hrank_H : Module.finrank ℚ_[ℓ] (elladicH1 H ℓ) = f.natDegree - 2 := by
    refine hrank_comp (f.natDegree - 2) fun n hn => ?_
    obtain ⟨hfree, _, hfin_eq, _, _⟩ :=
      semistable_specialization_and_PL_trace p ℓ hpℓ L H M n hn
    refine ⟨hfree, ?_⟩
    have hsum_v : ∑ v : M.graph.V, (Module.finrank (ZMod (ℓ ^ n))
        (etaleH1 (M.graph.C v).toScheme (ZMod (ℓ ^ n))) : ℤ) =
        ∑ s : NonUberEvenCluster L f,
          (((D.f_v s).natDegree + (D.f_v s).natDegree % 2 - 2 : ℕ) : ℤ) := by
      let g_v : M.graph.V → ℤ := fun v =>
        (Module.finrank (ZMod (ℓ ^ n)) (etaleH1 (M.graph.C v).toScheme (ZMod (ℓ ^ n))) : ℤ)
      change ∑ v : M.graph.V, g_v v = _
      rw [Fintype.sum_equiv D.vertexEquiv g_v (fun x => g_v (D.vertexEquiv.symm x))
        (fun v => congrArg g_v (D.vertexEquiv.symm_apply_apply v).symm)]
      rw [Fintype.sum_sum_type]
      have hzero_uber : ∑ p_ub : UberEvenCluster L f × Bool,
          g_v (D.vertexEquiv.symm (Sum.inr p_ub)) = 0 := by
        refine Finset.sum_eq_zero fun p_ub _ => ?_
        obtain ⟨e_P1⟩ := D.uberEven_P1 (D.vertexEquiv.symm (Sum.inr p_ub)) p_ub.1 p_ub.2
          (D.vertexEquiv.apply_symm_apply _)
        have h7_1 := etaleH1_projectiveLine_vanishing ℓ (residueAlgCl L) hℓ_ne0_res n hn
          (M.graph.C (D.vertexEquiv.symm (Sum.inr p_ub))).toScheme ⟨e_P1⟩
        dsimp only [g_v]; rw [h7_1.2.1]; rfl
      rw [hzero_uber, add_zero]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h7_2 := smooth_hyperelliptic_etaleH1_rank_and_trace p ℓ hp (residueAlgCl L)
        hℓ_ne0_res n hn (M.graph.C (D.vertexEquiv.symm (Sum.inl s))) (D.π_v s)
        (D.c_v s) (D.f_v s) (D.model_v s)
      dsimp only [g_v]; rw [h7_2.2.2.1]
    rw [hsum_v, hcluster_rank] at hfin_eq
    exact Nat.cast_inj.mp hfin_eq
  have hPL_triv : ∀ τ ∈ absWildInertia p K,
      absGalRestrictNormed L τ = 1 → elladicH1Rep H ℓ τ = 1 := fun τ hτ hres1 =>
    htriv_comp τ fun n hn =>
      (semistable_specialization_and_PL_trace p ℓ hpℓ L H M n hn).2.2.2.1 τ hτ hres1
  have hwild_mem : ∀ σ₀ ∈ absWildInertia p K,
      absGalRestrictNormed L σ₀ ∈ wildInertiaSubgroup p K L := fun σ₀ hσ₀ =>
    (absUpperRamificationGroup_restrict_eq p L).2.2 ▸ Subgroup.mem_map_of_mem _ hσ₀
  have hrank_perm : Module.finrank ℚ_[ℓ] (polyRootSetIn L f → ℚ_[ℓ]) = f.natDegree := by
    rw [Module.finrank_fintype_fun_eq_card ℚ_[ℓ], Fintype.card_coe, polyRootSetIn_card L hf_sep hsplitsL]
  have htr_match : ∀ σ₀ ∈ absWildInertia p K,
      (Module.finrank ℚ_[ℓ] (elladicH1 H ℓ) : ℚ_[ℓ]) -
        LinearMap.trace ℚ_[ℓ] (elladicH1 H ℓ) (elladicH1Rep H ℓ σ₀) =
      (Module.finrank ℚ_[ℓ] (polyRootSetIn L f → ℚ_[ℓ]) : ℚ_[ℓ]) -
        LinearMap.trace ℚ_[ℓ] (polyRootSetIn L f → ℚ_[ℓ])
          (permRep (G := L ≃ₐ[K] L) (α := polyRootSetIn L f) ℚ_[ℓ]
            (absGalRestrictNormed L σ₀)) := by
    intro σ₀ hσ₀
    have hσ₀_wild : absGalRestrictNormed L σ₀ ∈ wildInertiaSubgroup p K L := hwild_mem σ₀ hσ₀
    let σ_wild : wildInertiaSubgroup p K L :=
      ⟨(absGalRestrictNormed L σ₀)⁻¹, Subgroup.inv_mem _ hσ₀_wild⟩
    have hcard_inv : Nat.card { r : polyRootSetIn L f // σ_wild.1 r.1 = r.1 } =
        Nat.card { r : polyRootSetIn L f // (absGalRestrictNormed L σ₀) r.1 = r.1 } :=
      card_fixed_roots_inv L f (absGalRestrictNormed L σ₀)
    have htr_H : LinearMap.trace ℚ_[ℓ] (elladicH1 H ℓ) (elladicH1Rep H ℓ σ₀) =
        ((Nat.card { r : polyRootSetIn L f // (absGalRestrictNormed L σ₀) r.1 = r.1 } : ℤ) - 2 :
          ℚ_[ℓ]) := by
      refine (htr_comp σ₀
        ((Nat.card { r : polyRootSetIn L f // (absGalRestrictNormed L σ₀) r.1 = r.1 } : ℤ) - 2)
        fun n hn => ?_).trans (by push_cast; rfl)
      have h6 := (semistable_specialization_and_PL_trace p ℓ hpℓ L H M n hn).2.2.2.2
        σ₀ hσ₀ hσ₀_wild
      have hsum_tr := wild_trace_sum_reduction p ℓ hp L H c f hℓ_ne0_res M D n hn σ_wild
      dsimp only at h6 hsum_tr
      rw [h6, hsum_tr]
      have hcast := congrArg (Int.cast (R := ZMod (ℓ ^ n))) (hcluster_tr σ_wild)
      rw [Int.cast_add, Int.cast_sum] at hcast
      push_cast at hcast ⊢
      rw [← hcard_inv]
      exact hcast
    have htr_perm := trace_permRep_polyRootSetIn ℓ L f (absGalRestrictNormed L σ₀)
    rw [hrank_H, hrank_perm, htr_H, htr_perm]
    have hsub_cast : ((f.natDegree - 2 : ℕ) : ℚ_[ℓ]) = (f.natDegree : ℚ_[ℓ]) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ f.natDegree), Nat.cast_ofNat]
    rw [hsub_cast]
    push_cast
    ring
  have hsw_eq_L : wildConductorExponent p H ℓ =
      (swanConductorFinite p K L (permRep (G := L ≃ₐ[K] L) (α := polyRootSetIn L f) ℚ_[ℓ]) : ℝ) :=
    swanConductor_eq_swanConductorFinite_of_wild_trace_eq p ℓ L
      (elladicH1Rep H ℓ) (permRep (G := L ≃ₐ[K] L) (α := polyRootSetIn L f) ℚ_[ℓ])
      hPL_triv htr_match
  have hw_perm : (w_K_poly p K f : ℚ) =
      swanConductorFinite p K L (permRep (G := L ≃ₐ[K] L) (α := polyRootSetIn L f) ℚ_[ℓ]) :=
    w_K_poly_eq_swanConductor_permRep p ℓ hf_monic hf_sep L hsplitsL
  rw [hsw_eq_L, ← hw_perm, ← hw_eq]
  exact Rat.cast_intCast (w_K p π_H)

/-! ## Section 4: Main Theorem (DDMM Theorem 11.3) -/

/-- **Dokchitser–Doris–Muselli–Morgan Theorem 11.3**: for a degree-2 cover `π_H : H → ℙ¹_K`
étale at `∞` over a `p`-adic local field `K` (`p > 2`, `p ≠ ℓ`), the wild conductor exponent
of `H¹_ét(H_{K̄}, ℚ_ℓ)` equals the branch-orbit weight `w_K(π_H)`. -/
theorem ddmm_theorem_11_3 (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (hdeg : π_H.deg = 2)
    (hinf : π_H.isEtaleAtGeomPoint (infinityGeomPoint K))
    (hp : 2 < p) :
    wildConductorExponent p H ℓ = (w_K p π_H : ℝ) := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨c, f, hchart⟩ := exists_hyperelliptic_chart_A1 π_H hdeg hinf
  have ⟨hmodel, hf_even, hf_deg2⟩ := hchart
  have hdeg_cases : f.natDegree = 2 ∨ 4 ≤ f.natDegree := by
    obtain ⟨m, hm⟩ := hf_even
    omega
  rcases hdeg_cases with hdeg2_eq | hdeg4
  · exact ddmm_deg_two_case p ℓ hp π_H hdeg hinf c f hmodel hdeg2_eq
  · exact ddmm_deg_ge_four_case p ℓ hp hpℓ π_H hdeg hinf c f hchart hdeg4

end SimplyBranched.Conductors.DDMM
