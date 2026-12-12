/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ChallengeDefs

/-!
# Main Theorem Statements

Standalone statements of the main theorems from Harry Spencer (*Simply Branched Covers of Curves
and Wild Conductor Exponents*, arXiv:2607.24454), stated without importing `SimplyBranched`.
-/

@[expose] public noncomputable section

universe u

namespace SimplyBranchedChallenge

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
open scoped TensorProduct IntermediateField NNReal Polynomial Topology nonZeroDivisors

/-! ## Section 6: Main Theorem Statements -/

/-- **Theorem 1.1** (Spencer, arXiv:2607.24454, Theorem 1.1): every finite flat cover `π : C ⟶ D`
of smooth proper curves over a finite extension `K / ℚ_[p]` (with `D` projective) deforms in a
family over a locally finite-type `K`-scheme `T` with simply branched fibres `p`-adically dense
near the base point `t₀ ∈ T(K)`. -/
theorem theorem_1_1 (p : ℕ) [Fact p.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C D : SmoothCurve K} (hprojD : Stacks.HProjective.IsHProjective D.str)
    (π : CurveCover K C D) :
    ∃ (T : Scheme.{u}) (strT : T ⟶ Spec (.of K)) (_instLFT : LocallyOfFiniteType strT)
      (t₀ : KPointOver strT) (qT : RelativeSmoothCurve T)
      (covT : RelativeCurveCover T qT (D.toRelativeSmoothCurve.baseChange strT))
      (eC : (qT.fibre t₀.1).toScheme ≅ C.toScheme),
      eC.hom ≫ C.str = (qT.fibre t₀.1).str ∧
      (covT.fibre t₀.1).toHom ≫
        (pullback.snd t₀.1 (D.toRelativeSmoothCurve.baseChange strT).str ≫
          pullback.snd strT D.str) = eC.hom ≫ π.toHom ∧
      ∃ T' : T.Opens,
        (∀ t : KPointOver strT,
          t.1 (specFieldPoint K) ∈ T' → (covT.fibre t.1).IsSimplyBranched) ∧
        (∀ W : Set (KPointOver strT),
          @IsOpen _ (padicTopology strT) W → t₀ ∈ W →
            ∃ t ∈ W, t.1 (specFieldPoint K) ∈ T') := sorry

/-- **Proposition 1.2** (Spencer, arXiv:2607.24454, Proposition 1.2): for a non-degenerate curve
embedding `C ↪ ℙ^r_K` over a finite extension `K / ℚ_[p]`, the locus of simply branched pencils
in `Gr(2, W)_K` is Zariski open, non-empty, and `p`-adically dense in `Gr(2, W)(K)`. -/
theorem proposition_1_2 {p : ℕ} [Fact p.Prime]
    {K : Type u} [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {r : ℕ} (emb : NonDegenerateCurveEmbedding K r) :
    let str₂ := (Grassmannian.schemeOver.over 2 (r + 1) (Spec (.of K))).hom
    ∃ Ω' : Set (Grassmannian.schemeOver 2 (r + 1) (Spec (.of K))),
      IsOpen Ω' ∧ Ω'.Nonempty ∧
      @Dense (KPointOver str₂) (padicTopology str₂)
        { V : KPointOver str₂ | V.1 (specFieldPoint K) ∈ Ω' } ∧
      (∀ V : KPointOver str₂, V.1 (specFieldPoint K) ∈ Ω' →
        IsSimplyBranchedDualPoint emb V) := sorry

/-- **Corollary 1.3** (Spencer, arXiv:2607.24454, Corollary 1.3; conditional on
`SimplyBranchedDegreeTwoReduction`): for a smooth proper curve `C` over a finite extension
`K / ℚ_[p]` (`p ≠ ℓ`) with a degree `d < p` finite flat cover `π : C ⟶ ℙ¹_K` étale at `∞`,
`sw_K(H¹_ét(C_{K̄}, ℚ_ℓ)) = w_K(π)`. -/
theorem corollary_1_3 (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (hred : SimplyBranchedDegreeTwoReduction.{u} p ℓ hpℓ)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C : SmoothCurve K} (π : CurveCover K C (projectiveLine K))
    (hdeg : π.deg < p) (hinf : π.isEtaleAtGeomPoint (infinityGeomPoint K)) :
    wildConductorExponent p C ℓ = (w_K p π : ℝ) := sorry

/-- **Theorem 2.7** (Spencer, arXiv:2607.24454, Theorem 2.7): over any complete characteristic-`0`
nontrivially normed field `K`, every finite flat cover `π : C ⟶ D` of smooth proper curves
(with `D` projective) deforms over a smooth, geometrically integral `K`-scheme `T` with simply
branched fibres analytically dense near `t₀ ∈ T(K)`. -/
theorem theorem_2_7 {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    {C D : SmoothCurve K} (hprojD : Stacks.HProjective.IsHProjective D.str)
    (π : CurveCover K C D) :
    ∃ (T : Scheme.{u}) (strT : T ⟶ Spec (.of K)) (_instSm : Smooth strT)
      (_instGI : GeometricallyIntegral strT)
      (t₀ : KPointOver strT) (qT : RelativeSmoothCurve T)
      (covT : RelativeCurveCover T qT (D.toRelativeSmoothCurve.baseChange strT))
      (eC : (qT.fibre t₀.1).toScheme ≅ C.toScheme),
      eC.hom ≫ C.str = (qT.fibre t₀.1).str ∧
      (covT.fibre t₀.1).toHom ≫
        (pullback.snd t₀.1 (D.toRelativeSmoothCurve.baseChange strT).str ≫
          pullback.snd strT D.str) = eC.hom ≫ π.toHom ∧
      ∃ T' : T.Opens,
        (∀ t : KPointOver strT,
          t.1 (specFieldPoint K) ∈ T' → (covT.fibre t.1).IsSimplyBranched) ∧
        (∀ W : Set (KPointOver strT),
          @IsOpen _ (padicTopology strT) W → t₀ ∈ W →
            ∃ t ∈ W, t.1 (specFieldPoint K) ∈ T') := sorry

/-- **Proposition 2.8** (Spencer, arXiv:2607.24454, Proposition 2.8): formal algebraisation of
any compatible formal system of deformations of a finite flat cover `π : C ⟶ D` over `k[[t]]`. -/
theorem proposition_2_8 {k : Type u} [Field k] {C D : SmoothCurve k}
    (hprojD : Stacks.HProjective.IsHProjective D.str)
    {π : CurveCover k C D} (sys : CompatibleFormalSystem π) :
    ∃ 𝒟_inf : DeformationOver π (powerSeriesAug k),
      ∀ n : ℕ, DeformationOver.Isomorphic
        (𝒟_inf.baseChange (truncToTruncPoly k n) (aug_comp_truncToTruncPoly k n))
        (sys.defAt n) := sorry

/-- **Lemma 2.11** (Spencer, arXiv:2607.24454, Lemma 2.11): Zariski openness of the simply
branched locus in a relative family of curve covers over a locally Noetherian base in
characteristic `0`. -/
theorem isOpen_simplyBranched {k : Type u} [Field k] [CharZero k]
    {S : Scheme.{u}} (sStr : S ⟶ Spec (.of k)) [IsLocallyNoetherian S]
    {X D : RelativeSmoothCurve S} (cov : RelativeCurveCover S X D) :
    IsOpen { s : S | (cov.fibre (S.fromSpecResidueField s)).IsSimplyBranched } := sorry

/-- **Lemma 3.1** (Spencer, arXiv:2607.24454, Lemma 3.1): Zariski openness and non-emptiness
(with a `k̄`-point) of the simply branched pencil locus in `Gr(r - 2, ℙ^r_k)` in
characteristic `0`. -/
theorem lemma_3_1 {k : Type u} [Field k] [CharZero k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    ∃ Ω : Set (Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k))),
      IsOpen Ω ∧ Ω.Nonempty ∧
      (∀ (K : Type u) [Field K] [Algebra k K]
        (q : Spec (.of K) ⟶ Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k))),
        q ≫ (Grassmannian.schemeOver.over (r - 1) (r + 1) (Spec (.of k))).hom =
          Spec.map (CommRingCat.ofHom (algebraMap k K)) →
        q default ∈ Ω → IsSimplyBranchedCenterPoint emb q) ∧
      ∃ (q : Spec (.of (AlgebraicClosure k)) ⟶
          Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k))),
        q ≫ (Grassmannian.schemeOver.over (r - 1) (r + 1) (Spec (.of k))).hom =
            Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ∧
        q default ∈ Ω ∧ IsSimplyBranchedCenterPoint emb q := sorry

/-- **Proposition 3.2** (Spencer, arXiv:2607.24454, Proposition 3.2): analytic density of the
dual simply branched pencil locus `Ω' ⊆ Gr(2, W)(K)` over any characteristic-`0` nontrivially
normed field `K`. -/
theorem proposition_3_2 {K : Type u} [NontriviallyNormedField K] [CharZero K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding K r) :
    let str₂ := (Grassmannian.schemeOver.over 2 (r + 1) (Spec (.of K))).hom
    ∃ Ω' : Set (Grassmannian.schemeOver 2 (r + 1) (Spec (.of K))),
      IsOpen Ω' ∧ Ω'.Nonempty ∧
      @Dense (KPointOver str₂) (padicTopology str₂)
        { V : KPointOver str₂ | V.1 (specFieldPoint K) ∈ Ω' } ∧
      (∀ V : KPointOver str₂, V.1 (specFieldPoint K) ∈ Ω' →
        IsSimplyBranchedDualPoint emb V) := sorry

/-- **Dokchitser–Doris–Muselli–Morgan Theorem 11.3**: for a degree-2 cover `π_H : H ⟶ ℙ¹_K`
étale at `∞` over a finite extension `K / ℚ_[p]` (`p > 2`, `p ≠ ℓ`),
`sw_K(H¹_ét(H_{K̄}, ℚ_ℓ)) = w_K(π_H)`. -/
theorem ddmm_theorem_11_3 (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (hdeg : π_H.deg = 2) (hinf : π_H.isEtaleAtGeomPoint (infinityGeomPoint K)) (hp : 2 < p) :
    wildConductorExponent p H ℓ = (w_K p π_H : ℝ) := sorry

/-- **Kisin's `p`-adic local constancy of wild conductors in families** (`p ≠ ℓ` primes): for a
relative smooth proper curve `qT` over a locally finite-type `K`-scheme `T` (`K / ℚ_[p]`) and
`t₀ ∈ T(K)`, `wildConductorExponent p (qT.fibre t.1) ℓ` is constant on a `p`-adic neighborhood
of `t₀`. -/
theorem kisin_local_constancy (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {T : Scheme.{u}} {strT : T ⟶ Spec (.of K)} [LocallyOfFiniteType strT]
    (qT : RelativeSmoothCurve T) (t₀ : KPointOver strT) :
    ∀ᶠ t in @nhds _ (padicTopology strT) t₀,
      wildConductorExponent p (qT.fibre t.1) ℓ =
        wildConductorExponent p (qT.fibre t₀.1) ℓ := sorry

end SimplyBranchedChallenge
