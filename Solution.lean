/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ChallengeDefs
import SimplyBranched.MainResults

/-!
# Verified Main Theorems

Proves all main theorem statements from `Challenge.lean` (`namespace SimplyBranchedChallenge`) by
bridging to the formalisation in `SimplyBranched.MainResults`.
-/

@[expose] public noncomputable section

universe u

namespace SimplyBranchedChallenge

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
open scoped TensorProduct IntermediateField NNReal Polynomial Topology nonZeroDivisors

/-! ## Section 6: Bridges to `SimplyBranched` and Proofs of Main Theorems -/

section Bridges

private def SmoothCurve.toLib {k : Type u} [Field k] (C : SmoothCurve k) :
    SimplyBranched.SmoothCurve k where
  toScheme := C.toScheme
  str := C.str
  smoothRelDim := C.smoothRelDim
  proper := C.proper
  geometricallyConnected := C.geometricallyConnected

private def SmoothCurve.ofLib {k : Type u} [Field k] (C : SimplyBranched.SmoothCurve k) :
    SmoothCurve k where
  toScheme := C.toScheme
  str := C.str
  smoothRelDim := C.smoothRelDim
  proper := C.proper
  geometricallyConnected := C.geometricallyConnected

private def RelativeSmoothCurve.toLib {S : Scheme.{u}} (X : RelativeSmoothCurve S) :
    SimplyBranched.RelativeSmoothCurve S where
  toScheme := X.toScheme
  str := X.str
  smoothRelDim := X.smoothRelDim
  proper := X.proper
  geometricallyConnected := X.geometricallyConnected

private def RelativeSmoothCurve.ofLib {S : Scheme.{u}} (X : SimplyBranched.RelativeSmoothCurve S) :
    RelativeSmoothCurve S where
  toScheme := X.toScheme
  str := X.str
  smoothRelDim := X.smoothRelDim
  proper := X.proper
  geometricallyConnected := X.geometricallyConnected

private def CurveCover.toLib {k : Type u} [Field k] {C D : SmoothCurve k}
    (π : CurveCover k C D) : SimplyBranched.CurveCover k C.toLib D.toLib where
  toHom := π.toHom
  «over» := π.over
  finite := π.finite
  flat := π.flat
  lfp := π.lfp
  deg := π.deg
  deg_pos := π.deg_pos
  finrank_eq := π.finrank_eq

private def CurveCover.ofLib {k : Type u} [Field k] {C D : SimplyBranched.SmoothCurve k}
    (π : SimplyBranched.CurveCover k C D) : CurveCover k (SmoothCurve.ofLib C) (SmoothCurve.ofLib D) where
  toHom := π.toHom
  «over» := π.over
  finite := π.finite
  flat := π.flat
  lfp := π.lfp
  deg := π.deg
  deg_pos := π.deg_pos
  finrank_eq := π.finrank_eq

private def RelativeCurveCover.toLib {S : Scheme.{u}} {X D : RelativeSmoothCurve S}
    (cov : RelativeCurveCover S X D) :
    SimplyBranched.RelativeCurveCover S X.toLib D.toLib where
  toHom := cov.toHom
  «over» := cov.over
  finite := cov.finite
  flat := cov.flat
  lfp := cov.lfp
  deg := cov.deg
  deg_pos := cov.deg_pos
  finrank_eq := cov.finrank_eq

private def RelativeCurveCover.ofLib {S : Scheme.{u}} {X D : SimplyBranched.RelativeSmoothCurve S}
    (cov : SimplyBranched.RelativeCurveCover S X D) :
    RelativeCurveCover S (RelativeSmoothCurve.ofLib X) (RelativeSmoothCurve.ofLib D) where
  toHom := cov.toHom
  «over» := cov.over
  finite := cov.finite
  flat := cov.flat
  lfp := cov.lfp
  deg := cov.deg
  deg_pos := cov.deg_pos
  finrank_eq := cov.finrank_eq

private def GeomPoint.toLib {X : Scheme.{u}} (y : GeomPoint X) : SimplyBranched.GeomPoint X where
  field := y.field
  toHom := y.toHom

private def GeomPoint.ofLib {X : Scheme.{u}} (y : SimplyBranched.GeomPoint X) : GeomPoint X where
  field := y.field
  toHom := y.toHom

private lemma SmoothCurve.toLib_projectiveLine (k : Type u) [Field k] :
    (projectiveLine k).toLib = SimplyBranched.projectiveLine k := rfl

private lemma infinityGeomPoint_toLib (K : Type u) [Field K] :
    (infinityGeomPoint K).toLib = SimplyBranched.Conductors.infinityGeomPoint K := rfl

private lemma padicTopology_eq {K : Type u} [Field K] [TopologicalSpace K] {S : Scheme.{u}}
    (str : S ⟶ Spec (CommRingCat.of K)) :
    padicTopology str = SimplyBranched.Padic.padicTopology str := rfl

private lemma isEtaleAtGeomPoint_iff {k : Type u} [Field k] {C D : SmoothCurve k}
    (π : CurveCover k C D) (y : GeomPoint D.toScheme) :
    π.isEtaleAtGeomPoint y ↔ π.toLib.isEtaleAtGeomPoint y.toLib := by
  classical
  have _ : Finite (π.toLib.fibrePts y.toLib) := SimplyBranched.CurveCover.finite_fibrePts π.toLib y.toLib
  let _ : Fintype (π.toLib.fibrePts y.toLib) := Fintype.ofFinite _
  have hcard : Nat.card (geomFibre π.toHom y) = Fintype.card (π.toLib.fibrePts y.toLib) := by
    change Nat.card (π.toLib.fibrePts y.toLib) = Fintype.card (π.toLib.fibrePts y.toLib)
    exact Nat.card_eq_fintype_card
  have hsum : ∑ x : π.toLib.fibrePts y.toLib, π.toLib.ramificationIdx y.toLib x = π.deg :=
    π.toLib.sum_ramificationIdx_eq_deg y.toLib
  have hpos : ∀ x : π.toLib.fibrePts y.toLib, 1 ≤ π.toLib.ramificationIdx y.toLib x :=
    π.toLib.one_le_ramificationIdx y.toLib
  change Nat.card (geomFibre π.toHom y) = π.deg ↔
    ∀ x : π.toLib.fibrePts y.toLib, π.toLib.ramificationIdx y.toLib x = 1
  rw [hcard]
  constructor
  · intro h x
    have hdiff : (∑ z : π.toLib.fibrePts y.toLib, (π.toLib.ramificationIdx y.toLib z - 1)) +
        Fintype.card (π.toLib.fibrePts y.toLib) = π.deg := by
      rw [← hsum, ← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by have := hpos z; omega
    have hzero : ∑ z : π.toLib.fibrePts y.toLib, (π.toLib.ramificationIdx y.toLib z - 1) = 0 := by
      omega
    have hx0 : π.toLib.ramificationIdx y.toLib x - 1 = 0 :=
      Finset.sum_eq_zero_iff.mp hzero x (Finset.mem_univ x)
    have := hpos x
    omega
  · intro h
    rw [← Finset.card_univ, Finset.card_eq_sum_ones]
    calc (∑ _x : π.toLib.fibrePts y.toLib, 1)
        = ∑ x : π.toLib.fibrePts y.toLib, π.toLib.ramificationIdx y.toLib x :=
          Finset.sum_congr rfl fun x _ => (h x).symm
      _ = π.deg := hsum

private lemma isSimplyBranched_iff {k : Type u} [Field k] {C D : SmoothCurve k}
    (π : CurveCover k C D) :
    π.IsSimplyBranched ↔ π.toLib.IsSimplyBranched := by
  rw [SimplyBranched.CurveCover.isSimplyBranched_iff_ramification]
  constructor
  · rintro ⟨hgen, hcard⟩
    refine ⟨fun y hy => (isEtaleAtGeomPoint_iff π (GeomPoint.ofLib y)).mp (hgen (GeomPoint.ofLib y) hy),
      fun y => hcard (GeomPoint.ofLib y)⟩
  · rintro ⟨hgen, hcard⟩
    refine ⟨fun y hy => (isEtaleAtGeomPoint_iff π y).mpr (hgen y.toLib hy),
      fun y => hcard y.toLib⟩

/-! ### Deformation bridge -/

private def DeformationOver.toLib {k : Type u} [Field k] {C D : SmoothCurve k}
    {π : CurveCover k C D} {A : Type u} [CommRing A] [Algebra k A] {aug : A →ₐ[k] k}
    (𝒟 : DeformationOver π aug) : SimplyBranched.Deformation.DeformationOver π.toLib aug where
  C_A := 𝒟.C_A.toLib
  cover := 𝒟.cover.toLib
  deg_eq := 𝒟.deg_eq
  redIso := 𝒟.redIso
  redIso_str := 𝒟.redIso_str
  redIso_cover := 𝒟.redIso_cover

private def DeformationOver.ofLib {k : Type u} [Field k] {C D : SmoothCurve k}
    {π : CurveCover k C D} {A : Type u} [CommRing A] [Algebra k A] {aug : A →ₐ[k] k}
    (𝒟 : SimplyBranched.Deformation.DeformationOver π.toLib aug) : DeformationOver π aug where
  C_A := RelativeSmoothCurve.ofLib 𝒟.C_A
  cover := RelativeCurveCover.ofLib 𝒟.cover
  deg_eq := 𝒟.deg_eq
  redIso := 𝒟.redIso
  redIso_str := 𝒟.redIso_str
  redIso_cover := 𝒟.redIso_cover

private lemma DeformationOver.isomorphic_iff {k : Type u} [Field k] {C D : SmoothCurve k}
    {π : CurveCover k C D} {A : Type u} [CommRing A] [Algebra k A] {aug : A →ₐ[k] k}
    (𝒟₁ 𝒟₂ : DeformationOver π aug) :
    DeformationOver.Isomorphic 𝒟₁ 𝒟₂ ↔
      SimplyBranched.Deformation.DeformationOver.Isomorphic 𝒟₁.toLib 𝒟₂.toLib :=
  ⟨fun ⟨h⟩ => ⟨h⟩, fun ⟨h⟩ => ⟨h⟩⟩

private lemma DeformationOver.baseChange_toLib {k : Type u} [Field k] {C D : SmoothCurve k}
    {π : CurveCover k C D} {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {aug : A →ₐ[k] k} {augB : B →ₐ[k] k}
    (𝒟 : DeformationOver π aug) (φ : A →ₐ[k] B) (haug : augB.comp φ = aug) :
    (𝒟.baseChange φ haug).toLib = 𝒟.toLib.baseChange φ haug := rfl

private def CompatibleFormalSystem.toLib {k : Type u} [Field k] {C D : SmoothCurve k}
    {π : CurveCover k C D} (sys : CompatibleFormalSystem π) :
    SimplyBranched.Deformation.CompatibleFormalSystem π.toLib where
  defAt n := (sys.defAt n).toLib
  compat n := (DeformationOver.isomorphic_iff _ _).mp (sys.compat n)

/-! ### Wild conductor & branch-orbit weight bridge -/

private lemma wildConductorExponent_eq (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (C : SmoothCurve K) (ℓ : ℕ) [Fact ℓ.Prime] :
    wildConductorExponent p C ℓ =
      SimplyBranched.WildConductor.wildConductorExponent p C.toLib ℓ := rfl

private lemma localWildTerm_eq (p : ℕ) [Fact p.Prime] (K M : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField M] [IsUltrametricDist M]
    [NormedAlgebra K M] [FiniteDimensional K M] :
    localWildTerm p K M = SimplyBranched.WildConductor.localWildTerm p K M := by
  have hdiff : differentExponent p K M = SimplyBranched.WildConductor.differentExponent p K M := by
    apply maximalIdeal_pow_injective (R := LocalValRing p K M)
    exact (maximalIdeal_pow_differentExponent p K M).trans
      (SimplyBranched.WildConductor.maximalIdeal_pow_differentExponent p K M).symm
  unfold localWildTerm SimplyBranched.WildConductor.localWildTerm
    discriminantValuation SimplyBranched.WildConductor.discriminantValuation
  rw [hdiff]
  rfl

private lemma w_K_eq (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C D : SmoothCurve K} (π : CurveCover K C D) :
    w_K p π = SimplyBranched.WildConductor.w_K p π.toLib := by
  classical
  unfold w_K SimplyBranched.WildConductor.w_K
  let eQ : Quotient (MulAction.orbitRel (NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (KBarPoint D)) ≃
      Quotient (MulAction.orbitRel
        (SimplyBranched.WildConductor.NormedAlgCl K ≃ₐ[K] SimplyBranched.WildConductor.NormedAlgCl K)
        (SimplyBranched.WildConductor.KBarPoint D.toLib)) :=
    { toFun := fun q => q, invFun := fun q => q, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← finsum_comp_equiv eQ]
  refine finsum_congr fun b => ?_
  dsimp only [Function.comp_apply]
  let x : KBarPoint D := b.out
  let x' : SimplyBranched.WildConductor.KBarPoint D.toLib := (eQ b).out
  have hfin_iff : FiniteDimensional K (fieldOfKBarPoint x) ↔
      FiniteDimensional K (SimplyBranched.WildConductor.fieldOfKBarPoint x') := Iff.rfl
  by_cases hfin : FiniteDimensional K (fieldOfKBarPoint x)
  · have hfin' : FiniteDimensional K (SimplyBranched.WildConductor.fieldOfKBarPoint x') :=
      hfin_iff.mp hfin
    change (if h : FiniteDimensional K (fieldOfKBarPoint x) then _ else 0) =
      (if h : FiniteDimensional K (SimplyBranched.WildConductor.fieldOfKBarPoint x') then _ else 0)
    rw [dite_eq_left hfin, dite_eq_left hfin']
    have _ : Finite (π.toLib.fibrePts (SimplyBranched.WildConductor.geomPointOfKBarPoint x')) :=
      SimplyBranched.CurveCover.finite_fibrePts π.toLib _
    let _ : Fintype (π.toLib.fibrePts (SimplyBranched.WildConductor.geomPointOfKBarPoint x')) :=
      Fintype.ofFinite _
    have hsum_nat : ∑ r : π.toLib.fibrePts (SimplyBranched.WildConductor.geomPointOfKBarPoint x'),
        π.toLib.ramificationIdx (SimplyBranched.WildConductor.geomPointOfKBarPoint x') r = π.deg :=
      π.toLib.sum_ramificationIdx_eq_deg _
    have hsum_int :
        ∑ r : π.toLib.fibrePts (SimplyBranched.WildConductor.geomPointOfKBarPoint x'),
          ((π.toLib.ramificationIdx (SimplyBranched.WildConductor.geomPointOfKBarPoint x') r : ℤ) - 1) =
        (π.deg : ℤ) - (Nat.card (geomFibre π.toHom (geomPointOfKBarPoint x)) : ℤ) := by
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hsum_nat, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      exact congrArg (fun n : ℕ => (π.deg : ℤ) - (n : ℤ))
        (Nat.card_eq_fintype_card
          (α := π.toLib.fibrePts (SimplyBranched.WildConductor.geomPointOfKBarPoint x'))).symm
    rw [← Finset.sum_mul, hsum_int]
    exact congrArg _ (@localWildTerm_eq p _ K (fieldOfKBarPoint x) _ _ _ _ _ _ _ hfin)
  · have hfin' : ¬ FiniteDimensional K (SimplyBranched.WildConductor.fieldOfKBarPoint x') :=
      fun h => hfin (hfin_iff.mpr h)
    change (if h : FiniteDimensional K (fieldOfKBarPoint x) then _ else 0) =
      (if h : FiniteDimensional K (SimplyBranched.WildConductor.fieldOfKBarPoint x') then _ else 0)
    rw [dite_eq_right hfin, dite_eq_right hfin']

private theorem SimplyBranchedDegreeTwoReduction.toLib {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {hpℓ : p ≠ ℓ} (hred : SimplyBranchedDegreeTwoReduction.{u} p ℓ hpℓ) :
    SimplyBranched.Conductors.SimplyBranchedDegreeTwoReduction.{u} p ℓ hpℓ where
  reduce {K} _ _ _ _ _ {C} π hsb hinf hdeg := by
    have h := hred.reduce (CurveCover.ofLib π)
      ((isSimplyBranched_iff (CurveCover.ofLib π)).mpr hsb)
      ((isEtaleAtGeomPoint_iff (CurveCover.ofLib π) (infinityGeomPoint K)).mpr hinf)
      hdeg
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · exact (wildConductorExponent_eq p (SmoothCurve.ofLib C) ℓ).symm.trans (h.1 h1)
    · obtain ⟨H, π_H, hdegH, hinfH, hsame, hsw⟩ := h.2 h2
      refine ⟨H.toLib, π_H.toLib, hdegH,
        (isEtaleAtGeomPoint_iff π_H (infinityGeomPoint K)).mp hinfH,
        fun y => ?_, ?_⟩
      · exact (isEtaleAtGeomPoint_iff (CurveCover.ofLib π) (GeomPoint.ofLib y)).symm.trans
          ((hsame (GeomPoint.ofLib y)).trans (isEtaleAtGeomPoint_iff π_H (GeomPoint.ofLib y)))
      · exact (wildConductorExponent_eq p (SmoothCurve.ofLib C) ℓ).symm.trans
          (hsw.trans (wildConductorExponent_eq p H ℓ))

/-! ### Fixed-source pencils & Grassmannian duality bridge -/

private def NonDegenerateCurveEmbedding.toLib {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) : SimplyBranched.NonDegenerateCurveEmbedding k r where
  one_le_rank := emb.one_le_rank
  curve := emb.curve.toLib
  bundle := emb.bundle
  isInvertible := emb.isInvertible
  sections := emb.sections
  generates := emb.generates
  linearIndependent := emb.linearIndependent
  isClosedImmersion := emb.isClosedImmersion

set_option backward.isDefEq.respectTransparency false in
private lemma centerChartPencil_of_mem_simplyBranchedLocus
    {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (q : Spec (.of K) ⟶ (SimplyBranched.basePointFreeOpen emb.toLib).toScheme)
    (hq : q ≫ SimplyBranched.basePointFreeOver emb.toLib =
      Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (hq_mem : q default ∈ SimplyBranched.simplyBranchedLocus emb.toLib) :
    let pK : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let C_K := emb.curve.baseChange K
    let pC : C_K.toScheme ⟶ emb.curve.toScheme := pullback.snd pK emb.curve.str
    let L_K : C_K.toScheme.Modules := (Scheme.Modules.pullback pC).obj emb.bundle
    let _ : Stacks.Ample.IsInvertibleModule C_K.toScheme L_K := inferInstance
    ∃ (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1))
      (p : Spec (.of K) ⟶ Spec (.of (MvPolynomial (Grassmannian.ChartIndex.{u} ι) (ULift.{u} ℤ))))
      (M : Matrix (Fin 2) (Fin (r + 1)) K)
      (s : Fin 2 → Γ(L_K, ⊤))
      (hs_gen : Stacks.ProjectiveFromSections.GeneratesStalks s)
      (π : CurveCover K C_K (projectiveLine K)),
      p ≫ Grassmannian.chart (r - 1) (r + 1) ι =
        (q ≫ (SimplyBranched.basePointFreeOpen emb.toLib).ι) ≫
          Grassmannian.schemeOver.toIntegral (r - 1) (r + 1) (Spec (.of k)) ∧
      IsUnit (M.submatrix id
        (ι ∘ Fin.cast (by have := emb.one_le_rank; omega : 2 = (r + 1) - (r - 1)))).det ∧
      (∀ a j, M a j = (Scheme.ΓSpecIso (.of K)).hom.hom
        (Grassmannian.chartMatrix ι (AffineSpace.toSpecMvPolyIntEquiv _ p)
          (Fin.cast (by have := emb.one_le_rank; omega) a) j)) ∧
      (∀ a, s a = ∑ j : Fin (r + 1),
        ((Scheme.ΓSpecIso (.of K)).inv ≫ C_K.str.appTop) (M a j) •
          pullbackGlobalSections pC emb.bundle (emb.sections j)) ∧
      π.toHom = Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs_gen C_K.str ∧
      π.IsSimplyBranched := by
  let embL := emb.toLib
  obtain ⟨U, x, hx⟩ := (SimplyBranched.incidenceBaseCover embL).exists_eq (q default)
  have hrange : Set.range q.base ⊆ Set.range U.1.ι.base := by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w default, ← hx]
    exact ⟨x, rfl⟩
  let qU : Spec (.of K) ⟶ U.1.toScheme := IsOpenImmersion.lift U.1.ι q hrange
  have hqU : qU ≫ U.1.ι = q := IsOpenImmersion.lift_fac U.1.ι q hrange
  let p := qU ≫ U.toChartDomain
  have hp_chart : p ≫ Grassmannian.chart (r - 1) (r + 1) U.idx =
      (q ≫ (SimplyBranched.basePointFreeOpen embL).ι) ≫
        Grassmannian.schemeOver.toIntegral (r - 1) (r + 1) (Spec (.of k)) := by
    dsimp only [p]
    rw [Category.assoc, U.toChartDomain_comp_chart, ← Category.assoc, hqU, Category.assoc]
  obtain ⟨hgen_pb, eC1, eI, heC1_str, heI_str, hcomm1⟩ :=
    SimplyBranched.universalProjection_pullback_iso_chart embL q U qU hqU
  let M_Γ := SimplyBranched.chartMatrix2 embL.one_le_rank U.idx p
  let M : Matrix (Fin 2) (Fin (r + 1)) K := M_Γ.map (Scheme.ΓSpecIso (.of K)).hom.hom
  have hM_unit : IsUnit (M.submatrix id
      (U.idx ∘ Fin.cast (by have := embL.one_le_rank; omega : 2 = (r + 1) - (r - 1)))).det := by
    have hsub : M.submatrix id
        (U.idx ∘ Fin.cast (by have := embL.one_le_rank; omega : 2 = (r + 1) - (r - 1))) = 1 := by
      ext a b
      have hself : (M_Γ.submatrix id
          (U.idx ∘ Fin.cast (by have := embL.one_le_rank; omega : 2 = (r + 1) - (r - 1))) a b) =
          (1 : Matrix (Fin 2) (Fin 2) Γ(Spec (.of K), ⊤)) a b :=
        congrFun (congrFun (SimplyBranched.chartMatrix2_self embL.one_le_rank U.idx p) a) b
      dsimp only [M]
      change (Scheme.ΓSpecIso (.of K)).hom
        (M_Γ.submatrix id (U.idx ∘ Fin.cast _) a b) = (1 : Matrix (Fin 2) (Fin 2) K) a b
      rw [hself]
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
    rw [hsub, Matrix.det_one]
    exact isUnit_one
  let pK_pb : Limits.pullback (q ≫ SimplyBranched.basePointFreeOver embL) embL.curve.str ⟶ Spec (.of K) :=
    pullback.fst _ _
  let pC_pb : Limits.pullback (q ≫ SimplyBranched.basePointFreeOver embL) embL.curve.str ⟶ embL.curve.toScheme :=
    pullback.snd _ _
  let pK_bc : (embL.baseChange K).curve.toScheme ⟶ Spec (.of K) := (embL.baseChange K).curve.str
  let pC_bc : (embL.baseChange K).curve.toScheme ⟶ embL.curve.toScheme :=
    pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K))) embL.curve.str
  let eBC : Limits.pullback (q ≫ SimplyBranched.basePointFreeOver embL) embL.curve.str ≅
      (embL.baseChange K).curve.toScheme :=
    { hom := pullback.lift pK_pb pC_pb (by dsimp only [pK_pb, pC_pb]; rw [← hq, pullback.condition])
      inv := pullback.lift pK_bc pC_bc (by
        dsimp only [pK_bc, pC_bc, SimplyBranched.SmoothCurve.baseChange,
          SimplyBranched.NonDegenerateCurveEmbedding.baseChange]
        rw [hq, pullback.condition])
      hom_inv_id := by
        dsimp only [pK_pb, pC_pb, pK_bc, pC_bc, SimplyBranched.SmoothCurve.baseChange,
          SimplyBranched.NonDegenerateCurveEmbedding.baseChange]
        apply pullback.hom_ext <;> simp
      inv_hom_id := by
        dsimp only [pK_pb, pC_pb, pK_bc, pC_bc, SimplyBranched.SmoothCurve.baseChange,
          SimplyBranched.NonDegenerateCurveEmbedding.baseChange]
        apply pullback.hom_ext <;> simp }
  have heBC_inv_fst : eBC.inv ≫ pK_pb = pK_bc := pullback.lift_fst _ _ _
  have heBC_inv_snd : eBC.inv ≫ pC_pb = pC_bc := pullback.lift_snd _ _ _
  let σ_pb : Fin 2 → Γ((Scheme.Modules.pullback pC_pb).obj embL.bundle, ⊤) := fun a =>
    ∑ j : Fin (r + 1), pK_pb.appTop (M_Γ a j) • pullbackGlobalSections pC_pb embL.bundle (embL.sections j)
  let s : Fin 2 → Γ((embL.baseChange K).bundle, ⊤) := fun a =>
    ∑ j : Fin (r + 1), SimplyBranched.NonDegenerateCurveEmbedding.scalarOfHom pK_bc (M a j) •
      (embL.baseChange K).sections j
  have hs_eq : ∀ a, s a = ∑ j : Fin (r + 1),
      SimplyBranched.NonDegenerateCurveEmbedding.scalarOfHom pK_bc (M a j) •
        (embL.baseChange K).sections j := fun _ => rfl
  have hcoeff : ∀ a j, eBC.inv.appTop (pK_pb.appTop (M_Γ a j)) =
      SimplyBranched.NonDegenerateCurveEmbedding.scalarOfHom pK_bc (M a j) := by
    intro a j
    change (pK_pb.appTop ≫ eBC.inv.appTop) (M_Γ a j) =
      pK_bc.appTop ((Scheme.ΓSpecIso (.of K)).inv ((Scheme.ΓSpecIso (.of K)).hom (M_Γ a j)))
    rw [← Scheme.Hom.comp_appTop, heBC_inv_fst]
    congr 1
    exact ((Scheme.ΓSpecIso (.of K)).hom_inv_id_apply (M_Γ a j)).symm
  have hnv : ∀ a : Fin 2,
      Stacks.ProjectiveFromSections.nvOpen
          ((Scheme.Modules.pullback eBC.inv).obj ((Scheme.Modules.pullback pC_pb).obj embL.bundle))
          (pullbackGlobalSections eBC.inv _ (σ_pb a)) =
        Stacks.ProjectiveFromSections.nvOpen (embL.baseChange K).bundle (s a) := fun a =>
    SimplyBranched.nvOpen_pullback_linearComb_eq eBC.inv pC_pb pC_bc heBC_inv_snd embL.sections embL.generates
      (fun a' j => pK_pb.appTop (M_Γ a' j))
      (fun a' j => SimplyBranched.NonDegenerateCurveEmbedding.scalarOfHom pK_bc (M a' j))
      (fun a' j => (hcoeff a' j).symm) a
  have hs_gen : Stacks.ProjectiveFromSections.GeneratesStalks s := by
    have hpb := AlgebraicGeometry.generatesStalks_pullbackGlobalSections' eBC.inv
      ((Scheme.Modules.pullback pC_pb).obj embL.bundle) σ_pb hgen_pb
    refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem s fun w => ?_
    obtain ⟨a, ha⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks _ hpb w
    exact ⟨a, (hnv a).le ha⟩
  have hproj_eq : eBC.inv ≫ Stacks.ProjectiveFromSections.toProjectiveSpaceOver σ_pb hgen_pb pK_pb =
      Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs_gen pK_bc := by
    apply pullback.hom_ext
    · rw [Category.assoc, Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst, heBC_inv_fst,
        Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst]
    · rw [Category.assoc, Stacks.ProjectiveFromSections.toProjectiveSpaceOver_snd,
        Stacks.ProjectiveFromSections.toProjectiveSpaceOver_snd]
      rw [Stacks.ProjectiveFromSections.comp_toProjectiveSpaceAtUniverse σ_pb hgen_pb eBC.inv
        (AlgebraicGeometry.generatesStalks_pullbackGlobalSections' eBC.inv
          ((Scheme.Modules.pullback pC_pb).obj embL.bundle) σ_pb hgen_pb)]
      refine Stacks.ProjectiveSpaceModuli.toProjectiveSpaceAtUniverse_eq_of_crossMultiplies _ _ ?_
      exact SimplyBranched.crossMultiplies_pullback_linearComb eBC.inv pC_pb pC_bc heBC_inv_snd
        embL.sections embL.generates
        (fun a' j => pK_pb.appTop (M_Γ a' j))
        (fun a' j => SimplyBranched.NonDegenerateCurveEmbedding.scalarOfHom pK_bc (M a' j))
        (fun a' j => (hcoeff a' j).symm)
  let eC := eC1.trans eBC
  have hcomm : eC.hom ≫ Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs_gen pK_bc =
      pullback.map (SimplyBranched.curveFamily embL).str q (SimplyBranched.incidenceCurve embL).str q
        (SimplyBranched.universalProjection embL) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ eI.hom := by
    have hproj_eq' : Stacks.ProjectiveFromSections.toProjectiveSpaceOver σ_pb hgen_pb pK_pb =
        eBC.hom ≫ Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs_gen pK_bc := by
      rw [← hproj_eq, ← Category.assoc, eBC.hom_inv_id, Category.id_comp]
    rw [Iso.trans_hom, Category.assoc, ← hproj_eq', hcomm1]
  let πL := SimplyBranched.pencilCurveCover (embL.baseChange K) M U.idx hM_unit s hs_eq hs_gen
  have hfib_sb : ((SimplyBranched.universalCurveCover embL).fibre q).IsSimplyBranched :=
    (SimplyBranched.isSimplyBranched_fibre_iff_residueField embL q).mpr hq_mem
  have hπL_sb : πL.IsSimplyBranched := by
    let symC := Limits.pullbackSymmetry q (SimplyBranched.curveFamily embL).str
    let symI := Limits.pullbackSymmetry q (SimplyBranched.incidenceCurve embL).str
    let eI_line : Limits.pullback (SimplyBranched.incidenceCurve embL).str q ≅
        (SimplyBranched.projectiveLine K).toScheme := eI
    let eC' : (((SimplyBranched.curveFamily embL).fibre q).toScheme) ≅
        (embL.baseChange K).curve.toScheme := symC.trans eC
    let eI' : (((SimplyBranched.incidenceCurve embL).fibre q).toScheme) ≅
        (SimplyBranched.projectiveLine K).toScheme := symI.trans eI_line
    have hsym : ((SimplyBranched.universalCurveCover embL).fibre q).toHom ≫ symI.hom =
        symC.hom ≫ Limits.pullback.map (SimplyBranched.curveFamily embL).str q
          (SimplyBranched.incidenceCurve embL).str q
          (SimplyBranched.universalProjection embL) (𝟙 _) (𝟙 _) (by simp) (by simp) := by
      dsimp only [SimplyBranched.RelativeCurveCover.fibre, SimplyBranched.RelativeCurveCover.baseChange,
        SimplyBranched.RelativeSmoothCurve.fibre, symC, symI]
      apply pullback.hom_ext
      · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd,
          Category.assoc symC.hom, pullback.lift_fst, ← Category.assoc,
          pullbackSymmetry_hom_comp_fst]
        rfl
      · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst,
          Category.assoc symC.hom, pullback.lift_snd, Category.comp_id, Category.comp_id,
          pullbackSymmetry_hom_comp_snd]
    have hcomm_line :
        eC.hom ≫ πL.toHom =
          Limits.pullback.map (SimplyBranched.curveFamily embL).str q
            (SimplyBranched.incidenceCurve embL).str q
            (SimplyBranched.universalProjection embL) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
            eI_line.hom :=
      hcomm
    have hcomm' : ((SimplyBranched.universalCurveCover embL).fibre q).toHom ≫ eI'.hom =
        eC'.hom ≫ πL.toHom := by
      have h1 : ((SimplyBranched.universalCurveCover embL).fibre q).toHom ≫ eI'.hom =
          (((SimplyBranched.universalCurveCover embL).fibre q).toHom ≫ symI.hom) ≫ eI_line.hom := by
        dsimp only [eI', SimplyBranched.RelativeCurveCover.fibre,
          SimplyBranched.RelativeCurveCover.baseChange, SimplyBranched.RelativeSmoothCurve.fibre]
        rw [Iso.trans_hom, ← Category.assoc]
      have h4 : symC.hom ≫ (eC.hom ≫ πL.toHom) = eC'.hom ≫ πL.toHom := by
        simp only [eC', Iso.trans_hom, Category.assoc]
      dsimp only [SimplyBranched.RelativeSmoothCurve.fibre] at h1 hsym h4 ⊢
      refine h1.trans ?_
      refine (congrArg (· ≫ eI_line.hom) hsym).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (symC.hom ≫ ·) hcomm_line.symm).trans ?_
      exact h4
    exact SimplyBranched.CurveCover.isSimplyBranched_of_isoCover
      ((SimplyBranched.universalCurveCover embL).fibre q) πL eC' eI' hcomm' hfib_sb
  exact ⟨U.idx, p, M, s, hs_gen, CurveCover.ofLib πL, hp_chart, hM_unit, fun _ _ => rfl, hs_eq,
    rfl, (isSimplyBranched_iff (CurveCover.ofLib πL)).mpr hπL_sb⟩

private lemma dualGrassmannianIso_toIntegral {K : Type u} [Field K] {r : ℕ} (hr : 1 ≤ r) :
    (SimplyBranched.dualGrassmannianIso K hr).hom ≫
        Grassmannian.schemeOver.toIntegral (r - 1) (r + 1) (Spec (.of K)) =
      Grassmannian.schemeOver.toIntegral 2 (r + 1) (Spec (.of K)) ≫
        (SimplyBranched.grassmannianDualIso 2 (r + 1) (by omega : 2 ≤ r + 1)).hom := by
  dsimp only [SimplyBranched.dualGrassmannianIso, SimplyBranched.grassmannianDualIsoOver,
    Iso.trans_hom, eqToIso, eqToHom_refl, Category.comp_id, Grassmannian.schemeOver.toIntegral]
  exact pullback.lift_snd _ _ _

private lemma dualChart_of_centerChart_aux {K : Type u} [Field K] {n k m : ℕ}
    (hk : k ≤ n) (hm : m = n - k) (hk2 : n - m = k)
    (V : Spec (.of K) ⟶ Grassmannian.schemeOver m n (Spec (.of K)))
    (ι : Fin (n - k) ↪ Fin n)
    (p_q : Spec (.of K) ⟶ Spec (.of (MvPolynomial (Grassmannian.ChartIndex.{u} ι) (ULift.{u} ℤ))))
    (hp_q : p_q ≫ Grassmannian.chart k n ι =
      V ≫ Grassmannian.schemeOver.toIntegral m n (Spec (.of K)) ≫
        (SimplyBranched.grassmannianDualIso m n (by omega)).hom ≫
        eqToHom (congrArg (fun a => Grassmannian.scheme.{u} a n) hk2)) :
    ∃ (ιV : Fin (n - m) ↪ Fin n)
      (pV : Spec (.of K) ⟶ Spec (.of (MvPolynomial (Grassmannian.ChartIndex.{u} ιV) (ULift.{u} ℤ)))),
      pV ≫ Grassmannian.chart m n ιV =
        V ≫ Grassmannian.schemeOver.toIntegral m n (Spec (.of K)) ∧
      ((Grassmannian.chartMatrix ιV (AffineSpace.toSpecMvPolyIntEquiv _ pV)).map
        (Scheme.ΓSpecIso (.of K)).hom.hom) *
        ((Grassmannian.chartMatrix ι (AffineSpace.toSpecMvPolyIntEquiv _ p_q)).map
          (Scheme.ΓSpecIso (.of K)).hom.hom).transpose = 0 := by
  subst hm
  have hk_eq : n - (n - k) = k := Nat.sub_sub_self hk
  have horth := SimplyBranched.grassmannianDualIso_chart_orthogonal hk ι p_q
  refine ⟨SimplyBranched.dualEmb ι, p_q ≫ SimplyBranched.chartDualHom ι, ?_, ?_⟩
  · rw [← horth.1, ← Category.assoc, hp_q, Category.assoc, Category.assoc]
    have hinv :
        (SimplyBranched.grassmannianDualIso (n - k) n (Nat.sub_le n k)).hom ≫
          eqToHom (congrArg (fun a => Grassmannian.scheme.{u} a n) hk_eq) ≫
          (SimplyBranched.grassmannianDualIso k n hk).hom =
        𝟙 (Grassmannian.scheme.{u} (n - k) n) := by
      have h1 : (SimplyBranched.grassmannianDualIso k n hk).inv =
          (SimplyBranched.grassmannianDualIso (n - k) n (Nat.sub_le n k)).hom ≫
            eqToHom (congrArg (fun a => Grassmannian.scheme.{u} a n) hk_eq) := rfl
      rw [← Category.assoc, ← h1, Iso.inv_hom_id]
    rw [Category.assoc, hinv, Category.comp_id]
  · have hmat := congrArg (fun M => (M.map (Scheme.ΓSpecIso (.of K)).hom.hom).transpose) horth.2
    rw [Matrix.map_zero _ (map_zero _), Matrix.transpose_zero, Matrix.map_mul, Matrix.transpose_mul,
      ← Matrix.transpose_map, Matrix.transpose_transpose] at hmat
    exact hmat

private lemma dualChart_of_centerChart {K : Type u} [Field K] {r : ℕ} (hr : 1 ≤ r)
    (V : Spec (.of K) ⟶ Grassmannian.schemeOver 2 (r + 1) (Spec (.of K)))
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1))
    (p_q : Spec (.of K) ⟶ Spec (.of (MvPolynomial (Grassmannian.ChartIndex.{u} ι) (ULift.{u} ℤ))))
    (hp_q : p_q ≫ Grassmannian.chart (r - 1) (r + 1) ι =
      V ≫ Grassmannian.schemeOver.toIntegral 2 (r + 1) (Spec (.of K)) ≫
        (SimplyBranched.grassmannianDualIso 2 (r + 1) (by omega : 2 ≤ r + 1)).hom) :
    ∃ (ιV : Fin ((r + 1) - 2) ↪ Fin (r + 1))
      (pV : Spec (.of K) ⟶ Spec (.of (MvPolynomial (Grassmannian.ChartIndex.{u} ιV) (ULift.{u} ℤ)))),
      pV ≫ Grassmannian.chart 2 (r + 1) ιV =
        V ≫ Grassmannian.schemeOver.toIntegral 2 (r + 1) (Spec (.of K)) ∧
      ((Grassmannian.chartMatrix ιV (AffineSpace.toSpecMvPolyIntEquiv _ pV)).map
        (Scheme.ΓSpecIso (.of K)).hom.hom) *
        (((Grassmannian.chartMatrix ι (AffineSpace.toSpecMvPolyIntEquiv _ p_q)).submatrix
          (Fin.cast (by omega : 2 = (r + 1) - (r - 1))) id).map
          (Scheme.ΓSpecIso (.of K)).hom.hom).transpose = 0 := by
  obtain ⟨ιV, pV, hpV, horth⟩ :=
    dualChart_of_centerChart_aux (n := r + 1) (k := r - 1) (m := 2) (by omega) (by omega) rfl V ι p_q
      (by simpa using hp_q)
  refine ⟨ιV, pV, hpV, ?_⟩
  ext i a
  have h := congrFun (congrFun horth i) (Fin.cast (by omega : 2 = (r + 1) - (r - 1)) a)
  simpa [Matrix.mul_apply] using h

private lemma isSimplyBranchedDualPoint_of_mem {K : Type u} [Field K] [CharZero K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding K r)
    (V : KPointOver (Grassmannian.schemeOver.over 2 (r + 1) (Spec (.of K))).hom)
    (hV_mem : V.1 (specFieldPoint K) ∈ SimplyBranched.simplyBranchedDualLocus emb.toLib) :
    IsSimplyBranchedDualPoint emb V := by
  have hV_over : V.1 ≫ (Grassmannian.schemeOver.over 2 (r + 1) (Spec (.of K))).hom =
      Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
    rw [V.2]
    have hid : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) :=
      CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
    rw [hid, Spec.map_id]
  obtain ⟨q, hq, hq_fac, hsb⟩ :=
    SimplyBranched.curveCoverOfDualPoint emb.toLib V.1 hV_over hV_mem
  have hq_mem : q default ∈ SimplyBranched.simplyBranchedLocus emb.toLib :=
    (SimplyBranched.mem_simplyBranchedLocus_iff_point emb.toLib q hq).mpr hsb
  obtain ⟨ι, p_q, M, s, hs_gen, π, hp_q, hM_unit, hM_eq, hs_eq, hπ_toHom, hπ_sb⟩ :=
    centerChartPencil_of_mem_simplyBranchedLocus emb q hq hq_mem
  have hp_q' : p_q ≫ Grassmannian.chart (r - 1) (r + 1) ι =
      V.1 ≫ Grassmannian.schemeOver.toIntegral 2 (r + 1) (Spec (.of K)) ≫
        (SimplyBranched.grassmannianDualIso 2 (r + 1)
          (by have := emb.one_le_rank; omega : 2 ≤ r + 1)).hom := by
    rw [hp_q, hq_fac, Category.assoc, dualGrassmannianIso_toIntegral emb.one_le_rank]
  obtain ⟨ιV, pV, hpV, horth⟩ := dualChart_of_centerChart emb.one_le_rank V.1 ι p_q hp_q'
  have hM_mat : M = ((Grassmannian.chartMatrix ι (AffineSpace.toSpecMvPolyIntEquiv _ p_q)).submatrix
      (Fin.cast (by have := emb.one_le_rank; omega : 2 = (r + 1) - (r - 1))) id).map
      (Scheme.ΓSpecIso (.of K)).hom.hom := by
    ext a j; exact hM_eq a j
  let ιM : Fin 2 ↪ Fin (r + 1) :=
    (Function.Embedding.mk (Fin.cast (by have := emb.one_le_rank; omega : 2 = (r + 1) - (r - 1)))
      (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))).trans ι
  refine ⟨ιV, pV, M, ιM, s, hs_gen, π, hpV, hM_unit, ?_, hs_eq, hπ_toHom, hπ_sb⟩
  rwa [hM_mat]

end Bridges

/-! ## Main Theorem Proofs -/

/-- **Theorem 1.1** (Spencer, arXiv:2607.24454, Theorem 1.1). -/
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
            ∃ t ∈ W, t.1 (specFieldPoint K) ∈ T') := by
  obtain ⟨T, strT, instLFT, t₀, qT, covT, eC, heC_str, heC_cov, T', hT'_sb, hT'_dense⟩ :=
    (SimplyBranched.Deformation.theorem_1_1.{u} p).exists_simplyBranched_family hprojD π.toLib
  exact ⟨T, strT, instLFT, t₀, RelativeSmoothCurve.ofLib qT, RelativeCurveCover.ofLib covT,
    eC, heC_str, heC_cov, T',
    fun t ht => (isSimplyBranched_iff ((RelativeCurveCover.ofLib covT).fibre t.1)).mpr (hT'_sb t ht),
    hT'_dense⟩

/-- **Proposition 1.2** (Spencer, arXiv:2607.24454, Proposition 1.2). -/
theorem proposition_1_2 {p : ℕ} [Fact p.Prime]
    {K : Type u} [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {r : ℕ} (emb : NonDegenerateCurveEmbedding K r) :
    let str₂ := (Grassmannian.schemeOver.over 2 (r + 1) (Spec (.of K))).hom
    ∃ Ω' : Set (Grassmannian.schemeOver 2 (r + 1) (Spec (.of K))),
      IsOpen Ω' ∧ Ω'.Nonempty ∧
      @Dense (KPointOver str₂) (padicTopology str₂)
        { V : KPointOver str₂ | V.1 (specFieldPoint K) ∈ Ω' } ∧
      (∀ V : KPointOver str₂, V.1 (specFieldPoint K) ∈ Ω' →
        IsSimplyBranchedDualPoint emb V) := by
  have _ : CharZero K :=
    charZero_of_injective_algebraMap (RingHom.injective (algebraMap ℚ_[p] K))
  have h12 : SimplyBranched.SimplyBranchedDualLocusDense emb.toLib :=
    SimplyBranched.proposition_1_2 (p := p) emb.toLib
  obtain ⟨hOpen, hNe, hDense, _⟩ := h12
  exact ⟨SimplyBranched.simplyBranchedDualLocus emb.toLib, hOpen, hNe, hDense,
    fun V hV => isSimplyBranchedDualPoint_of_mem emb V hV⟩

/-- **Corollary 1.3** (Spencer, arXiv:2607.24454, Corollary 1.3; conditional on
`SimplyBranchedDegreeTwoReduction`). -/
theorem corollary_1_3 (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (hred : SimplyBranchedDegreeTwoReduction.{u} p ℓ hpℓ)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C : SmoothCurve K} (π : CurveCover K C (projectiveLine K))
    (hdeg : π.deg < p) (hinf : π.isEtaleAtGeomPoint (infinityGeomPoint K)) :
    wildConductorExponent p C ℓ = (w_K p π : ℝ) := by
  rw [wildConductorExponent_eq, w_K_eq]
  exact SimplyBranched.Deformation.corollary_1_3 p ℓ hpℓ hred.toLib π.toLib hdeg
    ((isEtaleAtGeomPoint_iff π (infinityGeomPoint K)).mp hinf)

/-- **Theorem 2.7** (Spencer, arXiv:2607.24454, Theorem 2.7). -/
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
            ∃ t ∈ W, t.1 (specFieldPoint K) ∈ T') := by
  obtain ⟨T, strT, instSm, instGI, t₀, qT, covT, eC, heC_str, heC_cov, T', hT'_sb, hT'_dense⟩ :=
    SimplyBranched.Deformation.theorem_2_7 hprojD π.toLib
  exact ⟨T, strT, instSm, instGI, t₀, RelativeSmoothCurve.ofLib qT, RelativeCurveCover.ofLib covT,
    eC, heC_str, heC_cov, T',
    fun t ht => (isSimplyBranched_iff ((RelativeCurveCover.ofLib covT).fibre t.1)).mpr (hT'_sb t ht),
    hT'_dense⟩

/-- **Proposition 2.8** (Spencer, arXiv:2607.24454, Proposition 2.8). -/
theorem proposition_2_8 {k : Type u} [Field k] {C D : SmoothCurve k}
    (hprojD : Stacks.HProjective.IsHProjective D.str)
    {π : CurveCover k C D} (sys : CompatibleFormalSystem π) :
    ∃ 𝒟_inf : DeformationOver π (powerSeriesAug k),
      ∀ n : ℕ, DeformationOver.Isomorphic
        (𝒟_inf.baseChange (truncToTruncPoly k n) (aug_comp_truncToTruncPoly k n))
        (sys.defAt n) := by
  obtain ⟨𝒟_inf, h𝒟⟩ := SimplyBranched.Deformation.proposition_2_8 hprojD sys.toLib
  refine ⟨DeformationOver.ofLib 𝒟_inf, fun n => (DeformationOver.isomorphic_iff _ _).mpr ?_⟩
  rw [DeformationOver.baseChange_toLib]
  exact h𝒟 n

/-- **Lemma 2.11** (Spencer, arXiv:2607.24454, Lemma 2.11). -/
theorem isOpen_simplyBranched {k : Type u} [Field k] [CharZero k]
    {S : Scheme.{u}} (sStr : S ⟶ Spec (.of k)) [IsLocallyNoetherian S]
    {X D : RelativeSmoothCurve S} (cov : RelativeCurveCover S X D) :
    IsOpen { s : S | (cov.fibre (S.fromSpecResidueField s)).IsSimplyBranched } := by
  have h := SimplyBranched.isOpen_simplyBranched sStr cov.toLib
  convert h using 1
  ext s
  exact isSimplyBranched_iff (cov.fibre (S.fromSpecResidueField s))

/-- **Lemma 3.1** (Spencer, arXiv:2607.24454, Lemma 3.1). -/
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
        q default ∈ Ω ∧ IsSimplyBranchedCenterPoint emb q := by
  obtain ⟨hOpen, hNe, q₀, hq₀, hsb₀⟩ := SimplyBranched.lemma_3_1 emb.toLib
  have hPoint : ∀ (K : Type u) [Field K] [Algebra k K]
      (q : Spec (.of K) ⟶ Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k))),
      q ≫ (Grassmannian.schemeOver.over (r - 1) (r + 1) (Spec (.of k))).hom =
        Spec.map (CommRingCat.ofHom (algebraMap k K)) →
      q default ∈ (SimplyBranched.basePointFreeOpen emb.toLib).ι.base ''
          SimplyBranched.simplyBranchedLocus emb.toLib →
      IsSimplyBranchedCenterPoint emb q := by
    intro K _ _ q hq hq_mem
    have hrange : Set.range q.base ⊆ Set.range (SimplyBranched.basePointFreeOpen emb.toLib).ι.base := by
      rintro _ ⟨w, rfl⟩
      rw [Subsingleton.elim w default]
      exact Set.image_subset_range _ _ hq_mem
    let q' : Spec (.of K) ⟶ (SimplyBranched.basePointFreeOpen emb.toLib).toScheme :=
      IsOpenImmersion.lift (SimplyBranched.basePointFreeOpen emb.toLib).ι q hrange
    have hq'_fac : q' ≫ (SimplyBranched.basePointFreeOpen emb.toLib).ι = q :=
      IsOpenImmersion.lift_fac _ _ _
    have hq'_over : q' ≫ SimplyBranched.basePointFreeOver emb.toLib =
        Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
      change (q' ≫ (SimplyBranched.basePointFreeOpen emb.toLib).ι) ≫ _ = _
      rw [hq'_fac, hq]
    have hq'_mem : q' default ∈ SimplyBranched.simplyBranchedLocus emb.toLib := by
      have heq : (SimplyBranched.basePointFreeOpen emb.toLib).ι.base (q' default) = q default :=
        congrArg (fun f : Spec (.of K) ⟶
          Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k)) => f.base default) hq'_fac
      rw [← heq] at hq_mem
      obtain ⟨w, hw_mem, hw_eq⟩ := hq_mem
      exact ((SimplyBranched.basePointFreeOpen emb.toLib).ι.isOpenEmbedding.injective hw_eq) ▸ hw_mem
    obtain ⟨ι, p, M, s, hs_gen, π, hp, _, hM_eq, hs_eq, hπ_toHom, hπ_sb⟩ :=
      centerChartPencil_of_mem_simplyBranchedLocus emb q' hq'_over hq'_mem
    rw [hq'_fac] at hp
    exact ⟨ι, p, M, s, hs_gen, π, hp, hM_eq, hs_eq, hπ_toHom, hπ_sb⟩
  have hq₀_mem : q₀ default ∈ SimplyBranched.simplyBranchedLocus emb.toLib :=
    (SimplyBranched.mem_simplyBranchedLocus_iff_point emb.toLib q₀ hq₀).mpr hsb₀
  let q₁ := q₀ ≫ (SimplyBranched.basePointFreeOpen emb.toLib).ι
  have hq₁_over : q₁ ≫ (Grassmannian.schemeOver.over (r - 1) (r + 1) (Spec (.of k))).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) := by
    dsimp only [q₁]; rw [Category.assoc]; exact hq₀
  have hq₁_mem : q₁ default ∈ (SimplyBranched.basePointFreeOpen emb.toLib).ι.base ''
      SimplyBranched.simplyBranchedLocus emb.toLib :=
    ⟨q₀ default, hq₀_mem, rfl⟩
  exact ⟨(SimplyBranched.basePointFreeOpen emb.toLib).ι.base ''
      SimplyBranched.simplyBranchedLocus emb.toLib,
    hOpen, hNe, hPoint, q₁, hq₁_over, hq₁_mem,
    hPoint (AlgebraicClosure k) q₁ hq₁_over hq₁_mem⟩

/-- **Proposition 3.2** (Spencer, arXiv:2607.24454, Proposition 3.2). -/
theorem proposition_3_2 {K : Type u} [NontriviallyNormedField K] [CharZero K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding K r) :
    let str₂ := (Grassmannian.schemeOver.over 2 (r + 1) (Spec (.of K))).hom
    ∃ Ω' : Set (Grassmannian.schemeOver 2 (r + 1) (Spec (.of K))),
      IsOpen Ω' ∧ Ω'.Nonempty ∧
      @Dense (KPointOver str₂) (padicTopology str₂)
        { V : KPointOver str₂ | V.1 (specFieldPoint K) ∈ Ω' } ∧
      (∀ V : KPointOver str₂, V.1 (specFieldPoint K) ∈ Ω' →
        IsSimplyBranchedDualPoint emb V) := by
  obtain ⟨hOpen, hNe, hDense, _⟩ := SimplyBranched.proposition_3_2 emb.toLib
  exact ⟨SimplyBranched.simplyBranchedDualLocus emb.toLib, hOpen, hNe, hDense,
    fun V hV => isSimplyBranchedDualPoint_of_mem emb V hV⟩

/-- **Dokchitser–Doris–Muselli–Morgan Theorem 11.3**. -/
theorem ddmm_theorem_11_3 (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (hdeg : π_H.deg = 2) (hinf : π_H.isEtaleAtGeomPoint (infinityGeomPoint K)) (hp : 2 < p) :
    wildConductorExponent p H ℓ = (w_K p π_H : ℝ) := by
  rw [wildConductorExponent_eq, w_K_eq]
  exact SimplyBranched.Conductors.DDMM.ddmm_theorem_11_3 p ℓ hpℓ π_H.toLib hdeg
    ((isEtaleAtGeomPoint_iff π_H (infinityGeomPoint K)).mp hinf) hp

private lemma RelativeSmoothCurve.fibre_toLib {S : Scheme.{u}} (qT : RelativeSmoothCurve S)
    {k : Type u} [Field k] (y : Spec (.of k) ⟶ S) :
    (qT.fibre y).toLib = qT.toLib.fibre y := rfl

/-- **Kisin's `p`-adic local constancy of wild conductors in families**. -/
theorem kisin_local_constancy (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {T : Scheme.{u}} {strT : T ⟶ Spec (.of K)} [LocallyOfFiniteType strT]
    (qT : RelativeSmoothCurve T) (t₀ : KPointOver strT) :
    ∀ᶠ t in @nhds _ (padicTopology strT) t₀,
      wildConductorExponent p (qT.fibre t.1) ℓ =
        wildConductorExponent p (qT.fibre t₀.1) ℓ := by
  have h : ∀ᶠ t in @nhds _ (SimplyBranched.Padic.padicTopology strT) t₀,
      SimplyBranched.WildConductor.wildConductorExponent p (qT.toLib.fibre t.1) ℓ =
        SimplyBranched.WildConductor.wildConductorExponent p (qT.toLib.fibre t₀.1) ℓ :=
    SimplyBranched.Conductors.Kisin.kisin_local_constancy p ℓ hpℓ qT.toLib t₀
  rw [padicTopology_eq]
  exact h.mono fun t ht => by
    rw [wildConductorExponent_eq, wildConductorExponent_eq,
      RelativeSmoothCurve.fibre_toLib, RelativeSmoothCurve.fibre_toLib]
    exact ht

end SimplyBranchedChallenge
