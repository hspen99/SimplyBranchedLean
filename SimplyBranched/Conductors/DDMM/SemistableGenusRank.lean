/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ComponentTrace
public import SimplyBranched.Conductors.DDMM.ProEtaleComparison
public import SimplyBranched.Conductors.DDMM.SemistableSpecialFibreNorm
public import SimplyBranched.Conductors.DDMM.StrictlyHenselianBase
public import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing
public import StacksFrontier.AlgebraicGeometry.Curves.MulticrossNormalization
public import StacksFrontier.AlgebraicGeometry.Curves.MulticrossSingularityCriterion
public import StacksFrontier.AlgebraicGeometry.Curves.Node.Multicross
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.ProperFlatFibreGenus
public import StacksFrontier.AlgebraicGeometry.Variety.DeltaInvariant.BaseChangeDelta
public import StacksFrontier.AlgebraicGeometry.Variety.DeltaInvariant.RingEquivTransport

/-!
# Semistable Model Genus Formula and Étale `H¹` Rank (Conjuncts 1–3)

For a normal semistable model `M : SemistableModel p L H` over `Spec 𝒪_L` (`p ≠ ℓ` primes)
and `n ≥ 1`, this file establishes:

1. **Smooth-curve `etaleH1` freeness, finiteness, and `finrank = 2g`**
   (`etaleH1_smoothCurve_free_finite_finrank`), plus `χ(C, 𝒪_C) = 1 - g(C)`
   (`eulerSum_smoothCurve_eq_one_sub_genus`).
2. **Flatness invariance of `χ(𝒪)`** (`eulerSum_geomBaseChange_eq_eulerSum_specialFibre`):
   `χ(H_{K̄}, 𝒪) = χ(H_L, 𝒪) = χ(X₀, 𝒪)` via `ProperFlatFibreEulerCharacteristic`.
3. **Nodal normalization quotient and genus formula** (`deltaInvariant_specialFibre_stalk_node`,
   `deltaInvariant_specialFibre_stalk_smooth`, `eulerSum_specialFibre_add_cardE_eq_sum`,
   `semistable_genus_formula`, `semistable_etaleH1_free_finite_rank`):
   proves `g(H_{K̄}) = (|E| - |V| + 1) + ∑_v g(C_v)` and Conjuncts 1–3 of
   `semistable_specialization_and_PL_trace`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
open AlgebraicGeometry.C1590Private
open Stacks.AlgebraicGeometry.NormalizationQuotient
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u

/-! ## Section 1: Characteristic Helpers, Smooth Curve `H¹` Rank, and `χ(𝒪) = 1 - g` -/

lemma isUnit_ell_residueAlgCl (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] :
    IsUnit (ℓ : residueAlgCl L) := by
  have _ : CharP (residueAlgCl L) p := charP_residueAlgCl p L
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  have hdvd : p ∣ ℓ := (CharP.cast_eq_zero_iff (residueAlgCl L) p ℓ).mp h0
  exact hpℓ ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).mp hdvd)

lemma isUnit_ell_algCl (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    IsUnit (ℓ : AlgebraicClosure K) := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have _ : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)

lemma nontrivial_zmod_pow_of_prime (ℓ n : ℕ) [Fact ℓ.Prime] (hn : 1 ≤ n) :
    Nontrivial (ZMod (ℓ ^ n)) := by
  have h1 : 1 < ℓ ^ n := one_lt_pow₀ (Fact.out : ℓ.Prime).one_lt (by omega)
  exact ZMod.nontrivial_iff.mpr (by omega)

/-- For any smooth proper curve `C` over an algebraically closed field `k` with `ℓ` invertible
in `k` and `1 ≤ n`, `etaleH1 C.toScheme (ZMod (ℓ ^ n))` is finite and free of rank `2 * genus C.str`. -/
theorem etaleH1_smoothCurve_free_finite_finrank {k : Type u} [Field k] [IsAlgClosed k]
    (C : SmoothCurve k) (ℓ n : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) (hn : 1 ≤ n) :
    Module.Free (ZMod (ℓ ^ n)) (etaleH1 C.toScheme (ZMod (ℓ ^ n))) ∧
    Module.Finite (ZMod (ℓ ^ n)) (etaleH1 C.toScheme (ZMod (ℓ ^ n))) ∧
    Module.finrank (ZMod (ℓ ^ n)) (etaleH1 C.toScheme (ZMod (ℓ ^ n))) =
      2 * AlgebraicGeometry.genus C.str := by
  have _ : IsCurve k C.str := smoothCurve_isCurve C
  have _ : Nontrivial (ZMod (ℓ ^ n)) := nontrivial_zmod_pow_of_prime ℓ n hn
  obtain ⟨e⟩ := etaleH1_linearEquiv_fin_two_mul_genus C.str ℓ n hℓ
  refine ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- For any smooth proper curve `C` over an algebraically closed field `k`,
`χ(C, 𝒪_C) = 1 - g(C)`. -/
theorem eulerSum_smoothCurve_eq_one_sub_genus {k : Type u} [Field k] [IsAlgClosed k]
    (C : SmoothCurve k) :
    eulerSum k C.str (SheafOfModules.unit C.toScheme.ringCatSheaf) =
      1 - (AlgebraicGeometry.genus C.str : ℤ) := by
  have _ : IsIntegral C.toScheme := SimplyBranched.smoothCurve_isIntegral C
  have hdim : topologicalKrullDim C.toScheme ≤ 1 := (smoothCurve_topologicalKrullDim_eq_one C).le
  exact (one_sub_genus_eq_eulerCharacteristic_unit k C.str hdim
    (finrank_globalSections_eq_one k C.str)).symm

/-! ## Section 2: Flatness Invariance of `χ(𝒪)` from `geomBaseChange H` to `M.specialFibre` -/

section FlatnessInvariance

attribute [local instance] HasDerivedCategory.standard

lemma isDiscreteValuationRing_normRingOfIntegers_ext (p : ℕ) [Fact p.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] :
    IsDiscreteValuationRing (normRingOfIntegers L) :=
  isDiscreteValuationRing_normRingOfIntegers p L

/-- Flatness invariance of `χ(𝒪)`: `χ(H_{K̄}, 𝒪) = χ(X₀, 𝒪)` for any semistable model `M`. -/
theorem eulerSum_geomBaseChange_eq_eulerSum_specialFibre (p : ℕ) [Fact p.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (H : SmoothCurve K) (M : SemistableModel p L H) :
    eulerSum (AlgebraicClosure K) (geomBaseChangeSmoothCurve H).str
        (SheafOfModules.unit (geomBaseChange H).ringCatSheaf) =
      eulerSum (residueAlgCl L) (specialFibreStr M)
        (SheafOfModules.unit M.specialFibre.ringCatSheaf) := by
  -- Step 1: `χ(H_{K̄}, 𝒪) = χ(H_L, 𝒪)` over the single-point base `Spec K`
  have hfpH : FinitePresentation H.str :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  have hOH : (SheafOfModules.unit H.toScheme.ringCatSheaf).IsFinitePresentation :=
    Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_unit H.toScheme
  have hflatH : IsFlatOver H.str.toLRSHom.toShHom (SheafOfModules.unit H.toScheme.ringCatSheaf) :=
    isFlatOver_unit_of_flat H.str
  let pKbar : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  let pL : Spec (.of L) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K L))
  have hstr_Kbar : (geomBaseChangeSmoothCurve H).str = pullback.snd H.str pKbar := by
    change (Limits.pullbackSymmetry _ _).symm.hom ≫ pullback.fst pKbar H.str =
      pullback.snd H.str pKbar
    exact Limits.pullbackSymmetry_inv_comp_fst _ _
  have hsq_Kbar : IsPullback (pullback.fst H.str pKbar) (geomBaseChangeSmoothCurve H).str
      H.str pKbar := by
    rw [hstr_Kbar]
    exact IsPullback.of_hasPullback H.str pKbar
  have hsq_L : IsPullback (pullback.fst H.str pL) (pullback.snd H.str pL) H.str pL :=
    IsPullback.of_hasPullback H.str pL
  let ptKbar : Spec (.of (AlgebraicClosure K)) := IsLocalRing.closedPoint (AlgebraicClosure K)
  let ptL : Spec (.of L) := IsLocalRing.closedPoint L
  have hchi_Kbar := chiDerivedFibre_eq_eulerSum H.str hfpH _ hOH hflatH (AlgebraicClosure K)
    pKbar (Y := geomBaseChange H) (pullback.fst H.str pKbar) (geomBaseChangeSmoothCurve H).str
    hsq_Kbar ptKbar
  have hchi_L := chiDerivedFibre_eq_eulerSum H.str hfpH _ hOH hflatH L
    pL (Y := curveBaseChange H L) (pullback.fst H.str pL) (pullback.snd H.str pL) hsq_L ptL
  have hi_Kbar : (Scheme.Modules.pullback (pullback.fst H.str pKbar)).obj
        (SheafOfModules.unit H.toScheme.ringCatSheaf) ≅
      SheafOfModules.unit (geomBaseChange H).ringCatSheaf :=
    Stacks.PullbackAlgebra.pullbackUnitIso (pullback.fst H.str pKbar).toLRSHom.toShHom
  have hi_L : (Scheme.Modules.pullback (pullback.fst H.str pL)).obj
        (SheafOfModules.unit H.toScheme.ringCatSheaf) ≅
      SheafOfModules.unit (curveBaseChange H L).ringCatSheaf :=
    Stacks.PullbackAlgebra.pullbackUnitIso (pullback.fst H.str pL).toLRSHom.toShHom
  have hchi_Kbar' := hchi_Kbar.trans
    (eulerSum_congr (AlgebraicClosure K) (Y := geomBaseChange H)
      (geomBaseChangeSmoothCurve H).str hi_Kbar)
  have hchi_L' := hchi_L.trans
    (eulerSum_congr L (Y := curveBaseChange H L) (pullback.snd H.str pL) hi_L)
  have hptK_eq : pKbar.base ptKbar = pL.base ptL := Subsingleton.elim _ _
  have hstep1 : eulerSum (AlgebraicClosure K) (geomBaseChangeSmoothCurve H).str
        (SheafOfModules.unit (geomBaseChange H).ringCatSheaf) =
      eulerSum L (pullback.snd H.str pL) (SheafOfModules.unit (curveBaseChange H L).ringCatSheaf) := by
    rw [hptK_eq] at hchi_Kbar'
    exact hchi_Kbar'.symm.trans hchi_L'
  -- Step 2: `χ(H_L, 𝒪) = χ(X₀, 𝒪)` over the connected DVR base `Spec 𝒪_L`
  have _ : IsDiscreteValuationRing (normRingOfIntegers L) :=
    isDiscreteValuationRing_normRingOfIntegers_ext p L
  have _ : IsNoetherianRing (normRingOfIntegers L) := inferInstance
  have _ : IsLocallyNoetherian (Spec (.of (normRingOfIntegers L))) := inferInstance
  have _ : IsProper M.model.str := M.model.proper
  have _ : Flat M.model.str := M.model.flat
  have hfpM : FinitePresentation M.model.str :=
    ⟨LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance,
      inferInstance, inferInstance⟩
  have hOM : (SheafOfModules.unit M.model.ℋ.ringCatSheaf).IsFinitePresentation :=
    Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_unit M.model.ℋ
  have hflatM : IsFlatOver M.model.str.toLRSHom.toShHom
      (SheafOfModules.unit M.model.ℋ.ringCatSheaf) :=
    isFlatOver_unit_of_flat M.model.str
  let pGen : Spec (.of L) ⟶ Spec (.of (normRingOfIntegers L)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))
  let qGen : curveBaseChange H L ⟶ M.model.ℋ :=
    M.model.genericIso.inv ≫ pullback.fst M.model.str pGen
  have hsq_gen : IsPullback qGen (pullback.snd H.str pL) M.model.str pGen := by
    have hpb0 : IsPullback (pullback.fst M.model.str pGen) (pullback.snd M.model.str pGen)
        M.model.str pGen := IsPullback.of_hasPullback M.model.str pGen
    have hfst : M.model.genericIso.hom ≫ qGen = pullback.fst M.model.str pGen := by
      dsimp only [qGen]; rw [Iso.hom_inv_id_assoc]
    have hsnd : M.model.genericIso.hom ≫ pullback.snd H.str pL = pullback.snd M.model.str pGen :=
      M.model.genericIso_over
    exact IsPullback.of_iso hpb0 M.model.genericIso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.comp_id]; exact hfst.symm)
      (by simp only [Iso.refl_hom, Category.comp_id]; exact hsnd.symm)
      (by simp) (by simp)
  have hsq_spec : IsPullback (pullback.fst M.model.str (closedPointMorph L))
      (specialFibreStr M) M.model.str (closedPointMorph L) :=
    IsPullback.of_hasPullback M.model.str (closedPointMorph L)
  let ptSpec : Spec (.of (residueAlgCl L)) := IsLocalRing.closedPoint (residueAlgCl L)
  have hchi_gen := chiDerivedFibre_eq_eulerSum M.model.str hfpM _ hOM hflatM L
    pGen qGen (pullback.snd H.str pL) hsq_gen ptL
  have hchi_spec := chiDerivedFibre_eq_eulerSum M.model.str hfpM _ hOM hflatM (residueAlgCl L)
    (closedPointMorph L) (pullback.fst M.model.str (closedPointMorph L)) (specialFibreStr M)
    hsq_spec ptSpec
  have hi_gen : (Scheme.Modules.pullback qGen).obj
        (SheafOfModules.unit M.model.ℋ.ringCatSheaf) ≅
      SheafOfModules.unit (curveBaseChange H L).ringCatSheaf :=
    Stacks.PullbackAlgebra.pullbackUnitIso qGen.toLRSHom.toShHom
  have hi_spec : (Scheme.Modules.pullback (pullback.fst M.model.str (closedPointMorph L))).obj
        (SheafOfModules.unit M.model.ℋ.ringCatSheaf) ≅
      SheafOfModules.unit M.specialFibre.ringCatSheaf :=
    Stacks.PullbackAlgebra.pullbackUnitIso
      (pullback.fst M.model.str (closedPointMorph L)).toLRSHom.toShHom
  have hchi_gen' := hchi_gen.trans (eulerSum_congr L (pullback.snd H.str pL) hi_gen)
  have hchi_spec' := hchi_spec.trans (eulerSum_congr (residueAlgCl L) (specialFibreStr M) hi_spec)
  have hlc := isLocallyConstant_chiDerivedFibre_unit M.model.str hfpM
  have _ : IsDomain (normRingOfIntegers L) := inferInstance
  have _ : IrreducibleSpace (Spec (.of (normRingOfIntegers L))) := inferInstance
  have _ : ConnectedSpace (Spec (.of (normRingOfIntegers L))) := inferInstance
  have hconst : DerivedFibreBetti.chiDerivedFibre (Spec (.of (normRingOfIntegers L)))
        (derivedPushforwardModule M.model.str (SheafOfModules.unit M.model.ℋ.ringCatSheaf))
        (isPseudoCoherent_derivedPushforwardModule_unit M.model.str hfpM) (pGen.base ptL) =
      DerivedFibreBetti.chiDerivedFibre (Spec (.of (normRingOfIntegers L)))
        (derivedPushforwardModule M.model.str (SheafOfModules.unit M.model.ℋ.ringCatSheaf))
        (isPseudoCoherent_derivedPushforwardModule_unit M.model.str hfpM)
        ((closedPointMorph L).base ptSpec) :=
    hlc.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
  exact hstep1.trans (hchi_gen'.symm.trans (hconst.trans hchi_spec'))

end FlatnessInvariance

/-! ## Section 3: Nodal Normalization Quotient, Genus Formula, and Conjuncts 1–3 -/

section NodalEulerCharacteristic

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

/-- At every node `x = (M.norm.nodeIso e).1`, the local ring `𝒪_{X₀, x}` has Krull dimension `1`
and delta invariant `1`. -/
lemma deltaInvariant_specialFibre_stalk_node (M : SemistableModel p L H) (e : M.graph.E) :
    Ring.deltaInvariant (M.specialFibre.presheaf.stalk (M.norm.nodeIso e).1) = 1 := by
  let X₀ := M.specialFibre
  let x : X₀ := (M.norm.nodeIso e).1
  have _ : IsReduced X₀ := M.norm.reduced_X₀
  have _ : _root_.IsReduced (X₀.presheaf.stalk x) := isReduced_stalk_of_isReduced X₀ x
  have hNag : IsNagataRing (X₀.presheaf.stalk x) :=
    isNagataRing_stalk_of_locallyOfFiniteType (residueAlgCl L) (specialFibreStr M) x
  have hdim_le : ringKrullDim (X₀.presheaf.stalk x) ≤ 1 :=
    le_of_le_of_eq (AlgebraicGeometry.ringKrullDim_stalk_le_topologicalKrullDim x)
      (topologicalKrullDim_specialFibre_eq_one M)
  have hdim_ne0 : ringKrullDim (X₀.presheaf.stalk x) ≠ 0 := by
    intro h0
    let _ : Ring.KrullDimLE 0 (X₀.presheaf.stalk x) :=
      ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr h0
    have hF : IsField (X₀.presheaf.stalk x) :=
      Ring.KrullDimLE.isField_of_isReduced (R := X₀.presheaf.stalk x)
    have hbotP : ∀ P : PrimeSpectrum (X₀.presheaf.stalk x), P.asIdeal = ⊥ := fun P =>
      eq_bot_iff.mpr fun a ha => by
        by_contra ha0
        obtain ⟨b, hb⟩ := hF.mul_inv_cancel ha0
        exact P.isPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem _ ha ⟨⟨a, b, hb, (mul_comm b a).trans hb⟩, rfl⟩)
    have _ : Subsingleton (Spec (X₀.presheaf.stalk x)) :=
      ⟨fun P Q => PrimeSpectrum.ext ((hbotP P).trans (hbotP Q).symm)⟩
    let v := M.graph.src e
    let q := M.norm.p_src e
    have _ : IsIntegral (M.graph.C v).toScheme := SimplyBranched.smoothCurve_isIntegral (M.graph.C v)
    let η := genericPoint (M.graph.C v).toScheme
    have hηq : η ⤳ q := (genericPoint_spec (M.graph.C v).toScheme).specializes (Set.mem_univ q)
    have hνq : (M.norm.ν_v v).base q = x :=
      (M.norm.ν_node_fiber e v q).mpr (Or.inl rfl)
    have hsp : (M.norm.ν_v v).base η ⤳ x := hνq ▸ hηq.map (M.norm.ν_v v).continuous
    have hspec_eq : (M.norm.ν_v v).base η = x := by
      let pt₀ : Spec (X₀.presheaf.stalk ((M.norm.ν_v v).base η)) :=
        IsLocalRing.closedPoint (X₀.presheaf.stalk ((M.norm.ν_v v).base η))
      let pt₁ : Spec (X₀.presheaf.stalk x) :=
        IsLocalRing.closedPoint (X₀.presheaf.stalk x)
      have hpt : (Spec.map (X₀.presheaf.stalkSpecializes hsp)).base pt₀ = pt₁ :=
        Subsingleton.elim _ _
      calc (M.norm.ν_v v).base η
          = (X₀.fromSpecStalk ((M.norm.ν_v v).base η)).base pt₀ :=
            (X₀.fromSpecStalk_closedPoint (x := (M.norm.ν_v v).base η)).symm
        _ = (Spec.map (X₀.presheaf.stalkSpecializes hsp) ≫ X₀.fromSpecStalk x).base pt₀ :=
            congrArg (fun φ : Spec (X₀.presheaf.stalk ((M.norm.ν_v v).base η)) ⟶ X₀ => φ.base pt₀)
              (Scheme.SpecMap_stalkSpecializes_fromSpecStalk hsp).symm
        _ = (X₀.fromSpecStalk x).base ((Spec.map (X₀.presheaf.stalkSpecializes hsp)).base pt₀) :=
            rfl
        _ = (X₀.fromSpecStalk x).base pt₁ := congrArg (X₀.fromSpecStalk x).base hpt
        _ = x := X₀.fromSpecStalk_closedPoint (x := x)
    have _ : IsIntegralHom (M.norm.ν_v v) := inferInstance
    have hη_eq_q : η = q :=
      eq_of_specializes_of_base_eq_of_isIntegralHom (M.norm.ν_v v) hηq (hspec_eq.trans hνq.symm)
    have hcl_η : IsClosed ({genericPoint (M.graph.C v).toScheme} : Set (M.graph.C v).toScheme) := by
      change IsClosed ({η} : Set (M.graph.C v).toScheme)
      rw [hη_eq_q]
      exact p_src_isClosed M e
    exact genericPoint_not_isClosed_component M v hcl_η
  have hdim : ringKrullDim (X₀.presheaf.stalk x) = 1 := by
    have hbot : ringKrullDim (X₀.presheaf.stalk x) ≠ ⊥ := fun h => by
      simpa [h] using (ringKrullDim_nonneg_of_nontrivial (R := X₀.presheaf.stalk x))
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hbot
    rw [← hd] at hdim_le hdim_ne0 ⊢
    have hd1 : d ≤ 1 := by exact_mod_cast hdim_le
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hd1)
    rw [← hn] at hd1 hdim_ne0 ⊢
    have hn1 : n ≤ 1 := by exact_mod_cast hd1
    have hn0 : n ≠ 0 := fun h => hdim_ne0 (by simp [h])
    have hneq : n = 1 := by omega
    simp [hneq]
  obtain ⟨e_node⟩ := (M.norm.nodeIso e).2
  let e_mc : AdicCompletion (IsLocalRing.maximalIdeal (X₀.presheaf.stalk x))
      (X₀.presheaf.stalk x) ≃+* ↥(Stacks.Curves.multicross (residueAlgCl L) 2) :=
    e_node.trans (Stacks.Curves.quotientAlgEquivMulticross (k := residueAlgCl L)).toRingEquiv
  rw [← Stacks.Curves.deltaInvariant_adicCompletion_maximalIdeal (X₀.presheaf.stalk x) hNag hdim,
    Ring.deltaInvariant_eq_of_ringEquiv _ _ e_mc,
    Stacks.Curves.deltaInvariant_multicross]

/-- At every non-nodal point `x : M.specialFibre`, the delta invariant of `𝒪_{X₀, x}` is `0`. -/
lemma deltaInvariant_specialFibre_stalk_smooth (M : SemistableModel p L H)
    (x : M.specialFibre) (hx : ∀ e : M.graph.E, x ≠ (M.norm.nodeIso e).1) :
    Ring.deltaInvariant (M.specialFibre.presheaf.stalk x) = 0 := by
  let F : M.graph.V → Scheme.{u} := fun w => (M.graph.C w).toScheme
  let ν : (∐ F : Scheme.{u}) ⟶ M.specialFibre := Limits.Sigma.desc M.norm.ν_v
  obtain ⟨⟨q, hqx, _⟩, hiso⟩ := M.norm.ν_smooth_iso x hx
  let y : (∐ F : Scheme.{u}) := (Limits.Sigma.ι F q.1).base q.2
  have _ : IsIso (ν.stalkMap y) := hiso q hqx
  have hνq : ν y = x := by
    change ν ((Limits.Sigma.ι F q.1) q.2) = x
    rw [← Scheme.Hom.comp_apply, Limits.Sigma.ι_comp_desc]
    exact hqx
  have _ : IsNormal (∐ F : Scheme.{u}) := isNormal_componentsCoprod M
  have _ : IsDomain ((∐ F : Scheme.{u}).presheaf.stalk y) :=
    IsNormal.stalk_isDomain _
  have _ : IsIntegrallyClosed ((∐ F : Scheme.{u}).presheaf.stalk y) :=
    IsNormal.stalk_normal _
  let e_stalk : M.specialFibre.presheaf.stalk x ≃+*
      (∐ F : Scheme.{u}).presheaf.stalk y :=
    (M.specialFibre.presheaf.stalkCongr (Inseparable.of_eq hνq.symm) ≪≫
      asIso (ν.stalkMap y)).commRingCatIsoToRingEquiv
  rw [Ring.deltaInvariant_eq_of_ringEquiv _ _ e_stalk]
  exact Ring.deltaInvariant_eq_zero_of_isIntegrallyClosed _

/-- The support of the normalization quotient `ν_* 𝒪_{X₀^ν} / 𝒪_{X₀}` is precisely the set of
nodes, hence has topological Krull dimension `≤ 0`. -/
private lemma supp_normalizationQuotient_specialFibre (M : SemistableModel p L H)
    (hX₀ : ∀ U : M.specialFibre.Opens, IsCompact (U : Set M.specialFibre) →
      (irreducibleComponents U).Finite) :
    _root_.SheafOfModules.supp (normalizationQuotient M.specialFibre hX₀) =
        Set.range (fun e : M.graph.E => (M.norm.nodeIso e).1) ∧
      topologicalKrullDim
        (_root_.SheafOfModules.supp (normalizationQuotient M.specialFibre hX₀)) ≤ 0 := by
  have _ : IsReduced M.specialFibre := M.norm.reduced_X₀
  have hsupp : _root_.SheafOfModules.supp (normalizationQuotient M.specialFibre hX₀) =
      Set.range (fun e : M.graph.E => (M.norm.nodeIso e).1) := by
    ext x
    refine (_root_.SheafOfModules.mem_supp_iff_nontrivial_stalk _ x).trans ?_
    change Nontrivial (normalizationQuotientStalk M.specialFibre hX₀ x) ↔ _
    have hlen := length_normalizationQuotientStalk M.specialFibre hX₀ x
    constructor
    · intro hnt
      by_contra hnot
      have hne : ∀ e : M.graph.E, x ≠ (M.norm.nodeIso e).1 := fun e heq =>
        hnot ⟨e, heq.symm⟩
      rw [deltaInvariant_specialFibre_stalk_smooth M x hne] at hlen
      have hsub : Subsingleton (normalizationQuotientStalk M.specialFibre hX₀ x) :=
        Module.length_eq_zero_iff.mp hlen
      exact not_subsingleton_iff_nontrivial.mpr hnt hsub
    · rintro ⟨e, rfl⟩
      rw [deltaInvariant_specialFibre_stalk_node M e] at hlen
      exact not_subsingleton_iff_nontrivial.mp fun hsub => by
        have h0 : Module.length (M.specialFibre.presheaf.stalk (M.norm.nodeIso e).1)
            (normalizationQuotientStalk M.specialFibre hX₀ (M.norm.nodeIso e).1) = 0 :=
          Module.length_eq_zero_iff.mpr hsub
        rw [h0] at hlen
        exact zero_ne_one hlen
  refine ⟨hsupp, ?_⟩
  have hdisc :
      DiscreteTopology ↥(_root_.SheafOfModules.supp (normalizationQuotient M.specialFibre hX₀)) := by
    rw [discreteTopology_iff_forall_isClosed]
    intro s
    have hs_fin : (Subtype.val '' s : Set M.specialFibre).Finite := by
      refine (Set.finite_range (fun e : M.graph.E => (M.norm.nodeIso e).1)).subset ?_
      rintro _ ⟨⟨x, hx⟩, _, rfl⟩
      exact hsupp ▸ hx
    have hs_cl : IsClosed (Subtype.val '' s : Set M.specialFibre) := by
      rw [← Set.biUnion_of_singleton (Subtype.val '' s)]
      refine hs_fin.isClosed_biUnion fun y hy => ?_
      obtain ⟨⟨x, hx⟩, _, rfl⟩ := hy
      obtain ⟨e, rfl⟩ := hsupp ▸ hx
      exact node_isClosed M e
    have hpre : Subtype.val ⁻¹' (Subtype.val '' s : Set M.specialFibre) = s :=
      Set.preimage_image_eq s Subtype.val_injective
    rw [← hpre]
    exact hs_cl.preimage continuous_subtype_val
  exact topologicalKrullDim_zero_of_discreteTopology _

/-- At every node of `M.specialFibre`, the stalk of the normalization quotient is
`1`-dimensional over `k̄`. -/
private lemma finrank_normalizationQuotientStalk_specialFibre_node (M : SemistableModel p L H)
    (hX₀ : ∀ U : M.specialFibre.Opens, IsCompact (U : Set M.specialFibre) →
      (irreducibleComponents U).Finite)
    (x : M.specialFibre) (hx : ∃ e : M.graph.E, (M.norm.nodeIso e).1 = x) :
    Module.finrank (residueAlgCl L)
      ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of (residueAlgCl L))).inv ≫
        (specialFibreStr M).appLE ⊤ ⊤ (by simp) ≫
        M.specialFibre.presheaf.germ ⊤ x trivial).hom).obj
        (OXModule.stalk (normalizationQuotient M.specialFibre hX₀) x)) = 1 := by
  obtain ⟨e, rfl⟩ := hx
  let k := residueAlgCl L
  let X₀ := M.specialFibre
  let f₀ : X₀ ⟶ Spec (.of k) := specialFibreStr M
  have _ : IsReduced X₀ := M.norm.reduced_X₀
  have _ : IsProper M.model.str := M.model.proper
  have _ : LocallyOfFiniteType f₀ := inferInstance
  set y : X₀ := (M.norm.nodeIso e).1
  set A := X₀.presheaf.stalk y
  set Qy := normalizationQuotientStalk X₀ hX₀ y
  have hφ_top : ((Scheme.ΓSpecIso (.of k)).inv ≫ f₀.appLE ⊤ ⊤ (by simp) ≫
      X₀.presheaf.germ ⊤ y trivial).hom =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f₀.appTop ≫
        X₀.presheaf.germ ⊤ y trivial).hom :=
    congrArg (fun t => ((Scheme.ΓSpecIso (.of k)).inv ≫ t ≫
      X₀.presheaf.germ ⊤ y trivial).hom) (appLE_top_top_eq_appTop f₀ (by simp))
  change Module.finrank k ((ModuleCat.restrictScalars _).obj Qy) = 1
  rw [congrArg (fun ψ : k →+* A =>
    Module.finrank k ((ModuleCat.restrictScalars ψ).obj Qy)) hφ_top]
  set φ : k →+* A := ((Scheme.ΓSpecIso (.of k)).inv ≫ f₀.appTop ≫
    X₀.presheaf.germ ⊤ y trivial).hom
  let _ : Algebra k A := φ.toAlgebra
  let _ : Module k Qy := Module.compHom Qy φ
  have _ : IsScalarTower k A Qy := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have _ : IsLocalHom (algebraMap k A) :=
    ⟨fun a ha => by
      rcases eq_or_ne a 0 with rfl | h
      · rw [map_zero] at ha; exact absurd ha not_isUnit_zero
      · exact isUnit_iff_ne_zero.2 h⟩
  have hlen := IsLocalRing.length_restrictScalars (A := k) (B := A) (M := Qy)
  have hδ : Module.length A Qy = 1 :=
    (length_normalizationQuotientStalk X₀ hX₀ y).trans (deltaInvariant_specialFibre_stalk_node M e)
  have hκ : Module.length k (IsLocalRing.ResidueField A) = 1 := by
    let _ : Algebra k (X₀.residueField y) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f₀.appTop ≫ X₀.Γevaluation y).hom.toAlgebra
    have h1 := finrank_residueField_of_isClosed f₀ y (node_isClosed M e)
    have _ : Module.Finite k (X₀.residueField y) := Module.finite_of_finrank_eq_succ h1
    have eRes : X₀.residueField y ≃ₗ[k] IsLocalRing.ResidueField A :=
      { AddEquiv.refl _ with map_smul' := fun _ _ => rfl }
    rw [← eRes.length_eq, Module.length_eq_finrank, h1]
    rfl
  rw [← Module.length_eq_of_surjective (S := k) (R := IsLocalRing.ResidueField k)
    (M := IsLocalRing.ResidueField A) IsLocalRing.residue_surjective, hδ, hκ, one_mul] at hlen
  have hfin : Module.Finite k Qy := by
    have hfl : IsFiniteLength k Qy :=
      Module.length_ne_top_iff.mp (by rw [hlen]; exact ENat.one_ne_top)
    have _ := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
    exact Module.IsNoetherian.finite k Qy
  have eMod : ((ModuleCat.restrictScalars φ).obj Qy) ≃ₗ[k] Qy :=
    { AddEquiv.refl _ with map_smul' := fun _ _ => rfl }
  rw [eMod.finrank_eq]
  have hlf := Module.length_eq_finrank k Qy
  rw [hlen] at hlf
  exact_mod_cast hlf.symm

/-- The Euler characteristic of the normalization quotient `ν_* 𝒪_{X₀^ν} / 𝒪_{X₀}` equals `|E|`. -/
private lemma eulerSum_normalizationQuotient_specialFibre (M : SemistableModel p L H)
    (hX₀ : ∀ U : M.specialFibre.Opens, IsCompact (U : Set M.specialFibre) →
      (irreducibleComponents U).Finite)
    (hQcoh : (normalizationQuotient M.specialFibre hX₀).IsCoherent) :
    (∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
      (Module.finrank (residueAlgCl L)
        (cohomologyOverField (residueAlgCl L) (specialFibreStr M)
          (normalizationQuotient M.specialFibre hX₀) n) : ℤ)) =
      (Fintype.card M.graph.E : ℤ) := by
  classical
  have _ : IsProper M.model.str := M.model.proper
  have _ : IsProper (specialFibreStr M) := inferInstance
  have hdim : topologicalKrullDim M.specialFibre ≤ 1 := (topologicalKrullDim_specialFibre_eq_one M).le
  obtain ⟨hsupp, hQsupp⟩ := supp_normalizationQuotient_specialFibre M hX₀
  have h1Q : Module.finrank (residueAlgCl L)
      (cohomologyOverField (residueAlgCl L) (specialFibreStr M)
        (normalizationQuotient M.specialFibre hX₀) 1) = 0 := by
    have _ := ModuleCat.subsingleton_of_isZero
      (@isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero (residueAlgCl L) _
        M.specialFibre (specialFibreStr M) _ _ hQcoh hQsupp 1 Nat.one_pos)
    exact Module.finrank_zero_of_subsingleton
  have hQ0 : Module.finrank (residueAlgCl L)
      (cohomologyOverField (residueAlgCl L) (specialFibreStr M)
        (normalizationQuotient M.specialFibre hX₀) 0) = Fintype.card M.graph.E := by
    let _ : Fintype ↥(_root_.SheafOfModules.supp (normalizationQuotient M.specialFibre hX₀)) :=
      (finite_supp_of_supp_le_zero (residueAlgCl L) (specialFibreStr M) _ hQsupp).fintype
    rw [@finrank_cohomologyOverField_zero_eq_sum_finrank_stalk (residueAlgCl L) _
      M.specialFibre (specialFibreStr M) _ _ hQcoh hQsupp]
    rw [Finset.sum_congr rfl fun x _ =>
        finrank_normalizationQuotientStalk_specialFibre_node M hX₀ x.1
          ((Set.ext_iff.mp hsupp x.1).mp x.2),
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
    have hinj : Function.Injective (fun e : M.graph.E => (M.norm.nodeIso e).1) :=
      fun e₁ e₂ h => M.norm.nodeIso.injective (Subtype.ext h)
    let eSupp : M.graph.E ≃
        ↥(_root_.SheafOfModules.supp (normalizationQuotient M.specialFibre hX₀)) :=
      (Equiv.ofInjective (fun e : M.graph.E => (M.norm.nodeIso e).1) hinj).trans
        (Set.equivOfEq hsupp.symm)
    exact (Fintype.card_congr eSupp).symm
  rw [finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero (residueAlgCl L)
      (specialFibreStr M) _
      (fun m hm => isZero_cohomologyOverField_two_le (residueAlgCl L) (specialFibreStr M)
        hdim _ m hm),
    hQ0, h1Q]
  simp

/-- The Euler characteristic of `(ν_can)_* 𝒪_{X₀^ν}` equals `∑_v χ(C_v, 𝒪_{C_v})`. -/
private lemma eulerSum_normalizationPushforward_specialFibre (M : SemistableModel p L H)
    (hX₀ : ∀ U : M.specialFibre.Opens, IsCompact (U : Set M.specialFibre) →
      (irreducibleComponents U).Finite) :
    (∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
      (Module.finrank (residueAlgCl L) (cohomologyOverField (residueAlgCl L) (specialFibreStr M)
        ((Scheme.Modules.pushforward (M.specialFibre.normalization hX₀)).obj
          (SheafOfModules.unit (M.specialFibre.normalizationScheme hX₀).ringCatSheaf)) n) : ℤ)) =
      ∑ v : M.graph.V,
        eulerSum (residueAlgCl L) (M.graph.C v).str
          (SheafOfModules.unit (M.graph.C v).toScheme.ringCatSheaf) := by
  let k := residueAlgCl L
  let X₀ := M.specialFibre
  let f₀ : X₀ ⟶ Spec (.of k) := specialFibreStr M
  let F : M.graph.V → Scheme.{u} := fun v => (M.graph.C v).toScheme
  let ν : (∐ F : Scheme.{u}) ⟶ X₀ := Limits.Sigma.desc M.norm.ν_v
  have _ : IsReduced X₀ := M.norm.reduced_X₀
  have _ : IsProper M.model.str := M.model.proper
  have _ : LocallyOfFiniteType f₀ := inferInstance
  have _ : IsFinite (X₀.normalization hX₀) := isFinite_normalizationOverField k f₀
  obtain ⟨e_norm, he_norm⟩ := exists_normalizationScheme_iso_components M
  have hstr_norm : X₀.normalization hX₀ ≫ f₀ =
      e_norm.hom ≫ Limits.Sigma.desc (fun v : M.graph.V => (M.graph.C v).str) := by
    have hνf : ν ≫ f₀ = Limits.Sigma.desc (fun v : M.graph.V => (M.graph.C v).str) := by
      apply Limits.Sigma.hom_ext; intro v
      rw [Limits.Sigma.ι_comp_desc_assoc, M.norm.ν_v_over, Limits.Sigma.ι_comp_desc]
    dsimp only [X₀]
    rw [← he_norm, Category.assoc, hνf]
  have hP_eq : (∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
      (Module.finrank k (cohomologyOverField k f₀
        ((Scheme.Modules.pushforward (X₀.normalization hX₀)).obj
          (SheafOfModules.unit (X₀.normalizationScheme hX₀).ringCatSheaf)) n) : ℤ)) =
      eulerSum k (Limits.Sigma.desc fun v : M.graph.V => (M.graph.C v).str)
        (SheafOfModules.unit (∐ F : Scheme.{u}).ringCatSheaf) := by
    refine finsum_congr fun n => ?_
    congr 1; congr 1
    have h1 := (finrank_cohomologyOverField_pushforward_of_isAffineHom k
      (X₀.normalization hX₀) f₀
      (SheafOfModules.unit (X₀.normalizationScheme hX₀).ringCatSheaf) n).symm
    rw [hstr_norm] at h1
    have h2 := finrank_cohomologyOverField_pushforward_of_isAffineHom k e_norm.hom
      (Limits.Sigma.desc fun v : M.graph.V => (M.graph.C v).str)
      (SheafOfModules.unit (X₀.normalizationScheme hX₀).ringCatSheaf) n
    have _ : IsIso (SheafOfModules.unitToPushforwardObjUnit e_norm.hom.toRingCatSheafHom) :=
      isIso_unitToPushforwardObjUnit_of_iso e_norm
    have h3 : Module.finrank k
        (cohomologyOverField k (Limits.Sigma.desc fun v : M.graph.V => (M.graph.C v).str)
          ((Scheme.Modules.pushforward e_norm.hom).obj
            (SheafOfModules.unit (X₀.normalizationScheme hX₀).ringCatSheaf)) n) =
        Module.finrank k
          (cohomologyOverField k (Limits.Sigma.desc fun v : M.graph.V => (M.graph.C v).str)
            (SheafOfModules.unit (∐ F : Scheme.{u}).ringCatSheaf) n) :=
      ((ModuleCat.restrictScalars
        ((Scheme.ΓSpecIso (.of k)).inv ≫
          (Limits.Sigma.desc fun v : M.graph.V => (M.graph.C v).str).appLE ⊤ ⊤ (by simp)).hom).mapIso
          (((SheafOfModules.evaluation (∐ F : Scheme.{u}).ringCatSheaf (op ⊤)).rightDerived n).mapIso
            (asIso (SheafOfModules.unitToPushforwardObjUnit e_norm.hom.toRingCatSheafHom)).symm)).toLinearEquiv.finrank_eq
    exact h1.trans (h2.trans h3)
  exact hP_eq.trans (eulerSum_components_eq_sum M)

/-- The normalization Euler characteristic relation on `X₀`:
`χ(X₀, 𝒪_{X₀}) + |E| = ∑_v χ(C_v, 𝒪_{C_v})`. -/
theorem eulerSum_specialFibre_add_cardE_eq_sum (M : SemistableModel p L H) :
    eulerSum (residueAlgCl L) (specialFibreStr M)
        (SheafOfModules.unit M.specialFibre.ringCatSheaf) +
        (Fintype.card M.graph.E : ℤ) =
      ∑ v : M.graph.V,
        eulerSum (residueAlgCl L) (M.graph.C v).str
          (SheafOfModules.unit (M.graph.C v).toScheme.ringCatSheaf) := by
  let k := residueAlgCl L
  let X₀ := M.specialFibre
  let f₀ : X₀ ⟶ Spec (.of k) := specialFibreStr M
  have _ : IsReduced X₀ := M.norm.reduced_X₀
  have _ : IsProper M.model.str := M.model.proper
  have _ : IsProper f₀ := inferInstance
  have _ : LocallyOfFiniteType f₀ := inferInstance
  have _ : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian f₀
  have hX₀ := finite_irreducibleComponents_of_locallyOfFiniteType k f₀
  have _ : IsFinite (X₀.normalization hX₀) := isFinite_normalizationOverField k f₀
  have _ : IsLocallyNoetherian (X₀.normalizationScheme hX₀) :=
    LocallyOfFiniteType.isLocallyNoetherian (X₀.normalization hX₀ ≫ f₀)
  have hdim : topologicalKrullDim X₀ ≤ 1 := (topologicalKrullDim_specialFibre_eq_one M).le
  have hOX : (SheafOfModules.unit X₀.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k f₀
  have _ : (SheafOfModules.unit (X₀.normalizationScheme hX₀).ringCatSheaf).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isQuasicoherent_unit
  have _ : (SheafOfModules.unit (X₀.normalizationScheme hX₀).ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  have hP : SheafOfModules.IsCoherent ((Scheme.Modules.pushforward (X₀.normalization hX₀)).obj
      (SheafOfModules.unit (X₀.normalizationScheme hX₀).ringCatSheaf)) :=
    Stacks.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite _ _
  have hQcoh : (normalizationQuotient X₀ hX₀).IsCoherent :=
    @AlgebraicGeometry.isCoherent_cokernel X₀ _ _ _ hOX hP (normalizationModuleMap X₀ hX₀)
  have hS : (ShortComplex.cokernelSequence (normalizationModuleMap X₀ hX₀)).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := mono_normalizationModuleMap X₀ hX₀ }
  have hvan : ∀ (G : X₀.Modules) (m : ℕ), 2 ≤ m → IsZero (cohomologyOverField k f₀ G m) :=
    fun G m hm => isZero_cohomologyOverField_two_le k f₀ hdim G m hm
  have hsum := finsum_alternating_finrank_cohomologyOverField_add_of_shortExact_of_outer k f₀ hS 2
    (fun n _ => @finiteDimensional_cohomologyOverField_of_isProper k _ X₀ f₀ _ _ hOX n)
    (fun n _ => @finiteDimensional_cohomologyOverField_of_isProper k _ X₀ f₀ _ _ hQcoh n)
    (hvan _) (hvan _)
  have hchiQ := eulerSum_normalizationQuotient_specialFibre M hX₀ hQcoh
  have hP_sum := eulerSum_normalizationPushforward_specialFibre M hX₀
  have hsum' :
      (∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
        (Module.finrank (residueAlgCl L) (cohomologyOverField (residueAlgCl L) (specialFibreStr M)
          ((Scheme.Modules.pushforward (M.specialFibre.normalization hX₀)).obj
            (SheafOfModules.unit (M.specialFibre.normalizationScheme hX₀).ringCatSheaf)) n) : ℤ)) =
      eulerSum (residueAlgCl L) (specialFibreStr M)
          (SheafOfModules.unit M.specialFibre.ringCatSheaf) +
        (∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
          (Module.finrank (residueAlgCl L) (cohomologyOverField (residueAlgCl L) (specialFibreStr M)
            (normalizationQuotient M.specialFibre hX₀) n) : ℤ)) :=
    hsum
  rw [hchiQ, hP_sum] at hsum'
  exact hsum'.symm

end NodalEulerCharacteristic

/-- **Semistable arithmetic genus formula**:
`g(H_{K̄}) = (|E| - |V| + 1) + ∑_{v ∈ V} g(C_v)`. -/
theorem semistable_genus_formula (p : ℕ) [Fact p.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (H : SmoothCurve K) (M : SemistableModel p L H) :
    (AlgebraicGeometry.genus (geomBaseChangeSmoothCurve H).str : ℤ) =
      ((Fintype.card M.graph.E : ℤ) - (Fintype.card M.graph.V : ℤ) + 1) +
        ∑ v : M.graph.V, (AlgebraicGeometry.genus (M.graph.C v).str : ℤ) := by
  have h1 : eulerSum (AlgebraicClosure K) (geomBaseChangeSmoothCurve H).str
      (SheafOfModules.unit (geomBaseChange H).ringCatSheaf) =
      1 - (AlgebraicGeometry.genus (geomBaseChangeSmoothCurve H).str : ℤ) :=
    eulerSum_smoothCurve_eq_one_sub_genus (geomBaseChangeSmoothCurve H)
  have h2 := eulerSum_geomBaseChange_eq_eulerSum_specialFibre p L H M
  have h3 := eulerSum_specialFibre_add_cardE_eq_sum M
  have h4 : ∀ v : M.graph.V,
      eulerSum (residueAlgCl L) (M.graph.C v).str
        (SheafOfModules.unit (M.graph.C v).toScheme.ringCatSheaf) =
      1 - (AlgebraicGeometry.genus (M.graph.C v).str : ℤ) :=
    fun v => eulerSum_smoothCurve_eq_one_sub_genus (M.graph.C v)
  simp_rw [h4, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    at h3
  rw [← h2, h1] at h3
  linarith

/-- **Conjuncts 1–3 of `semistable_specialization_and_PL_trace`**:
`etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))` is finite and free over `ZMod (ℓ ^ n)`, of rank
`2 * (|E| - |V| + 1) + ∑_v finrank (etaleH1 (C_v) (ZMod (ℓ ^ n)))`. -/
theorem semistable_etaleH1_free_finite_rank (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (H : SmoothCurve K) (M : SemistableModel p L H) (n : ℕ) (hn : 1 ≤ n) :
    Module.Free (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) ∧
    Module.Finite (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) ∧
    (Module.finrank (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) : ℤ) =
      2 * ((Fintype.card M.graph.E : ℤ) - (Fintype.card M.graph.V : ℤ) + 1) +
        ∑ v : M.graph.V,
          (Module.finrank (ZMod (ℓ ^ n)) (etaleH1 (M.graph.C v).toScheme (ZMod (ℓ ^ n))) : ℤ) := by
  have hℓK : IsUnit (ℓ : AlgebraicClosure K) := isUnit_ell_algCl p ℓ
  have hℓk : IsUnit (ℓ : residueAlgCl L) := isUnit_ell_residueAlgCl p ℓ hpℓ L
  obtain ⟨hfree, hfin, hrankH⟩ :=
    etaleH1_smoothCurve_free_finite_finrank (geomBaseChangeSmoothCurve H) ℓ n hℓK hn
  have hrankC : ∀ v : M.graph.V,
      Module.finrank (ZMod (ℓ ^ n)) (etaleH1 (M.graph.C v).toScheme (ZMod (ℓ ^ n))) =
        2 * AlgebraicGeometry.genus (M.graph.C v).str := fun v =>
    (etaleH1_smoothCurve_free_finite_finrank (M.graph.C v) ℓ n hℓk hn).2.2
  refine ⟨hfree, hfin, ?_⟩
  have hgen := semistable_genus_formula p L H M
  change (Module.finrank (ZMod (ℓ ^ n))
      (etaleH1 (geomBaseChangeSmoothCurve H).toScheme (ZMod (ℓ ^ n))) : ℤ) = _
  rw [hrankH]
  simp_rw [hrankC, Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum]
  linarith

end SimplyBranched.Conductors.DDMM
