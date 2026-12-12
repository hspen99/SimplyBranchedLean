/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.Prop23
public import SimplyBranched.FixedSource.CurveFoundations
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.Unramified.LocalRing
public import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
public import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.FittingIdeals
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentLocal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.FiniteIffQuasiFinite
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.EtaleLocalStructure.ClosedImmersionOpens
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Local
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.OpenLocus
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentBijective
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentSheafScheme
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.UnramifiedLocusBaseChange
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
public import StacksFrontier.RingTheory.Fitting.Basic
public import StacksFrontier.RingTheory.RegularLocalRing.GlobalDimension

/-!
# Helpers for Openness of the Simply Branched Locus (Lemma 2.11)

This module provides the curve/DVR stalk helpers, relative cotangent Fitting ideal sheaf
(`ramificationIdealOfHom`, `ramificationIdeal`), base-change compatibility, characteristic-zero
generic unramifiedness of the ramification locus, fibre stalk identifications, and finiteness of
`R ⟶ S` used to prove Lemma 2.11 in `SimplyBranched.Deformation.SimplyBranchedOpen`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open Stacks.Smooth Stacks.Sheaves.RingedSpaceDifferentials
open scoped TensorProduct

universe u

namespace SimplyBranched.Deformation

section CurveAndDVRHelpers

/-- Every residue field of a scheme over a field of characteristic zero has characteristic zero. -/
theorem charZero_residueField_of_hom {k : Type u} [Field k] [CharZero k]
    {S : Scheme.{u}} (sStr : S ⟶ Spec (.of k)) (s : S) : CharZero (S.residueField s) := by
  let φ : k →+* S.residueField s :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (S.fromSpecResidueField s ≫ sStr).appTop ≫
      (Scheme.ΓSpecIso (.of (S.residueField s))).hom).hom
  exact charZero_of_injective_ringHom φ.injective

/-- Every smooth proper curve over a field has infinitely many points. -/
theorem infinite_smoothCurve {k : Type u} [Field k] (C : SmoothCurve k) :
    Infinite C.toScheme := by
  rw [← not_finite_iff_infinite]
  intro hfin
  let instFin : Finite C.toScheme := hfin
  let η : C.toScheme := genericPoint C.toScheme
  let instIrrC : IrreducibleSpace C.toScheme :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral C.toScheme (smoothCurve_isIntegral C)
  have hdim : topologicalKrullDim C.toScheme = 1 := smoothCurve_topologicalKrullDim_eq_one C
  have hnot_sub : ¬ Subsingleton C.toScheme := by
    intro hsub
    have hsubIC : Subsingleton (IrreducibleCloseds C.toScheme) := ⟨fun a b => by
      ext x
      exact ⟨fun _ => by obtain ⟨y, hy⟩ := b.isIrreducible.nonempty; rwa [Subsingleton.elim x y],
        fun _ => by obtain ⟨y, hy⟩ := a.isIrreducible.nonempty; rwa [Subsingleton.elim x y]⟩⟩
    have hneIC : Nonempty (IrreducibleCloseds C.toScheme) :=
      ⟨⟨Set.univ, instIrrC.isIrreducible_univ, isClosed_univ⟩⟩
    have h0 : topologicalKrullDim C.toScheme = 0 := Order.krullDim_eq_zero
    rw [hdim] at h0
    norm_num at h0
  obtain ⟨x, hx_ne⟩ : ∃ x : C.toScheme, x ≠ η := by
    by_contra h
    push Not at h
    exact hnot_sub ⟨fun a b => (h a).trans (h b).symm⟩
  have hη_open : IsOpen ({η} : Set C.toScheme) := by
    rw [← isClosed_compl_iff]
    have hcomp : ({η} : Set C.toScheme)ᶜ =
        ⋃ z : {z : C.toScheme // z ≠ η}, closure ({z.1} : Set C.toScheme) := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, Subtype.exists]
      constructor
      · intro hy
        exact ⟨y, hy, subset_closure rfl⟩
      · rintro ⟨z, hz, hyz⟩ rfl
        have hsp1 : z ⤳ η := specializes_iff_mem_closure.mpr hyz
        have hsp2 : η ⤳ z := @genericPoint_specializes C.toScheme _ _ instIrrC z
        exact hz (hsp1.antisymm hsp2).eq
    rw [hcomp]
    exact isClosed_iUnion_of_finite fun _ => isClosed_closure
  obtain ⟨W, hWaff, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  have hη_mem : η ∈ W := by
    have hsp : η ⤳ x := @genericPoint_specializes C.toScheme _ _ instIrrC x
    exact hsp.mem_open W.isOpen hxW
  let pη : PrimeSpectrum Γ(C.toScheme, W) := hWaff.primeIdealOf ⟨η, hη_mem⟩
  let px : PrimeSpectrum Γ(C.toScheme, W) := hWaff.primeIdealOf ⟨x, hxW⟩
  have hpre_open : IsOpen (hWaff.fromSpec ⁻¹' ({η} : Set C.toScheme)) :=
    hη_open.preimage hWaff.fromSpec.continuous
  have hpη_mem : pη ∈ (⟨hWaff.fromSpec ⁻¹' ({η} : Set C.toScheme), hpre_open⟩ :
      TopologicalSpace.Opens (Spec (.of Γ(C.toScheme, W)))) := by
    change hWaff.fromSpec pη = η
    exact hWaff.fromSpec_primeIdealOf ⟨η, hη_mem⟩
  obtain ⟨_, ⟨f, rfl⟩, hf_mem, hf_sub'⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hpη_mem
  have hf_sub : (PrimeSpectrum.basicOpen f).1 ⊆ hWaff.fromSpec ⁻¹' ({η} : Set C.toScheme) :=
    fun _ hy => hf_sub' hy
  have hdom : IsDomain Γ(C.toScheme, W) :=
    smoothCurve_section_isDomain C W hWaff ⟨x, hxW⟩
  let algW : Algebra k Γ(C.toScheme, W) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ W le_top).hom.toAlgebra
  have hft : Algebra.FiniteType k Γ(C.toScheme, W) := by
    rw [← RingHom.finiteType_algebraMap]
    change (((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ W le_top).hom).FiniteType
    exact (C.str.finiteType_appLE (isAffineOpen_top _) hWaff le_top).comp
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  have hjac : IsJacobsonRing Γ(C.toScheme, W) := isJacobsonRing_of_finiteType (A := k)
  have hf_ne : f ≠ 0 := by
    rintro rfl
    simp at hf_mem
  have hf_njac : f ∉ (⊥ : Ideal Γ(C.toScheme, W)).jacobson := by
    have hrad : (⊥ : Ideal Γ(C.toScheme, W)).jacobson = (⊥ : Ideal Γ(C.toScheme, W)).radical :=
      (Ideal.radical_eq_jacobson (⊥ : Ideal Γ(C.toScheme, W))).symm
    rw [hrad, Ideal.mem_radical_iff]; rintro ⟨n, hn⟩; rw [Ideal.mem_bot] at hn
    induction n with
    | zero => rw [pow_zero] at hn; exact hf_ne (by rw [← one_mul f, hn, zero_mul])
    | succ n ih =>
      rw [pow_succ] at hn
      exact ih (@mul_right_cancel₀ _ _ _ hdom.to_isCancelMulZero.to_isRightCancelMulZero
        (f ^ n) f 0 hf_ne (hn.trans (zero_mul f).symm))
  rw [Ideal.jacobson, Ideal.mem_sInf] at hf_njac
  push Not at hf_njac
  obtain ⟨m, ⟨-, hm_max⟩, hfm⟩ := hf_njac
  let pm : PrimeSpectrum Γ(C.toScheme, W) := ⟨m, hm_max.isPrime⟩
  have hpm_mem : pm ∈ PrimeSpectrum.basicOpen f := hfm
  have hpm_eq : hWaff.fromSpec pm = η := hf_sub hpm_mem
  have hpm_pη : pm = pη := hWaff.fromSpec.isOpenEmbedding.injective
    (hpm_eq.trans (hWaff.fromSpec_primeIdealOf ⟨η, hη_mem⟩).symm)
  have hpη_max : pη.asIdeal.IsMaximal := by
    have hm_eq : m = pη.asIdeal := congrArg PrimeSpectrum.asIdeal hpm_pη
    rwa [← hm_eq]
  have hsp_W : pη ⤳ px := by
    have hsp : η ⤳ x :=
      @genericPoint_specializes C.toScheme _ _
        (@AlgebraicGeometry.irreducibleSpace_of_isIntegral C.toScheme (smoothCurve_isIntegral C)) x
    have hsp' : hWaff.fromSpec pη ⤳ hWaff.fromSpec px := by
      rw [hWaff.fromSpec_primeIdealOf ⟨η, hη_mem⟩, hWaff.fromSpec_primeIdealOf ⟨x, hxW⟩]
      exact hsp
    exact hWaff.fromSpec.isOpenEmbedding.specializes_iff.mp hsp'
  have hle : pη.asIdeal ≤ px.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr hsp_W
  have hpx_eq : pη = px := PrimeSpectrum.ext (hpη_max.eq_of_le px.isPrime.ne_top hle)
  have hx_eq : η = x := by
    have h1 := congrArg hWaff.fromSpec hpx_eq
    simpa [pη, px, hWaff.fromSpec_primeIdealOf] using h1
  exact hx_ne hx_eq.symm

/-- Any non-generic point of a smooth proper curve over a field is a closed point. -/
theorem isClosed_singleton_of_ne_genericPoint {k : Type u} [Field k] (C : SmoothCurve k)
    {x : C.toScheme} (hx : x ≠ genericPoint C.toScheme) : IsClosed ({x} : Set C.toScheme) := by
  let instIrrC : IrreducibleSpace C.toScheme :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral C.toScheme (smoothCurve_isIntegral C)
  by_contra hnot
  have hss : ({x} : Set C.toScheme) ⊂ closure ({x} : Set C.toScheme) :=
    ⟨subset_closure, fun hsub => hnot (by
      have heq : closure ({x} : Set C.toScheme) = {x} := Set.Subset.antisymm hsub subset_closure
      rw [← heq]
      exact isClosed_closure)⟩
  obtain ⟨z, hz_cl, hz_ne⟩ := Set.exists_of_ssubset hss
  have hz_ne' : z ≠ x := hz_ne
  let Z₀ : IrreducibleCloseds C.toScheme :=
    ⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩
  let Z₁ : IrreducibleCloseds C.toScheme :=
    ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  let Z₂ : IrreducibleCloseds C.toScheme :=
    ⟨Set.univ, instIrrC.isIrreducible_univ, isClosed_univ⟩
  have h01 : Z₀ < Z₁ := by
    rw [lt_iff_le_not_ge]
    change (Z₀ : Set C.toScheme) ⊆ Z₁ ∧ ¬ ((Z₁ : Set C.toScheme) ⊆ Z₀)
    refine ⟨isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hz_cl), ?_⟩
    intro hsup
    have hx_cl : x ∈ closure ({z} : Set C.toScheme) := hsup (subset_closure rfl)
    have h1 : z ⤳ x := specializes_iff_mem_closure.mpr hx_cl
    have h2 : x ⤳ z := specializes_iff_mem_closure.mpr hz_cl
    exact hz_ne' (h1.antisymm h2).eq
  have h12 : Z₁ < Z₂ := by
    rw [lt_iff_le_not_ge]
    change (Z₁ : Set C.toScheme) ⊆ Z₂ ∧ ¬ ((Z₂ : Set C.toScheme) ⊆ Z₁)
    refine ⟨Set.subset_univ _, ?_⟩
    intro hsup
    have hgen : IsGenericPoint x Set.univ := by
      rw [isGenericPoint_iff_specializes]
      intro y
      rw [specializes_iff_mem_closure]
      exact ⟨fun _ => Set.mem_univ y, fun _ => hsup (Set.mem_univ y)⟩
    exact hx (hgen.eq (@genericPoint_spec C.toScheme _ _ instIrrC))
  let p : LTSeries (IrreducibleCloseds C.toScheme) :=
    ⟨2, ![Z₀, Z₁, Z₂], fun i => by fin_cases i <;> [exact h01; exact h12]⟩
  have h2le : (2 : WithBot ℕ∞) ≤ topologicalKrullDim C.toScheme :=
    Order.le_krullDim_iff.mpr ⟨p, rfl⟩
  rw [smoothCurve_topologicalKrullDim_eq_one C] at h2le
  norm_num at h2le

/-- At a non-generic point of a smooth curve over a field, the local ring `𝒪_{C, x}` is a
discrete valuation ring. -/
theorem isDiscreteValuationRing_stalk_of_ne_genericPoint {k : Type u} [Field k] (C : SmoothCurve k)
    {x : C.toScheme} (hx : x ≠ genericPoint C.toScheme) :
    IsDiscreteValuationRing (C.toScheme.presheaf.stalk x) := by
  let instIrrC : IrreducibleSpace C.toScheme :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral C.toScheme (smoothCurve_isIntegral C)
  let instNoeth : IsLocallyNoetherian C.toScheme := LocallyOfFiniteType.isLocallyNoetherian C.str
  have hreg : IsRegularLocalRing (C.toScheme.presheaf.stalk x) :=
    AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth_over_field C.str x
  have hnoeth_stalk : IsNoetherianRing (C.toScheme.presheaf.stalk x) := inferInstance
  have hdom_stalk : IsDomain (C.toScheme.presheaf.stalk x) :=
    IsRegularLocalRing.isDomain (C.toScheme.presheaf.stalk x)
  obtain ⟨W, hWaff, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  let p : PrimeSpectrum Γ(C.toScheme, W) := hWaff.primeIdealOf ⟨x, hxW⟩
  have hdomW : IsDomain Γ(C.toScheme, W) := smoothCurve_section_isDomain C W hWaff ⟨x, hxW⟩
  have hp_ne_bot : p.asIdeal ≠ ⊥ := by
    intro hbot
    have hη_mem : genericPoint C.toScheme ∈ W := by
      have hsp : genericPoint C.toScheme ⤳ x := @genericPoint_specializes C.toScheme _ _ instIrrC x
      exact hsp.mem_open W.isOpen hxW
    let pη : PrimeSpectrum Γ(C.toScheme, W) :=
      hWaff.primeIdealOf ⟨genericPoint C.toScheme, hη_mem⟩
    have hsp' : hWaff.fromSpec pη ⤳ hWaff.fromSpec p := by
      rw [hWaff.fromSpec_primeIdealOf ⟨genericPoint C.toScheme, hη_mem⟩,
        hWaff.fromSpec_primeIdealOf ⟨x, hxW⟩]
      exact @genericPoint_specializes C.toScheme _ _ instIrrC x
    have hsp_p : pη ⤳ p := hWaff.fromSpec.isOpenEmbedding.specializes_iff.mp hsp'
    have hle : pη.asIdeal ≤ p.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr hsp_p
    have hpη_bot : pη.asIdeal = ⊥ := le_bot_iff.mp (hle.trans hbot.le)
    have hp_eq : pη = p := PrimeSpectrum.ext (hpη_bot.trans hbot.symm)
    have hx_eq : genericPoint C.toScheme = x := by
      have h1 := congrArg hWaff.fromSpec hp_eq
      simpa [pη, p, hWaff.fromSpec_primeIdealOf] using h1
    exact hx hx_eq.symm
  obtain ⟨y, hy_mem, hy_ne⟩ : ∃ y ∈ p.asIdeal, y ≠ 0 := by
    by_contra h
    push Not at h
    exact hp_ne_bot (le_bot_iff.mp fun y hy => Ideal.mem_bot.mpr (h y hy))
  have h1le_h : 1 ≤ p.asIdeal.height :=
    (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hy_ne)).trans
      (Ideal.height_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy_mem)))
  let algStalk : Algebra Γ(C.toScheme, W) (C.toScheme.presheaf.stalk x) :=
    C.toScheme.presheaf.algebra_section_stalk ⟨x, hxW⟩
  let locStalk : IsLocalization.AtPrime (C.toScheme.presheaf.stalk x) p.asIdeal :=
    hWaff.isLocalization_stalk ⟨x, hxW⟩
  have hdim_eq_h : ringKrullDim (C.toScheme.presheaf.stalk x) = (p.asIdeal.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal (C.toScheme.presheaf.stalk x)
  have hdimW_le : ringKrullDim Γ(C.toScheme, W) ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    have hle1 : topologicalKrullDim (Spec (CommRingCat.of Γ(C.toScheme, W))) ≤
        topologicalKrullDim C.toScheme :=
      Topology.IsInducing.topologicalKrullDim_le hWaff.fromSpec.isOpenEmbedding.isInducing
    exact hle1.trans_eq (smoothCurve_topologicalKrullDim_eq_one C)
  have hdim_le : ringKrullDim (C.toScheme.presheaf.stalk x) ≤ 1 :=
    hdim_eq_h ▸ (Ideal.height_le_ringKrullDim_of_ne_top p.isPrime.ne_top).trans hdimW_le
  have h1le_dim : (1 : WithBot ℕ∞) ≤ ringKrullDim (C.toScheme.presheaf.stalk x) :=
    hdim_eq_h ▸ WithBot.coe_le_coe.mpr (by exact_mod_cast h1le_h)
  have hdim_one : ringKrullDim (C.toScheme.presheaf.stalk x) = 1 := le_antisymm hdim_le h1le_dim
  have hfinrank : Module.finrank (IsLocalRing.ResidueField (C.toScheme.presheaf.stalk x))
      (IsLocalRing.CotangentSpace (C.toScheme.presheaf.stalk x)) = 1 := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace (C.toScheme.presheaf.stalk x)).mp hreg
    rw [hdim_one] at h
    have h' : (Module.finrank (IsLocalRing.ResidueField (C.toScheme.presheaf.stalk x))
        (IsLocalRing.CotangentSpace (C.toScheme.presheaf.stalk x)) : ℕ∞) = 1 :=
      WithBot.coe_inj.mp h
    exact Nat.cast_injective h'
  exact IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp hfinrank

/-- Canonical algebra structure of a `SmoothCurve k` residue field over `k`. -/
@[instance_reducible]
def smoothCurveResidueFieldAlgebra {k : Type u} [Field k] (C : SmoothCurve k) (x : C.toScheme) :
    Algebra k (C.toScheme.residueField x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appTop ≫ C.toScheme.Γevaluation x).hom.toAlgebra

/-- Explicit-argument isomorphism on residue fields induced by an open immersion. -/
def residueFieldMapIsoOfIsOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) :
    Y.residueField (f.base x) ≅ X.residueField x :=
  asIso (f.residueFieldMap x)

/-- At a non-generic point of a smooth curve over an algebraically closed field `Ω`, `Ω` maps
bijectively onto the residue field `κ(x)`. -/
theorem algebraMap_bijective_residueField_of_isAlgClosed {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (C : SmoothCurve Ω) {x : C.toScheme} (hx : x ≠ genericPoint C.toScheme) :
    let _instAlg := smoothCurveResidueFieldAlgebra C x
    Function.Bijective (algebraMap Ω (C.toScheme.residueField x)) := by
  intro _instAlg
  have hx_cl : IsClosed ({x} : Set C.toScheme) := isClosed_singleton_of_ne_genericPoint C hx
  obtain ⟨W, hWaff, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  let p : PrimeSpectrum Γ(C.toScheme, W) := hWaff.primeIdealOf ⟨x, hxW⟩
  have hpre : hWaff.fromSpec ⁻¹' ({x} : Set C.toScheme) = {p} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hqx => hWaff.fromSpec.isOpenEmbedding.injective
      (hqx.trans (hWaff.fromSpec_primeIdealOf ⟨x, hxW⟩).symm),
      by rintro rfl; exact hWaff.fromSpec_primeIdealOf ⟨x, hxW⟩⟩
  have hp_max : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp
    (hpre ▸ hx_cl.preimage hWaff.fromSpec.continuous)
  let algW : Algebra Ω Γ(C.toScheme, W) :=
    ((Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appLE ⊤ W le_top).hom.toAlgebra
  have hftW : Algebra.FiniteType Ω Γ(C.toScheme, W) := by
    rw [← RingHom.finiteType_algebraMap]
    change (((Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appLE ⊤ W le_top).hom).FiniteType
    exact (C.str.finiteType_appLE (isAffineOpen_top _) hWaff le_top).comp
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of Ω)).symm.commRingCatIsoToRingEquiv.surjective)
  let instFieldQ : Field (Γ(C.toScheme, W) ⧸ p.asIdeal) := @Ideal.Quotient.field _ _ p.asIdeal hp_max
  have hsurjP : Function.Surjective (algebraMap Γ(C.toScheme, W) p.asIdeal.ResidueField) := by
    have hbijQ : Function.Bijective
        (algebraMap (Γ(C.toScheme, W) ⧸ p.asIdeal) p.asIdeal.ResidueField) := by
      refine ⟨Ideal.injective_algebraMap_quotient_residueField p.asIdeal, fun z => ?_⟩
      obtain ⟨⟨a, s, hs⟩, hzs⟩ :=
        IsLocalization.mk'_surjective (nonZeroDivisors (Γ(C.toScheme, W) ⧸ p.asIdeal)) z
      have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
      have hms0 : algebraMap (Γ(C.toScheme, W) ⧸ p.asIdeal) p.asIdeal.ResidueField s ≠ 0 := by
        intro h
        exact hs0 (Ideal.injective_algebraMap_quotient_residueField p.asIdeal (h.trans (map_zero _).symm))
      refine ⟨a / s, mul_left_cancel₀ hms0 ?_⟩
      rw [← map_mul, mul_div_cancel₀ a hs0, ← hzs]
      exact (IsLocalization.mk'_spec' p.asIdeal.ResidueField a ⟨s, hs⟩).symm
    intro z
    obtain ⟨q0, rfl⟩ := hbijQ.2 z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q0
    exact ⟨r, rfl⟩
  have hftP : Algebra.FiniteType Γ(C.toScheme, W) p.asIdeal.ResidueField :=
    (RingHom.finiteType_algebraMap).mp (RingHom.FiniteType.of_surjective _ hsurjP)
  have hftΩP : Algebra.FiniteType Ω p.asIdeal.ResidueField :=
    Algebra.FiniteType.trans hftW hftP
  have hfinP : Module.Finite Ω p.asIdeal.ResidueField :=
    finite_of_finite_type_of_isJacobsonRing Ω p.asIdeal.ResidueField
  let isoRes : C.toScheme.residueField x ≅ CommRingCat.of p.asIdeal.ResidueField :=
    (C.toScheme.residueFieldCongr (hWaff.fromSpec_primeIdealOf ⟨x, hxW⟩).symm) ≪≫
      (@residueFieldMapIsoOfIsOpenImmersion _ _ hWaff.fromSpec
        hWaff.isOpenImmersion_fromSpec p) ≪≫
      (Scheme.Spec.residueFieldIso Γ(C.toScheme, W) p)
  have hcomm :
      (Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appTop ≫ C.toScheme.Γevaluation x ≫ isoRes.hom =
        (Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appLE ⊤ W le_top ≫
          CommRingCat.ofHom (algebraMap Γ(C.toScheme, W) p.asIdeal.ResidueField) := by
    have hmap : hWaff.fromSpec.appTop ≫ (Scheme.ΓSpecIso Γ(C.toScheme, W)).hom =
        C.toScheme.presheaf.map (homOfLE le_top).op := by
      change (hWaff.isoSpec.inv ≫ W.ι).appTop ≫ (Scheme.ΓSpecIso Γ(C.toScheme, W)).hom = _
      rw [Scheme.Hom.comp_appTop, Category.assoc, IsAffineOpen.isoSpec_inv_appTop, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      have htop : W.ι.appLE W ⊤ W.ι_preimage_self.ge = W.topIso.inv := by
        erw [Scheme.ofRestrict_appLE]
        change C.toScheme.presheaf.map _ = C.toScheme.presheaf.map _
        congr 1
      have htop' : C.toScheme.presheaf.map (homOfLE le_top).op ≫
          W.ι.appLE W ⊤ W.ι_preimage_self.ge = W.ι.appLE ⊤ (W.ι ⁻¹ᵁ ⊤) le_rfl := by
        rw [Scheme.Hom.map_appLE]
        rfl
      rw [← htop', Category.assoc, htop, Iso.inv_hom_id, Category.comp_id]
    have hnat : C.toScheme.Γevaluation (hWaff.fromSpec p) ≫ hWaff.fromSpec.residueFieldMap p =
        hWaff.fromSpec.appTop ≫ (Spec Γ(C.toScheme, W)).Γevaluation p :=
      Scheme.Γevaluation_naturality hWaff.fromSpec p
    have hsp := Scheme.Spec.algebraMap_residueFieldIso_inv Γ(C.toScheme, W) p
    have hres_spec : (Spec Γ(C.toScheme, W)).Γevaluation p ≫
        (Scheme.Spec.residueFieldIso Γ(C.toScheme, W) p).hom =
        (Scheme.ΓSpecIso Γ(C.toScheme, W)).hom ≫
          CommRingCat.ofHom (algebraMap Γ(C.toScheme, W) p.asIdeal.ResidueField) := by
      have h1 : (Scheme.ΓSpecIso Γ(C.toScheme, W)).hom ≫
          (CommRingCat.ofHom (algebraMap Γ(C.toScheme, W) p.asIdeal.ResidueField) ≫
            (Scheme.Spec.residueFieldIso Γ(C.toScheme, W) p).inv) ≫
          (Scheme.Spec.residueFieldIso Γ(C.toScheme, W) p).hom =
          (Scheme.ΓSpecIso Γ(C.toScheme, W)).hom ≫
            ((Scheme.ΓSpecIso Γ(C.toScheme, W)).inv ≫
              (Spec Γ(C.toScheme, W)).presheaf.germ ⊤ p trivial ≫
                (Spec Γ(C.toScheme, W)).residue p) ≫
            (Scheme.Spec.residueFieldIso Γ(C.toScheme, W) p).hom := by
        rw [hsp]
      rw [Category.assoc (CommRingCat.ofHom _), Iso.inv_hom_id, Category.comp_id] at h1
      rw [Category.assoc ((Scheme.ΓSpecIso Γ(C.toScheme, W)).inv), Iso.hom_inv_id_assoc] at h1
      exact h1.symm
    have hcong : ∀ {y z : C.toScheme} (e : y = z),
        C.toScheme.Γevaluation y ≫ (C.toScheme.residueFieldCongr e).hom =
          C.toScheme.Γevaluation z := by
      rintro y z rfl; simp
    have hev2 : C.toScheme.Γevaluation x ≫ isoRes.hom =
        C.toScheme.presheaf.map (homOfLE le_top).op ≫
          CommRingCat.ofHom (algebraMap Γ(C.toScheme, W) p.asIdeal.ResidueField) := by
      dsimp only [isoRes, Iso.trans_hom, asIso_hom, residueFieldMapIsoOfIsOpenImmersion]
      rw [← Category.assoc, ← Category.assoc, hcong (hWaff.fromSpec_primeIdealOf ⟨x, hxW⟩).symm,
        Category.assoc]
      change (C.toScheme.Γevaluation (hWaff.fromSpec p) ≫ hWaff.fromSpec.residueFieldMap p) ≫
          (Scheme.Spec.residueFieldIso Γ(C.toScheme, W) p).hom = _
      rw [hnat, Category.assoc, hres_spec, ← Category.assoc, hmap]
    have hstr_eq : C.str.appTop ≫ C.toScheme.presheaf.map (homOfLE le_top).op =
        C.str.appLE ⊤ W le_top := rfl
    rw [hev2, ← Category.assoc C.str.appTop (C.toScheme.presheaf.map (homOfLE le_top).op), hstr_eq]
  have hcomm_apply : ∀ c : Ω,
      isoRes.hom (algebraMap Ω (C.toScheme.residueField x) c) =
        algebraMap Ω p.asIdeal.ResidueField c := fun c => by
    change isoRes.hom (((Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appTop ≫
      C.toScheme.Γevaluation x).hom c) = _
    exact congrArg (fun φ : CommRingCat.of Ω ⟶ _ => φ.hom c) hcomm
  have hfinC : Module.Finite Ω (C.toScheme.residueField x) :=
    Module.Finite.equiv (LinearEquiv.ofBijective
      { toFun := isoRes.hom
        map_add' := map_add _
        map_smul' := fun r a => by simp [Algebra.smul_def, hcomm_apply] }
      isoRes.commRingCatIsoToRingEquiv.bijective).symm
  have halg_int : Algebra.IsIntegral Ω (C.toScheme.residueField x) :=
    Algebra.IsIntegral.of_finite Ω (C.toScheme.residueField x)
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- A `CurveCover` maps non-generic points to non-generic points. -/
theorem curveCover_map_ne_genericPoint {k : Type u} [Field k] {C D : SmoothCurve k}
    (π : CurveCover k C D) {x : C.toScheme} (hx : x ≠ genericPoint C.toScheme) :
    π.toHom.base x ≠ genericPoint D.toScheme := by
  let instIrrC : IrreducibleSpace C.toScheme :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral C.toScheme (smoothCurve_isIntegral C)
  let instIrrD : IrreducibleSpace D.toScheme :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral D.toScheme (smoothCurve_isIntegral D)
  intro hgen
  obtain ⟨V, hVaff, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := π.toHom.base x) trivial
  let U : C.toScheme.Opens := π.toHom ⁻¹ᵁ V
  have hUaff : IsAffineOpen U := hVaff.preimage π.toHom
  have hxU : x ∈ U := hyV
  have hfin : RingHom.Finite (π.toHom.appLE V U le_rfl).hom := by
    rw [← Scheme.Hom.app_eq_appLE]
    exact π.toHom.finite_app V hVaff
  let A := Γ(D.toScheme, V)
  let B := Γ(C.toScheme, U)
  let f : A →+* B := (π.toHom.appLE V U le_rfl).hom
  let q : PrimeSpectrum A := hVaff.primeIdealOf ⟨π.toHom.base x, hyV⟩
  let p : PrimeSpectrum B := hUaff.primeIdealOf ⟨x, hxU⟩
  have hdomA : IsDomain A := smoothCurve_section_isDomain D V hVaff ⟨π.toHom.base x, hyV⟩
  have hdomB : IsDomain B := smoothCurve_section_isDomain C U hUaff ⟨x, hxU⟩
  have hq_bot : q.asIdeal = ⊥ := by
    have hq_eq : hVaff.fromSpec q = genericPoint D.toScheme :=
      (hVaff.fromSpec_primeIdealOf ⟨π.toHom.base x, hyV⟩).trans hgen
    have hsp : ∀ r : PrimeSpectrum A, q ⤳ r := fun r => by
      have hsp' : hVaff.fromSpec q ⤳ hVaff.fromSpec r := by
        rw [hq_eq]
        exact @genericPoint_specializes D.toScheme _ _ instIrrD _
      exact hVaff.fromSpec.isOpenEmbedding.specializes_iff.mp hsp'
    have hle : q.asIdeal ≤ (⊥ : Ideal A) :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr (hsp ⟨⊥, Ideal.isPrime_bot⟩)
    exact le_bot_iff.mp hle
  have hcomap_q : Ideal.comap f p.asIdeal = q.asIdeal := by
    have hcomm_pts : hVaff.fromSpec (PrimeSpectrum.comap f p) = π.toHom.base (hUaff.fromSpec p) := by
      have h1 : Spec.map (π.toHom.appLE V U le_rfl) ≫ hVaff.fromSpec =
          hUaff.fromSpec ≫ π.toHom := by
        rw [IsAffineOpen.SpecMap_appLE_fromSpec]
      exact congrArg (fun φ : Spec (.of B) ⟶ D.toScheme => φ p) h1
    have hp_eq : hUaff.fromSpec p = x := hUaff.fromSpec_primeIdealOf ⟨x, hxU⟩
    rw [hp_eq] at hcomm_pts
    have hq_eq : hVaff.fromSpec q = π.toHom.base x :=
      hVaff.fromSpec_primeIdealOf ⟨π.toHom.base x, hyV⟩
    exact congrArg PrimeSpectrum.asIdeal
      (hVaff.fromSpec.isOpenEmbedding.injective (hcomm_pts.trans hq_eq.symm))
  have hp_ne_bot : p.asIdeal ≠ ⊥ := by
    intro hbot
    have hη_mem : genericPoint C.toScheme ∈ U := by
      have hsp : genericPoint C.toScheme ⤳ x := @genericPoint_specializes C.toScheme _ _ instIrrC x
      exact hsp.mem_open U.isOpen hxU
    let pη : PrimeSpectrum B := hUaff.primeIdealOf ⟨genericPoint C.toScheme, hη_mem⟩
    have hsp' : hUaff.fromSpec pη ⤳ hUaff.fromSpec p := by
      rw [hUaff.fromSpec_primeIdealOf ⟨genericPoint C.toScheme, hη_mem⟩,
        hUaff.fromSpec_primeIdealOf ⟨x, hxU⟩]
      exact @genericPoint_specializes C.toScheme _ _ instIrrC x
    have hsp_p : pη ⤳ p := hUaff.fromSpec.isOpenEmbedding.specializes_iff.mp hsp'
    have hle : pη.asIdeal ≤ p.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr hsp_p
    have hpη_bot : pη.asIdeal = ⊥ := le_bot_iff.mp (hle.trans hbot.le)
    have hp_eq : pη = p := PrimeSpectrum.ext (hpη_bot.trans hbot.symm)
    have hx_eq : genericPoint C.toScheme = x := by
      have h1 := congrArg hUaff.fromSpec hp_eq
      simpa [pη, p, hUaff.fromSpec_primeIdealOf] using h1
    exact hx hx_eq.symm
  let algAB : Algebra A B := f.toAlgebra
  have hfin_alg : Module.Finite A B := RingHom.finite_algebraMap.mp hfin
  have hint : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have hunder : p.asIdeal.under A = ⊥ := hcomap_q.trans hq_bot
  exact hp_ne_bot (Ideal.IsIntegral.eq_bot_of_under_eq_bot A hunder)

/-- For any morphism `f : X ⟶ Y` and affine charts `V ≤ f ⁻¹ᵁ U`, `PrimeSpectrum.comap` of
`f.appLE U V hVU` sends `hV.primeIdealOf z` to `hU.primeIdealOf (f z)`. -/
theorem comap_primeIdealOf_eq_of_appLE {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) (z : X) (hzV : z ∈ V) :
    PrimeSpectrum.comap (f.appLE U V hVU).hom (hV.primeIdealOf ⟨z, hzV⟩) =
      hU.primeIdealOf ⟨f.base z, hVU hzV⟩ := by
  have hSpec := IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU
  have h1 := congrArg (fun φ : Spec (.of Γ(X, V)) ⟶ Y => φ (hV.primeIdealOf ⟨z, hzV⟩)) hSpec
  have hq_z : hV.fromSpec (hV.primeIdealOf ⟨z, hzV⟩) = z := hV.fromSpec_primeIdealOf ⟨z, hzV⟩
  have hp_x : hU.fromSpec (hU.primeIdealOf ⟨f.base z, hVU hzV⟩) = f.base z :=
    hU.fromSpec_primeIdealOf ⟨f.base z, hVU hzV⟩
  change hU.fromSpec (PrimeSpectrum.comap (f.appLE U V hVU).hom (hV.primeIdealOf ⟨z, hzV⟩)) =
    f.base (hV.fromSpec (hV.primeIdealOf ⟨z, hzV⟩)) at h1
  rw [hq_z, ← hp_x] at h1
  exact hU.isOpenImmersion_fromSpec.base_open.injective h1

/-- For any closed subscheme `I.subscheme` and affine open `U` around `I.subschemeι z`,
the stalk map `I.subschemeι.stalkMap z` is surjective with kernel generated by `I.ideal U`. -/
theorem subschemeι_stalk_surjective_ker {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (z : I.subscheme) (hz : I.subschemeι z ∈ U.1) :
    Function.Surjective (I.subschemeι.stalkMap z).hom ∧
      RingHom.ker (I.subschemeι.stalkMap z).hom =
        (I.ideal U).map (X.presheaf.germ U.1 (I.subschemeι z) hz).hom := by
  refine ⟨I.subschemeι.stalkMap_surjective z, le_antisymm ?_ ?_⟩
  · intro s hs
    let algX : Algebra Γ(X, U.1) (X.presheaf.stalk (I.subschemeι z)) :=
      X.presheaf.algebra_section_stalk ⟨I.subschemeι z, hz⟩
    let p := U.2.primeIdealOf ⟨I.subschemeι z, hz⟩
    let locX : IsLocalization.AtPrime (X.presheaf.stalk (I.subschemeι z)) p.asIdeal :=
      U.2.isLocalization_stalk ⟨I.subschemeι z, hz⟩
    obtain ⟨⟨a, u⟩, rfl⟩ :=
      @IsLocalization.mk'_surjective Γ(X, U.1) _ p.asIdeal.primeCompl
        (X.presheaf.stalk (I.subschemeι z)) _ algX locX s
    dsimp only at hs ⊢
    have hs_eq : (I.subschemeι.stalkMap z).hom
        (X.presheaf.germ U.1 (I.subschemeι z) hz a) = 0 := by
      have hm := congrArg ((I.subschemeι.stalkMap z).hom ·)
        (@IsLocalization.mk'_spec' Γ(X, U.1) _ p.asIdeal.primeCompl
          (X.presheaf.stalk (I.subschemeι z)) _ algX locX a u)
      change (I.subschemeι.stalkMap z).hom (algebraMap _ _ u.1 * _) = _ at hm
      rw [map_mul, RingHom.mem_ker.mp hs, mul_zero] at hm
      exact hm.symm
    let V : I.subscheme.Opens := I.subschemeι ⁻¹ᵁ U.1
    have hVaff : IsAffineOpen V := U.2.preimage I.subschemeι
    have hzV : z ∈ V := hz
    let algZ : Algebra Γ(I.subscheme, V) (I.subscheme.presheaf.stalk z) :=
      I.subscheme.presheaf.algebra_section_stalk ⟨z, hzV⟩
    let q := hVaff.primeIdealOf ⟨z, hzV⟩
    let locZ : IsLocalization.AtPrime (I.subscheme.presheaf.stalk z) q.asIdeal :=
      hVaff.isLocalization_stalk ⟨z, hzV⟩
    have hg : I.subscheme.presheaf.germ V z hzV ((I.subschemeι.app U.1).hom a) = 0 := by
      rw [← Scheme.Hom.germ_stalkMap_apply I.subschemeι U.1 z hzV a]
      exact hs_eq
    obtain ⟨⟨v, hv⟩, hvan⟩ :=
      (@IsLocalization.map_eq_zero_iff Γ(I.subscheme, V) _ q.asIdeal.primeCompl
        (I.subscheme.presheaf.stalk z) _ algZ locZ ((I.subschemeι.app U.1).hom a)).mp hg
    obtain ⟨u', hu'⟩ := I.subschemeι_app_surjective U v
    have hprod : (I.subschemeι.app U.1).hom (u' * a) = 0 := by
      rw [map_mul, hu']
      exact hvan
    have hu'a_mem : u' * a ∈ I.ideal U := by
      rw [← I.ker_subschemeι_app U]
      exact hprod
    have hu'_not : u' ∉ p.asIdeal := by
      intro hu'p
      have hmemq : (I.subschemeι.app U.1).hom u' ∈ q.asIdeal := by
        have heq : PrimeSpectrum.comap (I.subschemeι.appLE U.1 V le_rfl).hom q = p :=
          comap_primeIdealOf_eq_of_appLE I.subschemeι U.2 hVaff le_rfl z hzV
        have happ : I.subschemeι.appLE U.1 V le_rfl = I.subschemeι.app U.1 := by
          rw [Scheme.Hom.app_eq_appLE]
        rw [happ] at heq
        exact (congrArg PrimeSpectrum.asIdeal heq).ge hu'p
      rw [hu'] at hmemq
      exact hv hmemq
    have hu'_unit : IsUnit (X.presheaf.germ U.1 (I.subschemeι z) hz u') :=
      @IsLocalization.map_units Γ(X, U.1) _ p.asIdeal.primeCompl
        (X.presheaf.stalk (I.subschemeι z)) _ algX locX ⟨u', hu'_not⟩
    have hu_unit : IsUnit (X.presheaf.germ U.1 (I.subschemeι z) hz u.1) :=
      @IsLocalization.map_units Γ(X, U.1) _ p.asIdeal.primeCompl
        (X.presheaf.stalk (I.subschemeι z)) _ algX locX u
    have hs_eq_mk : (@IsLocalization.mk' Γ(X, U.1) _ p.asIdeal.primeCompl
        (X.presheaf.stalk (I.subschemeι z)) _ algX locX a u) =
        ((hu_unit.unit⁻¹ : (X.presheaf.stalk (I.subschemeι z))ˣ) : _) *
          ((hu'_unit.unit⁻¹ : (X.presheaf.stalk (I.subschemeι z))ˣ) : _) *
          X.presheaf.germ U.1 (I.subschemeι z) hz (u' * a) := by
      apply hu_unit.mul_left_cancel
      have hm1 := @IsLocalization.mk'_spec' Γ(X, U.1) _ p.asIdeal.primeCompl
        (X.presheaf.stalk (I.subschemeι z)) _ algX locX a u
      change X.presheaf.germ U.1 (I.subschemeι z) hz u.1 * _ = _ at hm1
      rw [hm1, map_mul]
      calc X.presheaf.germ U.1 (I.subschemeι z) hz a
          = (X.presheaf.germ U.1 (I.subschemeι z) hz u.1 *
              ((hu_unit.unit⁻¹ : (X.presheaf.stalk (I.subschemeι z))ˣ) : _)) *
              ((((hu'_unit.unit⁻¹ : (X.presheaf.stalk (I.subschemeι z))ˣ) : _) *
                X.presheaf.germ U.1 (I.subschemeι z) hz u') *
              X.presheaf.germ U.1 (I.subschemeι z) hz a) := by
            rw [hu_unit.mul_val_inv, hu'_unit.val_inv_mul, one_mul, one_mul]
        _ = _ := by ring
    rw [hs_eq_mk]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hu'a_mem)
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have ha0 : (I.subschemeι.app U.1).hom a = 0 := by
      rw [← RingHom.mem_ker, I.ker_subschemeι_app U]
      exact ha
    have hst_apply := Scheme.Hom.germ_stalkMap_apply I.subschemeι U.1 z hz a
    rw [ha0, map_zero] at hst_apply
    exact hst_apply

end CurveAndDVRHelpers

section CotangentFitting

/-- The sheaf of relative differentials `cotangentSheaf f` of a morphism `f : X ⟶ Y` is
quasi-coherent. -/
theorem isQuasicoherent_cotangentSheaf {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (cotangentSheaf f).IsQuasicoherent := by
  have hcov : ∀ x : X, ∃ (V : Y.Opens) (hV : IsAffineOpen V) (W : X.Opens) (hW : IsAffineOpen W),
      x ∈ W ∧ W ≤ f ⁻¹ᵁ V := by
    intro x
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f.base x) trivial
    obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ V) (x := x) hxV
    exact ⟨V, hV, W, hW, hxW, hWV⟩
  choose V hV W hW hxW hWV using hcov
  refine Stacks.Modules.isQuasicoherent_of_restrict (cotangentSheaf f) W ?_ fun x => ?_
  · rw [eq_top_iff]
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hxW x⟩
  · exact isQuasicoherent_restrict_cotangentSheaf f (hV x) (hW x) (hWV x)

/-- On an affine chart `W ≤ f ⁻¹ᵁ V`, sections of `cotangentSheaf f` over `W` are linearly
equivalent to the Kähler differentials `Ω[Γ(X, W) ⁄ Γ(Y, V)]`. -/
def cotangentSheafSectionsEquiv {X Y : Scheme.{u}} (f : X ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V)
    {W : X.Opens} (hW : IsAffineOpen W) (hWV : W ≤ f ⁻¹ᵁ V) :
    let _instAlg := algebraAppLE f hWV
    Γ(cotangentSheaf f, W) ≃ₗ[Γ(X, W)] Ω[Γ(X, W) ⁄ Γ(Y, V)] := by
  intro instAlg
  let instAffW : IsAffine W.toScheme := hW
  let instAlgWT : Algebra Γ(X, W) Γ(W.toScheme, ⊤) := algebraAppLE W.ι W.ι_preimage_self.ge
  have htop : W.ι.appLE W ⊤ W.ι_preimage_self.ge = W.topIso.inv := by
    erw [Scheme.ofRestrict_appLE]
    change X.presheaf.map _ = X.presheaf.map _
    congr 1
  have hbij_top : Function.Bijective (algebraMap Γ(X, W) Γ(W.toScheme, ⊤)) := by
    change Function.Bijective (W.ι.appLE W ⊤ W.ι_preimage_self.ge).hom
    rw [htop]
    exact W.topIso.symm.commRingCatIsoToRingEquiv.bijective
  let eRing : Γ(X, W) ≃+* Γ(W.toScheme, ⊤) :=
    RingEquiv.ofBijective (algebraMap Γ(X, W) Γ(W.toScheme, ⊤)) hbij_top
  let eAlg : Γ(X, W) ≃ₐ[Γ(X, W)] Γ(W.toScheme, ⊤) :=
    { eRing with commutes' := fun _ => rfl }
  let eComp : Γ(W.toScheme, ⊤) ⊗[Γ(X, W)] Ω[Γ(X, W) ⁄ Γ(Y, V)] ≃ₗ[Γ(W.toScheme, ⊤)]
      Γ(pullbackCotangentSheaf f W.ι, ⊤) :=
    cotangentComparisonEquiv f W.ι hV hW hWV W.ι_preimage_self.ge
  let eIso := (Scheme.Modules.restrictFunctorIsoPullback W.ι).app (cotangentSheaf f)
  let eRestr : Γ((cotangentSheaf f).restrict W.ι, ⊤) ≃ₗ[Γ(W.toScheme, ⊤)]
      Γ(pullbackCotangentSheaf f W.ι, ⊤) :=
    { toFun := (eIso.hom.app ⊤).hom
      invFun := (eIso.inv.app ⊤).hom
      map_add' := map_add _
      map_smul' := fun r m => Scheme.Modules.Hom.app_smul eIso.hom r m
      left_inv := fun m => by
        change ((eIso.hom ≫ eIso.inv).app ⊤).hom m = m
        rw [eIso.hom_inv_id, Scheme.Modules.Hom.id_app]
        rfl
      right_inv := fun m => by
        dsimp only [pullbackCotangentSheaf] at m ⊢
        change ((eIso.inv ≫ eIso.hom).app ⊤).hom m = m
        rw [eIso.inv_hom_id, Scheme.Modules.Hom.id_app]
        rfl }
  let eApp : Γ((cotangentSheaf f).restrict W.ι, ⊤) ≅ Γ(cotangentSheaf f, W) :=
    (cotangentSheaf f).restrictAppIso W.ι ⊤ ≪≫
      (cotangentSheaf f).presheaf.mapIso (eqToIso W.ι_image_top.symm).op
  have heApp_smul : ∀ (r : Γ(X, W)) (m : Γ((cotangentSheaf f).restrict W.ι, ⊤)),
      eApp.hom.hom (eRing r • m) = r • eApp.hom.hom m := by
    intro r m
    have hr : (W.ι.appIso ⊤).inv (eRing r) =
        X.presheaf.map (eqToHom W.ι_image_top).op r := by
      have h1 : W.ι.appLE W ⊤ W.ι_preimage_self.ge =
          X.presheaf.map (eqToHom W.ι_image_top).op ≫ (W.ι.appIso ⊤).hom := by
        symm
        rw [W.ι.appIso_hom' ⊤, Scheme.Hom.map_appLE]
      have h2 : W.ι.appLE W ⊤ W.ι_preimage_self.ge ≫ (W.ι.appIso ⊤).inv =
          X.presheaf.map (eqToHom W.ι_image_top).op := by
        rw [h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      exact congrArg (fun φ : Γ(X, W) ⟶ Γ(X, W.ι ''ᵁ ⊤) => φ.hom r) h2
    have hs1 : ((cotangentSheaf f).restrictAppIso W.ι ⊤).hom (eRing r • m) =
        (W.ι.appIso ⊤).inv (eRing r) • ((cotangentSheaf f).restrictAppIso W.ι ⊤).hom m := rfl
    change ((cotangentSheaf f).presheaf.map (eqToHom W.ι_image_top.symm).op).hom
        (((cotangentSheaf f).restrictAppIso W.ι ⊤).hom (eRing r • m)) = _
    rw [hs1, hr]
    change (cotangentSheaf f).presheaf.map (eqToHom W.ι_image_top.symm).op
        (X.presheaf.map (eqToHom W.ι_image_top).op r •
          ((cotangentSheaf f).restrictAppIso W.ι ⊤).hom m) = _
    rw [(cotangentSheaf f).map_smul]
    refine congrArg (· • _) ?_
    have hcomp : X.presheaf.map (eqToHom W.ι_image_top).op ≫
        X.presheaf.map (eqToHom W.ι_image_top.symm).op = 𝟙 Γ(X, W) := by
      rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, X.presheaf.map_id]
    exact congrArg (fun φ : Γ(X, W) ⟶ Γ(X, W) => φ.hom r) hcomp
  have heApp_inj : Function.Injective eApp.hom.hom :=
    (ConcreteCategory.bijective_of_isIso eApp.hom).1
  let eW : Γ(cotangentSheaf f, W) ≃ₗ[Γ(X, W)]
      Γ(W.toScheme, ⊤) ⊗[Γ(X, W)] Ω[Γ(X, W) ⁄ Γ(Y, V)] :=
    { toFun := fun m => eComp.symm (eRestr (eApp.inv.hom m))
      invFun := fun z => eApp.hom.hom (eRestr.symm (eComp z))
      left_inv := fun m => by
        simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
        exact congrArg (fun k => k.hom m) eApp.inv_hom_id
      right_inv := fun z => by
        have hm : ∀ u, eApp.inv.hom (eApp.hom.hom u) = u := fun u =>
          congrArg (fun k => k.hom u) eApp.hom_inv_id
        simp [hm]
      map_add' := fun a b => by simp
      map_smul' := fun r m => by
        have hinvs : eApp.inv.hom (r • m) = eRing r • eApp.inv.hom m := by
          apply heApp_inj
          rw [heApp_smul]
          have h1 : ∀ u, eApp.hom.hom (eApp.inv.hom u) = u := fun u =>
            congrArg (fun k => k.hom u) eApp.inv_hom_id
          rw [h1, h1]
        rw [hinvs, eRestr.map_smul, eComp.symm.map_smul]
        change algebraMap Γ(X, W) Γ(W.toScheme, ⊤) r • _ = r • _
        rfl }
  exact eW.trans ((TensorProduct.congr eAlg.symm.toLinearEquiv
    (LinearEquiv.refl Γ(X, W) _)).trans (TensorProduct.lid Γ(X, W) _))

/-- Over any affine open `U`, `specModule F hU` is linearly equivalent to `Γ(F, U)`. -/
def specModuleEquivSections {X : Scheme.{u}} (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U) :
    Stacks.AlgebraicGeometry.CoherentTFAE.specModule F hU ≃ₗ[Γ(X, U)] Γ(F, U) := by
  let S_U := hU.isoSpec.inv ''ᵁ ⊤
  have hSU : S_U = ⊤ :=
    (Scheme.Hom.image_top_eq_opensRange hU.isoSpec.inv).trans
      (Scheme.Hom.opensRange_of_isIso hU.isoSpec.inv)
  let W_U := U.ι ''ᵁ ⊤
  have hUtop : W_U = U := U.ι_image_top
  have aux : ∀ (M : U.toScheme.Modules) (A : U.toScheme.Opens) (hA : A = ⊤)
      (r : Γ(U.toScheme, ⊤)) (m : Γ(M, A)),
      (M.presheaf.map (eqToHom hA.symm).op).hom
        ((U.toScheme.presheaf.map (eqToHom hA).op).hom r • m) =
        r • (M.presheaf.map (eqToHom hA.symm).op).hom m := by
    intro M A hA r m
    subst hA
    rw [eqToHom_refl, op_id, U.toScheme.presheaf.map_id, CommRingCat.hom_id, RingHom.id_apply]
    exact (M.map_smul (𝟙 ⊤) r m).trans (by
      rw [op_id, U.toScheme.presheaf.map_id, M.presheaf.map_id]
      rfl)
  have auxX : ∀ (A : X.Opens) (hA : A = U) (r : Γ(X, U)) (m : Γ(F, A)),
      (F.presheaf.map (eqToHom hA.symm).op).hom
        ((X.presheaf.map (eqToHom hA).op).hom r • m) =
        r • (F.presheaf.map (eqToHom hA.symm).op).hom m := by
    intro A hA r m
    subst hA
    rw [eqToHom_refl, op_id, X.presheaf.map_id, CommRingCat.hom_id, RingHom.id_apply]
    exact (F.map_smul (𝟙 A) r m).trans (by
      rw [op_id, X.presheaf.map_id, F.presheaf.map_id]
      rfl)
  let e1 : Γ(Stacks.AlgebraicGeometry.CoherentTFAE.specRestrict F hU, ⊤) ≅
      Γ(F.restrict U.ι, S_U) := (F.restrict U.ι).restrictAppIso hU.isoSpec.inv ⊤
  let e2 : Γ(F.restrict U.ι, S_U) ≅ Γ(F.restrict U.ι, ⊤) :=
    (F.restrict U.ι).presheaf.mapIso (eqToIso hSU.symm).op
  let e3 : Γ(F.restrict U.ι, ⊤) ≅ Γ(F, W_U) := F.restrictAppIso U.ι ⊤
  let e4 : Γ(F, W_U) ≅ Γ(F, U) := F.presheaf.mapIso (eqToIso hUtop.symm).op
  let eAll := e1 ≪≫ e2 ≪≫ e3 ≪≫ e4
  have hsmul : ∀ (r : Γ(X, U)) (m : Stacks.AlgebraicGeometry.CoherentTFAE.specModule F hU),
      eAll.hom.hom (r • m) = r • eAll.hom.hom m := by
    intro r m
    have hinv1 : (hU.isoSpec.inv.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(X, U)).inv.hom r) =
        (U.toScheme.presheaf.map (eqToHom hSU).op).hom (U.topIso.inv.hom r) := by
      have h1 : hU.isoSpec.inv.appTop =
          U.topIso.hom ≫ (Scheme.ΓSpecIso Γ(X, U)).inv := IsAffineOpen.isoSpec_inv_appTop hU
      have h2 : hU.isoSpec.inv.appTop =
          U.toScheme.presheaf.map (eqToHom hSU).op ≫ (hU.isoSpec.inv.appIso ⊤).hom := by
        symm
        rw [hU.isoSpec.inv.appIso_hom' ⊤, Scheme.Hom.map_appLE, Scheme.Hom.appTop,
          Scheme.Hom.app_eq_appLE]
        rfl
      have h3 : U.topIso.inv ≫ hU.isoSpec.inv.appTop ≫ (hU.isoSpec.inv.appIso ⊤).inv =
          U.topIso.inv ≫ U.toScheme.presheaf.map (eqToHom hSU).op := by
        rw [h2, Category.assoc _ (hU.isoSpec.inv.appIso ⊤).hom, Iso.hom_inv_id, Category.comp_id]
      rw [h1, Category.assoc U.topIso.hom, Iso.inv_hom_id_assoc] at h3
      exact congrArg (fun φ : Γ(X, U) ⟶ _ => φ.hom r) h3
    have hinv2 : (U.ι.appIso ⊤).inv (U.topIso.inv.hom r) =
        (X.presheaf.map (eqToHom hUtop).op).hom r := by
      have htop : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
        erw [Scheme.ofRestrict_appLE]
        change X.presheaf.map _ = X.presheaf.map _
        congr 1
      have h1 : U.ι.appLE U ⊤ U.ι_preimage_self.ge =
          X.presheaf.map (eqToHom hUtop).op ≫ (U.ι.appIso ⊤).hom := by
        symm
        rw [U.ι.appIso_hom' ⊤, Scheme.Hom.map_appLE]
      have h2 : U.ι.appLE U ⊤ U.ι_preimage_self.ge ≫ (U.ι.appIso ⊤).inv =
          X.presheaf.map (eqToHom hUtop).op := by
        rw [h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← htop]
      exact congrArg (fun φ : Γ(X, U) ⟶ _ => φ.hom r) h2
    let m' : Γ(Stacks.AlgebraicGeometry.CoherentTFAE.specRestrict F hU, ⊤) := m
    change e4.hom.hom (e3.hom.hom (e2.hom.hom (e1.hom.hom
        (((Scheme.ΓSpecIso Γ(X, U)).inv.hom r) • m')))) =
      r • e4.hom.hom (e3.hom.hom (e2.hom.hom (e1.hom.hom m')))
    have hs1 : e1.hom.hom (((Scheme.ΓSpecIso Γ(X, U)).inv.hom r) • m') =
        (hU.isoSpec.inv.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(X, U)).inv.hom r) •
          e1.hom.hom m' := rfl
    rw [hs1, hinv1]
    have hs2 := aux (F.restrict U.ι) S_U hSU (U.topIso.inv.hom r) (e1.hom.hom m')
    rw [show e2.hom.hom ((U.toScheme.presheaf.map (eqToHom hSU).op).hom (U.topIso.inv.hom r) •
          e1.hom.hom m') =
        U.topIso.inv.hom r • e2.hom.hom (e1.hom.hom m') from hs2]
    have hs3 : e3.hom.hom (U.topIso.inv.hom r • e2.hom.hom (e1.hom.hom m')) =
        (U.ι.appIso ⊤).inv (U.topIso.inv.hom r) • e3.hom.hom (e2.hom.hom (e1.hom.hom m')) := rfl
    rw [hs3, hinv2]
    exact auxX W_U hUtop r _
  exact
    { toFun := eAll.hom.hom
      invFun := eAll.inv.hom
      map_add' := map_add _
      map_smul' := hsmul
      left_inv := fun m => congrArg (fun k => k.hom m) eAll.hom_inv_id
      right_inv := fun m => congrArg (fun k => k.hom m) eAll.inv_hom_id }

/-- If `f : X ⟶ Y` is locally of finite type, then `cotangentSheaf f` is of finite type. -/
theorem isFiniteType_cotangentSheaf {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] :
    (cotangentSheaf f).IsFiniteType := by
  have hqc : (cotangentSheaf f).IsQuasicoherent := isQuasicoherent_cotangentSheaf f
  have hcov : ∀ x : X, ∃ (V : Y.Opens) (hV : IsAffineOpen V) (W : X.Opens) (hW : IsAffineOpen W),
      x ∈ W ∧ W ≤ f ⁻¹ᵁ V := by
    intro x
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f.base x) trivial
    obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ V) (x := x) hxV
    exact ⟨V, hV, W, hW, hxW, hWV⟩
  choose V hV W hW hxW hWV using hcov
  refine Stacks.AlgebraicGeometry.CoherentTFAE.isFiniteType_of_cover_isFiniteTildeOn
    (cotangentSheaf f) W (IsOpenCover.mk (top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ⟨x, hxW x⟩))
    hW fun x => ?_
  refine Stacks.AlgebraicGeometry.CoherentTFAE.isFiniteTildeOn_of_finite_specModule
    (cotangentSheaf f) (W x) (hW x) ?_
  let instAlg := algebraAppLE f (hWV x)
  have hft : Algebra.FiniteType Γ(Y, V x) Γ(X, W x) :=
    (RingHom.finiteType_algebraMap).mp (f.finiteType_appLE (hV x) (hW x) (hWV x))
  have hfinK : Module.Finite Γ(X, W x) Ω[Γ(X, W x) ⁄ Γ(Y, V x)] := KaehlerDifferential.finite _ _
  let eSec : Γ(cotangentSheaf f, W x) ≃ₗ[Γ(X, W x)] Ω[Γ(X, W x) ⁄ Γ(Y, V x)] :=
    cotangentSheafSectionsEquiv f (hV x) (hW x) (hWV x)
  have hfinSec : Module.Finite Γ(X, W x) Γ(cotangentSheaf f, W x) :=
    Module.Finite.equiv eSec.symm
  exact Module.Finite.equiv (specModuleEquivSections (cotangentSheaf f) (hW x)).symm

/-- The ramification ideal sheaf of a morphism `f : X ⟶ Y` locally of finite type: the zeroth
Fitting ideal of `cotangentSheaf f`. -/
def ramificationIdealOfHom {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] :
    X.IdealSheafData :=
  AlgebraicGeometry.fittingIdeal (cotangentSheaf f) 0

/-- The ramification ideal sheaf of a `RelativeCurveCover`. -/
abbrev ramificationIdeal {S : Scheme.{u}} {X D : RelativeSmoothCurve S}
    (cov : RelativeCurveCover S X D) : X.toScheme.IdealSheafData :=
  ramificationIdealOfHom cov.toHom

/-- For any cartesian square of schemes with locally-of-finite-type vertical morphisms `f` and
`f'`, `ramificationIdealOfHom` commutes with base change along `q_X`. -/
theorem ramificationIdealOfHom_comap_of_isPullback {X' X D' D : Scheme.{u}}
    (q_X : X' ⟶ X) (f' : X' ⟶ D') (f : X ⟶ D) (q_D : D' ⟶ D)
    (hpb : IsPullback q_X f' f q_D) [LocallyOfFiniteType f] [LocallyOfFiniteType f'] :
    (ramificationIdealOfHom f).comap q_X = ramificationIdealOfHom f' := by
  have hqc : (cotangentSheaf f).IsQuasicoherent := isQuasicoherent_cotangentSheaf f
  have hft : (cotangentSheaf f).IsFiniteType := isFiniteType_cotangentSheaf f
  have hqc' : (cotangentSheaf f').IsQuasicoherent := isQuasicoherent_cotangentSheaf f'
  have hft' : (cotangentSheaf f').IsFiniteType := isFiniteType_cotangentSheaf f'
  have hchart : ∀ x' : X', ∃ (V : D.affineOpens) (W : X.affineOpens) (V' : D'.affineOpens)
      (hWV : W.1 ≤ f ⁻¹ᵁ V.1) (hVV' : V'.1 ≤ q_D ⁻¹ᵁ V.1),
      x' ∈ q_X ⁻¹ᵁ W.1 ⊓ f' ⁻¹ᵁ V'.1 := by
    intro x'
    obtain ⟨V, hV, hxV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f.base (q_X.base x')) trivial
    obtain ⟨W, hW, hxW, hWV⟩ :=
      exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ V) (x := q_X.base x') hxV
    have hxV'0 : q_D.base (f'.base x') ∈ V := by
      have hw := congrArg (fun φ : X' ⟶ D => φ.base x') hpb.w
      change f.base (q_X.base x') = q_D.base (f'.base x') at hw
      rwa [← hw]
    obtain ⟨V', hV', hxV', hVV'⟩ :=
      exists_isAffineOpen_mem_and_subset (U := q_D ⁻¹ᵁ V) (x := f'.base x') hxV'0
    exact ⟨⟨V, hV⟩, ⟨W, hW⟩, ⟨V', hV'⟩, hWV, hVV', hxW, hxV'⟩
  choose V W V' hWV hVV' hx_mem using hchart
  let W' : X' → X'.affineOpens := fun x' =>
    ⟨q_X ⁻¹ᵁ (W x').1 ⊓ f' ⁻¹ᵁ (V' x').1, by
      have hp := Scheme.Hom.isPullback_resLE hpb (hVV' x') (hWV x') rfl
      exact .of_isIso hp.isoPullback.hom⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top W'
    (top_le_iff.mp fun x' _ => Opens.mem_iSup.mpr ⟨x', hx_mem x'⟩) fun x' => ?_
  have hcom : ((ramificationIdealOfHom f).comap q_X).ideal (W' x') =
      ((ramificationIdealOfHom f).ideal (W x')).map
        (q_X.appLE (W x').1 (W' x').1 inf_le_left).hom :=
    Stacks.IdealSheaf.ideal_comap_appLE _ q_X (W x') (W' x') inf_le_left
  let instAlg_f : Algebra Γ(D, (V x').1) Γ(X, (W x').1) := algebraAppLE f (hWV x')
  let instAlg_qD : Algebra Γ(D, (V x').1) Γ(D', (V' x').1) := algebraAppLE q_D (hVV' x')
  let instAlg_qX : Algebra Γ(X, (W x').1) Γ(X', (W' x').1) :=
    algebraAppLE q_X (inf_le_left : (W' x').1 ≤ q_X ⁻¹ᵁ (W x').1)
  let instAlg_f' : Algebra Γ(D', (V' x').1) Γ(X', (W' x').1) :=
    algebraAppLE f' (inf_le_right : (W' x').1 ≤ f' ⁻¹ᵁ (V' x').1)
  let instAlg_comp : Algebra Γ(D, (V x').1) Γ(X', (W' x').1) :=
    (f.appLE (V x').1 (W x').1 (hWV x') ≫ q_X.appLE (W x').1 (W' x').1 inf_le_left).hom.toAlgebra
  have htower1 : IsScalarTower Γ(D, (V x').1) Γ(D', (V' x').1) Γ(X', (W' x').1) :=
    .of_algebraMap_eq fun d => by
      change (f.appLE _ _ _ ≫ q_X.appLE _ _ _).hom d =
        (q_D.appLE _ _ _ ≫ f'.appLE _ _ _).hom d
      simp only [Scheme.Hom.appLE_comp_appLE, hpb.w]
  have htower2 : IsScalarTower Γ(D, (V x').1) Γ(X, (W x').1) Γ(X', (W' x').1) :=
    .of_algebraMap_eq fun _ => rfl
  have hiso_push : IsPushout (f.appLE (V x').1 (W x').1 (hWV x'))
      (q_D.appLE (V x').1 (V' x').1 (hVV' x'))
      (q_X.appLE (W x').1 (W' x').1 inf_le_left)
      (f'.appLE (V' x').1 (W' x').1 inf_le_right) :=
    ((AlgebraicGeometry.isIso_pushoutSection_iff hpb (hVV' x') (hWV x') rfl).mp
      (AlgebraicGeometry.isIso_pushoutSection_of_isAffineOpen hpb (hVV' x') (hWV x') rfl
        (V x').2 (V' x').2 (W x').2))
  have halg_push : Algebra.IsPushout Γ(D, (V x').1) Γ(D', (V' x').1) Γ(X, (W x').1) Γ(X', (W' x').1) :=
    CommRingCat.isPushout_iff_isPushout.mp hiso_push.flip
  let eL : Γ(cotangentSheaf f, (W x').1) ≃ₗ[Γ(X, (W x').1)]
      Ω[Γ(X, (W x').1) ⁄ Γ(D, (V x').1)] :=
    cotangentSheafSectionsEquiv f (V x').2 (W x').2 (hWV x')
  let eR : Γ(cotangentSheaf f', (W' x').1) ≃ₗ[Γ(X', (W' x').1)]
      Ω[Γ(X', (W' x').1) ⁄ Γ(D', (V' x').1)] :=
    cotangentSheafSectionsEquiv f' (V' x').2 (W' x').2 inf_le_right
  let eK : Γ(X', (W' x').1) ⊗[Γ(X, (W x').1)] Ω[Γ(X, (W x').1) ⁄ Γ(D, (V x').1)] ≃ₗ[Γ(X', (W' x').1)]
      Ω[Γ(X', (W' x').1) ⁄ Γ(D', (V' x').1)] :=
    KaehlerDifferential.tensorKaehlerEquiv Γ(D, (V x').1) Γ(D', (V' x').1)
      Γ(X, (W x').1) Γ(X', (W' x').1)
  have hft_left : Algebra.FiniteType Γ(D, (V x').1) Γ(X, (W x').1) :=
    (RingHom.finiteType_algebraMap).mp (f.finiteType_appLE (V x').2 (W x').2 (hWV x'))
  have hfin_K : Module.Finite Γ(X, (W x').1) Ω[Γ(X, (W x').1) ⁄ Γ(D, (V x').1)] :=
    KaehlerDifferential.finite _ _
  have hfin_K' : Module.Finite Γ(X', (W' x').1) Ω[Γ(X', (W' x').1) ⁄ Γ(D', (V' x').1)] :=
    Module.Finite.equiv eK
  have hfin_secL : Module.Finite Γ(X, (W x').1) Γ(cotangentSheaf f, (W x').1) :=
    Module.Finite.equiv eL.symm
  have hfin_secR : Module.Finite Γ(X', (W' x').1) Γ(cotangentSheaf f', (W' x').1) :=
    Module.Finite.equiv eR.symm
  have hfit_left : (ramificationIdealOfHom f).ideal (W x') =
      _root_.fittingIdeal (M := Ω[Γ(X, (W x').1) ⁄ Γ(D, (V x').1)]) 0 := by
    dsimp only [ramificationIdealOfHom]
    rw [AlgebraicGeometry.fittingIdeal_ideal (cotangentSheaf f) 0 (W x')]
    exact fittingIdeal_eq_of_linearEquiv_int eL 0
  have hfit_right : (ramificationIdealOfHom f').ideal (W' x') =
      _root_.fittingIdeal (M := Ω[Γ(X', (W' x').1) ⁄ Γ(D', (V' x').1)]) 0 := by
    dsimp only [ramificationIdealOfHom]
    rw [AlgebraicGeometry.fittingIdeal_ideal (cotangentSheaf f') 0 (W' x')]
    exact fittingIdeal_eq_of_linearEquiv_int eR 0
  have hfit_base :=
    ((fittingIdeal_basic_properties.{u, u, u, u} (R := Γ(X, (W x').1))
      (M := Ω[Γ(X, (W x').1) ⁄ Γ(D, (V x').1)])).2.2.1 Γ(X', (W' x').1) 0).symm
  rw [hcom, hfit_left, hfit_right]
  change Ideal.map (algebraMap Γ(X, (W x').1) Γ(X', (W' x').1))
      (_root_.fittingIdeal (M := Ω[Γ(X, (W x').1) ⁄ Γ(D, (V x').1)]) ((0 : ℕ) : ℤ)) = _
  rw [hfit_base]
  exact fittingIdeal_eq_of_linearEquiv_int eK 0

/-- For a standard smooth algebra of relative dimension `1`, the module of Kähler differentials
is free of rank `1`. -/
theorem kaehlerDifferentialEquivSelfOfIsStandardSmooth {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (hs : Algebra.IsStandardSmoothOfRelativeDimension 1 A B) :
    Nonempty (Ω[B ⁄ A] ≃ₗ[B] B) := by
  obtain ⟨ι, σ, hfinσ, hfinι, P, hPdim⟩ := hs.out
  let fι : Fintype ι := Fintype.ofFinite ι
  let fσ : Fintype σ := Fintype.ofFinite σ
  let fRange : Fintype (Set.range P.map) := Fintype.ofFinite _
  let fCompl : Fintype ((Set.range P.map)ᶜ : Set ι) := Fintype.ofFinite _
  have hcard : @Fintype.card _ fCompl = 1 := by
    rw [@Fintype.card_compl_set ι fι (Set.range P.map) fRange fCompl]
    have hrange : @Fintype.card _ fRange = @Fintype.card σ fσ := by
      rw [← @Nat.card_eq_fintype_card _ fRange, ← @Nat.card_eq_fintype_card σ fσ]
      exact Nat.card_congr (Equiv.ofInjective P.map P.map_inj).symm
    rw [hrange, ← @Nat.card_eq_fintype_card ι fι, ← @Nat.card_eq_fintype_card σ fσ]
    exact hPdim
  obtain ⟨u, hu⟩ := (@Fintype.card_eq_one_iff _ fCompl).mp hcard
  let eIdx : ((Set.range P.map)ᶜ : Set ι) ≃ PUnit.{u + 1} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => u
      left_inv := fun y => (hu y).symm
      right_inv := fun _ => rfl }
  exact ⟨P.basisKaehler.equivFun.trans
    ((LinearEquiv.funCongrLeft B B eIdx.symm).trans (LinearEquiv.funUnique PUnit.{u + 1} B B))⟩

/-- Transferring `RingHom.IsStandardSmoothOfRelativeDimension 1` to any `Localization.Away t`
model `T`. -/
theorem isStandardSmoothOfRelativeDimension_of_isLocalization_away {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T] [Algebra S T] (f : R →+* S) (t : S)
    [IsLocalization.Away t T]
    (hstd : RingHom.IsStandardSmoothOfRelativeDimension 1
      ((algebraMap S (Localization.Away t)).comp f)) :
    RingHom.IsStandardSmoothOfRelativeDimension 1 ((algebraMap S T).comp f) := by
  let e : Localization.Away t ≃ₐ[S] T :=
    IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t) T
  have hcomp : ((e.toRingEquiv : Localization.Away t →+* T).comp
      ((algebraMap S (Localization.Away t)).comp f)) = (algebraMap S T).comp f := by
    ext r
    exact e.commutes (f r)
  rw [← hcomp]
  have he : RingHom.IsStandardSmoothOfRelativeDimension 0
      (e.toRingEquiv : Localization.Away t →+* T) :=
    RingHom.IsStandardSmoothOfRelativeDimension.equiv e.toRingEquiv
  have h01 := he.comp hstd
  rwa [zero_add] at h01

/-- Helper: shrinking an affine open `V₀` to a basic open `X.basicOpen t` preserves
`RingHom.IsStandardSmoothOfRelativeDimension 1`. -/
theorem isStandardSmoothOfRelativeDimension_basicOpen {S X : Scheme.{u}} (f : X ⟶ S)
    {U : S.Opens} {V₀ : X.Opens} (hV₀ : IsAffineOpen V₀) (hV₀U : V₀ ≤ f ⁻¹ᵁ U)
    (t : Γ(X, V₀))
    (hstd : RingHom.IsStandardSmoothOfRelativeDimension 1
      ((algebraMap Γ(X, V₀) (Localization.Away t)).comp (f.appLE U V₀ hV₀U).hom)) :
    RingHom.IsStandardSmoothOfRelativeDimension 1
      (f.appLE U (X.basicOpen t) ((X.basicOpen_le t).trans hV₀U)).hom := by
  have h : RingHom.IsStandardSmoothOfRelativeDimension 1
      ((algebraMap Γ(X, V₀) Γ(X, X.basicOpen t)).comp (f.appLE U V₀ hV₀U).hom) :=
    @isStandardSmoothOfRelativeDimension_of_isLocalization_away _ _ Γ(X, X.basicOpen t)
      _ _ _ _ (f.appLE U V₀ hV₀U).hom t (hV₀.isLocalization_basicOpen t) hstd
  have hmap : (algebraMap Γ(X, V₀) Γ(X, X.basicOpen t)).comp (f.appLE U V₀ hV₀U).hom =
      (f.appLE U (X.basicOpen t) ((X.basicOpen_le t).trans hV₀U)).hom := by
    change (X.presheaf.map (homOfLE (X.basicOpen_le t)).op).hom.comp (f.appLE U V₀ hV₀U).hom = _
    rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_map]
  rwa [hmap] at h

/-- Around any point `x : X` of a `RelativeCurveCover S X D`, there exist affine opens
`U_S ⊆ S`, `V ⊆ D`, `W ⊆ X` (`x ∈ W`, `W ≤ cov.toHom ⁻¹ᵁ V`, `V ≤ D.str ⁻¹ᵁ U_S`) and a
section `g : Γ(X.toScheme, W)` presenting `Ω[Γ(X, W) ⁄ Γ(D, V)] ≃ₗ Γ(X, W) ⧸ Ideal.span {g}`
and cutting out `ramificationIdeal cov` on `W`. -/
theorem exists_chart_ramificationIdeal_eq_span {S : Scheme.{u}} {X D : RelativeSmoothCurve S}
    (cov : RelativeCurveCover S X D) (x : X.toScheme) :
    ∃ (U_S : S.affineOpens) (V : D.toScheme.affineOpens) (W : X.toScheme.affineOpens)
      (_hxW : x ∈ W.1) (hVU : V.1 ≤ D.str ⁻¹ᵁ U_S.1) (hWV : W.1 ≤ cov.toHom ⁻¹ᵁ V.1)
      (g : Γ(X.toScheme, W.1)),
      let _instAlgD : Algebra Γ(S, U_S.1) Γ(D.toScheme, V.1) := algebraAppLE D.str hVU
      let _instAlgX : Algebra Γ(S, U_S.1) Γ(X.toScheme, W.1) :=
        algebraAppLE X.str (hWV.trans (by
          rw [← cov.over, Scheme.Hom.comp_preimage]
          exact fun _ h => hVU h))
      let instAlgXD : Algebra Γ(D.toScheme, V.1) Γ(X.toScheme, W.1) :=
        algebraAppLE cov.toHom hWV
      RingHom.IsStandardSmoothOfRelativeDimension 1 (D.str.appLE U_S.1 V.1 hVU).hom ∧
        RingHom.IsStandardSmoothOfRelativeDimension 1
          (X.str.appLE U_S.1 W.1 (hWV.trans (by
            rw [← cov.over, Scheme.Hom.comp_preimage]
            exact fun _ h => hVU h))).hom ∧
        Nonempty (Ω[Γ(X.toScheme, W.1) ⁄ Γ(D.toScheme, V.1)] ≃ₗ[Γ(X.toScheme, W.1)]
          (Γ(X.toScheme, W.1) ⧸ Ideal.span {g})) ∧
        (ramificationIdeal cov).ideal W = Ideal.span {g} := by
  let y := cov.toHom.base x
  let s := D.str.base y
  have hsx : X.str.base x = s := by
    have h := congrArg (fun φ : X.toScheme ⟶ S => φ.base x) cov.over
    exact h.symm
  obtain ⟨U_S, hUS, hsU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := s) trivial
  obtain ⟨V₀, hV₀, hyV₀, hV₀U⟩ := exists_isAffineOpen_mem_and_subset (U := D.str ⁻¹ᵁ U_S) (x := y) hsU
  have hlocD : (D.str.appLE U_S V₀ hV₀U).hom.Locally
      (RingHom.IsStandardSmoothOfRelativeDimension 1) :=
    HasRingHomProperty.appLE (@SmoothOfRelativeDimension 1) D.str
      D.smoothRelDim ⟨U_S, hUS⟩ ⟨V₀, hV₀⟩ hV₀U
  obtain ⟨sD, hsD_top, hsD_std⟩ := hlocD
  obtain ⟨tD, htD_mem, htD_not⟩ :
      ∃ t ∈ sD, t ∉ (hV₀.primeIdealOf ⟨y, hyV₀⟩).asIdeal := by
    by_contra h
    push Not at h
    exact (hV₀.primeIdealOf ⟨y, hyV₀⟩).isPrime.ne_top
      ((Ideal.eq_top_iff_one _).mpr (Ideal.span_le.mpr h (hsD_top.symm ▸ Submodule.mem_top)))
  let V : D.toScheme.Opens := D.toScheme.basicOpen tD
  have hVaff : IsAffineOpen V := hV₀.basicOpen tD
  have hVU : V ≤ D.str ⁻¹ᵁ U_S := (D.toScheme.basicOpen_le tD).trans hV₀U
  have hyV : y ∈ V := by
    have hmem : (hV₀.primeIdealOf ⟨y, hyV₀⟩ : Spec Γ(D.toScheme, V₀)) ∈
        hV₀.fromSpec ⁻¹ᵁ D.toScheme.basicOpen tD := by
      rw [hV₀.fromSpec_preimage_basicOpen]
      exact htD_not
    have hfrom : hV₀.fromSpec (hV₀.primeIdealOf ⟨y, hyV₀⟩) = y :=
      hV₀.fromSpec_primeIdealOf ⟨y, hyV₀⟩
    exact hfrom ▸ hmem
  have hstdD : RingHom.IsStandardSmoothOfRelativeDimension 1 (D.str.appLE U_S V hVU).hom :=
    isStandardSmoothOfRelativeDimension_basicOpen D.str hV₀ hV₀U tD (hsD_std tD htD_mem)
  obtain ⟨W₀, hW₀, hxW₀, hW₀V⟩ :=
    exists_isAffineOpen_mem_and_subset (U := cov.toHom ⁻¹ᵁ V) (x := x) hyV
  have hW₀U : W₀ ≤ X.str ⁻¹ᵁ U_S := hW₀V.trans (by
    rw [← cov.over, Scheme.Hom.comp_preimage]
    exact fun _ h => hVU h)
  have hlocX : (X.str.appLE U_S W₀ hW₀U).hom.Locally
      (RingHom.IsStandardSmoothOfRelativeDimension 1) :=
    HasRingHomProperty.appLE (@SmoothOfRelativeDimension 1) X.str
      X.smoothRelDim ⟨U_S, hUS⟩ ⟨W₀, hW₀⟩ hW₀U
  obtain ⟨sX, hsX_top, hsX_std⟩ := hlocX
  obtain ⟨tX, htX_mem, htX_not⟩ :
      ∃ t ∈ sX, t ∉ (hW₀.primeIdealOf ⟨x, hxW₀⟩).asIdeal := by
    by_contra h
    push Not at h
    exact (hW₀.primeIdealOf ⟨x, hxW₀⟩).isPrime.ne_top
      ((Ideal.eq_top_iff_one _).mpr (Ideal.span_le.mpr h (hsX_top.symm ▸ Submodule.mem_top)))
  let W : X.toScheme.Opens := X.toScheme.basicOpen tX
  have hWaff : IsAffineOpen W := hW₀.basicOpen tX
  have hWV : W ≤ cov.toHom ⁻¹ᵁ V := (X.toScheme.basicOpen_le tX).trans hW₀V
  have hWU : W ≤ X.str ⁻¹ᵁ U_S := (X.toScheme.basicOpen_le tX).trans hW₀U
  have hxW : x ∈ W := by
    have hmem : (hW₀.primeIdealOf ⟨x, hxW₀⟩ : Spec Γ(X.toScheme, W₀)) ∈
        hW₀.fromSpec ⁻¹ᵁ X.toScheme.basicOpen tX := by
      rw [hW₀.fromSpec_preimage_basicOpen]
      exact htX_not
    have hfrom : hW₀.fromSpec (hW₀.primeIdealOf ⟨x, hxW₀⟩) = x :=
      hW₀.fromSpec_primeIdealOf ⟨x, hxW₀⟩
    exact hfrom ▸ hmem
  have hstdX : RingHom.IsStandardSmoothOfRelativeDimension 1 (X.str.appLE U_S W hWU).hom :=
    isStandardSmoothOfRelativeDimension_basicOpen X.str hW₀ hW₀U tX (hsX_std tX htX_mem)
  let instAlgD : Algebra Γ(S, U_S) Γ(D.toScheme, V) := algebraAppLE D.str hVU
  let instAlgX : Algebra Γ(S, U_S) Γ(X.toScheme, W) := algebraAppLE X.str hWU
  let instAlgXD : Algebra Γ(D.toScheme, V) Γ(X.toScheme, W) := algebraAppLE cov.toHom hWV
  have htower : IsScalarTower Γ(S, U_S) Γ(D.toScheme, V) Γ(X.toScheme, W) :=
    .of_algebraMap_eq fun a => by
      change (X.str.appLE U_S W hWU).hom a =
        (cov.toHom.appLE V W hWV).hom ((D.str.appLE U_S V hVU).hom a)
      rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
      simp only [cov.over]
  obtain ⟨eD⟩ := kaehlerDifferentialEquivSelfOfIsStandardSmooth hstdD.toAlgebra
  obtain ⟨eX⟩ := kaehlerDifferentialEquivSelfOfIsStandardSmooth hstdX.toAlgebra
  let α : Γ(X.toScheme, W) →ₗ[Γ(X.toScheme, W)] Ω[Γ(X.toScheme, W) ⁄ Γ(S, U_S)] :=
    (KaehlerDifferential.mapBaseChange Γ(S, U_S) Γ(D.toScheme, V) Γ(X.toScheme, W)).comp
      ((TensorProduct.AlgebraTensorModule.rid Γ(D.toScheme, V) Γ(X.toScheme, W)
          Γ(X.toScheme, W)).symm.trans
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Γ(X.toScheme, W) _)
          eD.symm)).toLinearMap
  let φ : Γ(X.toScheme, W) →ₗ[Γ(X.toScheme, W)] Γ(X.toScheme, W) := eX.toLinearMap.comp α
  let g : Γ(X.toScheme, W) := φ 1
  have hex := KaehlerDifferential.exact_mapBaseChange_map Γ(S, U_S) Γ(D.toScheme, V) Γ(X.toScheme, W)
  have hsurj : Function.Surjective
      (KaehlerDifferential.map Γ(S, U_S) Γ(D.toScheme, V) Γ(X.toScheme, W) Γ(X.toScheme, W)) :=
    KaehlerDifferential.map_surjective Γ(S, U_S) Γ(D.toScheme, V) Γ(X.toScheme, W)
  let ψ : Γ(X.toScheme, W) →ₗ[Γ(X.toScheme, W)] Ω[Γ(X.toScheme, W) ⁄ Γ(D.toScheme, V)] :=
    (KaehlerDifferential.map Γ(S, U_S) Γ(D.toScheme, V) Γ(X.toScheme, W) Γ(X.toScheme, W)).comp
      eX.symm.toLinearMap
  have hψ_surj : Function.Surjective ψ := hsurj.comp eX.symm.surjective
  have hψ_ker : LinearMap.ker ψ = (Ideal.span {g} : Submodule Γ(X.toScheme, W) Γ(X.toScheme, W)) := by
    rw [LinearMap.ker_comp]
    have hker_eq_range : LinearMap.ker
        (KaehlerDifferential.map Γ(S, U_S) Γ(D.toScheme, V) Γ(X.toScheme, W) Γ(X.toScheme, W)) =
        LinearMap.range
          (KaehlerDifferential.mapBaseChange Γ(S, U_S) Γ(D.toScheme, V) Γ(X.toScheme, W)) :=
      Submodule.ext fun z => hex z
    have hrange : LinearMap.range
        (KaehlerDifferential.mapBaseChange Γ(S, U_S) Γ(D.toScheme, V) Γ(X.toScheme, W)) =
        LinearMap.range α := by
      dsimp only [α]
      rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    rw [hker_eq_range, hrange]
    ext z
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearMap.mem_range,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, ?_⟩
      calc z = eX (eX.symm z) := (eX.apply_symm_apply z).symm
        _ = eX (α r) := congrArg eX hr.symm
        _ = φ r := rfl
        _ = φ (r • 1) := by simp
        _ = r • φ 1 := φ.map_smul r 1
        _ = g * r := by rw [smul_eq_mul, mul_comm]
    · rintro ⟨r, rfl⟩
      refine ⟨r, eX.injective ?_⟩
      calc eX (α r) = φ r := rfl
        _ = φ (r • 1) := by simp
        _ = r • φ 1 := φ.map_smul r 1
        _ = g * r := by rw [smul_eq_mul, mul_comm]
        _ = eX (eX.symm (g * r)) := (eX.apply_symm_apply (g * r)).symm
  let eQuot : Ω[Γ(X.toScheme, W) ⁄ Γ(D.toScheme, V)] ≃ₗ[Γ(X.toScheme, W)]
      (Γ(X.toScheme, W) ⧸ Ideal.span {g}) :=
    (ψ.quotKerEquivOfSurjective hψ_surj).symm.trans (Submodule.quotEquivOfEq _ _ hψ_ker)
  refine ⟨⟨U_S, hUS⟩, ⟨V, hVaff⟩, ⟨W, hWaff⟩, hxW, hVU, hWV, g, hstdD, hstdX, ⟨eQuot⟩, ?_⟩
  have hqc : (cotangentSheaf cov.toHom).IsQuasicoherent := isQuasicoherent_cotangentSheaf cov.toHom
  have hft : (cotangentSheaf cov.toHom).IsFiniteType := isFiniteType_cotangentSheaf cov.toHom
  have hft_cov : Algebra.FiniteType Γ(D.toScheme, V) Γ(X.toScheme, W) :=
    (RingHom.finiteType_algebraMap).mp (cov.toHom.finiteType_appLE hVaff hWaff hWV)
  have hfinK : Module.Finite Γ(X.toScheme, W) Ω[Γ(X.toScheme, W) ⁄ Γ(D.toScheme, V)] :=
    KaehlerDifferential.finite _ _
  have hfinSec : Module.Finite Γ(X.toScheme, W) Γ(cotangentSheaf cov.toHom, W) :=
    Module.Finite.equiv (cotangentSheafSectionsEquiv cov.toHom hVaff hWaff hWV).symm
  dsimp only [ramificationIdeal, ramificationIdealOfHom]
  rw [AlgebraicGeometry.fittingIdeal_ideal (cotangentSheaf cov.toHom) 0 ⟨W, hWaff⟩,
    fittingIdeal_eq_of_linearEquiv_int (cotangentSheafSectionsEquiv cov.toHom hVaff hWaff hWV) 0,
    fittingIdeal_eq_of_linearEquiv_int eQuot 0]
  exact ((fittingIdeal_basic_properties.{u, u, u, u} (R := Γ(X.toScheme, W))
    (M := Γ(X.toScheme, W) ⧸ Ideal.span {g})).2.2.2.2.2.2.2 (Ideal.span {g})).trans rfl

end CotangentFitting

section FlatFiniteRamification

/-- Lift an `R`-derivation `S → M` (defined with respect to `Module.compHom M (algebraMap R S)`)
to an `S`-linear map `Ω[S / R] →ₗ[S] M`. -/
def derivationLiftOfComp {R S M : Type u} [CommRing R] [CommRing S] [AddCommGroup M]
    [Algebra R S] [Module S M]
    (d : @Derivation R S M _ _ _ _ _ (Module.compHom M (algebraMap R S))) :
    Ω[S ⁄ R] →ₗ[S] M :=
  @Derivation.liftKaehlerDifferential R S _ _ _ M _
    (Module.compHom M (algebraMap R S)) _
    (@IsScalarTower.mk R S M _ _ (Module.compHom M (algebraMap R S)).toSMul
      fun r a m => by
        rw [Algebra.smul_def, mul_smul]
        rfl)
    d

/-- `derivationLiftOfComp d` precomposed with `KaehlerDifferential.D` equals `d`. -/
theorem derivationLiftOfComp_D {R S M : Type u} [CommRing R] [CommRing S] [AddCommGroup M]
    [Algebra R S] [Module S M]
    (d : @Derivation R S M _ _ _ _ _ (Module.compHom M (algebraMap R S))) (x : S) :
    derivationLiftOfComp d (KaehlerDifferential.D R S x) = d x :=
  @Derivation.liftKaehlerDifferential_comp_D R S _ _ _ M _
    (Module.compHom M (algebraMap R S)) _
    (@IsScalarTower.mk R S M _ _ (Module.compHom M (algebraMap R S)).toSMul
      fun r a m => by
        rw [Algebra.smul_def, mul_smul]
        rfl)
    d x

/-- Localization at a submonoid `pC` of the top algebra commutes with relative Kähler
differentials over a fixed base `B_D`. -/
def localizationKaehlerTop {B_D B_C R_C : Type u}
    [CommRing B_D] [CommRing B_C] [CommRing R_C]
    [Algebra B_D B_C] [Algebra B_C R_C] [Algebra B_D R_C]
    [IsScalarTower B_D B_C R_C]
    (pC : Submonoid B_C) [IsLocalization pC R_C] :
    R_C ⊗[B_C] Ω[B_C ⁄ B_D] ≃ₗ[R_C] Ω[R_C ⁄ B_D] := by
  let M := R_C ⊗[B_C] Ω[B_C ⁄ B_D]
  let d₀ : B_C → M := fun b => (1 : R_C) ⊗ₜ[B_C] KaehlerDifferential.D B_D B_C b
  have hd₀_add : ∀ x y : B_C, d₀ (x + y) = d₀ x + d₀ y := fun x y => by
    simp [d₀, map_add, TensorProduct.tmul_add]
  have hd₀_mul : ∀ x y : B_C,
      d₀ (x * y) = algebraMap B_C R_C x • d₀ y + algebraMap B_C R_C y • d₀ x := fun x y => by
    dsimp only [d₀]
    rw [Derivation.leibniz, TensorProduct.tmul_add, ← TensorProduct.smul_tmul,
      ← TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def, mul_one, mul_one,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      mul_one, mul_one]
  have hd₀_alg : ∀ r : B_D, d₀ (algebraMap B_D B_C r) = 0 := fun r => by
    simp [d₀]
  let inv : pC → R_C := fun s => ((IsLocalization.map_units R_C s).unit⁻¹ : R_Cˣ)
  have hmul_inv : ∀ s : pC, algebraMap B_C R_C s.1 * inv s = 1 :=
    fun s => (IsLocalization.map_units R_C s).mul_val_inv
  have hinv_mul : ∀ s₁ s₂ : pC, inv (s₁ * s₂) = inv s₁ * inv s₂ := fun s₁ s₂ => by
    apply (IsLocalization.map_units R_C (s₁ * s₂)).mul_left_cancel
    rw [hmul_inv, Submonoid.coe_mul, map_mul]
    calc (1 : R_C) = (algebraMap B_C R_C s₁.1 * inv s₁) * (algebraMap B_C R_C s₂.1 * inv s₂) := by
          rw [hmul_inv, hmul_inv, one_mul]
      _ = _ := by ring
  have hmk_inv : ∀ b (s : pC), IsLocalization.mk' R_C b s = algebraMap B_C R_C b * inv s :=
    fun b s => by
      apply (IsLocalization.map_units R_C s).mul_left_cancel
      rw [IsLocalization.mk'_spec', mul_left_comm, hmul_inv, mul_one]
  let val : B_C → pC → M := fun b s =>
    inv s • d₀ b - (inv s ^ 2 * algebraMap B_C R_C b) • d₀ s.1
  have hval_eq : ∀ b₁ b₂ : B_C, ∀ s₁ s₂ : pC,
      IsLocalization.mk' R_C b₁ s₁ = IsLocalization.mk' R_C b₂ s₂ →
      val b₁ s₁ = val b₂ s₂ := by
    intro b₁ b₂ s₁ s₂ hmk
    have heq_alg : algebraMap B_C R_C (s₂.1 * b₁) = algebraMap B_C R_C (s₁.1 * b₂) := by
      rw [map_mul, map_mul, ← IsLocalization.mk'_spec' R_C b₁ s₁,
        ← IsLocalization.mk'_spec' R_C b₂ s₂, hmk]
      ring
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists pC R_C).mp heq_alg
    have hc' : c.1 * (s₂.1 * b₁ - s₁.1 * b₂) = 0 := by rw [mul_sub, hc, sub_self]
    have hd_mul := hd₀_mul c.1 (s₂.1 * b₁ - s₁.1 * b₂)
    have hzero : d₀ (c.1 * (s₂.1 * b₁ - s₁.1 * b₂)) = 0 := by rw [hc', show d₀ 0 = 0 by simp [d₀]]
    have hdiff_zero : algebraMap B_C R_C (s₂.1 * b₁ - s₁.1 * b₂) = 0 := by
      rw [map_sub, sub_eq_zero, heq_alg]
    rw [hdiff_zero, zero_smul, add_zero] at hd_mul
    have huc : IsUnit (algebraMap B_C R_C c.1) := IsLocalization.map_units R_C c
    have hd_sub_zero : d₀ (s₂.1 * b₁ - s₁.1 * b₂) = 0 := by
      have h1 : huc.unit • d₀ (s₂.1 * b₁ - s₁.1 * b₂) = 0 := by rw [Units.smul_def, huc.unit_spec, ← hd_mul, hzero]
      rw [← inv_smul_smul huc.unit (d₀ (s₂.1 * b₁ - s₁.1 * b₂)), h1, smul_zero]
    have hd_s : d₀ (s₂.1 * b₁) = d₀ (s₁.1 * b₂) := by
      have hsub : d₀ (s₂.1 * b₁) + d₀ (-(s₁.1 * b₂)) = 0 := by rw [← hd₀_add, ← sub_eq_add_neg, hd_sub_zero]
      have hneg : d₀ (-(s₁.1 * b₂)) = -d₀ (s₁.1 * b₂) := by dsimp only [d₀]; rw [map_neg, TensorProduct.tmul_neg]
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, ← hneg]; exact hsub)
    rw [hd₀_mul s₂.1 b₁, hd₀_mul s₁.1 b₂] at hd_s
    have hstep := congrArg (fun m : M => (inv s₁ * inv s₂) • m) hd_s
    have hb₁_mk : algebraMap B_C R_C b₁ * inv s₁ = IsLocalization.mk' R_C b₁ s₁ := (hmk_inv b₁ s₁).symm
    have hb₂_mk : algebraMap B_C R_C b₂ * inv s₂ = IsLocalization.mk' R_C b₂ s₂ := (hmk_inv b₂ s₂).symm
    have hs₁_inv : inv s₁ * inv s₂ * algebraMap B_C R_C s₁.1 = inv s₂ := by rw [mul_right_comm, mul_comm (inv s₁), hmul_inv, one_mul]
    have hs₂_inv : inv s₁ * inv s₂ * algebraMap B_C R_C s₂.1 = inv s₁ := by rw [mul_assoc, mul_comm (inv s₂), hmul_inv, mul_one]
    have hc1 : inv s₁ * inv s₂ * algebraMap B_C R_C b₁ = inv s₂ ^ 2 * algebraMap B_C R_C b₂ := by
      calc _ = inv s₂ * (algebraMap B_C R_C b₁ * inv s₁) := by ring
        _ = inv s₂ * (algebraMap B_C R_C b₂ * inv s₂) := by rw [hb₁_mk, hmk, ← hb₂_mk]
        _ = _ := by ring
    have hc2 : inv s₁ * inv s₂ * algebraMap B_C R_C b₂ = inv s₁ ^ 2 * algebraMap B_C R_C b₁ := by
      calc _ = inv s₁ * (algebraMap B_C R_C b₂ * inv s₂) := by ring
        _ = inv s₁ * (algebraMap B_C R_C b₁ * inv s₁) := by rw [hb₂_mk, ← hmk, ← hb₁_mk]
        _ = _ := by ring
    simp only [smul_add, smul_smul, hs₁_inv, hs₂_inv, hc1, hc2] at hstep
    dsimp only [val]
    rw [sub_eq_sub_iff_add_eq_add]
    exact hstep
  let toFun : R_C → M := fun r => (IsLocalization.mk'_surjective pC r).choose |> fun p => val p.1 p.2
  have htoFun_mk : ∀ b s, toFun (IsLocalization.mk' R_C b s) = val b s := fun b s => by
    dsimp only [toFun]
    have hsp := (IsLocalization.mk'_surjective pC (IsLocalization.mk' R_C b s)).choose_spec
    dsimp only at hsp
    exact hval_eq _ b _ s hsp
  let modBD : Module B_D M := Module.compHom M (algebraMap B_D R_C)
  let derTop : @Derivation B_D R_C M _ _ _ _ _ modBD :=
    { toFun := toFun
      map_add' := fun x y => by
        obtain ⟨⟨b₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective pC x
        obtain ⟨⟨b₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective pC y
        rw [← IsLocalization.mk'_add, htoFun_mk, htoFun_mk, htoFun_mk]
        have hs12 := hinv_mul s₁ s₂
        have c_b1 : inv s₁ * inv s₂ * algebraMap B_C R_C s₂.1 = inv s₁ := by rw [mul_assoc, mul_comm (inv s₂), hmul_inv, mul_one]
        have c_b2 : inv s₁ * inv s₂ * algebraMap B_C R_C s₁.1 = inv s₂ := by rw [mul_right_comm, mul_comm (inv s₁), hmul_inv, one_mul]
        have c_s2 : (inv s₁ * inv s₂) ^ 2 * (algebraMap B_C R_C b₁ * algebraMap B_C R_C s₂.1 + algebraMap B_C R_C b₂ * algebraMap B_C R_C s₁.1) * algebraMap B_C R_C s₁.1 =
            inv s₁ * inv s₂ * algebraMap B_C R_C b₁ + inv s₂ ^ 2 * algebraMap B_C R_C b₂ := by
          calc _ = inv s₁ * inv s₂ * (algebraMap B_C R_C s₁.1 * inv s₁) * (algebraMap B_C R_C s₂.1 * inv s₂) * algebraMap B_C R_C b₁ +
                inv s₂ ^ 2 * (algebraMap B_C R_C s₁.1 * inv s₁) ^ 2 * algebraMap B_C R_C b₂ := by ring
            _ = _ := by rw [hmul_inv s₁, hmul_inv s₂]; ring
        have c_s1 : (inv s₁ * inv s₂) ^ 2 * (algebraMap B_C R_C b₁ * algebraMap B_C R_C s₂.1 + algebraMap B_C R_C b₂ * algebraMap B_C R_C s₁.1) * algebraMap B_C R_C s₂.1 =
            inv s₁ ^ 2 * algebraMap B_C R_C b₁ + inv s₁ * inv s₂ * algebraMap B_C R_C b₂ := by
          calc _ = inv s₁ ^ 2 * (algebraMap B_C R_C s₂.1 * inv s₂) ^ 2 * algebraMap B_C R_C b₁ +
                inv s₁ * inv s₂ * (algebraMap B_C R_C s₁.1 * inv s₁) * (algebraMap B_C R_C s₂.1 * inv s₂) * algebraMap B_C R_C b₂ := by ring
            _ = _ := by rw [hmul_inv s₁, hmul_inv s₂]; ring
        dsimp only [val]
        simp only [hd₀_add, hd₀_mul, map_mul, map_add, Submonoid.coe_mul, hs12, smul_add, smul_smul, c_b1, c_b2, c_s2, c_s1, add_smul]
        abel
      map_smul' := fun r x => by
        obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective pC x
        have hmul_mk : r • IsLocalization.mk' R_C b s = IsLocalization.mk' R_C (algebraMap B_D B_C r * b) s := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply B_D B_C R_C r, hmk_inv, hmk_inv, map_mul]; ring
        rw [hmul_mk, htoFun_mk, htoFun_mk]
        dsimp only [val]
        rw [hd₀_mul, hd₀_alg, smul_zero, add_zero, map_mul, ← IsScalarTower.algebraMap_apply B_D B_C R_C r, RingHom.id_apply]
        change inv s • (algebraMap B_D R_C r • d₀ b) - (inv s ^ 2 * (algebraMap B_D R_C r * algebraMap B_C R_C b)) • d₀ s.1 =
          algebraMap B_D R_C r • (inv s • d₀ b - (inv s ^ 2 * algebraMap B_C R_C b) • d₀ s.1)
        rw [smul_smul, smul_sub, smul_smul, smul_smul, mul_comm (inv s), mul_comm (algebraMap B_D R_C r) (algebraMap B_C R_C b),
          ← mul_assoc, mul_comm (inv s ^ 2 * algebraMap B_C R_C b)]
      map_one_eq_zero' := by
        have hinv1 : inv (1 : pC) = 1 := by
          have h := hmul_inv (1 : pC); rw [Submonoid.coe_one, map_one, one_mul] at h; exact h
        have h1 : (1 : R_C) = IsLocalization.mk' R_C (1 : B_C) (1 : pC) := by
          rw [hmk_inv 1 1, map_one, one_mul, hinv1]
        rw [h1]; change toFun (IsLocalization.mk' R_C (1 : B_C) (1 : pC)) = 0
        rw [htoFun_mk]; simp [val, d₀]
      leibniz' := fun x y => by
        obtain ⟨⟨b₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective pC x
        obtain ⟨⟨b₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective pC y
        change toFun (IsLocalization.mk' R_C b₁ s₁ * IsLocalization.mk' R_C b₂ s₂) =
          IsLocalization.mk' R_C b₁ s₁ • toFun (IsLocalization.mk' R_C b₂ s₂) +
            IsLocalization.mk' R_C b₂ s₂ • toFun (IsLocalization.mk' R_C b₁ s₁)
        rw [← IsLocalization.mk'_mul, htoFun_mk, htoFun_mk, htoFun_mk]
        have hs12 := hinv_mul s₁ s₂; have hb₁ := hmk_inv b₁ s₁; have hb₂ := hmk_inv b₂ s₂
        have c_s2 : (inv s₁ * inv s₂) ^ 2 * (algebraMap B_C R_C b₁ * algebraMap B_C R_C b₂) * algebraMap B_C R_C s₁.1 =
            algebraMap B_C R_C b₁ * inv s₁ * (inv s₂ ^ 2 * algebraMap B_C R_C b₂) := by
          calc _ = (algebraMap B_C R_C s₁.1 * inv s₁) * (algebraMap B_C R_C b₁ * inv s₁ * (inv s₂ ^ 2 * algebraMap B_C R_C b₂)) := by ring
            _ = _ := by rw [hmul_inv s₁, one_mul]
        have c_s1 : (inv s₁ * inv s₂) ^ 2 * (algebraMap B_C R_C b₁ * algebraMap B_C R_C b₂) * algebraMap B_C R_C s₂.1 =
            algebraMap B_C R_C b₂ * inv s₂ * (inv s₁ ^ 2 * algebraMap B_C R_C b₁) := by
          calc _ = (algebraMap B_C R_C s₂.1 * inv s₂) * (algebraMap B_C R_C b₂ * inv s₂ * (inv s₁ ^ 2 * algebraMap B_C R_C b₁)) := by ring
            _ = _ := by rw [hmul_inv s₂, one_mul]
        have c_b2 : inv s₁ * inv s₂ * algebraMap B_C R_C b₁ = algebraMap B_C R_C b₁ * inv s₁ * inv s₂ := by ring
        have c_b1 : inv s₁ * inv s₂ * algebraMap B_C R_C b₂ = algebraMap B_C R_C b₂ * inv s₂ * inv s₁ := by ring
        dsimp only [val]
        simp only [hd₀_mul, map_mul, Submonoid.coe_mul, hs12, hb₁, hb₂, smul_add, smul_sub, smul_smul, c_s2, c_s1, c_b2, c_b1]
        abel }
  let φ : M →ₗ[R_C] Ω[R_C ⁄ B_D] := ((KaehlerDifferential.map B_D B_D B_C R_C).restrictScalars B_C).liftBaseChange R_C
  let ψ : Ω[R_C ⁄ B_D] →ₗ[R_C] M := derivationLiftOfComp derTop
  refine LinearEquiv.ofLinearMap φ ψ (Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun r => ?_)) ?_
  · obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective pC r
    change φ (ψ (KaehlerDifferential.D B_D R_C (IsLocalization.mk' R_C b s))) = KaehlerDifferential.D B_D R_C (IsLocalization.mk' R_C b s)
    rw [show ψ (KaehlerDifferential.D B_D R_C (IsLocalization.mk' R_C b s)) = val b s by
      dsimp only [ψ]; rw [derivationLiftOfComp_D]; change toFun _ = _; exact htoFun_mk b s]
    dsimp only [val, φ, d₀]
    have hD_map : ∀ u : B_C, ((KaehlerDifferential.map B_D B_D B_C R_C).restrictScalars B_C) (KaehlerDifferential.D B_D B_C u) =
        KaehlerDifferential.D B_D R_C (algebraMap B_C R_C u) := fun u => KaehlerDifferential.map_D B_D B_D B_C R_C u
    rw [map_sub, LinearMap.map_smul, LinearMap.map_smul, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul, one_smul, hD_map b, hD_map s.1]
    have hmk_leib := (KaehlerDifferential.D B_D R_C).leibniz (algebraMap B_C R_C s.1) (IsLocalization.mk' R_C b s)
    rw [IsLocalization.mk'_spec'] at hmk_leib
    rw [hmk_leib]
    change inv s • (algebraMap B_C R_C s.1 • KaehlerDifferential.D B_D R_C (IsLocalization.mk' R_C b s) +
        IsLocalization.mk' R_C b s • KaehlerDifferential.D B_D R_C (algebraMap B_C R_C s.1)) -
        (inv s ^ 2 * algebraMap B_C R_C b) • KaehlerDifferential.D B_D R_C (algebraMap B_C R_C s.1) =
      KaehlerDifferential.D B_D R_C (IsLocalization.mk' R_C b s)
    rw [smul_add, smul_smul, mul_comm (inv s), hmul_inv, one_smul, smul_smul,
      show inv s * IsLocalization.mk' R_C b s = inv s ^ 2 * algebraMap B_C R_C b by rw [hmk_inv b s]; ring]
    exact add_sub_cancel_right _ _
  · apply LinearMap.ext; intro t; change ψ (φ t) = t
    have hinv1 : inv (1 : pC) = 1 := by
      have h := hmul_inv (1 : pC); rw [Submonoid.coe_one, map_one, one_mul] at h; exact h
    have hD : ∀ u : B_C, ψ (φ (1 ⊗ₜ[B_C] KaehlerDifferential.D B_D B_C u)) =
        1 ⊗ₜ[B_C] KaehlerDifferential.D B_D B_C u := by
      intro u; dsimp only [φ, ψ]; rw [LinearMap.liftBaseChange_tmul, one_smul]
      change (derivationLiftOfComp derTop) ((KaehlerDifferential.map B_D B_D B_C R_C).restrictScalars B_C (KaehlerDifferential.D B_D B_C u)) = _
      have hu1 : algebraMap B_C R_C u = IsLocalization.mk' R_C u (1 : pC) := by
        rw [hmk_inv u 1, hinv1, mul_one]
      rw [LinearMap.coe_restrictScalars, KaehlerDifferential.map_D, derivationLiftOfComp_D, hu1]
      change toFun (IsLocalization.mk' R_C u 1) = _; rw [htoFun_mk]
      dsimp only [val]; rw [hinv1, one_smul, Submonoid.coe_one]; simp [d₀]
    induction t using TensorProduct.inductionOn with
    | tmul r b =>
      rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul', LinearMap.map_smul, LinearMap.map_smul]
      congr 1
      have hb : b ∈ Submodule.span B_C (Set.range (KaehlerDifferential.D B_D B_C)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨u, rfl⟩; exact hD u
      · simp only [TensorProduct.tmul_zero, map_zero]
      · intro x y _ _ hx hy; simp only [TensorProduct.tmul_add, map_add, hx, hy]
      · intro c x _ hx
        have hc : (1 : R_C) ⊗ₜ[B_C] (c • x) = algebraMap B_C R_C c • ((1 : R_C) ⊗ₜ[B_C] x) := by
          rw [← TensorProduct.smul_tmul c (1 : R_C) x, Algebra.smul_def, ← smul_eq_mul]; exact (TensorProduct.smul_tmul' _ _ _).symm
        rw [hc, φ.map_smul, ψ.map_smul, hx]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- Localization at primes on both base `B_D → R_D` and source `B_C → R_C` commutes with the
relative Kähler differentials `Ω[B_C / B_D]`. -/
def localizationKaehlerQuotient {B_D B_C R_D R_C : Type u}
    [CommRing B_D] [CommRing B_C] [CommRing R_D] [CommRing R_C]
    [Algebra B_D B_C] [Algebra B_D R_D] [Algebra B_C R_C] [Algebra B_D R_C] [Algebra R_D R_C]
    [IsScalarTower B_D R_D R_C] [IsScalarTower B_D B_C R_C]
    (pD : Submonoid B_D) [IsLocalization pD R_D]
    (pC : Submonoid B_C) [IsLocalization pC R_C] :
    R_C ⊗[B_C] Ω[B_C ⁄ B_D] ≃ₗ[R_C] Ω[R_C ⁄ R_D] := by
  let e1 : R_C ⊗[B_C] Ω[B_C ⁄ B_D] ≃ₗ[R_C] Ω[R_C ⁄ B_D] := localizationKaehlerTop pC
  have hD0 : ∀ y : R_D, KaehlerDifferential.D B_D R_C (algebraMap R_D R_C y) = 0 := fun y => by
    obtain ⟨⟨d, s⟩, rfl⟩ := IsLocalization.mk'_surjective pD y
    dsimp only
    have hunitC : IsUnit (algebraMap B_D R_C s.1) := by
      rw [IsScalarTower.algebraMap_eq B_D R_D R_C]
      exact (IsLocalization.map_units R_D s).map (algebraMap R_D R_C)
    have hmulC : algebraMap B_D R_C s.1 * algebraMap R_D R_C (IsLocalization.mk' R_D d s) =
        algebraMap B_D R_C d := by
      have h1 := congrArg (algebraMap R_D R_C) (IsLocalization.mk'_spec' R_D d s)
      rwa [map_mul, ← IsScalarTower.algebraMap_apply B_D R_D R_C,
        ← IsScalarTower.algebraMap_apply B_D R_D R_C] at h1
    have hleib := (KaehlerDifferential.D B_D R_C).leibniz (algebraMap B_D R_C s.1)
      (algebraMap R_D R_C (IsLocalization.mk' R_D d s))
    rw [hmulC, (KaehlerDifferential.D B_D R_C).map_algebraMap,
      (KaehlerDifferential.D B_D R_C).map_algebraMap, smul_zero, add_zero] at hleib
    have hsmul0 : hunitC.unit • KaehlerDifferential.D B_D R_C
        (algebraMap R_D R_C (IsLocalization.mk' R_D d s)) = 0 := by
      rw [Units.smul_def, hunitC.unit_spec, ← hleib]
    rw [← inv_smul_smul hunitC.unit
      (KaehlerDifferential.D B_D R_C (algebraMap R_D R_C (IsLocalization.mk' R_D d s))),
      hsmul0, smul_zero]
  let modRD : Module R_D Ω[R_C ⁄ B_D] := Module.compHom Ω[R_C ⁄ B_D] (algebraMap R_D R_C)
  let derLoc : @Derivation R_D R_C Ω[R_C ⁄ B_D] _ _ _ _ _ modRD :=
    { toFun := KaehlerDifferential.D B_D R_C
      map_add' := map_add _
      map_smul' := fun y r => by
        rw [Algebra.smul_def, Derivation.leibniz, hD0 y, smul_zero, add_zero]
        rfl
      map_one_eq_zero' := (KaehlerDifferential.D B_D R_C).map_one_eq_zero
      leibniz' := (KaehlerDifferential.D B_D R_C).leibniz }
  let φ : Ω[R_C ⁄ B_D] →ₗ[R_C] Ω[R_C ⁄ R_D] := KaehlerDifferential.map B_D R_D R_C R_C
  let ψ : Ω[R_C ⁄ R_D] →ₗ[R_C] Ω[R_C ⁄ B_D] := derivationLiftOfComp derLoc
  let e2 : Ω[R_C ⁄ B_D] ≃ₗ[R_C] Ω[R_C ⁄ R_D] :=
    LinearEquiv.ofLinearMap φ ψ
      (Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun r => by
        change φ (ψ (KaehlerDifferential.D R_D R_C r)) = KaehlerDifferential.D R_D R_C r
        rw [derivationLiftOfComp_D]
        exact KaehlerDifferential.map_D B_D R_D R_C R_C r))
      (Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun r => by
        change ψ (φ (KaehlerDifferential.D B_D R_C r)) = KaehlerDifferential.D B_D R_C r
        rw [show φ (KaehlerDifferential.D B_D R_C r) = KaehlerDifferential.D R_D R_C r from
          KaehlerDifferential.map_D B_D R_D R_C R_C r]
        exact derivationLiftOfComp_D derLoc r))
  exact e1.trans e2

/-- Compatibility of `Scheme.Hom.appLE` with germs into the stalks. -/
theorem appLE_germ {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U)
    (x : X) (hx : x ∈ V) :
    f.appLE U V e ≫ X.presheaf.germ V x hx =
      Y.presheaf.germ U (f.base x) (e hx) ≫ f.stalkMap x := by
  rw [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
  exact (f.germ_stalkMap U x (e hx)).symm

/-- Elementwise version of `appLE_germ`. -/
theorem appLE_germ_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (x : X) (hx : x ∈ V) (a : Γ(Y, U)) :
    X.presheaf.germ V x hx ((f.appLE U V e).hom a) =
      (f.stalkMap x).hom (Y.presheaf.germ U (f.base x) (e hx) a) :=
  congrArg (fun φ : Γ(Y, U) ⟶ X.presheaf.stalk x => φ.hom a) (appLE_germ f U V e x hx)

/-- Helper showing a subsingleton localized Kähler module cannot come from a free quotient. -/
theorem false_of_subsingleton_kaehler_quot_span_zero {B_D B_C R_D R_C : Type u}
    [CommRing B_D] [CommRing B_C] [CommRing R_D] [CommRing R_C]
    [Algebra B_D B_C] [Algebra B_C R_C] [Algebra R_D R_C] [Nontrivial R_C] {g : B_C} (hg0 : g = 0)
    (eQuot : Ω[B_C ⁄ B_D] ≃ₗ[B_C] (B_C ⧸ Ideal.span {g})) (eLoc : R_C ⊗[B_C] Ω[B_C ⁄ B_D] ≃ₗ[R_C] Ω[R_C ⁄ R_D])
    (hsub : Subsingleton Ω[R_C ⁄ R_D]) : False := by
  have hg_sub : (Ideal.span {g} : Submodule B_C B_C) = ⊥ :=
    Submodule.ext fun z => by rw [hg0, Submodule.mem_bot, Ideal.mem_span_singleton, zero_dvd_iff]
  let eFreeW : Ω[B_C ⁄ B_D] ≃ₗ[B_C] B_C := eQuot.trans ((Submodule.quotEquivOfEq _ _ hg_sub).trans (Submodule.quotEquivOfEqBot _ rfl))
  have eFreeC : Ω[R_C ⁄ R_D] ≃ₗ[R_C] R_C :=
    eLoc.symm.trans ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R_C R_C) eFreeW).trans (TensorProduct.AlgebraTensorModule.rid B_C R_C R_C))
  exact one_ne_zero (α := R_C) (eFreeC.symm.injective (Subsingleton.elim (eFreeC.symm 1) (eFreeC.symm 0)))

/-- The ramification locus of any `CurveCover` in characteristic zero avoids the generic point. -/
theorem ramificationIdeal_curve_not_mem_genericPoint {κ : Type u} [Field κ] [CharZero κ]
    {C D : SmoothCurve κ} (π : CurveCover κ C D) :
    genericPoint C.toScheme ∉ (ramificationIdealOfHom π.toHom).supportSet := by
  let instIrrC : IrreducibleSpace C.toScheme :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral C.toScheme (smoothCurve_isIntegral C)
  intro hmem
  let η : C.toScheme := genericPoint C.toScheme
  obtain ⟨Z, hZ_fin, hZ_cl, -, hZ_sub⟩ := exists_finite_closed_kaehler_support_base π
  have hZ_ne : Z ≠ Set.univ := by
    intro huniv
    have hfin : Finite C.toScheme := by
      have hfinZ : Finite Z := hZ_fin.to_subtype
      exact Finite.of_equiv Z ((_root_.Set.equivOfEq huniv).trans (Equiv.Set.univ C.toScheme))
    exact (infinite_smoothCurve C).not_finite hfin
  have hη_nmem : η ∉ Z := by
    intro hηZ
    have huniv : Set.univ ⊆ Z := by
      rw [← @genericPoint_closure C.toScheme _ _ instIrrC]
      exact hZ_cl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hηZ)
    exact hZ_ne (Set.eq_univ_of_forall fun z => huniv trivial)
  have hsub := hZ_sub η hη_nmem
  obtain ⟨U_S, V, W, hηW, hVU, hWV, g, -, -, ⟨eQuot⟩, hg_ideal⟩ :=
    exists_chart_ramificationIdeal_eq_span
      ({ toHom := π.toHom, «over» := π.over, finite := π.finite, flat := π.flat,
         lfp := π.lfp, deg := π.deg, deg_pos := π.deg_pos, finrank_eq := π.finrank_eq } :
        RelativeCurveCover (Spec (.of κ)) C.toRelativeSmoothCurve D.toRelativeSmoothCurve) η
  dsimp only [SmoothCurve.toRelativeSmoothCurve] at V W hVU hWV g hg_ideal eQuot
  have hW_aff : IsAffineOpen W.1 := W.2; have hV_aff : IsAffineOpen V.1 := V.2
  have hzloc := Scheme.IdealSheafData.mem_supportSet_iff.mp hmem W
  have hg_eq : (ramificationIdealOfHom π.toHom).ideal W = (Ideal.span {g} : Ideal Γ(C.toScheme, W.1)) := hg_ideal
  rw [hg_eq, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff] at hzloc
  let pη := hW_aff.primeIdealOf ⟨η, hηW⟩
  have hg_in_pη : g ∈ pη.asIdeal := by
    have hpre : pη ∉ hW_aff.fromSpec ⁻¹ᵁ C.toScheme.basicOpen g := by
      intro hm; change hW_aff.fromSpec pη ∈ C.toScheme.basicOpen g at hm
      rw [hW_aff.fromSpec_primeIdealOf ⟨η, hηW⟩] at hm; exact hzloc g rfl hm
    rw [hW_aff.fromSpec_preimage_basicOpen] at hpre; exact not_not.mp hpre
  have hdomW : IsDomain Γ(C.toScheme, W.1) := smoothCurve_section_isDomain C W.1 hW_aff ⟨η, hηW⟩
  have hbot_prime : (⊥ : Ideal Γ(C.toScheme, W.1)).IsPrime := by
    have ⟨hnz, hnt⟩ := (isDomain_iff_noZeroDivisors_and_nontrivial (α := Γ(C.toScheme, W.1))).mp hdomW
    obtain ⟨a, b, hab⟩ := hnt.exists_pair_ne
    refine ⟨fun h => hab ?_, fun {x y} hxy => ?_⟩
    · rw [Ideal.eq_top_iff_one, Ideal.mem_bot] at h
      rw [← one_mul a, h, zero_mul, ← zero_mul b, ← h, one_mul]
    · rw [Ideal.mem_bot] at hxy ⊢
      exact hnz.eq_zero_or_eq_zero_of_mul_eq_zero hxy
  have hpη_bot : pη.asIdeal = ⊥ := by
    have hsp : ∀ r : PrimeSpectrum Γ(C.toScheme, W.1), pη ⤳ r := fun r => by
      have hsp' : hW_aff.fromSpec pη ⤳ hW_aff.fromSpec r := by
        rw [hW_aff.fromSpec_primeIdealOf ⟨η, hηW⟩]; exact @genericPoint_specializes C.toScheme _ _ instIrrC _
      exact hW_aff.fromSpec.isOpenEmbedding.specializes_iff.mp hsp'
    exact le_bot_iff.mp ((PrimeSpectrum.le_iff_specializes _ _).mpr (hsp ⟨⊥, hbot_prime⟩))
  have hg0 : g = 0 := Ideal.mem_bot.mp (hpη_bot ▸ hg_in_pη)
  let R_C := C.toScheme.presheaf.stalk η
  let R_D := D.toScheme.presheaf.stalk (π.toHom.base η)
  let instAlg_W : Algebra Γ(D.toScheme, V.1) Γ(C.toScheme, W.1) := algebraAppLE π.toHom hWV
  let instAlg_DC : Algebra R_D R_C := schemeStalkAlgebra π.toHom η
  let instAlg_WD : Algebra Γ(D.toScheme, V.1) R_D := D.toScheme.presheaf.algebra_section_stalk ⟨π.toHom.base η, hWV hηW⟩
  let instAlg_WC : Algebra Γ(C.toScheme, W.1) R_C := C.toScheme.presheaf.algebra_section_stalk ⟨η, hηW⟩
  let instAlg_WRC : Algebra Γ(D.toScheme, V.1) R_C := (algebraMap R_D R_C |>.comp (algebraMap Γ(D.toScheme, V.1) R_D)).toAlgebra
  have ht1 : IsScalarTower Γ(D.toScheme, V.1) R_D R_C := .of_algebraMap_eq fun _ => rfl
  have ht2 : IsScalarTower Γ(D.toScheme, V.1) Γ(C.toScheme, W.1) R_C := .of_algebraMap_eq fun b => by
    change (π.toHom.stalkMap η).hom (D.toScheme.presheaf.germ V.1 _ _ b) = C.toScheme.presheaf.germ W.1 _ _ ((π.toHom.appLE V.1 W.1 hWV).hom b); exact (appLE_germ_apply π.toHom V.1 W.1 hWV η hηW b).symm
  let pV := hV_aff.primeIdealOf ⟨π.toHom.base η, hWV hηW⟩
  let locD : IsLocalization pV.asIdeal.primeCompl R_D := hV_aff.isLocalization_stalk ⟨π.toHom.base η, hWV hηW⟩
  let locC : IsLocalization pη.asIdeal.primeCompl R_C := hW_aff.isLocalization_stalk ⟨η, hηW⟩
  have eLoc : R_C ⊗[Γ(C.toScheme, W.1)] Ω[Γ(C.toScheme, W.1) ⁄ Γ(D.toScheme, V.1)] ≃ₗ[R_C] Ω[R_C ⁄ R_D] :=
    @localizationKaehlerQuotient Γ(D.toScheme, V.1) Γ(C.toScheme, W.1) R_D R_C
      _ _ _ _ instAlg_W instAlg_WD instAlg_WC instAlg_WRC instAlg_DC ht1 ht2 pV.asIdeal.primeCompl locD pη.asIdeal.primeCompl locC
  exact @false_of_subsingleton_kaehler_quot_span_zero Γ(D.toScheme, V.1) Γ(C.toScheme, W.1) R_D R_C
    _ _ _ _ instAlg_W instAlg_WC instAlg_DC inferInstance _ hg0 eQuot eLoc hsub

/-- Helper for `stalk_fibre_equiv_quot_maximalIdeal` at `s := f.base x`. -/
theorem stalk_fibre_equiv_quot_maximalIdeal_aux {S X : Scheme.{u}} (f : X ⟶ S) (x : X) :
    let s := f.base x
    let q := S.fromSpecResidueField s
    let X_s := pullback q f
    let q_X := pullback.snd q f
    (∃! x_s : X_s, q_X.base x_s = x) ∧
    ∀ (x_s : X_s) (hx_eq : q_X.base x_s = x),
      ∃ e : X_s.presheaf.stalk x_s ≃+*
          (X.presheaf.stalk x) ⧸
            (IsLocalRing.maximalIdeal (S.presheaf.stalk s)).map (f.stalkMap x).hom,
        ∀ r : X.presheaf.stalk x,
          e (((X.presheaf.stalkCongr (.of_eq hx_eq)).inv ≫ q_X.stalkMap x_s).hom r) =
            Ideal.Quotient.mk _ r := by
  intro s q X_s q_X
  let R_S := S.presheaf.stalk s
  let R_X := X.presheaf.stalk x
  let I_max := (IsLocalRing.maximalIdeal R_S).map (f.stalkMap x).hom
  let Q := R_X ⧸ I_max
  have hI_lt : I_max ≤ IsLocalRing.maximalIdeal R_X :=
    IsLocalRing.map_maximalIdeal_le (f.stalkMap x).hom
  have hI_ne_top : I_max ≠ ⊤ := (IsLocalRing.map_maximalIdeal_lt_top (f.stalkMap x).hom).ne
  let instNontrivQ : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  let Q_res : Q →+* X.residueField x :=
    Ideal.Quotient.lift I_max (X.residue x).hom fun a ha =>
      (IsLocalRing.residue_eq_zero_iff a).mpr (hI_lt ha)
  have hQ_unit_of_res : ∀ z : Q, Q_res z ≠ 0 → IsUnit z := by
    intro z hz
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hr_not : r ∉ IsLocalRing.maximalIdeal R_X := fun hrm =>
      hz ((IsLocalRing.residue_eq_zero_iff r).mpr hrm)
    exact ((IsLocalRing.notMem_maximalIdeal).mp hr_not).map (Ideal.Quotient.mk I_max)
  obtain ⟨U_S, hUS, hsUS, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := s) trivial
  obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ U_S) (x := x) hsUS
  let S_k := Spec (S.residueField s)
  let z₀ : S_k := IsLocalRing.closedPoint (S.residueField s)
  have htop_le : (⊤ : S_k.Opens) ≤ q ⁻¹ᵁ U_S := by
    intro z _; change q.base z ∈ U_S; rw [Scheme.fromSpecResidueField_apply]; exact hsUS
  let W_s : X_s.Opens := q_X ⁻¹ᵁ W
  have hWs_fst : W_s ≤ (pullback.fst q f) ⁻¹ᵁ (⊤ : S_k.Opens) := by simp
  have hWs_eq : W_s = q_X ⁻¹ᵁ W ⊓ (pullback.fst q f) ⁻¹ᵁ (⊤ : S_k.Opens) := by simp [W_s]
  have instAffUS : IsAffine U_S := hUS
  have instAffW : IsAffine W := hW
  have instAffSk : IsAffine (⊤ : S_k.Opens) := isAffineOpen_top S_k
  have hpb_res := Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback q f).flip
    htop_le hWU (UY := W_s) hWs_eq
  have hWs_aff : IsAffineOpen W_s := IsAffine.of_isPullback hpb_res
  have hpush_top : IsPushout (f.appLE U_S W hWU) (q.appLE U_S ⊤ htop_le)
      (q_X.appLE W W_s le_rfl) ((pullback.fst q f).appLE ⊤ W_s hWs_fst) :=
    ((AlgebraicGeometry.isIso_pushoutSection_iff (IsPullback.of_hasPullback q f).flip
      htop_le hWU hWs_eq).mp
      (AlgebraicGeometry.isIso_pushoutSection_of_isAffineOpen (IsPullback.of_hasPullback q f).flip
        htop_le hWU hWs_eq hUS (isAffineOpen_top S_k) hW))
  have hgerm_s : q.appLE U_S ⊤ htop_le ≫ (Scheme.ΓSpecIso (S.residueField s)).hom =
      S.evaluation U_S s hsUS := by
    have hq_fac : q = Spec.map (S.evaluation U_S s hsUS) ≫ hUS.fromSpec := by
      rw [show q = Spec.map (S.residue s) ≫ S.fromSpecStalk s from rfl,
        ← hUS.fromSpecStalk_eq_fromSpecStalk hsUS]
      dsimp only [IsAffineOpen.fromSpecStalk]
      rw [← Category.assoc, ← Spec.map_comp]
      rfl
    have hcomp_app : q.appLE U_S ⊤ htop_le = (Scheme.ΓSpecIso Γ(S, U_S)).inv ≫ (Spec.map (S.evaluation U_S s hsUS)).appTop := by
      have htop_fac : (⊤ : S_k.Opens) ≤ (Spec.map (S.evaluation U_S s hsUS) ≫ hUS.fromSpec) ⁻¹ᵁ U_S := hq_fac ▸ htop_le
      have hq_app : q.appLE U_S ⊤ htop_le = (Spec.map (S.evaluation U_S s hsUS) ≫ hUS.fromSpec).appLE U_S ⊤ htop_fac := by
        have heq_fn : ∀ (g₁ g₂ : S_k ⟶ S) (hg : g₁ = g₂) h₁ h₂, g₁.appLE U_S ⊤ h₁ = g₂.appLE U_S ⊤ h₂ := fun _ _ hg _ _ => by subst hg; rfl
        exact heq_fn _ _ hq_fac htop_le htop_fac
      have h_app_eq : q.appLE U_S ⊤ htop_le = hUS.fromSpec.appLE U_S ⊤ hUS.fromSpec_preimage_self.ge ≫
          (Spec.map (S.evaluation U_S s hsUS)).appLE ⊤ ⊤ le_top :=
        hq_app.trans (Scheme.Hom.appLE_comp_appLE (Spec.map (S.evaluation U_S s hsUS)) hUS.fromSpec
          U_S ⊤ ⊤ hUS.fromSpec_preimage_self.ge le_top).symm
      have hfrom_app : hUS.fromSpec.appLE U_S ⊤ hUS.fromSpec_preimage_self.ge = (Scheme.ΓSpecIso Γ(S, U_S)).inv := by
        rw [Scheme.Hom.appLE, hUS.fromSpec_app_self, Category.assoc, ← CategoryTheory.Functor.map_comp, ← op_comp,
          Subsingleton.elim (_ ≫ _) (𝟙 (⊤ : (Spec Γ(S, U_S)).Opens)), op_id, CategoryTheory.Functor.map_id, Category.comp_id]
      rw [h_app_eq, hfrom_app]; congr 1
    rw [hcomp_app, Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have hstalkClosed : ∀ (z : S_k) (hqz : q.base z = s),
      (S.presheaf.stalkCongr (.of_eq hqz.symm)).hom ≫ q.stalkMap z =
        S.residue s ≫ (AlgebraicGeometry.stalkClosedPointIso (S.residueField s)).inv ≫
          (S_k.presheaf.stalkCongr (.of_eq (Subsingleton.elim z₀ z))).hom := by
    intro z hqz
    obtain rfl := Subsingleton.elim z z₀
    have hz_refl : (S_k.presheaf.stalkCongr (.of_eq (Subsingleton.elim z₀ z₀))).hom = 𝟙 _ := by
      rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl]
    rw [hz_refl, Category.comp_id, Iso.eq_comp_inv, Category.assoc]
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hUs
    have hg := S.presheaf.germ_stalkSpecializes hUs (Inseparable.of_eq hqz.symm).ge
    rw [← Category.assoc, TopCat.Presheaf.stalkCongr_hom, hg]
    have hres_loc : IsLocalHom (S.residue s).hom := inferInstanceAs (IsLocalHom (IsLocalRing.residue R_S))
    exact @Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk S (S.residueField s) _ s
      (S.residue s) hres_loc U (by change q z₀ ∈ U; rw [hqz]; exact hUs)
  let m_B : Γ(X, W) ⟶ CommRingCat.of Q :=
    X.presheaf.germ W x hxW ≫ CommRingCat.ofHom (Ideal.Quotient.mk I_max)
  let r_to_Q : R_S →+* Q := (Ideal.Quotient.mk I_max).comp (f.stalkMap x).hom
  have hr_kill : IsLocalRing.maximalIdeal R_S ≤ RingHom.ker r_to_Q := fun a ha => by
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ ha
  let k_to_Q : S.residueField s ⟶ CommRingCat.of Q :=
    CommRingCat.ofHom (Ideal.Quotient.lift (IsLocalRing.maximalIdeal R_S) r_to_Q
      (fun a ha => RingHom.mem_ker.mp (hr_kill ha)))
  let m_k : Γ(S_k, ⊤) ⟶ CommRingCat.of Q :=
    (Scheme.ΓSpecIso (S.residueField s)).hom ≫ k_to_Q
  have hcompat : f.appLE U_S W hWU ≫ m_B = q.appLE U_S ⊤ htop_le ≫ m_k := by
    apply CommRingCat.hom_ext; ext a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, m_B, m_k]
    have hg1 : (q.appLE U_S ⊤ htop_le ≫ (Scheme.ΓSpecIso (S.residueField s)).hom).hom a =
        (S.evaluation U_S s hsUS).hom a := congrArg (fun φ : Γ(S, U_S) ⟶ _ => φ.hom a) hgerm_s
    change Ideal.Quotient.mk I_max (X.presheaf.germ W x hxW ((f.appLE U_S W hWU).hom a)) =
      Ideal.Quotient.lift (IsLocalRing.maximalIdeal R_S) r_to_Q (fun a ha => RingHom.mem_ker.mp (hr_kill ha))
        ((q.appLE U_S ⊤ htop_le ≫ (Scheme.ΓSpecIso (S.residueField s)).hom).hom a)
    rw [hg1]
    change Ideal.Quotient.mk I_max (X.presheaf.germ W x hxW ((f.appLE U_S W hWU).hom a)) =
      Ideal.Quotient.lift (IsLocalRing.maximalIdeal R_S) r_to_Q (fun a ha => RingHom.mem_ker.mp (hr_kill ha))
        ((S.residue s).hom (S.presheaf.germ U_S s hsUS a))
    rw [show (S.residue s).hom (S.presheaf.germ U_S s hsUS a) = Ideal.Quotient.mk (IsLocalRing.maximalIdeal R_S) (S.presheaf.germ U_S s hsUS a) from rfl, Ideal.Quotient.lift_mk]
    change _ = Ideal.Quotient.mk I_max ((f.stalkMap x).hom (S.presheaf.germ U_S s hsUS a)); rw [← appLE_germ_apply f U_S W hWU x hxW]
  let g_s : Γ(X_s, W_s) ⟶ CommRingCat.of Q := hpush_top.desc m_B m_k hcompat
  have hg_s_B : q_X.appLE W W_s le_rfl ≫ g_s = m_B := hpush_top.inl_desc m_B m_k hcompat
  have hg_s_k : (pullback.fst q f).appLE ⊤ W_s hWs_fst ≫ g_s = m_k :=
    hpush_top.inr_desc m_B m_k hcompat
  have hgerm_sk : ∀ (z : S_k) (c : Γ(S_k, ⊤)) (a : R_S)
      (ha : IsLocalRing.residue R_S a = (Scheme.ΓSpecIso (S.residueField s)).hom.hom c),
      ((S_k.presheaf.stalkCongr (.of_eq (Subsingleton.elim z₀ z))).hom.hom
          ((AlgebraicGeometry.stalkClosedPointIso (S.residueField s)).inv.hom
            ((S.residue s).hom a))) = S_k.presheaf.germ ⊤ z trivial c := by
    intro z c a ha
    rw [show (S.residue s).hom a = IsLocalRing.residue R_S a from rfl, ha]
    exact congrArg (fun φ : Γ(S_k, ⊤) ⟶ S_k.presheaf.stalk z => φ.hom c) (by
      have hg := S_k.presheaf.germ_stalkSpecializes (trivial : z₀ ∈ ⊤)
        (Inseparable.of_eq (Subsingleton.elim z₀ z)).ge
      rw [← Category.assoc (Scheme.ΓSpecIso (S.residueField s)).hom,
        AlgebraicGeometry.ΓSpecIso_hom_stalkClosedPointIso_inv,
        TopCat.Presheaf.stalkCongr_hom]
      exact hg :
      (Scheme.ΓSpecIso (S.residueField s)).hom ≫
        (AlgebraicGeometry.stalkClosedPointIso (S.residueField s)).inv ≫
          (S_k.presheaf.stalkCongr (.of_eq (Subsingleton.elim z₀ z))).hom =
        S_k.presheaf.germ ⊤ z trivial)
  have heval_eq : ∀ (y_s : X_s) (hy_eq : q_X.base y_s = x),
      let hy_Ws : y_s ∈ W_s := by change q_X.base y_s ∈ W; rw [hy_eq]; exact hxW
      g_s ≫ CommRingCat.ofHom Q_res ≫ (X.residueFieldCongr hy_eq.symm).hom ≫
          q_X.residueFieldMap y_s =
        X_s.evaluation W_s y_s hy_Ws := by
    intro y_s hy_eq hy_Ws
    apply hpush_top.hom_ext
    · rw [← Category.assoc, hg_s_B]
      dsimp only [m_B]
      have hmBQ : m_B ≫ CommRingCat.ofHom Q_res = X.presheaf.germ W x hxW ≫ X.residue x := by
        apply CommRingCat.hom_ext; ext b; rfl
      have hgs : X.presheaf.germ W x hxW ≫ (X.presheaf.stalkCongr (.of_eq hy_eq.symm)).hom =
          X.presheaf.germ W (q_X.base y_s) (hy_eq ▸ hxW) := by
        rw [TopCat.Presheaf.stalkCongr_hom]; exact X.presheaf.germ_stalkSpecializes hxW (Inseparable.of_eq hy_eq.symm).ge
      rw [← Category.assoc m_B, hmBQ, Category.assoc (X.presheaf.germ W x hxW), ← Category.assoc (X.residue x),
        X.residue_residueFieldCongr hy_eq.symm, Category.assoc (X.presheaf.stalkCongr (.of_eq hy_eq.symm)).hom,
        Scheme.residue_residueFieldMap, ← Category.assoc (X.presheaf.germ W x hxW),
        hgs, ← Category.assoc (X.presheaf.germ W _ _),
        ← appLE_germ q_X W W_s le_rfl y_s hy_Ws, Category.assoc]; rfl
    · rw [← Category.assoc, hg_s_k]
      dsimp only [m_k]
      rw [Category.assoc]
      let z := (pullback.fst q f).base y_s
      have hqz : q.base z = s := Scheme.fromSpecResidueField_apply s z
      have hk_Q : k_to_Q ≫ CommRingCat.ofHom Q_res = f.residueFieldMap x := by
        apply CommRingCat.hom_ext; ext c
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
        change Q_res (Ideal.Quotient.lift (IsLocalRing.maximalIdeal R_S) r_to_Q
          (fun a ha => RingHom.mem_ker.mp (hr_kill ha)) ((S.residue s).hom a)) = _
        rw [show (S.residue s).hom a =
            Ideal.Quotient.mk (IsLocalRing.maximalIdeal R_S) a from rfl,
          Ideal.Quotient.lift_mk]
        exact congrArg (fun φ : R_S ⟶ _ => φ.hom a) (Scheme.residue_residueFieldMap f x).symm
      rw [← Category.assoc k_to_Q, hk_Q]
      have hrf_pull : f.residueFieldMap x ≫ (X.residueFieldCongr hy_eq.symm).hom ≫
          q_X.residueFieldMap y_s =
          (S.residueFieldCongr hqz.symm).hom ≫ q.residueFieldMap z ≫
            (pullback.fst q f).residueFieldMap y_s := by
        rw [← Category.assoc (f.residueFieldMap x), f.residueFieldMap_congr' hy_eq.symm, Category.assoc,
          ← Scheme.residueFieldMap_comp,
          Scheme.Hom.residueFieldMap_congr pullback.condition.symm y_s,
          Scheme.residueFieldMap_comp]
        erw [Scheme.residueFieldCongr_trans_hom_assoc]
        rfl
      rw [hrf_pull]
      have hspec_eval : (Scheme.ΓSpecIso (S.residueField s)).hom ≫ (S.residueFieldCongr hqz.symm).hom ≫
          q.residueFieldMap z = S_k.evaluation ⊤ z trivial := by
        apply CommRingCat.hom_ext; ext c
        obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective ((Scheme.ΓSpecIso (S.residueField s)).hom.hom c)
        have hsc := congrArg (fun φ : R_S ⟶ S_k.residueField z => φ.hom a) (by
          rw [← Category.assoc, S.residue_residueFieldCongr hqz.symm,
            Category.assoc (S.presheaf.stalkCongr (.of_eq hqz.symm)).hom,
            Scheme.residue_residueFieldMap q z, ← Category.assoc] :
            S.residue s ≫ (S.residueFieldCongr hqz.symm).hom ≫ q.residueFieldMap z =
              (S.presheaf.stalkCongr (.of_eq hqz.symm)).hom ≫ q.stalkMap z ≫ S_k.residue z)
        change ((S.residueFieldCongr hqz.symm).hom ≫ q.residueFieldMap z).hom
            ((Scheme.ΓSpecIso (S.residueField s)).hom.hom c) = _
        rw [← ha, show IsLocalRing.residue R_S a = (S.residue s).hom a from rfl]
        change ((S.residue s ≫ (S.residueFieldCongr hqz.symm).hom ≫ q.residueFieldMap z).hom a) = _
        rw [hsc]
        change (S_k.residue z).hom (((S.presheaf.stalkCongr (.of_eq hqz.symm)).hom ≫ q.stalkMap z).hom a) = _
        rw [hstalkClosed z hqz]; simp only [CommRingCat.hom_comp, RingHom.comp_apply]
        rw [hgerm_sk z c a ha]; rfl
      rw [← Category.assoc (S.residueFieldCongr hqz.symm).hom,
        ← Category.assoc (Scheme.ΓSpecIso _).hom, hspec_eval]
      change (S_k.presheaf.germ ⊤ z trivial ≫ S_k.residue z) ≫ (pullback.fst q f).residueFieldMap y_s = _
      rw [Category.assoc, Scheme.residue_residueFieldMap (pullback.fst q f) y_s]
      dsimp only [z]
      rw [← Category.assoc, ← appLE_germ (pullback.fst q f) ⊤ W_s hWs_fst y_s hy_Ws, Category.assoc]
      rfl
  have hmem_prime_iff : ∀ (y_s : X_s) (hy_eq : q_X.base y_s = x) (b_s : Γ(X_s, W_s)),
      b_s ∈ (hWs_aff.primeIdealOf ⟨y_s, by change q_X.base y_s ∈ W; rw [hy_eq]; exact hxW⟩).asIdeal ↔
        Q_res (g_s.hom b_s) = 0 := by
    intro y_s hy_eq b_s
    have hy_Ws : y_s ∈ W_s := by change q_X.base y_s ∈ W; rw [hy_eq]; exact hxW
    have hinj : Function.Injective ((X.residueFieldCongr hy_eq.symm).hom ≫ q_X.residueFieldMap y_s).hom := RingHom.injective _
    have hv := congrArg (fun k : Γ(X_s, W_s) ⟶ X_s.residueField y_s => k.hom b_s) (heval_eq y_s hy_eq)
    have h0 : (X_s.evaluation W_s y_s hy_Ws).hom b_s = 0 ↔ b_s ∈ (hWs_aff.primeIdealOf ⟨y_s, hy_Ws⟩).asIdeal := by
      rw [X_s.evaluation_eq_zero_iff_notMem_basicOpen y_s hy_Ws b_s]
      have hpre : y_s ∈ X_s.basicOpen b_s ↔ b_s ∉ (hWs_aff.primeIdealOf ⟨y_s, hy_Ws⟩).asIdeal := by
        have hp : hWs_aff.fromSpec (hWs_aff.primeIdealOf ⟨y_s, hy_Ws⟩) ∈ X_s.basicOpen b_s ↔
            b_s ∉ (hWs_aff.primeIdealOf ⟨y_s, hy_Ws⟩).asIdeal := by
          change hWs_aff.primeIdealOf ⟨y_s, hy_Ws⟩ ∈ hWs_aff.fromSpec ⁻¹ᵁ X_s.basicOpen b_s ↔ _
          rw [hWs_aff.fromSpec_preimage_basicOpen]; rfl
        exact ⟨fun h => hp.mp (by rwa [hWs_aff.fromSpec_primeIdealOf ⟨y_s, hy_Ws⟩]),
               fun h => by have hp' := hp.mpr h; rwa [hWs_aff.fromSpec_primeIdealOf ⟨y_s, hy_Ws⟩] at hp'⟩
      exact (not_congr hpre).trans not_not
    rw [← h0, ← hv]; exact hinj.eq_iff' (map_zero _)
  have hstalk_eq : ∀ (x_s : X_s) (hx_eq : q_X.base x_s = x),
      let z := (pullback.fst q f).base x_s
      let hqz : q.base z = s := Scheme.fromSpecResidueField_apply s z
      f.stalkMap x ≫ (X.presheaf.stalkCongr (.of_eq hx_eq)).inv ≫ q_X.stalkMap x_s =
        (S.presheaf.stalkCongr (.of_eq hqz.symm)).hom ≫ q.stalkMap z ≫ (pullback.fst q f).stalkMap x_s := by
    intro x_s hx_eq z hqz
    apply TopCat.Presheaf.stalk_hom_ext; intro U hUs
    have hcongr_app : ∀ (g₁ g₂ : X_s ⟶ S) (hg : g₁ = g₂) (h₁ : x_s ∈ g₁ ⁻¹ᵁ U) (h₂ : x_s ∈ g₂ ⁻¹ᵁ U),
        g₁.app U ≫ X_s.presheaf.germ (g₁ ⁻¹ᵁ U) x_s h₁ = g₂.app U ≫ X_s.presheaf.germ (g₂ ⁻¹ᵁ U) x_s h₂ :=
      fun _ _ hg _ _ => by subst hg; rfl
    have hUs' : x ∈ f ⁻¹ᵁ U := hUs
    have hLHS : S.presheaf.germ U s hUs ≫ f.stalkMap x ≫ (X.presheaf.stalkCongr (.of_eq hx_eq)).inv ≫ q_X.stalkMap x_s =
        (q_X ≫ f).app U ≫ X_s.presheaf.germ ((q_X ≫ f) ⁻¹ᵁ U) x_s (by change f.base (q_X.base x_s) ∈ U; rw [hx_eq]; exact hUs) := by
      rw [← Category.assoc, f.germ_stalkMap U x hUs, Category.assoc]
      change f.app U ≫ (X.presheaf.germ (f ⁻¹ᵁ U) x hUs' ≫ (X.presheaf.stalkCongr (.of_eq hx_eq)).inv) ≫ q_X.stalkMap x_s = _
      rw [TopCat.Presheaf.stalkCongr_inv, X.presheaf.germ_stalkSpecializes hUs' (Inseparable.of_eq hx_eq).le,
        q_X.germ_stalkMap (f ⁻¹ᵁ U) x_s (by rw [hx_eq]; exact hUs),
        ← Category.assoc (f.app U), ← Scheme.Hom.comp_app]; rfl
    have hRHS : S.presheaf.germ U s hUs ≫ (S.presheaf.stalkCongr (.of_eq hqz.symm)).hom ≫
        q.stalkMap z ≫ (pullback.fst q f).stalkMap x_s =
        (pullback.fst q f ≫ q).app U ≫ X_s.presheaf.germ ((pullback.fst q f ≫ q) ⁻¹ᵁ U) x_s
          (by change q.base ((pullback.fst q f).base x_s) ∈ U; exact show q.base ((pullback.fst q f).base x_s) ∈ U by rw [show q.base ((pullback.fst q f).base x_s) = f x from hqz]; exact hUs) := by
      rw [← Category.assoc, TopCat.Presheaf.stalkCongr_hom, S.presheaf.germ_stalkSpecializes _ (Inseparable.of_eq hqz.symm).ge,
        ← Category.assoc, q.germ_stalkMap U z (by change q.base z ∈ U; rw [hqz]; exact hUs), Category.assoc,
        (pullback.fst q f).germ_stalkMap (q ⁻¹ᵁ U) x_s (by change q.base ((pullback.fst q f).base x_s) ∈ U; rw [show q.base ((pullback.fst q f).base x_s) = f x from hqz]; exact hUs),
        ← Category.assoc (q.app U), ← Scheme.Hom.comp_app]; rfl
    exact hLHS.trans ((hcongr_app _ _ pullback.condition.symm _ _).trans hRHS.symm)
  have hφ_germ : ∀ (x_s : X_s) (hx_eq : q_X.base x_s = x) (hx_Ws : x_s ∈ W_s) (b : Γ(X, W)),
      ((X.presheaf.stalkCongr (.of_eq hx_eq)).inv ≫ q_X.stalkMap x_s).hom (X.presheaf.germ W x hxW b) =
        X_s.presheaf.germ W_s x_s hx_Ws ((q_X.appLE W W_s le_rfl).hom b) := by
    intro x_s hx_eq hx_Ws b
    have hgerm_spec : X.presheaf.germ W x hxW ≫ (X.presheaf.stalkCongr (.of_eq hx_eq)).inv =
        X.presheaf.germ W (q_X.base x_s) (hx_eq ▸ hxW) := by
      rw [TopCat.Presheaf.stalkCongr_inv]; exact X.presheaf.germ_stalkSpecializes hxW (Inseparable.of_eq hx_eq).le
    change (q_X.stalkMap x_s).hom ((X.presheaf.stalkCongr (.of_eq hx_eq)).inv.hom (X.presheaf.germ W x hxW b)) = _
    rw [show ((X.presheaf.stalkCongr (.of_eq hx_eq)).inv.hom (X.presheaf.germ W x hxW b)) =
        X.presheaf.germ W (q_X.base x_s) (hx_eq ▸ hxW) b from congrArg (fun k : Γ(X, W) ⟶ _ => k.hom b) hgerm_spec,
      ← appLE_germ_apply q_X W W_s le_rfl x_s hx_Ws]
  have hφ_f : ∀ (x_s : X_s) (hx_eq : q_X.base x_s = x) (a : R_S),
      let z := (pullback.fst q f).base x_s
      ((X.presheaf.stalkCongr (.of_eq hx_eq)).inv ≫ q_X.stalkMap x_s).hom ((f.stalkMap x).hom a) =
        ((pullback.fst q f).stalkMap x_s).hom ((S_k.presheaf.stalkCongr (.of_eq (Subsingleton.elim z₀ z))).hom.hom
          ((AlgebraicGeometry.stalkClosedPointIso (S.residueField s)).inv.hom ((S.residue s).hom a))) := by
    intro x_s hx_eq a z
    have hqz : q.base z = s := Scheme.fromSpecResidueField_apply s z
    have hval := congrArg (fun k : R_S ⟶ X_s.presheaf.stalk x_s => k.hom a) (hstalk_eq x_s hx_eq)
    change ((X.presheaf.stalkCongr (.of_eq hx_eq)).inv ≫ q_X.stalkMap x_s).hom ((f.stalkMap x).hom a) =
      ((pullback.fst q f).stalkMap x_s).hom (((S.presheaf.stalkCongr (.of_eq hqz.symm)).hom ≫ q.stalkMap z).hom a) at hval
    rw [hval, hstalkClosed z hqz]; simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  have hfiber : ∀ (x_s : X_s) (hx_eq : q_X.base x_s = x),
      ∃ e : X_s.presheaf.stalk x_s ≃+* Q,
        ∀ r : R_X, e (((X.presheaf.stalkCongr (.of_eq hx_eq)).inv ≫ q_X.stalkMap x_s).hom r) =
          Ideal.Quotient.mk _ r := by
    intro x_s hx_eq
    let R_Xs := X_s.presheaf.stalk x_s
    let φ_stalk : R_X →+* R_Xs := ((X.presheaf.stalkCongr (.of_eq hx_eq)).inv ≫ q_X.stalkMap x_s).hom
    have hkill : I_max ≤ RingHom.ker φ_stalk := by
      rw [Ideal.map_le_iff_le_comap]; intro a ha; rw [Ideal.mem_comap, RingHom.mem_ker]
      change φ_stalk ((f.stalkMap x).hom a) = 0
      have ha0 : (S.residue s).hom a = 0 := (IsLocalRing.residue_eq_zero_iff a).mpr ha
      rw [hφ_f x_s hx_eq a, ha0, RingHom.map_zero, RingHom.map_zero, RingHom.map_zero]
    let φ_bar : Q →+* R_Xs := Ideal.Quotient.lift I_max φ_stalk hkill
    have hx_Ws : x_s ∈ W_s := by change q_X.base x_s ∈ W; rw [hx_eq]; exact hxW
    let q_x := hWs_aff.primeIdealOf ⟨x_s, hx_Ws⟩
    let algXs : Algebra Γ(X_s, W_s) R_Xs := X_s.presheaf.algebra_section_stalk ⟨x_s, hx_Ws⟩
    let locXs : IsLocalization.AtPrime R_Xs q_x.asIdeal := hWs_aff.isLocalization_stalk ⟨x_s, hx_Ws⟩
    have hunit_map : ∀ y : q_x.asIdeal.primeCompl, IsUnit (g_s.hom y.1) := fun y =>
      hQ_unit_of_res _ (mt (hmem_prime_iff x_s hx_eq y.1).mpr y.2)
    let ψ : R_Xs →+* Q := IsLocalization.lift hunit_map
    have hleft : ψ.comp φ_bar = RingHom.id Q := by
      apply Ideal.Quotient.ringHom_ext
      let algX : Algebra Γ(X, W) R_X := X.presheaf.algebra_section_stalk ⟨x, hxW⟩
      let px := hW.primeIdealOf ⟨x, hxW⟩
      let locX : IsLocalization.AtPrime R_X px.asIdeal := hW.isLocalization_stalk ⟨x, hxW⟩
      apply IsLocalization.ringHom_ext px.asIdeal.primeCompl; ext b
      change ψ (φ_stalk (X.presheaf.germ W x hxW b)) = Ideal.Quotient.mk I_max (X.presheaf.germ W x hxW b)
      rw [hφ_germ x_s hx_eq hx_Ws b]; change ψ (algebraMap Γ(X_s, W_s) R_Xs ((q_X.appLE W W_s le_rfl).hom b)) = _
      rw [IsLocalization.lift_eq]; exact congrArg (fun k : Γ(X, W) ⟶ CommRingCat.of Q => k.hom b) hg_s_B
    have hright : φ_bar.comp ψ = RingHom.id R_Xs := by
      apply IsLocalization.ringHom_ext q_x.asIdeal.primeCompl; apply CommRingCat.hom_ext_iff.mp; apply hpush_top.hom_ext
      · apply CommRingCat.hom_ext; ext b
        change φ_bar (ψ (algebraMap Γ(X_s, W_s) R_Xs ((q_X.appLE W W_s le_rfl).hom b))) =
          algebraMap Γ(X_s, W_s) R_Xs ((q_X.appLE W W_s le_rfl).hom b)
        rw [IsLocalization.lift_eq, show g_s.hom ((q_X.appLE W W_s le_rfl).hom b) = m_B.hom b from
          congrArg (fun k : Γ(X, W) ⟶ CommRingCat.of Q => k.hom b) hg_s_B]
        exact hφ_germ x_s hx_eq hx_Ws b
      · apply CommRingCat.hom_ext; ext c
        change φ_bar (ψ (algebraMap Γ(X_s, W_s) R_Xs (((pullback.fst q f).appLE ⊤ W_s hWs_fst).hom c))) =
          algebraMap Γ(X_s, W_s) R_Xs (((pullback.fst q f).appLE ⊤ W_s hWs_fst).hom c)
        rw [IsLocalization.lift_eq, show g_s.hom (((pullback.fst q f).appLE ⊤ W_s hWs_fst).hom c) = m_k.hom c from
          congrArg (fun k : Γ(S_k, ⊤) ⟶ CommRingCat.of Q => k.hom c) hg_s_k]
        let r_c : S.residueField s := (Scheme.ΓSpecIso (S.residueField s)).hom.hom c
        obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective r_c
        change φ_bar (Ideal.Quotient.lift (IsLocalRing.maximalIdeal R_S) r_to_Q (fun a ha => RingHom.mem_ker.mp (hr_kill ha)) r_c) = _
        rw [← ha, show IsLocalRing.residue R_S a = Ideal.Quotient.mk (IsLocalRing.maximalIdeal R_S) a from rfl, Ideal.Quotient.lift_mk]
        change φ_stalk ((f.stalkMap x).hom a) = _
        rw [hφ_f x_s hx_eq a, hgerm_sk ((pullback.fst q f).base x_s) c a ha]
        exact (appLE_germ_apply (pullback.fst q f) ⊤ W_s hWs_fst x_s hx_Ws c).symm
    exact ⟨RingEquiv.ofRingHom ψ φ_bar hleft hright, fun r =>
      congrArg (fun f : Q →+* Q => f (Ideal.Quotient.mk I_max r)) hleft⟩
  have hmem_range : x ∈ Set.range q_X.base := by
    rw [Scheme.Pullback.range_snd, Scheme.range_fromSpecResidueField, Set.mem_preimage,
      Set.mem_singleton_iff]
  refine ⟨?_, hfiber⟩
  obtain ⟨x_s, hx_eq⟩ := hmem_range
  refine ⟨x_s, hx_eq, fun x_s' hx_eq' => ?_⟩
  have hx_Ws : x_s ∈ W_s := by change q_X.base x_s ∈ W; rw [hx_eq]; exact hxW
  have hx_Ws' : x_s' ∈ W_s := by change q_X.base x_s' ∈ W; rw [hx_eq']; exact hxW
  have hpid : hWs_aff.primeIdealOf ⟨x_s', hx_Ws'⟩ = hWs_aff.primeIdealOf ⟨x_s, hx_Ws⟩ := by
    apply PrimeSpectrum.ext; ext b_s
    rw [hmem_prime_iff x_s' hx_eq' b_s, hmem_prime_iff x_s hx_eq b_s]
  have hfrom := congrArg hWs_aff.fromSpec hpid
  rw [hWs_aff.fromSpec_primeIdealOf ⟨x_s', hx_Ws'⟩, hWs_aff.fromSpec_primeIdealOf ⟨x_s, hx_Ws⟩] at hfrom
  exact hfrom

/-- Every point of a scheme-theoretic fibre `X ×_S Spec κ(s)` over `x ∈ X` (`f x = s`) has
stalk canonically isomorphic to `𝒪_{X, x} ⧸ (maximalIdeal 𝒪_{S, s}).map (f.stalkMap x).hom`,
and there is a unique such point in the fibre. -/
theorem stalk_fibre_equiv_quot_maximalIdeal {S X : Scheme.{u}} (f : X ⟶ S)
    {s : S} {x : X} (hx : f.base x = s) :
    let q := S.fromSpecResidueField s
    let X_s := pullback q f
    let q_X := pullback.snd q f
    (∃! x_s : X_s, q_X.base x_s = x) ∧
    ∀ (x_s : X_s) (hx_eq : q_X.base x_s = x),
      ∃ e : X_s.presheaf.stalk x_s ≃+*
          (X.presheaf.stalk x) ⧸
            (IsLocalRing.maximalIdeal (S.presheaf.stalk s)).map
              ((S.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ f.stalkMap x).hom,
        ∀ r : X.presheaf.stalk x,
          e (((X.presheaf.stalkCongr (.of_eq hx_eq)).inv ≫ q_X.stalkMap x_s).hom r) =
            Ideal.Quotient.mk _ r := by
  subst hx
  have haux := stalk_fibre_equiv_quot_maximalIdeal_aux f x
  rwa [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]

/-- Pullback of the ramification ideal along any base change `g : S' ⟶ S` is the ramification
ideal of the base-changed curve cover. -/
theorem ramificationIdeal_baseChange_eq_comap {S S' : Scheme.{u}} (g : S' ⟶ S)
    {X D : RelativeSmoothCurve S} (cov : RelativeCurveCover S X D) :
    ramificationIdeal (cov.baseChange g) = (ramificationIdeal cov).comap (pullback.snd g X.str) :=
  (@ramificationIdealOfHom_comap_of_isPullback _ _ _ _ (pullback.snd g X.str)
    (cov.baseChange g).toHom cov.toHom (pullback.snd g D.str)
    (RelativeCurveCover.isPullback_baseChangeRelCover g cov)
    ((AlgebraicGeometry.IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp cov.finite).2
    ((AlgebraicGeometry.IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp
      (cov.baseChange g).finite).2).symm

/-- Transport `subschemeι` across an equality of ideal sheaves. -/
theorem idealSheaf_eqToIso_hom_subschemeι {X : Scheme.{u}}
    {I J : X.IdealSheafData} (h : I = J) :
    (eqToIso (congrArg Scheme.IdealSheafData.subscheme h)).hom ≫ J.subschemeι = I.subschemeι := by
  subst h
  simp

/-- For any `RelativeCurveCover S X D`, the projection from the ramification subscheme `R ⟶ S`
is finite globally over `S` whenever `S` maps over a field of characteristic zero. -/
theorem isFinite_ramificationSubscheme {k : Type u} [Field k] [CharZero k]
    {S : Scheme.{u}} (sStr : S ⟶ Spec (.of k))
    {X D : RelativeSmoothCurve S} (cov : RelativeCurveCover S X D) :
    IsFinite ((ramificationIdeal cov).subschemeι ≫ X.str) := by
  let R_id := ramificationIdeal cov
  let p_R := R_id.subschemeι ≫ X.str
  have hp_prop : IsProper p_R := MorphismProperty.comp_mem @IsProper R_id.subschemeι X.str inferInstance X.proper
  have hiff : IsFinite p_R ↔ IsProper p_R ∧ ∀ s : S, (p_R ⁻¹' {s}).Finite :=
    (AlgebraicGeometry.IsFinite.tfae_isProper_locallyQuasiFinite p_R).out 1 2
  refine hiff.mpr ⟨hp_prop, fun s => ?_⟩
  let K : Type u := IsLocalRing.ResidueField (S.presheaf.stalk s)
  have instCharK : CharZero K := charZero_residueField_of_hom sStr s
  let q : Spec (.of K) ⟶ S := S.fromSpecResidueField s
  let cov_s := cov.fibre q
  let R_s := ramificationIdealOfHom cov_s.toHom
  have hfin_supp : R_s.supportSet.Finite :=
    finite_of_isClosed_ne_univ_smoothCurve (X.fibre q) R_s.isClosed_supportSet fun huniv =>
      @ramificationIdeal_curve_not_mem_genericPoint K inferInstance instCharK (X.fibre q) (D.fibre q) cov_s (huniv ▸ trivial)
  have hfin_Rs : Finite R_s.subscheme := by
    have hinj := (AlgebraicGeometry.IsPreimmersion.isEmbedding R_s.subschemeι).injective
    exact @Finite.of_injective R_s.subscheme R_s.supportSet hfin_supp.to_subtype
      (fun r => ⟨R_s.subschemeι r, by
        change R_s.subschemeι r ∈ (R_s.support : Set _)
        rw [← Scheme.IdealSheafData.range_subschemeι R_s]; exact ⟨r, rfl⟩⟩)
      (fun _ _ h => hinj (congrArg Subtype.val h))
  let R_s' : (Limits.pullback q X.str).IdealSheafData := R_s
  have hram_eq : R_s' = R_id.comap (pullback.snd q X.str) := ramificationIdeal_baseChange_eq_comap q cov
  let e_sub : R_s'.subscheme ≅ pullback (pullback.snd q X.str) R_id.subschemeι :=
    eqToIso (congrArg Scheme.IdealSheafData.subscheme hram_eq) ≪≫ R_id.comapIso (pullback.snd q X.str)
  have hpb : IsPullback (e_sub.hom ≫ pullback.snd _ _) (R_s'.subschemeι ≫ pullback.fst q X.str) p_R q := by
    refine IsPullback.paste_vert ?_ (IsPullback.of_hasPullback q X.str).flip
    refine (IsPullback.of_hasPullback (pullback.snd q X.str) R_id.subschemeι).flip.of_iso
      e_sub.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by
        rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp,
          show e_sub.hom = (eqToIso (congrArg Scheme.IdealSheafData.subscheme hram_eq)).hom ≫
            (R_id.comapIso (pullback.snd q X.str)).hom from rfl,
          Category.assoc, R_id.comapIso_hom_fst, idealSheaf_eqToIso_hom_subschemeι hram_eq])
      (by simp) (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
  have hpre_eq : p_R.base ⁻¹' {s} = Set.range (e_sub.hom ≫ pullback.snd _ _).base := by
    rw [← hpb.isoPullback_hom_fst,
      show ⇑(hpb.isoPullback.hom ≫ pullback.fst p_R q) = ⇑(pullback.fst p_R q) ∘ ⇑hpb.isoPullback.hom from rfl,
      Set.range_comp, show Set.range ⇑hpb.isoPullback.hom = Set.univ from hpb.isoPullback.hom.homeomorph.range_eq_univ,
      Set.image_univ, Scheme.Pullback.range_fst]
    congr 1; exact (Scheme.range_fromSpecResidueField s).symm
  rw [hpre_eq]
  exact @Set.finite_range _ _ (e_sub.hom ≫ pullback.snd _ _).base hfin_Rs

end FlatFiniteRamification

end SimplyBranched.Deformation
