/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.FixedSource.CurveFoundations
public import SimplyBranched.FixedSource.GrassmannianDuality
public import SimplyBranched.FixedSource.IncidenceVariety
public import SimplyBranched.FixedSource.LefschetzDerivations
public import SimplyBranched.FixedSource.LefschetzSection
public import SimplyBranched.PadicTopology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Cover.Directed
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sets.Closeds
public import StacksFrontier.AlgebraicGeometry.Ample.NonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Charts
public import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Generation
public import StacksFrontier.AlgebraicGeometry.GrassmannianScheme.ChartMatrix
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.DedekindBase
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseFiber
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseMorphism
public import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.FibrewiseCriterion
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.FiniteIffQuasiFinite
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.StalkDimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.Normal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.OpenLocus
public import StacksFrontier.AlgebraicGeometry.ProjectiveCurve.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.BaseChange
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.StandardAffineChart
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.CrossMultiplication
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Grassmannian
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OverBase
public import StacksFrontier.AlgebraicGeometry.Recovery27.GrassmannianScheme
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Pullback
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections
public import StacksFrontier.AlgebraicGeometry.Variety.MiracleFlatEtale
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedIrreducible
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
public import StacksFrontier.NumberTheory.Drinfeld.CurveFunctionField
public import StacksFrontier.RingTheory.Kaehler.Separable
public import StacksFrontier.RingTheory.TranscendenceDegree.FractionRing
public import StacksFrontier.Topology.Dimension.DimensionLEOne
public import StacksFrontier.Topology.Dimension.LocalKrullDim

/-! ## Lefschetz pencil existence: critical-point bounds and non-emptiness over k̄ -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry Grassmannian Stacks.ProjectiveSpaceModuli Stacks.ProjectiveFromSections
  Stacks.Ample
open scoped TensorProduct

universe u

namespace SimplyBranched

section LefschetzPencilExistence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

private lemma no_k0_point_critical {k₀ Ω : Type u} [Field k₀] [IsAlgClosed k₀] [Field Ω]
    [Algebra k₀ Ω] {r : ℕ} (C₀ : SmoothCurve k₀) {L₀ : C₀.toScheme.Modules}
    [IsInvertibleModule C₀.toScheme L₀] {b : Fin (r + 1) → Γ(L₀, ⊤)}
    (hb_gen : GeneratesStalks b)
    (hb_closed : IsClosedImmersion (toProjectiveSpaceOver b hb_gen C₀.str))
    (hU₀ : IsAffineOpen (nvOpen L₀ (b 0)))
    (a_Ω : Fin (r + 1) → Ω) (ha_indep : AlgebraicIndependent k₀ a_Ω) (c_Ω : Ω)
    [Algebra k₀ Γ(C₀.toScheme, nvOpen L₀ (b 0))]
    (halg_A0 : ∀ c : k₀, algebraMap k₀ Γ(C₀.toScheme, nvOpen L₀ (b 0)) c =
      (C₀.str.appLE ⊤ (nvOpen L₀ (b 0)) le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c))
    (m : Ideal (Ω ⊗[k₀] Γ(C₀.toScheme, nvOpen L₀ (b 0)))) [m.IsMaximal]
    (q_m : (Ω ⊗[k₀] Γ(C₀.toScheme, nvOpen L₀ (b 0))) →ₐ[Ω] Ω)
    (hq_ker : RingHom.ker q_m.toRingHom = m)
    (h_mem : (∑ a : Fin (r + 1), a_Ω a ⊗ₜ[k₀]
        div (b 0) le_rfl (resT (nvOpen L₀ (b 0)) (b a))) -
        c_Ω ⊗ₜ[k₀] (1 : Γ(C₀.toScheme, nvOpen L₀ (b 0))) ∈ m ^ 2) :
    let U₀ := nvOpen L₀ (b 0)
    let A₀ := Γ(C₀.toScheme, U₀)
    let φ_m : A₀ →+* Ω :=
      q_m.toRingHom.comp (Algebra.TensorProduct.includeRight (R := k₀) (A := Ω) (B := A₀)).toRingHom
    RingHom.ker φ_m = ⊥ := by
  let U₀ := nvOpen L₀ (b 0)
  let A₀ := Γ(C₀.toScheme, U₀)
  let B := Ω ⊗[k₀] A₀
  let φ_m : A₀ →+* Ω :=
    q_m.toRingHom.comp (Algebra.TensorProduct.includeRight (R := k₀) (A := Ω) (B := A₀)).toRingHom
  let x : Fin (r + 1) → A₀ := fun a => div (b 0) le_rfl (resT U₀ (b a))
  have _ : Nontrivial A₀ := ⟨⟨1, 0, fun h =>
    one_ne_zero ((map_one φ_m).symm.trans ((congrArg φ_m h).trans (map_zero φ_m)))⟩⟩
  have _ : IsDomain A₀ := isDomain_of_nontrivial_isAffineOpen hU₀
  by_contra hp₀_ne
  let p₀ : Ideal A₀ := RingHom.ker φ_m
  have _ : p₀.IsPrime := RingHom.ker_isPrime _
  let z₀ : C₀.toScheme := hU₀.fromSpec ⟨p₀, inferInstance⟩
  have hz₀_U₀ : z₀ ∈ U₀ := (hU₀.isoSpec.inv ⟨p₀, inferInstance⟩).2
  have hz₀_ne : z₀ ≠ genericPoint C₀.toScheme := by
    intro heq
    have hcl_univ : closure ({z₀} : Set C₀.toScheme) = Set.univ := by
      rw [heq]; exact genericPoint_closure C₀.toScheme
    have hbot_mem : hU₀.fromSpec ⟨⊥, Ideal.isPrime_bot⟩ ∈ closure ({z₀} : Set C₀.toScheme) := by
      rw [hcl_univ]; trivial
    have h_emb := U₀.isOpenEmbedding'.comp hU₀.isoSpec.inv.homeomorph.isOpenEmbedding
    have hspec_mem : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A₀) ∈
        closure ({(⟨p₀, inferInstance⟩ : PrimeSpectrum A₀)} : Set (PrimeSpectrum A₀)) := by
      rw [mem_closure_iff]
      intro W hW_open hbotW
      have hopenW : IsOpen (hU₀.fromSpec.base '' W) := by
        change IsOpen ((Subtype.val ∘ ⇑hU₀.isoSpec.inv.homeomorph) '' W)
        exact h_emb.isOpenMap W hW_open
      obtain ⟨u, hu_mem, hu_eq⟩ := mem_closure_iff.mp hbot_mem
        (hU₀.fromSpec.base '' W) hopenW ⟨⟨⊥, Ideal.isPrime_bot⟩, hbotW, rfl⟩
      rw [Set.mem_singleton_iff] at hu_eq
      obtain ⟨w, hwW, hfw⟩ := hu_mem
      have heq_w : w = ⟨p₀, inferInstance⟩ := h_emb.injective (by
        change U₀.ι.base (hU₀.isoSpec.inv.homeomorph w) =
          U₀.ι.base (hU₀.isoSpec.inv.homeomorph ⟨p₀, inferInstance⟩)
        exact hfw.trans hu_eq)
      exact ⟨⟨p₀, inferInstance⟩, heq_w ▸ hwW, rfl⟩
    rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus] at hspec_mem
    exact hp₀_ne (le_bot_iff.mp (SetLike.coe_subset_coe.mp hspec_mem))
  have _ : IsDiscreteValuationRing (C₀.toScheme.presheaf.stalk z₀) :=
    (isClosed_and_isDVR_stalk_of_ne_genericPoint C₀ z₀ hz₀_ne).2
  let S₀ := C₀.toScheme.presheaf.stalk z₀
  obtain ⟨ϖ₀, hϖ₀_irr⟩ := IsDiscreteValuationRing.exists_irreducible S₀
  have hϖ₀ : IsLocalRing.maximalIdeal S₀ = Ideal.span {ϖ₀} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ₀).mp hϖ₀_irr
  have hϖ₀_ne : ϖ₀ ≠ 0 := hϖ₀_irr.ne_zero
  obtain ⟨e₀, he₀⟩ := isAlgClosed_residueField_equiv C₀ z₀ hz₀_ne
  let q₀ : S₀ →+* k₀ := e₀.toRingHom.comp (C₀.toScheme.residue z₀).hom
  have hq₀_ker : RingHom.ker q₀ = IsLocalRing.maximalIdeal S₀ := by
    ext s
    rw [RingHom.mem_ker]
    change e₀ ((C₀.toScheme.residue z₀).hom s) = 0 ↔ s ∈ IsLocalRing.maximalIdeal S₀
    rw [e₀.map_eq_zero_iff]
    exact IsLocalRing.residue_eq_zero_iff _
  have hq₀_ϖ : q₀ ϖ₀ = 0 := by
    rw [← RingHom.mem_ker, hq₀_ker, hϖ₀]
    exact Ideal.subset_span rfl
  let germ : A₀ →+* S₀ := (C₀.toScheme.presheaf.germ U₀ z₀ hz₀_U₀).hom
  let base_A : k₀ →+* A₀ :=
    (C₀.str.appLE ⊤ U₀ le_top).hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom
  let ι_S0 : k₀ →+* S₀ := germ.comp base_A
  have hq₀_ι : ∀ c : k₀, q₀ (ι_S0 c) = c := fun c => he₀ U₀ hz₀_U₀ c
  have hs_div : ∀ s : S₀, ∃ d : S₀, s - ι_S0 (q₀ s) = ϖ₀ * d := fun s => by
    have hmem_m : s - ι_S0 (q₀ s) ∈ IsLocalRing.maximalIdeal S₀ := by
      rw [← hq₀_ker, RingHom.mem_ker, map_sub, hq₀_ι, sub_self]
    rw [hϖ₀, Ideal.mem_span_singleton] at hmem_m
    obtain ⟨d, hd⟩ := hmem_m
    exact ⟨d, hd⟩
  let d_fun : S₀ → S₀ := fun s => Classical.choose (hs_div s)
  have hd_spec : ∀ s : S₀, s - ι_S0 (q₀ s) = ϖ₀ * d_fun s :=
    fun s => Classical.choose_spec (hs_div s)
  have hd_one : d_fun 1 = 0 := by
    apply mul_left_cancel₀ hϖ₀_ne
    rw [← hd_spec 1, map_one, map_one, sub_self, mul_zero]
  have hd_zero : d_fun 0 = 0 := by
    apply mul_left_cancel₀ hϖ₀_ne
    rw [← hd_spec 0, map_zero, map_zero, sub_self, mul_zero]
  have hd_add : ∀ s₁ s₂ : S₀, d_fun (s₁ + s₂) = d_fun s₁ + d_fun s₂ := fun s₁ s₂ => by
    apply mul_left_cancel₀ hϖ₀_ne
    rw [mul_add, ← hd_spec s₁, ← hd_spec s₂, ← hd_spec (s₁ + s₂), map_add, map_add]
    ring
  have hd_mul : ∀ s₁ s₂ : S₀,
      d_fun (s₁ * s₂) = ι_S0 (q₀ s₁) * d_fun s₂ + ι_S0 (q₀ s₂) * d_fun s₁ +
        ϖ₀ * (d_fun s₁ * d_fun s₂) := fun s₁ s₂ => by
    apply mul_left_cancel₀ hϖ₀_ne
    have h1 : s₁ = ι_S0 (q₀ s₁) + ϖ₀ * d_fun s₁ := eq_add_of_sub_eq' (hd_spec s₁)
    have h2 : s₂ = ι_S0 (q₀ s₂) + ϖ₀ * d_fun s₂ := eq_add_of_sub_eq' (hd_spec s₂)
    calc
      ϖ₀ * d_fun (s₁ * s₂) = s₁ * s₂ - ι_S0 (q₀ (s₁ * s₂)) := (hd_spec (s₁ * s₂)).symm
      _ = (ι_S0 (q₀ s₁) + ϖ₀ * d_fun s₁) * (ι_S0 (q₀ s₂) + ϖ₀ * d_fun s₂) -
            ι_S0 (q₀ s₁) * ι_S0 (q₀ s₂) := by
          rw [map_mul, map_mul, congrArg₂ (· * ·) h1 h2]
      _ = ϖ₀ * (ι_S0 (q₀ s₁) * d_fun s₂ + ι_S0 (q₀ s₂) * d_fun s₁ +
            ϖ₀ * (d_fun s₁ * d_fun s₂)) := by ring
  let δ : S₀ →+* DualNumber k₀ :=
    { toFun := fun s => TrivSqZeroExt.inl (q₀ s) + TrivSqZeroExt.inr (q₀ (d_fun s))
      map_one' := by ext <;> simp [hd_one]
      map_mul' := fun s₁ s₂ => by
        ext
        · simp [map_mul]
        · simp [hd_mul, map_add, map_mul, hq₀_ι, hq₀_ϖ]
          ring
      map_zero' := by ext <;> simp [hd_zero]
      map_add' := fun s₁ s₂ => by
        ext <;> simp [hd_add, map_add] }
  let δ₀_S : S₀ →+* DualNumber k₀ :=
    (TrivSqZeroExt.inlHom k₀ k₀).comp q₀
  have hδ_ϖ : (δ ϖ₀).snd = 1 := by
    have hd_ϖ : d_fun ϖ₀ = 1 := by
      apply mul_left_cancel₀ hϖ₀_ne
      rw [← hd_spec ϖ₀, hq₀_ϖ, map_zero, sub_zero, mul_one]
    change (0 : k₀) + q₀ (d_fun ϖ₀) = 1
    rw [hd_ϖ, map_one, zero_add]
  have hδ_ne : δ ≠ δ₀_S := fun heq => by
    have h0 := congrArg (fun f : S₀ →+* DualNumber k₀ => (f ϖ₀).snd) heq
    rw [hδ_ϖ] at h0
    exact one_ne_zero h0
  let _ : Algebra A₀ S₀ := C₀.toScheme.presheaf.algebra_section_stalk ⟨z₀, hz₀_U₀⟩
  have hloc : IsLocalization.AtPrime S₀ p₀ :=
    hU₀.isLocalization_stalk' ⟨p₀, inferInstance⟩ hz₀_U₀
  have _ := hloc
  let δ_A : A₀ →+* DualNumber k₀ := δ.comp germ
  let δ₀_A : A₀ →+* DualNumber k₀ := δ₀_S.comp germ
  have hδA_ne : δ_A ≠ δ₀_A := fun heq => hδ_ne (IsLocalization.ringHom_ext p₀.primeCompl heq)
  have hbase_d : ∀ c : k₀, (δ_A (base_A c)).snd = 0 := fun c => by
    have hdc : d_fun (ι_S0 c) = 0 := by
      apply mul_left_cancel₀ hϖ₀_ne
      rw [← hd_spec (ι_S0 c), hq₀_ι c, sub_self, mul_zero]
    change (0 : k₀) + q₀ (d_fun (ι_S0 c)) = 0
    rw [hdc, map_zero, zero_add]
  have hδ_base : ∀ c : k₀, δ_A (base_A c) = δ₀_A (base_A c) := fun c => by
    ext
    · change q₀ (ι_S0 c) + 0 = q₀ (ι_S0 c); rw [add_zero]
    · change (δ_A (base_A c)).snd = 0; exact hbase_d c
  have hker_q0 : RingHom.ker (q₀.comp germ) = p₀ := by
    ext a
    rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, hq₀_ker]
    constructor
    · intro ha
      by_contra ha_not
      have hu : IsUnit (germ a) :=
        IsLocalization.map_units S₀ (⟨a, ha_not⟩ : p₀.primeCompl)
      exact (IsLocalRing.maximalIdeal.isMaximal S₀).ne_top
        (Ideal.eq_top_of_isUnit_mem _ ha hu)
    · intro ha
      have hmap : Ideal.map germ p₀ = IsLocalRing.maximalIdeal S₀ :=
        IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := S₀) p₀
      rw [← hmap]
      exact Ideal.mem_map_of_mem germ ha
  have hφ_factor : ∀ a : A₀, φ_m a = algebraMap k₀ Ω (q₀ (germ a)) := fun a => by
    have hdiff : a - base_A (q₀ (germ a)) ∈ p₀ := by
      rw [← hker_q0, RingHom.mem_ker, RingHom.comp_apply, map_sub, map_sub]
      change q₀ (germ a) - q₀ (ι_S0 (q₀ (germ a))) = 0
      rw [hq₀_ι, sub_self]
    have h0 : φ_m (a - base_A (q₀ (germ a))) = 0 := (RingHom.mem_ker.mp hdiff)
    rw [map_sub, sub_eq_zero] at h0
    rw [h0]
    change q_m (1 ⊗ₜ[k₀] base_A (q₀ (germ a))) = algebraMap k₀ Ω (q₀ (germ a))
    dsimp [base_A]
    rw [← halg_A0, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one]
    change q_m (algebraMap Ω (Ω ⊗[k₀] _) (algebraMap k₀ Ω (q₀ (germ a)))) =
      algebraMap k₀ Ω (q₀ (germ a))
    rw [q_m.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  let dualMap : DualNumber k₀ →+* DualNumber Ω :=
    { toFun := fun d =>
        TrivSqZeroExt.inl (algebraMap k₀ Ω d.fst) + TrivSqZeroExt.inr (algebraMap k₀ Ω d.snd)
      map_one' := by ext <;> simp
      map_mul' := fun x y => by
        ext
        · change algebraMap k₀ Ω (x.fst * y.fst) + 0 =
            (algebraMap k₀ Ω x.fst + 0) * (algebraMap k₀ Ω y.fst + 0)
          rw [add_zero, add_zero, add_zero, map_mul]
        · rw [DualNumber.snd_mul, DualNumber.snd_mul]
          change 0 + algebraMap k₀ Ω (x.fst * y.snd + x.snd * y.fst) =
            (algebraMap k₀ Ω x.fst + 0) * (0 + algebraMap k₀ Ω y.snd) +
              (0 + algebraMap k₀ Ω x.snd) * (algebraMap k₀ Ω y.fst + 0)
          rw [zero_add, zero_add, zero_add, add_zero, add_zero, map_add, map_mul, map_mul]
      map_zero' := by ext <;> simp
      map_add' := fun x y => by
        ext
        · simp [map_add]
        · change 0 + algebraMap k₀ Ω (x + y).snd =
            (0 + algebraMap k₀ Ω x.snd) + (0 + algebraMap k₀ Ω y.snd)
          rw [zero_add, zero_add, zero_add, TrivSqZeroExt.snd_add, map_add] }
  let g_alg : A₀ →ₐ[k₀] DualNumber Ω :=
    { toRingHom := dualMap.comp δ_A
      commutes' := fun c => by
        change dualMap (δ_A (algebraMap k₀ A₀ c)) = algebraMap k₀ (DualNumber Ω) c
        rw [halg_A0 c]
        ext
        · change algebraMap k₀ Ω (q₀ (ι_S0 c) + 0) + 0 = (algebraMap k₀ (DualNumber Ω) c).fst
          rw [add_zero, add_zero, hq₀_ι, TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.fst_inl]
        · change 0 + algebraMap k₀ Ω (δ_A (base_A c)).snd = (algebraMap k₀ (DualNumber Ω) c).snd
          rw [zero_add, hbase_d c, map_zero, TrivSqZeroExt.algebraMap_eq_inl',
            TrivSqZeroExt.snd_inl] }
  let Ψ₀ : B →ₐ[k₀] DualNumber Ω :=
    Algebra.TensorProduct.lift ((Algebra.ofId Ω (DualNumber Ω)).restrictScalars k₀)
      g_alg (fun _ _ => mul_comm _ _)
  let Ψ : B →ₐ[Ω] DualNumber Ω :=
    { toRingHom := Ψ₀.toRingHom
      commutes' := fun ω => by
        change Ψ₀ (algebraMap Ω B ω) = algebraMap Ω (DualNumber Ω) ω
        rw [Algebra.TensorProduct.algebraMap_apply]
        change (algebraMap Ω (DualNumber Ω) ω) * g_alg 1 = algebraMap Ω (DualNumber Ω) ω
        rw [map_one, mul_one] }
  have hΨ_tmul : ∀ (ω : Ω) (a : A₀),
      Ψ (ω ⊗ₜ[k₀] a) = TrivSqZeroExt.inl (ω * algebraMap k₀ Ω (δ_A a).fst) +
        TrivSqZeroExt.inr (ω * algebraMap k₀ Ω (δ_A a).snd) :=
    fun ω a => by
      change (TrivSqZeroExt.inl ω : DualNumber Ω) * g_alg a = _
      dsimp [g_alg, dualMap]
      ext
      · change ω * (algebraMap k₀ Ω (δ_A a).fst + 0) = ω * algebraMap k₀ Ω (δ_A a).fst + 0
        rw [add_zero, add_zero]
      · rw [DualNumber.snd_mul]
        change ω * (0 + algebraMap k₀ Ω (δ_A a).snd) +
            (0 : Ω) * (algebraMap k₀ Ω (δ_A a).fst + 0) =
          0 + ω * algebraMap k₀ Ω (δ_A a).snd
        ring
  have hΨ_fst : ∀ u : B, (Ψ u).fst = q_m u := fun u => by
    induction u using TensorProduct.inductionOn with
    | tmul ω a =>
      rw [hΨ_tmul]
      change ω * algebraMap k₀ Ω (δ_A a).fst + 0 = q_m (ω ⊗ₜ[k₀] a)
      rw [add_zero]
      change ω * algebraMap k₀ Ω (q₀ (germ a) + 0) = q_m (ω ⊗ₜ[k₀] a)
      rw [add_zero, ← hφ_factor a]
      change ω * q_m (1 ⊗ₜ[k₀] a) = q_m (ω ⊗ₜ[k₀] a)
      rw [← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy => simp [map_add, hx, hy]
  have hΨ_ker : m ^ 2 ≤ RingHom.ker Ψ.toRingHom := by
    rw [pow_two, Ideal.mul_le]
    intro x₁ hx₁ x₂ hx₂
    rw [RingHom.mem_ker, map_mul]
    have hfst1 : (Ψ x₁).fst = 0 := by
      rw [hΨ_fst]; exact RingHom.mem_ker.mp (hq_ker.symm ▸ hx₁)
    have hfst2 : (Ψ x₂).fst = 0 := by
      rw [hΨ_fst]; exact RingHom.mem_ker.mp (hq_ker.symm ▸ hx₂)
    ext <;> simp [hfst1, hfst2]
  have hΨ_rat : Ψ ((∑ a : Fin (r + 1), a_Ω a ⊗ₜ[k₀] x a) - c_Ω ⊗ₜ[k₀] (1 : A₀)) = 0 :=
    (RingHom.mem_ker.mp (hΨ_ker h_mem))
  have hsnd0 : (∑ a : Fin (r + 1), (δ_A (x a)).snd • a_Ω a) = 0 := by
    have htmul : ∀ (ω : Ω) (a : A₀), (Ψ (ω ⊗ₜ[k₀] a)).snd = ω * algebraMap k₀ Ω (δ_A a).snd :=
      fun ω a => by rw [hΨ_tmul]; simp
    have hsum_eq : (Ψ (∑ a : Fin (r + 1), a_Ω a ⊗ₜ[k₀] x a) - Ψ (c_Ω ⊗ₜ[k₀] (1 : A₀))).snd =
        ∑ a : Fin (r + 1), (δ_A (x a)).snd • a_Ω a := by
      rw [TrivSqZeroExt.snd_sub, map_sum]
      have hs : (∑ a : Fin (r + 1), Ψ (a_Ω a ⊗ₜ[k₀] x a)).snd =
          ∑ a : Fin (r + 1), (δ_A (x a)).snd • a_Ω a := by
        rw [TrivSqZeroExt.snd_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [htmul, Algebra.smul_def]; ring
      have h1 : (Ψ (c_Ω ⊗ₜ[k₀] (1 : A₀))).snd = 0 := by
        rw [htmul, show (1 : A₀) = base_A 1 from (map_one base_A).symm,
          hbase_d 1, map_zero, mul_zero]
      rw [hs, h1, sub_zero]
    rw [map_sub] at hΨ_rat
    rw [← hsum_eq]
    exact (congrArg TrivSqZeroExt.snd hΨ_rat).trans TrivSqZeroExt.snd_zero
  have hx_eq : ∀ a : Fin (r + 1), δ_A (x a) = δ₀_A (x a) := fun a => by
    have hcoeff := (Fintype.linearIndependent_iff.mp ha_indep.linearIndependent) _ hsnd0 a
    ext
    · change q₀ (germ (x a)) + 0 = q₀ (germ (x a)); rw [add_zero]
    · exact hcoeff
  exact hδA_ne (spec_eq_of_eq_on_ratios hb_gen hb_closed hU₀ hδ_base hx_eq)

private lemma no_triple_point {k₀ Ω : Type u} [Field k₀] [Field Ω] [CharZero k₀] [Algebra k₀ Ω]
    {r : ℕ} (hr : 2 ≤ r) {A₀ F₀ : Type u} [CommRing A₀] [IsDomain A₀] [Field F₀]
    [Algebra k₀ A₀] [Algebra A₀ F₀] [IsFractionRing A₀ F₀] [Algebra k₀ F₀]
    [IsScalarTower k₀ A₀ F₀] (x : Fin (r + 1) → A₀) (xF : Fin (r + 1) → F₀)
    (hxF_def : ∀ a, xF a = algebraMap A₀ F₀ (x a)) (hxF0 : xF 0 = 1)
    (hK₁_alg : Algebra.IsAlgebraic (IntermediateField.adjoin k₀ {xF ⟨1, by omega⟩}) F₀)
    (liftDual : F₀ →ₐ[k₀] DualNumber F₀) (hfst : ∀ z, (liftDual z).fst = z)
    (hDx1 : (liftDual (xF ⟨1, by omega⟩)).snd = 1)
    (hDDx2 : (liftDual ((liftDual (xF ⟨2, by omega⟩)).snd)).snd ≠ 0)
    (a_Ω : Fin (r + 1) → Ω) (ha_indep : AlgebraicIndependent k₀ a_Ω) (c_Ω : Ω)
    (m : Ideal (Ω ⊗[k₀] A₀)) (q_m : (Ω ⊗[k₀] A₀) →ₐ[Ω] Ω)
    (hq_ker : RingHom.ker q_m.toRingHom = m)
    (ι : F₀ →ₐ[k₀] Ω) (hι_eq : ∀ a : A₀, ι (algebraMap A₀ F₀ a) = q_m (1 ⊗ₜ[k₀] a)) :
    (∑ a : Fin (r + 1), a_Ω a ⊗ₜ[k₀] x a) - c_Ω ⊗ₜ[k₀] (1 : A₀) ∉ m ^ 3 := by
  classical
  have _ : CharZero Ω := charZero_of_injective_algebraMap (RingHom.injective (algebraMap k₀ Ω))
  let D : F₀ → F₀ := fun z => (liftDual z).snd
  have hD_add : ∀ u v, D (u + v) = D u + D v := fun u v => by dsimp [D]; rw [map_add]; rfl
  have hD_mul : ∀ u v, D (u * v) = u * D v + D u * v := fun u v => by
    dsimp [D]; rw [map_mul, DualNumber.snd_mul, hfst u, hfst v]
  have hD_alg : ∀ c : k₀, D (algebraMap k₀ F₀ c) = 0 := fun c => by
    dsimp [D]; rw [liftDual.commutes]
    change TrivSqZeroExt.snd (TrivSqZeroExt.inl (algebraMap k₀ F₀ c)) = 0
    rw [TrivSqZeroExt.snd_inl]
  have hD_zero : D 0 = 0 := by convert hD_alg 0; exact (map_zero _).symm
  have hD_one : D 1 = 0 := by convert hD_alg 1; exact (map_one _).symm
  let j₂ : F₀ →ₐ[k₀] Jet2 Ω :=
    { toFun := fun z => ⟨ι z, ι (D z), (2 : Ω)⁻¹ * ι (D (D z))⟩
      map_one' := by
        show (⟨ι 1, ι (D 1), (2 : Ω)⁻¹ * ι (D (D 1))⟩ : Jet2 Ω) = ⟨1, 0, 0⟩
        rw [map_one, hD_one, hD_zero, map_zero, mul_zero]
      map_mul' := fun u v => by
        show (⟨ι (u * v), ι (D (u * v)), (2 : Ω)⁻¹ * ι (D (D (u * v)))⟩ : Jet2 Ω) =
          ⟨ι u * ι v, ι u * ι (D v) + ι (D u) * ι v,
            ι u * ((2 : Ω)⁻¹ * ι (D (D v))) + ι (D u) * ι (D v) +
              ((2 : Ω)⁻¹ * ι (D (D u))) * ι v⟩
        ext
        · simp
        · simp [hD_mul, map_add, map_mul]
        · dsimp only
          have h2 : (2 : Ω) ≠ 0 := two_ne_zero
          have hdd : D (D (u * v)) = u * D (D v) + 2 * (D u * D v) + D (D u) * v := by
            rw [hD_mul, hD_add, hD_mul, hD_mul]; ring
          rw [hdd, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_ofNat]
          field_simp [h2]
      map_zero' := by
        show (⟨ι 0, ι (D 0), (2 : Ω)⁻¹ * ι (D (D 0))⟩ : Jet2 Ω) = ⟨0, 0, 0⟩
        rw [map_zero, hD_zero, hD_zero, map_zero, mul_zero]
      map_add' := fun u v => by
        show (⟨ι (u + v), ι (D (u + v)), (2 : Ω)⁻¹ * ι (D (D (u + v)))⟩ : Jet2 Ω) =
          ⟨ι u + ι v, ι (D u) + ι (D v),
            (2 : Ω)⁻¹ * ι (D (D u)) + (2 : Ω)⁻¹ * ι (D (D v))⟩
        ext <;> simp [hD_add, map_add, mul_add]
      commutes' := fun c => by
        show (⟨ι (algebraMap k₀ F₀ c), ι (D (algebraMap k₀ F₀ c)),
            (2 : Ω)⁻¹ * ι (D (D (algebraMap k₀ F₀ c)))⟩ : Jet2 Ω) =
          ⟨algebraMap k₀ Ω c, 0, 0⟩
        simp [ι.commutes, hD_alg, hD_zero] }
  have _ : IsScalarTower k₀ Ω (Jet2 Ω) :=
    IsScalarTower.of_algebraMap_eq fun c => Jet2.ext (IsScalarTower.algebraMap_apply k₀ Ω Ω c) rfl rfl
  let B := Ω ⊗[k₀] A₀
  let Ψ₂ : B →ₐ[Ω] Jet2 Ω :=
    Algebra.TensorProduct.lift (Algebra.ofId Ω (Jet2 Ω))
      (j₂.comp (IsScalarTower.toAlgHom k₀ A₀ F₀)) (fun _ _ => mul_comm _ _)
  have hterm : ∀ (ω : Ω) (a : A₀),
      Ψ₂ (ω ⊗ₜ[k₀] a) =
        ⟨ω * ι (algebraMap A₀ F₀ a), ω * ι (D (algebraMap A₀ F₀ a)),
          ω * ((2 : Ω)⁻¹ * ι (D (D (algebraMap A₀ F₀ a))))⟩ := fun ω a => by
    change (⟨ω, 0, 0⟩ : Jet2 Ω) * ⟨ι (algebraMap A₀ F₀ a), ι (D (algebraMap A₀ F₀ a)),
      (2 : Ω)⁻¹ * ι (D (D (algebraMap A₀ F₀ a)))⟩ = _
    show (⟨ω * ι (algebraMap A₀ F₀ a), ω * ι (D (algebraMap A₀ F₀ a)) + 0 * _,
      ω * ((2 : Ω)⁻¹ * ι (D (D (algebraMap A₀ F₀ a)))) + 0 * _ + 0 * _⟩ : Jet2 Ω) = _
    ext <;> simp
  have hΨ₂_c0 : ∀ u : B, (Ψ₂ u).c0 = q_m u := fun u => by
    induction u using TensorProduct.inductionOn with
    | tmul ω a =>
      rw [hterm ω a, hι_eq a]
      change ω * q_m (1 ⊗ₜ[k₀] a) = q_m (ω ⊗ₜ[k₀] a)
      rw [← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx₁ hx₂
  let trunc : Jet2 Ω →ₐ[Ω] DualNumber Ω :=
    { toFun := fun z => ⟨z.c0, z.c1⟩
      map_one' := rfl
      map_mul' := fun a b => rfl
      map_zero' := rfl
      map_add' := fun a b => rfl
      commutes' := fun ω => by
        rw [show algebraMap Ω (DualNumber Ω) ω = TrivSqZeroExt.inl ω from rfl]
        ext <;> simp [TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl] }
  let Ψ₁ : B →ₐ[Ω] DualNumber Ω := trunc.comp Ψ₂
  have hΨ₁_ker : m ^ 2 ≤ RingHom.ker Ψ₁.toRingHom := by
    rw [pow_two, Ideal.mul_le]
    intro u₁ hu₁ u₂ hu₂
    rw [RingHom.mem_ker, map_mul]
    have hc1 : (Ψ₂ u₁).c0 = 0 := by
      rw [hΨ₂_c0]; exact RingHom.mem_ker.mp (hq_ker.symm ▸ hu₁)
    have hc2 : (Ψ₂ u₂).c0 = 0 := by
      rw [hΨ₂_c0]; exact RingHom.mem_ker.mp (hq_ker.symm ▸ hu₂)
    ext
    · change (Ψ₂ u₁).c0 * (Ψ₂ u₂).c0 = 0; rw [hc1, zero_mul]
    · change (Ψ₂ u₁).c0 * (Ψ₂ u₂).c1 + (Ψ₂ u₁).c1 * (Ψ₂ u₂).c0 = 0
      rw [hc1, hc2, zero_mul, mul_zero, add_zero]
  have hΨ₂_ker : m ^ 3 ≤ RingHom.ker Ψ₂.toRingHom := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Ideal.mul_le]
    intro u₁ hu₁ u₂ hu₂
    rw [RingHom.mem_ker, map_mul]
    have h1 := RingHom.mem_ker.mp (hΨ₁_ker hu₁)
    have hc10 : (Ψ₂ u₁).c0 = 0 := congrArg TrivSqZeroExt.fst h1
    have hc11 : (Ψ₂ u₁).c1 = 0 := congrArg TrivSqZeroExt.snd h1
    have hc20 : (Ψ₂ u₂).c0 = 0 := by
      rw [hΨ₂_c0]; exact RingHom.mem_ker.mp (hq_ker.symm ▸ hu₂)
    ext
    · change (Ψ₂ u₁).c0 * (Ψ₂ u₂).c0 = 0; rw [hc10, zero_mul]
    · change (Ψ₂ u₁).c0 * (Ψ₂ u₂).c1 + (Ψ₂ u₁).c1 * (Ψ₂ u₂).c0 = 0
      rw [hc10, hc11, zero_mul, zero_mul, add_zero]
    · change (Ψ₂ u₁).c0 * (Ψ₂ u₂).c2 + (Ψ₂ u₁).c1 * (Ψ₂ u₂).c1 + (Ψ₂ u₁).c2 * (Ψ₂ u₂).c0 = 0
      rw [hc10, hc11, hc20, zero_mul, zero_mul, mul_zero, add_zero, add_zero]
  intro hmem3
  have h0 := RingHom.mem_ker.mp (hΨ₂_ker hmem3)
  have h0' : (∑ a : Fin (r + 1), Ψ₂ (a_Ω a ⊗ₜ[k₀] x a)) - Ψ₂ (c_Ω ⊗ₜ[k₀] (1 : A₀)) = 0 := by
    convert h0 using 1
    rw [map_sub, map_sum]; rfl
  have h_eq_c1 : (∑ a : Fin (r + 1), a_Ω a * ι (D (xF a))) = 0 := by
    have h1 := congrArg Jet2.c1 h0'
    have hsum1 : (∑ a : Fin (r + 1), Ψ₂ (a_Ω a ⊗ₜ[k₀] x a) - Ψ₂ (c_Ω ⊗ₜ[k₀] (1 : A₀))).c1 =
        (∑ a : Fin (r + 1), a_Ω a * ι (D (xF a))) := by
      have hsc : ∀ (s : Finset (Fin (r + 1))) (f : Fin (r + 1) → Jet2 Ω),
          (∑ a ∈ s, f a).c1 = ∑ a ∈ s, (f a).c1 := fun s f => by
        induction s using Finset.induction with
        | empty => rfl
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          exact congrArg ((f i).c1 + ·) ih
      change (∑ a : Fin (r + 1), Ψ₂ (a_Ω a ⊗ₜ[k₀] x a)).c1 - (Ψ₂ (c_Ω ⊗ₜ[k₀] (1 : A₀))).c1 = _
      rw [hsc, hterm c_Ω 1]
      dsimp only
      rw [map_one, hD_one, map_zero, mul_zero, sub_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hterm, hxF_def]
    rw [hsum1] at h1
    exact h1
  have h_eq_c2 : (∑ a : Fin (r + 1), a_Ω a * ι (D (D (xF a)))) = 0 := by
    have h2 := congrArg Jet2.c2 h0'
    have hsum2 : (∑ a : Fin (r + 1), Ψ₂ (a_Ω a ⊗ₜ[k₀] x a) - Ψ₂ (c_Ω ⊗ₜ[k₀] (1 : A₀))).c2 =
        (2 : Ω)⁻¹ * ∑ a : Fin (r + 1), a_Ω a * ι (D (D (xF a))) := by
      have hsc : ∀ (s : Finset (Fin (r + 1))) (f : Fin (r + 1) → Jet2 Ω),
          (∑ a ∈ s, f a).c2 = ∑ a ∈ s, (f a).c2 := fun s f => by
        induction s using Finset.induction with
        | empty => rfl
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          exact congrArg ((f i).c2 + ·) ih
      change (∑ a : Fin (r + 1), Ψ₂ (a_Ω a ⊗ₜ[k₀] x a)).c2 - (Ψ₂ (c_Ω ⊗ₜ[k₀] (1 : A₀))).c2 = _
      rw [hsc, hterm c_Ω 1]
      dsimp only
      rw [map_one, hD_one, hD_zero, map_zero, mul_zero, mul_zero, sub_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hterm, hxF_def]; dsimp only; ring
    rw [hsum2] at h2
    exact (mul_eq_zero.mp h2).resolve_left (inv_ne_zero two_ne_zero)
  let K_ι := ι.fieldRange
  let a_Ω' : Fin r → Ω := fun j => a_Ω j.succ
  let u : Fin 2 → Fin r → K_ι := fun b j =>
    if b = 0 then ⟨ι (D (xF j.succ)), ι.mem_fieldRange.mpr ⟨_, rfl⟩⟩
    else ⟨ι (D (D (xF j.succ))), ι.mem_fieldRange.mpr ⟨_, rfl⟩⟩
  have hu : LinearIndependent (↥K_ι) u := by
    have hr0 : 0 < r := by omega
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hu10 : (u 1 ⟨0, hr0⟩).1 = 0 := by
      dsimp [u]
      change ι (D (D (xF ⟨1, by omega⟩))) = 0
      rw [show D (xF ⟨1, by omega⟩) = 1 from hDx1, hD_one, map_zero]
    have hc0_eq : c 0 = 0 := by
      have h0 := congrArg Subtype.val (congrFun hc ⟨0, hr0⟩)
      simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Pi.zero_apply,
        ZeroMemClass.coe_zero] at h0
      change (c 0).1 * (u 0 ⟨0, hr0⟩).1 + (c 1).1 * (u 1 ⟨0, hr0⟩).1 = 0 at h0
      rw [show (u 0 ⟨0, hr0⟩).1 = 1 from by
        dsimp [u]
        change ι (D (xF ⟨1, by omega⟩)) = 1
        rw [show D (xF ⟨1, by omega⟩) = 1 from hDx1, map_one], hu10, mul_one, mul_zero,
        add_zero] at h0
      exact Subtype.ext h0
    have hc1_eq : c 1 = 0 := by
      have h2 := congrArg Subtype.val (congrFun hc ⟨1, by omega⟩)
      simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Pi.zero_apply,
        ZeroMemClass.coe_zero] at h2
      change (c 0).1 * (u 0 ⟨1, by omega⟩).1 + (c 1).1 * (u 1 ⟨1, by omega⟩).1 = 0 at h2
      rw [hc0_eq] at h2
      change (0 : Ω) * (u 0 ⟨1, by omega⟩).1 + (c 1).1 * ι (D (D (xF ⟨2, by omega⟩))) = 0 at h2
      rw [zero_mul, zero_add] at h2
      have hne : ι (D (D (xF ⟨2, by omega⟩))) ≠ 0 := fun h0 =>
        hDDx2 (ι.injective (h0.trans (map_zero ι).symm))
      exact Subtype.ext ((mul_eq_zero.mp h2).resolve_right hne)
    intro b
    fin_cases b <;> [exact hc0_eq; exact hc1_eq]
  have h_orth : ∀ b : Fin 2, (∑ j : Fin r, (u b j).1 * a_Ω' j) = 0 := fun b => by
    fin_cases b
    · rw [← h_eq_c1, Fin.sum_univ_succ]
      have h0 : a_Ω 0 * ι (D (xF 0)) = 0 := by rw [hxF0, hD_one, map_zero, mul_zero]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [u, a_Ω']; rw [mul_comm]
    · rw [← h_eq_c2, Fin.sum_univ_succ]
      have h0 : a_Ω 0 * ι (D (D (xF 0))) = 0 := by rw [hxF0, hD_one, hD_zero, map_zero, mul_zero]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [u, a_Ω']; rw [mul_comm]
  let u_lift : Fin 2 → ULift.{u} (Fin r) → K_ι := fun b j => u b j.down
  let a_lift : ULift.{u} (Fin r) → Ω := fun j => a_Ω' j.down
  have hu_lift : LinearIndependent (↥K_ι) u_lift := by
    rw [Fintype.linearIndependent_iff] at hu ⊢
    intro c hc
    exact hu c (funext fun j => by simpa [u_lift] using congrFun hc (ULift.up j))
  have h_orth_lift : ∀ b : Fin 2, (∑ j : ULift.{u} (Fin r), (u_lift b j).1 * a_lift j) = 0 :=
    fun b => by
      rw [Fintype.sum_equiv (Equiv.ulift : ULift.{u} (Fin r) ≃ Fin r)
        (fun j => (u_lift b j).1 * a_lift j) (fun k => (u b k).1 * a_Ω' k) (fun _ => rfl),
        h_orth b]
  obtain ⟨S_lift, hS_lift_card, hS_lift_mem⟩ :=
    exists_elim_subset K_ι 2 u_lift a_lift hu_lift h_orth_lift
  let S : Finset (Fin r) := S_lift.image ULift.down
  have hS_card : S.card = 2 := by
    rw [Finset.card_image_of_injective _ ULift.down_injective, hS_lift_card]
  have himg_eq : (a_lift '' ↑(Finset.univ \ S_lift) : Set Ω) =
      a_Ω' '' ↑(Finset.univ \ S : Finset (Fin r)) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ,
      true_and, S, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.down, fun ⟨x', hx', heq⟩ => hx (ULift.down_injective heq ▸ hx'), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨ULift.up j, fun hmem => hj ⟨ULift.up j, hmem, rfl⟩, rfl⟩
  let t := ι (xF ⟨1, by omega⟩)
  let S_all : Finset Ω := insert t ((Finset.univ \ S).image a_Ω')
  have hS_all_card : S_all.card ≤ r - 1 := by
    have hdiff : (Finset.univ \ S : Finset (Fin r)).card = r - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hS_card]
    calc
      S_all.card ≤ ((Finset.univ \ S).image a_Ω').card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ \ S).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = (r - 2) + 1 := by rw [hdiff]
      _ = r - 1 := by omega
  have ha_alg : ∀ j : Fin ((r - 1) + 1),
      IsAlgebraic (IntermediateField.adjoin k₀ (S_all : Set Ω))
        (a_Ω' (Fin.cast (by omega) j)) := fun j => by
    have h1 := isAlgebraic_adjoin_of_isAlgebraic K_ι {t} (a_Ω' '' ↑(Finset.univ \ S : Finset (Fin r)))
      (isAlgebraic_range_of_curve_embedding hK₁_alg ι) (a_Ω' (Fin.cast (by omega) j))
      (himg_eq ▸ hS_lift_mem (ULift.up (Fin.cast (by omega) j)))
    have hset : ({t} ∪ a_Ω' '' ↑(Finset.univ \ S : Finset (Fin r)) : Set Ω) = (S_all : Set Ω) := by
      simp [S_all, Set.singleton_union]
    rw [hset] at h1
    exact h1
  have ha'_indep : AlgebraicIndependent k₀ (fun j : Fin ((r - 1) + 1) =>
      a_Ω' (Fin.cast (by omega) j)) :=
    ha_indep.comp (fun j : Fin ((r - 1) + 1) => (Fin.cast (by omega) j).succ)
      fun a b hab => Fin.ext (Nat.succ.inj (congrArg Fin.val hab))
  exact not_forall_isAlgebraic_of_algebraicIndependent _ ha'_indep S_all hS_all_card ha_alg

private lemma algHom_dual_snd_mul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f : A →ₐ[R] DualNumber A) (hf : ∀ z, (f z).fst = z) (u v : A) :
    (f (u * v)).snd = u * (f v).snd + (f u).snd * v := by
  rw [map_mul, DualNumber.snd_mul, hf u, hf v]

private lemma intermediateField_isAlgebraic_adjoin_elem {k₀ Ω : Type u} [Field k₀] [Field Ω]
    [Algebra k₀ Ω] (K₁₂ : IntermediateField k₀ Ω) {t₁ : Ω} (ht1_mem : t₁ ∈ K₁₂)
    (hK₁₂_alg_L1 : ∀ z ∈ K₁₂, IsAlgebraic (IntermediateField.adjoin k₀ {t₁}) z) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k₀ {(⟨t₁, ht1_mem⟩ : K₁₂)}) K₁₂ := by
  refine ⟨fun z => ?_⟩
  let L₁ := IntermediateField.adjoin k₀ {t₁}
  let L_big := IntermediateField.adjoin k₀ {(⟨t₁, ht1_mem⟩ : K₁₂)}
  have h_map : ∀ w ∈ L₁, ∃ w' : L_big, (w' : K₁₂).1 = w := fun w hw => by
    induction hw using IntermediateField.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy; rw [hy]
      exact ⟨⟨⟨t₁, ht1_mem⟩, IntermediateField.mem_adjoin_simple_self k₀ _⟩, rfl⟩
    | algebraMap c =>
      exact ⟨⟨algebraMap k₀ K₁₂ c, L_big.algebraMap_mem c⟩, rfl⟩
    | add u₁ u₂ _ _ hu₁ hu₂ =>
      obtain ⟨u₁', hu₁'⟩ := hu₁; obtain ⟨u₂', hu₂'⟩ := hu₂
      exact ⟨u₁' + u₂', by simp [hu₁', hu₂']⟩
    | mul u₁ u₂ _ _ hu₁ hu₂ =>
      obtain ⟨u₁', hu₁'⟩ := hu₁; obtain ⟨u₂', hu₂'⟩ := hu₂
      exact ⟨u₁' * u₂', by simp [hu₁', hu₂']⟩
    | inv u₁ _ hu₁ =>
      obtain ⟨u₁', hu₁'⟩ := hu₁
      exact ⟨u₁'⁻¹, by simp [hu₁']⟩
  have hmem_K : ∀ w : L₁, w.1 ∈ K₁₂ := fun w => by
    obtain ⟨w', hw'⟩ := h_map w.1 w.2
    rw [← hw']
    exact w'.1.2
  have hmem_L : ∀ w : L₁, (⟨w.1, hmem_K w⟩ : K₁₂) ∈ L_big := fun w => by
    obtain ⟨w', hw'⟩ := h_map w.1 w.2
    exact (Subtype.ext hw'.symm : (⟨w.1, hmem_K w⟩ : K₁₂) = w'.1) ▸ w'.2
  let φ_L : L₁ →+* L_big :=
    { toFun := fun w => ⟨⟨w.1, hmem_K w⟩, hmem_L w⟩
      map_one' := Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl)
      map_zero' := Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
  have hφ_inj : Function.Injective φ_L := fun a b hab =>
    Subtype.ext (congrArg (fun u : L_big => (u : K₁₂).1) hab)
  obtain ⟨P, hP_ne, hPz⟩ := hK₁₂_alg_L1 z.1 z.2
  refine ⟨P.map φ_L, ?_, ?_⟩
  · intro h0
    apply hP_ne
    rw [Polynomial.ext_iff]
    intro i
    rw [Polynomial.coeff_zero]
    refine hφ_inj ?_
    have hc0 := congrArg (fun f : Polynomial L_big => f.coeff i) h0
    simpa [Polynomial.coeff_map] using hc0
  · have hcomp : ((IsScalarTower.toAlgHom k₀ K₁₂ Ω).toRingHom.comp (algebraMap L_big K₁₂)).comp
        φ_L = algebraMap L₁ Ω := RingHom.ext fun _ => rfl
    apply (IsScalarTower.toAlgHom k₀ K₁₂ Ω).injective
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    change Polynomial.eval₂
      (((IsScalarTower.toAlgHom k₀ K₁₂ Ω).toRingHom.comp (algebraMap L_big K₁₂)).comp φ_L)
      z.1 P = 0
    rw [hcomp]
    exact hPz

/-- Uniqueness helper for extending a `k₀`-derivation on `F₀` along an embedding `F₀ →ₐ[k₀] K₁₂`. -/
private lemma derivation_comp_algHom_eq {k₀ F₀ K₁₂ : Type u}
    [Field k₀] [Field F₀] [Field K₁₂] [CharZero k₀] [Algebra k₀ F₀] [Algebra k₀ K₁₂]
    (x₁ : F₀) (hx₁_trans : Transcendental k₀ x₁)
    (hF₀_alg : Algebra.IsAlgebraic (IntermediateField.adjoin k₀ {x₁}) F₀)
    (D : F₀ → F₀)
    (hD_add : ∀ u v, D (u + v) = D u + D v)
    (hD_mul : ∀ u v, D (u * v) = u * D v + D u * v)
    (hD_alg : ∀ c : k₀, D (algebraMap k₀ F₀ c) = 0)
    (hD_one : D 1 = 0)
    (ι : F₀ →ₐ[k₀] K₁₂) (lift_big : K₁₂ →ₐ[k₀] DualNumber K₁₂)
    (hbig_fst : ∀ z, (lift_big z).fst = z)
    (c : K₁₂) (ht : (lift_big (ι x₁)).snd = c * ι (D x₁)) :
    ∀ w : F₀, (lift_big (ι w)).snd = c * ι (D w) := by
  have hD_zero : D 0 = 0 := by
    apply add_left_cancel (a := D 0)
    rw [← hD_add, add_zero, add_zero]
  let f_map : F₀ →ₐ[k₀] DualNumber K₁₂ :=
    { toFun := fun z => TrivSqZeroExt.inl (ι z) + TrivSqZeroExt.inr (c * ι (D z))
      map_one' := by
        ext
        · change ι 1 + 0 = 1
          rw [add_zero, map_one]
        · change 0 + c * ι (D 1) = 0
          rw [zero_add, hD_one, map_zero, mul_zero]
      map_mul' := fun u v => by
        ext
        · change ι (u * v) + 0 = (ι u + 0) * (ι v + 0)
          rw [add_zero, add_zero, add_zero, map_mul]
        · rw [DualNumber.snd_mul]
          change 0 + c * ι (D (u * v)) =
            (ι u + 0) * (0 + c * ι (D v)) + (0 + c * ι (D u)) * (ι v + 0)
          rw [zero_add, zero_add, zero_add, add_zero, add_zero, hD_mul, map_add, map_mul, map_mul,
            mul_add]
          ring
      map_zero' := by
        ext
        · change ι 0 + 0 = 0
          rw [add_zero, map_zero]
        · change 0 + c * ι (D 0) = 0
          rw [zero_add, hD_zero, map_zero, mul_zero]
      map_add' := fun u v => by
        ext
        · change ι (u + v) + 0 = (ι u + 0) + (ι v + 0)
          rw [add_zero, add_zero, add_zero, map_add]
        · change 0 + c * ι (D (u + v)) = (0 + c * ι (D u)) + (0 + c * ι (D v))
          rw [zero_add, zero_add, zero_add, hD_add, map_add, mul_add]
      commutes' := fun a => by
        rw [TrivSqZeroExt.algebraMap_eq_inl']
        ext
        · change ι (algebraMap k₀ F₀ a) + 0 = algebraMap k₀ K₁₂ a
          rw [add_zero, ι.commutes]
        · change 0 + c * ι (D (algebraMap k₀ F₀ a)) = 0
          rw [zero_add, hD_alg, map_zero, mul_zero] }
  have huniq := derivation_lift_unique x₁ hx₁_trans hF₀_alg ι
    (lift_big.comp ι) f_map (fun z => hbig_fst (ι z))
    (fun z => by change ι z + 0 = ι z; rw [add_zero]) (by
      ext
      · change (lift_big (ι x₁)).fst = ι x₁ + 0
        rw [add_zero, hbig_fst]
      · change (lift_big (ι x₁)).snd = 0 + c * ι (D x₁)
        rw [zero_add, ht])
  intro w
  have hcongr := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun huniq w)
  change (lift_big (ι w)).snd = 0 + c * ι (D w) at hcongr
  rwa [zero_add] at hcongr

/-- Algebraic-ratio case in `no_bitangent_pair`: if `t₂` is algebraic over `k₀(t₁)` and
the Jacobian drops rank, the two maximal ideals must coincide. -/
private lemma no_bitangent_alg_case {k₀ Ω : Type u} [Field k₀] [Field Ω] [CharZero k₀]
    [Algebra k₀ Ω] {r : ℕ} (hr : 2 ≤ r) {C₀ : SmoothCurve k₀} {L₀ : C₀.toScheme.Modules}
    [IsInvertibleModule C₀.toScheme L₀] {b : Fin (r + 1) → Γ(L₀, ⊤)}
    (hb_gen : GeneratesStalks b)
    (hb_closed : IsClosedImmersion (toProjectiveSpaceOver b hb_gen C₀.str))
    (hU₀ : IsAffineOpen (nvOpen L₀ (b 0))) {F₀ : Type u} [Field F₀]
    [Algebra k₀ Γ(C₀.toScheme, nvOpen L₀ (b 0))]
    [Algebra Γ(C₀.toScheme, nvOpen L₀ (b 0)) F₀]
    [Algebra k₀ F₀]
    (halg_A0 : ∀ c : k₀, algebraMap k₀ Γ(C₀.toScheme, nvOpen L₀ (b 0)) c =
      (C₀.str.appLE ⊤ (nvOpen L₀ (b 0)) le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c))
    (xF : Fin (r + 1) → F₀)
    (hxF_def : ∀ a, xF a = algebraMap Γ(C₀.toScheme, nvOpen L₀ (b 0)) F₀
      (div (b 0) le_rfl (resT (nvOpen L₀ (b 0)) (b a))))
    (hx1_trans : Transcendental k₀ (xF ⟨1, by omega⟩))
    (hK₁_alg : Algebra.IsAlgebraic (IntermediateField.adjoin k₀ {xF ⟨1, by omega⟩}) F₀)
    (D : F₀ → F₀)
    (hD_add : ∀ u v, D (u + v) = D u + D v)
    (hD_mul : ∀ u v, D (u * v) = u * D v + D u * v)
    (hD_alg : ∀ c : k₀, D (algebraMap k₀ F₀ c) = 0)
    (hD_one : D 1 = 0)
    (hDx1 : D (xF ⟨1, by omega⟩) = 1)
    (hDDx2 : D (D (xF ⟨2, by omega⟩)) ≠ 0)
    (m₁ m₂ : Ideal (Ω ⊗[k₀] Γ(C₀.toScheme, nvOpen L₀ (b 0)))) (hm_ne : m₁ ≠ m₂)
    (q₁ q₂ : (Ω ⊗[k₀] Γ(C₀.toScheme, nvOpen L₀ (b 0))) →ₐ[Ω] Ω)
    (hq1_ker : RingHom.ker q₁.toRingHom = m₁)
    (hq2_ker : RingHom.ker q₂.toRingHom = m₂)
    (ι₁ ι₂ : F₀ →ₐ[k₀] Ω)
    (hι1_eq : ∀ a : Γ(C₀.toScheme, nvOpen L₀ (b 0)),
      ι₁ (algebraMap _ F₀ a) = q₁ (1 ⊗ₜ[k₀] a))
    (hι2_eq : ∀ a : Γ(C₀.toScheme, nvOpen L₀ (b 0)),
      ι₂ (algebraMap _ F₀ a) = q₂ (1 ⊗ₜ[k₀] a))
    (K₁₂ : IntermediateField k₀ Ω) (ι₁_K₁₂ ι₂_K₁₂ : F₀ →ₐ[k₀] K₁₂)
    (hι1_K : ∀ w, (ι₁_K₁₂ w).1 = ι₁ w)
    (hι2_K : ∀ w, (ι₂_K₁₂ w).1 = ι₂ w)
    (ht1_K12_trans : Transcendental k₀ (ι₁_K₁₂ (xF ⟨1, by omega⟩)))
    (hK12_alg_t1 : Algebra.IsAlgebraic
      (IntermediateField.adjoin k₀ {ι₁_K₁₂ (xF ⟨1, by omega⟩)}) K₁₂)
    (h_all_v1 : ∀ a : Fin (r + 1),
      ι₁_K₁₂ (xF a) - ι₂_K₁₂ (xF a) =
        (ι₁_K₁₂ (xF ⟨1, by omega⟩) - ι₂_K₁₂ (xF ⟨1, by omega⟩)) * ι₁_K₁₂ (D (xF a)))
    (h_all_v3 : ∀ a : Fin (r + 1), ι₂_K₁₂ (D (xF a)) = ι₁_K₁₂ (D (xF a))) :
    False := by
  let U₀ := nvOpen L₀ (b 0)
  let A₀ := Γ(C₀.toScheme, U₀)
  let B := Ω ⊗[k₀] A₀
  obtain ⟨lift_big, hbig_fst, hbig_t1⟩ :=
    exists_derivation_of_trdeg_one (ι₁_K₁₂ (xF ⟨1, by omega⟩)) ht1_K12_trans hK12_alg_t1
  let D_big : K₁₂ → K₁₂ := fun z => (lift_big z).snd
  have hDbig_mul : ∀ u v, D_big (u * v) = u * D_big v + D_big u * v := fun u v =>
    algHom_dual_snd_mul lift_big hbig_fst u v
  have hDbig_ι1 : ∀ w : F₀, D_big (ι₁_K₁₂ w) = ι₁_K₁₂ (D w) := fun w => by
    have h := derivation_comp_algHom_eq (xF ⟨1, by omega⟩) hx1_trans hK₁_alg D hD_add
      hD_mul hD_alg hD_one ι₁_K₁₂ lift_big hbig_fst 1 (by
        change (lift_big (ι₁_K₁₂ (xF ⟨1, by omega⟩))).snd = 1 * ι₁_K₁₂ (D (xF ⟨1, by omega⟩))
        rw [hbig_t1, hDx1, map_one, one_mul]) w
    rwa [one_mul] at h
  let c₂ : K₁₂ := D_big (ι₂_K₁₂ (xF ⟨1, by omega⟩))
  have hDbig_ι2 : ∀ w : F₀, D_big (ι₂_K₁₂ w) = c₂ * ι₂_K₁₂ (D w) :=
    derivation_comp_algHom_eq (xF ⟨1, by omega⟩) hx1_trans hK₁_alg D hD_add
      hD_mul hD_alg hD_one ι₂_K₁₂ lift_big hbig_fst c₂ (by
        change c₂ = c₂ * ι₂_K₁₂ (D (xF ⟨1, by omega⟩))
        rw [hDx1, map_one, mul_one])
  have h2 := h_all_v1 ⟨2, by omega⟩
  have hD2 := congrArg D_big h2
  have hD_sub : ∀ u v : K₁₂, D_big (u - v) = D_big u - D_big v := fun u v => by
    dsimp [D_big]; rw [map_sub]; rfl
  simp only [hD_sub, hDbig_mul, hDbig_ι1, hDbig_ι2, hDx1, map_one, mul_one,
    h_all_v3 ⟨2, by omega⟩] at hD2
  have hkill : (ι₁_K₁₂ (xF ⟨1, by omega⟩) - ι₂_K₁₂ (xF ⟨1, by omega⟩)) *
      ι₁_K₁₂ (D (D (xF ⟨2, by omega⟩))) = 0 := by
    linear_combination -hD2
  have hDD_ne : ι₁_K₁₂ (D (D (xF ⟨2, by omega⟩))) ≠ 0 := fun h0 =>
    hDDx2 (ι₁_K₁₂.injective (h0.trans (map_zero _).symm))
  have ht_eq : ι₁_K₁₂ (xF ⟨1, by omega⟩) = ι₂_K₁₂ (xF ⟨1, by omega⟩) :=
    eq_of_sub_eq_zero ((mul_eq_zero.mp hkill).resolve_right hDD_ne)
  have h_all_eq : ∀ a : Fin (r + 1), ι₁ (xF a) = ι₂ (xF a) := fun a => by
    have ha := h_all_v1 a
    rw [ht_eq, sub_self, zero_mul, sub_eq_zero] at ha
    rw [← hι1_K, ← hι2_K]
    exact congrArg Subtype.val ha
  let φ₁ : A₀ →+* Ω :=
    q₁.toRingHom.comp (Algebra.TensorProduct.includeRight (R := k₀) (A := Ω) (B := A₀)).toRingHom
  let φ₂ : A₀ →+* Ω :=
    q₂.toRingHom.comp (Algebra.TensorProduct.includeRight (R := k₀) (A := Ω) (B := A₀)).toRingHom
  have hf_base : ∀ c : k₀,
      φ₁ ((C₀.str.appLE ⊤ U₀ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c)) =
      φ₂ ((C₀.str.appLE ⊤ U₀ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c)) := fun c => by
    rw [← halg_A0 c]
    have h12 : (1 : Ω) ⊗ₜ[k₀] algebraMap k₀ A₀ c =
        algebraMap Ω B (algebraMap k₀ Ω c) := by
      rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
        ← Algebra.algebraMap_eq_smul_one]
      rfl
    change q₁ ((1 : Ω) ⊗ₜ[k₀] algebraMap k₀ A₀ c) = q₂ ((1 : Ω) ⊗ₜ[k₀] algebraMap k₀ A₀ c)
    rw [h12, q₁.commutes, q₂.commutes]
  have hφ_eq : φ₁ = φ₂ := spec_eq_of_eq_on_ratios hb_gen hb_closed hU₀ hf_base fun a => by
    have ha := h_all_eq a
    rw [hxF_def a, hι1_eq, hι2_eq] at ha
    exact ha
  have hq_eq : q₁ = q₂ := by
    apply AlgHom.ext
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul ω a =>
      rw [show ω ⊗ₜ[k₀] a = ω • ((1 : Ω) ⊗ₜ[k₀] a) by simp [TensorProduct.smul_tmul'],
        map_smul, map_smul]
      change ω • φ₁ a = ω • φ₂ a
      rw [hφ_eq]
    | add u₁ u₂ hu₁ hu₂ => simp [map_add, hu₁, hu₂]
  exact hm_ne (hq1_ker.symm.trans (by rw [hq_eq, hq2_ker]))

/-- Transcendental-pair case in `no_bitangent_pair`: algebraic independence of
`ι₁ (x₁)` and `ι₂ (x₁)` forces linear independence of the derivative vectors `v₂, v₃`. -/
private lemma linearIndependent_deriv_pair {k₀ F₀ Ω : Type u} [Field k₀] [IsAlgClosed k₀]
    [Field F₀] [Field Ω] [Algebra k₀ F₀] [Algebra k₀ Ω] {r : ℕ} (hr : 2 ≤ r)
    (xF : Fin (r + 1) → F₀)
    (hK₁_alg : Algebra.IsAlgebraic (IntermediateField.adjoin k₀ {xF ⟨1, by omega⟩}) F₀)
    (D : F₀ → F₀) (hD_alg : ∀ c : k₀, D (algebraMap k₀ F₀ c) = 0)
    (hDDx2 : D (D (xF ⟨2, by omega⟩)) ≠ 0)
    (ι₁ ι₂ : F₀ →ₐ[k₀] Ω)
    (ht12_indep : AlgebraicIndependent k₀ ![ι₁ (xF ⟨1, by omega⟩), ι₂ (xF ⟨1, by omega⟩)])
    (K₁₂ : IntermediateField k₀ Ω) [NeZero r] (v₂ v₃ : Fin r → K₁₂)
    (hv2_0 : v₂ 0 = 1) (hv3_0 : v₃ 0 = 1)
    (hv2_2 : (v₂ ⟨1, by omega⟩).1 = ι₁ (D (xF ⟨2, by omega⟩)))
    (hv3_2 : (v₃ ⟨1, by omega⟩).1 = ι₂ (D (xF ⟨2, by omega⟩))) :
    LinearIndependent (↥K₁₂) ![v₂, v₃] := by
  let t₁ := ι₁ (xF ⟨1, by omega⟩)
  let t₂ := ι₂ (xF ⟨1, by omega⟩)
  by_contra hnot23
  rw [Fintype.linearIndependent_iff] at hnot23
  push Not at hnot23
  obtain ⟨c, hc_sum, j_ne, hj_ne⟩ := hnot23
  have hc01 : c 0 + c 1 = 0 := by
    have := congrFun hc_sum 0
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
      hv2_0, hv3_0, mul_one] at this
    exact this
  have hc1 : c 1 = -c 0 := eq_neg_of_add_eq_zero_right hc01
  have hc0_ne : c 0 ≠ 0 := by
    intro h0
    rw [h0, neg_zero] at hc1
    fin_cases j_ne <;> exact hj_ne (by simp [h0, hc1])
  have hv3_eq : v₃ = v₂ := by
    ext j
    have hcj := congrFun hc_sum j
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, hc1,
      neg_mul] at hcj
    have heq : c 0 * (v₂ j - v₃ j) = 0 := by linear_combination hcj
    exact congrArg Subtype.val (eq_of_sub_eq_zero ((mul_eq_zero.mp heq).resolve_left hc0_ne)).symm
  let α : Ω := ι₁ (D (xF ⟨2, by omega⟩))
  have hα_eq : α = ι₂ (D (xF ⟨2, by omega⟩)) := by dsimp [α]; rw [← hv2_2, ← hv3_2, hv3_eq]
  have hα_trans : Transcendental k₀ α := by
    intro halg
    have halg_F : IsAlgebraic k₀ (D (xF ⟨2, by omega⟩)) :=
      (isAlgebraic_algHom_iff ι₁ ι₁.injective).mp halg
    let K_α := IntermediateField.adjoin k₀ {D (xF ⟨2, by omega⟩)}
    have _ : FiniteDimensional k₀ K_α :=
      IntermediateField.adjoin.finiteDimensional halg_F.isIntegral
    have _ : Algebra.IsIntegral k₀ K_α := Algebra.IsIntegral.of_finite k₀ K_α
    obtain ⟨c₀, hc₀⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k₀) (K := K_α)).2
      ⟨D (xF ⟨2, by omega⟩), IntermediateField.mem_adjoin_simple_self k₀ _⟩
    have hceq : algebraMap k₀ F₀ c₀ = D (xF ⟨2, by omega⟩) := congrArg Subtype.val hc₀
    exact hDDx2 (by rw [← hceq, hD_alg])
  have ht1_alg_α : IsAlgebraic (IntermediateField.adjoin k₀ {α}) t₁ := by
    by_contra ht1_not
    have h_pair := algebraicIndependent_pair_of_not_isAlgebraic hα_trans ht1_not
    refine not_forall_isAlgebraic_of_algebraicIndependent ![α, t₁] h_pair {t₁} (by simp)
      fun j => ?_
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · rw [Finset.coe_singleton]
      exact isAlgebraic_range_of_curve_embedding hK₁_alg ι₁ α
        (ι₁.mem_fieldRange.mpr ⟨_, rfl⟩)
    · have ht1_mem' : t₁ ∈ IntermediateField.adjoin k₀ (({t₁} : Finset Ω) : Set Ω) :=
        IntermediateField.subset_adjoin k₀ _ (by simp)
      exact show IsAlgebraic (IntermediateField.adjoin k₀ (({t₁} : Finset Ω) : Set Ω))
          (algebraMap (IntermediateField.adjoin k₀ (({t₁} : Finset Ω) : Set Ω)) Ω ⟨t₁, ht1_mem'⟩)
        from isAlgebraic_algebraMap _
  have ht2_alg_α : IsAlgebraic (IntermediateField.adjoin k₀ {α}) t₂ := by
    by_contra ht2_not
    have h_pair := algebraicIndependent_pair_of_not_isAlgebraic hα_trans ht2_not
    refine not_forall_isAlgebraic_of_algebraicIndependent ![α, t₂] h_pair {t₂} (by simp)
      fun j => ?_
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · rw [Finset.coe_singleton, hα_eq]
      exact isAlgebraic_range_of_curve_embedding hK₁_alg ι₂ (ι₂ (D (xF ⟨2, by omega⟩)))
        (ι₂.mem_fieldRange.mpr ⟨_, rfl⟩)
    · have ht2_mem' : t₂ ∈ IntermediateField.adjoin k₀ (({t₂} : Finset Ω) : Set Ω) :=
        IntermediateField.subset_adjoin k₀ _ (by simp)
      exact show IsAlgebraic (IntermediateField.adjoin k₀ (({t₂} : Finset Ω) : Set Ω))
          (algebraMap (IntermediateField.adjoin k₀ (({t₂} : Finset Ω) : Set Ω)) Ω ⟨t₂, ht2_mem'⟩)
        from isAlgebraic_algebraMap _
  refine not_forall_isAlgebraic_of_algebraicIndependent ![t₁, t₂] ht12_indep {α} (by simp)
    fun j => ?_
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · rw [Finset.coe_singleton]; exact ht1_alg_α
  · rw [Finset.coe_singleton]; exact ht2_alg_α

/-- Every element of `k₀(ι₁(F₀), ι₂(F₀))` is algebraic over `k₀(ι₁ x₁, ι₂ x₁)` when `F₀` is
algebraic over `k₀(x₁)`. -/
private lemma adjoin_union_range_isAlgebraic_adjoin_pair {k₀ F₀ Ω : Type u} [Field k₀]
    [Field F₀] [Field Ω] [Algebra k₀ F₀] [Algebra k₀ Ω]
    (x₁ : F₀) (hK₁_alg : Algebra.IsAlgebraic (IntermediateField.adjoin k₀ {x₁}) F₀)
    (ι₁ ι₂ : F₀ →ₐ[k₀] Ω) :
    let t₁ := ι₁ x₁
    let t₂ := ι₂ x₁
    let K₁₂ := IntermediateField.adjoin k₀
      ((ι₁.fieldRange : Set Ω) ∪ (ι₂.fieldRange : Set Ω))
    ∀ u ∈ K₁₂, IsAlgebraic (IntermediateField.adjoin k₀ ({t₁, t₂} : Set Ω)) u := by
  intro t₁ t₂ K₁₂ u hu
  let L₁₂_s := IntermediateField.adjoin k₀ ({t₁, t₂} : Set Ω)
  have ht1_le : IntermediateField.adjoin k₀ {t₁} ≤ L₁₂_s :=
    IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin k₀ _ (by simp)))
  have ht2_le : IntermediateField.adjoin k₀ {t₂} ≤ L₁₂_s :=
    IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin k₀ _ (by simp)))
  let _ : Algebra (IntermediateField.adjoin k₀ {t₁}) L₁₂_s :=
    (IntermediateField.inclusion ht1_le).toRingHom.toAlgebra
  have _ : IsScalarTower (IntermediateField.adjoin k₀ {t₁}) L₁₂_s Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra (IntermediateField.adjoin k₀ {t₂}) L₁₂_s :=
    (IntermediateField.inclusion ht2_le).toRingHom.toAlgebra
  have _ : IsScalarTower (IntermediateField.adjoin k₀ {t₂}) L₁₂_s Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hu_int : IsIntegral L₁₂_s u := by
    induction hu using IntermediateField.adjoin_induction with
    | mem y hy =>
      rcases hy with hy1 | hy2
      · exact (isAlgebraic_range_of_curve_embedding hK₁_alg ι₁ y hy1).isIntegral.tower_top
      · exact (isAlgebraic_range_of_curve_embedding hK₁_alg ι₂ y hy2).isIntegral.tower_top
    | algebraMap c =>
      change IsIntegral L₁₂_s (algebraMap L₁₂_s Ω (algebraMap k₀ L₁₂_s c))
      exact isIntegral_algebraMap
    | add u₁ u₂ _ _ hu₁ hu₂ => exact hu₁.add hu₂
    | mul u₁ u₂ _ _ hu₁ hu₂ => exact hu₁.mul hu₂
    | inv u₁ _ hu₁ => exact hu₁.inv
  exact hu_int.isAlgebraic

private lemma no_bitangent_three_linIndep {k₀ Ω : Type u} [Field k₀] [Field Ω] [Algebra k₀ Ω]
    {r : ℕ} (hr3 : 3 ≤ r) (K₁₂ : IntermediateField k₀ Ω) (t₁ t₂ : Ω)
    (a_Ω' : Fin r → Ω)
    (ha'_indep : AlgebraicIndependent k₀ (fun j : Fin ((r - 1) + 1) =>
      a_Ω' (Fin.cast (by omega) j)))
    (v₁ v₂ v₃ : Fin r → K₁₂) (hv123 : LinearIndependent (↥K₁₂) ![v₁, v₂, v₃])
    (hI : (∑ j : Fin r, (v₁ j).1 * a_Ω' j) = 0)
    (hII : (∑ j : Fin r, (v₂ j).1 * a_Ω' j) = 0)
    (hIII : (∑ j : Fin r, (v₃ j).1 * a_Ω' j) = 0)
    (hK₁₂_alg_t12 : ∀ u ∈ K₁₂, IsAlgebraic (IntermediateField.adjoin k₀ ({t₁, t₂} : Set Ω)) u) :
    False := by
  classical
  let w : Fin 3 → Fin r → K₁₂ := ![v₁, v₂, v₃]
  let w_lift : Fin 3 → ULift.{u} (Fin r) → K₁₂ := fun b j => w b j.down
  let a_lift : ULift.{u} (Fin r) → Ω := fun j => a_Ω' j.down
  have hw_lift : LinearIndependent (↥K₁₂) w_lift := by
    rw [Fintype.linearIndependent_iff] at hv123 ⊢
    intro c hc
    exact hv123 c (funext fun j => by simpa [w_lift, w] using congrFun hc (ULift.up j))
  have h_orth_lift : ∀ b : Fin 3, (∑ j : ULift.{u} (Fin r), (w_lift b j).1 * a_lift j) = 0 :=
    fun b => by
      rw [Fintype.sum_equiv (Equiv.ulift : ULift.{u} (Fin r) ≃ Fin r)
        (fun j => (w_lift b j).1 * a_lift j) (fun k => (w b k).1 * a_Ω' k) (fun _ => rfl)]
      fin_cases b <;> [exact hI; exact hII; exact hIII]
  obtain ⟨S_lift, hS_lift_card, hS_lift_mem⟩ :=
    exists_elim_subset K₁₂ 3 w_lift a_lift hw_lift h_orth_lift
  let S : Finset (Fin r) := S_lift.image ULift.down
  have hS_card : S.card = 3 := by
    rw [Finset.card_image_of_injective _ ULift.down_injective, hS_lift_card]
  have himg_eq : (a_lift '' ↑(Finset.univ \ S_lift) : Set Ω) =
      a_Ω' '' ↑(Finset.univ \ S : Finset (Fin r)) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ,
      true_and, S, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.down, fun ⟨x', hx', heq⟩ => hx (ULift.down_injective heq ▸ hx'), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨ULift.up j, fun hmem => hj ⟨ULift.up j, hmem, rfl⟩, rfl⟩
  let S_all : Finset Ω := insert t₁ (insert t₂ ((Finset.univ \ S).image a_Ω'))
  have hS_all_card : S_all.card ≤ r - 1 := by
    have hdiff : (Finset.univ \ S : Finset (Fin r)).card = r - 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hS_card]
    calc
      S_all.card ≤ (insert t₂ ((Finset.univ \ S).image a_Ω')).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ ((Finset.univ \ S).image a_Ω').card + 1 + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ (Finset.univ \ S).card + 1 + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le 1) 1
      _ = (r - 3) + 1 + 1 := by rw [hdiff]
      _ = r - 1 := by omega
  have ha_alg : ∀ j : Fin ((r - 1) + 1),
      IsAlgebraic (IntermediateField.adjoin k₀ (S_all : Set Ω))
        (a_Ω' (Fin.cast (by omega) j)) := fun j => by
    have h1 := isAlgebraic_adjoin_of_isAlgebraic K₁₂ {t₁, t₂}
      (a_Ω' '' ↑(Finset.univ \ S : Finset (Fin r)))
      hK₁₂_alg_t12 (a_Ω' (Fin.cast (by omega) j))
      (himg_eq ▸ hS_lift_mem (ULift.up (Fin.cast (by omega) j)))
    have hset : ({t₁, t₂} ∪ a_Ω' '' ↑(Finset.univ \ S : Finset (Fin r)) : Set Ω) =
        (S_all : Set Ω) := by
      ext y; simp [S_all, or_assoc]
    rw [hset] at h1
    exact h1
  exact not_forall_isAlgebraic_of_algebraicIndependent _ ha'_indep S_all hS_all_card ha_alg

private lemma no_bitangent_descent {k₀ K₁₂ F₀ : Type u}
    [Field k₀] [Field K₁₂] [Field F₀] [DecidableEq F₀] [Algebra k₀ F₀] [Algebra k₀ K₁₂]
    {r : ℕ} (xF : Fin (r + 1) → F₀) (hxF_indep : LinearIndependent k₀ xF)
    (D : F₀ → F₀) (hD_zero : D 0 = 0) (hD_one : D 1 = 0)
    (hD_ker : ∀ w : F₀, D w = 0 → w ∈ Set.range (algebraMap k₀ F₀))
    (ι₁_K₁₂ ι₂_K₁₂ : F₀ →ₐ[k₀] K₁₂)
    (D₂ : K₁₂ → K₁₂) (hD2_zero : D₂ 0 = 0)
    (hD2_add : ∀ u v, D₂ (u + v) = D₂ u + D₂ v)
    (hD2_mul : ∀ u v, D₂ (u * v) = u * D₂ v + D₂ u * v)
    (hD2_ι1 : ∀ w : F₀, D₂ (ι₁_K₁₂ w) = 0)
    (hD2_ι2 : ∀ w : F₀, D₂ (ι₂_K₁₂ w) = ι₂_K₁₂ (D w)) :
    ∀ (n : ℕ) (m' : Fin (r + 1) → F₀),
      (∃ a, m' a ≠ 0) →
      (Finset.univ.filter fun a => m' a ≠ 0).card = n →
      (∑ a : Fin (r + 1), ι₂_K₁₂ (m' a) * ι₁_K₁₂ (xF a)) = 0 → False := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m' ⟨a₀, ha₀⟩ hcard hsum
    let m'' : Fin (r + 1) → F₀ := fun a => m' a / m' a₀
    have hm''_a0 : m'' a₀ = 1 := div_self ha₀
    have hsum'' : (∑ a : Fin (r + 1), ι₂_K₁₂ (m'' a) * ι₁_K₁₂ (xF a)) = 0 := by
      have hdiv : (∑ a : Fin (r + 1), ι₂_K₁₂ (m'' a) * ι₁_K₁₂ (xF a)) =
          (ι₂_K₁₂ (m' a₀))⁻¹ * (∑ a : Fin (r + 1), ι₂_K₁₂ (m' a) * ι₁_K₁₂ (xF a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp [m'']; rw [div_eq_mul_inv, map_mul, map_inv₀]; ring
      rw [hdiv, hsum, mul_zero]
    have hsum_D : (∑ a : Fin (r + 1), ι₂_K₁₂ (D (m'' a)) * ι₁_K₁₂ (xF a)) = 0 := by
      have h0 := congrArg D₂ hsum''
      rw [hD2_zero] at h0
      have h_lhs_s : ∀ s : Finset (Fin (r + 1)),
          D₂ (∑ a ∈ s, ι₂_K₁₂ (m'' a) * ι₁_K₁₂ (xF a)) =
            ∑ a ∈ s, ι₂_K₁₂ (D (m'' a)) * ι₁_K₁₂ (xF a) := fun s => by
        induction s using Finset.induction with
        | empty =>
          change D₂ 0 = 0
          exact hD2_zero
        | @insert i s hi ih_s =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, hD2_add, hD2_mul, hD2_ι1,
            hD2_ι2, mul_zero, zero_add, ih_s]
      have h_lhs := h_lhs_s Finset.univ
      rw [← h_lhs]
      exact h0
    by_cases hD_all0 : ∀ a : Fin (r + 1), D (m'' a) = 0
    · have hc : ∀ a, ∃ ca : k₀, algebraMap k₀ F₀ ca = m'' a := fun a =>
        hD_ker (m'' a) (hD_all0 a)
      choose ca hca using hc
      have hlin : (∑ a : Fin (r + 1), ca a • xF a) = 0 := by
        apply ι₁_K₁₂.injective
        rw [map_zero, map_sum]
        rw [← hsum'']
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Algebra.smul_def, map_mul]
        change ι₁_K₁₂ (algebraMap k₀ F₀ (ca a)) * ι₁_K₁₂ (xF a) = ι₂_K₁₂ (m'' a) * ι₁_K₁₂ (xF a)
        rw [← hca a, ι₁_K₁₂.commutes, ι₂_K₁₂.commutes]
      have hca0 : ca a₀ = 0 := (Fintype.linearIndependent_iff.mp hxF_indep) ca hlin a₀
      have h1 : (1 : F₀) = 0 := by
        rw [← hm''_a0, ← hca a₀, hca0, map_zero]
      exact one_ne_zero h1
    · push Not at hD_all0
      obtain ⟨a₁, ha₁⟩ := hD_all0
      let s_m := Finset.univ.filter fun a : Fin (r + 1) => m' a ≠ 0
      let s_D := Finset.univ.filter fun a : Fin (r + 1) => D (m'' a) ≠ 0
      have hsub : s_D ⊂ s_m := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun a ha => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at ha ⊢
          refine ⟨Finset.mem_univ _, fun h0 => ha.2 ?_⟩
          dsimp [m'']; rw [h0, zero_div, hD_zero]
        · have ha0_in : a₀ ∈ s_D := by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩
          rw [Finset.mem_filter] at ha0_in
          exact ha0_in.2 (by rw [hm''_a0, hD_one])
      have hlt : s_D.card < n := hcard ▸ Finset.card_lt_card hsub
      exact ih s_D.card hlt (fun a => D (m'' a)) ⟨a₁, ha₁⟩ rfl hsum_D

private lemma no_bitangent_rank2_span_case {k₀ Ω F₀ : Type u}
    [Field k₀] [Field Ω] [CharZero k₀] [Algebra k₀ Ω] [Field F₀] [Algebra k₀ F₀]
    {r : ℕ} (hr3 : 3 ≤ r)
    (xF : Fin (r + 1) → F₀) (hxF0 : xF 0 = 1) (hxF_indep : LinearIndependent k₀ xF)
    (hx1_trans : Transcendental k₀ (xF ⟨1, by omega⟩))
    (hK₁_alg : Algebra.IsAlgebraic (IntermediateField.adjoin k₀ {xF ⟨1, by omega⟩}) F₀)
    (D : F₀ → F₀)
    (hD_add : ∀ u v, D (u + v) = D u + D v)
    (hD_mul : ∀ u v, D (u * v) = u * D v + D u * v)
    (hD_alg : ∀ c : k₀, D (algebraMap k₀ F₀ c) = 0)
    (hD_zero : D 0 = 0) (hD_one : D 1 = 0)
    (hDx1 : D (xF ⟨1, by omega⟩) = 1)
    (hD_ker : ∀ w : F₀, D w = 0 → w ∈ Set.range (algebraMap k₀ F₀))
    (hDDx2 : D (D (xF ⟨2, by omega⟩)) ≠ 0)
    (ι₁ ι₂ : F₀ →ₐ[k₀] Ω) :
    let t₁ := ι₁ (xF ⟨1, by omega⟩)
    let t₂ := ι₂ (xF ⟨1, by omega⟩)
    let K₁ := ι₁.fieldRange
    let K₂ := ι₂.fieldRange
    let K₁₂ := IntermediateField.adjoin k₀ ((K₁ : Set Ω) ∪ (K₂ : Set Ω))
    ∀ (ι₁_K₁₂ ι₂_K₁₂ : F₀ →ₐ[k₀] K₁₂),
    (∀ w, (ι₁_K₁₂ w : Ω) = ι₁ w) →
    (∀ w, (ι₂_K₁₂ w : Ω) = ι₂ w) →
    let v₁ : Fin r → K₁₂ := fun j => ι₁_K₁₂ (xF j.succ) - ι₂_K₁₂ (xF j.succ)
    let v₂ : Fin r → K₁₂ := fun j => ι₁_K₁₂ (D (xF j.succ))
    let v₃ : Fin r → K₁₂ := fun j => ι₂_K₁₂ (D (xF j.succ))
    ¬ IsAlgebraic (IntermediateField.adjoin k₀ {t₁}) t₂ →
    LinearIndependent (↥K₁₂) ![v₂, v₃] →
    ¬ LinearIndependent (↥K₁₂) ![v₁, v₂, v₃] →
    False := by
  classical
  intro t₁ t₂ K₁ K₂ K₁₂ ι₁_K₁₂ ι₂_K₁₂ hι1K hι2K v₁ v₂ v₃ halg_t2 hv23 hv123
  have ht2_mem : t₂ ∈ K₁₂ :=
    IntermediateField.subset_adjoin k₀ _ (Set.mem_union_right _ (ι₂.mem_fieldRange.mpr ⟨_, rfl⟩))
  rw [Fintype.linearIndependent_iff] at hv123
  push Not at hv123
  obtain ⟨c, hc_sum, j_ne, hj_ne⟩ := hv123
  have hc0_ne : c 0 ≠ 0 := by
    intro hc0
    rw [Fin.sum_univ_three, hc0, zero_smul, zero_add,
      Matrix.cons_val_one, Matrix.cons_val_two] at hc_sum
    have h23_sum : (∑ i : Fin 2, ![c 1, c 2] i • ![v₂, v₃] i) = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hc_sum
    have hc12 := Fintype.linearIndependent_iff.mp hv23 ![c 1, c 2] h23_sum
    have hc1 : c 1 = 0 := hc12 0
    have hc2 : c 2 = 0 := hc12 1
    fin_cases j_ne
    · exact hj_ne hc0
    · exact hj_ne hc1
    · exact hj_ne hc2
  let α : K₁₂ := -c 1 / c 0
  let β : K₁₂ := -c 2 / c 0
  have hv1_span : v₁ = α • v₂ + β • v₃ := by
    funext j
    have hcj := congrFun hc_sum j
    simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.zero_apply] at hcj
    change c 0 * v₁ j + c 1 * v₂ j + c 2 * v₃ j = 0 at hcj
    dsimp [α, β]
    field_simp [hc0_ne]
    linear_combination hcj
  have h_all : ∀ a : Fin (r + 1),
      ι₁_K₁₂ (xF a) - ι₂_K₁₂ (xF a) = α * ι₁_K₁₂ (D (xF a)) + β * ι₂_K₁₂ (D (xF a)) := by
    intro a
    induction a using Fin.cases with
    | zero => simp only [hxF0, hD_one, map_one, map_zero, mul_zero, add_zero, sub_self]
    | succ j => exact congrFun hv1_span j
  have hK1_le : K₁ ≤ K₁₂ := fun y hy => IntermediateField.subset_adjoin k₀ _ (Set.mem_union_left _ hy)
  let _ : Algebra K₁ K₁₂ := (IntermediateField.inclusion hK1_le).toRingHom.toAlgebra
  have _ : IsScalarTower k₀ K₁ K₁₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower K₁ K₁₂ Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : CharZero K₁ := charZero_of_injective_algebraMap (RingHom.injective (algebraMap k₀ K₁))
  let t₂_K : K₁₂ := ⟨t₂, ht2_mem⟩
  have ht2_K_trans : Transcendental K₁ t₂_K := by
    intro halg_K1
    have halg_Ω : IsAlgebraic K₁ t₂ := halg_K1.algHom (IsScalarTower.toAlgHom K₁ K₁₂ Ω)
    have hL1_le : IntermediateField.adjoin k₀ {t₁} ≤ K₁ :=
      IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr (ι₁.mem_fieldRange.mpr ⟨_, rfl⟩))
    let _ : Algebra (IntermediateField.adjoin k₀ {t₁}) K₁ :=
      (IntermediateField.inclusion hL1_le).toRingHom.toAlgebra
    have _ : IsScalarTower (IntermediateField.adjoin k₀ {t₁}) K₁ Ω :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have _ : Algebra.IsIntegral (IntermediateField.adjoin k₀ {t₁}) K₁ :=
      ⟨fun z => by
        have hz_Ω : IsAlgebraic (IntermediateField.adjoin k₀ {t₁})
            ((IsScalarTower.toAlgHom (IntermediateField.adjoin k₀ {t₁}) K₁ Ω) z) := by
          dsimp only [t₁]
          exact isAlgebraic_range_of_curve_embedding hK₁_alg ι₁ z.1 z.2
        exact ((isAlgebraic_algHom_iff
          (IsScalarTower.toAlgHom (IntermediateField.adjoin k₀ {t₁}) K₁ Ω)
          fun _ _ hab => Subtype.ext hab).mp hz_Ω).isIntegral⟩
    exact halg_t2 (isIntegral_trans t₂ halg_Ω.isIntegral).isAlgebraic
  have hK12_alg_K1 : Algebra.IsAlgebraic (IntermediateField.adjoin K₁ {t₂_K}) K₁₂ := by
    refine ⟨fun z => ?_⟩
    obtain ⟨z_val, hz_mem⟩ := z
    let M := IntermediateField.adjoin K₁ {t₂_K}
    have hz_int : IsIntegral M (⟨z_val, hz_mem⟩ : K₁₂) := by
      induction hz_mem using IntermediateField.adjoin_induction with
      | mem y hy =>
        rcases hy with hy1 | hy2
        · have hyM : (⟨y, hK1_le hy1⟩ : K₁₂) ∈ M :=
            show algebraMap K₁ K₁₂ ⟨y, hy1⟩ ∈ M from M.algebraMap_mem _
          exact show IsIntegral M (algebraMap M K₁₂ ⟨_, hyM⟩) from isIntegral_algebraMap
        · obtain ⟨w, rfl⟩ := ι₂.mem_fieldRange.mp hy2
          let L₂_F := IntermediateField.adjoin k₀ {xF ⟨1, by omega⟩}
          obtain ⟨P, hP_ne, hPw⟩ := hK₁_alg.1 w
          have hmem_L2 : ∀ u_val ∈ L₂_F, ι₂_K₁₂ u_val ∈ M := fun u_val hu_mem => by
            induction hu_mem using IntermediateField.adjoin_induction with
            | mem x hx =>
              rw [Set.mem_singleton_iff] at hx
              have ht2_eq : ι₂_K₁₂ (xF ⟨1, by omega⟩) = t₂_K := Subtype.ext (hι2K _)
              rw [hx, ht2_eq]
              exact IntermediateField.mem_adjoin_simple_self K₁ t₂_K
            | algebraMap c =>
              rw [AlgHom.commutes]
              exact M.algebraMap_mem (algebraMap k₀ K₁ c)
            | add a b _ _ ha hb => rw [map_add]; exact M.add_mem ha hb
            | mul a b _ _ ha hb => rw [map_mul]; exact M.mul_mem ha hb
            | inv a _ ha => rw [map_inv₀]; exact M.inv_mem ha
          let φ₂ : L₂_F →+* M :=
            { toFun := fun u => ⟨ι₂_K₁₂ u.1, hmem_L2 u.1 u.2⟩
              map_one' := Subtype.ext (map_one ι₂_K₁₂)
              map_mul' := fun a b => Subtype.ext (map_mul ι₂_K₁₂ a.1 b.1)
              map_zero' := Subtype.ext (map_zero ι₂_K₁₂)
              map_add' := fun a b => Subtype.ext (map_add ι₂_K₁₂ a.1 b.1) }
          have hφ₂_inj : Function.Injective φ₂ := fun a b hab =>
            Subtype.ext (ι₂_K₁₂.injective (congrArg Subtype.val hab))
          have h_alg : IsAlgebraic M (ι₂_K₁₂ w) := by
            refine ⟨P.map φ₂, ?_, ?_⟩
            · intro h0
              apply hP_ne
              rw [Polynomial.ext_iff]
              intro i
              rw [Polynomial.coeff_zero]
              refine hφ₂_inj ?_
              have hc0 := congrArg (fun f : Polynomial M => f.coeff i) h0
              rw [Polynomial.coeff_map, Polynomial.coeff_zero, ← map_zero φ₂] at hc0
              exact hc0
            · have hcomp : (algebraMap M K₁₂).comp φ₂ =
                  ι₂_K₁₂.toRingHom.comp (algebraMap L₂_F F₀) :=
                RingHom.ext fun _ => rfl
              rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
              change Polynomial.eval₂ (ι₂_K₁₂.toRingHom.comp (algebraMap L₂_F F₀))
                  (ι₂_K₁₂.toRingHom w) P = 0
              rw [← Polynomial.hom_eval₂,
                show P.eval₂ (algebraMap L₂_F F₀) w = 0 from hPw, map_zero]
          exact Eq.mpr (congrArg (IsIntegral M) (Subtype.ext (hι2K w).symm)) h_alg.isIntegral
      | algebraMap c =>
        have hc : algebraMap k₀ K₁₂ c ∈ M := M.algebraMap_mem (algebraMap k₀ K₁ c)
        exact show IsIntegral M (algebraMap M K₁₂ ⟨_, hc⟩) from isIntegral_algebraMap
      | add u₁ u₂ _ _ hu₁ hu₂ =>
        exact show IsIntegral M ((⟨u₁, _⟩ : K₁₂) + ⟨u₂, _⟩) from hu₁.add hu₂
      | mul u₁ u₂ _ _ hu₁ hu₂ =>
        exact show IsIntegral M ((⟨u₁, _⟩ : K₁₂) * ⟨u₂, _⟩) from hu₁.mul hu₂
      | inv u₁ _ hu₁ =>
        exact show IsIntegral M ((⟨u₁, _⟩ : K₁₂)⁻¹) from hu₁.inv
    exact hz_int.isAlgebraic
  obtain ⟨lift₂, h2_fst, h2_t2⟩ :=
    exists_derivation_of_trdeg_one t₂_K ht2_K_trans hK12_alg_K1
  let D₂ : K₁₂ → K₁₂ := fun z => (lift₂ z).snd
  have hD2_mul : ∀ u v, D₂ (u * v) = u * D₂ v + D₂ u * v := fun u v => by
    dsimp [D₂]; rw [map_mul, DualNumber.snd_mul, h2_fst u, h2_fst v]
  have hD2_sub : ∀ u v, D₂ (u - v) = D₂ u - D₂ v := fun u v => by
    dsimp [D₂]; rw [map_sub]; rfl
  have hD2_add : ∀ u v, D₂ (u + v) = D₂ u + D₂ v := fun u v => by
    dsimp [D₂]
    change (lift₂.toRingHom (u + v)).snd = (lift₂.toRingHom u).snd + (lift₂.toRingHom v).snd
    rw [RingHom.map_add lift₂.toRingHom u v]
    rfl
  have hD2_zero : D₂ 0 = 0 := by
    dsimp [D₂]
    change (lift₂.toRingHom 0).snd = 0
    rw [RingHom.map_zero lift₂.toRingHom]
    rfl
  have hD2_ι1 : ∀ w : F₀, D₂ (ι₁_K₁₂ w) = 0 := fun w => by
    dsimp [D₂]
    have heq : ι₁_K₁₂ w = algebraMap K₁ K₁₂ ⟨ι₁ w, ι₁.mem_fieldRange.mpr ⟨w, rfl⟩⟩ :=
      Subtype.ext (hι1K w)
    rw [heq, lift₂.commutes]
    change TrivSqZeroExt.snd (TrivSqZeroExt.inl _) = 0
    rw [TrivSqZeroExt.snd_inl]
  have hD2_ι2 : ∀ w : F₀, D₂ (ι₂_K₁₂ w) = ι₂_K₁₂ (D w) := fun w => by
    have ht2_eq : ι₂_K₁₂ (xF ⟨1, by omega⟩) = t₂_K := Subtype.ext (hι2K _)
    have h := derivation_comp_algHom_eq (xF ⟨1, by omega⟩) hx1_trans hK₁_alg D
      hD_add hD_mul hD_alg hD_one ι₂_K₁₂ (lift₂.restrictScalars k₀)
      (fun z => h2_fst z) 1
      (by
        change (lift₂ (ι₂_K₁₂ (xF ⟨1, by omega⟩))).snd = 1 * ι₂_K₁₂ (D (xF ⟨1, by omega⟩))
        rw [ht2_eq, h2_t2, hDx1, map_one, one_mul])
      w
    change (lift₂ (ι₂_K₁₂ w)).snd = 1 * ι₂_K₁₂ (D w) at h
    rw [one_mul] at h
    exact h
  have h_diff_all : ∀ a : Fin (r + 1),
      β * ι₂_K₁₂ (D (D (xF a))) =
        (-D₂ α) * ι₁_K₁₂ (D (xF a)) + (-(1 + D₂ β)) * ι₂_K₁₂ (D (xF a)) := fun a => by
    have hD := congrArg D₂ (h_all a)
    simp only [hD2_sub, hD2_add, hD2_mul, hD2_ι1, hD2_ι2, zero_sub, mul_zero] at hD
    linear_combination -hD
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    have hdep : (D₂ α) • v₂ + (1 : K₁₂) • v₃ = 0 := by
      funext j
      have hj := h_diff_all j.succ
      rw [hβ0, zero_mul, hD2_zero, add_zero] at hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      change D₂ α * ι₁_K₁₂ (D (xF j.succ)) + 1 * ι₂_K₁₂ (D (xF j.succ)) = 0
      linear_combination hj
    have hzero := (Fintype.linearIndependent_iff.mp hv23) ![D₂ α, 1]
      (by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact hdep) 1
    rw [Matrix.cons_val_one] at hzero
    exact one_ne_zero hzero
  let c₁' : K₁₂ := (-D₂ α) / β
  let c₂' : K₁₂ := (-(1 + D₂ β)) / β
  have hc_sum0 : -D₂ α + -(1 + D₂ β) = 0 := by
    have h1 := h_diff_all ⟨1, by omega⟩
    simp only [hDx1, hD_one, map_zero, map_one, mul_zero, mul_one] at h1
    linear_combination -h1
  have hc_rel : c₁' + c₂' = 0 := by
    dsimp [c₁', c₂']
    field_simp [hβ_ne]
    rw [mul_zero]
    exact hc_sum0
  have hc₂'_eq : c₂' = -c₁' := eq_neg_of_add_eq_zero_right hc_rel
  have hc1_ne : c₁' ≠ 0 := by
    intro hc1_0
    have h2 := h_diff_all ⟨2, by omega⟩
    have hDD : ι₂_K₁₂ (D (D (xF ⟨2, by omega⟩))) =
        c₁' * ι₁_K₁₂ (D (xF ⟨2, by omega⟩)) + c₂' * ι₂_K₁₂ (D (xF ⟨2, by omega⟩)) := by
      dsimp [c₁', c₂']
      field_simp [hβ_ne]
      linear_combination h2
    rw [hc₂'_eq, hc1_0, neg_zero, zero_mul, zero_mul, add_zero] at hDD
    exact hDDx2 (ι₂_K₁₂.injective (hDD.trans (map_zero _).symm))
  have h_span3 : ∀ a : Fin (r + 1),
      ι₁_K₁₂ (xF a) = ι₂_K₁₂ (xF a) + (α + β) * ι₂_K₁₂ (D (xF a)) +
        (α * c₁'⁻¹) * ι₂_K₁₂ (D (D (xF a))) := fun a => by
    have h2 := h_diff_all a
    have hDD : ι₂_K₁₂ (D (D (xF a))) =
        c₁' * (ι₁_K₁₂ (D (xF a)) - ι₂_K₁₂ (D (xF a))) := by
      dsimp [c₁']
      field_simp [hβ_ne]
      linear_combination h2 + hc_sum0 * ι₂_K₁₂ (D (xF a))
    have hι1_D : ι₁_K₁₂ (D (xF a)) =
        ι₂_K₁₂ (D (xF a)) + c₁'⁻¹ * ι₂_K₁₂ (D (D (xF a))) := by
      field_simp [hc1_ne]; linear_combination -hDD
    have ha := h_all a
    rw [hι1_D] at ha
    linear_combination ha
  let T : (Fin (r + 1) → F₀) →ₗ[F₀] (Fin 3 → F₀) :=
    { toFun := fun m => ![∑ a, m a * xF a, ∑ a, m a * D (xF a), ∑ a, m a * D (D (xF a))]
      map_add' := fun m₁ m₂ => by
        ext b; fin_cases b <;> simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun s m => by
        ext b; fin_cases b <;>
          simp [smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hm_ex : ∃ m : Fin (r + 1) → F₀, m ≠ 0 ∧ T m = 0 := by
    by_contra hnone
    push Not at hnone
    have hT_inj : Function.Injective T := fun m₁ m₂ hm => by
      by_contra hne
      exact hnone (m₁ - m₂) (sub_ne_zero.mpr hne) (by rw [map_sub, hm, sub_self])
    have hle := LinearMap.finrank_le_finrank_of_injective hT_inj
    simp only [Module.finrank_fin_fun] at hle
    omega
  obtain ⟨m, hm_ne, hm_0⟩ := hm_ex
  have hT0 : (∑ a : Fin (r + 1), m a * xF a) = 0 := congrFun hm_0 0
  have hT1 : (∑ a : Fin (r + 1), m a * D (xF a)) = 0 := congrFun hm_0 1
  have hT2 : (∑ a : Fin (r + 1), m a * D (D (xF a))) = 0 := congrFun hm_0 2
  have hsum_K12 : (∑ a : Fin (r + 1), ι₂_K₁₂ (m a) * ι₁_K₁₂ (xF a)) = 0 := by
    have heq : (∑ a : Fin (r + 1), ι₂_K₁₂ (m a) * ι₁_K₁₂ (xF a)) =
        (∑ a : Fin (r + 1), ι₂_K₁₂ (m a * xF a)) +
          (α + β) * (∑ a : Fin (r + 1), ι₂_K₁₂ (m a * D (xF a))) +
          (α * c₁'⁻¹) * (∑ a : Fin (r + 1), ι₂_K₁₂ (m a * D (D (xF a)))) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [h_span3 a, map_mul, map_mul, map_mul]
      ring
    rw [heq, ← map_sum, hT0, map_zero, ← map_sum, hT1, map_zero, ← map_sum, hT2, map_zero]
    ring
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hm_ne
  exact no_bitangent_descent xF hxF_indep D hD_zero hD_one hD_ker ι₁_K₁₂ ι₂_K₁₂ D₂ hD2_zero hD2_add
    hD2_mul hD2_ι1 hD2_ι2 _ m ⟨a₀, ha₀⟩ rfl hsum_K12

private lemma no_bitangent_pair {k₀ Ω : Type u} [Field k₀] [IsAlgClosed k₀] [Field Ω] [CharZero k₀]
    [Algebra k₀ Ω] {r : ℕ} (hr : 2 ≤ r) {C₀ : SmoothCurve k₀} {L₀ : C₀.toScheme.Modules}
    [IsInvertibleModule C₀.toScheme L₀] {b : Fin (r + 1) → Γ(L₀, ⊤)}
    (hb_gen : GeneratesStalks b)
    (hb_closed : IsClosedImmersion (toProjectiveSpaceOver b hb_gen C₀.str))
    (hU₀ : IsAffineOpen (nvOpen L₀ (b 0))) {F₀ : Type u} [Field F₀]
    [Algebra k₀ Γ(C₀.toScheme, nvOpen L₀ (b 0))]
    [Algebra Γ(C₀.toScheme, nvOpen L₀ (b 0)) F₀]
    [IsFractionRing Γ(C₀.toScheme, nvOpen L₀ (b 0)) F₀]
    [Algebra k₀ F₀] [IsScalarTower k₀ Γ(C₀.toScheme, nvOpen L₀ (b 0)) F₀]
    (halg_A0 : ∀ c : k₀, algebraMap k₀ Γ(C₀.toScheme, nvOpen L₀ (b 0)) c =
      (C₀.str.appLE ⊤ (nvOpen L₀ (b 0)) le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c))
    (xF : Fin (r + 1) → F₀)
    (hxF_def : ∀ a, xF a = algebraMap Γ(C₀.toScheme, nvOpen L₀ (b 0)) F₀
      (div (b 0) le_rfl (resT (nvOpen L₀ (b 0)) (b a))))
    (hxF0 : xF 0 = 1) (hxF_indep : LinearIndependent k₀ xF)
    (hx1_trans : Transcendental k₀ (xF ⟨1, by omega⟩))
    (hK₁_alg : Algebra.IsAlgebraic (IntermediateField.adjoin k₀ {xF ⟨1, by omega⟩}) F₀)
    (liftDual : F₀ →ₐ[k₀] DualNumber F₀) (hfst : ∀ z, (liftDual z).fst = z)
    (hDx1 : (liftDual (xF ⟨1, by omega⟩)).snd = 1)
    (hD_ker : ∀ w : F₀, (liftDual w).snd = 0 → w ∈ Set.range (algebraMap k₀ F₀))
    (hDDx2 : (liftDual ((liftDual (xF ⟨2, by omega⟩)).snd)).snd ≠ 0)
    (a_Ω : Fin (r + 1) → Ω) (ha_indep : AlgebraicIndependent k₀ a_Ω) (c_Ω : Ω)
    (m₁ m₂ : Ideal (Ω ⊗[k₀] Γ(C₀.toScheme, nvOpen L₀ (b 0)))) [m₁.IsMaximal] [m₂.IsMaximal]
    (hm_ne : m₁ ≠ m₂)
    (q₁ q₂ : (Ω ⊗[k₀] Γ(C₀.toScheme, nvOpen L₀ (b 0))) →ₐ[Ω] Ω)
    (hq1_ker : RingHom.ker q₁.toRingHom = m₁)
    (hq2_ker : RingHom.ker q₂.toRingHom = m₂)
    (ι₁ ι₂ : F₀ →ₐ[k₀] Ω)
    (hι1_eq : ∀ a : Γ(C₀.toScheme, nvOpen L₀ (b 0)),
      ι₁ (algebraMap _ F₀ a) = q₁ (1 ⊗ₜ[k₀] a))
    (hι2_eq : ∀ a : Γ(C₀.toScheme, nvOpen L₀ (b 0)),
      ι₂ (algebraMap _ F₀ a) = q₂ (1 ⊗ₜ[k₀] a)) :
    let U₀ := nvOpen L₀ (b 0)
    let x : Fin (r + 1) → Γ(C₀.toScheme, U₀) := fun a => div (b 0) le_rfl (resT U₀ (b a))
    let h_rat := (∑ a : Fin (r + 1), a_Ω a ⊗ₜ[k₀] x a) - c_Ω ⊗ₜ[k₀] (1 : Γ(C₀.toScheme, U₀))
    ¬ (h_rat ∈ m₁ ^ 2 ∧ h_rat ∈ m₂ ^ 2) := by
  classical
  have _ : NeZero r := ⟨by omega⟩
  let U₀ := nvOpen L₀ (b 0)
  let A₀ := Γ(C₀.toScheme, U₀)
  let B := Ω ⊗[k₀] A₀
  let x : Fin (r + 1) → A₀ := fun a => div (b 0) le_rfl (resT U₀ (b a))
  let h_rat : B := (∑ a : Fin (r + 1), a_Ω a ⊗ₜ[k₀] x a) - c_Ω ⊗ₜ[k₀] (1 : A₀)
  dsimp only
  rintro ⟨hmem1, hmem2⟩
  let D : F₀ → F₀ := fun z => (liftDual z).snd
  have hD_add : ∀ u v, D (u + v) = D u + D v := fun u v => by dsimp [D]; rw [map_add]; rfl
  have hD_mul : ∀ u v, D (u * v) = u * D v + D u * v := fun u v => by
    dsimp [D]; rw [map_mul, DualNumber.snd_mul, hfst u, hfst v]
  have hD_alg : ∀ c : k₀, D (algebraMap k₀ F₀ c) = 0 := fun c => by
    dsimp [D]; rw [liftDual.commutes]
    change TrivSqZeroExt.snd (TrivSqZeroExt.inl (algebraMap k₀ F₀ c)) = 0
    rw [TrivSqZeroExt.snd_inl]
  have hD_zero : D 0 = 0 := by convert hD_alg 0; exact (map_zero _).symm
  have hD_one : D 1 = 0 := by convert hD_alg 1; exact (map_one _).symm
  let mkDualEq : ∀ (q : B →ₐ[Ω] Ω) (ι : F₀ →ₐ[k₀] Ω)
      (hι : ∀ a : A₀, ι (algebraMap A₀ F₀ a) = q (1 ⊗ₜ[k₀] a))
      (hq_ker : ∃ m : Ideal B, RingHom.ker q.toRingHom = m ∧ h_rat ∈ m ^ 2),
      q h_rat = 0 ∧ (∑ j : Fin r, ι (D (xF j.succ)) * a_Ω j.succ) = 0 :=
    fun q ι hι ⟨m, hker, hmem⟩ => by
      let dualMap : DualNumber F₀ →+* DualNumber Ω :=
        { toFun := fun d => TrivSqZeroExt.inl (ι d.fst) + TrivSqZeroExt.inr (ι d.snd)
          map_one' := by ext <;> simp
          map_mul' := fun d₁ d₂ => by ext <;> simp [map_add, map_mul]
          map_zero' := by ext <;> simp
          map_add' := fun d₁ d₂ => by ext <;> simp [map_add] }
      let g_alg : A₀ →ₐ[k₀] DualNumber Ω :=
        { toRingHom := (dualMap.comp liftDual.toRingHom).comp (algebraMap A₀ F₀)
          commutes' := fun c => by
            change dualMap (liftDual (algebraMap A₀ F₀ (algebraMap k₀ A₀ c))) =
              algebraMap k₀ (DualNumber Ω) c
            rw [← IsScalarTower.algebraMap_apply k₀ A₀ F₀, TrivSqZeroExt.algebraMap_eq_inl']
            ext
            · change ι (liftDual (algebraMap k₀ F₀ c)).fst + 0 = algebraMap k₀ Ω c
              rw [add_zero, hfst, ι.commutes]
            · change 0 + ι (D (algebraMap k₀ F₀ c)) = 0
              rw [zero_add, hD_alg, map_zero] }
      let Ψ : B →ₐ[Ω] DualNumber Ω :=
        Algebra.TensorProduct.lift (Algebra.ofId Ω (DualNumber Ω)) g_alg
          (fun _ _ => mul_comm _ _)
      have hΨ_tmul : ∀ (ω : Ω) (a : A₀),
          Ψ (ω ⊗ₜ[k₀] a) =
            TrivSqZeroExt.inl (ω * ι (algebraMap A₀ F₀ a)) +
              TrivSqZeroExt.inr (ω * ι (D (algebraMap A₀ F₀ a))) :=
        fun ω a => by
          change (TrivSqZeroExt.inl ω : DualNumber Ω) * g_alg a = _
          dsimp [g_alg, dualMap, D]
          ext
          · change ω * (ι (liftDual (algebraMap A₀ F₀ a)).fst + 0) =
              ω * ι (algebraMap A₀ F₀ a) + 0
            rw [hfst, add_zero, add_zero]
          · rw [DualNumber.snd_mul]
            change ω * (0 + ι (liftDual (algebraMap A₀ F₀ a)).snd) +
                (0 : Ω) * (ι (liftDual (algebraMap A₀ F₀ a)).fst + 0) =
              0 + ω * ι (liftDual (algebraMap A₀ F₀ a)).snd
            ring
      have hΨ_fst : ∀ u : B, (Ψ u).fst = q u := fun u => by
        induction u using TensorProduct.inductionOn with
        | tmul ω a =>
          rw [hΨ_tmul]
          change ω * ι (algebraMap A₀ F₀ a) + 0 = q (ω ⊗ₜ[k₀] a)
          rw [add_zero, hι a]
          rw [← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        | add u₁ u₂ hu₁ hu₂ => simp [map_add, hu₁, hu₂]
      have hΨ_ker : m ^ 2 ≤ RingHom.ker Ψ.toRingHom := by
        rw [pow_two, Ideal.mul_le]
        intro u₁ hu₁ u₂ hu₂
        rw [RingHom.mem_ker, map_mul]
        have hf1 : (Ψ u₁).fst = 0 := by
          rw [hΨ_fst]; exact RingHom.mem_ker.mp (hker.symm ▸ hu₁)
        have hf2 : (Ψ u₂).fst = 0 := by
          rw [hΨ_fst]; exact RingHom.mem_ker.mp (hker.symm ▸ hu₂)
        ext <;> simp [hf1, hf2]
      have hq_0 : q h_rat = 0 :=
        RingHom.mem_ker.mp (hker.symm ▸ Ideal.pow_le_self (by decide) hmem)
      have hΨ_0 : Ψ h_rat = 0 := RingHom.mem_ker.mp (hΨ_ker hmem)
      have htmul : ∀ (ω : Ω) (a : A₀), (Ψ (ω ⊗ₜ[k₀] a)).snd = ω * ι (D (algebraMap A₀ F₀ a)) :=
        fun ω a => by rw [hΨ_tmul]; simp
      have hsnd : (∑ a : Fin (r + 1), a_Ω a * ι (D (xF a))) = 0 := by
        have h0 := congrArg TrivSqZeroExt.snd hΨ_0
        rw [TrivSqZeroExt.snd_zero, map_sub, map_sum, TrivSqZeroExt.snd_sub] at h0
        have hsum_snd : (∑ a : Fin (r + 1), Ψ (a_Ω a ⊗ₜ[k₀] x a)).snd =
            ∑ a : Fin (r + 1), a_Ω a * ι (D (xF a)) := by
          rw [TrivSqZeroExt.snd_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [htmul, hxF_def]
        have h1_snd : (Ψ (c_Ω ⊗ₜ[k₀] (1 : A₀))).snd = 0 := by
          rw [htmul, map_one, hD_one, map_zero, mul_zero]
        rw [hsum_snd, h1_snd, sub_zero] at h0
        exact h0
      rw [Fin.sum_univ_succ, show a_Ω 0 * ι (D (xF 0)) = 0 from by
        rw [hxF0, hD_one, map_zero, mul_zero], zero_add] at hsnd
      refine ⟨hq_0, ?_⟩
      rw [← hsnd]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨hq1_0, hII⟩ := mkDualEq q₁ ι₁ hι1_eq ⟨m₁, hq1_ker, hmem1⟩
  obtain ⟨hq2_0, hIII⟩ := mkDualEq q₂ ι₂ hι2_eq ⟨m₂, hq2_ker, hmem2⟩
  have hI : (∑ j : Fin r, (ι₁ (xF j.succ) - ι₂ (xF j.succ)) * a_Ω j.succ) = 0 := by
    have hq_eval : ∀ (q : B →ₐ[Ω] Ω) (ι : F₀ →ₐ[k₀] Ω)
        (hι : ∀ a : A₀, ι (algebraMap A₀ F₀ a) = q (1 ⊗ₜ[k₀] a)),
        q h_rat = (∑ a : Fin (r + 1), a_Ω a * ι (xF a)) - c_Ω := fun q ι hι => by
      dsimp [h_rat]
      rw [map_sub, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [show a_Ω a ⊗ₜ[k₀] x a = a_Ω a • ((1 : Ω) ⊗ₜ[k₀] x a) by simp [TensorProduct.smul_tmul'],
          map_smul, ← hι (x a), ← hxF_def a, Algebra.smul_def]
        rfl
      · rw [show c_Ω ⊗ₜ[k₀] (1 : A₀) = algebraMap Ω B c_Ω from
          (Algebra.TensorProduct.algebraMap_apply c_Ω).symm, q.commutes]
        rfl
    have hdiff := congrArg₂ (· - ·) (hq_eval q₁ ι₁ hι1_eq ▸ hq1_0) (hq_eval q₂ ι₂ hι2_eq ▸ hq2_0)
    rw [sub_zero] at hdiff
    have hcancel : (∑ a : Fin (r + 1), a_Ω a * ι₁ (xF a)) -
        (∑ a : Fin (r + 1), a_Ω a * ι₂ (xF a)) = 0 := by
      calc
        _ = ((∑ a : Fin (r + 1), a_Ω a * ι₁ (xF a)) - c_Ω) -
              ((∑ a : Fin (r + 1), a_Ω a * ι₂ (xF a)) - c_Ω) := by ring
        _ = 0 := hdiff
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hxF0, map_one, map_one, mul_one] at hcancel
    have hsum_sub : (∑ j : Fin r, (ι₁ (xF j.succ) - ι₂ (xF j.succ)) * a_Ω j.succ) =
        (a_Ω 0 + ∑ j : Fin r, a_Ω j.succ * ι₁ (xF j.succ)) -
          (a_Ω 0 + ∑ j : Fin r, a_Ω j.succ * ι₂ (xF j.succ)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_comm]
      ring
    rw [hsum_sub, hcancel]
  let a_Ω' : Fin r → Ω := fun j => a_Ω j.succ
  have ha'_indep : AlgebraicIndependent k₀ (fun j : Fin ((r - 1) + 1) =>
      a_Ω' (Fin.cast (by omega) j)) :=
    ha_indep.comp (fun j : Fin ((r - 1) + 1) => (Fin.cast (by omega) j).succ)
      fun a b hab => Fin.ext (Nat.succ.inj (congrArg Fin.val hab))
  let t₁ := ι₁ (xF ⟨1, by omega⟩)
  let t₂ := ι₂ (xF ⟨1, by omega⟩)
  let K₁ := ι₁.fieldRange
  let K₂ := ι₂.fieldRange
  let K₁₂ := IntermediateField.adjoin k₀ ((K₁ : Set Ω) ∪ (K₂ : Set Ω))
  have ht1_mem : t₁ ∈ K₁₂ :=
    IntermediateField.subset_adjoin k₀ _ (Set.mem_union_left _ (ι₁.mem_fieldRange.mpr ⟨_, rfl⟩))
  have ht2_mem : t₂ ∈ K₁₂ :=
    IntermediateField.subset_adjoin k₀ _ (Set.mem_union_right _ (ι₂.mem_fieldRange.mpr ⟨_, rfl⟩))
  let ι₁_K₁₂ : F₀ →ₐ[k₀] K₁₂ :=
    { toFun := fun w => ⟨ι₁ w, IntermediateField.subset_adjoin k₀ _
        (Set.mem_union_left _ (ι₁.mem_fieldRange.mpr ⟨w, rfl⟩))⟩
      map_one' := Subtype.ext (map_one ι₁)
      map_mul' := fun u v => Subtype.ext (map_mul ι₁ u v)
      map_zero' := Subtype.ext (map_zero ι₁)
      map_add' := fun u v => Subtype.ext (map_add ι₁ u v)
      commutes' := fun c => Subtype.ext (ι₁.commutes c) }
  let ι₂_K₁₂ : F₀ →ₐ[k₀] K₁₂ :=
    { toFun := fun w => ⟨ι₂ w, IntermediateField.subset_adjoin k₀ _
        (Set.mem_union_right _ (ι₂.mem_fieldRange.mpr ⟨w, rfl⟩))⟩
      map_one' := Subtype.ext (map_one ι₂)
      map_mul' := fun u v => Subtype.ext (map_mul ι₂ u v)
      map_zero' := Subtype.ext (map_zero ι₂)
      map_add' := fun u v => Subtype.ext (map_add ι₂ u v)
      commutes' := fun c => Subtype.ext (ι₂.commutes c) }
  let v₁ : Fin r → K₁₂ := fun j => ι₁_K₁₂ (xF j.succ) - ι₂_K₁₂ (xF j.succ)
  let v₂ : Fin r → K₁₂ := fun j => ι₁_K₁₂ (D (xF j.succ))
  let v₃ : Fin r → K₁₂ := fun j => ι₂_K₁₂ (D (xF j.succ))
  have hv2_0 : v₂ 0 = 1 := by
    apply Subtype.ext
    change ι₁ (D (xF ⟨1, by omega⟩)) = 1
    rw [show D (xF ⟨1, by omega⟩) = 1 from hDx1, map_one]
  have hv3_0 : v₃ 0 = 1 := by
    apply Subtype.ext
    change ι₂ (D (xF ⟨1, by omega⟩)) = 1
    rw [show D (xF ⟨1, by omega⟩) = 1 from hDx1, map_one]
  have ht1_trans : Transcendental k₀ t₁ := by
    intro halg
    exact hx1_trans ((isAlgebraic_algHom_iff ι₁ ι₁.injective).mp halg)
  have ht1_K12_trans : Transcendental k₀ (⟨t₁, ht1_mem⟩ : K₁₂) := by
    intro halg
    exact ht1_trans (halg.algHom (IsScalarTower.toAlgHom k₀ K₁₂ Ω))
  by_cases halg_t2 : IsAlgebraic (IntermediateField.adjoin k₀ {t₁}) t₂
  · let L₁ := IntermediateField.adjoin k₀ {t₁}
    let L₁₂ := IntermediateField.adjoin L₁ {t₂}
    have _ : FiniteDimensional L₁ L₁₂ :=
      IntermediateField.adjoin.finiteDimensional halg_t2.isIntegral
    have _ : Algebra.IsIntegral L₁ L₁₂ := Algebra.IsIntegral.of_finite L₁ L₁₂
    have hL2_le : IntermediateField.adjoin k₀ {t₂} ≤ L₁₂.restrictScalars k₀ :=
      IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self L₁ t₂))
    let _ : Algebra (IntermediateField.adjoin k₀ {t₂}) L₁₂ :=
      (IntermediateField.inclusion hL2_le).toRingHom.toAlgebra
    have _ : IsScalarTower (IntermediateField.adjoin k₀ {t₂}) L₁₂ Ω :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hK₁₂_alg_L1 : ∀ u ∈ K₁₂, IsAlgebraic L₁ u := fun u hu => by
      have hu_int : IsIntegral L₁ u := by
        induction hu using IntermediateField.adjoin_induction with
        | mem y hy =>
          rcases hy with hy1 | hy2
          · exact (isAlgebraic_range_of_curve_embedding hK₁_alg ι₁ y hy1).isIntegral
          · have hy_alg2 : IsAlgebraic (IntermediateField.adjoin k₀ {t₂}) y :=
              isAlgebraic_range_of_curve_embedding hK₁_alg ι₂ y hy2
            have hy_int12 : IsIntegral L₁₂ y := hy_alg2.isIntegral.tower_top
            exact isIntegral_trans y hy_int12
        | algebraMap c =>
          change IsIntegral L₁ (algebraMap L₁ Ω (algebraMap k₀ L₁ c))
          exact isIntegral_algebraMap
        | add u₁ u₂ _ _ hu₁ hu₂ => exact hu₁.add hu₂
        | mul u₁ u₂ _ _ hu₁ hu₂ => exact hu₁.mul hu₂
        | inv u₁ _ hu₁ => exact hu₁.inv
      exact hu_int.isAlgebraic
    by_cases h_rank2 : LinearIndependent (↥K₁₂) ![v₁, v₂] ∨ LinearIndependent (↥K₁₂) ![v₂, v₃]
    · have hex_elim : ∃ u : Fin 2 → Fin r → K₁₂,
          LinearIndependent (↥K₁₂) u ∧ ∀ b : Fin 2, (∑ j : Fin r, (u b j).1 * a_Ω' j) = 0 := by
        rcases h_rank2 with h12 | h23
        · refine ⟨![v₁, v₂], h12, fun b => by fin_cases b <;> [exact hI; exact hII]⟩
        · refine ⟨![v₂, v₃], h23, fun b => by fin_cases b <;> [exact hII; exact hIII]⟩
      obtain ⟨u, hu_ind, hu_orth⟩ := hex_elim
      let u_lift : Fin 2 → ULift.{u} (Fin r) → K₁₂ := fun b j => u b j.down
      let a_lift : ULift.{u} (Fin r) → Ω := fun j => a_Ω' j.down
      have hu_lift : LinearIndependent (↥K₁₂) u_lift := by
        rw [Fintype.linearIndependent_iff] at hu_ind ⊢
        intro c hc
        exact hu_ind c (funext fun j => by simpa [u_lift] using congrFun hc (ULift.up j))
      have h_orth_lift : ∀ b : Fin 2, (∑ j : ULift.{u} (Fin r), (u_lift b j).1 * a_lift j) = 0 :=
        fun b => by
          rw [Fintype.sum_equiv (Equiv.ulift : ULift.{u} (Fin r) ≃ Fin r)
            (fun j => (u_lift b j).1 * a_lift j) (fun k => (u b k).1 * a_Ω' k) (fun _ => rfl),
            hu_orth b]
      obtain ⟨S_lift, hS_lift_card, hS_lift_mem⟩ :=
        exists_elim_subset K₁₂ 2 u_lift a_lift hu_lift h_orth_lift
      let S : Finset (Fin r) := S_lift.image ULift.down
      have hS_card : S.card = 2 := by
        rw [Finset.card_image_of_injective _ ULift.down_injective, hS_lift_card]
      have himg_eq : (a_lift '' ↑(Finset.univ \ S_lift) : Set Ω) =
          a_Ω' '' ↑(Finset.univ \ S : Finset (Fin r)) := by
        ext y
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ,
          true_and, S, Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.down, fun ⟨x', hx', heq⟩ => hx (ULift.down_injective heq ▸ hx'), rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨ULift.up j, fun hmem => hj ⟨ULift.up j, hmem, rfl⟩, rfl⟩
      let S_all : Finset Ω := insert t₁ ((Finset.univ \ S).image a_Ω')
      have hS_all_card : S_all.card ≤ r - 1 := by
        have hdiff : (Finset.univ \ S : Finset (Fin r)).card = r - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hS_card]
        calc
          S_all.card ≤ ((Finset.univ \ S).image a_Ω').card + 1 := Finset.card_insert_le _ _
          _ ≤ (Finset.univ \ S).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = (r - 2) + 1 := by rw [hdiff]
          _ = r - 1 := by omega
      have ha_alg : ∀ j : Fin ((r - 1) + 1),
          IsAlgebraic (IntermediateField.adjoin k₀ (S_all : Set Ω))
            (a_Ω' (Fin.cast (by omega) j)) := fun j => by
        have h1 := isAlgebraic_adjoin_of_isAlgebraic K₁₂ {t₁}
          (a_Ω' '' ↑(Finset.univ \ S : Finset (Fin r)))
          hK₁₂_alg_L1 (a_Ω' (Fin.cast (by omega) j))
          (himg_eq ▸ hS_lift_mem (ULift.up (Fin.cast (by omega) j)))
        have hset : ({t₁} ∪ a_Ω' '' ↑(Finset.univ \ S : Finset (Fin r)) : Set Ω) =
            (S_all : Set Ω) := by
          simp [S_all, Set.singleton_union]
        rw [hset] at h1
        exact h1
      exact not_forall_isAlgebraic_of_algebraicIndependent _ ha'_indep S_all hS_all_card ha_alg
    · push Not at h_rank2
      rcases h_rank2 with ⟨hnot12, hnot23⟩
      have hv3_eq : v₃ = v₂ := by
        rw [Fintype.linearIndependent_iff] at hnot23
        push Not at hnot23
        obtain ⟨c, hc_sum, j_ne, hj_ne⟩ := hnot23
        have hc01 : c 0 + c 1 = 0 := by
          have := congrFun hc_sum 0
          simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
            hv2_0, hv3_0, mul_one] at this
          exact this
        have hc1 : c 1 = -c 0 := eq_neg_of_add_eq_zero_right hc01
        have hc0_ne : c 0 ≠ 0 := by
          intro h0
          rw [h0, neg_zero] at hc1
          fin_cases j_ne <;> exact hj_ne (by simp [h0, hc1])
        funext j
        have hcj := congrFun hc_sum j
        simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, hc1,
          neg_mul] at hcj
        have heq : c 0 * (v₂ j - v₃ j) = 0 := by linear_combination hcj
        have hsub0 : v₂ j - v₃ j = 0 := (mul_eq_zero.mp heq).resolve_left hc0_ne
        exact (eq_of_sub_eq_zero hsub0).symm
      have hv1_eq : v₁ = (ι₁_K₁₂ (xF ⟨1, by omega⟩) - ι₂_K₁₂ (xF ⟨1, by omega⟩)) • v₂ := by
        rw [Fintype.linearIndependent_iff] at hnot12
        push Not at hnot12
        obtain ⟨d, hd_sum, j_ne, hj_ne⟩ := hnot12
        have hd0_ne : d 0 ≠ 0 := by
          intro hd0
          have h0 := congrFun hd_sum 0
          simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, hd0,
            zero_mul, zero_add, hv2_0, mul_one] at h0
          fin_cases j_ne <;> exact hj_ne (by simp [hd0, h0])
        have hd_rel : d 0 * v₁ 0 + d 1 = 0 := by
          have h0 := congrFun hd_sum 0
          simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
            hv2_0, mul_one] at h0
          exact h0
        have hd1 : d 1 = -d 0 * v₁ 0 := by linear_combination hd_rel
        funext j
        have hdj := congrFun hd_sum j
        simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, hd1] at hdj
        have hprod : d 0 * (v₁ j - v₁ 0 * v₂ j) = 0 := by linear_combination hdj
        have hsub0 : v₁ j - v₁ 0 * v₂ j = 0 := (mul_eq_zero.mp hprod).resolve_left hd0_ne
        have hv10 : v₁ 0 = ι₁_K₁₂ (xF ⟨1, by omega⟩) - ι₂_K₁₂ (xF ⟨1, by omega⟩) := rfl
        rw [← hv10]
        exact eq_of_sub_eq_zero hsub0
      have h_all_v1 : ∀ a : Fin (r + 1),
          ι₁_K₁₂ (xF a) - ι₂_K₁₂ (xF a) =
            (ι₁_K₁₂ (xF ⟨1, by omega⟩) - ι₂_K₁₂ (xF ⟨1, by omega⟩)) * ι₁_K₁₂ (D (xF a)) := by
        intro a
        induction a using Fin.cases with
        | zero => simp [hxF0, hD_one]
        | succ j => exact congrFun hv1_eq j
      have h_all_v3 : ∀ a : Fin (r + 1), ι₂_K₁₂ (D (xF a)) = ι₁_K₁₂ (D (xF a)) := by
        intro a
        induction a using Fin.cases with
        | zero => simp [hxF0, hD_one]
        | succ j => exact congrFun hv3_eq j
      have hK12_alg_t1 : Algebra.IsAlgebraic (IntermediateField.adjoin k₀ {(⟨t₁, ht1_mem⟩ : K₁₂)})
          K₁₂ :=
        intermediateField_isAlgebraic_adjoin_elem K₁₂ ht1_mem hK₁₂_alg_L1
      exact no_bitangent_alg_case hr hb_gen hb_closed hU₀ halg_A0 xF hxF_def hx1_trans hK₁_alg
        D hD_add hD_mul hD_alg hD_one hDx1 hDDx2 m₁ m₂ hm_ne q₁ q₂ hq1_ker hq2_ker ι₁ ι₂
        hι1_eq hι2_eq K₁₂ ι₁_K₁₂ ι₂_K₁₂ (fun _ => rfl) (fun _ => rfl)
        ht1_K12_trans hK12_alg_t1 h_all_v1 h_all_v3
  · have ht12_indep : AlgebraicIndependent k₀ ![t₁, t₂] :=
      algebraicIndependent_pair_of_not_isAlgebraic ht1_trans halg_t2
    have hv23 : LinearIndependent (↥K₁₂) ![v₂, v₃] :=
      linearIndependent_deriv_pair hr xF hK₁_alg D hD_alg hDDx2 ι₁ ι₂ ht12_indep
        K₁₂ v₂ v₃ hv2_0 hv3_0 rfl rfl
    by_cases hr2 : r = 2
    · have hne1 : (v₂ ⟨1, by omega⟩).1 ≠ (v₃ ⟨1, by omega⟩).1 := by
        intro heq
        have hv_eq : v₂ = v₃ := by
          ext j
          have hj : j = 0 ∨ j = ⟨1, by omega⟩ := by
            have hj_lt : j.1 < 2 := hr2 ▸ j.2
            rcases (by omega : j.1 = 0 ∨ j.1 = 1) with hj0 | hj1
            · left; exact Fin.ext hj0
            · right; exact Fin.ext hj1
          rcases hj with rfl | rfl
          · rw [hv2_0, hv3_0]
          · exact heq
        have h0 : (1 : K₁₂) • v₂ + (-1 : K₁₂) • v₃ = 0 := by rw [hv_eq]; simp
        have hzero := (Fintype.linearIndependent_iff.mp hv23) ![1, -1]
          (by simpa [Fin.sum_univ_two] using h0) 0
        exact one_ne_zero hzero
      have hsum2 : ∀ (f : Fin r → Ω), (∑ j : Fin r, f j) = f 0 + f ⟨1, by omega⟩ := fun f => by
        have h01 : (0 : Fin r) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0),
          ← Finset.add_sum_erase (Finset.univ.erase 0) f
            (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
        have hrest : (∑ j ∈ (Finset.univ.erase 0).erase ⟨1, by omega⟩, f j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          exfalso
          have hj1 : j ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have : j.1 < 2 := hr2 ▸ j.2
          have : j.1 = 0 ∨ j.1 = 1 := by omega
          rcases this with h0 | h1
          · exact hj0 (Fin.ext h0)
          · exact hj1 (Fin.ext h1)
        rw [hrest, add_zero]
      have hII2 := hII
      have hIII2 := hIII
      rw [hsum2] at hII2 hIII2
      have hdiff : ((v₂ ⟨1, by omega⟩).1 - (v₃ ⟨1, by omega⟩).1) * a_Ω' ⟨1, by omega⟩ = 0 := by
        have hv20' : ι₁ (D (xF (0 : Fin r).succ)) = 1 := congrArg Subtype.val hv2_0
        have hv30' : ι₂ (D (xF (0 : Fin r).succ)) = 1 := congrArg Subtype.val hv3_0
        change ι₁ (D (xF (0 : Fin r).succ)) * a_Ω' 0 +
            (v₂ ⟨1, by omega⟩).1 * a_Ω' ⟨1, by omega⟩ = 0 at hII2
        change ι₂ (D (xF (0 : Fin r).succ)) * a_Ω' 0 +
            (v₃ ⟨1, by omega⟩).1 * a_Ω' ⟨1, by omega⟩ = 0 at hIII2
        rw [hv20', one_mul] at hII2
        rw [hv30', one_mul] at hIII2
        linear_combination hII2 - hIII2
      have ha_ne0 : a_Ω' ⟨1, by omega⟩ ≠ 0 :=
        ha_indep.ne_zero ⟨2, by omega⟩
      exact absurd ((mul_eq_zero.mp hdiff).resolve_right ha_ne0) (sub_ne_zero.mpr hne1)
    · have hr3 : 3 ≤ r := by omega
      have hK₁₂_alg_t12 : ∀ u ∈ K₁₂, IsAlgebraic (IntermediateField.adjoin k₀ ({t₁, t₂} : Set Ω)) u :=
        adjoin_union_range_isAlgebraic_adjoin_pair (xF ⟨1, by omega⟩) hK₁_alg ι₁ ι₂
      by_cases hv123 : LinearIndependent (↥K₁₂) ![v₁, v₂, v₃]
      · exact no_bitangent_three_linIndep hr3 K₁₂ t₁ t₂ a_Ω' ha'_indep v₁ v₂ v₃ hv123 hI hII hIII hK₁₂_alg_t12
      · exact no_bitangent_rank2_span_case hr3 xF hxF0 hxF_indep hx1_trans hK₁_alg D hD_add
          hD_mul hD_alg hD_zero hD_one hDx1 hD_ker hDDx2 ι₁ ι₂ ι₁_K₁₂ ι₂_K₁₂ (fun _ => rfl)
          (fun _ => rfl) halg_t2 hv23 hv123

@[instance_reducible]
private noncomputable def curveAffineAlgebra {k₀ : Type u} [Field k₀]
    {C₀ : SmoothCurve k₀} {L₀ : C₀.toScheme.Modules} [IsInvertibleModule C₀.toScheme L₀]
    {r : ℕ} (b : Fin (r + 1) → Γ(L₀, ⊤)) :
    Algebra k₀ Γ(C₀.toScheme, nvOpen L₀ (b 0)) :=
  ((C₀.str.appLE ⊤ (nvOpen L₀ (b 0)) le_top).hom.comp
    (Scheme.ΓSpecIso (.of k₀)).inv.hom).toAlgebra

private def curveSectionLinIndep (k₀ : Type u) [Field k₀] (r : ℕ)
    (C₀ : SmoothCurve k₀) (L₀ : C₀.toScheme.Modules) [IsInvertibleModule C₀.toScheme L₀]
    (b : Fin (r + 1) → Γ(L₀, ⊤)) [Algebra k₀ Γ(C₀.toScheme, nvOpen L₀ (b 0))] : Prop :=
  LinearIndependent k₀ (fun a : Fin (r + 1) =>
    div (b 0) le_rfl (resT (nvOpen L₀ (b 0)) (b a)))

private noncomputable def curveFiberNoTripleOrBitangent
    (k₀ Ω : Type u) [Field k₀] [Field Ω] [Algebra k₀ Ω] (r : ℕ)
    (C₀ : SmoothCurve k₀) (L₀ : C₀.toScheme.Modules) [IsInvertibleModule C₀.toScheme L₀]
    (b : Fin (r + 1) → Γ(L₀, ⊤)) (a_Ω : Fin (r + 1) → Ω) (c_Ω : Ω)
    [Algebra k₀ Γ(C₀.toScheme, nvOpen L₀ (b 0))] : Prop :=
  let U₀ := nvOpen L₀ (b 0)
  let A₀ := Γ(C₀.toScheme, U₀)
  let x : Fin (r + 1) → A₀ := fun a => div (b 0) le_rfl (resT U₀ (b a))
  let B := Ω ⊗[k₀] A₀
  let h_rat : B := (∑ a : Fin (r + 1), a_Ω a ⊗ₜ[k₀] x a) - c_Ω ⊗ₜ[k₀] (1 : A₀)
  (∀ (m : Ideal B) [m.IsMaximal], h_rat ∉ m ^ 3) ∧
  (∀ (m₁ m₂ : Ideal B) [m₁.IsMaximal] [m₂.IsMaximal],
    m₁ ≠ m₂ → ¬ (h_rat ∈ m₁ ^ 2 ∧ h_rat ∈ m₂ ^ 2))

private lemma no_triple_or_bitangent_fiber {k₀ Ω : Type u}
    [Field k₀] [IsAlgClosed k₀] [CharZero k₀]
    [Field Ω] [IsAlgClosed Ω] [Algebra k₀ Ω] {r : ℕ}
    (hr : 2 ≤ r) (C₀ : SmoothCurve k₀) {L₀ : C₀.toScheme.Modules}
    [IsInvertibleModule C₀.toScheme L₀]
    (b : Fin (r + 1) → Γ(L₀, ⊤)) (hb_gen : GeneratesStalks b)
    (hb_closed : IsClosedImmersion (toProjectiveSpaceOver b hb_gen C₀.str))
    (hU₀ : IsAffineOpen (nvOpen L₀ (b 0)))
    (hx0 : div (b 0) le_rfl (resT (nvOpen L₀ (b 0)) (b 0)) = 1)
    (hx_indep : @curveSectionLinIndep k₀ _ r C₀ L₀ _ b (curveAffineAlgebra b))
    (a_Ω : Fin (r + 1) → Ω) (ha_indep : AlgebraicIndependent k₀ a_Ω) (c_Ω : Ω) :
    @curveFiberNoTripleOrBitangent k₀ Ω _ _ _ r C₀ L₀ _ b a_Ω c_Ω (curveAffineAlgebra b) := by
  let U₀ := nvOpen L₀ (b 0)
  let A₀ := Γ(C₀.toScheme, U₀)
  let _ : Algebra k₀ A₀ := curveAffineAlgebra b
  let _ : IsDomain A₀ := @isDomain_of_nontrivial_isAffineOpen k₀ _ C₀ U₀ hU₀
    ⟨⟨div (b 0) le_rfl (resT U₀ (b 0)), 0, hx_indep.ne_zero 0⟩⟩
  let F₀ := FractionRing A₀
  let _ : Field F₀ := IsFractionRing.toField A₀ (K := F₀)
  have _ : IsScalarTower k₀ A₀ F₀ := inferInstance
  let x : Fin (r + 1) → A₀ := fun a => div (b 0) le_rfl (resT U₀ (b a))
  let xF : Fin (r + 1) → F₀ := fun a => algebraMap A₀ F₀ (x a)
  have hxF0 : xF 0 = 1 := by dsimp [xF, x]; rw [hx0, map_one]
  have hxF_indep : LinearIndependent k₀ xF :=
    hx_indep.map' (IsScalarTower.toAlgHom k₀ A₀ F₀).toLinearMap
      (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective A₀ F₀))
  obtain ⟨hx1_trans, hK₁_alg, liftDual, hfst, hDx1, hD_ker, hDDx2⟩ :=
    curve_affine_derivation hr b hU₀ hx_indep
  have _ : Smooth C₀.str := SmoothOfRelativeDimension.smooth 1 _
  have _ : LocallyOfFiniteType C₀.str := inferInstance
  have hft_A0 : Algebra.FiniteType k₀ A₀ := by
    have hft_C : (C₀.str.appLE ⊤ U₀ le_top).hom.FiniteType :=
      HasRingHomProperty.appLE @LocallyOfFiniteType C₀.str inferInstance ⟨⊤, isAffineOpen_top _⟩
        ⟨U₀, hU₀⟩ le_top
    have hft_iso : (Scheme.ΓSpecIso (.of k₀)).inv.hom.FiniteType :=
      RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of k₀)).commRingCatIsoToRingEquiv.symm.surjective
    exact RingHom.finiteType_algebraMap.mp (hft_C.comp hft_iso)
  dsimp only [curveFiberNoTripleOrBitangent]
  let B := Ω ⊗[k₀] A₀
  let h_rat : B := (∑ a : Fin (r + 1), a_Ω a ⊗ₜ[k₀] x a) - c_Ω ⊗ₜ[k₀] (1 : A₀)
  have hmk_ι : ∀ (m : Ideal B) [m.IsMaximal]
      (q : B →ₐ[Ω] Ω) (hq_ker : RingHom.ker q.toRingHom = m) (hmem : h_rat ∈ m ^ 2),
      ∃ ι : F₀ →ₐ[k₀] Ω, ∀ a : A₀, ι (algebraMap A₀ F₀ a) = q (1 ⊗ₜ[k₀] a) :=
    fun m hm q hq_ker hmem => by
      let φ_m : A₀ →+* Ω :=
        q.toRingHom.comp (Algebra.TensorProduct.includeRight (R := k₀) (A := Ω) (B := A₀)).toRingHom
      have hker0 : RingHom.ker φ_m = ⊥ :=
        no_k0_point_critical C₀ hb_gen hb_closed hU₀ a_Ω ha_indep c_Ω (fun _ => rfl) m q hq_ker
          hmem
      have hinj : Function.Injective φ_m := (RingHom.injective_iff_ker_eq_bot _).mpr hker0
      let ι : F₀ →ₐ[k₀] Ω :=
        { toRingHom := IsFractionRing.lift hinj
          commutes' := fun c => by
            rw [IsScalarTower.algebraMap_apply k₀ A₀ F₀ c]
            change (IsFractionRing.lift hinj) (algebraMap A₀ F₀ (algebraMap k₀ A₀ c)) =
              algebraMap k₀ Ω c
            rw [IsFractionRing.lift_algebraMap hinj]
            change q ((1 : Ω) ⊗ₜ[k₀] algebraMap k₀ A₀ c) = algebraMap k₀ Ω c
            rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
              ← Algebra.algebraMap_eq_smul_one]
            change q (algebraMap Ω (Ω ⊗[k₀] A₀) (algebraMap k₀ Ω c)) = algebraMap k₀ Ω c
            rw [q.commutes, Algebra.algebraMap_self, RingHom.id_apply] }
      exact ⟨ι, fun a => IsFractionRing.lift_algebraMap hinj a⟩
  refine ⟨fun m hm hmem3 => ?_, fun m₁ m₂ hm₁ hm₂ hm_ne ⟨hmem1, hmem2⟩ => ?_⟩
  · obtain ⟨q, hq_ker, _⟩ := quotientMaximalEquivField_tensor hft_A0 m
    obtain ⟨ι, hι_eq⟩ := hmk_ι m q hq_ker (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) hmem3)
    exact no_triple_point hr x xF (fun _ => rfl) hxF0 hK₁_alg liftDual hfst hDx1 hDDx2
      a_Ω ha_indep c_Ω m q hq_ker ι hι_eq hmem3
  · obtain ⟨q₁, hq1_ker, _⟩ := quotientMaximalEquivField_tensor hft_A0 m₁
    obtain ⟨q₂, hq2_ker, _⟩ := quotientMaximalEquivField_tensor hft_A0 m₂
    obtain ⟨ι₁, hι1_eq⟩ := hmk_ι m₁ q₁ hq1_ker hmem1
    obtain ⟨ι₂, hι2_eq⟩ := hmk_ι m₂ q₂ hq2_ker hmem2
    exact no_bitangent_pair hr hb_gen hb_closed hU₀ (fun _ => rfl) xF (fun _ => rfl) hxF0
      hxF_indep hx1_trans hK₁_alg liftDual hfst hDx1 hD_ker hDDx2 a_Ω ha_indep c_Ω m₁ m₂ hm_ne
      q₁ q₂ hq1_ker hq2_ker ι₁ ι₂ hι1_eq hι2_eq ⟨hmem1, hmem2⟩

private lemma appLE_comp_germ {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (U : X.Opens)
    (hUV : U ≤ f ⁻¹ᵁ V) (x : X) (hx : x ∈ U) :
    f.appLE V U hUV ≫ X.presheaf.germ U x hx =
      Y.presheaf.germ V (f x) (hUV hx) ≫ f.stalkMap x := by
  have hxV : f x ∈ V := hUV hx
  rw [Scheme.Hom.appLE, Category.assoc, X.presheaf.germ_res, ← f.germ_stalkMap V x hxV]

set_option backward.isDefEq.respectTransparency false in
private lemma projOne_gp_appLE_eq_zero_of_residue_eq_zero
    {P1 : Scheme.{u}} {V₀ : P1.Opens}
    (gp : GeomPoint P1) (hyV : gp.toHom default ∈ V₀)
    (hgp_pre : gp.toHom ⁻¹ᵁ V₀ = ⊤) (u_ring : Γ(P1, V₀))
    (hc_res : IsLocalRing.residue (P1.presheaf.stalk (gp.toHom default))
      ((P1.presheaf.germ V₀ (gp.toHom default) hyV).hom u_ring) = 0) :
    (gp.toHom.appLE V₀ ⊤ hgp_pre.ge) u_ring = 0 := by
  have hu_max : (P1.presheaf.germ V₀ (gp.toHom default) hyV).hom u_ring ∈
      IsLocalRing.maximalIdeal (P1.presheaf.stalk (gp.toHom default)) :=
    (IsLocalRing.residue_eq_zero_iff _).mp hc_res
  have hcomm := appLE_comp_germ gp.toHom V₀ ⊤ hgp_pre.ge default trivial
  have hgerm : (gp.toHom.stalkMap default).hom
      ((P1.presheaf.germ V₀ (gp.toHom default) hyV).hom u_ring) =
      ((Spec (.of gp.field)).presheaf.germ ⊤ default trivial).hom
        ((gp.toHom.appLE V₀ ⊤ hgp_pre.ge) u_ring) :=
    (congrArg (fun φ : Γ(P1, V₀) ⟶ (Spec (.of gp.field)).presheaf.stalk default =>
      φ u_ring) hcomm).symm
  have hm_map : ((Spec (.of gp.field)).presheaf.germ ⊤ default trivial).hom
      ((gp.toHom.appLE V₀ ⊤ hgp_pre.ge) u_ring) ∈
      IsLocalRing.maximalIdeal ((Spec (.of gp.field)).presheaf.stalk default) := by
    rw [← hgerm]
    exact map_nonunit (gp.toHom.stalkMap default).hom _ hu_max
  have hpt : (default : Spec (.of gp.field)) = IsLocalRing.closedPoint _ := Subsingleton.elim _ _
  have hfield : IsField ((Spec (.of gp.field)).presheaf.stalk (IsLocalRing.closedPoint _)) :=
    (stalkClosedPointIso (.of gp.field)).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (Field.toIsField gp.field)
  have hmax_bot : IsLocalRing.maximalIdeal
      ((Spec (.of gp.field)).presheaf.stalk (IsLocalRing.closedPoint _)) = ⊥ :=
    IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield
  rw [hpt] at hm_map
  rw [hmax_bot, Ideal.mem_bot] at hm_map
  have hgerm_inj : Function.Injective
      ((Spec (.of gp.field)).presheaf.germ ⊤ (IsLocalRing.closedPoint _) trivial).hom := by
    have hcomp2 : ((stalkClosedPointIso (.of gp.field)).hom.hom).comp
        ((Spec (.of gp.field)).presheaf.germ ⊤ (IsLocalRing.closedPoint _) trivial).hom =
        (Scheme.ΓSpecIso (.of gp.field)).hom.hom :=
      congrArg CommRingCat.Hom.hom (germ_stalkClosedPointIso_hom (.of gp.field))
    have hinj_comp : Function.Injective (((stalkClosedPointIso (.of gp.field)).hom.hom).comp
        ((Spec (.of gp.field)).presheaf.germ ⊤ (IsLocalRing.closedPoint _) trivial).hom) := by
      rw [hcomp2]; exact (Scheme.ΓSpecIso (.of gp.field)).commRingCatIsoToRingEquiv.injective
    intro a b hab
    exact hinj_comp (congrArg (stalkClosedPointIso (.of gp.field)).hom.hom hab)
  exact hgerm_inj (hm_map.trans (map_zero _).symm)

set_option backward.isDefEq.respectTransparency false in
private lemma geomFibre_tensor_algEquiv {Ω : Type u} [Field Ω] {C : SmoothCurve Ω}
    (π : CurveCover Ω C (projectiveLine Ω))
    (gp : GeomPoint (projectiveLine Ω).toScheme)
    (V₀ : (projectiveLine Ω).toScheme.Opens)
    (hyV : gp.toHom default ∈ V₀)
    (hgp_pre : gp.toHom ⁻¹ᵁ V₀ = ⊤)
    (U_src : C.toScheme.Opens) (hpre_U : π.toHom ⁻¹ᵁ V₀ = U_src)
    (hU_src : IsAffineOpen U_src) (hV₀ : IsAffineOpen V₀)
    [Algebra Γ((projectiveLine Ω).toScheme, V₀) gp.field]
    [Algebra Γ((projectiveLine Ω).toScheme, V₀) Γ(C.toScheme, U_src)]
    (hφ_V : algebraMap Γ((projectiveLine Ω).toScheme, V₀) gp.field =
      (Scheme.ΓSpecIso (.of gp.field)).hom.hom.comp (gp.toHom.appLE V₀ ⊤ hgp_pre.ge).hom)
    (hβ_V : algebraMap Γ((projectiveLine Ω).toScheme, V₀) Γ(C.toScheme, U_src) =
      (π.toHom.appLE V₀ U_src hpre_U.ge).hom) :
    let _ := geomFibreSectionsAlgebra π.toHom gp
    Nonempty (Γ(geomFibre π.toHom gp, ⊤) ≃ₐ[gp.field]
      gp.field ⊗[Γ((projectiveLine Ω).toScheme, V₀)] Γ(C.toScheme, U_src)) := by
  let P1 := projectiveLine Ω
  let R_V := Γ(P1.toScheme, V₀)
  let B := Γ(C.toScheme, U_src)
  let π_V : U_src.toScheme ⟶ V₀.toScheme :=
    IsOpenImmersion.lift V₀.ι (U_src.ι ≫ π.toHom) (by
      rintro _ ⟨w, rfl⟩
      refine ⟨⟨π.toHom w.1, hpre_U.symm ▸ w.2⟩, rfl⟩)
  have hπ_V : π_V ≫ V₀.ι = U_src.ι ≫ π.toHom := IsOpenImmersion.lift_fac _ _ _
  let gp_V : Spec (.of gp.field) ⟶ V₀.toScheme :=
    IsOpenImmersion.lift V₀.ι gp.toHom (by
      rintro _ ⟨w, rfl⟩
      refine ⟨⟨gp.toHom w, ?_⟩, rfl⟩
      rw [show w = default from Subsingleton.elim w default]
      exact hyV)
  have hgp_V : gp_V ≫ V₀.ι = gp.toHom := IsOpenImmersion.lift_fac _ _ _
  have h_lift_U : ∀ w : geomFibre π.toHom gp,
      (pullback.fst π.toHom gp.toHom) w ∈ U_src := fun w => by
    have hcond := congrArg (fun f : geomFibre π.toHom gp ⟶ P1.toScheme => f w) pullback.condition
    change π.toHom (pullback.fst π.toHom gp.toHom w) = gp.toHom (pullback.snd π.toHom gp.toHom w)
      at hcond
    rw [← hpre_U]
    change (pullback.fst π.toHom gp.toHom).base w ∈ π.toHom.base ⁻¹' V₀
    rw [Set.mem_preimage, hcond,
      show pullback.snd π.toHom gp.toHom w = default from Subsingleton.elim _ default]
    exact hyV
  let eFib_pb : geomFibre π.toHom gp ≅ Limits.pullback gp_V π_V :=
    { hom := pullback.lift (pullback.snd π.toHom gp.toHom)
        (IsOpenImmersion.lift U_src.ι (pullback.fst π.toHom gp.toHom) (by
          rintro _ ⟨w, rfl⟩
          exact ⟨⟨_, hpre_U ▸ h_lift_U w⟩, rfl⟩))
        (by
          apply (cancel_mono V₀.ι).mp
          rw [Category.assoc, Category.assoc, hgp_V, hπ_V, ← Category.assoc,
            IsOpenImmersion.lift_fac, pullback.condition])
      inv := pullback.lift (pullback.snd gp_V π_V ≫ U_src.ι) (pullback.fst gp_V π_V) (by
        rw [Category.assoc, ← hπ_V, ← Category.assoc, ← pullback.condition, Category.assoc, hgp_V])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
          rw [← Category.assoc, pullback.lift_snd, IsOpenImmersion.lift_fac]
        · simp only [Category.assoc, pullback.lift_snd, Category.id_comp, pullback.lift_fst]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Category.id_comp, pullback.lift_snd]
        · apply (cancel_mono U_src.ι).mp
          simp only [Category.assoc, pullback.lift_snd, IsOpenImmersion.lift_fac, Category.id_comp,
            pullback.lift_fst] }
  have hgp_V_spec : gp_V ≫ hV₀.isoSpec.hom =
      Spec.map (CommRingCat.ofHom (algebraMap R_V gp.field)) := by
    have hsm := IsAffineOpen.SpecMap_appLE_fromSpec gp.toHom hV₀ (isAffineOpen_top _) hgp_pre.ge
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, IsAffineOpen.fromSpec] at hsm
    have hsm' := congrArg (Spec.map (Scheme.ΓSpecIso (.of gp.field)).hom ≫ ·) hsm
    simp only [← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
      Category.id_comp] at hsm'
    conv_rhs at hsm' => rw [← hgp_V]
    have h1 := (cancel_mono V₀.ι).mp hsm'
    rw [show CommRingCat.ofHom (algebraMap R_V gp.field) =
        gp.toHom.appLE V₀ ⊤ hgp_pre.ge ≫ (Scheme.ΓSpecIso (.of gp.field)).hom from
      CommRingCat.hom_ext (RingHom.ext fun x => RingHom.congr_fun hφ_V x)]
    exact (Iso.eq_comp_inv hV₀.isoSpec).mp h1.symm
  have hπ_V_spec : π_V ≫ hV₀.isoSpec.hom =
      hU_src.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R_V B)) := by
    have hsm := IsAffineOpen.SpecMap_appLE_fromSpec π.toHom hV₀ hU_src hpre_U.ge
    rw [IsAffineOpen.fromSpec, IsAffineOpen.fromSpec, Category.assoc, ← hπ_V,
      ← Category.assoc, ← Category.assoc] at hsm
    have h1 := (cancel_mono V₀.ι).mp hsm
    rw [show CommRingCat.ofHom (algebraMap R_V B) = π.toHom.appLE V₀ U_src hpre_U.ge from
      CommRingCat.hom_ext (RingHom.ext fun x => RingHom.congr_fun hβ_V x)]
    calc
      π_V ≫ hV₀.isoSpec.hom
          = hU_src.isoSpec.hom ≫ (hU_src.isoSpec.inv ≫ π_V) ≫ hV₀.isoSpec.hom := by
            simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      _ = hU_src.isoSpec.hom ≫ (Spec.map (π.toHom.appLE V₀ U_src hpre_U.ge) ≫
            hV₀.isoSpec.inv) ≫ hV₀.isoSpec.hom := by rw [← h1]
      _ = hU_src.isoSpec.hom ≫ Spec.map (π.toHom.appLE V₀ U_src hpre_U.ge) := by
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let eFib_spec : Limits.pullback gp_V π_V ≅
      Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap R_V gp.field)))
        (Spec.map (CommRingCat.ofHom (algebraMap R_V B))) :=
    { hom := pullback.map gp_V π_V (Spec.map (CommRingCat.ofHom (algebraMap R_V gp.field)))
        (Spec.map (CommRingCat.ofHom (algebraMap R_V B))) (𝟙 _) hU_src.isoSpec.hom hV₀.isoSpec.hom
        (by rw [Category.id_comp, hgp_V_spec]) hπ_V_spec
      inv := pullback.map (Spec.map (CommRingCat.ofHom (algebraMap R_V gp.field)))
        (Spec.map (CommRingCat.ofHom (algebraMap R_V B)))
        gp_V π_V (𝟙 _) hU_src.isoSpec.inv hV₀.isoSpec.inv
        (by rw [Category.id_comp, ← hgp_V_spec, Category.assoc, Iso.hom_inv_id, Category.comp_id])
        (by rw [Iso.comp_inv_eq, Category.assoc, hπ_V_spec, Iso.inv_hom_id_assoc])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let eFib : geomFibre π.toHom gp ≅ Spec (.of (gp.field ⊗[R_V] B)) :=
    eFib_pb.trans (eFib_spec.trans (pullbackSpecIso R_V gp.field B))
  have heFib_over : eFib.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap gp.field (gp.field ⊗[R_V] B))) =
      geomFibreProj π.toHom gp := by
    dsimp [eFib]
    rw [Category.assoc, Category.assoc, pullbackSpecIso_hom_fst' R_V gp.field B]
    calc
      (eFib_pb.hom ≫ eFib_spec.hom) ≫ pullback.fst _ _
          = eFib_pb.hom ≫ (eFib_spec.hom ≫ pullback.fst _ _) := Category.assoc _ _ _
      _ = eFib_pb.hom ≫ (pullback.fst _ _ ≫ 𝟙 _) := by dsimp [eFib_spec]; rw [pullback.lift_fst]
      _ = eFib_pb.hom ≫ pullback.fst _ _ := by rw [Category.comp_id]
      _ = pullback.snd π.toHom gp.toHom := by dsimp [eFib_pb]; rw [pullback.lift_fst]
  let _ := geomFibreSectionsAlgebra π.toHom gp
  refine ⟨?_⟩
  let iso_ring : Γ(geomFibre π.toHom gp, ⊤) ≅ CommRingCat.of (gp.field ⊗[R_V] B) :=
    asIso eFib.inv.appTop ≪≫ (Scheme.ΓSpecIso (.of (gp.field ⊗[R_V] B)))
  exact
    { toRingEquiv := iso_ring.commRingCatIsoToRingEquiv
      commutes' := fun c => by
        change (Scheme.ΓSpecIso (.of (gp.field ⊗[R_V] B))).hom (eFib.inv.appTop
            ((geomFibreProj π.toHom gp).appTop ((Scheme.ΓSpecIso (.of gp.field)).inv c))) =
          algebraMap gp.field (gp.field ⊗[R_V] B) c
        have happ := congrArg Scheme.Hom.appTop (by
          rw [← heFib_over, Iso.inv_hom_id_assoc] :
          Spec.map (CommRingCat.ofHom (algebraMap gp.field (gp.field ⊗[R_V] B))) =
            eFib.inv ≫ geomFibreProj π.toHom gp)
        have h1 : eFib.inv.appTop ((geomFibreProj π.toHom gp).appTop
            ((Scheme.ΓSpecIso (.of gp.field)).inv c)) =
            (Spec.map (CommRingCat.ofHom (algebraMap gp.field (gp.field ⊗[R_V] B)))).appTop
              ((Scheme.ΓSpecIso (.of gp.field)).inv c) := by
          rw [happ]; rfl
        rw [h1, ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
        have hhom_inv : (Scheme.ΓSpecIso (.of gp.field)).hom
            ((Scheme.ΓSpecIso (.of gp.field)).inv c) = c := by
          rw [← CommRingCat.comp_apply, Iso.inv_hom_id]; rfl
        rw [hhom_inv]; rfl }

private lemma tensor_quot_algEquiv {Ω R_V B F_gp : Type u} [Field Ω] [CommRing R_V]
    [CommRing B] [Field F_gp] [Algebra Ω F_gp] [Algebra Ω R_V] [Algebra Ω B]
    [Algebra R_V F_gp] [Algebra R_V B]
    (u_ring : R_V) (q_V : R_V →ₐ[Ω] Ω) (hqV_ker : RingHom.ker q_V.toRingHom = Ideal.span {u_ring})
    (hβ_Ω : ∀ ω : Ω, algebraMap R_V B (algebraMap Ω R_V ω) = algebraMap Ω B ω)
    (hφ_Ω : ∀ ω : Ω, algebraMap R_V F_gp (algebraMap Ω R_V ω) = algebraMap Ω F_gp ω)
    (hφ_u : algebraMap R_V F_gp u_ring = 0)
    (hφ_factor : ∀ r : R_V, algebraMap R_V F_gp r = algebraMap Ω F_gp (q_V r)) :
    Nonempty (F_gp ⊗[R_V] B ≃ₐ[F_gp] F_gp ⊗[Ω] (B ⧸ Ideal.span {algebraMap R_V B u_ring})) := by
  let h_rat : B := algebraMap R_V B u_ring
  let B₀ := B ⧸ Ideal.span {h_rat}
  have _ : IsScalarTower R_V F_gp (F_gp ⊗[Ω] B₀) :=
    ⟨fun r x y => by
      rw [Algebra.smul_def (R := R_V) (A := F_gp ⊗[Ω] B₀) r (x • y),
        Algebra.smul_def (R := F_gp) (A := F_gp ⊗[Ω] B₀) x y,
        Algebra.smul_def (R := F_gp) (A := F_gp ⊗[Ω] B₀) (r • x) y,
        Algebra.smul_def (R := R_V) (A := F_gp) r x]
      change (algebraMap F_gp (F_gp ⊗[Ω] B₀)) (algebraMap R_V F_gp r * x) * y =
        algebraMap F_gp (F_gp ⊗[Ω] B₀) (algebraMap R_V F_gp r) *
          (algebraMap F_gp (F_gp ⊗[Ω] B₀) x * y)
      rw [map_mul, mul_assoc]⟩
  let B_to_B0_ten : B →ₐ[R_V] F_gp ⊗[Ω] B₀ :=
    { toRingHom := (Algebra.TensorProduct.includeRight (R := Ω) (A := F_gp)
        (B := B₀)).toRingHom.comp (Ideal.Quotient.mk (Ideal.span {h_rat}))
      commutes' := fun r => by
        rw [show algebraMap R_V (F_gp ⊗[Ω] B₀) r = algebraMap Ω F_gp (q_V r) ⊗ₜ[Ω] (1 : B₀) from by
          change (algebraMap R_V F_gp r) ⊗ₜ[Ω] (1 : B₀) = _
          rw [hφ_factor r]]
        change (1 : F_gp) ⊗ₜ[Ω] Ideal.Quotient.mk (Ideal.span {h_rat}) (algebraMap R_V B r) =
          algebraMap Ω F_gp (q_V r) ⊗ₜ[Ω] (1 : B₀)
        have hdiff : r - algebraMap Ω R_V (q_V r) ∈ Ideal.span {u_ring} := by
          rw [← hqV_ker, RingHom.mem_ker, map_sub]
          change q_V r - q_V (algebraMap Ω R_V (q_V r)) = 0
          rw [q_V.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
        obtain ⟨k_r, hk_r⟩ := Ideal.mem_span_singleton.mp hdiff
        have hmem_B : algebraMap R_V B r - algebraMap Ω B (q_V r) ∈ Ideal.span {h_rat} := by
          have hk_r' := congrArg (algebraMap R_V B) hk_r
          rw [map_sub, hβ_Ω (q_V r), map_mul] at hk_r'
          rw [hk_r']
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
        have hmk : Ideal.Quotient.mk (Ideal.span {h_rat}) (algebraMap R_V B r) =
            algebraMap Ω B₀ (q_V r) := Ideal.Quotient.eq.mpr hmem_B
        rw [hmk, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
          ← Algebra.algebraMap_eq_smul_one] }
  let fwd_ten : F_gp ⊗[R_V] B →ₐ[F_gp] F_gp ⊗[Ω] B₀ :=
    Algebra.TensorProduct.lift (Algebra.ofId F_gp (F_gp ⊗[Ω] B₀)) B_to_B0_ten
      (fun _ _ => mul_comm _ _)
  let B_to_tenRV : B →ₐ[Ω] F_gp ⊗[R_V] B :=
    { toRingHom := (Algebra.TensorProduct.includeRight (R := R_V) (A := F_gp)
        (B := B)).toRingHom
      commutes' := fun ω => by
        change (1 : F_gp) ⊗ₜ[R_V] algebraMap Ω B ω =
          algebraMap Ω F_gp ω ⊗ₜ[R_V] (1 : B)
        rw [← hβ_Ω ω, ← hφ_Ω ω, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
          ← Algebra.algebraMap_eq_smul_one] }
  have hkill_h : B_to_tenRV h_rat = 0 := by
    change (1 : F_gp) ⊗ₜ[R_V] algebraMap R_V B u_ring = 0
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one, hφ_u, TensorProduct.zero_tmul]
  let B0_to_tenRV : B₀ →ₐ[Ω] F_gp ⊗[R_V] B :=
    Ideal.Quotient.liftₐ (Ideal.span {h_rat}) B_to_tenRV fun x hx => by
      obtain ⟨k_x, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul, hkill_h, zero_mul]
  let bwd_ten : F_gp ⊗[Ω] B₀ →ₐ[F_gp] F_gp ⊗[R_V] B :=
    Algebra.TensorProduct.lift (Algebra.ofId F_gp (F_gp ⊗[R_V] B)) B0_to_tenRV
      (fun _ _ => mul_comm _ _)
  exact ⟨AlgEquiv.ofAlgHom fwd_ten bwd_ten
    (by
      apply Algebra.TensorProduct.ext'
      intro c q
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      change fwd_ten ((c ⊗ₜ[R_V] (1 : B)) * ((1 : F_gp) ⊗ₜ[R_V] b)) =
        c ⊗ₜ[Ω] Ideal.Quotient.mk (Ideal.span {h_rat}) b
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      change (c ⊗ₜ[Ω] (1 : B₀)) * ((1 : F_gp) ⊗ₜ[Ω] Ideal.Quotient.mk (Ideal.span {h_rat}) b) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
    (by
      apply Algebra.TensorProduct.ext'
      intro c b
      change bwd_ten ((c ⊗ₜ[Ω] (1 : B₀)) * ((1 : F_gp) ⊗ₜ[Ω] Ideal.Quotient.mk (Ideal.span {h_rat}) b)) =
        c ⊗ₜ[R_V] b
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      change (c ⊗ₜ[R_V] (1 : B)) * ((1 : F_gp) ⊗ₜ[R_V] b) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])⟩

set_option backward.isDefEq.respectTransparency false in
private lemma smoothCurve_affine_stalk_dvr_of_maximal {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {C : SmoothCurve Ω} {U_src : C.toScheme.Opens} (hU_src : IsAffineOpen U_src)
    [Algebra Ω Γ(C.toScheme, U_src)]
    (halg : ∀ c : Ω, algebraMap Ω Γ(C.toScheme, U_src) c =
      (C.str.appLE ⊤ U_src le_top).hom ((Scheme.ΓSpecIso (.of Ω)).inv c))
    (P : Ideal Γ(C.toScheme, U_src)) [P.IsMaximal] (hP_ne : P ≠ ⊥) :
    let B := Γ(C.toScheme, U_src)
    let z := hU_src.fromSpec ⟨P, inferInstance⟩
    let hzU : z ∈ U_src := (hU_src.isoSpec.inv ⟨P, inferInstance⟩).2
    let S_z := C.toScheme.presheaf.stalk z
    let _ : Algebra B S_z := C.toScheme.presheaf.algebra_section_stalk ⟨z, hzU⟩
    let _ : Algebra Ω S_z := ((algebraMap B S_z).comp (algebraMap Ω B)).toAlgebra
    z ≠ genericPoint C.toScheme ∧
    ∃ (e_κ : S_z →ₐ[Ω] Ω),
      RingHom.ker e_κ.toRingHom = IsLocalRing.maximalIdeal S_z ∧
      IsDiscreteValuationRing S_z ∧
      IsLocalization.AtPrime S_z P := by
  intro B z hzU S_z instB instΩ
  have _ : Nontrivial B := ⟨⟨1, 0, fun h =>
    ‹P.IsMaximal›.ne_top ((Ideal.eq_top_iff_one P).mpr (h ▸ P.zero_mem))⟩⟩
  have _ : IsDomain B := isDomain_of_nontrivial_isAffineOpen hU_src
  have hz_ne : z ≠ genericPoint C.toScheme := by
    intro heq
    have hcl : closure ({z} : Set C.toScheme) = Set.univ := by
      rw [heq]; exact genericPoint_closure C.toScheme
    have hbot : hU_src.fromSpec ⟨⊥, Ideal.isPrime_bot⟩ ∈ closure ({z} : Set C.toScheme) := by
      rw [hcl]; trivial
    have h_emb := U_src.isOpenEmbedding'.comp hU_src.isoSpec.inv.homeomorph.isOpenEmbedding
    have hspec : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B) ∈
        closure ({(⟨P, inferInstance⟩ : PrimeSpectrum B)} : Set (PrimeSpectrum B)) := by
      rw [mem_closure_iff]
      intro W hW_open hbotW
      have hopenW : IsOpen (hU_src.fromSpec.base '' W) := by
        change IsOpen ((Subtype.val ∘ ⇑hU_src.isoSpec.inv.homeomorph) '' W)
        exact h_emb.isOpenMap W hW_open
      obtain ⟨u, hu_mem, hu_eq⟩ := mem_closure_iff.mp hbot
        (hU_src.fromSpec.base '' W) hopenW ⟨⟨⊥, Ideal.isPrime_bot⟩, hbotW, rfl⟩
      rw [Set.mem_singleton_iff] at hu_eq
      obtain ⟨w, hwW, hfw⟩ := hu_mem
      have heq_w : w = ⟨P, inferInstance⟩ := h_emb.injective (by
        change U_src.ι.base (hU_src.isoSpec.inv.homeomorph w) =
          U_src.ι.base (hU_src.isoSpec.inv.homeomorph ⟨P, inferInstance⟩)
        exact hfw.trans hu_eq)
      exact ⟨⟨P, inferInstance⟩, heq_w ▸ hwW, rfl⟩
    rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus] at hspec
    exact hP_ne (le_bot_iff.mp (SetLike.coe_subset_coe.mp hspec))
  have _ : IsDiscreteValuationRing S_z :=
    (isClosed_and_isDVR_stalk_of_ne_genericPoint C z hz_ne).2
  obtain ⟨e_z, he_z⟩ := isAlgClosed_residueField_equiv C z hz_ne
  let e_κ : S_z →ₐ[Ω] Ω :=
    { toRingHom := e_z.toRingHom.comp (C.toScheme.residue z).hom
      commutes' := fun c => by
        change e_z ((C.toScheme.residue z).hom ((C.toScheme.presheaf.germ U_src z hzU).hom
          (algebraMap Ω B c))) = c
        rw [halg c]
        exact he_z U_src hzU c }
  have hker_κ : RingHom.ker e_κ.toRingHom = IsLocalRing.maximalIdeal S_z := by
    ext s
    rw [RingHom.mem_ker]
    change e_z ((C.toScheme.residue z).hom s) = 0 ↔ s ∈ IsLocalRing.maximalIdeal S_z
    rw [e_z.map_eq_zero_iff]
    exact IsLocalRing.residue_eq_zero_iff _
  exact ⟨hz_ne, e_κ, hker_κ, inferInstance, hU_src.isLocalization_stalk' ⟨P, inferInstance⟩ hzU⟩

private lemma ideal_pow_mem_iff_localization {B : Type u} [CommRing B] (h_rat : B)
    (P : Ideal B) [P.IsMaximal] (d : ℕ) :
    h_rat ∈ P ^ d ↔
    algebraMap B (Localization.AtPrime P) h_rat ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ d := by
  constructor
  · intro hd
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := Localization.AtPrime P) P,
      ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hd
  · intro hloc_mem
    refine Submodule.mem_of_localization_maximal
      (fun Q _ => Localization.AtPrime Q)
      (fun Q _ => Algebra.linearMap B (Localization.AtPrime Q)) _ _ fun Q _ => ?_
    rw [Ideal.localized₀_eq_restrictScalars_map]
    by_cases hPQ : P = Q
    · subst hPQ
      rwa [← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := Localization.AtPrime P) P,
        ← Ideal.map_pow] at hloc_mem
    · have hnot : ¬ (P ≤ Q) := fun hle => hPQ (‹P.IsMaximal›.eq_of_le ‹Q.IsMaximal›.ne_top hle)
      obtain ⟨y, hyP, hyQ⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
      have hu : IsUnit (algebraMap B (Localization.AtPrime Q) y) :=
        IsLocalization.map_units (Localization.AtPrime Q) (⟨y, hyQ⟩ : Q.primeCompl)
      have htop : Ideal.map (algebraMap B (Localization.AtPrime Q)) (P ^ d) = ⊤ := by
        rw [Ideal.map_pow]
        have : (algebraMap B (Localization.AtPrime Q) y) ^ d ∈
            Ideal.map (algebraMap B (Localization.AtPrime Q)) P ^ d :=
          Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hyP) d
        exact Ideal.eq_top_of_isUnit_mem _ this (hu.pow d)
      rw [htop]
      trivial

private lemma ideal_map_prod {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {ι : Type*} (s : Finset ι) (I : ι → Ideal A) :
    Ideal.map f (∏ i ∈ s, I i) = ∏ i ∈ s, Ideal.map f (I i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [Ideal.map_top]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Ideal.map_mul, ih]

set_option backward.isDefEq.respectTransparency false in
private lemma ideal_span_eq_prod_maximal_mult {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {C : SmoothCurve Ω} {U_src : C.toScheme.Opens} (hU_src : IsAffineOpen U_src)
    [Algebra Ω Γ(C.toScheme, U_src)]
    (halg : ∀ c : Ω, algebraMap Ω Γ(C.toScheme, U_src) c =
      (C.str.appLE ⊤ U_src le_top).hom ((Scheme.ΓSpecIso (.of Ω)).inv c))
    (h_rat : Γ(C.toScheme, U_src)) (h_ne0 : h_rat ≠ 0)
    (hno_triple : ∀ (m : Ideal Γ(C.toScheme, U_src)) [m.IsMaximal], h_rat ∉ m ^ 3)
    [Fintype (MaximalSpectrum (Γ(C.toScheme, U_src) ⧸ Ideal.span {h_rat}))] :
    let B := Γ(C.toScheme, U_src)
    let B₀ := B ⧸ Ideal.span {h_rat}
    let m : MaximalSpectrum B₀ → Ideal B := fun I =>
      Ideal.comap (Ideal.Quotient.mk (Ideal.span {h_rat})) I.asIdeal
    let e_mult : MaximalSpectrum B₀ → ℕ :=
      fun I => @ite ℕ (h_rat ∈ m I ^ 2) (Classical.propDecidable _) 2 1
    Ideal.span {h_rat} = ∏ I : MaximalSpectrum B₀, m I ^ e_mult I := by
  intro B B₀ m e_mult
  classical
  have _ : Nontrivial B := ⟨⟨h_rat, 0, h_ne0⟩⟩
  have _ : IsDomain B := isDomain_of_nontrivial_isAffineOpen hU_src
  have hm_max : ∀ I, (m I).IsMaximal := fun I => by
    have hsurj : Function.Surjective
        ((Ideal.Quotient.mk I.asIdeal).comp (Ideal.Quotient.mk (Ideal.span {h_rat}))) :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    let _ : Field (B₀ ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    have hker : RingHom.ker
        ((Ideal.Quotient.mk I.asIdeal).comp (Ideal.Quotient.mk (Ideal.span {h_rat}))) = m I := by
      ext x
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem, m]
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective _ hsurj
  have hm_inj : Function.Injective m := fun I₁ I₂ heq => by
    apply MaximalSpectrum.ext
    have hmap : ∀ I : MaximalSpectrum B₀,
        Ideal.map (Ideal.Quotient.mk (Ideal.span {h_rat})) (m I) = I.asIdeal := fun I =>
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective I.asIdeal
    rw [← hmap I₁, ← hmap I₂, heq]
  have hm_h : ∀ I, h_rat ∈ m I := fun I => by
    change Ideal.Quotient.mk (Ideal.span {h_rat}) h_rat ∈ I.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton h_rat))]
    exact Ideal.zero_mem _
  have hmax_mk : ∀ (Q : Ideal B) [Q.IsMaximal], h_rat ∈ Q →
      ∃ I₀ : MaximalSpectrum B₀, Q = m I₀ := fun Q _ hQ_mem => by
    have hsurj := Ideal.Quotient.mk_surjective (I := Ideal.span {h_rat})
    let _ : Field (B ⧸ Q) := Ideal.Quotient.field Q
    let f_q : B₀ →+* B ⧸ Q := Ideal.Quotient.lift (Ideal.span {h_rat}) (Ideal.Quotient.mk Q)
      fun x hx => by
        obtain ⟨k_x, rfl⟩ := Ideal.mem_span_singleton.mp hx
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Q.mul_mem_right k_x hQ_mem
    have hf_surj : Function.Surjective f_q := fun w => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
      exact ⟨Ideal.Quotient.mk _ b, rfl⟩
    have hker2 : RingHom.ker f_q = Ideal.map (Ideal.Quotient.mk (Ideal.span {h_rat})) Q := by
      ext z_q
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z_q
      rw [RingHom.mem_ker]
      change Ideal.Quotient.mk Q b = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_map_iff_of_surjective _ hsurj]
      constructor
      · intro hb; exact ⟨b, hb, rfl⟩
      · rintro ⟨y, hy, hyb⟩
        have := Ideal.Quotient.eq.mp hyb
        have hle : Ideal.span {h_rat} ≤ Q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hQ_mem)
        exact (show b = y - (y - b) by ring) ▸ Q.sub_mem hy (hle this)
    let I₀ : MaximalSpectrum B₀ :=
      ⟨Ideal.map (Ideal.Quotient.mk (Ideal.span {h_rat})) Q, by
        rw [← hker2]
        exact RingHom.ker_isMaximal_of_surjective f_q hf_surj⟩
    refine ⟨I₀, ?_⟩
    ext x
    change x ∈ Q ↔ Ideal.Quotient.mk (Ideal.span {h_rat}) x ∈
      Ideal.map (Ideal.Quotient.mk (Ideal.span {h_rat})) Q
    rw [Ideal.mem_map_iff_of_surjective _ hsurj]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hdiff : y - x ∈ Ideal.span {h_rat} := Ideal.Quotient.eq.mp hyx
      have hle : Ideal.span {h_rat} ≤ Q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hQ_mem)
      exact (show x = y - (y - x) by ring) ▸ Q.sub_mem hy (hle hdiff)
  apply le_antisymm
  · refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    refine Submodule.mem_of_localization_maximal
      (fun Q _ => Localization.AtPrime Q)
      (fun Q _ => Algebra.linearMap B (Localization.AtPrime Q)) _ _ fun Q _ => ?_
    rw [Ideal.localized₀_eq_restrictScalars_map]
    by_cases hQ_mem : h_rat ∈ Q
    · obtain ⟨I₀, hQ_eq⟩ := hmax_mk Q hQ_mem
      rw [ideal_map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ I₀)]
      have hrest : (∏ I ∈ Finset.univ.erase I₀,
          Ideal.map (algebraMap B (Localization.AtPrime Q)) (m I ^ e_mult I)) = 1 := by
        refine Finset.prod_eq_one fun I hI => ?_
        have hne : m I ≠ Q := fun heq => (Finset.mem_erase.mp hI).1 (hm_inj (heq.trans hQ_eq))
        have hnot : ¬ (m I ≤ Q) := fun hle => hne ((hm_max I).eq_of_le ‹Q.IsMaximal›.ne_top hle)
        obtain ⟨y, hym, hyQ⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
        have hu : IsUnit (algebraMap B (Localization.AtPrime Q) y) :=
          IsLocalization.map_units (Localization.AtPrime Q) (⟨y, hyQ⟩ : Q.primeCompl)
        rw [Ideal.map_pow, Ideal.one_eq_top]
        exact Ideal.eq_top_of_isUnit_mem _
          (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hym) _) (hu.pow _)
      rw [hrest, mul_one, ← hQ_eq, Ideal.map_pow,
        IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := Localization.AtPrime Q) Q]
      exact (ideal_pow_mem_iff_localization h_rat Q (e_mult I₀)).mp (by
        dsimp [e_mult]
        split_ifs with h2
        · exact hQ_eq ▸ h2
        · rw [pow_one]; exact hQ_mem)
    · rw [ideal_map_prod]
      have hprod_one : (∏ I : MaximalSpectrum B₀,
          Ideal.map (algebraMap B (Localization.AtPrime Q)) (m I ^ e_mult I)) = ⊤ := by
        rw [← Ideal.one_eq_top]
        refine Finset.prod_eq_one (M := Ideal (Localization.AtPrime Q)) fun I _ => ?_
        have hne : m I ≠ Q := fun heq => hQ_mem (heq ▸ hm_h I)
        have hnot : ¬ (m I ≤ Q) := fun hle => hne ((hm_max I).eq_of_le ‹Q.IsMaximal›.ne_top hle)
        obtain ⟨y, hym, hyQ⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
        have hu : IsUnit (algebraMap B (Localization.AtPrime Q) y) :=
          IsLocalization.map_units (Localization.AtPrime Q) (⟨y, hyQ⟩ : Q.primeCompl)
        rw [Ideal.map_pow, Ideal.one_eq_top]
        exact Ideal.eq_top_of_isUnit_mem _
          (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hym) _) (hu.pow _)
      rw [hprod_one]
      trivial
  · intro x hx
    refine Submodule.mem_of_localization_maximal
      (fun Q _ => Localization.AtPrime Q)
      (fun Q _ => Algebra.linearMap B (Localization.AtPrime Q)) _ _ fun Q _ => ?_
    rw [Ideal.localized₀_eq_restrictScalars_map]
    by_cases hQ_mem : h_rat ∈ Q
    · have hQ_ne : Q ≠ ⊥ := fun h0 => by
        have hm := hQ_mem; rw [h0] at hm; exact h_ne0 (Ideal.mem_bot.mp hm)
      obtain ⟨hz_ne, _, _, hDVR, hloc_z⟩ :=
        smoothCurve_affine_stalk_dvr_of_maximal hU_src halg Q hQ_ne
      let z := hU_src.fromSpec ⟨Q, inferInstance⟩
      let hzU : z ∈ U_src := (hU_src.isoSpec.inv ⟨Q, inferInstance⟩).2
      let S_z := C.toScheme.presheaf.stalk z
      let _ : Algebra B S_z := C.toScheme.presheaf.algebra_section_stalk ⟨z, hzU⟩
      have _ := hDVR
      have _ := hloc_z
      let eqv_loc : S_z ≃ₐ[B] Localization.AtPrime Q :=
        IsLocalization.algEquiv Q.primeCompl S_z (Localization.AtPrime Q)
      have hx_loc : algebraMap B (Localization.AtPrime Q) x ∈
          Ideal.map (algebraMap B (Localization.AtPrime Q))
            (∏ I : MaximalSpectrum B₀, m I ^ e_mult I) := Ideal.mem_map_of_mem _ hx
      obtain ⟨I₀, hQ_eq⟩ := hmax_mk Q hQ_mem
      have hmap_prod : Ideal.map (algebraMap B (Localization.AtPrime Q))
          (∏ I : MaximalSpectrum B₀, m I ^ e_mult I) =
          (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ^ e_mult I₀ := by
        rw [ideal_map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ I₀)]
        have hrest : (∏ I ∈ Finset.univ.erase I₀,
            Ideal.map (algebraMap B (Localization.AtPrime Q)) (m I ^ e_mult I)) = 1 := by
          refine Finset.prod_eq_one fun I hI => ?_
          have hne : m I ≠ Q := fun heq => (Finset.mem_erase.mp hI).1 (hm_inj (heq.trans hQ_eq))
          have hnot : ¬ (m I ≤ Q) := fun hle => hne ((hm_max I).eq_of_le ‹Q.IsMaximal›.ne_top hle)
          obtain ⟨y, hym, hyQ⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
          have hu : IsUnit (algebraMap B (Localization.AtPrime Q) y) :=
            IsLocalization.map_units (Localization.AtPrime Q) (⟨y, hyQ⟩ : Q.primeCompl)
          rw [Ideal.map_pow, Ideal.one_eq_top]
          exact Ideal.eq_top_of_isUnit_mem _
            (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hym) _) (hu.pow _)
        rw [hrest, mul_one, ← hQ_eq, Ideal.map_pow,
          IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := Localization.AtPrime Q) Q]
      rw [hmap_prod] at hx_loc
      obtain ⟨ϖ_z, hϖ_irr⟩ := IsDiscreteValuationRing.exists_irreducible S_z
      have hϖ_z : IsLocalRing.maximalIdeal S_z = Ideal.span {ϖ_z} :=
        (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ_z).mp hϖ_irr
      have hh_z_ne : algebraMap B S_z h_rat ≠ 0 := fun h0 => h_ne0
        ((IsLocalization.injective (M := Q.primeCompl) S_z
          (fun y hy => mem_nonZeroDivisors_of_ne_zero fun hy0 => hy (hy0.symm ▸ Q.zero_mem)))
          (h0.trans (map_zero _).symm))
      obtain ⟨k, u_z, hh_eq_z⟩ := dvr_eq_unit_mul_pow hϖ_z hh_z_ne
      have hloc_max : IsLocalRing.maximalIdeal (Localization.AtPrime Q) =
          Ideal.span {eqv_loc ϖ_z} := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := Localization.AtPrime Q) Q,
          show Ideal.map (algebraMap B (Localization.AtPrime Q)) Q =
            Ideal.map eqv_loc.toRingHom (Ideal.map (algebraMap B S_z) Q) by
            rw [Ideal.map_map]; congr 1; exact RingHom.ext fun y => (eqv_loc.commutes y).symm,
          IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := S_z) Q, hϖ_z,
          Ideal.map_span, Set.image_singleton]
        rfl
      have hk_ge : e_mult I₀ ≤ k := by
        by_contra hk_lt
        have h_in : algebraMap B (Localization.AtPrime Q) h_rat ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ (k + 1) :=
          (ideal_pow_mem_iff_localization h_rat Q (e_mult I₀)).mp (by
            dsimp [e_mult]; split_ifs with h2
            · exact hQ_eq ▸ h2
            · rw [pow_one]; exact hQ_mem) |> fun hm_e =>
            Ideal.pow_le_pow_right (by omega : k + 1 ≤ e_mult I₀) hm_e
        have h_in_z : algebraMap B S_z h_rat ∈ IsLocalRing.maximalIdeal S_z ^ (k + 1) := by
          rw [hloc_max, Ideal.span_singleton_pow] at h_in
          have heqv_h : eqv_loc (algebraMap B S_z h_rat) =
              algebraMap B (Localization.AtPrime Q) h_rat := eqv_loc.commutes h_rat
          rw [← heqv_h, Ideal.mem_span_singleton] at h_in
          obtain ⟨r_q, hr_q⟩ := h_in
          have hr_z := congrArg eqv_loc.symm hr_q
          rw [eqv_loc.symm_apply_apply, map_mul, map_pow, eqv_loc.symm_apply_apply] at hr_z
          rw [hϖ_z, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
          exact ⟨eqv_loc.symm r_q, hr_z⟩
        rw [hh_eq_z, hϖ_z, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h_in_z
        obtain ⟨r_z, hr_z⟩ := h_in_z
        have hϖk_ne : ϖ_z ^ k ≠ 0 := pow_ne_zero k hϖ_irr.ne_zero
        have heq1 : u_z.1 * ϖ_z ^ k = (ϖ_z * r_z) * ϖ_z ^ k := by
          rw [hr_z, pow_succ']; ring
        have hu_mem : u_z.1 ∈ IsLocalRing.maximalIdeal S_z := by
          rw [mul_right_cancel₀ hϖk_ne heq1, hϖ_z]
          exact Ideal.mem_span_singleton.mpr ⟨r_z, rfl⟩
        exact (IsLocalRing.maximalIdeal.isMaximal S_z).ne_top
          (Ideal.eq_top_of_isUnit_mem _ hu_mem u_z.isUnit)
      have hnot_succ : h_rat ∉ Q ^ (e_mult I₀ + 1) := by
        dsimp [e_mult]
        split_ifs with h2
        · exact hno_triple Q
        · rw [show (1 + 1 : ℕ) = 2 from rfl, hQ_eq]; exact h2
      have hnot_loc : algebraMap B (Localization.AtPrime Q) h_rat ∉
          IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ (e_mult I₀ + 1) :=
        mt (ideal_pow_mem_iff_localization h_rat Q (e_mult I₀ + 1)).mpr hnot_succ
      have hk_le : k ≤ e_mult I₀ := by
        by_contra hk_gt
        have hpow_ge : e_mult I₀ + 1 ≤ k := by omega
        apply hnot_loc
        rw [hloc_max, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        have hh_loc : algebraMap B (Localization.AtPrime Q) h_rat =
            eqv_loc u_z.1 * (eqv_loc ϖ_z) ^ k := by
          have := congrArg eqv_loc hh_eq_z
          simpa [map_mul, map_pow] using this
        refine ⟨eqv_loc u_z.1 * (eqv_loc ϖ_z) ^ (k - (e_mult I₀ + 1)), ?_⟩
        rw [hh_loc]
        calc
          eqv_loc u_z.1 * eqv_loc ϖ_z ^ k
              = eqv_loc u_z.1 * (eqv_loc ϖ_z ^ (e_mult I₀ + 1) *
                  eqv_loc ϖ_z ^ (k - (e_mult I₀ + 1))) := by
                rw [← pow_add, Nat.add_sub_cancel' hpow_ge]
          _ = eqv_loc ϖ_z ^ (e_mult I₀ + 1) *
                (eqv_loc u_z.1 * eqv_loc ϖ_z ^ (k - (e_mult I₀ + 1))) := by ring
      have hk_eq : k = e_mult I₀ := le_antisymm hk_le hk_ge
      have hx_dvd : algebraMap B (Localization.AtPrime Q) h_rat ∣
          algebraMap B (Localization.AtPrime Q) x := by
        rw [hloc_max, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx_loc
        obtain ⟨q_x, hqx⟩ := hx_loc
        have hh_loc : algebraMap B (Localization.AtPrime Q) h_rat =
            eqv_loc u_z.1 * (eqv_loc ϖ_z) ^ e_mult I₀ := by
          have := congrArg eqv_loc hh_eq_z
          rw [← hk_eq]
          simpa [map_mul, map_pow] using this
        have hu_loc : IsUnit (eqv_loc u_z.1) := u_z.isUnit.map eqv_loc.toRingHom
        obtain ⟨u_inv, hu_inv⟩ := hu_loc.exists_left_inv
        rw [hh_loc]
        refine ⟨u_inv * q_x, ?_⟩
        calc
          algebraMap B (Localization.AtPrime Q) x = (eqv_loc ϖ_z) ^ e_mult I₀ * q_x := hqx
          _ = (u_inv * eqv_loc u_z.1) * (eqv_loc ϖ_z) ^ e_mult I₀ * q_x := by
              rw [hu_inv, one_mul]
          _ = (eqv_loc u_z.1 * (eqv_loc ϖ_z) ^ e_mult I₀) * (u_inv * q_x) := by ring
      rw [Ideal.map_span, Set.image_singleton]
      change algebraMap B (Localization.AtPrime Q) x ∈
        Ideal.span {algebraMap B (Localization.AtPrime Q) h_rat}
      rw [Ideal.mem_span_singleton]
      exact hx_dvd
    · have hu : IsUnit (algebraMap B (Localization.AtPrime Q) h_rat) :=
        IsLocalization.map_units (Localization.AtPrime Q) (⟨h_rat, hQ_mem⟩ : Q.primeCompl)
      rw [Ideal.map_span, Set.image_singleton, Ideal.eq_top_of_isUnit_mem _
        (Ideal.subset_span (Set.mem_singleton _)) hu]
      trivial

/-- An algebra equivalence from `L₂` to `S_z ⧸ 𝔪^2` for a DVR `S_z` over `Ω` with residue map
`e_κ : S_z →ₐ[Ω] Ω` gives `finrank Ω L₂ = 2`. -/
private lemma dvr_quot_sq_finrank_of_equiv {Ω L₂ S_z : Type u} [Field Ω]
    [CommRing L₂] [Algebra Ω L₂] [CommRing S_z] [IsDomain S_z] [IsDiscreteValuationRing S_z]
    [Algebra Ω S_z] (e_κ : S_z →ₐ[Ω] Ω)
    (hker_κ : RingHom.ker e_κ.toRingHom = IsLocalRing.maximalIdeal S_z)
    (eB_loc : L₂ ≃ₐ[Ω] S_z ⧸ IsLocalRing.maximalIdeal S_z ^ 2) :
    ∃ (_ : FiniteDimensional Ω L₂), Module.finrank Ω L₂ = 2 := by
  obtain ⟨ϖ_z, hϖ_irr⟩ := IsDiscreteValuationRing.exists_irreducible S_z
  have hϖ_z : IsLocalRing.maximalIdeal S_z = Ideal.span {ϖ_z} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ_z).mp hϖ_irr
  have hϖ_ne : ϖ_z ≠ 0 := hϖ_irr.ne_zero
  have heκ_ϖ : e_κ ϖ_z = 0 := by
    change e_κ.toRingHom ϖ_z = 0
    rw [← RingHom.mem_ker, hker_κ, hϖ_z]; exact Ideal.subset_span rfl
  have hs_div : ∀ s : S_z, ∃ d : S_z, s - algebraMap Ω S_z (e_κ s) = ϖ_z * d := fun s => by
    have hmem_m : s - algebraMap Ω S_z (e_κ s) ∈ IsLocalRing.maximalIdeal S_z := by
      rw [← hker_κ, RingHom.mem_ker]
      change e_κ (s - algebraMap Ω S_z (e_κ s)) = 0
      rw [map_sub, e_κ.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    rw [hϖ_z, Ideal.mem_span_singleton] at hmem_m
    exact hmem_m
  let d_z : S_z → S_z := fun s => Classical.choose (hs_div s)
  have hd_z : ∀ s : S_z, s - algebraMap Ω S_z (e_κ s) = ϖ_z * d_z s :=
    fun s => Classical.choose_spec (hs_div s)
  have hd_one : d_z 1 = 0 := by
    apply mul_left_cancel₀ hϖ_ne; rw [← hd_z 1, map_one, map_one, sub_self, mul_zero]
  have hd_zero : d_z 0 = 0 := by
    apply mul_left_cancel₀ hϖ_ne; rw [← hd_z 0, map_zero, map_zero, sub_self, mul_zero]
  have hd_add : ∀ s₁ s₂, d_z (s₁ + s₂) = d_z s₁ + d_z s₂ := fun s₁ s₂ => by
    apply mul_left_cancel₀ hϖ_ne
    rw [mul_add, ← hd_z s₁, ← hd_z s₂, ← hd_z (s₁ + s₂), map_add, map_add]; ring
  have hd_mul : ∀ s₁ s₂, d_z (s₁ * s₂) =
      algebraMap Ω S_z (e_κ s₁) * d_z s₂ + algebraMap Ω S_z (e_κ s₂) * d_z s₁ +
        ϖ_z * (d_z s₁ * d_z s₂) := fun s₁ s₂ => by
    apply mul_left_cancel₀ hϖ_ne
    have h1 : s₁ = algebraMap Ω S_z (e_κ s₁) + ϖ_z * d_z s₁ := eq_add_of_sub_eq' (hd_z s₁)
    have h2 : s₂ = algebraMap Ω S_z (e_κ s₂) + ϖ_z * d_z s₂ := eq_add_of_sub_eq' (hd_z s₂)
    calc
      ϖ_z * d_z (s₁ * s₂) = s₁ * s₂ - algebraMap Ω S_z (e_κ (s₁ * s₂)) := (hd_z _).symm
      _ = (algebraMap Ω S_z (e_κ s₁) + ϖ_z * d_z s₁) *
            (algebraMap Ω S_z (e_κ s₂) + ϖ_z * d_z s₂) -
            algebraMap Ω S_z (e_κ s₁) * algebraMap Ω S_z (e_κ s₂) := by
          rw [map_mul, map_mul, congrArg₂ (· * ·) h1 h2]
      _ = ϖ_z * (algebraMap Ω S_z (e_κ s₁) * d_z s₂ + algebraMap Ω S_z (e_κ s₂) * d_z s₁ +
            ϖ_z * (d_z s₁ * d_z s₂)) := by ring
  let δ_z : S_z →ₐ[Ω] DualNumber Ω :=
    { toFun := fun s => TrivSqZeroExt.inl (e_κ s) + TrivSqZeroExt.inr (e_κ (d_z s))
      map_one' := by
        ext
        · change e_κ 1 + 0 = 1
          rw [add_zero, map_one]
        · change 0 + e_κ (d_z 1) = 0
          rw [zero_add, hd_one, map_zero]
      map_mul' := fun s₁ s₂ => by
        ext
        · change e_κ (s₁ * s₂) + 0 = (e_κ s₁ + 0) * (e_κ s₂ + 0)
          rw [add_zero, add_zero, add_zero, map_mul]
        · rw [DualNumber.snd_mul]
          change 0 + e_κ (d_z (s₁ * s₂)) =
            (e_κ s₁ + 0) * (0 + e_κ (d_z s₂)) + (0 + e_κ (d_z s₁)) * (e_κ s₂ + 0)
          rw [zero_add, zero_add, zero_add, add_zero, add_zero, hd_mul, map_add, map_add,
            map_mul, map_mul, map_mul, e_κ.commutes, e_κ.commutes, Algebra.algebraMap_self,
            RingHom.id_apply, RingHom.id_apply, heκ_ϖ, zero_mul, add_zero]
          ring
      map_zero' := by
        ext
        · change e_κ 0 + 0 = 0
          rw [add_zero, map_zero]
        · change 0 + e_κ (d_z 0) = 0
          rw [zero_add, hd_zero, map_zero]
      map_add' := fun s₁ s₂ => by
        ext
        · change e_κ (s₁ + s₂) + 0 = (e_κ s₁ + 0) + (e_κ s₂ + 0)
          rw [add_zero, add_zero, add_zero, map_add]
        · change 0 + e_κ (d_z (s₁ + s₂)) = (0 + e_κ (d_z s₁)) + (0 + e_κ (d_z s₂))
          rw [zero_add, zero_add, zero_add, hd_add, map_add]
      commutes' := fun c => by
        have hdc : d_z (algebraMap Ω S_z c) = 0 := by
          apply mul_left_cancel₀ hϖ_ne
          rw [← hd_z _, e_κ.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self, mul_zero]
        rw [TrivSqZeroExt.algebraMap_eq_inl]
        ext
        · change e_κ (algebraMap Ω S_z c) + 0 = c
          rw [add_zero, e_κ.commutes, Algebra.algebraMap_self, RingHom.id_apply]
        · change 0 + e_κ (d_z (algebraMap Ω S_z c)) = 0
          rw [zero_add, hdc, map_zero] }
  have hδz_ϖ : δ_z ϖ_z = TrivSqZeroExt.inr 1 := by
    have hd_ϖ : d_z ϖ_z = 1 := by
      apply mul_left_cancel₀ hϖ_ne; rw [← hd_z ϖ_z, heκ_ϖ, map_zero, sub_zero, mul_one]
    change TrivSqZeroExt.inl (e_κ ϖ_z) + TrivSqZeroExt.inr (e_κ (d_z ϖ_z)) = TrivSqZeroExt.inr 1
    rw [heκ_ϖ, hd_ϖ, map_one, TrivSqZeroExt.inl_zero, zero_add]
  have hδz_surj : Function.Surjective δ_z.toRingHom := fun x => by
    refine ⟨algebraMap Ω S_z x.fst + algebraMap Ω S_z x.snd * ϖ_z, ?_⟩
    change δ_z (algebraMap Ω S_z x.fst + algebraMap Ω S_z x.snd * ϖ_z) = x
    rw [map_add, map_mul, δ_z.commutes, δ_z.commutes, hδz_ϖ, TrivSqZeroExt.algebraMap_eq_inl,
      TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one,
      TrivSqZeroExt.inl_fst_add_inr_snd_eq]
  have hδz_ker : RingHom.ker δ_z.toRingHom = IsLocalRing.maximalIdeal S_z ^ 2 := by
    rw [hϖ_z, Ideal.span_singleton_pow]
    ext s
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro h0
      have hs0 : e_κ s = 0 := by
        have hfst := congrArg TrivSqZeroExt.fst h0
        change e_κ s + 0 = 0 at hfst
        rwa [add_zero] at hfst
      have hd0 : e_κ (d_z s) = 0 := by
        have hsnd := congrArg TrivSqZeroExt.snd h0
        change 0 + e_κ (d_z s) = 0 at hsnd
        rwa [zero_add] at hsnd
      have hd_mem : d_z s ∈ Ideal.span {ϖ_z} := by
        rw [← hϖ_z, ← hker_κ, RingHom.mem_ker]; exact hd0
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hd_mem
      refine ⟨r, ?_⟩
      have hs_eq := hd_z s
      rw [hs0, map_zero, sub_zero, hr] at hs_eq
      rw [hs_eq]; ring
    · rintro ⟨r, rfl⟩
      change δ_z (ϖ_z ^ 2 * r) = 0
      rw [map_mul, map_pow, hδz_ϖ,
        show (TrivSqZeroExt.inr 1 : DualNumber Ω) = DualNumber.eps from rfl,
        DualNumber.eps_pow_two, zero_mul]
  let eS_dual : (S_z ⧸ IsLocalRing.maximalIdeal S_z ^ 2) ≃ₐ[Ω] DualNumber Ω :=
    (Ideal.quotientEquivAlgOfEq Ω hδz_ker.symm).trans
      { toRingEquiv := RingHom.quotientKerEquivOfSurjective hδz_surj
        commutes' := fun c => by
          change RingHom.quotientKerEquivOfSurjective hδz_surj
            (Ideal.Quotient.mk _ (algebraMap Ω S_z c)) = _
          rw [RingHom.quotientKerEquivOfSurjective_apply_mk]; exact δ_z.commutes c }
  let eDual_prod : DualNumber Ω ≃ₗ[Ω] Ω × Ω :=
    { toFun := fun d => (d.fst, d.snd)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      left_inv := fun _ => TrivSqZeroExt.ext (add_zero _) (zero_add _)
      right_inv := fun _ => Prod.ext (add_zero _) (zero_add _) }
  have _ : FiniteDimensional Ω (S_z ⧸ IsLocalRing.maximalIdeal S_z ^ 2) :=
    Module.Finite.equiv (eS_dual.toLinearEquiv.trans eDual_prod).symm
  have _ : FiniteDimensional Ω L₂ :=
    Module.Finite.equiv eB_loc.toLinearEquiv.symm
  refine ⟨‹FiniteDimensional Ω L₂›, ?_⟩
  rw [eB_loc.toLinearEquiv.finrank_eq,
    (eS_dual.toLinearEquiv.trans eDual_prod).finrank_eq,
    Module.finrank_prod, Module.finrank_self]

set_option backward.isDefEq.respectTransparency false in
private lemma dvr_quot_sq_finrank_eq_two {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {C : SmoothCurve Ω} {U_src : C.toScheme.Opens} (hU_src : IsAffineOpen U_src)
    [Algebra Ω Γ(C.toScheme, U_src)]
    (halg : ∀ c : Ω, algebraMap Ω Γ(C.toScheme, U_src) c =
      (C.str.appLE ⊤ U_src le_top).hom ((Scheme.ΓSpecIso (.of Ω)).inv c))
    (Q : Ideal Γ(C.toScheme, U_src)) [Q.IsMaximal] (hQ_ne : Q ≠ ⊥) :
    ∃ (_ : FiniteDimensional Ω (Γ(C.toScheme, U_src) ⧸ Q ^ 2)),
      Module.finrank Ω (Γ(C.toScheme, U_src) ⧸ Q ^ 2) = 2 := by
  let B := Γ(C.toScheme, U_src)
  obtain ⟨_, e_κ, hker_κ, hDVR, hloc_z⟩ :=
    smoothCurve_affine_stalk_dvr_of_maximal hU_src halg Q hQ_ne
  let _ := hDVR
  let z := hU_src.fromSpec ⟨Q, inferInstance⟩
  let hzU : z ∈ U_src := (hU_src.isoSpec.inv ⟨Q, inferInstance⟩).2
  let S_z := C.toScheme.presheaf.stalk z
  let _ : Algebra B S_z := C.toScheme.presheaf.algebra_section_stalk ⟨z, hzU⟩
  let _ : Algebra Ω S_z := ((algebraMap B S_z).comp (algebraMap Ω B)).toAlgebra
  have _ : IsScalarTower Ω B S_z := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ := hloc_z
  let L₂ := B ⧸ Q ^ 2
  let germ_z : B →ₐ[Ω] S_z := Algebra.ofId B S_z |>.restrictScalars Ω
  have h_fwd_ker : Q ^ 2 ≤ RingHom.ker ((Ideal.Quotient.mkₐ Ω
      (IsLocalRing.maximalIdeal S_z ^ 2)).comp germ_z).toRingHom := by
    intro x hx
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal S_z ^ 2) (germ_z x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := S_z) Q,
      ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx
  let fwd_loc : L₂ →ₐ[Ω] S_z ⧸ IsLocalRing.maximalIdeal S_z ^ 2 :=
    Ideal.Quotient.liftₐ (Q ^ 2) ((Ideal.Quotient.mkₐ Ω _).comp germ_z) h_fwd_ker
  have hunit_mk : ∀ s : Q.primeCompl, IsUnit (Ideal.Quotient.mk (Q ^ 2) s.1) := fun s => by
    have hsup : Q ⊔ Ideal.span {s.1} = ⊤ := by
      by_contra hne_top
      have heq := ‹Q.IsMaximal›.eq_of_le hne_top le_sup_left
      have hmem : s.1 ∈ Q ⊔ Ideal.span {s.1} := Ideal.mem_sup_right (Ideal.subset_span rfl)
      rw [← heq] at hmem
      exact s.2 hmem
    have h1_mem : (1 : B) ∈ Q ⊔ Ideal.span {s.1} := by rw [hsup]; trivial
    obtain ⟨a, ha, y, hy, hay⟩ := Submodule.mem_sup.mp h1_mem
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
    have ha2 : (1 - s.1 * r) ^ 2 ∈ Q ^ 2 := by
      have : 1 - s.1 * r = a := by linear_combination -hay
      rw [this]
      exact Ideal.pow_mem_pow ha 2
    refine ⟨⟨Ideal.Quotient.mk (Q ^ 2) s.1,
        Ideal.Quotient.mk (Q ^ 2) (2 * r - s.1 * r ^ 2), ?_, ?_⟩, rfl⟩
    · rw [← map_mul, ← map_one (Ideal.Quotient.mk (Q ^ 2)), Ideal.Quotient.eq]
      rw [show s.1 * (2 * r - s.1 * r ^ 2) - 1 = -((1 - s.1 * r) ^ 2) by ring]
      exact Submodule.neg_mem _ ha2
    · rw [← map_mul, ← map_one (Ideal.Quotient.mk (Q ^ 2)), Ideal.Quotient.eq]
      rw [show (2 * r - s.1 * r ^ 2) * s.1 - 1 = -((1 - s.1 * r) ^ 2) by ring]
      exact Submodule.neg_mem _ ha2
  let loc_ring : S_z →+* L₂ :=
    IsLocalization.lift (M := Q.primeCompl) (S := S_z) hunit_mk
  have hloc_map : ∀ b : B, loc_ring (algebraMap B S_z b) = Ideal.Quotient.mk (Q ^ 2) b :=
    fun b => IsLocalization.lift_eq (M := Q.primeCompl) (S := S_z) hunit_mk b
  let loc_alg : S_z →ₐ[Ω] L₂ :=
    { toRingHom := loc_ring
      commutes' := fun c => by
        change loc_ring (algebraMap B S_z (algebraMap Ω B c)) =
          Ideal.Quotient.mk (Q ^ 2) (algebraMap Ω B c)
        rw [hloc_map] }
  have hloc_ker : IsLocalRing.maximalIdeal S_z ^ 2 ≤ RingHom.ker loc_alg.toRingHom := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := S_z) Q,
      ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change loc_ring (algebraMap B S_z x) = 0
    rw [hloc_map, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  let bwd_loc : S_z ⧸ IsLocalRing.maximalIdeal S_z ^ 2 →ₐ[Ω] L₂ :=
    Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal S_z ^ 2) loc_alg hloc_ker
  let eB_loc : L₂ ≃ₐ[Ω] S_z ⧸ IsLocalRing.maximalIdeal S_z ^ 2 :=
    AlgEquiv.ofAlgHom fwd_loc bwd_loc
      (by
        apply AlgHom.ext; intro q
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
        obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl s
        have hb_u : IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal S_z ^ 2)
            (algebraMap B S_z b.1)) := by
          have h1 := IsLocalization.map_units S_z b
          exact h1.map (Ideal.Quotient.mk _)
        apply hb_u.mul_right_cancel
        have hb_id : fwd_loc (bwd_loc (Ideal.Quotient.mk (IsLocalRing.maximalIdeal S_z ^ 2)
            (algebraMap B S_z b.1))) =
            Ideal.Quotient.mk (IsLocalRing.maximalIdeal S_z ^ 2) (algebraMap B S_z b.1) := by
          change fwd_loc (loc_ring (algebraMap B S_z b.1)) = _
          rw [hloc_map]; rfl
        have h1 : (fwd_loc.comp bwd_loc) (Ideal.Quotient.mk _ (IsLocalization.mk' S_z a b)) *
            Ideal.Quotient.mk _ (algebraMap B S_z b.1) =
            fwd_loc (bwd_loc (Ideal.Quotient.mk _ (IsLocalization.mk' S_z a b *
              algebraMap B S_z b.1))) := by
          conv_lhs =>
            rhs
            rw [← hb_id]
          change fwd_loc (bwd_loc (Ideal.Quotient.mk _ (IsLocalization.mk' S_z a b))) *
              fwd_loc (bwd_loc (Ideal.Quotient.mk _ (algebraMap B S_z b.1))) = _
          rw [← map_mul, ← map_mul, ← map_mul]
        have h2 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal S_z ^ 2)
            (IsLocalization.mk' S_z a b) *
            Ideal.Quotient.mk _ (algebraMap B S_z b.1) =
            Ideal.Quotient.mk _ (algebraMap B S_z a) := by
          rw [← map_mul, IsLocalization.mk'_spec S_z a b]
        rw [h1, IsLocalization.mk'_spec S_z a b, AlgHom.id_apply, h2]
        change fwd_loc (loc_alg (algebraMap B S_z a)) = _
        change fwd_loc (loc_ring (algebraMap B S_z a)) = _
        rw [hloc_map]; rfl)
      (by
        apply AlgHom.ext; intro q
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
        change bwd_loc (Ideal.Quotient.mk _ (algebraMap B S_z b)) = Ideal.Quotient.mk _ b
        change loc_alg (algebraMap B S_z b) = _
        exact hloc_map b)
  exact dvr_quot_sq_finrank_of_equiv e_κ hker_κ eB_loc

set_option backward.isDefEq.respectTransparency false in
private lemma isSimplyBranchedAtGeomPoint_of_ramification_bound {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] {C : SmoothCurve Ω} (π : CurveCover Ω C (projectiveLine Ω))
    (gp : GeomPoint (projectiveLine Ω).toScheme)
    (hy_ne : gp.toHom default ≠ genericPoint (projectiveLine Ω).toScheme)
    (hyV : gp.toHom default ∈ projectiveSpaceOver.standardChart 1 (Spec (.of Ω)) 0)
    (U_src : C.toScheme.Opens)
    (hpre_U : π.toHom ⁻¹ᵁ projectiveSpaceOver.standardChart 1 (Spec (.of Ω)) 0 = U_src)
    (hU_src : IsAffineOpen U_src)
    (hfib_nonempty : ∀ (c_Ω : Ω),
      let P1 := projectiveLine Ω
      let V₀ := projectiveSpaceOver.standardChart 1 (Spec (.of Ω)) 0
      let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of Ω)))
      let r₀₁ : Γ(P1.toScheme, V₀) :=
        resO (nvOpen_pullbackCoordSection (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of Ω))) 0).ge
          (ratio t₀_proj.coord 0 1)
      let _ : Algebra Ω Γ(P1.toScheme, V₀) :=
        ((P1.str.appLE ⊤ V₀ le_top).hom.comp (Scheme.ΓSpecIso (.of Ω)).inv.hom).toAlgebra
      let _ : Algebra Ω Γ(C.toScheme, U_src) :=
        ((C.str.appLE ⊤ U_src le_top).hom.comp (Scheme.ΓSpecIso (.of Ω)).inv.hom).toAlgebra
      let h_rat : Γ(C.toScheme, U_src) :=
        (π.toHom.appLE V₀ U_src hpre_U.ge) (r₀₁ - algebraMap Ω Γ(P1.toScheme, V₀) c_Ω)
      h_rat ≠ 0 ∧
      (∀ (m : Ideal Γ(C.toScheme, U_src)) [m.IsMaximal], h_rat ∉ m ^ 3) ∧
      (∀ (m₁ m₂ : Ideal Γ(C.toScheme, U_src)) [m₁.IsMaximal] [m₂.IsMaximal],
        m₁ ≠ m₂ → ¬ (h_rat ∈ m₁ ^ 2 ∧ h_rat ∈ m₂ ^ 2))) :
    π.isEtaleAtGeomPoint gp ∨ π.isSimplyBranchedAt gp := by
  classical
  let P1 := projectiveLine Ω
  let V₀ : P1.toScheme.Opens := projectiveSpaceOver.standardChart 1 (Spec (.of Ω)) 0
  let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of Ω)))
  have hpre_V₀ : V₀ = nvCover t₀_proj.coord 0 :=
    (nvOpen_pullbackCoordSection (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of Ω))) 0).symm
  let r₀₁ : Γ(P1.toScheme, V₀) := resO hpre_V₀.le (ratio t₀_proj.coord 0 1)
  let R_V := Γ(P1.toScheme, V₀)
  let B := Γ(C.toScheme, U_src)
  let _ : Algebra Ω R_V :=
    ((P1.str.appLE ⊤ V₀ le_top).hom.comp (Scheme.ΓSpecIso (.of Ω)).inv.hom).toAlgebra
  let _ : Algebra Ω B :=
    ((C.str.appLE ⊤ U_src le_top).hom.comp (Scheme.ΓSpecIso (.of Ω)).inv.hom).toAlgebra
  let e₀_P1 : ULift.{u} (Fin 1) ≃ {a : Fin 2 // a ≠ 0} := Equiv.ulift.trans (finSuccAboveEquiv 0)
  have _ : IsAffine V₀.toScheme :=
    IsAffine.of_isIso (projectiveSpaceOver.standardChartIso 1 0 e₀_P1 (Spec (.of Ω))).inv
  let hV₀ : IsAffineOpen V₀ := ‹IsAffine V₀.toScheme›
  let y_pt := gp.toHom default
  obtain ⟨c_Ω, hc_res, _, hc_prime⟩ :=
    projectiveLine_ratio_uniformizer (i := 0) (j := 1) (by decide) y_pt hyV hy_ne
  let u_ring : R_V := r₀₁ - algebraMap Ω R_V c_Ω
  have hV_prime : (hV₀.primeIdealOf ⟨y_pt, hyV⟩).asIdeal = Ideal.span {u_ring} := hc_prime hV₀
  obtain ⟨h_ne0, hno_triple, hno_bitangent⟩ := hfib_nonempty c_Ω
  let h_rat : B := (π.toHom.appLE V₀ U_src hpre_U.ge) u_ring
  let α_gp : Ω →+* gp.field :=
    (Scheme.ΓSpecIso (.of gp.field)).hom.hom.comp
      ((gp.toHom ≫ P1.str).appTop.hom.comp (Scheme.ΓSpecIso (.of Ω)).inv.hom)
  let _ : Algebra Ω gp.field := α_gp.toAlgebra
  have hgp_pre : gp.toHom ⁻¹ᵁ V₀ = ⊤ :=
    eq_top_iff.mpr fun w _ => by
      have hw : w = default := Subsingleton.elim w default
      rw [hw]; exact hyV
  let φ_V : R_V →+* gp.field :=
    (Scheme.ΓSpecIso (.of gp.field)).hom.hom.comp (gp.toHom.appLE V₀ ⊤ hgp_pre.ge).hom
  let _ : Algebra R_V gp.field := φ_V.toAlgebra
  let β_V : R_V →+* B := (π.toHom.appLE V₀ U_src hpre_U.ge).hom
  let _ : Algebra R_V B := β_V.toAlgebra
  have hβ_Ω : ∀ ω : Ω, β_V (algebraMap Ω R_V ω) = algebraMap Ω B ω := fun ω => by
    have hcomp := π.toHom.appLE_comp_appLE P1.str ⊤ V₀ U_src le_top hpre_U.ge
    have hcongr := congrArg (fun g : C.toScheme ⟶ Spec (.of Ω) => g.appLE ⊤ U_src le_top) π.over
    rw [hcongr] at hcomp
    exact congrArg (fun f : Γ(Spec (.of Ω), ⊤) ⟶ Γ(C.toScheme, U_src) =>
      f ((Scheme.ΓSpecIso (.of Ω)).inv ω)) hcomp
  have hφ_Ω : ∀ ω : Ω, φ_V (algebraMap Ω R_V ω) = algebraMap Ω gp.field ω := fun ω => by
    have hcomp := gp.toHom.appLE_comp_appLE P1.str ⊤ V₀ ⊤ le_top hgp_pre.ge
    have htop_eq : (gp.toHom ≫ P1.str).appLE ⊤ ⊤ le_rfl = (gp.toHom ≫ P1.str).appTop :=
      SimplyBranched.Padic.appLE_top_top_eq _ le_rfl
    rw [htop_eq] at hcomp
    exact congrArg (fun f : Γ(Spec (.of Ω), ⊤) ⟶ Γ(Spec (.of gp.field), ⊤) =>
      (Scheme.ΓSpecIso (.of gp.field)).hom (f ((Scheme.ΓSpecIso (.of Ω)).inv ω))) hcomp
  have hφ_u : φ_V u_ring = 0 := by
    have hc_res_u : IsLocalRing.residue (P1.toScheme.presheaf.stalk y_pt)
        ((P1.toScheme.presheaf.germ V₀ y_pt hyV).hom u_ring) = 0 := hc_res
    have happ0 := projOne_gp_appLE_eq_zero_of_residue_eq_zero gp hyV hgp_pre u_ring hc_res_u
    change (Scheme.ΓSpecIso (.of gp.field)).hom ((gp.toHom.appLE V₀ ⊤ hgp_pre.ge) u_ring) = 0
    rw [happ0, map_zero]
  obtain ⟨e_P1, he_P1⟩ := isAlgClosed_residueField_equiv P1 y_pt hy_ne
  let q_V : R_V →ₐ[Ω] Ω :=
    { toRingHom := (e_P1.toRingHom.comp (P1.toScheme.residue y_pt).hom).comp
        (P1.toScheme.presheaf.germ V₀ y_pt hyV).hom
      commutes' := fun c => he_P1 V₀ hyV c }
  have hqV_ker : RingHom.ker q_V.toRingHom = Ideal.span {u_ring} := by
    rw [← hV_prime]
    ext r
    rw [RingHom.mem_ker]
    change e_P1 ((P1.toScheme.residue y_pt).hom
      ((P1.toScheme.presheaf.germ V₀ y_pt hyV).hom r)) = 0 ↔
      r ∈ (hV₀.primeIdealOf ⟨y_pt, hyV⟩).asIdeal
    rw [e_P1.map_eq_zero_iff]
    let _ : Algebra R_V (P1.toScheme.presheaf.stalk y_pt) :=
      P1.toScheme.presheaf.algebra_section_stalk ⟨y_pt, hyV⟩
    have hloc := hV₀.isLocalization_stalk ⟨y_pt, hyV⟩
    have _ := hloc
    have hres_iff : (P1.toScheme.residue y_pt).hom
        ((P1.toScheme.presheaf.germ V₀ y_pt hyV).hom r) = 0 ↔
        (P1.toScheme.presheaf.germ V₀ y_pt hyV).hom r ∈
          IsLocalRing.maximalIdeal (P1.toScheme.presheaf.stalk y_pt) :=
      IsLocalRing.residue_eq_zero_iff _
    constructor
    · intro hr
      rw [hres_iff] at hr
      by_contra hnot
      have hu : IsUnit ((P1.toScheme.presheaf.germ V₀ y_pt hyV).hom r) :=
        IsLocalization.map_units (P1.toScheme.presheaf.stalk y_pt)
          (⟨r, hnot⟩ : (hV₀.primeIdealOf ⟨y_pt, hyV⟩).asIdeal.primeCompl)
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ hr hu)
    · intro hr
      rw [hres_iff,
        ← IsLocalization.AtPrime.map_eq_maximalIdeal
          (Rₚ := P1.toScheme.presheaf.stalk y_pt) (hV₀.primeIdealOf ⟨y_pt, hyV⟩).asIdeal]
      exact Ideal.mem_map_of_mem _ hr
  have hφ_factor : ∀ r : R_V, φ_V r = algebraMap Ω gp.field (q_V r) := fun r => by
    have hdiff : r - algebraMap Ω R_V (q_V r) ∈ Ideal.span {u_ring} := by
      rw [← hqV_ker, RingHom.mem_ker, map_sub]
      change q_V r - q_V (algebraMap Ω R_V (q_V r)) = 0
      rw [q_V.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    obtain ⟨k_r, hk_r⟩ := Ideal.mem_span_singleton.mp hdiff
    have h0 : φ_V (r - algebraMap Ω R_V (q_V r)) = 0 := by
      rw [hk_r, map_mul, hφ_u, zero_mul]
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, hφ_Ω]
  let _ := geomFibreSectionsAlgebra π.toHom gp
  obtain ⟨eSec_RV⟩ :=
    geomFibre_tensor_algEquiv π gp V₀ hyV hgp_pre U_src hpre_U hU_src hV₀ rfl rfl
  let B₀ := B ⧸ Ideal.span {h_rat}
  obtain ⟨eSec_Ω⟩ :=
    tensor_quot_algEquiv u_ring q_V hqV_ker hβ_Ω hφ_Ω hφ_u hφ_factor
  have hfin_BV : Module.Finite R_V B := by
    let B_pre := Γ(C.toScheme, π.toHom ⁻¹ᵁ V₀)
    let _ : Algebra R_V B_pre := (π.toHom.app V₀).hom.toAlgebra
    have _ : Module.Finite R_V B_pre := RingHom.finite_algebraMap.mp (π.toHom.finite_app V₀ hV₀)
    let e_pre : B_pre ≃ₗ[R_V] B :=
      { toFun := (C.toScheme.presheaf.map (homOfLE hpre_U.ge).op).hom
        map_add' := fun x y => map_add _ x y
        map_smul' := fun r x => by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          congr 1
        invFun := (C.toScheme.presheaf.map (homOfLE hpre_U.le).op).hom
        left_inv := fun x => by
          change (C.toScheme.presheaf.map (homOfLE hpre_U.ge).op ≫
            C.toScheme.presheaf.map (homOfLE hpre_U.le).op).hom x = x
          rw [← Functor.map_comp, ← op_comp,
            Subsingleton.elim (homOfLE hpre_U.le ≫ homOfLE hpre_U.ge) (𝟙 _),
            op_id, CategoryTheory.Functor.map_id]; rfl
        right_inv := fun y => by
          change (C.toScheme.presheaf.map (homOfLE hpre_U.le).op ≫
            C.toScheme.presheaf.map (homOfLE hpre_U.ge).op).hom y = y
          rw [← Functor.map_comp, ← op_comp,
            Subsingleton.elim (homOfLE hpre_U.ge ≫ homOfLE hpre_U.le) (𝟙 _),
            op_id, CategoryTheory.Functor.map_id]; rfl }
    exact Module.Finite.equiv e_pre
  have hfin_B0 : FiniteDimensional Ω B₀ := by
    have _ := hfin_BV
    obtain ⟨S_gen, hS_gen⟩ := Module.Finite.fg_top (R := R_V) (M := B)
    refine ⟨⟨S_gen.image (Ideal.Quotient.mk (Ideal.span {h_rat})), eq_top_iff.mpr fun q hq => ?_⟩⟩
    clear hq
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hb : b ∈ Submodule.span R_V (S_gen : Set B) := hS_gen.symm ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem y hy =>
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
    | zero => rw [map_zero]; exact zero_mem _
    | add u₁ u₂ _ _ hu₁ hu₂ => rw [map_add]; exact add_mem hu₁ hu₂
    | smul r u _ hu =>
      rw [Algebra.smul_def, map_mul]
      have hdiff : r - algebraMap Ω R_V (q_V r) ∈ Ideal.span {u_ring} := by
        rw [← hqV_ker, RingHom.mem_ker, map_sub]
        change q_V r - q_V (algebraMap Ω R_V (q_V r)) = 0
        rw [q_V.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      obtain ⟨k_r, hk_r⟩ := Ideal.mem_span_singleton.mp hdiff
      have hmem_B : β_V r - algebraMap Ω B (q_V r) ∈ Ideal.span {h_rat} := by
        have := congrArg β_V hk_r
        rw [map_sub, hβ_Ω, map_mul] at this
        rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
      have hmk : Ideal.Quotient.mk (Ideal.span {h_rat}) (algebraMap R_V B r) =
          algebraMap Ω B₀ (q_V r) := Ideal.Quotient.eq.mpr hmem_B
      rw [hmk, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hu
  have _ : IsArtinianRing B₀ := isArtinian_of_tower Ω inferInstance
  let _ : Fintype (MaximalSpectrum B₀) := Fintype.ofFinite _
  let m : MaximalSpectrum B₀ → Ideal B := fun I =>
    Ideal.comap (Ideal.Quotient.mk (Ideal.span {h_rat})) I.asIdeal
  have hm_max : ∀ I, (m I).IsMaximal := fun I => by
    have hsurj : Function.Surjective
        ((Ideal.Quotient.mk I.asIdeal).comp (Ideal.Quotient.mk (Ideal.span {h_rat}))) :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    let _ : Field (B₀ ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    have hker : RingHom.ker
        ((Ideal.Quotient.mk I.asIdeal).comp (Ideal.Quotient.mk (Ideal.span {h_rat}))) = m I := by
      ext x
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem, m]
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective _ hsurj
  have hm_inj : Function.Injective m := fun I₁ I₂ heq => by
    apply MaximalSpectrum.ext
    have hmap : ∀ I : MaximalSpectrum B₀,
        Ideal.map (Ideal.Quotient.mk (Ideal.span {h_rat})) (m I) = I.asIdeal := fun I =>
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective I.asIdeal
    rw [← hmap I₁, ← hmap I₂, heq]
  have hm_h : ∀ I, h_rat ∈ m I := fun I => by
    change Ideal.Quotient.mk (Ideal.span {h_rat}) h_rat ∈ I.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton h_rat))]
    exact Ideal.zero_mem _
  let e_mult : MaximalSpectrum B₀ → ℕ := fun I => if h_rat ∈ m I ^ 2 then 2 else 1
  have he_mult_pos : ∀ I, 1 ≤ e_mult I := fun I => by dsimp [e_mult]; split_ifs <;> omega
  have he_mult_val : ∀ I, e_mult I = 1 ∨ e_mult I = 2 := fun I => by
    dsimp [e_mult]; split_ifs <;> [right; left] <;> rfl
  have he_mult_uniq : ∀ I₁ I₂, I₁ ≠ I₂ → e_mult I₁ = 2 → e_mult I₂ = 1 := fun I₁ I₂ hne h1 => by
    have hm1 : h_rat ∈ m I₁ ^ 2 := by
      dsimp [e_mult] at h1; split_ifs at h1 with hmem
      · exact hmem
      · omega
    dsimp [e_mult]
    split_ifs with hm2
    · exact absurd ⟨hm1, hm2⟩ (hno_bitangent (m I₁) (m I₂) (fun h => hne (hm_inj h)))
    · rfl
  have hSpan_eq_prod : Ideal.span {h_rat} = ∏ I : MaximalSpectrum B₀, m I ^ e_mult I :=
    ideal_span_eq_prod_maximal_mult hU_src (fun _ => rfl) h_rat h_ne0 hno_triple
  have hpair_cop : Pairwise (Function.onFun IsCoprime fun I : MaximalSpectrum B₀ => m I ^ e_mult I) := by
    intro I₁ I₂ hne
    have hm_ne : m I₁ ≠ m I₂ := fun h => hne (hm_inj h)
    have hsup : m I₁ ⊔ m I₂ = ⊤ := by
      by_contra hnot
      have h1 : m I₁ ≤ m I₁ ⊔ m I₂ := le_sup_left
      have h2 : m I₂ ≤ m I₁ ⊔ m I₂ := le_sup_right
      have heq1 : m I₁ = m I₁ ⊔ m I₂ := (hm_max I₁).eq_of_le hnot h1
      have heq2 : m I₂ = m I₁ ⊔ m I₂ := (hm_max I₂).eq_of_le hnot h2
      exact hm_ne (heq1.trans heq2.symm)
    exact (Ideal.isCoprime_iff_sup_eq.mpr hsup).pow
  have hSpan_eq_iInf : Ideal.span {h_rat} = ⨅ I : MaximalSpectrum B₀, m I ^ e_mult I := by
    conv_lhs => rw [hSpan_eq_prod]
    have hprod := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
      (J := fun I : MaximalSpectrum B₀ => m I ^ e_mult I) (fun I₁ _ I₂ _ hne => hpair_cop hne)
    simpa using hprod
  let L : MaximalSpectrum B₀ → Type u := fun I => B ⧸ m I ^ e_mult I
  let eB0_pi : B₀ ≃ₐ[Ω] ∀ I : MaximalSpectrum B₀, L I :=
    (Ideal.quotientEquivAlgOfEq Ω hSpan_eq_iInf).trans
      { toRingEquiv := Ideal.quotientInfRingEquivPiQuotient
          (fun I : MaximalSpectrum B₀ => m I ^ e_mult I) hpair_cop
        commutes' := fun _ => rfl }
  have hL_props : ∀ I : MaximalSpectrum B₀,
      ∃ (_ : FiniteDimensional Ω (L I)), Module.finrank Ω (L I) = e_mult I := fun I => by
    rcases he_mult_val I with he1 | he2
    · let eL : L I ≃ₐ[Ω] B ⧸ m I := Ideal.quotientEquivAlgOfEq Ω (by rw [he1, pow_one])
      let g_quot : B₀ →ₐ[Ω] B ⧸ m I := Ideal.Quotient.liftₐ (Ideal.span {h_rat})
        (Ideal.Quotient.mkₐ Ω (m I)) fun x hx => by
          obtain ⟨k_x, rfl⟩ := Ideal.mem_span_singleton.mp hx
          change Ideal.Quotient.mk (m I) (h_rat * k_x) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact (m I).mul_mem_right _ (hm_h I)
      have hg_surj : Function.Surjective g_quot := fun w => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
        exact ⟨Ideal.Quotient.mk _ b, rfl⟩
      have _ : Field (B ⧸ m I) := Ideal.Quotient.field (m I)
      have _ : FiniteDimensional Ω (B ⧸ m I) := Module.Finite.of_surjective g_quot.toLinearMap hg_surj
      have _ : Algebra.IsIntegral Ω (B ⧸ m I) := Algebra.IsIntegral.of_finite Ω (B ⧸ m I)
      let eΩ : Ω ≃ₐ[Ω] B ⧸ m I :=
        AlgEquiv.ofBijective (Algebra.ofId Ω (B ⧸ m I))
          (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Ω) (K := B ⧸ m I))
      have _ : FiniteDimensional Ω (L I) := Module.Finite.equiv (eL.trans eΩ.symm).toLinearEquiv.symm
      refine ⟨‹FiniteDimensional Ω (L I)›, ?_⟩
      rw [(eL.trans eΩ.symm).toLinearEquiv.finrank_eq, Module.finrank_self, he1]
    · have hm_ne_bot : m I ≠ ⊥ := fun h0 => by
        have hm := hm_h I; rw [h0] at hm; exact h_ne0 (Ideal.mem_bot.mp hm)
      let _ : (m I).IsMaximal := hm_max I
      obtain ⟨hfin_2, hrank_2⟩ :=
        dvr_quot_sq_finrank_eq_two hU_src (fun _ => rfl) (m I) hm_ne_bot
      let _ := hfin_2
      let eL : L I ≃ₐ[Ω] B ⧸ m I ^ 2 := Ideal.quotientEquivAlgOfEq Ω (by rw [he2])
      have _ : FiniteDimensional Ω (L I) := Module.Finite.equiv eL.toLinearEquiv.symm
      refine ⟨‹FiniteDimensional Ω (L I)›, ?_⟩
      rw [eL.toLinearEquiv.finrank_eq, hrank_2, he2]
  have hF_local : ∀ I : MaximalSpectrum B₀,
      IsLocalRing (gp.field ⊗[Ω] L I) ∧
        Module.finrank gp.field (gp.field ⊗[Ω] L I) = e_mult I := fun I => by
    let _ : FiniteDimensional Ω (L I) := (hL_props I).choose
    let 𝔪 : Ideal (L I) := Ideal.map (Ideal.Quotient.mk (m I ^ e_mult I)) (m I)
    have h𝔪_max : 𝔪.IsMaximal := by
      let f_q : L I →+* B ⧸ m I := Ideal.Quotient.lift (m I ^ e_mult I) (Ideal.Quotient.mk (m I))
        fun x hx => by
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.pow_le_self (Nat.pos_iff_ne_zero.mp (he_mult_pos I)) hx
      have hf_surj : Function.Surjective f_q := fun w => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
        exact ⟨Ideal.Quotient.mk _ b, rfl⟩
      let _ : Field (B ⧸ m I) := Ideal.Quotient.field (m I)
      have hker : RingHom.ker f_q = 𝔪 := by
        ext q
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [RingHom.mem_ker]
        change Ideal.Quotient.mk (m I) b = 0 ↔ _
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
        constructor
        · intro hb; exact ⟨b, hb, rfl⟩
        · rintro ⟨y, hy, hyb⟩
          have hdiff := Ideal.Quotient.eq.mp hyb
          have hle := Ideal.pow_le_self (R := B) (I := m I) (n := e_mult I)
            (Nat.pos_iff_ne_zero.mp (he_mult_pos I))
          exact (show b = y - (y - b) by ring) ▸ (m I).sub_mem hy (hle hdiff)
      rw [← hker]
      exact RingHom.ker_isMaximal_of_surjective f_q hf_surj
    have h𝔪_pow : 𝔪 ^ e_mult I = ⊥ := by
      rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker (I := m I ^ e_mult I)]
    have _ : 𝔪.IsMaximal := h𝔪_max
    obtain ⟨_, hloc, _, hfin⟩ :=
      CurveCover.artinianLocal_tensor_localRing (Ω := Ω) (Ω' := gp.field) 𝔪 h𝔪_pow
    exact ⟨hloc, hfin.trans (hL_props I).choose_spec⟩
  let eB0_ten : (gp.field ⊗[Ω] B₀) ≃ₐ[gp.field] gp.field ⊗[Ω] (∀ I : MaximalSpectrum B₀, L I) :=
    { toRingEquiv := (Algebra.TensorProduct.congr (AlgEquiv.refl (R := Ω) (A₁ := gp.field)) eB0_pi).toRingEquiv
      commutes' := fun c => by
        change (Algebra.TensorProduct.congr (AlgEquiv.refl (R := Ω) (A₁ := gp.field)) eB0_pi)
          (c ⊗ₜ[Ω] (1 : B₀)) = c ⊗ₜ[Ω] (1 : ∀ I, L I)
        simp }
  let ePi_ten : (gp.field ⊗[Ω] (∀ I : MaximalSpectrum B₀, L I)) ≃ₐ[gp.field]
      ∀ I : MaximalSpectrum B₀, gp.field ⊗[Ω] L I :=
    Algebra.TensorProduct.piRight Ω gp.field gp.field L
  let eTotal : Γ(geomFibre π.toHom gp, ⊤) ≃ₐ[gp.field]
      ∀ I : MaximalSpectrum B₀, gp.field ⊗[Ω] L I :=
    (eSec_RV.trans eSec_Ω).trans (eB0_ten.trans ePi_ten)
  let _ : ∀ I : MaximalSpectrum B₀, IsLocalRing (gp.field ⊗[Ω] L I) := fun I => (hF_local I).1
  let eMax : MaximalSpectrum Γ(geomFibre π.toHom gp, ⊤) ≃
      MaximalSpectrum (∀ I : MaximalSpectrum B₀, gp.field ⊗[Ω] L I) :=
    { toFun := fun I =>
        ⟨Ideal.comap eTotal.symm.toRingHom I.asIdeal, by
          let _ : Field (Γ(geomFibre π.toHom gp, ⊤) ⧸ I.asIdeal) :=
            Ideal.Quotient.field I.asIdeal
          have hsurj : Function.Surjective
              ((Ideal.Quotient.mk I.asIdeal).comp eTotal.symm.toRingHom) :=
            Ideal.Quotient.mk_surjective.comp eTotal.symm.surjective
          have hker : RingHom.ker ((Ideal.Quotient.mk I.asIdeal).comp eTotal.symm.toRingHom) =
              Ideal.comap eTotal.symm.toRingHom I.asIdeal :=
            Ideal.ext fun x => by
              rw [RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
                Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]
          rw [← hker]
          exact RingHom.ker_isMaximal_of_surjective _ hsurj⟩
      invFun := fun J =>
        ⟨Ideal.comap eTotal.toRingHom J.asIdeal, by
          let _ : Field ((∀ I, gp.field ⊗[Ω] L I) ⧸ J.asIdeal) :=
            Ideal.Quotient.field J.asIdeal
          have hsurj : Function.Surjective
              ((Ideal.Quotient.mk J.asIdeal).comp eTotal.toRingHom) :=
            Ideal.Quotient.mk_surjective.comp eTotal.surjective
          have hker : RingHom.ker ((Ideal.Quotient.mk J.asIdeal).comp eTotal.toRingHom) =
              Ideal.comap eTotal.toRingHom J.asIdeal :=
            Ideal.ext fun x => by
              rw [RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
                Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]
          rw [← hker]
          exact RingHom.ker_isMaximal_of_surjective _ hsurj⟩
      left_inv := fun I => MaximalSpectrum.ext (Ideal.ext fun x => by simp)
      right_inv := fun J => MaximalSpectrum.ext (Ideal.ext fun x => by simp) }
  let ePts : π.fibrePts gp ≃ MaximalSpectrum B₀ :=
    ((π.fibrePtsEquivMaximalSpectrum gp).trans eMax).trans
      (maximalSpectrumPiEquiv (fun I => gp.field ⊗[Ω] L I))
  have hcard_pts : Nat.card (π.fibrePts gp) = Fintype.card (MaximalSpectrum B₀) := by
    rw [Nat.card_congr ePts, Nat.card_eq_fintype_card]
  let _ : ∀ I : MaximalSpectrum B₀, Module.Finite gp.field (gp.field ⊗[Ω] L I) :=
    fun I => Module.finite_of_finrank_pos (by rw [(hF_local I).2]; exact he_mult_pos I)
  have hdeg_eq : π.deg = ∑ I : MaximalSpectrum B₀, e_mult I := by
    rw [← π.finrank_geomFibre_eq_deg gp, eTotal.toLinearEquiv.finrank_eq,
      Module.finrank_pi_fintype gp.field]
    refine Finset.sum_congr rfl fun I _ => (hF_local I).2
  have hdeg_le : π.deg - 1 ≤ Nat.card (π.fibrePts gp) := by
    rw [hcard_pts, hdeg_eq]
    by_cases h2 : ∃ I₀ : MaximalSpectrum B₀, e_mult I₀ = 2
    · obtain ⟨I₀, hI₀⟩ := h2
      rw [← Finset.add_sum_erase Finset.univ e_mult (Finset.mem_univ I₀), hI₀]
      have hrest : (∑ I ∈ Finset.univ.erase I₀, e_mult I) = Fintype.card (MaximalSpectrum B₀) - 1 := by
        calc
          (∑ I ∈ Finset.univ.erase I₀, e_mult I) = ∑ _I ∈ Finset.univ.erase I₀, 1 :=
            Finset.sum_congr rfl fun I hI => he_mult_uniq I₀ I (Finset.mem_erase.mp hI).1.symm hI₀
          _ = (Finset.univ.erase I₀).card := by simp
          _ = Fintype.card (MaximalSpectrum B₀) - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ I₀), Finset.card_univ]
      have hpos_card : 1 ≤ Fintype.card (MaximalSpectrum B₀) :=
        Fintype.card_pos_iff.mpr ⟨I₀⟩
      omega
    · push Not at h2
      have hall1 : ∀ I : MaximalSpectrum B₀, e_mult I = 1 := fun I =>
        (he_mult_val I).resolve_right (h2 I)
      have hsum : (∑ I : MaximalSpectrum B₀, e_mult I) = Fintype.card (MaximalSpectrum B₀) := by
        calc
          (∑ I : MaximalSpectrum B₀, e_mult I) = ∑ _I : MaximalSpectrum B₀, 1 :=
            Finset.sum_congr rfl fun I _ => hall1 I
          _ = Fintype.card (MaximalSpectrum B₀) := by simp
      rw [hsum]
      omega
  let _ : Fintype (π.fibrePts gp) := Fintype.ofEquiv _ ePts.symm
  have hsum_ram := π.sum_ramificationIdx_eq_deg gp
  have h1_le : ∀ x : π.fibrePts gp, 1 ≤ π.ramificationIdx gp x :=
    fun x => π.one_le_ramificationIdx gp x
  let excess : π.fibrePts gp → ℕ := fun x => π.ramificationIdx gp x - 1
  have hsum_excess : (∑ x : π.fibrePts gp, excess x) + Fintype.card (π.fibrePts gp) = π.deg := by
    calc
      (∑ x : π.fibrePts gp, excess x) + Fintype.card (π.fibrePts gp)
          = (∑ x : π.fibrePts gp, excess x) + ∑ _x : π.fibrePts gp, 1 := by simp
      _ = ∑ x : π.fibrePts gp, (excess x + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ x : π.fibrePts gp, π.ramificationIdx gp x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp [excess]; have := h1_le x; omega
      _ = π.deg := hsum_ram
  rw [Nat.card_eq_fintype_card] at hdeg_le
  have hex_le1 : (∑ x : π.fibrePts gp, excess x) ≤ 1 := by omega
  by_cases hex0 : (∑ x : π.fibrePts gp, excess x) = 0
  · left
    intro x
    have hx0 : excess x = 0 :=
      (Finset.sum_eq_zero_iff.mp hex0) x (Finset.mem_univ x)
    have := h1_le x
    dsimp [excess] at hx0
    omega
  · right
    have hex1 : (∑ x : π.fibrePts gp, excess x) = 1 := by omega
    have hex_ne : ∃ x₀ : π.fibrePts gp, excess x₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hex0 (Finset.sum_eq_zero fun x _ => hnone x)
    obtain ⟨x₀, hx₀⟩ := hex_ne
    rw [← Finset.add_sum_erase Finset.univ excess (Finset.mem_univ x₀)] at hex1
    have hx0_1 : excess x₀ = 1 := by omega
    have hrest0 : (∑ x ∈ Finset.univ.erase x₀, excess x) = 0 := by omega
    have hx0_ram : π.ramificationIdx gp x₀ = 2 := by
      have := h1_le x₀; dsimp [excess] at hx0_1; omega
    have hrest_ram : ∀ x : π.fibrePts gp, x ≠ x₀ → π.ramificationIdx gp x = 1 := fun x hx => by
      have hx0' : excess x = 0 :=
        (Finset.sum_eq_zero_iff.mp hrest0) x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
      have := h1_le x
      dsimp [excess] at hx0'
      omega
    refine ⟨⟨x₀, hx0_ram, fun x hx => by
      by_contra hne
      have h1 := hrest_ram x hne
      omega⟩, fun x => ?_⟩
    by_cases hxx₀ : x = x₀
    · right; rw [hxx₀]; exact hx0_ram
    · left; exact hrest_ram x hxx₀

private lemma generatesStalks_of_iso {X : Scheme.{u}} {M₁ M₂ : X.Modules}
    (φ : M₁ ≅ M₂) {ι : Type*} [Fintype ι] {s₁ : ι → Γ(M₁, ⊤)} {s₂ : ι → Γ(M₂, ⊤)}
    (hs₁ : GeneratesStalks s₁)
    (hs_eq : ∀ i : ι, (φ.hom.val.app (op ⊤)) (s₁ i) = s₂ i) :
    GeneratesStalks s₂ := by
  classical
  intro x w
  obtain ⟨U, hxU, m₂, rfl⟩ := M₂.presheaf.exists_germ_eq w
  let m₁ : Γ(M₁, U) := (φ.inv.val.app (op U)) m₂
  obtain ⟨t, r, hr_eq⟩ := hs₁ x ((M₁.presheaf.germ U x hxU).hom m₁)
  have hex_sec : ∀ S : Finset ι,
      ∃ (V : X.Opens) (hVU : V ≤ U) (hxV : x ∈ V) (r_sec : ι → Γ(X, V)),
        ∀ i ∈ S, (X.presheaf.germ V x hxV).hom (r_sec i) = r i := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨U, le_rfl, hxU, fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert i S' hi ih =>
      obtain ⟨V₁, hV1U, hxV1, r_sec1, hr1⟩ := ih
      obtain ⟨V₂, hV2_le, hxV2, ri_sec, hri⟩ := X.presheaf.exists_le_germ_eq (r i) hxV1
      refine ⟨V₂, hV2_le.trans hV1U, hxV2,
        fun j => if j = i then ri_sec else X.presheaf.map (homOfLE hV2_le).op (r_sec1 j), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjS'
      · simp [hri]
      · have hji : j ≠ i := fun heq => hi (heq ▸ hjS')
        simp only [ite_eq_right hji]
        rw [← ConcreteCategory.comp_apply, X.presheaf.germ_res]
        exact hr1 j hjS'
  obtain ⟨V, hVU, hxV, r_sec, hr_sec⟩ := hex_sec t
  have hgerm_eq : (M₁.presheaf.germ U x hxU).hom m₁ =
      (M₁.presheaf.germ V x hxV).hom (∑ i ∈ t, r_sec i • resT V (s₁ i)) := by
    rw [hr_eq, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Scheme.Modules.germ_smul, hr_sec i hi]
    change r i • (M₁.presheaf.Γgerm x).hom (s₁ i) =
      r i • (M₁.presheaf.germ V x hxV).hom (M₁.presheaf.map (homOfLE le_top).op (s₁ i))
    rw [M₁.presheaf.Γgerm_res_apply]
  obtain ⟨W, hxW, iWU, iWV, hW_eq⟩ := M₁.presheaf.germ_eq x hxU hxV m₁
    (∑ i ∈ t, r_sec i • resT V (s₁ i)) hgerm_eq
  have hφ_app : (φ.hom.app W) (M₁.presheaf.map iWU.op m₁) =
      M₂.presheaf.map iWU.op m₂ := by
    have hnat := NatTrans.naturality φ.hom.mapPresheaf iWU.op
    have h1 := congrArg (fun f : Γ(M₁, U) ⟶ Γ(M₂, W) => f m₁) hnat
    have h2 : (φ.hom.app U) m₁ = m₂ := by
      dsimp [m₁]
      change (φ.inv.app U ≫ φ.hom.app U) m₂ = m₂
      rw [← Scheme.Modules.Hom.comp_app, φ.inv_hom_id, Scheme.Modules.Hom.id_app]
      rfl
    change (φ.hom.app W) (M₁.presheaf.map iWU.op m₁) = M₂.presheaf.map iWU.op ((φ.hom.app U) m₁) at h1
    rw [h2] at h1
    exact h1
  have hφ_rhs : (φ.hom.app W)
      (M₁.presheaf.map iWV.op (∑ i ∈ t, r_sec i • resT V (s₁ i))) =
      ∑ i ∈ t, (X.presheaf.map iWV.op (r_sec i)) • resT W (s₂ i) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [M₁.map_smul iWV (r_sec i) (resT V (s₁ i)), Scheme.Modules.Hom.app_smul]
    congr 1
    have hres_s1 : M₁.presheaf.map iWV.op (resT V (s₁ i)) = resT W (s₁ i) := by
      dsimp [resT]
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [hres_s1]
    have hnat := congrArg (fun f : Γ(M₁, ⊤) ⟶ Γ(M₂, W) => f (s₁ i))
      (NatTrans.naturality φ.hom.mapPresheaf (homOfLE (le_top : W ≤ ⊤)).op)
    change (φ.hom.app W) (resT W (s₁ i)) = resT W ((φ.hom.app ⊤) (s₁ i)) at hnat
    have hs_eq' : (φ.hom.app ⊤) (s₁ i) = s₂ i := hs_eq i
    rw [hnat, hs_eq']
  have hW_eq2 := congrArg (φ.hom.app W) hW_eq
  rw [hφ_app, hφ_rhs] at hW_eq2
  refine ⟨t, r, ?_⟩
  have hgw := congrArg (M₂.presheaf.germ W x hxW).hom hW_eq2
  rw [← ConcreteCategory.comp_apply, M₂.presheaf.germ_res] at hgw
  rw [hgw, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Scheme.Modules.germ_smul, ← ConcreteCategory.comp_apply, X.presheaf.germ_res, hr_sec i hi]
  change r i • (M₂.presheaf.germ W x hxW).hom (M₂.presheaf.map (homOfLE le_top).op (s₂ i)) =
    r i • (M₂.presheaf.Γgerm x).hom (s₂ i)
  rw [M₂.presheaf.Γgerm_res_apply]

private lemma pullback_obj_iso_of_eq {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂)
    (F : Y.Modules) :
    ∃ iso : (Scheme.Modules.pullback f₁).obj F ≅ (Scheme.Modules.pullback f₂).obj F,
      ∀ s : Γ(F, ⊤), (iso.hom.val.app (op ⊤)) (pullbackGlobalSections f₁ F s) =
        pullbackGlobalSections f₂ F s := by
  subst h
  exact ⟨Iso.refl _, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- An affine open `U₀ ⊆ C₀` pulls back along `Spec Ω ⟶ Spec k₀` to an affine open whose
coordinate ring is `Ω ⊗[k₀] Γ(C₀, U₀)`. -/
private lemma tensorAffineOpenAlgEquiv {k₀ Ω : Type u} [Field k₀] [Field Ω] [Algebra k₀ Ω]
    {C₀ : SmoothCurve k₀} {U₀ : C₀.toScheme.Opens} (hU₀ : IsAffineOpen U₀) :
    let φ_Ω : Spec (.of Ω) ⟶ Spec (.of k₀) := Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))
    let CΩ := C₀.baseChange Ω
    let q_C : CΩ.toScheme ⟶ C₀.toScheme := pullback.snd φ_Ω C₀.str
    let U₀_Ω : CΩ.toScheme.Opens := q_C ⁻¹ᵁ U₀
    let A₀ := Γ(C₀.toScheme, U₀)
    let _ : Algebra k₀ A₀ :=
      ((C₀.str.appLE ⊤ U₀ le_top).hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom).toAlgebra
    let _ : Algebra Ω Γ(CΩ.toScheme, U₀_Ω) :=
      ((CΩ.str.appLE ⊤ U₀_Ω le_top).hom.comp (Scheme.ΓSpecIso (.of Ω)).inv.hom).toAlgebra
    ∃ eA : Ω ⊗[k₀] A₀ ≃ₐ[Ω] Γ(CΩ.toScheme, U₀_Ω),
      ∀ (ω : Ω) (f : A₀),
        eA (ω ⊗ₜ[k₀] f) = algebraMap Ω Γ(CΩ.toScheme, U₀_Ω) ω * q_C.appLE U₀ U₀_Ω le_rfl f := by
  intro φ_Ω CΩ q_C U₀_Ω A₀ _ _
  let _ : Algebra k₀ Γ(CΩ.toScheme, U₀_Ω) :=
    ((algebraMap Ω Γ(CΩ.toScheme, U₀_Ω)).comp (algebraMap k₀ Ω)).toAlgebra
  have _ : IsScalarTower k₀ Ω Γ(CΩ.toScheme, U₀_Ω) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsAffineHom q_C :=
    MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsAffineHom φ_Ω))
  have hU₀_Ω : IsAffineOpen U₀_Ω := hU₀.preimage q_C
  let φ_A0 : A₀ →ₐ[k₀] Γ(CΩ.toScheme, U₀_Ω) :=
    { toRingHom := (q_C.appLE U₀ U₀_Ω le_rfl).hom
      commutes' := fun c => by
        have hcomp1 := q_C.appLE_comp_appLE C₀.str ⊤ U₀ U₀_Ω le_top le_rfl
        have hpb : q_C ≫ C₀.str = CΩ.str ≫ φ_Ω := pullback.condition.symm
        have hcongr : (q_C ≫ C₀.str).appLE ⊤ U₀_Ω le_top =
            (CΩ.str ≫ φ_Ω).appLE ⊤ U₀_Ω le_top :=
          congrArg (fun g : CΩ.toScheme ⟶ Spec (.of k₀) => g.appLE ⊤ U₀_Ω le_top) hpb
        have hcomp2 := (CΩ.str.appLE_comp_appLE φ_Ω ⊤ ⊤ U₀_Ω le_top le_top).symm
        rw [SimplyBranched.Padic.appLE_top_top_eq] at hcomp2
        have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k₀ Ω))
        have htot : (Scheme.ΓSpecIso (.of k₀)).inv ≫ C₀.str.appLE ⊤ U₀ le_top ≫
              q_C.appLE U₀ U₀_Ω le_rfl =
            CommRingCat.ofHom (algebraMap k₀ Ω) ≫ (Scheme.ΓSpecIso (.of Ω)).inv ≫
              CΩ.str.appLE ⊤ U₀_Ω le_top := by
          rw [hcomp1, hcongr, hcomp2, ← Category.assoc, ← hnat, Category.assoc]
        exact congrArg (fun f : CommRingCat.of k₀ ⟶ Γ(CΩ.toScheme, U₀_Ω) => f c) htot }
  let Φ : Ω ⊗[k₀] A₀ →ₐ[Ω] Γ(CΩ.toScheme, U₀_Ω) :=
    Algebra.TensorProduct.lift (Algebra.ofId Ω Γ(CΩ.toScheme, U₀_Ω)) φ_A0
      (fun _ _ => mul_comm _ _)
  let q_U0 : U₀_Ω.toScheme ⟶ U₀.toScheme :=
    IsOpenImmersion.lift U₀.ι (U₀_Ω.ι ≫ q_C) (by
      rintro _ ⟨w, rfl⟩
      exact ⟨⟨q_C w.1, w.2⟩, rfl⟩)
  have hq_U0 : q_U0 ≫ U₀.ι = U₀_Ω.ι ≫ q_C := IsOpenImmersion.lift_fac _ _ _
  let toCΩ : Limits.pullback φ_Ω (U₀.ι ≫ C₀.str) ⟶ CΩ.toScheme :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ U₀.ι)
      (by rw [Category.assoc, pullback.condition])
  let hom_U0 : U₀_Ω.toScheme ⟶ Limits.pullback φ_Ω (U₀.ι ≫ C₀.str) :=
    pullback.lift (U₀_Ω.ι ≫ CΩ.str) q_U0 (by
      rw [Category.assoc, ← Category.assoc q_U0, hq_U0, Category.assoc,
        ← pullback.condition, ← Category.assoc]; rfl)
  have hhom_fst : hom_U0 ≫ pullback.fst φ_Ω (U₀.ι ≫ C₀.str) = U₀_Ω.ι ≫ CΩ.str :=
    pullback.lift_fst _ _ _
  have hhom_snd : hom_U0 ≫ pullback.snd φ_Ω (U₀.ι ≫ C₀.str) = q_U0 :=
    pullback.lift_snd _ _ _
  let inv_U0 : Limits.pullback φ_Ω (U₀.ι ≫ C₀.str) ⟶ U₀_Ω.toScheme :=
    IsOpenImmersion.lift U₀_Ω.ι toCΩ (by
      rintro _ ⟨w, rfl⟩
      refine ⟨⟨toCΩ w, ?_⟩, rfl⟩
      change q_C (toCΩ w) ∈ U₀
      have hsnd : (toCΩ ≫ q_C) w = (pullback.snd _ _ ≫ U₀.ι) w := by
        rw [pullback.lift_snd]
      change (toCΩ ≫ q_C) w ∈ U₀
      rw [hsnd]
      exact (pullback.snd φ_Ω (U₀.ι ≫ C₀.str) w).2)
  have hinv_U0 : inv_U0 ≫ U₀_Ω.ι = toCΩ := IsOpenImmersion.lift_fac _ _ _
  let eU₀_pb : U₀_Ω.toScheme ≅ Limits.pullback φ_Ω (U₀.ι ≫ C₀.str) :=
    { hom := hom_U0
      inv := inv_U0
      hom_inv_id := by
        apply (cancel_mono U₀_Ω.ι).mp
        rw [Category.assoc hom_U0 inv_U0 U₀_Ω.ι, hinv_U0, Category.id_comp]
        apply pullback.hom_ext
        · rw [Category.assoc hom_U0 toCΩ (pullback.fst φ_Ω C₀.str),
            show toCΩ ≫ pullback.fst φ_Ω C₀.str =
              pullback.fst φ_Ω (U₀.ι ≫ C₀.str) from by dsimp [toCΩ]; rw [pullback.lift_fst],
            hhom_fst]
          rfl
        · rw [Category.assoc hom_U0 toCΩ (pullback.snd φ_Ω C₀.str),
            show toCΩ ≫ pullback.snd φ_Ω C₀.str =
              pullback.snd φ_Ω (U₀.ι ≫ C₀.str) ≫ U₀.ι from by
              dsimp [toCΩ]; rw [pullback.lift_snd],
            ← Category.assoc, hhom_snd, hq_U0]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, hhom_fst, ← Category.assoc, hinv_U0, Category.id_comp]
          change toCΩ ≫ pullback.fst φ_Ω C₀.str = _
          dsimp [toCΩ]
          rw [pullback.lift_fst]
        · apply (cancel_mono U₀.ι).mp
          rw [Category.id_comp, Category.assoc, Category.assoc]
          conv_lhs =>
            rhs
            rw [← Category.assoc, hhom_snd, hq_U0]
          rw [← Category.assoc, hinv_U0]
          change toCΩ ≫ pullback.snd φ_Ω C₀.str = _
          dsimp [toCΩ]
          rw [pullback.lift_snd] }
  have hU0_str : hU₀.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ A₀)) =
      U₀.ι ≫ C₀.str := by
    have hsm := IsAffineOpen.SpecMap_appLE_fromSpec C₀.str (isAffineOpen_top (Spec (.of k₀)))
      hU₀ le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp,
      IsAffineOpen.fromSpec, Category.assoc] at hsm
    have hsm' := congrArg (fun f => hU₀.isoSpec.hom ≫ f) hsm.symm
    rw [Iso.hom_inv_id_assoc] at hsm'
    exact hsm'.symm
  let eU₀_spec : Limits.pullback φ_Ω (U₀.ι ≫ C₀.str) ≅
      Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω)))
        (Spec.map (CommRingCat.ofHom (algebraMap k₀ A₀))) :=
    { hom := pullback.map φ_Ω (U₀.ι ≫ C₀.str)
        (Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω)))
        (Spec.map (CommRingCat.ofHom (algebraMap k₀ A₀)))
        (𝟙 _) hU₀.isoSpec.hom (𝟙 _) (by rw [Category.id_comp, Category.comp_id])
        (by rw [Category.comp_id, hU0_str])
      inv := pullback.map (Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω)))
        (Spec.map (CommRingCat.ofHom (algebraMap k₀ A₀)))
        φ_Ω (U₀.ι ≫ C₀.str)
        (𝟙 _) hU₀.isoSpec.inv (𝟙 _) (by rw [Category.id_comp, Category.comp_id])
        (by rw [Category.comp_id, ← hU0_str, Iso.inv_hom_id_assoc])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let eU₀ : U₀_Ω.toScheme ≅ Spec (.of (Ω ⊗[k₀] A₀)) :=
    eU₀_pb.trans (eU₀_spec.trans (pullbackSpecIso k₀ Ω A₀))
  let eSpec : Spec (.of Γ(CΩ.toScheme, U₀_Ω)) ≅ Spec (.of (Ω ⊗[k₀] A₀)) :=
    hU₀_Ω.isoSpec.symm.trans eU₀
  have heSpec : Spec.map (CommRingCat.ofHom Φ.toRingHom) = eSpec.hom := by
    apply (cancel_mono (pullbackSpecIso k₀ Ω A₀).inv).mp
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSpecIso_inv_fst' k₀ Ω A₀, ← Spec.map_comp]
      have hlhs : CommRingCat.ofHom (algebraMap Ω (Ω ⊗[k₀] A₀)) ≫ CommRingCat.ofHom Φ.toRingHom =
          CommRingCat.ofHom (algebraMap Ω Γ(CΩ.toScheme, U₀_Ω)) :=
        CommRingCat.hom_ext (RingHom.ext Φ.commutes)
      rw [hlhs]
      have hrhs : (eSpec.hom ≫ (pullbackSpecIso k₀ Ω A₀).inv) ≫ pullback.fst _ _ =
          hU₀_Ω.fromSpec ≫ CΩ.str := by
        dsimp [eSpec, eU₀]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        dsimp [eU₀_spec, eU₀_pb, hom_U0]
        simp only [pullback.lift_fst, Category.comp_id]
        rfl
      rw [hrhs]
      have hsm := IsAffineOpen.SpecMap_appLE_fromSpec CΩ.str (isAffineOpen_top (Spec (.of Ω)))
        hU₀_Ω le_top
      rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at hsm
      exact hsm
    · rw [Category.assoc, pullbackSpecIso_inv_snd k₀ Ω A₀, ← Spec.map_comp]
      have hlhs : CommRingCat.ofHom
            ((Algebra.TensorProduct.includeRight (R := k₀) (A := Ω) (B := A₀) :
                A₀ →ₐ[k₀] Ω ⊗[k₀] A₀) : A₀ →+* Ω ⊗[k₀] A₀) ≫
            CommRingCat.ofHom Φ.toRingHom =
          q_C.appLE U₀ U₀_Ω le_rfl :=
        CommRingCat.hom_ext (RingHom.ext fun f => by
          change Φ ((1 : Ω) ⊗ₜ[k₀] f) = q_C.appLE U₀ U₀_Ω le_rfl f
          dsimp [Φ, φ_A0]
          rw [map_one, one_mul])
      rw [hlhs]
      have hrhs : (eSpec.hom ≫ (pullbackSpecIso k₀ Ω A₀).inv) ≫ pullback.snd _ _ =
          hU₀_Ω.isoSpec.inv ≫ q_U0 ≫ hU₀.isoSpec.hom := by
        dsimp [eSpec, eU₀]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        dsimp [eU₀_spec, eU₀_pb, hom_U0]
        simp only [pullback.lift_snd, pullback.lift_snd_assoc]
      rw [hrhs]
      have hsm := IsAffineOpen.SpecMap_appLE_fromSpec q_C hU₀ hU₀_Ω le_rfl
      rw [IsAffineOpen.fromSpec, IsAffineOpen.fromSpec, Category.assoc, ← hq_U0] at hsm
      have h1 : hU₀_Ω.isoSpec.inv ≫ q_U0 =
          Spec.map (q_C.appLE U₀ U₀_Ω le_rfl) ≫ hU₀.isoSpec.inv := by
        apply (cancel_mono U₀.ι).mp
        rw [Category.assoc, Category.assoc]
        exact hsm.symm
      have h2 := (Iso.eq_comp_inv hU₀.isoSpec).mp h1
      rw [Category.assoc] at h2
      exact h2.symm
  let iso_appTop : Γ(Spec (.of (Ω ⊗[k₀] A₀)), ⊤) ≅ Γ(Spec (.of Γ(CΩ.toScheme, U₀_Ω)), ⊤) :=
    { hom := eSpec.hom.appTop
      inv := eSpec.inv.appTop
      hom_inv_id := by
        rw [← Scheme.Hom.comp_appTop, eSpec.inv_hom_id]
        rfl
      inv_hom_id := by
        rw [← Scheme.Hom.comp_appTop, eSpec.hom_inv_id]
        rfl }
  let iso_ring : CommRingCat.of (Ω ⊗[k₀] A₀) ≅ CommRingCat.of Γ(CΩ.toScheme, U₀_Ω) :=
    (Scheme.ΓSpecIso (.of (Ω ⊗[k₀] A₀))).symm ≪≫ iso_appTop ≪≫
      Scheme.ΓSpecIso (.of Γ(CΩ.toScheme, U₀_Ω))
  have hiso_hom : iso_ring.hom = CommRingCat.ofHom Φ.toRingHom := by
    dsimp [iso_ring, iso_appTop]
    rw [heSpec.symm, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rfl
  have hΦ_bij : Function.Bijective Φ := by
    change Function.Bijective (CommRingCat.ofHom Φ.toRingHom)
    rw [← hiso_hom]
    exact iso_ring.commRingCatIsoToRingEquiv.bijective
  refine ⟨AlgEquiv.ofBijective Φ hΦ_bij, fun ω f => ?_⟩
  change Φ (ω ⊗ₜ[k₀] f) = _
  rfl

private lemma pullbackGlobalSections_smul {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (r : Γ(Y, ⊤)) (u : Γ(M, ⊤)) :
    pullbackGlobalSections f M (r • u) = f.appTop r • pullbackGlobalSections f M u := by
  rw [Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection,
    ← Stacks.AlgebraicGeometry.ProjChartRatioPullback.pullbackSectionHom_top f M (r • u),
    pullbackSectionHom_smul,
    Stacks.AlgebraicGeometry.ProjChartRatioPullback.pullbackSectionHom_top f M u,
    ← Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection,
    SimplyBranched.Padic.appLE_top_top_eq]

private lemma pullbackSectionHom_resTop {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (U : Y.Opens) {V : X.Opens} {hVU : V ≤ f ⁻¹ᵁ U} (t : Γ(M, ⊤)) :
    pullbackSectionHom f M U V hVU (resT U t) = resT V (pullbackGlobalSections f M t) := by
  dsimp [resT, resM]
  have htop_top : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤ := le_top.trans_eq (by simp)
  have hV_top : V ≤ f ⁻¹ᵁ ⊤ := le_top.trans_eq (by simp)
  rw [Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection,
    ← Stacks.AlgebraicGeometry.ProjChartRatioPullback.pullbackSectionHom_top f M t,
    Stacks.AlgebraicGeometry.ProjChartRatioPullback.map_pullbackSectionHom f M ⊤ ⊤ V
      (homOfLE le_top) htop_top hV_top t,
    ← pullbackSectionHom_map f M ⊤ U le_top V hVU hV_top t]
  rfl

private lemma fiber_section_ne_zero {k₀ Ω : Type u} [Field k₀] [Field Ω] [Algebra k₀ Ω]
    {r : ℕ} (hr : 2 ≤ r) {A₀ : Type u} [CommRing A₀] [Algebra k₀ A₀]
    (x : Fin (r + 1) → A₀) (hx0 : x 0 = 1) (hx_indep : LinearIndependent k₀ x)
    (a_Ω : Fin (r + 1) → Ω) (ha_indep : AlgebraicIndependent k₀ a_Ω) (c_Ω : Ω) :
    (∑ a : Fin (r + 1), a_Ω a ⊗ₜ[k₀] x a) - c_Ω ⊗ₜ[k₀] (1 : A₀) ≠ 0 := by
  classical
  let S_span : Submodule k₀ A₀ := Submodule.span k₀ (Set.range x)
  let b_span : Module.Basis (Fin (r + 1)) k₀ S_span := Module.Basis.span hx_indep
  obtain ⟨T_compl, hcompl⟩ := Submodule.exists_isCompl S_span
  let proj_span : A₀ →ₗ[k₀] S_span := Submodule.projectionOnto S_span T_compl hcompl
  let i₁ : Fin (r + 1) := ⟨1, by omega⟩
  let ℓ : A₀ →ₗ[k₀] k₀ := (b_span.coord i₁).comp proj_span
  have hℓ : ∀ a : Fin (r + 1), ℓ (x a) = if a = i₁ then 1 else 0 := fun a => by
    have haS : x a ∈ S_span := Submodule.subset_span ⟨a, rfl⟩
    have hproj : proj_span (x a) = ⟨x a, haS⟩ :=
      Submodule.projectionOnto_apply_left hcompl ⟨x a, haS⟩
    have hbx : (⟨x a, haS⟩ : S_span) = b_span a := (Module.Basis.span_apply hx_indep a).symm
    calc
      ℓ (x a) = b_span.coord i₁ (proj_span (x a)) := rfl
      _ = b_span.coord i₁ ⟨x a, haS⟩ := by rw [hproj]
      _ = b_span.coord i₁ (b_span a) := by rw [hbx]
      _ = (b_span.repr (b_span a)) i₁ := b_span.coord_apply i₁ (b_span a)
      _ = if a = i₁ then 1 else 0 := by convert b_span.repr_self_apply a i₁
  have hℓ1 : ℓ 1 = 0 := by
    have h10 : (0 : Fin (r + 1)) ≠ i₁ := by simp [i₁, Fin.ext_iff]
    rw [← hx0, hℓ 0, ite_eq_right h10]
  let F_ℓ : Ω ⊗[k₀] A₀ →ₗ[k₀] Ω :=
    (TensorProduct.rid k₀ Ω).toLinearMap.comp (LinearMap.lTensor Ω ℓ)
  have hF_tmul : ∀ (ω : Ω) (f : A₀), F_ℓ (ω ⊗ₜ[k₀] f) = algebraMap k₀ Ω (ℓ f) * ω :=
    fun ω f => by
      dsimp [F_ℓ]
      rw [LinearMap.comp_apply]
      exact Algebra.smul_def (ℓ f) ω
  have hF_val : F_ℓ ((∑ a : Fin (r + 1), a_Ω a ⊗ₜ[k₀] x a) - c_Ω ⊗ₜ[k₀] (1 : A₀)) = a_Ω i₁ := by
    rw [map_sub, map_sum, hF_tmul c_Ω 1, hℓ1, map_zero, zero_mul, sub_zero]
    rw [Finset.sum_eq_single i₁]
    · simp only [hF_tmul, hℓ, ↓reduceIte, map_one, one_mul]
    · intro a _ ha
      rw [hF_tmul, hℓ a, ite_eq_right ha, map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i₁) h
  intro h0
  rw [h0, map_zero] at hF_val
  exact ha_indep.ne_zero i₁ hF_val.symm

set_option backward.isDefEq.respectTransparency false in
private lemma exists_nonvanishing_outside_U0 {k₀ Ω : Type u}
    [Field k₀] [IsAlgClosed k₀] [Field Ω] [Algebra k₀ Ω] {r : ℕ}
    (emb₀ : NonDegenerateCurveEmbedding k₀ r)
    (b : Fin (r + 1) → Γ(emb₀.bundle, ⊤))
    (hgen_U0 : genericPoint emb₀.curve.toScheme ∈ nvOpen emb₀.bundle (b 0))
    (hsimple_zero : ∀ z : emb₀.curve.toScheme, z ∉ nvOpen emb₀.bundle (b 0) →
      ∃ (j₀ : Fin (r + 1)) (V_z : emb₀.curve.toScheme.Opens) (hV_z : z ∈ V_z)
        (hV_le : V_z ≤ nvOpen emb₀.bundle (b j₀)),
        IsDiscreteValuationRing (emb₀.curve.toScheme.presheaf.stalk z) ∧
        IsLocalRing.maximalIdeal (emb₀.curve.toScheme.presheaf.stalk z) =
          Ideal.span (Singleton.singleton ((emb₀.curve.toScheme.presheaf.germ V_z z hV_z).hom
            (div (b j₀) hV_le (resT V_z (b 0))))))
    (a_Ω : Fin (r + 1) → Ω) (ha_indep : AlgebraicIndependent k₀ a_Ω) :
    let C₀ := emb₀.curve
    let L₀ := emb₀.bundle
    let U₀ := nvOpen L₀ (b 0)
    let φ_Ω : Spec (.of Ω) ⟶ Spec (.of k₀) := Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))
    let emb₀Ω := emb₀.baseChange Ω
    let CΩ := emb₀Ω.curve
    let LΩ := emb₀Ω.bundle
    let q_C : CΩ.toScheme ⟶ C₀.toScheme := pullback.snd φ_Ω C₀.str
    let b_Ω : Fin (r + 1) → Γ(LΩ, ⊤) := fun a => pullbackGlobalSections q_C L₀ (b a)
    let s₁ : Γ(LΩ, ⊤) :=
      ∑ i : Fin (r + 1), NonDegenerateCurveEmbedding.scalarOfHom CΩ.str (a_Ω i) • b_Ω i
    ∀ z : CΩ.toScheme, z ∉ q_C ⁻¹ᵁ U₀ →
      ∃ (j₀ : Fin (r + 1)) (V_z : C₀.toScheme.Opens) (hz₀V : q_C z ∈ V_z)
        (hV_le : V_z ≤ nvOpen L₀ (b j₀)) (u_factor : Γ(CΩ.toScheme, q_C ⁻¹ᵁ V_z)),
        q_C z ≠ genericPoint C₀.toScheme ∧
        IsLocalRing.maximalIdeal (C₀.toScheme.presheaf.stalk (q_C z)) =
          Ideal.span (Singleton.singleton ((C₀.toScheme.presheaf.germ V_z (q_C z) hz₀V).hom
            (div (b j₀) hV_le (resT V_z (b 0))))) ∧
        resT (q_C ⁻¹ᵁ V_z) s₁ = u_factor • resT (q_C ⁻¹ᵁ V_z) (b_Ω j₀) ∧
        IsUnit ((CΩ.toScheme.presheaf.germ (q_C ⁻¹ᵁ V_z) z hz₀V).hom u_factor) ∧
        z ∈ nvOpen LΩ s₁ := by
  classical
  intro C₀ L₀ U₀ φ_Ω emb₀Ω CΩ LΩ q_C b_Ω s₁ z hz_not
  have hz₀_not : q_C z ∉ U₀ := hz_not
  obtain ⟨j₀, V_z, hz₀V, hV_le, _, hmax_z0⟩ := hsimple_zero (q_C z) hz₀_not
  have hz₀_ne : q_C z ≠ genericPoint C₀.toScheme := fun h0 =>
    hz₀_not (h0 ▸ hgen_U0)
  obtain ⟨e₀, he₀⟩ := isAlgClosed_residueField_equiv C₀ (q_C z) hz₀_ne
  let c_k0 : Fin (r + 1) → k₀ := fun a =>
    e₀ ((C₀.toScheme.residue (q_C z)).hom ((C₀.toScheme.presheaf.germ V_z (q_C z) hz₀V).hom
      (div (b j₀) hV_le (resT V_z (b a)))))
  have hc_j0 : c_k0 j₀ = 1 := by
    dsimp [c_k0]
    have hdiv1 : div (b j₀) hV_le (resT V_z (b j₀)) = 1 :=
      eq_of_smul_eq_smul (b j₀) hV_le (by rw [div_smul, one_smul])
    rw [hdiv1, map_one, map_one, map_one]
  let c_sum : Ω := ∑ a : Fin (r + 1), algebraMap k₀ Ω (c_k0 a) * a_Ω a
  have hc_sum_ne : c_sum ≠ 0 := fun h0 => by
    have hcoeff := (Fintype.linearIndependent_iff.mp ha_indep.linearIndependent) c_k0
      (by simpa [Algebra.smul_def] using h0) j₀
    rw [hc_j0] at hcoeff
    exact one_ne_zero hcoeff
  let V_Ω : CΩ.toScheme.Opens := q_C ⁻¹ᵁ V_z
  have hzV : z ∈ V_Ω := hz₀V
  have hVΩ_j0 : V_Ω ≤ nvOpen LΩ (b_Ω j₀) := by
    have hnv : nvOpen LΩ (b_Ω j₀) = q_C ⁻¹ᵁ nvOpen L₀ (b j₀) :=
      Stacks.RatioPullback.nvOpen_pullbackGlobalSections q_C L₀ (b j₀)
    rw [hnv]
    exact q_C.preimage_mono hV_le
  let u_factor : Γ(CΩ.toScheme, V_Ω) := ∑ a : Fin (r + 1),
    (CΩ.str.appLE ⊤ V_Ω le_top ((Scheme.ΓSpecIso (.of Ω)).inv (a_Ω a))) *
      (q_C.appLE V_z V_Ω le_rfl (div (b j₀) hV_le (resT V_z (b a))))
  have hpb_a : ∀ a : Fin (r + 1),
      pullbackSectionHom q_C L₀ V_z V_Ω le_rfl (resT V_z (b a)) = resT V_Ω (b_Ω a) := fun a =>
    pullbackSectionHom_resTop q_C L₀ V_z (b a)
  have hres_s1 : resT V_Ω s₁ = u_factor • resT V_Ω (b_Ω j₀) := by
    have hmap_sum : resT V_Ω s₁ = ∑ i : Fin (r + 1),
        resT V_Ω (NonDegenerateCurveEmbedding.scalarOfHom CΩ.str (a_Ω i) • b_Ω i) := by
      dsimp [s₁]
      exact map_sum (LΩ.presheaf.map (homOfLE (le_top : V_Ω ≤ ⊤)).op).hom _ Finset.univ
    rw [hmap_sum]
    dsimp [u_factor]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsm_a : resT V_Ω (NonDegenerateCurveEmbedding.scalarOfHom CΩ.str (a_Ω a) • b_Ω a) =
        (CΩ.str.appLE ⊤ V_Ω le_top ((Scheme.ΓSpecIso (.of Ω)).inv (a_Ω a))) •
          resT V_Ω (b_Ω a) := by
      rw [resT_smul V_Ω]
      dsimp [NonDegenerateCurveEmbedding.scalarOfHom]
      congr 1
    have hb_sm := congrArg (pullbackSectionHom q_C L₀ V_z V_Ω le_rfl)
      (div_smul (b j₀) hV_le (resT V_z (b a)))
    rw [pullbackSectionHom_smul, hpb_a a, hpb_a j₀] at hb_sm
    change resT V_Ω (NonDegenerateCurveEmbedding.scalarOfHom CΩ.str (a_Ω a) • b_Ω a) = _
    rw [hsm_a, ← hb_sm, smul_smul]
  let ψ : Γ(CΩ.toScheme, V_Ω) →+* CΩ.toScheme.residueField z :=
    (CΩ.toScheme.evaluation V_Ω z hzV).hom
  let α_Ω : Ω →+* CΩ.toScheme.residueField z :=
    ψ.comp ((CΩ.str.appLE ⊤ V_Ω le_top).hom.comp (Scheme.ΓSpecIso (.of Ω)).inv.hom)
  have hψ_div : ∀ a : Fin (r + 1),
      ψ (q_C.appLE V_z V_Ω le_rfl (div (b j₀) hV_le (resT V_z (b a)))) =
        α_Ω (algebraMap k₀ Ω (c_k0 a)) := fun a => by
    have h0_eval : (C₀.toScheme.evaluation V_z (q_C z) hz₀V)
          (div (b j₀) hV_le (resT V_z (b a))) =
        (C₀.toScheme.evaluation V_z (q_C z) hz₀V)
          ((C₀.str.appLE ⊤ V_z le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv (c_k0 a))) := by
      apply e₀.injective
      change e₀ ((C₀.toScheme.residue (q_C z)).hom
          ((C₀.toScheme.presheaf.germ V_z (q_C z) hz₀V).hom (div (b j₀) hV_le (resT V_z (b a))))) =
        e₀ ((C₀.toScheme.residue (q_C z)).hom
          ((C₀.toScheme.presheaf.germ V_z (q_C z) hz₀V).hom
            ((C₀.str.appLE ⊤ V_z le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv (c_k0 a)))))
      rw [he₀ V_z hz₀V (c_k0 a)]
    have h1_eval := congrArg (q_C.residueFieldMap z).hom h0_eval
    rw [Scheme.evaluation_naturality_apply q_C z hz₀V,
      Scheme.evaluation_naturality_apply q_C z hz₀V] at h1_eval
    have happ_eq : q_C.app V_z = q_C.appLE V_z V_Ω le_rfl := by
      rw [Scheme.Hom.appLE_eq_app]
    have hcomp1 := q_C.appLE_comp_appLE C₀.str ⊤ V_z V_Ω le_top le_rfl
    have hpb : q_C ≫ C₀.str = CΩ.str ≫ φ_Ω := pullback.condition.symm
    have hcongr : (q_C ≫ C₀.str).appLE ⊤ V_Ω le_top =
        (CΩ.str ≫ φ_Ω).appLE ⊤ V_Ω le_top :=
      congrArg (fun g : CΩ.toScheme ⟶ Spec (.of k₀) => g.appLE ⊤ V_Ω le_top) hpb
    have hcomp2 := (CΩ.str.appLE_comp_appLE φ_Ω ⊤ ⊤ V_Ω le_top le_top).symm
    rw [SimplyBranched.Padic.appLE_top_top_eq] at hcomp2
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k₀ Ω))
    have hcomm_str : (Scheme.ΓSpecIso (.of k₀)).inv ≫ C₀.str.appLE ⊤ V_z le_top ≫
          q_C.appLE V_z V_Ω le_rfl =
        CommRingCat.ofHom (algebraMap k₀ Ω) ≫ (Scheme.ΓSpecIso (.of Ω)).inv ≫
          CΩ.str.appLE ⊤ V_Ω le_top := by
      rw [hcomp1, hcongr, hcomp2, ← Category.assoc, ← hnat, Category.assoc]
    have hsec_eq := congrArg (fun f : CommRingCat.of k₀ ⟶ Γ(CΩ.toScheme, V_Ω) => f (c_k0 a))
      hcomm_str
    change q_C.appLE V_z V_Ω le_rfl
        ((C₀.str.appLE ⊤ V_z le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv (c_k0 a))) =
      (CΩ.str.appLE ⊤ V_Ω le_top).hom
        ((Scheme.ΓSpecIso (.of Ω)).inv (algebraMap k₀ Ω (c_k0 a))) at hsec_eq
    change ψ (q_C.app V_z (div (b j₀) hV_le (resT V_z (b a)))) =
      ψ (q_C.app V_z ((C₀.str.appLE ⊤ V_z le_top).hom
        ((Scheme.ΓSpecIso (.of k₀)).inv (c_k0 a)))) at h1_eval
    rw [happ_eq, hsec_eq] at h1_eval
    exact h1_eval
  have hψ_u : ψ u_factor = α_Ω c_sum := by
    dsimp [u_factor, c_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, map_mul, hψ_div a, mul_comm]
    rfl
  have hψ_ne : ψ u_factor ≠ 0 := by
    rw [hψ_u]
    exact fun h0 => hc_sum_ne (α_Ω.injective (h0.trans (map_zero α_Ω).symm))
  have hu_unit : IsUnit ((CΩ.toScheme.presheaf.germ V_Ω z hzV).hom u_factor) := by
    by_contra hnot
    exact hψ_ne ((IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnot))
  have hgerm_s1 : (LΩ.presheaf.Γgerm z).hom s₁ =
      ((CΩ.toScheme.presheaf.germ V_Ω z hzV).hom u_factor) •
        (LΩ.presheaf.Γgerm z).hom (b_Ω j₀) := by
    have hg := congrArg (LΩ.presheaf.germ V_Ω z hzV).hom hres_s1
    rw [Scheme.Modules.germ_smul] at hg
    change (LΩ.presheaf.germ V_Ω z hzV).hom (LΩ.presheaf.map (homOfLE le_top).op s₁) = _
      at hg
    rw [← ConcreteCategory.comp_apply, LΩ.presheaf.germ_res] at hg
    change _ = ((CΩ.toScheme.presheaf.germ V_Ω z hzV).hom u_factor) •
      (LΩ.presheaf.germ V_Ω z hzV).hom
        (LΩ.presheaf.map (homOfLE le_top).op (b_Ω j₀)) at hg
    rw [← ConcreteCategory.comp_apply, LΩ.presheaf.germ_res] at hg
    exact hg
  have hz_s1 : z ∈ nvOpen LΩ s₁ :=
    (mem_nvOpen_iff_isUnit_of_germ_eq_smul (hVΩ_j0 hzV) hgerm_s1).mpr hu_unit
  exact ⟨j₀, V_z, hz₀V, hV_le, u_factor, hz₀_ne, hmax_z0, hres_s1, hu_unit, hz_s1⟩

set_option backward.isDefEq.respectTransparency false in
private lemma simplyBranched_standardChart_case {k₀ Ω : Type u}
    [Field k₀] [IsAlgClosed k₀] [Field Ω] [IsAlgClosed Ω] [Algebra k₀ Ω] {r : ℕ} (hr : 2 ≤ r)
    (emb₀ : NonDegenerateCurveEmbedding k₀ r)
    (b : Fin (r + 1) → Γ(emb₀.bundle, ⊤))
    (hU₀ : IsAffineOpen (nvOpen emb₀.bundle (b 0)))
    (hx0 : div (b 0) le_rfl (resT (nvOpen emb₀.bundle (b 0)) (b 0)) = 1)
    (hx_indep : @curveSectionLinIndep k₀ _ r emb₀.curve emb₀.bundle _ b (curveAffineAlgebra b))
    (a_Ω : Fin (r + 1) → Ω) (ha_indep : AlgebraicIndependent k₀ a_Ω)
    (hfiber : ∀ c_Ω : Ω,
      @curveFiberNoTripleOrBitangent k₀ Ω _ _ _ r emb₀.curve emb₀.bundle _ b a_Ω c_Ω
        (curveAffineAlgebra b))
    (s : Fin 2 → Γ((emb₀.baseChange Ω).bundle, ⊤))
    (hs0 : s 0 = pullbackGlobalSections
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))) emb₀.curve.str)
      emb₀.bundle (b 0))
    (hs1 : s 1 = ∑ i : Fin (r + 1),
      NonDegenerateCurveEmbedding.scalarOfHom (emb₀.baseChange Ω).curve.str (a_Ω i) •
        pullbackGlobalSections
          (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))) emb₀.curve.str)
          emb₀.bundle (b i))
    (hs_gen : GeneratesStalks s)
    (π_Ω : CurveCover Ω (emb₀.baseChange Ω).curve (projectiveLine Ω))
    (hpi_toHom : π_Ω.toHom = toProjectiveSpaceOver s hs_gen (emb₀.baseChange Ω).curve.str)
    (hpre_U : π_Ω.toHom ⁻¹ᵁ projectiveSpaceOver.standardChart 1 (Spec (.of Ω)) 0 =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))) emb₀.curve.str ⁻¹ᵁ
        nvOpen emb₀.bundle (b 0))
    (hU₀_Ω_nv' :
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))) emb₀.curve.str ⁻¹ᵁ
          nvOpen emb₀.bundle (b 0) ≤
        nvOpen (emb₀.baseChange Ω).bundle (s 0))
    (hU₀_Ω : IsAffineOpen
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))) emb₀.curve.str ⁻¹ᵁ
        nvOpen emb₀.bundle (b 0)))
    (gp : GeomPoint (projectiveLine Ω).toScheme)
    (hy_gen : gp.toHom default ≠ genericPoint (projectiveLine Ω).toScheme)
    (hyV : gp.toHom default ∈ projectiveSpaceOver.standardChart 1 (Spec (.of Ω)) 0) :
    π_Ω.isEtaleAtGeomPoint gp ∨ π_Ω.isSimplyBranchedAt gp := by
  classical
  let C₀ := emb₀.curve
  let L₀ := emb₀.bundle
  let U₀ := nvOpen L₀ (b 0)
  let A₀ := Γ(C₀.toScheme, U₀)
  let _ : Algebra k₀ A₀ := curveAffineAlgebra b
  let x : Fin (r + 1) → A₀ := fun a => div (b 0) le_rfl (resT U₀ (b a))
  let φ_Ω : Spec (.of Ω) ⟶ Spec (.of k₀) := Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))
  let emb₀Ω := emb₀.baseChange Ω
  let CΩ := emb₀Ω.curve
  let LΩ := emb₀Ω.bundle
  let q_C : CΩ.toScheme ⟶ C₀.toScheme := pullback.snd φ_Ω C₀.str
  let b_Ω : Fin (r + 1) → Γ(LΩ, ⊤) := fun a => pullbackGlobalSections q_C L₀ (b a)
  let U₀_Ω : CΩ.toScheme.Opens := q_C ⁻¹ᵁ U₀
  let _ : Algebra Ω Γ(CΩ.toScheme, U₀_Ω) :=
    ((CΩ.str.appLE ⊤ U₀_Ω le_top).hom.comp (Scheme.ΓSpecIso (.of Ω)).inv.hom).toAlgebra
  obtain ⟨eA, heA⟩ := tensorAffineOpenAlgEquiv (Ω := Ω) hU₀
  let eA' : Ω ⊗[k₀] A₀ ≃ₐ[Ω] Γ(CΩ.toScheme, U₀_Ω) := eA
  let eR : Ω ⊗[k₀] A₀ ≃+* Γ(CΩ.toScheme, U₀_Ω) := eA'.toRingEquiv
  have hdiv_s01 : div (s 0) hU₀_Ω_nv' (resT U₀_Ω (s 1)) =
      ∑ a : Fin (r + 1), algebraMap Ω Γ(CΩ.toScheme, U₀_Ω) (a_Ω a) *
        q_C.appLE U₀ U₀_Ω le_rfl (div (b 0) le_rfl (resT U₀ (b a))) := by
    apply eq_of_smul_eq_smul (s 0) hU₀_Ω_nv'
    rw [div_smul, Finset.sum_smul]
    have hs1_eq : resT U₀_Ω (s 1) =
        ∑ a : Fin (r + 1), algebraMap Ω Γ(CΩ.toScheme, U₀_Ω) (a_Ω a) • resT U₀_Ω (b_Ω a) := by
      have hmap_sum : resT U₀_Ω (s 1) = ∑ i : Fin (r + 1),
          resT U₀_Ω (NonDegenerateCurveEmbedding.scalarOfHom CΩ.str (a_Ω i) • b_Ω i) := by
        rw [hs1]
        exact map_sum (LΩ.presheaf.map (homOfLE (le_top : U₀_Ω ≤ ⊤)).op).hom _ Finset.univ
      rw [hmap_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [resT_smul U₀_Ω]
      dsimp [NonDegenerateCurveEmbedding.scalarOfHom]
      congr 1
    rw [hs1_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpb_div := congrArg (pullbackSectionHom q_C L₀ U₀ U₀_Ω le_rfl)
      (div_smul (b 0) le_rfl (resT U₀ (b a)))
    rw [pullbackSectionHom_smul, pullbackSectionHom_resTop q_C L₀ U₀ (b a),
      pullbackSectionHom_resTop q_C L₀ U₀ (b 0)] at hpb_div
    have hs0_res : resT U₀_Ω (s 0) = resT U₀_Ω (b_Ω 0) := congrArg (resT U₀_Ω) hs0
    rw [hs0_res, mul_smul]
    exact congrArg (algebraMap Ω Γ(CΩ.toScheme, U₀_Ω) (a_Ω a) • ·) hpb_div.symm
  refine isSimplyBranchedAtGeomPoint_of_ramification_bound π_Ω gp hy_gen hyV U₀_Ω
    hpre_U hU₀_Ω fun c_Ω => ?_
  let P1 := projectiveLine Ω
  let V₀_P1 : P1.toScheme.Opens := projectiveSpaceOver.standardChart 1 (Spec (.of Ω)) 0
  let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of Ω)))
  have hpre_V₀ : V₀_P1 = nvCover t₀_proj.coord 0 :=
    (nvOpen_pullbackCoordSection (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of Ω))) 0).symm
  let r₀₁ : Γ(P1.toScheme, V₀_P1) := resO hpre_V₀.le (ratio t₀_proj.coord 0 1)
  let _ : Algebra Ω Γ(P1.toScheme, V₀_P1) :=
    ((P1.str.appLE ⊤ V₀_P1 le_top).hom.comp (Scheme.ΓSpecIso (.of Ω)).inv.hom).toAlgebra
  let h_rat_sec : Γ(CΩ.toScheme, U₀_Ω) :=
    (π_Ω.toHom.appLE V₀_P1 U₀_Ω hpre_U.ge) (r₀₁ - algebraMap Ω Γ(P1.toScheme, V₀_P1) c_Ω)
  let B_fib := Ω ⊗[k₀] A₀
  let h_fib : B_fib :=
    (∑ a : Fin (r + 1), a_Ω a ⊗ₜ[k₀] x a) - c_Ω ⊗ₜ[k₀] (1 : A₀)
  have heA_eq : eA h_fib = h_rat_sec := by
    have hr01_sec : (π_Ω.toHom.appLE V₀_P1 U₀_Ω hpre_U.ge) r₀₁ =
        div (s 0) hU₀_Ω_nv' (resT U₀_Ω (s 1)) := by
      refine TopCat.Presheaf.IsSheaf.section_ext CΩ.toScheme.sheaf.property
        (U := op U₀_Ω) fun z hz => ?_
      obtain ⟨U_z, hUz, hzUz, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
      let _ : IsDomain Γ(CΩ.toScheme, U_z) := isDomain_of_mem_isAffineOpen hzUz
      let _ : Algebra Γ(CΩ.toScheme, U_z) (CΩ.toScheme.presheaf.stalk z) :=
        CΩ.toScheme.presheaf.algebra_section_stalk ⟨z, hzUz⟩
      have _ : IsLocalization.AtPrime (CΩ.toScheme.presheaf.stalk z)
          (hUz.primeIdealOf ⟨z, hzUz⟩).asIdeal := hUz.isLocalization_stalk ⟨z, hzUz⟩
      have _ : IsDomain (CΩ.toScheme.presheaf.stalk z) :=
        IsLocalization.isDomain_of_le_nonZeroDivisors (CΩ.toScheme.presheaf.stalk z)
          (hUz.primeIdealOf ⟨z, hzUz⟩).asIdeal.primeCompl_le_nonZeroDivisors
      have hgerm_eq : (CΩ.toScheme.presheaf.germ U₀_Ω z hz).hom
            ((π_Ω.toHom.appLE V₀_P1 U₀_Ω hpre_U.ge) r₀₁) =
          (CΩ.toScheme.presheaf.germ U₀_Ω z hz).hom
            (div (s 0) hU₀_Ω_nv' (resT U₀_Ω (s 1))) := by
        have hsg := congrArg (fun φ : Γ(P1.toScheme, V₀_P1) ⟶ CΩ.toScheme.presheaf.stalk z =>
          φ r₀₁) (appLE_comp_germ π_Ω.toHom V₀_P1 U₀_Ω hpre_U.ge z hz)
        have hr_to : (π_Ω.toHom.stalkMap z).hom
              ((P1.toScheme.presheaf.germ V₀_P1 (π_Ω.toHom z) (hpre_U.ge hz)).hom r₀₁) =
            (CΩ.toScheme.presheaf.germ U₀_Ω z hz).hom (div (s 0) hU₀_Ω_nv' (resT U₀_Ω (s 1))) := by
          have hgen : ∀ (f : CΩ.toScheme ⟶ P1.toScheme)
              (hf : f = toProjectiveSpaceOver s hs_gen CΩ.str) (hzf : f z ∈ V₀_P1),
              (f.stalkMap z).hom ((P1.toScheme.presheaf.germ V₀_P1 (f z) hzf).hom r₀₁) =
              (CΩ.toScheme.presheaf.germ U₀_Ω z hz).hom
                (div (s 0) hU₀_Ω_nv' (resT U₀_Ω (s 1))) := by
            rintro f rfl hzf
            exact pencil_stalk_ratio_eq hs_gen 0 1 z U₀_Ω hz hU₀_Ω_nv'
          exact hgen π_Ω.toHom hpi_toHom (hpre_U.ge hz)
        exact hsg.trans hr_to
      obtain ⟨W, hzW, iW1, iW2, hW⟩ :=
        CΩ.toScheme.presheaf.germ_eq z hz hz _ _ hgerm_eq
      have hi : iW1 = iW2 := Subsingleton.elim _ _
      subst hi
      exact ⟨W, iW1.le, hzW, hW⟩
    have hc_sec : (π_Ω.toHom.appLE V₀_P1 U₀_Ω hpre_U.ge)
          (algebraMap Ω Γ(P1.toScheme, V₀_P1) c_Ω) =
        algebraMap Ω Γ(CΩ.toScheme, U₀_Ω) c_Ω := by
      have hcomp1 := π_Ω.toHom.appLE_comp_appLE P1.str ⊤ V₀_P1 U₀_Ω le_top hpre_U.ge
      have hover : π_Ω.toHom ≫ P1.str = CΩ.str := π_Ω.over
      have hcongr := congrArg
        (fun g : CΩ.toScheme ⟶ Spec (.of Ω) => g.appLE ⊤ U₀_Ω le_top) hover
      have htot' : (Scheme.ΓSpecIso (.of Ω)).inv ≫ P1.str.appLE ⊤ V₀_P1 le_top ≫
            π_Ω.toHom.appLE V₀_P1 U₀_Ω hpre_U.ge =
          (Scheme.ΓSpecIso (.of Ω)).inv ≫ CΩ.str.appLE ⊤ U₀_Ω le_top := by
        rw [hcomp1, hcongr]
      exact congrArg (fun f : CommRingCat.of Ω ⟶ Γ(CΩ.toScheme, U₀_Ω) => f c_Ω) htot'
    have heA' : ∀ (ω : Ω) (f : A₀),
        eA (ω ⊗ₜ[k₀] f) = algebraMap Ω Γ(CΩ.toScheme, U₀_Ω) ω * q_C.appLE U₀ U₀_Ω le_rfl f :=
      heA
    calc
      eA h_fib
          = (∑ a : Fin (r + 1), eA (a_Ω a ⊗ₜ[k₀] x a)) - eA (c_Ω ⊗ₜ[k₀] (1 : A₀)) := by
              dsimp [h_fib]; rw [map_sub, map_sum]
      _ = (∑ a : Fin (r + 1), algebraMap Ω Γ(CΩ.toScheme, U₀_Ω) (a_Ω a) *
              q_C.appLE U₀ U₀_Ω le_rfl (x a)) - algebraMap Ω Γ(CΩ.toScheme, U₀_Ω) c_Ω := by
            rw [heA' c_Ω 1, map_one, mul_one]
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            exact heA' (a_Ω a) (x a)
      _ = div (s 0) hU₀_Ω_nv' (resT U₀_Ω (s 1)) - algebraMap Ω Γ(CΩ.toScheme, U₀_Ω) c_Ω := by
            rw [← hdiv_s01]
      _ = (π_Ω.toHom.appLE V₀_P1 U₀_Ω hpre_U.ge) r₀₁ -
            (π_Ω.toHom.appLE V₀_P1 U₀_Ω hpre_U.ge) (algebraMap Ω Γ(P1.toScheme, V₀_P1) c_Ω) := by
            rw [← hr01_sec, ← hc_sec]
      _ = h_rat_sec := (map_sub _ _ _).symm
  obtain ⟨hno_triple, hno_bitangent⟩ := hfiber c_Ω
  have hfib_ne : h_fib ≠ 0 :=
    fiber_section_ne_zero hr x hx0 hx_indep a_Ω ha_indep c_Ω
  have heR_eq : eR h_fib = h_rat_sec := heA_eq
  have hg1 : h_rat_sec ≠ 0 := fun h0 =>
    hfib_ne (eR.injective ((heR_eq.trans h0).trans (map_zero eR).symm))
  have hg2 : ∀ (m : Ideal Γ(CΩ.toScheme, U₀_Ω)) [m.IsMaximal], h_rat_sec ∉ m ^ 3 := by
    intro m hm hm3
    let m₀ : Ideal B_fib := Ideal.comap eR.toRingHom m
    let _ : m₀.IsMaximal := Ideal.comap_isMaximal_of_surjective eR.toRingHom eR.surjective
    refine hno_triple m₀ ?_
    have hm3' : eR h_fib ∈ m ^ 3 := Eq.mpr (congrArg (· ∈ m ^ 3) heR_eq) hm3
    have hle : Ideal.comap eR.toRingHom (m ^ 3) = m₀ ^ 3 := by
      ext u
      simp only [Ideal.mem_comap]
      change eR u ∈ m ^ 3 ↔ u ∈ m₀ ^ 3
      rw [show m = Ideal.map eR.toRingHom m₀ from
        (Ideal.map_comap_of_surjective eR.toRingHom eR.surjective m).symm,
        ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective eR.toRingHom eR.surjective]
      exact ⟨fun ⟨v, hv, hve⟩ => eR.injective hve ▸ hv, fun hu => ⟨u, hu, rfl⟩⟩
    exact hle ▸ hm3'
  have hg3 : ∀ (m₁ m₂ : Ideal Γ(CΩ.toScheme, U₀_Ω)) [m₁.IsMaximal] [m₂.IsMaximal],
      m₁ ≠ m₂ → ¬ (h_rat_sec ∈ m₁ ^ 2 ∧ h_rat_sec ∈ m₂ ^ 2) := by
    intro m₁ m₂ hm₁ hm₂ hne hmem
    rcases hmem with ⟨hm1, hm2⟩
    let m₁₀ : Ideal B_fib := Ideal.comap eR.toRingHom m₁
    let m₂₀ : Ideal B_fib := Ideal.comap eR.toRingHom m₂
    let _ : m₁₀.IsMaximal := Ideal.comap_isMaximal_of_surjective eR.toRingHom eR.surjective
    let _ : m₂₀.IsMaximal := Ideal.comap_isMaximal_of_surjective eR.toRingHom eR.surjective
    have hne₀ : m₁₀ ≠ m₂₀ := fun heq => hne (by
      rw [← Ideal.map_comap_of_surjective eR.toRingHom eR.surjective m₁,
        ← Ideal.map_comap_of_surjective eR.toRingHom eR.surjective m₂]
      exact congrArg (Ideal.map eR.toRingHom) heq)
    have hm1' : eR h_fib ∈ m₁ ^ 2 := Eq.mpr (congrArg (· ∈ m₁ ^ 2) heR_eq) hm1
    have hm2' : eR h_fib ∈ m₂ ^ 2 := Eq.mpr (congrArg (· ∈ m₂ ^ 2) heR_eq) hm2
    have hcomap2 : ∀ (J : Ideal Γ(CΩ.toScheme, U₀_Ω)),
        eR h_fib ∈ J ^ 2 → h_fib ∈ (Ideal.comap eR.toRingHom J) ^ 2 := fun J hmem' => by
      let J₀ := Ideal.comap eR.toRingHom J
      have hJ : J = Ideal.map eR.toRingHom J₀ :=
        (Ideal.map_comap_of_surjective eR.toRingHom eR.surjective J).symm
      rw [hJ, ← Ideal.map_pow] at hmem'
      obtain ⟨v, hv, hve⟩ := (Ideal.mem_map_iff_of_surjective eR.toRingHom eR.surjective).mp hmem'
      exact eR.injective hve ▸ hv
    exact hno_bitangent m₁₀ m₂₀ hne₀ ⟨hcomap2 m₁ hm1', hcomap2 m₂ hm2'⟩
  exact ⟨hg1, hg2, hg3⟩

set_option backward.isDefEq.respectTransparency false in
private lemma etale_outside_U0_case {k₀ Ω : Type u}
    [Field k₀] [IsAlgClosed k₀] [Field Ω] [IsAlgClosed Ω] [Algebra k₀ Ω] {r : ℕ}
    (emb₀ : NonDegenerateCurveEmbedding k₀ r)
    (b : Fin (r + 1) → Γ(emb₀.bundle, ⊤))
    (_a_Ω : Fin (r + 1) → Ω)
    (s : Fin 2 → Γ((emb₀.baseChange Ω).bundle, ⊤))
    (hs0 : s 0 = pullbackGlobalSections
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))) emb₀.curve.str)
      emb₀.bundle (b 0))
    (hs_gen : GeneratesStalks s)
    (π_Ω : CurveCover Ω (emb₀.baseChange Ω).curve (projectiveLine Ω))
    (hpi_toHom : π_Ω.toHom = toProjectiveSpaceOver s hs_gen (emb₀.baseChange Ω).curve.str)
    (hpre_U : π_Ω.toHom ⁻¹ᵁ projectiveSpaceOver.standardChart 1 (Spec (.of Ω)) 0 =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))) emb₀.curve.str ⁻¹ᵁ
        nvOpen emb₀.bundle (b 0))
    (h_nonvanish :
      let C₀ := emb₀.curve
      let L₀ := emb₀.bundle
      let φ_Ω : Spec (.of Ω) ⟶ Spec (.of k₀) := Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))
      let emb₀Ω := emb₀.baseChange Ω
      let CΩ := emb₀Ω.curve
      let LΩ := emb₀Ω.bundle
      let q_C : CΩ.toScheme ⟶ C₀.toScheme := pullback.snd φ_Ω C₀.str
      let b_Ω : Fin (r + 1) → Γ(LΩ, ⊤) := fun a => pullbackGlobalSections q_C L₀ (b a)
      ∀ z : CΩ.toScheme, z ∉ q_C ⁻¹ᵁ nvOpen L₀ (b 0) →
        ∃ (j₀ : Fin (r + 1)) (V_z : C₀.toScheme.Opens) (hz₀V : q_C z ∈ V_z)
          (hV_le : V_z ≤ nvOpen L₀ (b j₀)) (u_factor : Γ(CΩ.toScheme, q_C ⁻¹ᵁ V_z)),
          q_C z ≠ genericPoint C₀.toScheme ∧
          IsLocalRing.maximalIdeal (C₀.toScheme.presheaf.stalk (q_C z)) =
            Ideal.span (Singleton.singleton ((C₀.toScheme.presheaf.germ V_z (q_C z) hz₀V).hom
              (div (b j₀) hV_le (resT V_z (b 0))))) ∧
          resT (q_C ⁻¹ᵁ V_z) (s 1) = u_factor • resT (q_C ⁻¹ᵁ V_z) (b_Ω j₀) ∧
          IsUnit ((CΩ.toScheme.presheaf.germ (q_C ⁻¹ᵁ V_z) z hz₀V).hom u_factor) ∧
          z ∈ nvOpen LΩ (s 1))
    (gp : GeomPoint (projectiveLine Ω).toScheme)
    (hyV : gp.toHom default ∉ projectiveSpaceOver.standardChart 1 (Spec (.of Ω)) 0) :
    π_Ω.isEtaleAtGeomPoint gp := by
  classical
  let C₀ := emb₀.curve
  let L₀ := emb₀.bundle
  let U₀ := nvOpen L₀ (b 0)
  let φ_Ω : Spec (.of Ω) ⟶ Spec (.of k₀) := Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))
  let emb₀Ω := emb₀.baseChange Ω
  let CΩ := emb₀Ω.curve
  let LΩ := emb₀Ω.bundle
  let q_C : CΩ.toScheme ⟶ C₀.toScheme := pullback.snd φ_Ω C₀.str
  let b_Ω : Fin (r + 1) → Γ(LΩ, ⊤) := fun a => pullbackGlobalSections q_C L₀ (b a)
  let U₀_Ω : CΩ.toScheme.Opens := q_C ⁻¹ᵁ U₀
  let P1 := projectiveLine Ω
  let V₀_P1 : P1.toScheme.Opens := projectiveSpaceOver.standardChart 1 (Spec (.of Ω)) 0
  let y_pt := gp.toHom default
  refine isEtaleAtGeomPoint_of_etaleProj π_Ω gp
    (etaleProj_of_forall_preimage_unramifiedAt π_Ω gp fun z hz_eq => ?_)
  have hz_not : z ∉ U₀_Ω := fun hz_in => by
    have hz_pre : z ∈ π_Ω.toHom ⁻¹ᵁ V₀_P1 := hpre_U.symm ▸ hz_in
    have hz_mem_V : π_Ω.toHom z ∈ V₀_P1 := hz_pre
    rw [hz_eq] at hz_mem_V
    exact hyV hz_mem_V
  obtain ⟨j₀, V_z, hz₀V, hV_le, u_factor, hz₀_ne, hmax_z0, hres_s1, hu_unit, hz_s1⟩ :=
    h_nonvanish z hz_not
  obtain ⟨hz_ne, hmax_pres⟩ := baseChange_preserve_uniformizer C₀ z hz₀_ne
  let V_Ω : CΩ.toScheme.Opens := q_C ⁻¹ᵁ V_z
  let V_Ω' : CΩ.toScheme.Opens := V_Ω ⊓ nvOpen LΩ (s 1)
  have hzV' : z ∈ V_Ω' := ⟨hz₀V, hz_s1⟩
  have hVΩ'_le : V_Ω' ≤ nvOpen LΩ (s 1) := inf_le_right
  have hVΩ_j0 : V_Ω ≤ nvOpen LΩ (b_Ω j₀) := by
    have hnv : nvOpen LΩ (b_Ω j₀) = q_C ⁻¹ᵁ nvOpen L₀ (b j₀) :=
      Stacks.RatioPullback.nvOpen_pullbackGlobalSections q_C L₀ (b j₀)
    rw [hnv]
    exact q_C.preimage_mono hV_le
  have hVΩ'_j0 : V_Ω' ≤ nvOpen LΩ (b_Ω j₀) := inf_le_left.trans hVΩ_j0
  let u_factor' : Γ(CΩ.toScheme, V_Ω') :=
    CΩ.toScheme.presheaf.map (homOfLE (inf_le_left : V_Ω' ≤ V_Ω)).op u_factor
  have hu_unit' : IsUnit ((CΩ.toScheme.presheaf.germ V_Ω' z hzV').hom u_factor') := by
    have hg : (CΩ.toScheme.presheaf.germ V_Ω' z hzV').hom u_factor' =
        (CΩ.toScheme.presheaf.germ V_Ω z hz₀V).hom u_factor := by
      change (CΩ.toScheme.presheaf.map (homOfLE (inf_le_left : V_Ω' ≤ V_Ω)).op ≫
        CΩ.toScheme.presheaf.germ V_Ω' z hzV') u_factor = _
      rw [CΩ.toScheme.presheaf.germ_res]
    rw [hg]
    exact hu_unit
  have hres_s1' : resT V_Ω' (s 1) = u_factor' • resT V_Ω' (b_Ω j₀) := by
    have hm := congrArg (resM (inf_le_left : V_Ω' ≤ V_Ω)) hres_s1
    rw [resM_resT, resM_smul, resM_resT] at hm
    exact hm
  let ϖ_sec : Γ(CΩ.toScheme, V_Ω) :=
    q_C.appLE V_z V_Ω le_rfl (div (b j₀) hV_le (resT V_z (b 0)))
  let ϖ_sec' : Γ(CΩ.toScheme, V_Ω') :=
    CΩ.toScheme.presheaf.map (homOfLE (inf_le_left : V_Ω' ≤ V_Ω)).op ϖ_sec
  have hres_s0 : resT V_Ω (s 0) = ϖ_sec • resT V_Ω (b_Ω j₀) := by
    have hpb_div := congrArg (pullbackSectionHom q_C L₀ V_z V_Ω le_rfl)
      (div_smul (b j₀) hV_le (resT V_z (b 0)))
    rw [pullbackSectionHom_smul, pullbackSectionHom_resTop q_C L₀ V_z (b 0),
      pullbackSectionHom_resTop q_C L₀ V_z (b j₀)] at hpb_div
    rw [hs0]
    exact hpb_div.symm
  have hres_s0' : resT V_Ω' (s 0) = ϖ_sec' • resT V_Ω' (b_Ω j₀) := by
    have hm := congrArg (resM (inf_le_left : V_Ω' ≤ V_Ω)) hres_s0
    rw [resM_resT, resM_smul, resM_resT] at hm
    exact hm
  have hdiv_eq : u_factor' * div (s 1) hVΩ'_le (resT V_Ω' (s 0)) = ϖ_sec' := by
    apply eq_of_smul_eq_smul (b_Ω j₀) hVΩ'_j0
    rw [mul_comm, mul_smul, ← hres_s1', div_smul, hres_s0']
  obtain ⟨U_z, hUz, hzUz, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
  let _ : IsDomain Γ(CΩ.toScheme, U_z) := isDomain_of_mem_isAffineOpen hzUz
  let _ : Algebra Γ(CΩ.toScheme, U_z) (CΩ.toScheme.presheaf.stalk z) :=
    CΩ.toScheme.presheaf.algebra_section_stalk ⟨z, hzUz⟩
  have _ : IsLocalization.AtPrime (CΩ.toScheme.presheaf.stalk z)
      (hUz.primeIdealOf ⟨z, hzUz⟩).asIdeal := hUz.isLocalization_stalk ⟨z, hzUz⟩
  have _ : IsDomain (CΩ.toScheme.presheaf.stalk z) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (CΩ.toScheme.presheaf.stalk z)
      (hUz.primeIdealOf ⟨z, hzUz⟩).asIdeal.primeCompl_le_nonZeroDivisors
  let V₁_P1 : P1.toScheme.Opens := projectiveSpaceOver.standardChart 1 (Spec (.of Ω)) 1
  let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of Ω)))
  have hpre_V₁ : V₁_P1 = nvCover t₀_proj.coord 1 :=
    (nvOpen_pullbackCoordSection (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of Ω))) 1).symm
  let r₁₀ : Γ(P1.toScheme, V₁_P1) := resO hpre_V₁.le (ratio t₀_proj.coord 1 0)
  have hpre_V1 : π_Ω.toHom ⁻¹ᵁ V₁_P1 = nvOpen LΩ (s 1) :=
    Stacks.AmpleImmersionReduction.preimage_standardChart s hs_gen π_Ω.toHom
      (fun a => by rw [hpi_toHom]; exact ι_toProjectiveSpaceOver s hs_gen CΩ.str a) 1
  have hyV1 : π_Ω.toHom z ∈ V₁_P1 := by
    change z ∈ π_Ω.toHom ⁻¹ᵁ V₁_P1
    rw [hpre_V1]
    exact hz_s1
  have hratio := pencil_stalk_ratio_eq hs_gen 1 0 z V_Ω' hzV' hVΩ'_le
  have hϖ_stalk : (CΩ.toScheme.presheaf.germ V_Ω' z hzV').hom ϖ_sec' =
      (q_C.stalkMap z).hom ((C₀.toScheme.presheaf.germ V_z (q_C z) hz₀V).hom
        (div (b j₀) hV_le (resT V_z (b 0)))) := by
    have hg1 : (CΩ.toScheme.presheaf.germ V_Ω' z hzV').hom ϖ_sec' =
        (CΩ.toScheme.presheaf.germ V_Ω z hz₀V).hom ϖ_sec := by
      change (CΩ.toScheme.presheaf.map (homOfLE (inf_le_left : V_Ω' ≤ V_Ω)).op ≫
        CΩ.toScheme.presheaf.germ V_Ω' z hzV') ϖ_sec = _
      rw [CΩ.toScheme.presheaf.germ_res]
    have hg2 : (CΩ.toScheme.presheaf.germ V_Ω z hz₀V).hom ϖ_sec =
        (q_C.stalkMap z).hom ((C₀.toScheme.presheaf.germ V_z (q_C z) hz₀V).hom
          (div (b j₀) hV_le (resT V_z (b 0)))) := by
      have hsg := appLE_comp_germ q_C V_z V_Ω le_rfl z hz₀V
      exact congrArg (fun φ : Γ(C₀.toScheme, V_z) ⟶ CΩ.toScheme.presheaf.stalk z =>
        φ (div (b j₀) hV_le (resT V_z (b 0)))) hsg
    exact hg1.trans hg2
  have hmax_CΩ : IsLocalRing.maximalIdeal (CΩ.toScheme.presheaf.stalk z) =
      Ideal.span (Singleton.singleton ((CΩ.toScheme.presheaf.germ V_Ω' z hzV').hom ϖ_sec')) := by
    have hmax_pres' : Ideal.map (q_C.stalkMap z).hom
          (IsLocalRing.maximalIdeal (C₀.toScheme.presheaf.stalk (q_C z))) =
        IsLocalRing.maximalIdeal (CΩ.toScheme.presheaf.stalk z) := hmax_pres
    rw [← hmax_pres', hmax_z0, Ideal.map_span, Set.image_singleton, hϖ_stalk]
  have hspan_r10 : Ideal.span (Singleton.singleton ((π_Ω.toHom.stalkMap z).hom
        ((P1.toScheme.presheaf.germ V₁_P1 (π_Ω.toHom z) hyV1).hom r₁₀))) =
      IsLocalRing.maximalIdeal (CΩ.toScheme.presheaf.stalk z) := by
    have hratio' : (π_Ω.toHom.stalkMap z).hom
        ((P1.toScheme.presheaf.germ V₁_P1 (π_Ω.toHom z) hyV1).hom r₁₀) =
      (CΩ.toScheme.presheaf.germ V_Ω' z hzV').hom (div (s 1) hVΩ'_le (resT V_Ω' (s 0))) := by
      have hgen : ∀ (f : CΩ.toScheme ⟶ P1.toScheme)
          (hf : f = toProjectiveSpaceOver s hs_gen CΩ.str) (hzf : f z ∈ V₁_P1),
          (f.stalkMap z).hom ((P1.toScheme.presheaf.germ V₁_P1 (f z) hzf).hom r₁₀) =
          (CΩ.toScheme.presheaf.germ V_Ω' z hzV').hom (div (s 1) hVΩ'_le (resT V_Ω' (s 0))) := by
        rintro f rfl hzf
        exact hratio
      exact hgen π_Ω.toHom hpi_toHom hyV1
    rw [hmax_CΩ, ← hdiv_eq, map_mul]
    rw [show (CΩ.toScheme.presheaf.germ V_Ω' z hzV').hom (div (s 1) hVΩ'_le (resT V_Ω' (s 0))) =
        (π_Ω.toHom.stalkMap z).hom ((P1.toScheme.presheaf.germ V₁_P1 (π_Ω.toHom z) hyV1).hom r₁₀)
      from hratio'.symm]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      rcases hu_unit'.exists_left_inv with ⟨u_inv, hu_inv⟩
      have hmem_prod : (CΩ.toScheme.presheaf.germ V_Ω' z hzV').hom u_factor' *
            (π_Ω.toHom.stalkMap z).hom
              ((P1.toScheme.presheaf.germ V₁_P1 (π_Ω.toHom z) hyV1).hom r₁₀) ∈
          Ideal.span (Singleton.singleton
            ((CΩ.toScheme.presheaf.germ V_Ω' z hzV').hom u_factor' *
              (π_Ω.toHom.stalkMap z).hom
                ((P1.toScheme.presheaf.germ V₁_P1 (π_Ω.toHom z) hyV1).hom r₁₀))) :=
        Ideal.subset_span rfl
      have hmul := Ideal.mul_mem_left _ u_inv hmem_prod
      have hgen_mem : u_inv * ((CΩ.toScheme.presheaf.germ V_Ω' z hzV').hom u_factor' *
            (π_Ω.toHom.stalkMap z).hom
              ((P1.toScheme.presheaf.germ V₁_P1 (π_Ω.toHom z) hyV1).hom r₁₀)) =
          (π_Ω.toHom.stalkMap z).hom
            ((P1.toScheme.presheaf.germ V₁_P1 (π_Ω.toHom z) hyV1).hom r₁₀) := by
        rw [← mul_assoc, hu_inv, one_mul]
      exact Eq.mp (congrArg (· ∈ Ideal.span (Singleton.singleton
        ((CΩ.toScheme.presheaf.germ V_Ω' z hzV').hom u_factor' *
          (π_Ω.toHom.stalkMap z).hom
            ((P1.toScheme.presheaf.germ V₁_P1 (π_Ω.toHom z) hyV1).hom r₁₀)))) hgen_mem) hmul
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hr10_mem : (P1.toScheme.presheaf.germ V₁_P1 (π_Ω.toHom z) hyV1).hom r₁₀ ∈
      IsLocalRing.maximalIdeal (P1.toScheme.presheaf.stalk (π_Ω.toHom z)) := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu_r
    have hbot_eq_top : IsLocalRing.maximalIdeal (CΩ.toScheme.presheaf.stalk z) = ⊤ := by
      rw [← hspan_r10, Ideal.eq_top_iff_one _]
      have hu_map := hu_r.map (π_Ω.toHom.stalkMap z).hom
      obtain ⟨v, hv⟩ := hu_map.exists_left_inv
      rw [← hv]
      exact Ideal.mul_mem_left _ v (Ideal.subset_span rfl)
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top hbot_eq_top
  have hmap_eq : Ideal.map (π_Ω.toHom.stalkMap z).hom
        (IsLocalRing.maximalIdeal (P1.toScheme.presheaf.stalk (π_Ω.toHom z))) =
      IsLocalRing.maximalIdeal (CΩ.toScheme.presheaf.stalk z) := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro w hw
      exact map_nonunit (π_Ω.toHom.stalkMap z).hom w hw
    · rw [← hspan_r10, Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ hr10_mem
  exact unramifiedAt_of_map_maximalIdeal_eq π_Ω z hz_ne hmap_eq

set_option backward.isDefEq.respectTransparency false in
private lemma baseChange_curve_iso {k k₀ Ω : Type u} [Field k] [Field k₀] [Field Ω]
    [Algebra k k₀] [Algebra k Ω] [Algebra k₀ Ω] [IsScalarTower k k₀ Ω]
    {r : ℕ} (emb : NonDegenerateCurveEmbedding k r) :
    let φ_Ω : Spec (.of Ω) ⟶ Spec (.of k₀) := Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))
    let φ₀ : Spec (.of k₀) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k₀))
    let φ_kΩ : Spec (.of Ω) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
    let emb₀ := emb.baseChange k₀
    let emb₀Ω := emb₀.baseChange Ω
    let embΩ := emb.baseChange Ω
    let q_C : emb₀Ω.curve.toScheme ⟶ emb₀.curve.toScheme := pullback.snd φ_Ω emb₀.curve.str
    let q₀ : emb₀.curve.toScheme ⟶ emb.curve.toScheme := pullback.snd φ₀ emb.curve.str
    let q_emb : embΩ.curve.toScheme ⟶ emb.curve.toScheme := pullback.snd φ_kΩ emb.curve.str
    ∃ eC : emb₀Ω.curve.toScheme ≅ embΩ.curve.toScheme,
      eC.inv ≫ emb₀Ω.curve.str = embΩ.curve.str ∧
      (eC.inv ≫ q_C) ≫ q₀ = q_emb := by
  intro φ_Ω φ₀ φ_kΩ emb₀ emb₀Ω embΩ q_C q₀ q_emb
  have hφ_comp : φ_Ω ≫ φ₀ = φ_kΩ := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map
      (CommRingCat.hom_ext (RingHom.ext fun c => (IsScalarTower.algebraMap_apply k k₀ Ω c).symm))
  have hcond_CΩ : q_C ≫ emb₀.curve.str = emb₀Ω.curve.str ≫ φ_Ω := pullback.condition.symm
  have hcond_0 : q₀ ≫ emb.curve.str = emb₀.curve.str ≫ φ₀ := pullback.condition.symm
  have hcond_emb : q_emb ≫ emb.curve.str = embΩ.curve.str ≫ φ_kΩ := pullback.condition.symm
  let toC0 : embΩ.curve.toScheme ⟶ emb₀.curve.toScheme :=
    pullback.lift (embΩ.curve.str ≫ φ_Ω) q_emb (by rw [Category.assoc, hφ_comp, hcond_emb])
  have htoC0_fst : toC0 ≫ emb₀.curve.str = embΩ.curve.str ≫ φ_Ω := pullback.lift_fst _ _ _
  have htoC0_snd : toC0 ≫ q₀ = q_emb := pullback.lift_snd _ _ _
  have hw_hom : emb₀Ω.curve.str ≫ φ_kΩ = (q_C ≫ q₀) ≫ emb.curve.str := by
    rw [Category.assoc, hcond_0, ← Category.assoc, hcond_CΩ, Category.assoc, hφ_comp]
  let eC : emb₀Ω.curve.toScheme ≅ embΩ.curve.toScheme :=
    { hom := pullback.lift emb₀Ω.curve.str (q_C ≫ q₀) hw_hom
      inv := pullback.lift embΩ.curve.str toC0 htoC0_fst.symm
      hom_inv_id := by
        have heC_hom_fst : pullback.lift emb₀Ω.curve.str (q_C ≫ q₀) hw_hom ≫
            embΩ.curve.str = emb₀Ω.curve.str := pullback.lift_fst _ _ _
        have heC_hom_snd : pullback.lift emb₀Ω.curve.str (q_C ≫ q₀) hw_hom ≫
            q_emb = q_C ≫ q₀ := pullback.lift_snd _ _ _
        have heC_inv_fst : pullback.lift embΩ.curve.str toC0 htoC0_fst.symm ≫
            emb₀Ω.curve.str = embΩ.curve.str := pullback.lift_fst _ _ _
        have heC_inv_snd : pullback.lift embΩ.curve.str toC0 htoC0_fst.symm ≫
            q_C = toC0 := pullback.lift_snd _ _ _
        apply pullback.hom_ext
        · change (pullback.lift emb₀Ω.curve.str (q_C ≫ q₀) hw_hom ≫
              pullback.lift embΩ.curve.str toC0 htoC0_fst.symm) ≫ emb₀Ω.curve.str =
            𝟙 _ ≫ emb₀Ω.curve.str
          rw [Category.assoc, heC_inv_fst, heC_hom_fst, Category.id_comp]
        · change (pullback.lift emb₀Ω.curve.str (q_C ≫ q₀) hw_hom ≫
              pullback.lift embΩ.curve.str toC0 htoC0_fst.symm) ≫ q_C = 𝟙 _ ≫ q_C
          rw [Category.assoc, heC_inv_snd, Category.id_comp]
          apply pullback.hom_ext
          · change (pullback.lift emb₀Ω.curve.str (q_C ≫ q₀) hw_hom ≫ toC0) ≫ emb₀.curve.str =
              q_C ≫ emb₀.curve.str
            rw [Category.assoc, htoC0_fst, ← Category.assoc, heC_hom_fst, hcond_CΩ]
          · change (pullback.lift emb₀Ω.curve.str (q_C ≫ q₀) hw_hom ≫ toC0) ≫ q₀ = q_C ≫ q₀
            rw [Category.assoc, htoC0_snd, heC_hom_snd]
      inv_hom_id := by
        have heC_hom_fst : pullback.lift emb₀Ω.curve.str (q_C ≫ q₀) hw_hom ≫
            embΩ.curve.str = emb₀Ω.curve.str := pullback.lift_fst _ _ _
        have heC_hom_snd : pullback.lift emb₀Ω.curve.str (q_C ≫ q₀) hw_hom ≫
            q_emb = q_C ≫ q₀ := pullback.lift_snd _ _ _
        have heC_inv_fst : pullback.lift embΩ.curve.str toC0 htoC0_fst.symm ≫
            emb₀Ω.curve.str = embΩ.curve.str := pullback.lift_fst _ _ _
        have heC_inv_snd : pullback.lift embΩ.curve.str toC0 htoC0_fst.symm ≫
            q_C = toC0 := pullback.lift_snd _ _ _
        apply pullback.hom_ext
        · change (pullback.lift embΩ.curve.str toC0 htoC0_fst.symm ≫
              pullback.lift emb₀Ω.curve.str (q_C ≫ q₀) hw_hom) ≫ embΩ.curve.str =
            𝟙 _ ≫ embΩ.curve.str
          rw [Category.assoc, heC_hom_fst, heC_inv_fst, Category.id_comp]
        · change (pullback.lift embΩ.curve.str toC0 htoC0_fst.symm ≫
              pullback.lift emb₀Ω.curve.str (q_C ≫ q₀) hw_hom) ≫ q_emb = 𝟙 _ ≫ q_emb
          rw [Category.assoc, heC_hom_snd, ← Category.assoc, heC_inv_snd, htoC0_snd,
            Category.id_comp] }
  have heC_inv_fst : eC.inv ≫ emb₀Ω.curve.str = embΩ.curve.str := pullback.lift_fst _ _ _
  have heC_inv_snd : eC.inv ≫ q_C = toC0 := pullback.lift_snd _ _ _
  exact ⟨eC, heC_inv_fst, by rw [heC_inv_snd, htoC0_snd]⟩

set_option backward.isDefEq.respectTransparency false in
private lemma baseChange_bundle_iso {k k₀ Ω : Type u} [Field k] [Field k₀] [Field Ω]
    [Algebra k k₀] [Algebra k Ω] [Algebra k₀ Ω]
    {r : ℕ} (emb : NonDegenerateCurveEmbedding k r) :
    let φ_Ω : Spec (.of Ω) ⟶ Spec (.of k₀) := Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))
    let φ₀ : Spec (.of k₀) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k₀))
    let φ_kΩ : Spec (.of Ω) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
    let emb₀ := emb.baseChange k₀
    let emb₀Ω := emb₀.baseChange Ω
    let embΩ := emb.baseChange Ω
    let q_C : emb₀Ω.curve.toScheme ⟶ emb₀.curve.toScheme := pullback.snd φ_Ω emb₀.curve.str
    let q₀ : emb₀.curve.toScheme ⟶ emb.curve.toScheme := pullback.snd φ₀ emb.curve.str
    let q_emb : embΩ.curve.toScheme ⟶ emb.curve.toScheme := pullback.snd φ_kΩ emb.curve.str
    ∀ (eC : emb₀Ω.curve.toScheme ≅ embΩ.curve.toScheme),
      (eC.inv ≫ q_C) ≫ q₀ = q_emb →
      ∃ e_L : (Scheme.Modules.pullback eC.inv).obj emb₀Ω.bundle ≅ embΩ.bundle,
        ∀ j : Fin (r + 1),
          (e_L.hom.val.app (op ⊤)) (pullbackGlobalSections eC.inv emb₀Ω.bundle (emb₀Ω.sections j)) =
            embΩ.sections j := by
  intro φ_Ω φ₀ φ_kΩ emb₀ emb₀Ω embΩ q_C q₀ q_emb eC hq_eq
  obtain ⟨iso₃, hiso₃⟩ := pullback_obj_iso_of_eq hq_eq emb.bundle
  let iso₁ : (Scheme.Modules.pullback eC.inv).obj emb₀Ω.bundle ≅
      (Scheme.Modules.pullback (eC.inv ≫ q_C)).obj emb₀.bundle :=
    (Scheme.Modules.pullbackComp eC.inv q_C).app emb₀.bundle
  let iso₂ : (Scheme.Modules.pullback (eC.inv ≫ q_C)).obj emb₀.bundle ≅
      (Scheme.Modules.pullback ((eC.inv ≫ q_C) ≫ q₀)).obj emb.bundle :=
    (Scheme.Modules.pullbackComp (eC.inv ≫ q_C) q₀).app emb.bundle
  let e_L : (Scheme.Modules.pullback eC.inv).obj emb₀Ω.bundle ≅ embΩ.bundle :=
    iso₁ ≪≫ iso₂ ≪≫ iso₃
  refine ⟨e_L, fun j => ?_⟩
  have h1 : (iso₁.hom.val.app (op ⊤))
        (pullbackGlobalSections eC.inv ((Scheme.Modules.pullback q_C).obj emb₀.bundle)
          (pullbackGlobalSections q_C emb₀.bundle
            (pullbackGlobalSections q₀ emb.bundle (emb.sections j)))) =
      pullbackGlobalSections (eC.inv ≫ q_C) emb₀.bundle
        (pullbackGlobalSections q₀ emb.bundle (emb.sections j)) :=
    AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp eC.inv q_C emb₀.bundle
      (pullbackGlobalSections q₀ emb.bundle (emb.sections j))
  have h2 : (iso₂.hom.val.app (op ⊤))
        (pullbackGlobalSections (eC.inv ≫ q_C) emb₀.bundle
          (pullbackGlobalSections q₀ emb.bundle (emb.sections j))) =
      pullbackGlobalSections ((eC.inv ≫ q_C) ≫ q₀) emb.bundle (emb.sections j) :=
    AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp (eC.inv ≫ q_C) q₀
      emb.bundle (emb.sections j)
  calc
    (e_L.hom.val.app (op ⊤)) (pullbackGlobalSections eC.inv emb₀Ω.bundle (emb₀Ω.sections j))
        = (iso₃.hom.val.app (op ⊤)) ((iso₂.hom.val.app (op ⊤)) ((iso₁.hom.val.app (op ⊤))
            (pullbackGlobalSections eC.inv ((Scheme.Modules.pullback q_C).obj emb₀.bundle)
              (pullbackGlobalSections q_C emb₀.bundle
                (pullbackGlobalSections q₀ emb.bundle (emb.sections j)))))) := rfl
    _ = (iso₃.hom.val.app (op ⊤)) ((iso₂.hom.val.app (op ⊤))
          (pullbackGlobalSections (eC.inv ≫ q_C) emb₀.bundle
            (pullbackGlobalSections q₀ emb.bundle (emb.sections j)))) :=
          congrArg (fun u => (iso₃.hom.val.app (op ⊤)) ((iso₂.hom.val.app (op ⊤)) u)) h1
    _ = (iso₃.hom.val.app (op ⊤))
          (pullbackGlobalSections ((eC.inv ≫ q_C) ≫ q₀) emb.bundle (emb.sections j)) :=
          congrArg (iso₃.hom.val.app (op ⊤)) h2
    _ = embΩ.sections j := hiso₃ (emb.sections j)

set_option backward.isDefEq.respectTransparency false in
private lemma pencil_baseChange_hmatch {k k₀ Ω : Type u} [Field k] [Field k₀] [Field Ω]
    [Algebra k k₀] [Algebra k Ω] [Algebra k₀ Ω] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (M : Matrix (Fin 2) (Fin (r + 1)) Ω)
    (s : Fin 2 → Γ(((emb.baseChange k₀).baseChange Ω).bundle, ⊤))
    (hs_eq : ∀ a : Fin 2,
      s a = ∑ j : Fin (r + 1),
        NonDegenerateCurveEmbedding.scalarOfHom
          ((emb.baseChange k₀).baseChange Ω).curve.str (M a j) •
            ((emb.baseChange k₀).baseChange Ω).sections j)
    (eC : ((emb.baseChange k₀).baseChange Ω).curve.toScheme ≅ (emb.baseChange Ω).curve.toScheme)
    (heC_str : eC.inv ≫ ((emb.baseChange k₀).baseChange Ω).curve.str = (emb.baseChange Ω).curve.str)
    (e_L : (Scheme.Modules.pullback eC.inv).obj ((emb.baseChange k₀).baseChange Ω).bundle ≅
      (emb.baseChange Ω).bundle)
    (heL_sec : ∀ j : Fin (r + 1),
      (e_L.hom.val.app (op ⊤))
          (pullbackGlobalSections eC.inv ((emb.baseChange k₀).baseChange Ω).bundle
            (((emb.baseChange k₀).baseChange Ω).sections j)) =
        (emb.baseChange Ω).sections j) :
    ∀ a : Fin 2,
      (e_L.hom.val.app (op ⊤))
          (pullbackGlobalSections eC.inv ((emb.baseChange k₀).baseChange Ω).bundle (s a)) =
        ∑ j : Fin (r + 1),
          NonDegenerateCurveEmbedding.scalarOfHom (emb.baseChange Ω).curve.str (M a j) •
            (emb.baseChange Ω).sections j := fun a => by
  let emb₀ := emb.baseChange k₀
  let emb₀Ω := emb₀.baseChange Ω
  let LΩ := emb₀Ω.bundle
  let embΩ := emb.baseChange Ω
  let C_emb := embΩ.curve
  have hpb_s : pullbackGlobalSections eC.inv LΩ (s a) =
      ∑ j : Fin (r + 1), NonDegenerateCurveEmbedding.scalarOfHom C_emb.str (M a j) •
        pullbackGlobalSections eC.inv LΩ (emb₀Ω.sections j) := by
    rw [hs_eq a, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pullbackGlobalSections_smul]
    congr 1
    dsimp [NonDegenerateCurveEmbedding.scalarOfHom]
    have hc := congrArg Scheme.Hom.appTop heC_str
    rw [Scheme.Hom.comp_appTop] at hc
    exact congrArg (fun φ : CommRingCat.of Ω ⟶ Γ(C_emb.toScheme, ⊤) => φ (M a j))
      (congrArg ((Scheme.ΓSpecIso (.of Ω)).inv ≫ ·) hc)
  rw [hpb_s]
  change (e_L.hom.app ⊤) (∑ j : Fin (r + 1),
      NonDegenerateCurveEmbedding.scalarOfHom C_emb.str (M a j) •
        pullbackGlobalSections eC.inv LΩ (emb₀Ω.sections j)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Scheme.Modules.Hom.app_smul]
  exact congrArg (NonDegenerateCurveEmbedding.scalarOfHom C_emb.str (M a j) • ·) (heL_sec j)

set_option backward.isDefEq.respectTransparency false in
private lemma pencil_baseChange_pi_eq {k k₀ Ω : Type u} [Field k] [Field k₀] [Field Ω]
    [Algebra k k₀] [Algebra k Ω] [Algebra k₀ Ω] {r : ℕ}
    (hr : 2 ≤ r) (emb : NonDegenerateCurveEmbedding k r)
    (M : Matrix (Fin 2) (Fin (r + 1)) Ω)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1))
    (hM_unit : IsUnit (M.submatrix id (ι ∘ Fin.cast (by omega : 2 = (r + 1) - (r - 1)))).det)
    (s : Fin 2 → Γ(((emb.baseChange k₀).baseChange Ω).bundle, ⊤))
    (hs_eq : ∀ a : Fin 2,
      s a = ∑ j : Fin (r + 1),
        NonDegenerateCurveEmbedding.scalarOfHom
          ((emb.baseChange k₀).baseChange Ω).curve.str (M a j) •
            ((emb.baseChange k₀).baseChange Ω).sections j)
    (hs_gen : GeneratesStalks s)
    (eC : ((emb.baseChange k₀).baseChange Ω).curve.toScheme ≅ (emb.baseChange Ω).curve.toScheme)
    (heC_str : eC.inv ≫ ((emb.baseChange k₀).baseChange Ω).curve.str = (emb.baseChange Ω).curve.str)
    (e_L : (Scheme.Modules.pullback eC.inv).obj ((emb.baseChange k₀).baseChange Ω).bundle ≅
      (emb.baseChange Ω).bundle)
    (s_emb : Fin 2 → Γ((emb.baseChange Ω).bundle, ⊤))
    (hs_emb_eq : ∀ a : Fin 2, s_emb a = ∑ j : Fin (r + 1),
      NonDegenerateCurveEmbedding.scalarOfHom (emb.baseChange Ω).curve.str (M a j) •
        (emb.baseChange Ω).sections j)
    (hmatch : ∀ a : Fin 2,
      (e_L.hom.val.app (op ⊤))
          (pullbackGlobalSections eC.inv ((emb.baseChange k₀).baseChange Ω).bundle (s a)) =
        s_emb a)
    (hs_emb_gen : GeneratesStalks s_emb) :
    eC.inv ≫ (pencilCurveCover ((emb.baseChange k₀).baseChange Ω) M ι hM_unit s hs_eq hs_gen).toHom =
      (pencilCurveCover (emb.baseChange Ω) M ι hM_unit s_emb hs_emb_eq hs_emb_gen).toHom := by
  let CΩ := ((emb.baseChange k₀).baseChange Ω).curve
  let LΩ := ((emb.baseChange k₀).baseChange Ω).bundle
  let embΩ := emb.baseChange Ω
  let C_emb := embΩ.curve
  let L_emb := embΩ.bundle
  change eC.inv ≫ toProjectiveSpaceOver s hs_gen CΩ.str =
    toProjectiveSpaceOver s_emb hs_emb_gen C_emb.str
  apply pullback.hom_ext
  · rw [Category.assoc, toProjectiveSpaceOver_fst, heC_str, toProjectiveSpaceOver_fst]
  · rw [Category.assoc, toProjectiveSpaceOver_snd, toProjectiveSpaceOver_snd]
    let t_Ω : GeneratingTuple CΩ.toScheme 1 := ⟨LΩ, inferInstance, s, hs_gen⟩
    let t_emb : GeneratingTuple C_emb.toScheme 1 := ⟨L_emb, inferInstance, s_emb, hs_emb_gen⟩
    apply pointsOfHom_injective
    have hpin_Ω : IsPinned t_Ω (toProjectiveSpaceAtUniverse s hs_gen) :=
      ι_toProjectiveSpaceAtUniverse s hs_gen
    have heq_Ω : pointsOfHom (toProjectiveSpaceAtUniverse s hs_gen) = ⟦t_Ω⟧ :=
      Quotient.sound (isomorphic_tautological_of_isPinned hpin_Ω)
    have hpin_emb : IsPinned t_emb (toProjectiveSpaceAtUniverse s_emb hs_emb_gen) :=
      ι_toProjectiveSpaceAtUniverse s_emb hs_emb_gen
    have heq_emb : pointsOfHom (toProjectiveSpaceAtUniverse s_emb hs_emb_gen) = ⟦t_emb⟧ :=
      Quotient.sound (isomorphic_tautological_of_isPinned hpin_emb)
    rw [pointsOfHom_comp, heq_Ω, pullbackPoints_mk, heq_emb]
    exact Quotient.sound (isomorphic_of_crossMultiplies
      (crossMultiplies_of_isomorphic ⟨e_L, hmatch⟩))

private lemma pencil_baseChange_gen {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    {k₀ Ω : Type u} [Field k₀] [Field Ω] [Algebra k k₀] [Algebra k Ω] [Algebra k₀ Ω]
    [IsScalarTower k k₀ Ω]
    (M : Matrix (Fin 2) (Fin (r + 1)) Ω)
    (s : Fin 2 → Γ(((emb.baseChange k₀).baseChange Ω).bundle, ⊤))
    (hs_eq : ∀ a : Fin 2,
      s a = ∑ j : Fin (r + 1),
        NonDegenerateCurveEmbedding.scalarOfHom
          ((emb.baseChange k₀).baseChange Ω).curve.str (M a j) •
            ((emb.baseChange k₀).baseChange Ω).sections j)
    (hs_gen : GeneratesStalks s) :
    let emb₀Ω := (emb.baseChange k₀).baseChange Ω
    let embΩ := emb.baseChange Ω
    let s_emb : Fin 2 → Γ(embΩ.bundle, ⊤) := fun a =>
      ∑ j : Fin (r + 1), NonDegenerateCurveEmbedding.scalarOfHom embΩ.curve.str (M a j) •
        embΩ.sections j
    ∃ (eC : emb₀Ω.curve.toScheme ≅ embΩ.curve.toScheme)
      (e_L : (Scheme.Modules.pullback eC.inv).obj emb₀Ω.bundle ≅ embΩ.bundle)
      (_hs_emb_gen : GeneratesStalks s_emb),
      eC.inv ≫ emb₀Ω.curve.str = embΩ.curve.str ∧
      (∀ a : Fin 2,
        (e_L.hom.val.app (op ⊤)) (pullbackGlobalSections eC.inv emb₀Ω.bundle (s a)) = s_emb a) := by
  intro emb₀Ω embΩ s_emb
  obtain ⟨eC, heC_str, hq_eq⟩ := baseChange_curve_iso (k₀ := k₀) (Ω := Ω) emb
  obtain ⟨e_L, heL_sec⟩ := baseChange_bundle_iso (k₀ := k₀) (Ω := Ω) emb eC hq_eq
  have hmatch := pencil_baseChange_hmatch emb M s hs_eq eC heC_str e_L heL_sec
  have hs_emb_gen : GeneratesStalks s_emb :=
    generatesStalks_of_iso e_L
      (AlgebraicGeometry.generatesStalks_pullbackGlobalSections' eC.inv emb₀Ω.bundle s hs_gen)
      hmatch
  exact ⟨eC, e_L, hs_emb_gen, heC_str, hmatch⟩

private lemma pencil_baseChange_iso_cover {k : Type u} [Field k] {r : ℕ}
    (hr : 2 ≤ r) (emb : NonDegenerateCurveEmbedding k r)
    {k₀ Ω : Type u} [Field k₀] [Field Ω] [Algebra k k₀] [Algebra k Ω] [Algebra k₀ Ω]
    [IsScalarTower k k₀ Ω]
    (M : Matrix (Fin 2) (Fin (r + 1)) Ω)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1))
    (hM_unit : IsUnit (M.submatrix id (ι ∘ Fin.cast (by omega : 2 = (r + 1) - (r - 1)))).det)
    (s : Fin 2 → Γ(((emb.baseChange k₀).baseChange Ω).bundle, ⊤))
    (hs_eq : ∀ a : Fin 2,
      s a = ∑ j : Fin (r + 1),
        NonDegenerateCurveEmbedding.scalarOfHom
          ((emb.baseChange k₀).baseChange Ω).curve.str (M a j) •
            ((emb.baseChange k₀).baseChange Ω).sections j)
    (hs_gen : GeneratesStalks s)
    (hπ_simply :
      (pencilCurveCover ((emb.baseChange k₀).baseChange Ω) M ι hM_unit s hs_eq hs_gen).IsSimplyBranched) :
    let embΩ := emb.baseChange Ω
    let s_emb : Fin 2 → Γ(embΩ.bundle, ⊤) := fun a =>
      ∑ j : Fin (r + 1), NonDegenerateCurveEmbedding.scalarOfHom embΩ.curve.str (M a j) •
        embΩ.sections j
    ∃ hs_emb_gen : GeneratesStalks s_emb,
      (pencilCurveCover embΩ M ι hM_unit s_emb (fun _ => rfl) hs_emb_gen).IsSimplyBranched := by
  intro embΩ s_emb
  let emb₀Ω := (emb.baseChange k₀).baseChange Ω
  let π_Ω : CurveCover Ω emb₀Ω.curve (projectiveLine Ω) :=
    pencilCurveCover emb₀Ω M ι hM_unit s hs_eq hs_gen
  obtain ⟨eC, e_L, hs_emb_gen, heC_str, hmatch⟩ :=
    pencil_baseChange_gen emb M s hs_eq hs_gen
  let π_emb : CurveCover Ω embΩ.curve (projectiveLine Ω) :=
    pencilCurveCover embΩ M ι hM_unit s_emb (fun _ => rfl) hs_emb_gen
  have hpi_eq : eC.inv ≫ π_Ω.toHom = π_emb.toHom :=
    pencil_baseChange_pi_eq hr emb M ι hM_unit s hs_eq hs_gen eC heC_str e_L
      s_emb (fun _ => rfl) hmatch hs_emb_gen
  have hcomm_iso : π_Ω.toHom ≫ (Iso.refl (projectiveLine Ω).toScheme).hom = eC.hom ≫ π_emb.toHom := by
    rw [Iso.refl_hom, Category.comp_id, ← hpi_eq, ← Category.assoc, eC.hom_inv_id, Category.id_comp]
  exact ⟨hs_emb_gen,
    CurveCover.isSimplyBranched_of_isoCover π_Ω π_emb eC (Iso.refl _) hcomm_iso hπ_simply⟩

private lemma exists_point_simplyBranched_of_pencil {k : Type u} [Field k] {r : ℕ}
    (hr : 2 ≤ r) (emb : NonDegenerateCurveEmbedding k r)
    {k₀ Ω : Type u} [Field k₀] [Field Ω] [Algebra k k₀] [Algebra k Ω] [Algebra k₀ Ω]
    [IsScalarTower k k₀ Ω]
    (M : Matrix (Fin 2) (Fin (r + 1)) Ω)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1))
    (hM_unit : IsUnit (M.submatrix id (ι ∘ Fin.cast (by omega : 2 = (r + 1) - (r - 1)))).det)
    (s : Fin 2 → Γ(((emb.baseChange k₀).baseChange Ω).bundle, ⊤))
    (hs_eq : ∀ a : Fin 2,
      s a = ∑ j : Fin (r + 1),
        NonDegenerateCurveEmbedding.scalarOfHom
          ((emb.baseChange k₀).baseChange Ω).curve.str (M a j) •
            ((emb.baseChange k₀).baseChange Ω).sections j)
    (hs_gen : GeneratesStalks s)
    (hπ_simply :
      (pencilCurveCover ((emb.baseChange k₀).baseChange Ω) M ι hM_unit s hs_eq hs_gen).IsSimplyBranched) :
    ∃ (q : Spec (.of Ω) ⟶ (basePointFreeOpen emb).toScheme)
      (hq : q ≫ basePointFreeOver emb = Spec.map (CommRingCat.ofHom (algebraMap k Ω))),
      (curveCoverOfPoint emb q hq).IsSimplyBranched := by
  obtain ⟨hs_emb_gen, hπ_emb_simply⟩ :=
    pencil_baseChange_iso_cover hr emb M ι hM_unit s hs_eq hs_gen hπ_simply
  obtain ⟨q, hq, hiff⟩ := pointOfPencilMatrix emb M ι hM_unit (fun _ => rfl) hs_emb_gen
  exact ⟨q, hq, hiff.mpr hπ_emb_simply⟩

private lemma pencilMatrix_unit_minor {k₀ Ω : Type u} [Field k₀] [Field Ω] [Algebra k₀ Ω]
    {r : ℕ} (hr : 2 ≤ r) (B_mat : Matrix (Fin (r + 1)) (Fin (r + 1)) k₀)
    (hB_mat : IsUnit B_mat.det) (a_Ω : Fin (r + 1) → Ω)
    (ha_indep : AlgebraicIndependent k₀ a_Ω) :
    let M : Matrix (Fin 2) (Fin (r + 1)) Ω := fun a j =>
      if a = 0 then algebraMap k₀ Ω (B_mat 0 j)
      else ∑ i : Fin (r + 1), a_Ω i * algebraMap k₀ Ω (B_mat i j)
    ∃ (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1)),
      IsUnit (M.submatrix id (ι ∘ Fin.cast (by omega : 2 = (r + 1) - (r - 1)))).det := by
  intro M
  have hM_indep : ∀ c₀ c₁ : Ω, (∀ j, c₀ * M 0 j + c₁ * M 1 j = 0) → c₀ = 0 ∧ c₁ = 0 := by
    intro c₀ c₁ hsum
    let B_inv : Matrix (Fin (r + 1)) (Fin (r + 1)) k₀ := B_mat⁻¹
    have hBB : B_mat * B_inv = 1 := Matrix.mul_nonsing_inv B_mat hB_mat
    let M_raw : Fin 2 → Fin (r + 1) → Ω := fun a i =>
      if a = 0 then (if i = 0 then 1 else 0) else a_Ω i
    have hprod_raw : ∀ (l : Fin (r + 1)) (u : Fin 2),
        ∑ j : Fin (r + 1), M u j * algebraMap k₀ Ω (B_inv j l) = M_raw u l := by
      intro l u
      fin_cases u
      · calc
          ∑ j, M 0 j * algebraMap k₀ Ω (B_inv j l)
              = algebraMap k₀ Ω (∑ j, B_mat 0 j * B_inv j l) := by
                  simp [M, map_sum, map_mul]
          _ = algebraMap k₀ Ω ((B_mat * B_inv) 0 l) := rfl
          _ = M_raw 0 l := by
                rw [hBB, Matrix.one_apply]
                by_cases hl : l = 0
                · simp [M_raw, hl]
                · have hl' : (0 : Fin (r + 1)) ≠ l := fun h => hl h.symm
                  simp [M_raw, hl, hl']
      · calc
          ∑ j, M 1 j * algebraMap k₀ Ω (B_inv j l)
              = ∑ j, (∑ i, a_Ω i * algebraMap k₀ Ω (B_mat i j)) * algebraMap k₀ Ω (B_inv j l) := rfl
          _ = ∑ j, ∑ i, a_Ω i * algebraMap k₀ Ω (B_mat i j * B_inv j l) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [mul_assoc, ← map_mul]
          _ = ∑ i, ∑ j, a_Ω i * algebraMap k₀ Ω (B_mat i j * B_inv j l) := Finset.sum_comm
          _ = ∑ i, a_Ω i * algebraMap k₀ Ω (∑ j, B_mat i j * B_inv j l) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.mul_sum, ← map_sum]
          _ = ∑ i, a_Ω i * (if i = l then (1 : Ω) else 0) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                change a_Ω i * algebraMap k₀ Ω ((B_mat * B_inv) i l) = _
                rw [hBB, Matrix.one_apply]
                split_ifs with h <;> simp
          _ = a_Ω l := by simp
    have hraw : ∀ l : Fin (r + 1), c₀ * M_raw 0 l + c₁ * M_raw 1 l = 0 := fun l => by
      have hl : ∑ j, (c₀ * M 0 j + c₁ * M 1 j) * algebraMap k₀ Ω (B_inv j l) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hsum j, zero_mul]
      have hl' : (∑ j, (c₀ * M 0 j + c₁ * M 1 j) * algebraMap k₀ Ω (B_inv j l)) =
          c₀ * (∑ j, M 0 j * algebraMap k₀ Ω (B_inv j l)) +
            c₁ * (∑ j, M 1 j * algebraMap k₀ Ω (B_inv j l)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hl', hprod_raw l 0, hprod_raw l 1] at hl
      exact hl
    have hc1 : c₁ = 0 := by
      have h1 := hraw ⟨1, by omega⟩
      have h10 : (⟨1, by omega⟩ : Fin (r + 1)) ≠ 0 := by simp [Fin.ext_iff]
      simp only [M_raw, ↓reduceIte, ite_eq_right h10, mul_zero, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_right (ha_indep.ne_zero ⟨1, by omega⟩)
    have hc0 : c₀ = 0 := by
      have h0 := hraw 0
      simp only [M_raw, ↓reduceIte, mul_one, hc1, zero_mul, add_zero] at h0
      exact h0
    exact ⟨hc0, hc1⟩
  have hM0_ne : ∃ i₀ : Fin (r + 1), M 0 i₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have h0 := (hM_indep 1 0 fun j => by rw [hnone j, mul_zero, zero_mul, add_zero]).1
    exact one_ne_zero h0
  obtain ⟨i₀, hi₀⟩ := hM0_ne
  have hj₀_ex : ∃ j₀ : Fin (r + 1), M 0 i₀ * M 1 j₀ - M 0 j₀ * M 1 i₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have h0 := (hM_indep (M 1 i₀) (-M 0 i₀) fun j => by linear_combination -(hnone j)).2
    exact hi₀ (neg_eq_zero.mp h0)
  obtain ⟨j₀, hj₀⟩ := hj₀_ex
  have hij : i₀ ≠ j₀ := by
    rintro rfl
    exact hj₀ (by ring)
  let ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1) :=
    ⟨fun k => if k.1 = 0 then i₀ else j₀, fun a b hab => by
      by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · simp [ha0, hb0] at hab; exact absurd hab hij
      · simp [ha0, hb0] at hab; exact absurd hab.symm hij
      · have ha1 : a.1 = 1 := by omega
        have hb1 : b.1 = 1 := by omega
        exact Fin.ext (ha1.trans hb1.symm)⟩
  refine ⟨ι, Ne.isUnit ?_⟩
  rw [Matrix.det_fin_two]
  dsimp [Matrix.submatrix]
  have h0 : ι (Fin.cast (by omega : 2 = (r + 1) - (r - 1)) 0) = i₀ := by
    change (if (Fin.cast (by omega : 2 = (r + 1) - (r - 1)) (0 : Fin 2)).1 = 0 then i₀ else j₀) = i₀
    simp
  have h1 : ι (Fin.cast (by omega : 2 = (r + 1) - (r - 1)) 1) = j₀ := by
    change (if (Fin.cast (by omega : 2 = (r + 1) - (r - 1)) (1 : Fin 2)).1 = 0 then i₀ else j₀) = j₀
    simp
  rw [h0, h1]
  exact hj₀

set_option backward.isDefEq.respectTransparency false in
private lemma exists_simplyBranched_over_algClosure_pencil {k : Type u} [Field k] [CharZero k]
    {r : ℕ} (hr : 2 ≤ r) (emb : NonDegenerateCurveEmbedding k r)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    [Algebra k Ω] [Algebra (AlgebraicClosure k) Ω] [IsScalarTower k (AlgebraicClosure k) Ω]
    (a_Ω : Fin (r + 1) → Ω) (ha_indep : AlgebraicIndependent (AlgebraicClosure k) a_Ω) :
    ∃ (q : Spec (.of Ω) ⟶ (basePointFreeOpen emb).toScheme)
      (hq : q ≫ basePointFreeOver emb = Spec.map (CommRingCat.ofHom (algebraMap k Ω))),
      (curveCoverOfPoint emb q hq).IsSimplyBranched := by
  classical
  let k₀ := AlgebraicClosure k
  have _ : CharZero k₀ := charZero_of_injective_algebraMap (RingHom.injective (algebraMap k k₀))
  obtain ⟨B_mat, hB_mat, b, hb_gen, hb_closed, hb_eq, hU₀, hgen_U0, hx0, hx_indep,
      hsimple_zero⟩ := exists_simpleZero_hyperplane_section hr emb
  let emb₀ := emb.baseChange k₀
  let C₀ := emb₀.curve
  let L₀ := emb₀.bundle
  let U₀ := nvOpen L₀ (b 0)
  let A₀ := Γ(C₀.toScheme, U₀)
  let _ : Algebra k₀ A₀ := curveAffineAlgebra b
  have hfiber : ∀ c_Ω : Ω, curveFiberNoTripleOrBitangent k₀ Ω r C₀ L₀ b a_Ω c_Ω := fun c_Ω =>
    no_triple_or_bitangent_fiber hr C₀ b hb_gen hb_closed hU₀ hx0 hx_indep a_Ω ha_indep c_Ω
  let φ_Ω : Spec (.of Ω) ⟶ Spec (.of k₀) := Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))
  let emb₀Ω := emb₀.baseChange Ω
  let CΩ := emb₀Ω.curve
  let LΩ := emb₀Ω.bundle
  let q_C : CΩ.toScheme ⟶ C₀.toScheme := pullback.snd φ_Ω C₀.str
  let b_Ω : Fin (r + 1) → Γ(LΩ, ⊤) := fun a => pullbackGlobalSections q_C L₀ (b a)
  let s : Fin 2 → Γ(LΩ, ⊤) := fun a =>
    if a = 0 then b_Ω 0
    else ∑ i : Fin (r + 1), NonDegenerateCurveEmbedding.scalarOfHom CΩ.str (a_Ω i) • b_Ω i
  let M : Matrix (Fin 2) (Fin (r + 1)) Ω := fun a j =>
    if a = 0 then algebraMap k₀ Ω (B_mat 0 j)
    else ∑ i : Fin (r + 1), a_Ω i * algebraMap k₀ Ω (B_mat i j)
  have hpb_scalar_smul : ∀ (c : k₀) (t : Γ(L₀, ⊤)),
      pullbackGlobalSections q_C L₀ (NonDegenerateCurveEmbedding.scalarOfHom C₀.str c • t) =
      NonDegenerateCurveEmbedding.scalarOfHom CΩ.str (algebraMap k₀ Ω c) •
        pullbackGlobalSections q_C L₀ t := fun c t => by
    rw [pullbackGlobalSections_smul]
    congr 1
    dsimp [NonDegenerateCurveEmbedding.scalarOfHom]
    have hcond := congrArg Scheme.Hom.appTop (pullback.condition (f := φ_Ω) (g := C₀.str))
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hcond
    change φ_Ω.appTop ≫ CΩ.str.appTop = C₀.str.appTop ≫ q_C.appTop at hcond
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k₀ Ω))
    calc
      q_C.appTop (C₀.str.appTop ((Scheme.ΓSpecIso (.of k₀)).inv c))
          = (C₀.str.appTop ≫ q_C.appTop) ((Scheme.ΓSpecIso (.of k₀)).inv c) := rfl
      _ = (φ_Ω.appTop ≫ CΩ.str.appTop) ((Scheme.ΓSpecIso (.of k₀)).inv c) := by rw [← hcond]
      _ = CΩ.str.appTop (φ_Ω.appTop ((Scheme.ΓSpecIso (.of k₀)).inv c)) := rfl
      _ = CΩ.str.appTop ((Scheme.ΓSpecIso (.of Ω)).inv (algebraMap k₀ Ω c)) := by
            congr 1
            exact congrArg (fun φ : CommRingCat.of k₀ ⟶ Γ(Spec (.of Ω), ⊤) => φ c) hnat.symm
  have hb_Ω_eq : ∀ a : Fin (r + 1),
      b_Ω a = ∑ j : Fin (r + 1),
        NonDegenerateCurveEmbedding.scalarOfHom CΩ.str (algebraMap k₀ Ω (B_mat a j)) •
          emb₀Ω.sections j := fun a => by
    dsimp [b_Ω]
    rw [hb_eq a, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact hpb_scalar_smul (B_mat a j) (emb₀.sections j)
  have hs_eq : ∀ a : Fin 2,
      s a = ∑ j : Fin (r + 1), NonDegenerateCurveEmbedding.scalarOfHom CΩ.str (M a j) •
        emb₀Ω.sections j := fun a => by
    fin_cases a
    · simp only [s, M, ↓reduceIte, Fin.zero_eta]
      exact hb_Ω_eq 0
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [s, M, ite_eq_right h10, Fin.mk_one]
      have hdist : ∀ i : Fin (r + 1),
          NonDegenerateCurveEmbedding.scalarOfHom CΩ.str (a_Ω i) • b_Ω i =
            ∑ j : Fin (r + 1), NonDegenerateCurveEmbedding.scalarOfHom CΩ.str
              (a_Ω i * algebraMap k₀ Ω (B_mat i j)) • emb₀Ω.sections j := fun i => by
        rw [hb_Ω_eq i, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, ← NonDegenerateCurveEmbedding.scalarOfHom_mul]
      simp_rw [hdist]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      dsimp [NonDegenerateCurveEmbedding.scalarOfHom]
      simp only [map_sum]
  obtain ⟨ι, hM_unit⟩ := pencilMatrix_unit_minor hr B_mat hB_mat a_Ω ha_indep
  let U₀_Ω : CΩ.toScheme.Opens := q_C ⁻¹ᵁ U₀
  have hU₀_Ω_nv : U₀_Ω = nvOpen LΩ (s 0) := by
    change q_C ⁻¹ᵁ nvOpen L₀ (b 0) = nvOpen LΩ (b_Ω 0)
    exact (Stacks.RatioPullback.nvOpen_pullbackGlobalSections q_C L₀ (b 0)).symm
  have _ : IsAffineHom q_C :=
    MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsAffineHom φ_Ω))
  have hU₀_Ω : IsAffineOpen U₀_Ω := hU₀.preimage q_C
  have hs0_def : s 0 = b_Ω 0 := rfl
  have hs1_def : s 1 =
      ∑ i : Fin (r + 1), NonDegenerateCurveEmbedding.scalarOfHom CΩ.str (a_Ω i) • b_Ω i := by
    dsimp [s]
  have h_nonvanish : ∀ z : CΩ.toScheme, z ∉ U₀_Ω →
      ∃ (j₀ : Fin (r + 1)) (V_z : C₀.toScheme.Opens) (hz₀V : q_C z ∈ V_z)
        (hV_le : V_z ≤ nvOpen L₀ (b j₀)) (u_factor : Γ(CΩ.toScheme, q_C ⁻¹ᵁ V_z)),
        q_C z ≠ genericPoint C₀.toScheme ∧
        IsLocalRing.maximalIdeal (C₀.toScheme.presheaf.stalk (q_C z)) =
          Ideal.span (Singleton.singleton ((C₀.toScheme.presheaf.germ V_z (q_C z) hz₀V).hom
            (div (b j₀) hV_le (resT V_z (b 0))))) ∧
        resT (q_C ⁻¹ᵁ V_z) (s 1) = u_factor • resT (q_C ⁻¹ᵁ V_z) (b_Ω j₀) ∧
        IsUnit ((CΩ.toScheme.presheaf.germ (q_C ⁻¹ᵁ V_z) z hz₀V).hom u_factor) ∧
        z ∈ nvOpen LΩ (s 1) := fun z hz => by
    obtain ⟨j₀, V_z, hz₀V, hV_le, u_factor, h1, h2, h3, h4, h5⟩ :=
      exists_nonvanishing_outside_U0 emb₀ b hgen_U0 hsimple_zero a_Ω ha_indep z hz
    exact ⟨j₀, V_z, hz₀V, hV_le, u_factor, h1, h2, hs1_def ▸ h3, h4, hs1_def ▸ h5⟩
  have hs_gen : GeneratesStalks s := by
    refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun z => ?_
    by_cases hz : z ∈ U₀_Ω
    · refine ⟨0, ?_⟩
      change z ∈ nvOpen LΩ (s 0)
      exact hU₀_Ω_nv ▸ hz
    · obtain ⟨_, _, _, _, _, _, _, _, _, hz_s1⟩ := h_nonvanish z hz
      exact ⟨1, hz_s1⟩
  let π_Ω : CurveCover Ω CΩ (projectiveLine Ω) :=
    pencilCurveCover emb₀Ω M ι hM_unit s hs_eq hs_gen
  have hpi_toHom : π_Ω.toHom = toProjectiveSpaceOver s hs_gen CΩ.str := rfl
  have hpre_U : π_Ω.toHom ⁻¹ᵁ projectiveSpaceOver.standardChart 1 (Spec (.of Ω)) 0 = U₀_Ω := by
    rw [Stacks.AmpleImmersionReduction.preimage_standardChart s hs_gen π_Ω.toHom
      (fun a => by rw [hpi_toHom]; exact ι_toProjectiveSpaceOver s hs_gen CΩ.str a) 0,
      hU₀_Ω_nv]
  have hU₀_Ω_nv' : U₀_Ω ≤ nvOpen LΩ (s 0) := hU₀_Ω_nv.le
  have hπ_simply : π_Ω.IsSimplyBranched := by
    refine ⟨generic_etale_of_charZero π_Ω, fun gp => ?_⟩
    let P1 := projectiveLine Ω
    let y_pt := gp.toHom default
    by_cases hy_gen : y_pt = genericPoint P1.toScheme
    · left
      refine generic_etale_of_charZero π_Ω gp ?_
      rw [show gp.toHom default = y_pt from rfl, hy_gen]
      exact genericPoint_spec P1.toScheme
    · by_cases hyV : y_pt ∈ projectiveSpaceOver.standardChart 1 (Spec (.of Ω)) 0
      · exact simplyBranched_standardChart_case hr emb₀ b hU₀ hx0 hx_indep a_Ω ha_indep
          hfiber s hs0_def hs1_def hs_gen π_Ω hpi_toHom hpre_U hU₀_Ω_nv' hU₀_Ω gp hy_gen hyV
      · left
        exact etale_outside_U0_case emb₀ b a_Ω s hs0_def hs_gen π_Ω hpi_toHom hpre_U
          h_nonvanish gp hyV
  exact exists_point_simplyBranched_of_pencil hr emb M ι hM_unit s hs_eq hs_gen hπ_simply

private lemma exists_algIndep_extension (k : Type u) [Field k] [CharZero k] (r : ℕ) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : CharZero Ω)
      (_ : Algebra k Ω) (_ : Algebra (AlgebraicClosure k) Ω)
      (_ : IsScalarTower k (AlgebraicClosure k) Ω) (a_Ω : Fin (r + 1) → Ω),
      AlgebraicIndependent (AlgebraicClosure k) a_Ω := by
  classical
  let k₀ := AlgebraicClosure k
  let R_mv := MvPolynomial (Fin (r + 1)) k₀
  let K_mv := FractionRing R_mv
  let Ω := AlgebraicClosure K_mv
  have instTower : IsScalarTower k k₀ Ω :=
    ⟨fun a b c => by
      have ha : algebraMap k Ω a = algebraMap k₀ Ω (algebraMap k k₀ a) := by
        rw [IsScalarTower.algebraMap_apply k K_mv Ω,
          IsScalarTower.algebraMap_apply k₀ K_mv Ω]
        exact congrArg (algebraMap K_mv Ω)
          (congrArg (algebraMap R_mv K_mv) (IsScalarTower.algebraMap_apply k k₀ R_mv a))
      simp_rw [Algebra.smul_def]
      rw [map_mul, mul_assoc, ← ha]⟩
  have _ : CharZero k₀ := charZero_of_injective_algebraMap (RingHom.injective (algebraMap k k₀))
  have instCharΩ : CharZero Ω := charZero_of_injective_algebraMap (RingHom.injective (algebraMap k₀ Ω))
  let a_Ω : Fin (r + 1) → Ω := fun a => algebraMap R_mv Ω (MvPolynomial.X a)
  have ha_indep : AlgebraicIndependent k₀ a_Ω := by
    let f_mv : R_mv →ₐ[k₀] Ω := IsScalarTower.toAlgHom k₀ R_mv Ω
    have hf_inj : Function.Injective f_mv :=
      (RingHom.injective (algebraMap K_mv Ω)).comp (IsFractionRing.injective R_mv K_mv)
    exact (f_mv.algebraicIndependent_iff hf_inj).mpr (MvPolynomial.algebraicIndependent_X _ _)
  exact ⟨Ω, inferInstance, inferInstance, instCharΩ, inferInstance, inferInstance, instTower,
    a_Ω, ha_indep⟩

private lemma exists_simplyBranched_ge_two {k : Type u} [Field k] [CharZero k] {r : ℕ}
    (hr : 2 ≤ r) (emb : NonDegenerateCurveEmbedding k r) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω)
      (q : Spec (.of Ω) ⟶ (basePointFreeOpen emb).toScheme)
      (hq : q ≫ basePointFreeOver emb = Spec.map (CommRingCat.ofHom (algebraMap k Ω))),
      (curveCoverOfPoint emb q hq).IsSimplyBranched := by
  obtain ⟨Ω, instF, instAC, instCZ, instAk, instAk0, instTw, a_Ω, ha_indep⟩ :=
    exists_algIndep_extension k r
  obtain ⟨q, hq, hsb⟩ :=
    @exists_simplyBranched_over_algClosure_pencil k _ _ r hr emb Ω instF instAC instCZ
      instAk instAk0 instTw a_Ω ha_indep
  exact ⟨Ω, instF, instAk, q, hq, hsb⟩

/-- The simply branched locus `Ω_C ⊆ G°` is always non-empty for any non-degenerate curve
embedding in characteristic `0` (over `k̄` for `r = 1`, and via generic hyperplane pencil
for `r ≥ 2`). -/
theorem nonempty_simplyBranchedLocus {k : Type u} [Field k] [CharZero k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    (simplyBranchedLocus emb).Nonempty := by
  by_cases hr : r = 1
  · subst hr
    obtain ⟨q, hq, hsb⟩ := exists_simplyBranched_rank_one emb
    exact ⟨q default, (mem_simplyBranchedLocus_iff_point emb q hq).mpr hsb⟩
  · have hr2 : 2 ≤ r := by
      have := emb.one_le_rank
      omega
    obtain ⟨Ω, _, _, q, hq, hsb⟩ := exists_simplyBranched_ge_two hr2 emb
    exact ⟨q default, (mem_simplyBranchedLocus_iff_point emb q hq).mpr hsb⟩

/-- **Existence of a `k̄`-rational Lefschetz pencil** (proved here following Katz, *SGA 7 II*,
Exposé XVII, Thm. 2.5): given openness of the simply branched locus, there exists a `k̄`-point of
`G°` whose associated pencil `C_{k̄} ⟶ ℙ¹_{k̄}` is simply branched. -/
theorem exists_simplyBranched_algClosure {k : Type u} [Field k] [CharZero k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (hOpen : IsOpenSimplyBranchedHypothesis k) :
    ∃ (q : Spec (.of (AlgebraicClosure k)) ⟶ (basePointFreeOpen emb).toScheme)
      (hq : q ≫ basePointFreeOver emb =
        Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))),
      (curveCoverOfPoint emb q hq).IsSimplyBranched := by
  let k₀ := AlgebraicClosure k
  obtain ⟨x, hx⟩ := nonempty_simplyBranchedLocus emb
  have hΩ_gr_open : IsOpen ((basePointFreeOpen emb).ι.base '' simplyBranchedLocus emb) :=
    isOpen_simplyBranchedLocus_grassmannian emb hOpen
  let 𝒰 := grassmannianChartAffineCover k (r - 1) (r + 1)
  obtain ⟨ι, y, hy⟩ := 𝒰.exists_eq ((basePointFreeOpen emb).ι.base x)
  let ι₀ : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1) := ι
  let R := MvPolynomial (ChartIndex.{u} ι₀) k
  let chart : Spec (.of R) ⟶ Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k)) :=
    grassmannianChartAffine k (r - 1) (r + 1) ι₀
  let U_chart : Set (Spec (.of R)) := chart ⁻¹' ((basePointFreeOpen emb).ι.base '' simplyBranchedLocus emb)
  have hU_open : IsOpen U_chart := hΩ_gr_open.preimage chart.continuous
  have hy_mem : y ∈ U_chart := by
    show chart.base y ∈ (basePointFreeOpen emb).ι.base '' simplyBranchedLocus emb
    change (𝒰.f ι).base y ∈ (basePointFreeOpen emb).ι.base '' simplyBranchedLocus emb
    rw [hy]
    exact ⟨x, hx, rfl⟩
  obtain ⟨_, ⟨f, rfl⟩, hy_f, hf_sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hy_mem hU_open
  have hf_ne : f ≠ 0 := fun h0 => by
    have hy0 : y ∈ PrimeSpectrum.basicOpen (0 : R) := h0 ▸ hy_f
    have h0_mem : (0 : R) ∉ (y : PrimeSpectrum R).asIdeal :=
      (PrimeSpectrum.mem_basicOpen (0 : R) (y : PrimeSpectrum R)).mp hy0
    exact h0_mem (Ideal.zero_mem _)
  have _ : CharZero k₀ := charZero_of_injective_algebraMap (RingHom.injective (algebraMap k k₀))
  let p : MvPolynomial (ChartIndex.{u} ι₀) k₀ := MvPolynomial.map (algebraMap k k₀) f
  have hp_ne : p ≠ 0 := by
    intro h0
    apply hf_ne
    exact MvPolynomial.map_injective (algebraMap k k₀) (RingHom.injective (algebraMap k k₀))
      (h0.trans (map_zero _).symm)
  have hc_ex : ∃ c : ChartIndex.{u} ι₀ → k₀, MvPolynomial.eval c p ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hp_ne (MvPolynomial.funext hnone)
  obtain ⟨c, hc_ne⟩ := hc_ex
  let φ : R →+* k₀ := MvPolynomial.eval₂Hom (algebraMap k k₀) c
  have hφ_eq : φ = (MvPolynomial.eval c).comp (MvPolynomial.map (algebraMap k k₀)) :=
    MvPolynomial.ringHom_ext (fun a => by simp [φ]) (fun i => by simp [φ])
  have hφf_ne : φ f ≠ 0 := by
    rw [hφ_eq]
    exact hc_ne
  let q_spec : Spec (.of k₀) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom φ)
  have hq_spec_mem : q_spec default ∈ PrimeSpectrum.basicOpen f := by
    refine (PrimeSpectrum.mem_basicOpen f (q_spec default : PrimeSpectrum R)).mpr ?_
    have hq_comap : (q_spec default : PrimeSpectrum R) = PrimeSpectrum.comap φ default := by
      dsimp [q_spec]
      rw [Spec.map_apply (CommRingCat.ofHom φ) default, CommRingCat.hom_ofHom]
      exact congrArg (PrimeSpectrum.comap φ) (Subsingleton.elim _ _)
    rw [hq_comap, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    intro hf_in
    exact (default : PrimeSpectrum k₀).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hf_in (Ne.isUnit hφf_ne))
  have hq_mem_gr : (q_spec ≫ chart).base default ∈
      (basePointFreeOpen emb).ι.base '' simplyBranchedLocus emb :=
    hf_sub hq_spec_mem
  have hrange : Set.range (q_spec ≫ chart).base ⊆ Set.range (basePointFreeOpen emb).ι.base := by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w default]
    exact Set.image_subset_range _ _ hq_mem_gr
  let q : Spec (.of k₀) ⟶ (basePointFreeOpen emb).toScheme :=
    IsOpenImmersion.lift (basePointFreeOpen emb).ι (q_spec ≫ chart) hrange
  have hq_lift : q ≫ (basePointFreeOpen emb).ι = q_spec ≫ chart :=
    IsOpenImmersion.lift_fac _ _ _
  have hq_over : q ≫ basePointFreeOver emb = Spec.map (CommRingCat.ofHom (algebraMap k k₀)) := by
    dsimp [basePointFreeOver]
    rw [← Category.assoc, hq_lift, Category.assoc, grassmannianChartAffine_over,
      ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun r => MvPolynomial.eval₂Hom_C _ _ r)
  have hq_in : q default ∈ simplyBranchedLocus emb := by
    have heq_gr : (basePointFreeOpen emb).ι.base (q default) = (q_spec ≫ chart).base default :=
      congrArg (fun f : Spec (.of k₀) ⟶ Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k)) =>
        f.base default) hq_lift
    rw [← heq_gr] at hq_mem_gr
    obtain ⟨w, hw_mem, hw_eq⟩ := hq_mem_gr
    exact ((basePointFreeOpen emb).ι.isOpenEmbedding.injective hw_eq) ▸ hw_mem
  exact ⟨q, hq_over, (mem_simplyBranchedLocus_iff_point emb q hq_over).mp hq_in⟩

/-- **Lemma 3.1** (Spencer, *Simply Branched Covers of Curves*, Lemma 3.1):
given the §2 deformation openness theorem (`hOpen : IsOpenSimplyBranchedHypothesis k`),
the simply branched locus `Ω_C` is Zariski open in `Gr(r - 2, ℙ^r_k)`, non-empty,
and admits a `k̄`-point. -/
theorem lemma_3_1_of_open {k : Type u} [Field k] [CharZero k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (hOpen : IsOpenSimplyBranchedHypothesis k) :
    IsOpen ((basePointFreeOpen emb).ι.base '' simplyBranchedLocus emb) ∧
      ((basePointFreeOpen emb).ι.base '' simplyBranchedLocus emb).Nonempty ∧
      ∃ (q : Spec (.of (AlgebraicClosure k)) ⟶ (basePointFreeOpen emb).toScheme)
        (hq : q ≫ basePointFreeOver emb =
          Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))),
        (curveCoverOfPoint emb q hq).IsSimplyBranched := by
  obtain ⟨x, hx⟩ := nonempty_simplyBranchedLocus emb
  exact ⟨isOpen_simplyBranchedLocus_grassmannian emb hOpen,
    ⟨(basePointFreeOpen emb).ι.base x, x, hx, rfl⟩,
    exists_simplyBranched_algClosure emb hOpen⟩

end LefschetzPencilExistence

end SimplyBranched
