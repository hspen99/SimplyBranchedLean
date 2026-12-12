/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.EtaleCohomologyDefs
public import SimplyBranched.Conductors.DDMM.GraphCohomology
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.CohomologyPullbackMap
public import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Fiber

/-!
# Nodal Geometry and the Normalization Short Complex on the Special Fibre

For a semistable model `M : SemistableModel p L H` with special fibre `X₀ = M.specialFibre`,
normalization maps `ν_v : C_v ⟶ X₀`, and nodes `nodeIso e`, this file proves:

1. **Nodal closed points & geometric lifts**:
   - `node_isClosed`, `p_src_isClosed`, `p_dst_isClosed`: every nodal point of `X₀` and both of its
     preimages `p_src e`, `p_dst e` in the normalization components are closed points.
   - `nodeClosedPoint`, `pSrcPoint`, `pDstPoint`: canonical `k̄`-points `Spec k̄ ⟶ X₀` and
     `Spec k̄ ⟶ C_v` with compatibility identities `pSrcPoint_comp_ν`, `pDstPoint_comp_ν`,
     `nodeClosedPoint_comp_specialAut`, `pSrcPoint_comp_compIso_wild`,
     `pDstPoint_comp_compIso_wild`.
   - `eq_comp_pointOfClosedPoint` and `existsUnique_geomLift_of_smooth`: classification of
     geometric lifts at nodal and smooth points of `X₀`.
2. **Constant-sheaf pushforward units & the normalization short complex**:
   - `constSheafPushforwardUnit` and its terminal-section, naturality, composition, sheafification,
     and counit-pasting identities (`smallEtalePullbackAbComp'_inv_counit`).
   - `normShortComplexObj` and `normShortComplex`:
     `0 → A_{X₀} → ⨁_{v : V} (ν_v)_* A_{C_v} → ⨁_{e : E} (i_e)_* A_{Spec k̄} → 0`
     on `M.specialFibre.smallEtaleTopology`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.EtaleCohomology
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-! ## Section 1: Nodal Closed Points, Component Morphisms, and Geometric Lifts -/

section NodalGeometry

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

/-- Structure morphism `X₀ ⟶ Spec k̄` of the geometric special fibre. -/
abbrev specialFibreStr (M : SemistableModel p L H) :
    M.specialFibre ⟶ Spec (.of (residueAlgCl L)) :=
  Limits.pullback.snd M.model.str (closedPointMorph L)

instance specialFibreStr_isProper (M : SemistableModel p L H) :
    IsProper (specialFibreStr M) :=
  have _ : IsProper M.model.str := M.model.proper
  inferInstance

lemma isClosedImmersion_sigmaι {ι : Type u} [Small.{u} ι] (F : ι → Scheme.{u}) (i : ι) :
    IsClosedImmersion (Limits.Sigma.ι F i) := by
  refine IsClosedImmersion.of_isPreimmersion (Limits.Sigma.ι F i) ?_
  have hrange : Set.range (Limits.Sigma.ι F i) =
      (AlgebraicGeometry.sigmaMk F) '' {q : Σ j, F j | q.1 = i} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨i, x⟩, rfl, AlgebraicGeometry.sigmaMk_mk F i x⟩
    · rintro ⟨⟨j, x⟩, rfl, rfl⟩
      exact ⟨x, (AlgebraicGeometry.sigmaMk_mk F j x).symm⟩
  rw [hrange]
  refine (AlgebraicGeometry.sigmaMk F).isClosedMap _ (isClosed_sigma_iff.mpr fun j => ?_)
  by_cases hij : j = i
  · convert isClosed_univ; ext y; exact iff_true_intro hij
  · convert isClosed_empty; ext y; exact iff_false_intro hij

instance instIsFiniteNuV (M : SemistableModel p L H) (v : M.graph.V) :
    IsFinite (M.norm.ν_v v) := by
  let F : M.graph.V → Scheme.{u} := fun w => (M.graph.C w).toScheme
  have _ : IsClosedImmersion (Limits.Sigma.ι F v) := isClosedImmersion_sigmaι F v
  have _ : IsFinite (Limits.Sigma.desc M.norm.ν_v) := M.norm.ν_finite
  have hcomp : Limits.Sigma.ι F v ≫ Limits.Sigma.desc M.norm.ν_v = M.norm.ν_v v :=
    Limits.Sigma.ι_comp_desc M.norm.ν_v v
  rw [← hcomp]
  infer_instance

/-- Every element of `residueAlgCl L` satisfies `a ^ n = a` for some `n ≥ 2`. -/
private lemma residueAlgCl_exists_pow_eq (hproperK : ProperSpace K) (a : residueAlgCl L) :
    ∃ n : ℕ, 2 ≤ n ∧ a ^ n = a := by
  by_cases ha : a = 0
  · exact ⟨2, le_rfl, by simp [ha]⟩
  · have _ : Finite (IsLocalRing.ResidueField (normRingOfIntegers L)) :=
      @normRingOfIntegers_finite_residueField K L _ _ hproperK _ _ _ _
    let kL := IsLocalRing.ResidueField (normRingOfIntegers L)
    let E : IntermediateField kL (residueAlgCl L) := IntermediateField.adjoin kL {a}
    have halg : IsIntegral kL a := ((AlgebraicClosure.isAlgebraic kL).isAlgebraic a).isIntegral
    have _ : FiniteDimensional kL E :=
      IntermediateField.adjoin.finiteDimensional halg
    have _ : Finite E := Module.finite_of_finite kL
    let powE : ℕ → E := fun m => ⟨a ^ m, Subalgebra.pow_mem E.toSubalgebra
      (IntermediateField.subset_adjoin kL {a} (Set.mem_singleton a)) m⟩
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite powE
    have hij : ∀ {r s : ℕ}, r < s → a ^ r = a ^ s → ∃ n : ℕ, 2 ≤ n ∧ a ^ n = a := by
      intro r s hlt hrs
      have h1 : a ^ (s - r) = 1 := by
        have hmul : a ^ r * a ^ (s - r) = a ^ r * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hrs]
        exact mul_left_cancel₀ (pow_ne_zero r ha) hmul
      refine ⟨s - r + 1, by omega, ?_⟩
      rw [pow_succ, h1, one_mul]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hij hlt (congrArg Subtype.val heq)
    · exact hij hgt (congrArg Subtype.val heq.symm)

/-- The formal nodal ring `k[[u, v]] / (u·v)` is local with residue field isomorphic to `k`. -/
private lemma mvPowerSeriesQuot_residueField_equiv (k : Type u) [Field k] :
    let R := MvPowerSeries (Fin 2) k ⧸
      Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) * MvPowerSeries.X 1}
    ∃ (_ : IsLocalRing R), Nonempty (IsLocalRing.ResidueField R ≃+* k) := by
  intro R
  let I : Ideal (MvPowerSeries (Fin 2) k) :=
    Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) * MvPowerSeries.X 1}
  let ε : R →+* k := Ideal.Quotient.lift I MvPowerSeries.constantCoeff (by
    intro f hf
    rw [Ideal.mem_span_singleton] at hf
    obtain ⟨g, rfl⟩ := hf
    simp [map_mul, MvPowerSeries.constantCoeff_X])
  have hε_surj : Function.Surjective ε := fun c =>
    ⟨Ideal.Quotient.mk I (MvPowerSeries.C c), by
      dsimp only [ε]
      rw [Ideal.Quotient.lift_mk, MvPowerSeries.constantCoeff_C]⟩
  have hunit_iff : ∀ r : R, IsUnit r ↔ ε r ≠ 0 := by
    intro r
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    constructor
    · intro hu h0
      have hu' : IsUnit (ε (Ideal.Quotient.mk I f)) := hu.map ε
      rw [h0] at hu'
      exact not_isUnit_zero hu'
    · intro hne
      dsimp only [ε] at hne
      rw [Ideal.Quotient.lift_mk] at hne
      have hc : IsUnit (MvPowerSeries.constantCoeff f) := isUnit_iff_ne_zero.mpr hne
      exact (MvPowerSeries.isUnit_iff_constantCoeff.mpr hc).map (Ideal.Quotient.mk I)
  have _ : Nontrivial R := ⟨⟨1, 0, fun h => by
    have h1 := congrArg ε h; simp [map_one, map_zero] at h1⟩⟩
  have hloc : IsLocalRing R := IsLocalRing.of_nonunits_add (fun {a b} ha hb => by
    rw [mem_nonunits_iff] at ha hb ⊢
    have ha0 : ε a = 0 := not_ne_iff.mp (fun h => ha ((hunit_iff a).mpr h))
    have hb0 : ε b = 0 := not_ne_iff.mp (fun h => hb ((hunit_iff b).mpr h))
    intro hab
    have hne := (hunit_iff (a + b)).mp hab
    rw [map_add, ha0, hb0, add_zero] at hne
    exact hne rfl)
  have _ : IsLocalRing R := hloc
  have hker : IsLocalRing.maximalIdeal R = RingHom.ker ε := by
    ext r
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, RingHom.mem_ker, hunit_iff, not_not]
  exact ⟨hloc, ⟨(Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hε_surj)⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every nodal point of `M.specialFibre` is a closed point. -/
theorem node_isClosed (M : SemistableModel p L H) (e : M.graph.E) :
    IsClosed ({(M.norm.nodeIso e).1} : Set M.specialFibre) := by
  let x := (M.norm.nodeIso e).1
  have _ : IsLocallyNoetherian M.specialFibre :=
    LocallyOfFiniteType.isLocallyNoetherian (specialFibreStr M)
  let A := M.specialFibre.presheaf.stalk x
  obtain ⟨e_hat⟩ := (M.norm.nodeIso e).2
  obtain ⟨hlocR, ⟨eR_res⟩⟩ := mvPowerSeriesQuot_residueField_equiv (residueAlgCl L)
  have _ : IsLocalRing (MvPowerSeries (Fin 2) (residueAlgCl L) ⧸
      Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (residueAlgCl L)) *
        MvPowerSeries.X 1}) := hlocR
  have e_compl_res : IsLocalRing.ResidueField A ≃+*
      IsLocalRing.ResidueField (AdicCompletion (IsLocalRing.maximalIdeal A) A) :=
    RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective A)
  have e_res : M.specialFibre.residueField x ≃+* residueAlgCl L :=
    e_compl_res.trans ((IsLocalRing.ResidueField.mapEquiv e_hat).trans eR_res)
  have hpow_res : ∀ y : M.specialFibre.residueField x, ∃ n : ℕ, 2 ≤ n ∧ y ^ n = y := fun y => by
    obtain ⟨n, hn, hyn⟩ :=
      residueAlgCl_exists_pow_eq (L := L) (localFieldData_of_padicExt p K).2.2.1 (e_res y)
    refine ⟨n, hn, e_res.injective ?_⟩
    rw [map_pow, hyn]
  rw [← closure_subset_iff_isClosed]
  intro z hz
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
    M.specialFibre.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have hUaff : IsAffineOpen U := hU
  have hxU : x ∈ U := by
    by_contra hxnot
    have hdisj : (U : Set M.specialFibre) ∩ {x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw =>
      hxnot (hw.2 ▸ hw.1)
    exact Set.not_nonempty_empty ((mem_closure_iff.mp hz U U.2 hzU).mono (by rw [hdisj]))
  let 𝔭 : PrimeSpectrum Γ(M.specialFibre, U) := hUaff.primeIdealOf ⟨x, hxU⟩
  have hmem_iff : ∀ r : Γ(M.specialFibre, U),
      r ∈ 𝔭.asIdeal ↔
        (M.specialFibre.presheaf.germ U x hxU ≫ M.specialFibre.residue x).hom r = 0 := fun r => by
    change r ∈ (hUaff.primeIdealOf ⟨x, hxU⟩).asIdeal ↔ _
    rw [IsAffineOpen.primeIdealOf_eq_map_closedPoint]
    change r ∈ Ideal.comap (M.specialFibre.presheaf.germ U x hxU).hom
        (IsLocalRing.maximalIdeal (M.specialFibre.presheaf.stalk x)) ↔ _
    rw [Ideal.mem_comap, ← IsLocalRing.residue_eq_zero_iff]
    rfl
  have h𝔭_max : 𝔭.asIdeal.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    let ι := Ideal.Quotient.lift 𝔭.asIdeal
      ((M.specialFibre.presheaf.germ U x hxU ≫ M.specialFibre.residue x).hom)
      (fun r hr => (hmem_iff r).mp hr)
    have hinj : Function.Injective ι := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact (hmem_iff r).mpr hq
    refine { exists_pair_ne := ⟨0, 1, zero_ne_one⟩, mul_comm := mul_comm, mul_inv_cancel := ?_ }
    intro a ha
    obtain ⟨n, hn, hpow⟩ := hpow_res (ι a)
    have ha_pow : a ^ n = a := hinj (by rw [map_pow, hpow])
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hmul : a * (a ^ (m + 1) - 1) = 0 := by
      rw [mul_sub, mul_one, ← pow_succ', show m + 1 + 1 = 2 + m by omega, ha_pow, sub_self]
    have h1 : a ^ (m + 1) - 1 = 0 := (mul_eq_zero.mp hmul).resolve_left ha
    exact ⟨a ^ m, by rw [← pow_succ', sub_eq_zero.mp h1]⟩
  have hclU : IsClosed ({(⟨x, hxU⟩ : U)} : Set U) := by
    have hpre : hUaff.isoSpec.hom ⁻¹' {𝔭} = ({(⟨x, hxU⟩ : U)} : Set U) := by
      ext w
      change hUaff.isoSpec.hom w = hUaff.isoSpec.hom ⟨x, hxU⟩ ↔ w = ⟨x, hxU⟩
      exact hUaff.isoSpec.hom.homeomorph.injective.eq_iff
    rw [← hpre]
    exact ((PrimeSpectrum.isClosed_singleton_iff_isMaximal 𝔭).mpr h𝔭_max).preimage
      hUaff.isoSpec.hom.continuous
  have hz_clU : (⟨z, hzU⟩ : U) ∈ closure ({(⟨x, hxU⟩ : U)} : Set U) := by
    rw [mem_closure_iff]
    intro W hW hzW
    obtain ⟨V, hV, hVW⟩ := isOpen_induced_iff.mp hW
    obtain ⟨w, ⟨hwV, hwU⟩, hwx⟩ := mem_closure_iff.mp hz (V ∩ U) (hV.inter U.2) ⟨by
      have : (⟨z, hzU⟩ : U) ∈ Subtype.val ⁻¹' V := hVW.symm ▸ hzW
      exact this, hzU⟩
    refine ⟨⟨w, hwU⟩, ?_, Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp hwx))⟩
    rw [← hVW]
    exact hwV
  rw [hclU.closure_eq, Set.mem_singleton_iff] at hz_clU
  exact congrArg Subtype.val hz_clU

set_option backward.isDefEq.respectTransparency.types false in
/-- A point lying over a closed point under an integral morphism is closed. -/
lemma isClosed_singleton_of_isIntegralHom {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f]
    (x : X) (hx : IsClosed ({f x} : Set Y)) : IsClosed ({x} : Set X) := by
  have _ : IsClosedImmersion (Y.fromSpecResidueField (f x)) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have _ : IsClosedImmersion (f.fiberι (f x)) :=
    MorphismProperty.pullback_fst (P := @IsClosedImmersion) f (Y.fromSpecResidueField (f x))
      inferInstance
  have himg := (f.fiberι (f x)).isClosedEmbedding.isClosedMap _
    (isClosed_singleton_asFiber_of_isIntegral f x)
  simpa [Set.image_singleton, Scheme.Hom.fiberι_asFiber] using himg

lemma p_src_isClosed (M : SemistableModel p L H) (e : M.graph.E) :
    IsClosed ({M.norm.p_src e} : Set (M.graph.C (M.graph.src e)).toScheme) := by
  have hmap : (M.norm.ν_v (M.graph.src e)) (M.norm.p_src e) = (M.norm.nodeIso e).1 :=
    (M.norm.ν_node_fiber e (M.graph.src e) (M.norm.p_src e)).mpr (Or.inl rfl)
  exact isClosed_singleton_of_isIntegralHom (M.norm.ν_v (M.graph.src e)) (M.norm.p_src e)
    (hmap ▸ node_isClosed M e)

lemma p_dst_isClosed (M : SemistableModel p L H) (e : M.graph.E) :
    IsClosed ({M.norm.p_dst e} : Set (M.graph.C (M.graph.dst e)).toScheme) := by
  have hmap : (M.norm.ν_v (M.graph.dst e)) (M.norm.p_dst e) = (M.norm.nodeIso e).1 :=
    (M.norm.ν_node_fiber e (M.graph.dst e) (M.norm.p_dst e)).mpr (Or.inr rfl)
  exact isClosed_singleton_of_isIntegralHom (M.norm.ν_v (M.graph.dst e)) (M.norm.p_dst e)
    (hmap ▸ node_isClosed M e)

/-- Canonical `k̄`-point `i_e : Spec k̄ ⟶ X₀` picking out the node `e`. -/
def nodeClosedPoint (M : SemistableModel p L H) (e : M.graph.E) :
    Spec (.of (residueAlgCl L)) ⟶ M.specialFibre :=
  pointOfClosedPoint (specialFibreStr M) (M.norm.nodeIso e).1 (node_isClosed M e)

instance instIsClosedImmersionNodeClosedPoint (M : SemistableModel p L H) (e : M.graph.E) :
    IsClosedImmersion (nodeClosedPoint M e) :=
  have _ : Subsingleton (Spec (.of (residueAlgCl L))) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum (residueAlgCl L)))
  isClosedImmersion_of_comp_eq_id (specialFibreStr M) (nodeClosedPoint M e)
    (pointOfClosedPoint_comp (specialFibreStr M) (M.norm.nodeIso e).1 (node_isClosed M e))

/-- Canonical `k̄`-point `Spec k̄ ⟶ C (src e)` picking out `p_src e`. -/
def pSrcPoint (M : SemistableModel p L H) (e : M.graph.E) :
    Spec (.of (residueAlgCl L)) ⟶ (M.graph.C (M.graph.src e)).toScheme :=
  pointOfClosedPoint (M.graph.C (M.graph.src e)).str (M.norm.p_src e) (p_src_isClosed M e)

/-- Canonical `k̄`-point `Spec k̄ ⟶ C (dst e)` picking out `p_dst e`. -/
def pDstPoint (M : SemistableModel p L H) (e : M.graph.E) :
    Spec (.of (residueAlgCl L)) ⟶ (M.graph.C (M.graph.dst e)).toScheme :=
  pointOfClosedPoint (M.graph.C (M.graph.dst e)).str (M.norm.p_dst e) (p_dst_isClosed M e)

private lemma comp_str_eqToHom (M : SemistableModel p L H) {v₁ v₂ : M.graph.V} (hv : v₁ = v₂) :
    eqToHom (congrArg (fun v => (M.graph.C v).toScheme) hv) ≫ (M.graph.C v₂).str =
      (M.graph.C v₁).str := by
  subst hv; simp

private lemma nodeClosedPoint_apply (M : SemistableModel p L H) (e : M.graph.E)
    (a : Spec (.of (residueAlgCl L))) : nodeClosedPoint M e a = (M.norm.nodeIso e).1 :=
  pointOfClosedPoint_apply (specialFibreStr M) (M.norm.nodeIso e).1 (node_isClosed M e) a

private lemma pSrcPoint_apply (M : SemistableModel p L H) (e : M.graph.E)
    (a : Spec (.of (residueAlgCl L))) : pSrcPoint M e a = M.norm.p_src e :=
  pointOfClosedPoint_apply (M.graph.C (M.graph.src e)).str (M.norm.p_src e) (p_src_isClosed M e) a

private lemma pDstPoint_apply (M : SemistableModel p L H) (e : M.graph.E)
    (a : Spec (.of (residueAlgCl L))) : pDstPoint M e a = M.norm.p_dst e :=
  pointOfClosedPoint_apply (M.graph.C (M.graph.dst e)).str (M.norm.p_dst e) (p_dst_isClosed M e) a

lemma pSrcPoint_comp_ν (M : SemistableModel p L H) (e : M.graph.E) :
    pSrcPoint M e ≫ M.norm.ν_v (M.graph.src e) = nodeClosedPoint M e := by
  refine ext_of_apply_closedPoint_eq (specialFibreStr M) ?_ (pointOfClosedPoint_comp _ _ _) ?_
  · rw [Category.assoc, M.norm.ν_v_over]
    exact pointOfClosedPoint_comp _ _ _
  · change (M.norm.ν_v (M.graph.src e)).base (pSrcPoint M e (IsLocalRing.closedPoint (residueAlgCl L))) =
      nodeClosedPoint M e (IsLocalRing.closedPoint (residueAlgCl L))
    erw [pSrcPoint_apply, nodeClosedPoint_apply]
    exact (M.norm.ν_node_fiber e (M.graph.src e) (M.norm.p_src e)).mpr (Or.inl rfl)

lemma pDstPoint_comp_ν (M : SemistableModel p L H) (e : M.graph.E) :
    pDstPoint M e ≫ M.norm.ν_v (M.graph.dst e) = nodeClosedPoint M e := by
  refine ext_of_apply_closedPoint_eq (specialFibreStr M) ?_ (pointOfClosedPoint_comp _ _ _) ?_
  · rw [Category.assoc, M.norm.ν_v_over]
    exact pointOfClosedPoint_comp _ _ _
  · change (M.norm.ν_v (M.graph.dst e)).base (pDstPoint M e (IsLocalRing.closedPoint (residueAlgCl L))) =
      nodeClosedPoint M e (IsLocalRing.closedPoint (residueAlgCl L))
    erw [pDstPoint_apply, nodeClosedPoint_apply]
    exact (M.norm.ν_node_fiber e (M.graph.dst e) (M.norm.p_dst e)).mpr (Or.inr rfl)

lemma nodeClosedPoint_comp_specialAut (M : SemistableModel p L H)
    (σ : inertiaSubgroup p K L) (e : M.graph.E) :
    nodeClosedPoint M e ≫ (M.action.specialAut σ).hom =
      nodeClosedPoint M (M.graph.actionE.smul σ e) := by
  refine ext_of_apply_closedPoint_eq (specialFibreStr M) ?_ (pointOfClosedPoint_comp _ _ _) ?_
  · rw [Category.assoc, M.action.specialAut_over]
    exact pointOfClosedPoint_comp _ _ _
  · change (M.action.specialAut σ).hom.base
        (nodeClosedPoint M e (IsLocalRing.closedPoint (residueAlgCl L))) =
      nodeClosedPoint M (M.graph.actionE.smul σ e) (IsLocalRing.closedPoint (residueAlgCl L))
    erw [nodeClosedPoint_apply, nodeClosedPoint_apply]
    exact M.action.nodeIso_smul σ e

lemma pSrcPoint_comp_compIso_wild (M : SemistableModel p L H)
    (σ : wildInertiaSubgroup p K L) (e : M.graph.E) :
    let σ_I := wildToInertia σ
    pSrcPoint M e ≫ (M.action.compIso σ_I (M.graph.src e)).hom ≫
        eqToHom (congrArg (fun v => (M.graph.C v).toScheme) (M.graph.src_smul σ_I e).symm) =
      pSrcPoint M (M.graph.actionE.smul σ_I e) := by
  intro σ_I
  have hstr := comp_str_eqToHom M (M.graph.src_smul σ_I e).symm
  refine ext_of_apply_closedPoint_eq (M.graph.C (M.graph.src (M.graph.actionE.smul σ_I e))).str
    ?_ (pointOfClosedPoint_comp _ _ _) ?_
  · rw [Category.assoc, Category.assoc, hstr, M.action.compIso_over]
    exact pointOfClosedPoint_comp _ _ _
  · have h1 := pSrcPoint_apply M e (IsLocalRing.closedPoint (residueAlgCl L))
    have h2 := pSrcPoint_apply M (M.graph.actionE.smul σ_I e)
      (IsLocalRing.closedPoint (residueAlgCl L))
    exact (congrArg _ h1).trans ((M.action.wild_branch_pres σ e).1.trans h2.symm)

lemma pDstPoint_comp_compIso_wild (M : SemistableModel p L H)
    (σ : wildInertiaSubgroup p K L) (e : M.graph.E) :
    let σ_I := wildToInertia σ
    pDstPoint M e ≫ (M.action.compIso σ_I (M.graph.dst e)).hom ≫
        eqToHom (congrArg (fun v => (M.graph.C v).toScheme) (M.graph.dst_smul σ_I e).symm) =
      pDstPoint M (M.graph.actionE.smul σ_I e) := by
  intro σ_I
  have hstr := comp_str_eqToHom M (M.graph.dst_smul σ_I e).symm
  refine ext_of_apply_closedPoint_eq (M.graph.C (M.graph.dst (M.graph.actionE.smul σ_I e))).str
    ?_ (pointOfClosedPoint_comp _ _ _) ?_
  · rw [Category.assoc, Category.assoc, hstr, M.action.compIso_over]
    exact pointOfClosedPoint_comp _ _ _
  · have h1 := pDstPoint_apply M e (IsLocalRing.closedPoint (residueAlgCl L))
    have h2 := pDstPoint_apply M (M.graph.actionE.smul σ_I e)
      (IsLocalRing.closedPoint (residueAlgCl L))
    exact (congrArg _ h1).trans ((M.action.wild_branch_pres σ e).2.trans h2.symm)

/-- Any morphism from `Spec Ω` into a locally-of-finite-type `k̄`-scheme landing at a closed point
`x` factors uniquely through `pointOfClosedPoint`: namely `g = (g ≫ p) ≫ pointOfClosedPoint`. -/
lemma eq_comp_pointOfClosedPoint {X : Scheme.{u}} {k Ω : Type u} [Field k] [IsAlgClosed k]
    [Field Ω] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (x : X) (hx : IsClosed {x})
    (g : Spec (.of Ω) ⟶ X) (hg : g (IsLocalRing.closedPoint Ω) = x) :
    g = (g ≫ p) ≫ pointOfClosedPoint p x hx := by
  subst hg
  have hg_fac : Spec.map (X.descResidueField (Scheme.stalkClosedPointTo g)) ≫
      X.fromSpecResidueField (g (IsLocalRing.closedPoint Ω)) = g :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω X g
  let φ := X.descResidueField (Scheme.stalkClosedPointTo g)
  calc g
      = Spec.map φ ≫ X.fromSpecResidueField (g (IsLocalRing.closedPoint Ω)) := hg_fac.symm
    _ = Spec.map φ ≫ Spec.map ((residueFieldIsoBase p _ hx).hom ≫
          (residueFieldIsoBase p _ hx).inv) ≫
          X.fromSpecResidueField (g (IsLocalRing.closedPoint Ω)) := by
        rw [Iso.hom_inv_id, Spec.map_id, Category.id_comp]
    _ = (Spec.map φ ≫ X.fromSpecResidueField (g (IsLocalRing.closedPoint Ω)) ≫ p) ≫
          pointOfClosedPoint p _ hx := by
        rw [Spec.map_comp, SpecMap_residueFieldIsoBase_inv, pointOfClosedPoint]
        simp only [Category.assoc]
    _ = (g ≫ p) ≫ pointOfClosedPoint p _ hx := by
        rw [← Category.assoc, hg_fac]

set_option backward.isDefEq.respectTransparency false in
/-- Classification of geometric lifts at a non-nodal point: there is a unique pair `(v, g)`. -/
lemma existsUnique_geomLift_of_smooth (M : SemistableModel p L H)
    {Ω : Type u} [Field Ω] (y : Spec (.of Ω) ⟶ M.specialFibre)
    (hsmooth : ∀ e : M.graph.E, y (IsLocalRing.closedPoint Ω) ≠ (M.norm.nodeIso e).1) :
    ∃! _ : Σ v : M.graph.V, {g : Spec (.of Ω) ⟶ (M.graph.C v).toScheme // g ≫ M.norm.ν_v v = y},
      True := by
  let x := y (IsLocalRing.closedPoint Ω)
  obtain ⟨⟨⟨v₀, y₀⟩, hq, hq_uniq⟩, hstalk⟩ := M.norm.ν_smooth_iso x hsmooth
  let F : M.graph.V → Scheme.{u} := fun w => (M.graph.C w).toScheme
  let ν := Limits.Sigma.desc M.norm.ν_v
  have hiso_stalk : IsIso ((M.norm.ν_v v₀).stalkMap y₀) := by
    have hcomp : Limits.Sigma.ι F v₀ ≫ ν = M.norm.ν_v v₀ := Limits.Sigma.ι_comp_desc M.norm.ν_v v₀
    have _ : IsIso (ν.stalkMap ((Limits.Sigma.ι F v₀) y₀)) := hstalk ⟨v₀, y₀⟩ hq
    have _ : IsIso ((Limits.Sigma.ι F v₀).stalkMap y₀) := inferInstance
    rw [← hcomp, Scheme.Hom.stalkMap_comp]
    exact IsIso.comp_isIso
  have hiso_res : IsIso ((M.norm.ν_v v₀).residueFieldMap y₀) := by
    have hbi : Function.Bijective ((M.norm.ν_v v₀).residueFieldMap y₀).hom := by
      have hst : Function.Bijective ((M.norm.ν_v v₀).stalkMap y₀).hom :=
        (ConcreteCategory.isIso_iff_bijective _).mp hiso_stalk
      let e := RingEquiv.ofBijective _ hst
      exact (IsLocalRing.ResidueField.mapEquiv e).bijective
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hbi
  let φ_y : M.specialFibre.residueField x ⟶ .of Ω :=
    M.specialFibre.descResidueField (Scheme.stalkClosedPointTo y)
  let φ_q : (M.graph.C v₀).toScheme.residueField y₀ ⟶ .of Ω :=
    inv ((M.norm.ν_v v₀).residueFieldMap y₀) ≫
      (M.specialFibre.residueFieldCongr hq).hom ≫ φ_y
  let g₀ : Spec (.of Ω) ⟶ (M.graph.C v₀).toScheme :=
    (Scheme.SpecToEquivOfField Ω (M.graph.C v₀).toScheme).symm ⟨y₀, φ_q⟩
  have hg₀_pt : g₀ (IsLocalRing.closedPoint Ω) = y₀ := by
    change (Spec.map φ_q ≫ (M.graph.C v₀).toScheme.fromSpecResidueField y₀)
        (IsLocalRing.closedPoint Ω) = y₀
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  have hg₀_comp : g₀ ≫ M.norm.ν_v v₀ = y := by
    apply (Scheme.SpecToEquivOfField Ω M.specialFibre).injective
    rw [Scheme.SpecToEquivOfField_eq_iff]
    have hpt : (g₀ ≫ M.norm.ν_v v₀) (IsLocalRing.closedPoint Ω) = x := by
      rw [Scheme.Hom.comp_apply, hg₀_pt]; exact hq
    refine ⟨hpt, ?_⟩
    have hcomp_res := Scheme.descResidueField_stalkClosedPointTo_comp (f := M.norm.ν_v v₀) g₀
    have hg₀_res : (M.graph.C v₀).toScheme.descResidueField (Scheme.stalkClosedPointTo g₀) =
        ((M.graph.C v₀).toScheme.residueFieldCongr hg₀_pt).hom ≫ φ_q := by
      have h := (Scheme.SpecToEquivOfField Ω (M.graph.C v₀).toScheme).right_inv ⟨y₀, φ_q⟩
      exact (Scheme.SpecToEquivOfField_eq_iff.mp h).2
    change M.specialFibre.descResidueField (Scheme.stalkClosedPointTo (g₀ ≫ M.norm.ν_v v₀)) =
      (M.specialFibre.residueFieldCongr hpt).hom ≫ φ_y
    rw [hcomp_res, hg₀_res, ← Category.assoc]
    have hstep : (M.norm.ν_v v₀).residueFieldMap (g₀ (IsLocalRing.closedPoint Ω)) ≫
        ((M.graph.C v₀).toScheme.residueFieldCongr hg₀_pt).hom =
        (M.specialFibre.residueFieldCongr hpt).hom ≫ (M.specialFibre.residueFieldCongr hq).inv ≫
          (M.norm.ν_v v₀).residueFieldMap y₀ := by
      rw [Scheme.Hom.residueFieldMap_congr' hg₀_pt, ← Category.assoc,
        Scheme.residueFieldCongr_inv, Scheme.residueFieldCongr_trans_hom]
    dsimp only [φ_q]
    rw [hstep, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc]
    erw [Iso.inv_hom_id_assoc]
  refine ⟨⟨v₀, ⟨g₀, hg₀_comp⟩⟩, trivial, fun ⟨v, ⟨g, hg⟩⟩ _ => ?_⟩
  have hpt_g : (M.norm.ν_v v).base (g (IsLocalRing.closedPoint Ω)) = x := by
    have := congrArg (fun m : Spec (.of Ω) ⟶ M.specialFibre => m (IsLocalRing.closedPoint Ω)) hg
    rw [Scheme.Hom.comp_apply] at this
    exact this
  have hqv : (⟨v, g (IsLocalRing.closedPoint Ω)⟩ : Σ w, (M.graph.C w).toScheme) = ⟨v₀, y₀⟩ :=
    hq_uniq ⟨v, g (IsLocalRing.closedPoint Ω)⟩ hpt_g
  obtain ⟨hv, hg_pt_heq⟩ := Sigma.mk.inj hqv
  subst v
  have hg_pt : g (IsLocalRing.closedPoint Ω) = y₀ := eq_of_heq hg_pt_heq
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  apply (Scheme.SpecToEquivOfField Ω (M.graph.C v₀).toScheme).injective
  rw [Scheme.SpecToEquivOfField_eq_iff]
  refine ⟨hg_pt.trans hg₀_pt.symm, ?_⟩
  have hcomp_g := Scheme.descResidueField_stalkClosedPointTo_comp (f := M.norm.ν_v v₀) g
  have hcomp_g0 := Scheme.descResidueField_stalkClosedPointTo_comp (f := M.norm.ν_v v₀) g₀
  have _ : IsIso ((M.norm.ν_v v₀).residueFieldMap (g (IsLocalRing.closedPoint Ω))) := by
    rw [hg_pt]; exact hiso_res
  change (M.graph.C v₀).toScheme.descResidueField (Scheme.stalkClosedPointTo g) =
    ((M.graph.C v₀).toScheme.residueFieldCongr (hg_pt.trans hg₀_pt.symm)).hom ≫
      (M.graph.C v₀).toScheme.descResidueField (Scheme.stalkClosedPointTo g₀)
  apply (cancel_epi ((M.norm.ν_v v₀).residueFieldMap (g (IsLocalRing.closedPoint Ω)))).mp
  have hgg : g ≫ M.norm.ν_v v₀ = g₀ ≫ M.norm.ν_v v₀ := hg.trans hg₀_comp.symm
  have hdesc : M.specialFibre.descResidueField (Scheme.stalkClosedPointTo (g ≫ M.norm.ν_v v₀)) =
      (M.specialFibre.residueFieldCongr
        (congrArg (fun m : Spec (.of Ω) ⟶ M.specialFibre => m (IsLocalRing.closedPoint Ω)) hgg)).hom ≫
      M.specialFibre.descResidueField (Scheme.stalkClosedPointTo (g₀ ≫ M.norm.ν_v v₀)) :=
    (Scheme.SpecToEquivOfField_eq_iff.mp
      (congrArg (Scheme.SpecToEquivOfField Ω M.specialFibre) hgg)).2
  rw [← Category.assoc, Scheme.Hom.residueFieldMap_congr' (hg_pt.trans hg₀_pt.symm),
    Category.assoc]
  erw [← hcomp_g, ← hcomp_g0]
  exact hdesc

end NodalGeometry

/-! ## Section 2: Constant Sheaf Pushforward Units and the Normalization Short Complex -/

section NormalizationComplex

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

set_option backward.isDefEq.respectTransparency false in
/-- Explicit formula for the unit of `smallEtaleConstantAdj X` at `A`. -/
lemma smallEtaleConstantAdj_unit_app (X : Scheme.{u}) (A : AddCommGrpCat.{u + 1}) :
    (smallEtaleConstantAdj X).unit.app A =
      (toSheafify X.smallEtaleTopology ((Functor.const _).obj A)).app
        (op (Scheme.Etale.mk (𝟙 X))) := by
  have _ : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) :=
    ⟨fun _ => inferInstance⟩
  change ((constantPresheafAdj AddCommGrpCat.{u + 1} (MorphismProperty.Over.mkIdTerminal _ _)).comp
    (sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u + 1})).unit.app A = _
  rw [Adjunction.comp_unit_app, constantPresheafAdj_unit_app, Category.id_comp]
  rfl

/-- Canonical unit morphism `A_Y ⟶ f_* A_X` on constant small-étale sheaves for `f : X ⟶ Y`. -/
def constSheafPushforwardUnit {X Y : Scheme.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u + 1}) :
    etaleConstObj Y A ⟶ (smallEtalePushforwardAb f).obj (etaleConstObj X A) :=
  (smallEtaleAdjunctionAb f).homEquiv (etaleConstObj Y A) (etaleConstObj X A)
    ((smallEtalePullbackAbConstantIso f).hom.app A)

set_option backward.isDefEq.respectTransparency false in
lemma constSheafPushforwardUnit_eval_terminal {X Y : Scheme.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u + 1}) :
    (smallEtaleConstantAdj Y).unit.app A ≫
        (constSheafPushforwardUnit f A).hom.app (op (Scheme.Etale.mk (𝟙 Y))) =
      (smallEtaleConstantAdj X).unit.app A ≫
        (smallEtalePushforwardAbΓIso f).inv.app (etaleConstObj X A) := by
  have h := unit_conjugateEquiv_symm (smallEtaleConstantAdj X)
    ((smallEtaleConstantAdj Y).comp (smallEtaleAdjunctionAb f))
    (smallEtalePushforwardAbΓIso f).inv A
  symm
  refine h.trans ?_
  rw [Adjunction.comp_unit_app, Category.assoc]
  dsimp only [constSheafPushforwardUnit]
  rw [Adjunction.homEquiv_unit]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma constSheafPushforwardUnit_natural {X Y : Scheme.{u}} (f : X ⟶ Y) {A B : AddCommGrpCat.{u + 1}}
    (φ : A ⟶ B) :
    etaleConstMap Y φ ≫ constSheafPushforwardUnit f B =
      constSheafPushforwardUnit f A ≫ (smallEtalePushforwardAb f).map (etaleConstMap X φ) := by
  apply ((smallEtaleAdjunctionAb f).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm]
  simp only [constSheafPushforwardUnit, Equiv.symm_apply_apply]
  exact (smallEtalePullbackAbConstantIso f).hom.naturality φ

set_option backward.isDefEq.respectTransparency false in
lemma constSheafPushforwardUnit_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (fg : X ⟶ Z) (hfg : fg = f ≫ g) (A : AddCommGrpCat.{u + 1}) :
    constSheafPushforwardUnit g A ≫
        (smallEtalePushforwardAb g).map (constSheafPushforwardUnit f A) ≫
          (smallEtalePushforwardAbComp' f g fg hfg).hom.app (etaleConstObj X A) =
      constSheafPushforwardUnit fg A := by
  apply ((smallEtaleConstantAdj Z).homEquiv A _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  let T_Z := op (Scheme.Etale.mk (𝟙 Z))
  let u_g := (constSheafPushforwardUnit g A).hom.app T_Z
  let g_uf := ((smallEtalePushforwardAb g).map (constSheafPushforwardUnit f A)).hom.app T_Z
  let c_hom := ((smallEtalePushforwardAbComp' f g fg hfg).hom.app (etaleConstObj X A)).hom.app T_Z
  let c_inv := ((smallEtalePushforwardAbComp' f g fg hfg).inv.app (etaleConstObj X A)).hom.app T_Z
  have h1 : (smallEtaleConstantAdj Z).unit.app A ≫ u_g =
      (smallEtaleConstantAdj Y).unit.app A ≫
        (smallEtalePushforwardAbΓIso g).inv.app (etaleConstObj Y A) :=
    constSheafPushforwardUnit_eval_terminal g A
  have h2 := constSheafPushforwardUnit_eval_terminal f A
  have h3 := constSheafPushforwardUnit_eval_terminal fg A
  have hcomp_Γ :
      (smallEtalePushforwardAbΓIso f).inv.app (etaleConstObj X A) ≫
          (smallEtalePushforwardAbΓIso g).inv.app
            ((smallEtalePushforwardAb f).obj (etaleConstObj X A)) =
        (smallEtalePushforwardAbΓIso fg).inv.app (etaleConstObj X A) ≫ c_inv := by
    have h := congrArg (fun e => e.inv.app (etaleConstObj X A))
      (smallEtalePushforwardAbΓIso_comp f g fg hfg)
    simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
      Functor.whiskerLeft_app, Iso.symm_inv, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
      Functor.associator_hom_app, Category.comp_id] at h
    exact h
  have hnat_g :
      (constSheafPushforwardUnit f A).hom.app (op (Scheme.Etale.mk (𝟙 Y))) ≫
          (smallEtalePushforwardAbΓIso g).inv.app
            ((smallEtalePushforwardAb f).obj (etaleConstObj X A)) =
        (smallEtalePushforwardAbΓIso g).inv.app (etaleConstObj Y A) ≫ g_uf :=
    (smallEtalePushforwardAbΓIso g).inv.naturality (constSheafPushforwardUnit f A)
  have hinv_hom : c_inv ≫ c_hom = 𝟙 _ := by
    change ((smallEtalePushforwardAbComp' f g fg hfg).inv.app (etaleConstObj X A) ≫
      (smallEtalePushforwardAbComp' f g fg hfg).hom.app (etaleConstObj X A)).hom.app T_Z = _
    rw [Iso.inv_hom_id_app]; rfl
  change (smallEtaleConstantAdj Z).unit.app A ≫ u_g ≫ g_uf ≫ c_hom =
    (smallEtaleConstantAdj Z).unit.app A ≫ (constSheafPushforwardUnit fg A).hom.app T_Z
  calc (smallEtaleConstantAdj Z).unit.app A ≫ u_g ≫ g_uf ≫ c_hom
      = ((smallEtaleConstantAdj Z).unit.app A ≫ u_g) ≫ (g_uf ≫ c_hom) := by simp only [Category.assoc]
    _ = (smallEtaleConstantAdj Y).unit.app A ≫
          ((smallEtalePushforwardAbΓIso g).inv.app (etaleConstObj Y A) ≫ g_uf) ≫ c_hom := by
          rw [h1]; simp only [Category.assoc]
    _ = ((smallEtaleConstantAdj Y).unit.app A ≫
          (constSheafPushforwardUnit f A).hom.app (op (Scheme.Etale.mk (𝟙 Y)))) ≫
          (smallEtalePushforwardAbΓIso g).inv.app
            ((smallEtalePushforwardAb f).obj (etaleConstObj X A)) ≫ c_hom := by
          rw [← hnat_g]; simp only [Category.assoc]
    _ = (smallEtaleConstantAdj X).unit.app A ≫
          ((smallEtalePushforwardAbΓIso f).inv.app (etaleConstObj X A) ≫
            (smallEtalePushforwardAbΓIso g).inv.app
              ((smallEtalePushforwardAb f).obj (etaleConstObj X A))) ≫ c_hom := by
          rw [h2]; simp only [Category.assoc]
    _ = (smallEtaleConstantAdj X).unit.app A ≫
          (smallEtalePushforwardAbΓIso fg).inv.app (etaleConstObj X A) ≫ (c_inv ≫ c_hom) := by
          rw [hcomp_Γ]; simp only [Category.assoc]
    _ = (smallEtaleConstantAdj Z).unit.app A ≫ (constSheafPushforwardUnit fg A).hom.app T_Z := by
          rw [hinv_hom]; erw [Category.comp_id]; exact h3.symm

set_option backward.isDefEq.respectTransparency false in
lemma constSheafPushforwardUnit_toSheafify {X Y : Scheme.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u + 1})
    (U : Y.Etale) (a : A) :
    (constSheafPushforwardUnit f A).hom.app (op U)
        ((toSheafify Y.smallEtaleTopology ((Functor.const _).obj A)).app (op U) a) =
      (toSheafify X.smallEtaleTopology ((Functor.const _).obj A)).app
        (op ((smallEtaleBaseChange f).obj U)) a := by
  have _ : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) :=
    ⟨fun _ => inferInstance⟩
  let hTY : IsTerminal (Scheme.Etale.mk (𝟙 Y)) := MorphismProperty.Over.mkIdTerminal _ _
  let hTX : IsTerminal (Scheme.Etale.mk (𝟙 X)) := MorphismProperty.Over.mkIdTerminal _ _
  have hnatU := (toSheafify Y.smallEtaleTopology ((Functor.const _).obj A)).naturality
    (hTY.from U).op
  have hnatX := (toSheafify X.smallEtaleTopology ((Functor.const _).obj A)).naturality
    (hTX.from ((smallEtaleBaseChange f).obj U)).op
  have hnatUnit := (constSheafPushforwardUnit f A).hom.naturality (hTY.from U).op
  have h0 := ConcreteCategory.congr_hom (constSheafPushforwardUnit_eval_terminal f A) a
  simp only [ConcreteCategory.comp_apply] at h0
  have hresY : (toSheafify Y.smallEtaleTopology ((Functor.const _).obj A)).app (op U) a =
      (etaleConstObj Y A).obj.map (hTY.from U).op ((smallEtaleConstantAdj Y).unit.app A a) := by
    rw [smallEtaleConstantAdj_unit_app]
    simp only [Functor.const_obj_map] at hnatU
    exact (ConcreteCategory.congr_hom hnatU a).trans (ConcreteCategory.comp_apply _ _ a)
  have hstep1 := ConcreteCategory.congr_hom hnatUnit ((smallEtaleConstantAdj Y).unit.app A a)
  simp only [ConcreteCategory.comp_apply] at hstep1
  erw [hresY, hstep1, h0]
  have hΓ : (smallEtalePushforwardAbΓIso f).inv.app (etaleConstObj X A) =
      (etaleConstObj X A).obj.map
        (hTX.from ((smallEtaleBaseChange f).obj (Scheme.Etale.mk (𝟙 Y)))).op := by
    change (etaleConstObj X A).obj.map _ = _
    congr 1
  erw [hΓ]
  change ((etaleConstObj X A).obj.map
      (hTX.from ((smallEtaleBaseChange f).obj (Scheme.Etale.mk (𝟙 Y)))).op ≫
    (etaleConstObj X A).obj.map ((smallEtaleBaseChange f).map (hTY.from U)).op)
      ((smallEtaleConstantAdj X).unit.app A a) = _
  have hterm : (smallEtaleBaseChange f).map (hTY.from U) ≫
      hTX.from ((smallEtaleBaseChange f).obj (Scheme.Etale.mk (𝟙 Y))) =
      hTX.from ((smallEtaleBaseChange f).obj U) := hTX.hom_ext _ _
  rw [← Functor.map_comp, ← op_comp, hterm]
  erw [smallEtaleConstantAdj_unit_app]
  simp only [Functor.const_obj_map] at hnatX
  exact ((ConcreteCategory.congr_hom hnatX a).trans (ConcreteCategory.comp_apply _ _ a)).symm

/-- Counit compatibility of `smallEtalePullbackAbComp'` with `smallEtalePushforwardAbComp'`. -/
lemma smallEtalePullbackAbComp'_inv_counit {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (fg : X ⟶ Z) (hfg : fg = f ≫ g) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (smallEtalePullbackAbComp' f g fg hfg).inv.app
        ((smallEtalePushforwardAb g).obj ((smallEtalePushforwardAb f).obj F)) ≫
      (smallEtalePullbackAb f).map
        ((smallEtaleAdjunctionAb g).counit.app ((smallEtalePushforwardAb f).obj F)) ≫
      (smallEtaleAdjunctionAb f).counit.app F =
    (smallEtalePullbackAb fg).map ((smallEtalePushforwardAbComp' f g fg hfg).hom.app F) ≫
      (smallEtaleAdjunctionAb fg).counit.app F := by
  have h1 := conjugateEquiv_counit ((smallEtaleAdjunctionAb g).comp (smallEtaleAdjunctionAb f))
    (smallEtaleAdjunctionAb fg) (smallEtalePullbackAbComp' f g fg hfg).inv F
  have h2 : conjugateEquiv ((smallEtaleAdjunctionAb g).comp (smallEtaleAdjunctionAb f))
      (smallEtaleAdjunctionAb fg) (smallEtalePullbackAbComp' f g fg hfg).inv =
      (smallEtalePushforwardAbComp' f g fg hfg).hom := by
    rw [smallEtalePullbackAbComp'_eq_leftAdjointCompIso]
    exact Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _
  rw [h2] at h1; simpa [Adjunction.comp_counit_app, Category.assoc] using h1.symm

/-- Evaluation morphism from `X₂ = ⨁_v (ν_v)_* A` to `(i_e)_* A` along `p_src e`. -/
def normEvSrc (M : SemistableModel p L H) (A : AddCommGrpCat.{u + 1}) (e : M.graph.E) :
    (⨁ fun v : M.graph.V =>
        (smallEtalePushforwardAb (M.norm.ν_v v)).obj (etaleConstObj (M.graph.C v).toScheme A)) ⟶
      (smallEtalePushforwardAb (nodeClosedPoint M e)).obj
        (etaleConstObj (Spec (.of (residueAlgCl L))) A) :=
  biproduct.π _ (M.graph.src e) ≫
    (smallEtalePushforwardAb (M.norm.ν_v (M.graph.src e))).map
      (constSheafPushforwardUnit (pSrcPoint M e) A) ≫
    (smallEtalePushforwardAbComp' (pSrcPoint M e) (M.norm.ν_v (M.graph.src e))
      (nodeClosedPoint M e) (pSrcPoint_comp_ν M e).symm).hom.app _

/-- Evaluation morphism from `X₂ = ⨁_v (ν_v)_* A` to `(i_e)_* A` along `p_dst e`. -/
def normEvDst (M : SemistableModel p L H) (A : AddCommGrpCat.{u + 1}) (e : M.graph.E) :
    (⨁ fun v : M.graph.V =>
        (smallEtalePushforwardAb (M.norm.ν_v v)).obj (etaleConstObj (M.graph.C v).toScheme A)) ⟶
      (smallEtalePushforwardAb (nodeClosedPoint M e)).obj
        (etaleConstObj (Spec (.of (residueAlgCl L))) A) :=
  biproduct.π _ (M.graph.dst e) ≫
    (smallEtalePushforwardAb (M.norm.ν_v (M.graph.dst e))).map
      (constSheafPushforwardUnit (pDstPoint M e) A) ≫
    (smallEtalePushforwardAbComp' (pDstPoint M e) (M.norm.ν_v (M.graph.dst e))
      (nodeClosedPoint M e) (pDstPoint_comp_ν M e).symm).hom.app _

/-- The normalization short complex
`0 → A_{X₀} → ⨁_{v : V} (ν_v)_* A_{C_v} → ⨁_{e : E} (i_e)_* A_{Spec k̄} → 0`
on the small étale site of `M.specialFibre`. -/
def normShortComplexObj (M : SemistableModel p L H) (A : AddCommGrpCat.{u + 1}) :
    ShortComplex (Sheaf M.specialFibre.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  ShortComplex.mk
    (biproduct.lift fun v : M.graph.V => constSheafPushforwardUnit (M.norm.ν_v v) A)
    (biproduct.lift fun e : M.graph.E => normEvDst M A e - normEvSrc M A e)
    (by
      apply biproduct.hom_ext; intro e
      simp only [Category.assoc, biproduct.lift_π, Preadditive.comp_sub, normEvDst, normEvSrc,
        biproduct.lift_π_assoc, zero_comp]
      rw [constSheafPushforwardUnit_comp, constSheafPushforwardUnit_comp, sub_self])

/-- Normalization short complex with constant ring coefficients `Λ`. -/
abbrev normShortComplex (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] :
    ShortComplex (Sheaf M.specialFibre.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  normShortComplexObj M (AddCommGrpCat.of (ULift.{u + 1, 0} Λ))

end NormalizationComplex

/-! ## Section 3: Degree-`q` Module Structure, Pullbacks, and Identification with `etaleH1AutOfIso` -/

section PullbackComparison

set_option backward.isDefEq.respectTransparency false in
/-- `R`-module structure on `(etaleConstSheaf X R).H q` for every degree `q : ℕ`, agreeing
definitionally with `instModuleEtaleH1` at `q = 1`. -/
instance instModuleEtaleConstSheafH (X : Scheme.{u}) (R : Type) [CommRing R] (q : ℕ) :
    Module R (Sheaf.H.{u + 1} (etaleConstSheaf X R) q) where
  smul r x := Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R r) q x
  one_smul x := by
    have h1 : etaleConstSheafSMul X R 1 = 𝟙 _ := by
      have hid : etaleSMulHom.{u} R 1 = 𝟙 _ :=
        AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => by ext; simp [etaleSMulHom])
      change etaleConstMap X (etaleSMulHom.{u} R 1) = 𝟙 _
      rw [hid]; exact (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).map_id _
    change Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R 1) q x = x
    rw [h1]; exact Sheaf.H.map_id_apply.{u + 1} x
  mul_smul a b x := by
    have hm : etaleConstSheafSMul X R (a * b) =
        etaleConstSheafSMul X R b ≫ etaleConstSheafSMul X R a := by
      have hcomp : etaleSMulHom.{u} R (a * b) = etaleSMulHom.{u} R b ≫ etaleSMulHom.{u} R a :=
        AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c => by ext; simp [etaleSMulHom, mul_assoc])
      exact (congrArg (etaleConstMap X) hcomp).trans
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).map_comp _ _)
    change Sheaf.H.map.{u + 1} _ q x = _
    rw [hm]; exact Sheaf.H.map_comp_apply.{u + 1} _ _ x
  smul_zero r := (Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R r) q).map_zero
  smul_add r x y := (Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R r) q).map_add x y
  add_smul a b x := by
    have ha : etaleConstSheafSMul X R (a + b) =
        etaleConstSheafSMul X R a + etaleConstSheafSMul X R b := by
      have hadd : etaleSMulHom.{u} R (a + b) = etaleSMulHom.{u} R a + etaleSMulHom.{u} R b :=
        AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c => by ext; simp [etaleSMulHom, add_mul])
      change etaleConstMap X (etaleSMulHom.{u} R (a + b)) = _
      rw [hadd]; exact Functor.map_add (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    change Sheaf.H.map.{u + 1} _ q x = _
    rw [ha]; exact Sheaf.H.map_add_apply.{u + 1} _ _ x
  zero_smul x := by
    have hz : etaleConstSheafSMul X R 0 = 0 := by
      have h0 : etaleSMulHom.{u} R 0 = 0 :=
        AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => by ext; simp [etaleSMulHom])
      change etaleConstMap X (etaleSMulHom.{u} R 0) = 0
      rw [h0]; exact (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).map_zero _ _
    change Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R 0) q x = 0
    have h0 := Sheaf.H.map_add_apply.{u + 1} (etaleConstSheafSMul X R 0) (etaleConstSheafSMul X R 0) x
    rw [hz] at h0 ⊢; rw [zero_add] at h0
    exact add_left_cancel
      (a := Sheaf.H.map.{u + 1} (0 : etaleConstSheaf X R ⟶ etaleConstSheaf X R) q x)
      (h0.symm.trans (add_zero _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Degree-`q` pullback map `H^q(X, Λ) →ₗ[Λ] H^q(Y, Λ)` along a morphism `f : Y ⟶ X`. -/
def etaleHqPullback {X Y : Scheme.{u}} (f : Y ⟶ X) (Λ : Type) [CommRing Λ] (q : ℕ) :
    Sheaf.H.{u + 1} (etaleConstSheaf X Λ) q →ₗ[Λ] Sheaf.H.{u + 1} (etaleConstSheaf Y Λ) q :=
  let g := etaleCohomologyPullback f
    ((smallEtalePullbackAbConstantIso f).hom.app (AddCommGrpCat.of (ULift.{u + 1, 0} Λ))) q
  { toAddHom := g.toAddHom
    map_smul' := fun r x => by
      change etaleCohomologyPullback f _ q
          (x.comp (Abelian.Ext.mk₀.{u + 1} (etaleConstSheafSMul X Λ r)) (add_zero q)) =
        (etaleCohomologyPullback f _ q x).comp
          (Abelian.Ext.mk₀.{u + 1} (etaleConstSheafSMul Y Λ r)) (add_zero q)
      rw [etaleCohomologyPullback_mk₀_comp, etaleCohomologyPullback_comp_mk₀]
      exact congrArg (fun φ => etaleCohomologyPullback f φ q x)
        ((smallEtalePullbackAbConstantIso f).hom.naturality (etaleSMulHom.{u} Λ r)) }

set_option backward.isDefEq.respectTransparency false in
/-- `etaleHqPullback h.hom Λ 1` agrees with `etaleH1AutOfIso X Λ h` for any automorphism `h : X ≅ X`. -/
theorem etaleHqPullback_eq_etaleH1AutOfIso {X : Scheme.{u}} (Λ : Type) [CommRing Λ] (h : X ≅ X)
    (x : etaleH1 X Λ) :
    etaleHqPullback h.hom Λ 1 x = etaleH1AutOfIso X Λ h x := by
  let Φ := (etaleSheafEquiv h).functor
  let Ψ := (etaleSheafEquiv h).inverse
  let α : smallEtaleBaseChange h.hom ≅ etaleMap h.inv :=
    NatIso.ofComponents
      (fun V => MorphismProperty.Over.isoMk
        ({ hom := pullback.fst V.hom h.hom
           inv := pullback.lift (𝟙 V.left) (V.hom ≫ h.inv)
             (by rw [Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id])
           hom_inv_id := by
             apply pullback.hom_ext
             · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
             · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc,
                 pullback.condition, Category.assoc, Iso.hom_inv_id, Category.comp_id]
           inv_hom_id := pullback.lift_fst _ _ _ } : pullback V.hom h.hom ≅ V.left)
        (by
          change pullback.fst V.hom h.hom ≫ V.hom ≫ h.inv = pullback.snd V.hom h.hom
          rw [← Category.assoc, pullback.condition, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]))
      (fun f => MorphismProperty.Over.Hom.ext (by
        change ((smallEtaleBaseChange h.hom).map f).left ≫ pullback.fst _ h.hom =
          pullback.fst _ h.hom ≫ f.left
        exact smallEtaleBaseChange_map_left_fst h.hom f))
  let β : smallEtalePushforwardAb h.hom ≅ Ψ :=
    Functor.sheafPushforwardContinuousIso α AddCommGrpCat.{u + 1} X.smallEtaleTopology X.smallEtaleTopology
  let ρ : smallEtalePullbackAb h.hom ≅ Φ :=
    Adjunction.leftAdjointUniq (smallEtaleAdjunctionAb h.hom)
      ((etaleSheafEquiv h).toAdjunction.ofNatIsoRight β.symm)
  have htri1 : ∀ A : AddCommGrpCat.{u + 1},
      (smallEtalePullbackAbConstantIso h.hom).inv.app A ≫ ρ.hom.app (etaleConstObj X A) =
        etaleConstSheafPullbackHom h A := fun A => by
    let hT := isTerminal_etaleTerminal X
    let adjC := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} hT
    let adjC' := smallEtaleConstantAdj X
    let F := etaleConstObj X A
    apply (adjC.homEquiv A _).injective
    have hrhs : (adjC.homEquiv A _) (etaleConstSheafPullbackHom h A) =
        adjC.unit.app A ≫ F.obj.map (hT.from ((etaleMap h.hom).obj (etaleTerminal X))).op :=
      (adjC.homEquiv A _).apply_symm_apply _
    rw [hrhs, Adjunction.homEquiv_unit]
    let T := op (etaleTerminal X)
    let u_inv := ((smallEtalePullbackAbConstantIso h.hom).inv.app A).hom.app T
    let ρ_T := (ρ.hom.app F).hom.app T
    let p_ρ := ((smallEtalePushforwardAb h.hom).map (ρ.hom.app F)).hom.app T
    let Γ_Φ := (smallEtalePushforwardAbΓIso h.hom).hom.app (Φ.obj F)
    have hconj : conjugateEquiv (adjC'.comp (smallEtaleAdjunctionAb h.hom)) adjC'
        (smallEtalePullbackAbConstantIso h.hom).inv = (smallEtalePushforwardAbΓIso h.hom).hom :=
      Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _
    have hu_conj :
        (adjC'.comp (smallEtaleAdjunctionAb h.hom)).unit.app A ≫
            (smallEtalePushforwardAbΓIso h.hom).hom.app ((smallEtalePullbackAb h.hom).obj F) =
          adjC'.unit.app A ≫ u_inv := by
      have := unit_conjugateEquiv (adjC'.comp (smallEtaleAdjunctionAb h.hom)) adjC'
        (smallEtalePullbackAbConstantIso h.hom).inv A
      rwa [hconj] at this
    have hnatΓ : p_ρ ≫ Γ_Φ =
        (smallEtalePushforwardAbΓIso h.hom).hom.app ((smallEtalePullbackAb h.hom).obj F) ≫ ρ_T :=
      (smallEtalePushforwardAbΓIso h.hom).hom.naturality (ρ.hom.app F)
    have hu_uniq := Adjunction.unit_leftAdjointUniq_hom_app (smallEtaleAdjunctionAb h.hom)
      ((etaleSheafEquiv h).toAdjunction.ofNatIsoRight β.symm) F
    have hu_right : ((etaleSheafEquiv h).toAdjunction.ofNatIsoRight β.symm).unit.app F =
        (etaleSheafEquiv h).unitIso.hom.app F ≫ β.inv.app (Φ.obj F) := by
      rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_id]
      rfl
    rw [hu_right] at hu_uniq
    have hpush_app : ((smallEtaleAdjunctionAb h.hom).unit.app F).hom.app T ≫ p_ρ =
        ((etaleSheafEquiv h).unitIso.hom.app F).hom.app T ≫ (β.inv.app (Φ.obj F)).hom.app T :=
      congrArg (fun m => m.hom.app T) hu_uniq
    have hunit_app : ((etaleSheafEquiv h).unitIso.hom.app F).hom.app T =
        F.obj.map ((etaleMapInvCompIso h).hom.app (etaleTerminal X)).op := by
      simp [T, etaleSheafEquiv]; exact Category.comp_id _
    have hβ_app : (β.inv.app (Φ.obj F)).hom.app T =
        F.obj.map ((etaleMap h.hom).map (α.hom.app (etaleTerminal X))).op := by
      simp [T, β, Φ, etaleSheafEquiv]
    change adjC'.unit.app A ≫ u_inv ≫ ρ_T = _
    calc adjC'.unit.app A ≫ u_inv ≫ ρ_T
        = (adjC'.unit.app A ≫ u_inv) ≫ ρ_T := (Category.assoc _ _ _).symm
      _ = (adjC'.comp (smallEtaleAdjunctionAb h.hom)).unit.app A ≫
          ((smallEtalePushforwardAbΓIso h.hom).hom.app ((smallEtalePullbackAb h.hom).obj F) ≫
            ρ_T) := by rw [← hu_conj, Category.assoc]
      _ = (adjC'.comp (smallEtaleAdjunctionAb h.hom)).unit.app A ≫ p_ρ ≫ Γ_Φ := by rw [← hnatΓ]
      _ = adjC'.unit.app A ≫ (((smallEtaleAdjunctionAb h.hom).unit.app F).hom.app T ≫ p_ρ) ≫
            Γ_Φ := by rw [Adjunction.comp_unit_app]; simp only [Category.assoc]; rfl
      _ = adjC'.unit.app A ≫ (((etaleSheafEquiv h).unitIso.hom.app F).hom.app T ≫
            (β.inv.app (Φ.obj F)).hom.app T) ≫ Γ_Φ := by rw [hpush_app]
      _ = adjC.unit.app A ≫
          (F.obj.map ((etaleMapInvCompIso h).hom.app (etaleTerminal X)).op ≫
            F.obj.map ((etaleMap h.hom).map (α.hom.app (etaleTerminal X))).op) ≫
          F.obj.map ((etaleMap h.hom).map
            ((smallEtaleBaseChangeFinalIsTerminal h.hom).from (etaleTerminal X))).op := by
            rw [hunit_app, hβ_app]; dsimp only [Γ_Φ]; rw [smallEtalePushforwardAbΓIso_hom_app]; rfl
      _ = adjC.unit.app A ≫ F.obj.map (hT.from ((etaleMap h.hom).obj (etaleTerminal X))).op := by
            rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
            congr 3
            exact hT.hom_ext _ _
  have hinv_cancel : ∀ A : AddCommGrpCat.{u + 1},
      etaleConstSheafPullbackHom h A ≫ etaleConstSheafPullbackInv h A = 𝟙 (etaleConstObj X A) :=
    fun A => by
      let hT := isTerminal_etaleTerminal X
      let adjC := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} hT
      let F := etaleConstObj X A
      let T := op (etaleTerminal X)
      let T_h := op ((etaleMap h.hom).obj (etaleTerminal X))
      let pb_h := (etaleConstSheafPullbackHom h A).hom.app T
      let pb_hi_h := (etaleConstSheafPullbackHom h.symm A).hom.app T_h
      let pb_hi := (etaleConstSheafPullbackHom h.symm A).hom.app T
      let cou := ((etaleSheafEquiv h).counitIso.hom.app F).hom.app T
      apply (adjC.homEquiv A _).injective
      have h1 : adjC.unit.app A ≫ pb_h =
          adjC.unit.app A ≫ F.obj.map (hT.from ((etaleMap h.hom).obj (etaleTerminal X))).op :=
        (adjC.homEquiv A _).apply_symm_apply _
      have h2 : adjC.unit.app A ≫ pb_hi =
          adjC.unit.app A ≫ F.obj.map (hT.from ((etaleMap h.inv).obj (etaleTerminal X))).op :=
        (adjC.homEquiv A _).apply_symm_apply _
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      have hnat : F.obj.map (hT.from ((etaleMap h.hom).obj (etaleTerminal X))).op ≫ pb_hi_h =
          pb_hi ≫ F.obj.map
            ((etaleMap h.inv).map (hT.from ((etaleMap h.hom).obj (etaleTerminal X)))).op :=
        (etaleConstSheafPullbackHom h.symm A).hom.naturality
          (hT.from ((etaleMap h.hom).obj (etaleTerminal X))).op
      have hcounit_app : cou =
          F.obj.map ((etaleMapInvCompIso h.symm).inv.app (etaleTerminal X)).op := by
        simp [cou, T, etaleSheafEquiv]; exact Category.id_comp _
      change adjC.unit.app A ≫ pb_h ≫ pb_hi_h ≫ cou = adjC.unit.app A ≫ 𝟙 _
      calc adjC.unit.app A ≫ pb_h ≫ pb_hi_h ≫ cou
          = (adjC.unit.app A ≫ pb_h) ≫ (pb_hi_h ≫ cou) := by simp only [Category.assoc]
        _ = adjC.unit.app A ≫ (F.obj.map (hT.from ((etaleMap h.hom).obj (etaleTerminal X))).op ≫
              pb_hi_h) ≫ cou := by rw [h1]; simp only [Category.assoc]
        _ = (adjC.unit.app A ≫ pb_hi) ≫ F.obj.map ((etaleMap h.inv).map
              (hT.from ((etaleMap h.hom).obj (etaleTerminal X)))).op ≫ cou := by
              rw [hnat]; simp only [Category.assoc]
        _ = adjC.unit.app A ≫ F.obj.map (hT.from ((etaleMap h.inv).obj (etaleTerminal X))).op ≫
              F.obj.map ((etaleMap h.inv).map (hT.from ((etaleMap h.hom).obj (etaleTerminal X)))).op ≫
              F.obj.map ((etaleMapInvCompIso h.symm).inv.app (etaleTerminal X)).op := by
              rw [h2, hcounit_app]; simp only [Category.assoc]
        _ = adjC.unit.app A ≫ 𝟙 _ := by
              rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
              have hid : (etaleMapInvCompIso h.symm).inv.app (etaleTerminal X) ≫
                  (etaleMap h.inv).map (hT.from ((etaleMap h.hom).obj (etaleTerminal X))) ≫
                  hT.from ((etaleMap h.inv).obj (etaleTerminal X)) = 𝟙 (etaleTerminal X) :=
                hT.hom_ext _ _
              have hmap1 : F.obj.map (𝟙 (etaleTerminal X)).op =
                  𝟙 (F.obj.obj (op (etaleTerminal X))) := by rw [op_id, F.obj.map_id]
              rw [Category.assoc, hid]; exact congrArg (adjC.unit.app A ≫ ·) hmap1
  have htri2 : ∀ A : AddCommGrpCat.{u + 1},
      ρ.inv.app (etaleConstObj X A) ≫ (smallEtalePullbackAbConstantIso h.hom).hom.app A =
        etaleConstSheafPullbackInv h A := fun A => by
    calc ρ.inv.app (etaleConstObj X A) ≫ (smallEtalePullbackAbConstantIso h.hom).hom.app A
        = ρ.inv.app (etaleConstObj X A) ≫ (smallEtalePullbackAbConstantIso h.hom).hom.app A ≫
            (etaleConstSheafPullbackHom h A ≫ etaleConstSheafPullbackInv h A) := by
            rw [hinv_cancel]; erw [Category.comp_id]
      _ = ρ.inv.app (etaleConstObj X A) ≫ ((smallEtalePullbackAbConstantIso h.hom).hom.app A ≫
            (smallEtalePullbackAbConstantIso h.hom).inv.app A ≫ ρ.hom.app (etaleConstObj X A)) ≫
            etaleConstSheafPullbackInv h A := by rw [← htri1 A]; simp only [Category.assoc]
      _ = etaleConstSheafPullbackInv h A := by
            erw [Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc]
  let A_Z := AddCommGrpCat.of (ULift.{u + 1, 0} ℤ)
  let A_Λ := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
  let e_u := Abelian.Ext.mk₀.{u + 1} ((smallEtalePullbackAbConstantIso h.hom).inv.app A_Z)
  let e_v := Abelian.Ext.mk₀.{u + 1} ((smallEtalePullbackAbConstantIso h.hom).hom.app A_Λ)
  let e_rZ := Abelian.Ext.mk₀.{u + 1} (ρ.hom.app (etaleConstObj X A_Z))
  let e_rΛ := Abelian.Ext.mk₀.{u + 1} (ρ.hom.app (etaleConstObj X A_Λ))
  let e_pbH := Abelian.Ext.mk₀.{u + 1} (etaleConstSheafPullbackHom h A_Z)
  let e_pbI := Abelian.Ext.mk₀.{u + 1} (etaleConstSheafPullbackInv h A_Λ)
  let x_P := x.mapExactFunctor (smallEtalePullbackAb h.hom)
  let x_Φ := x.mapExactFunctor Φ
  have hnat_ext : e_rZ.comp x_Φ (zero_add 1) = x_P.comp e_rΛ (add_zero 1) :=
    Stacks.ExtFunctorial.mk₀_comp_mapExactFunctor ρ.hom (etaleConstObj X A_Z) 1 x
  change e_u.comp (x_P.comp e_v (add_zero 1)) (zero_add 1) =
    (e_pbH.comp x_Φ (zero_add 1)).comp e_pbI (add_zero 1)
  calc e_u.comp (x_P.comp e_v (add_zero 1)) (zero_add 1)
      = e_u.comp (x_P.comp (e_rΛ.comp e_pbI (zero_add 0)) (add_zero 1)) (zero_add 1) := by
          dsimp only [e_v, e_rΛ, e_pbI]
          rw [← htri2 A_Λ, Ext.mk₀_comp_mk₀, ← Category.assoc, Iso.hom_inv_id_app]; erw [Category.id_comp]
    _ = e_u.comp ((x_P.comp e_rΛ (add_zero 1)).comp e_pbI (add_zero 1)) (zero_add 1) :=
          by rw [Ext.comp_assoc_of_third_deg_zero]
    _ = e_u.comp ((e_rZ.comp x_Φ (zero_add 1)).comp e_pbI (add_zero 1)) (zero_add 1) :=
          by rw [← hnat_ext]
    _ = ((e_u.comp e_rZ (zero_add 0)).comp x_Φ (zero_add 1)).comp e_pbI (add_zero 1) :=
          by simp only [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero]
    _ = (e_pbH.comp x_Φ (zero_add 1)).comp e_pbI (add_zero 1) := by
          dsimp only [e_u, e_rZ, e_pbH]; rw [Ext.mk₀_comp_mk₀, htri1 A_Z]

end PullbackComparison

end SimplyBranched.Conductors.DDMM
