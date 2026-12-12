/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.CospecializationInjectionHelpers
public import SimplyBranched.Conductors.DDMM.CospecializationPicard
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperBaseChangeTheoremUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.StrictlyHenselianFibreSections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperSmoothCurveSpecialization.ConstantExtRestrictionBijectiveOnExt
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsion.TorsionCohomologySingle

/-!
# Cospecialization Injection and Wild-Inertia Equivariance

For a semistable model `M : SemistableModel p L H` over `𝒪_L` with strict henselization
base `S := strictHenselizationDVR p L`, base-changed model `ℋ_R = S.modelBaseChange M.model.str`,
and `Λ = ZMod (ℓ ^ n)` (`ℓ ≠ p` prime):
1. All-degree Proper Base Change (`bijective_constantExtRestriction_specialFibre`,
   `pbcSpecialExtEquiv`, `pbcSpecialEquiv`), `cospecExtMap` (+ cup-product compatibility
   `cospecExtMap_comp`), and `cospecMap` (+ `cospecMap_eq_ext`).
2. Main theorems: `cospecMap_injective`, `cospecMap_equivariant`, and
   `cospecMap_eq_id_of_restrict_eq_one`.

Pullback functoriality (`etaleConstantPullback`, `etaleConstantPullback_iso_eq_etaleH1AutOfIso`)
and the `Ext^q_Λ(Λ_X, Λ_X) ≃+ H^q_ét(X, Λ)` bridge (`etaleModuleExtAddEquiv`) live in
`SimplyBranched.Conductors.DDMM.CospecializationInjectionHelpers`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched SimplyBranched.WildConductor

universe u

/-! ## Section 1: All-Degree Proper Base Change, `pbcSpecialEquiv`, `cospecExtMap`, and `cospecMap` -/

section PBCProof

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

/-- **All-degree Proper Base Change on the strictly henselian semistable model**: restriction
`Ext^q(Λ, Λ)` from `ℋ_R` to `M.specialFibre` is bijective for every `q : ℕ` and `Λ = ZMod (ℓ ^ n)`. -/
theorem bijective_constantExtRestriction_specialFibre (M : SemistableModel p L H)
    (ℓ n q : ℕ) [Fact ℓ.Prime] :
    let S := strictHenselizationDVR p L
    Function.Bijective (Stacks.EtaleCohomology.constantExtRestriction (ZMod (ℓ ^ n))
      (S.specialFibreToBaseChange M.model.str) q) := by
  intro S
  have _ : StrictlyHenselianLocalRing S.Rsh := instStrictlyHenselianLocalRingRsh S
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero⟩
  have _ : Finite (ZMod (ℓ ^ n)) := Finite.of_fintype (ZMod (ℓ ^ n))
  have _ : IsProper M.model.str := M.model.proper
  have _ : IsProper (Limits.pullback.snd M.model.str S.baseMorph) := inferInstance
  let Y := S.modelBaseChange M.model.str
  let F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} :=
    (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y (ZMod (ℓ ^ n))).obj
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n)) Y.smallEtaleTopology)
  have hFtors : Stacks.Torsion.torsionSheafProperty Y.smallEtaleTopology F := by
    intro U x
    refine ⟨⊤, Y.smallEtaleTopology.top_mem U, fun V g _ =>
      ⟨ℓ ^ n, Nat.pos_of_neZero (ℓ ^ n), ?_⟩⟩
    change (ℓ ^ n) • ((Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
      Y.smallEtaleTopology).obj.map g.op x) = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n)), ZMod.natCast_self, zero_smul]
  have hiso : IsIso ((Stacks.EtaleCohomology.smallEtaleDerivedGlobalSectionsRestriction
      (S.specialFibreToBaseChange M.model.str)).app ((DerivedCategory.singleFunctor _ 0).obj F)) :=
    Stacks.EtaleCohomology.isIso_smallEtaleDerivedGlobalSectionsRestriction_of_cohomologyCommutesWithBaseChange
      S.closedPointToRsh (closedPointToRsh_apply_default S)
      (Limits.pullback.snd M.model.str S.baseMorph)
      (S.specialFibreToBaseChange M.model.str)
      (Limits.pullback.snd M.model.str (closedPointMorph L))
      (Stacks.EtaleCohomology.cohomologyCommutesWithBaseChange_of_isProper
        (Limits.pullback.snd M.model.str S.baseMorph))
      (isPullback_specialFibreToBaseChange S M)
      ((DerivedCategory.singleFunctor _ 0).obj F)
      0 inferInstance
      (Stacks.Torsion.torsionCohomologyProperty_singleFunctor Y.smallEtaleTopology F hFtors)
  exact (Stacks.EtaleCohomology.bijective_constantExtRestriction_iff_isBijectiveOnExt
    (ZMod (ℓ ^ n)) (S.specialFibreToBaseChange M.model.str) q).2
    (Stacks.EtaleCohomology.isBijectiveOnExt_of_isIso_smallEtaleDerivedGlobalSectionsRestriction_single
      (S.specialFibreToBaseChange M.model.str) F hiso q)

end PBCProof

section ProperBaseChangeAndCospec

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

/-- All-degree Proper Base Change isomorphism on `Ext^q(ℤ/ℓ^n, ℤ/ℓ^n)`. -/
def pbcSpecialExtEquiv (M : SemistableModel p L H) (ℓ n q : ℕ) [Fact ℓ.Prime] :
    Abelian.Ext.{u + 1}
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
          ((strictHenselizationDVR p L).modelBaseChange M.model.str).smallEtaleTopology)
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
          ((strictHenselizationDVR p L).modelBaseChange M.model.str).smallEtaleTopology) q ≃+
      Abelian.Ext.{u + 1}
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
          M.specialFibre.smallEtaleTopology)
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
          M.specialFibre.smallEtaleTopology) q :=
  AddEquiv.ofBijective
    (Stacks.EtaleCohomology.constantExtRestriction (ZMod (ℓ ^ n))
      ((strictHenselizationDVR p L).specialFibreToBaseChange M.model.str) q)
    (bijective_constantExtRestriction_specialFibre M ℓ n q)

/-- Proper Base Change isomorphism `H¹_ét(ℋ_R, ℤ/ℓ^n) ≃ₗ H¹_ét(X₀, ℤ/ℓ^n)`. -/
def pbcSpecialEquiv (M : SemistableModel p L H) (ℓ n : ℕ) [Fact ℓ.Prime] :
    etaleH1 ((strictHenselizationDVR p L).modelBaseChange M.model.str) (ZMod (ℓ ^ n)) ≃ₗ[ZMod (ℓ ^ n)]
      etaleH1 M.specialFibre (ZMod (ℓ ^ n)) := by
  let S := strictHenselizationDVR p L
  refine LinearEquiv.ofBijective
    (etaleConstantPullback (S.specialFibreToBaseChange M.model.str) (ZMod (ℓ ^ n))) ?_
  have hbij := bijective_constantExtRestriction_specialFibre M ℓ n 1
  have hfun : (etaleConstantPullback (S.specialFibreToBaseChange M.model.str) (ZMod (ℓ ^ n)) :
        etaleH1 (S.modelBaseChange M.model.str) (ZMod (ℓ ^ n)) →
        etaleH1 M.specialFibre (ZMod (ℓ ^ n))) =
      (etaleModuleExtAddEquiv M.specialFibre (ZMod (ℓ ^ n)) 1) ∘
        (Stacks.EtaleCohomology.constantExtRestriction (ZMod (ℓ ^ n))
          (S.specialFibreToBaseChange M.model.str) 1) ∘
        (etaleModuleExtAddEquiv (S.modelBaseChange M.model.str) (ZMod (ℓ ^ n)) 1).symm := by
    funext x
    let x' : Sheaf.H.{u + 1} (etaleConstSheaf (S.modelBaseChange M.model.str) (ZMod (ℓ ^ n))) 1 := x
    exact ((congrArg (etaleConstantPullbackAddHom (S.specialFibreToBaseChange M.model.str)
        (ZMod (ℓ ^ n)) 1)
        ((etaleModuleExtAddEquiv (S.modelBaseChange M.model.str) (ZMod (ℓ ^ n)) 1).apply_symm_apply
          x')).symm).trans
      (etaleModuleExtAddEquiv_constantExtRestriction
        (S.specialFibreToBaseChange M.model.str) (ZMod (ℓ ^ n)) 1
        ((etaleModuleExtAddEquiv (S.modelBaseChange M.model.str) (ZMod (ℓ ^ n)) 1).symm x')).symm
  exact (congrArg Function.Bijective hfun).mpr
    ((etaleModuleExtAddEquiv M.specialFibre (ZMod (ℓ ^ n)) 1).bijective.comp
      (hbij.comp (etaleModuleExtAddEquiv (S.modelBaseChange M.model.str) (ZMod (ℓ ^ n)) 1).symm.bijective))

/-- All-degree cospecialization map on `Ext^q(ℤ/ℓ^n, ℤ/ℓ^n)` from `M.specialFibre` to
`geomBaseChange H`. -/
def cospecExtMap (M : SemistableModel p L H) (ℓ n q : ℕ) [Fact ℓ.Prime] :
    Abelian.Ext.{u + 1}
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
          M.specialFibre.smallEtaleTopology)
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
          M.specialFibre.smallEtaleTopology) q →+
      Abelian.Ext.{u + 1}
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
          (geomBaseChange H).smallEtaleTopology)
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
          (geomBaseChange H).smallEtaleTopology) q :=
  (Stacks.EtaleCohomology.constantExtRestriction (ZMod (ℓ ^ n))
      (geomFibreToModelBaseChange (strictHenselizationDVR p L) M) q).comp
    (pbcSpecialExtEquiv M ℓ n q).symm.toAddMonoidHom

/-- **Cup-product compatibility of `cospecExtMap`**: `sp(x ∪ y) = sp(x) ∪ sp(y)` for the Yoneda
product on `Ext^*(ℤ/ℓ^n, ℤ/ℓ^n)`. -/
theorem cospecExtMap_comp (M : SemistableModel p L H) (ℓ n : ℕ) [Fact ℓ.Prime]
    {a b c : ℕ} (h : a + b = c)
    (x : Abelian.Ext.{u + 1}
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
        M.specialFibre.smallEtaleTopology)
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
        M.specialFibre.smallEtaleTopology) a)
    (y : Abelian.Ext.{u + 1}
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
        M.specialFibre.smallEtaleTopology)
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
        M.specialFibre.smallEtaleTopology) b) :
    cospecExtMap M ℓ n c (x.comp y h) =
      (cospecExtMap M ℓ n a x).comp (cospecExtMap M ℓ n b y) h := by
  let S := strictHenselizationDVR p L
  let x' := (pbcSpecialExtEquiv M ℓ n a).symm x
  let y' := (pbcSpecialExtEquiv M ℓ n b).symm y
  have hxy : (pbcSpecialExtEquiv M ℓ n c).symm (x.comp y h) = x'.comp y' h := by
    apply (pbcSpecialExtEquiv M ℓ n c).injective
    rw [AddEquiv.apply_symm_apply]
    change x.comp y h = Stacks.EtaleCohomology.constantExtRestriction (ZMod (ℓ ^ n))
      (S.specialFibreToBaseChange M.model.str) c (x'.comp y' h)
    rw [Stacks.EtaleCohomology.constantExtRestriction_comp]
    congr 1
    · exact ((pbcSpecialExtEquiv M ℓ n a).apply_symm_apply x).symm
    · exact ((pbcSpecialExtEquiv M ℓ n b).apply_symm_apply y).symm
  change Stacks.EtaleCohomology.constantExtRestriction (ZMod (ℓ ^ n))
      (geomFibreToModelBaseChange S M) c ((pbcSpecialExtEquiv M ℓ n c).symm (x.comp y h)) = _
  rw [hxy, Stacks.EtaleCohomology.constantExtRestriction_comp]
  rfl

/-- **The cospecialization map** `H¹_ét(X₀, ℤ/ℓ^n) →ₗ[ℤ/ℓ^n] H¹_ét(H_{K̄}, ℤ/ℓ^n)`. -/
def cospecMap (M : SemistableModel p L H) (ℓ n : ℕ) [Fact ℓ.Prime] :
    etaleH1 M.specialFibre (ZMod (ℓ ^ n)) →ₗ[ZMod (ℓ ^ n)]
      etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n)) :=
  (etaleConstantPullback (geomFibreToModelBaseChange (strictHenselizationDVR p L) M)
      (ZMod (ℓ ^ n))).comp
    (pbcSpecialEquiv M ℓ n).symm.toLinearMap

/-- Compatibility of `cospecMap` with `cospecExtMap` (and hence with `constantExtRestriction` and
cup products). -/
theorem cospecMap_eq_ext (M : SemistableModel p L H) (ℓ n : ℕ) [Fact ℓ.Prime]
    (a : Abelian.Ext.{u + 1}
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
        M.specialFibre.smallEtaleTopology)
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ n))
        M.specialFibre.smallEtaleTopology) 1) :
    etaleModuleExtAddEquiv (geomBaseChange H) (ZMod (ℓ ^ n)) 1 (cospecExtMap M ℓ n 1 a) =
      cospecMap M ℓ n (etaleModuleExtAddEquiv M.specialFibre (ZMod (ℓ ^ n)) 1 a) := by
  let S := strictHenselizationDVR p L
  let a' := (pbcSpecialExtEquiv M ℓ n 1).symm a
  have hpbc : (pbcSpecialEquiv M ℓ n).symm
      (etaleModuleExtAddEquiv M.specialFibre (ZMod (ℓ ^ n)) 1 a) =
      etaleModuleExtAddEquiv (S.modelBaseChange M.model.str) (ZMod (ℓ ^ n)) 1 a' := by
    apply (pbcSpecialEquiv M ℓ n).injective
    refine ((pbcSpecialEquiv M ℓ n).apply_symm_apply _).trans ?_
    exact (congrArg (etaleModuleExtAddEquiv M.specialFibre (ZMod (ℓ ^ n)) 1)
      ((pbcSpecialExtEquiv M ℓ n 1).apply_symm_apply a).symm).trans
      (etaleModuleExtAddEquiv_constantExtRestriction
        (S.specialFibreToBaseChange M.model.str) (ZMod (ℓ ^ n)) 1 a')
  exact (etaleModuleExtAddEquiv_constantExtRestriction
      (geomFibreToModelBaseChange S M) (ZMod (ℓ ^ n)) 1 a').trans
    (congrArg (etaleConstantPullback (geomFibreToModelBaseChange S M) (ZMod (ℓ ^ n))) hpbc.symm)

end ProperBaseChangeAndCospec

/-! ## Section 2: Main Theorems — Injectivity and Wild-Inertia Equivariance -/

section MainTheorems

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

/-- **Injectivity of the cospecialization map** `cospecMap M ℓ n : H¹(X₀, ℤ/ℓ^n) ↪ H¹(H_{K̄}, ℤ/ℓ^n)`
for any prime `ℓ ≠ p`. -/
theorem cospecMap_injective (M : SemistableModel p L H) {ℓ : ℕ} [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) (n : ℕ) :
    Function.Injective (cospecMap M ℓ n) := by
  let S := strictHenselizationDVR p L
  let Λ := ZMod (ℓ ^ n)
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero⟩
  have _ : Finite (ZMod (ℓ ^ n)) := Finite.of_fintype (ZMod (ℓ ^ n))
  have hinj_geom : Function.Injective (etaleConstantPullback (geomFibreToModelBaseChange S M) Λ) := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    let α_η : etaleH1 (curveBaseChange H S.Lnr) Λ :=
      etaleConstantPullback (genericFibreToModelBaseChange S M) Λ α
    have hα_geom : etaleConstantPullback (geomBaseChangeToLnr S H) Λ α_η = 0 := by
      dsimp only [α_η]
      rw [etaleConstantPullback_comp (genericFibreToModelBaseChange S M)
        (geomBaseChangeToLnr S H) (geomFibreToModelBaseChange S M) rfl Λ α]
      exact hα
    obtain ⟨σ, hσ⟩ := exists_section_modelBaseChange S M
    let σ_η := sectionToGenericFibre S M σ hσ
    have hα_sec : etaleConstantPullback σ_η Λ α_η = 0 := by
      dsimp only [α_η]
      rw [etaleConstantPullback_comp (genericFibreToModelBaseChange S M) σ_η
        (Spec.map (CommRingCat.ofHom (algebraMap S.Rsh S.Lnr)) ≫ σ)
        (sectionToGenericFibre_comp_genericFibre S M σ hσ).symm Λ α,
        ← etaleConstantPullback_comp σ (Spec.map (CommRingCat.ofHom (algebraMap S.Rsh S.Lnr)))
          (Spec.map (CommRingCat.ofHom (algebraMap S.Rsh S.Lnr)) ≫ σ) rfl Λ α]
      have _ : Subsingleton (etaleH1 (Spec (.of S.Rsh)) Λ) := subsingleton_etaleH1_specRsh S Λ
      rw [Subsingleton.elim (etaleConstantPullback σ Λ α) 0, map_zero]
    let e := (etaleModuleExtAddEquiv (curveBaseChange H S.Lnr) Λ 1).symm α_η
    have he_geom : Stacks.EtaleCohomology.constantExtRestriction Λ (geomBaseChangeToLnr S H) 1 e = 0 :=
      (etaleModuleExtAddEquiv (geomBaseChange H) Λ 1).injective <|
        (etaleModuleExtAddEquiv_constantExtRestriction (geomBaseChangeToLnr S H) Λ 1 e).trans <|
          (congrArg (etaleConstantPullbackAddHom (geomBaseChangeToLnr S H) Λ 1)
            ((etaleModuleExtAddEquiv (curveBaseChange H S.Lnr) Λ 1).apply_symm_apply α_η)).trans <|
            hα_geom.trans (map_zero (etaleModuleExtAddEquiv (geomBaseChange H) Λ 1)).symm
    have he_sec : Stacks.EtaleCohomology.constantExtRestriction Λ σ_η 1 e = 0 :=
      (etaleModuleExtAddEquiv (Spec (.of S.Lnr)) Λ 1).injective <|
        (etaleModuleExtAddEquiv_constantExtRestriction σ_η Λ 1 e).trans <|
          (congrArg (etaleConstantPullbackAddHom σ_η Λ 1)
            ((etaleModuleExtAddEquiv (curveBaseChange H S.Lnr) Λ 1).apply_symm_apply α_η)).trans <|
            hα_sec.trans (map_zero (etaleModuleExtAddEquiv (Spec (.of S.Lnr)) Λ 1)).symm
    have he0 : e = 0 :=
      eq_zero_of_constantExtRestriction_geom_and_section S H hpℓ n σ_η
        (sectionToGenericFibre_snd S M σ hσ) e he_geom he_sec
    have hα_η0 : α_η = 0 :=
      ((etaleModuleExtAddEquiv (curveBaseChange H S.Lnr) Λ 1).apply_symm_apply α_η).symm.trans <|
        (congrArg (etaleModuleExtAddEquiv (curveBaseChange H S.Lnr) Λ 1) he0).trans
          (map_zero (etaleModuleExtAddEquiv (curveBaseChange H S.Lnr) Λ 1))
    have hres0 : Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1}
        (genericFibreToModelBaseChange S M) (etaleConstSheaf (S.modelBaseChange M.model.str) Λ) 1
        α = 0 := by
      let κ := (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0}
        (genericFibreToModelBaseChange S M)).app (AddCommGrpCat.of (ULift.{u + 1, 0} Λ))
      let r := Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1}
        (genericFibreToModelBaseChange S M)
        ((constantSheaf (S.modelBaseChange M.model.str).smallEtaleTopology
          AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1, 0} Λ))) 1 α
      have hr : Sheaf.H.map.{u + 1} κ.hom 1 r = 0 := hα_η0
      have h1 : Sheaf.H.map.{u + 1} κ.inv 1 (Sheaf.H.map.{u + 1} κ.hom 1 r) = 0 :=
        (congrArg (Sheaf.H.map.{u + 1} κ.inv 1) hr).trans (map_zero (Sheaf.H.map.{u + 1} κ.inv 1))
      exact (Sheaf.H.map_id_apply r).symm.trans <|
        (congrArg (fun f => Sheaf.H.map.{u + 1} f 1 r) κ.hom_inv_id.symm).trans <|
          (Sheaf.H.map_comp_apply κ.hom κ.inv r).trans h1
    exact injective_genericFibre_etaleRestriction S M Λ
      (hres0.trans (map_zero (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1}
        (genericFibreToModelBaseChange S M)
        (etaleConstSheaf (S.modelBaseChange M.model.str) Λ) 1)).symm)
  exact hinj_geom.comp (pbcSpecialEquiv M ℓ n).symm.injective

/-- **Wild-inertia equivariance of `cospecMap`**: for `σ₀ ∈ absWildInertia p K` and
`σ_I = wildToInertia ⟨(absGalRestrictNormed L σ₀)⁻¹, _⟩`, `cospecMap` intertwines
`M.action.specialAut σ_I` with `baseGalIso H σ₀`. -/
theorem cospecMap_equivariant (M : SemistableModel p L H) [IsGalois K L]
    (ℓ n : ℕ) [Fact ℓ.Prime] (σ₀ : Field.absoluteGaloisGroup K)
    (hσ₀ : σ₀ ∈ absWildInertia p K) :
    let hwild : (absGalRestrictNormed L σ₀)⁻¹ ∈ wildInertiaSubgroup p K L := by
      have h1 : absGalRestrictNormed L σ₀ ∈ wildInertiaSubgroup p K L := by
        rw [← (absUpperRamificationGroup_restrict_eq p L).2.2]
        exact Subgroup.mem_map_of_mem _ hσ₀
      exact Subgroup.inv_mem _ h1
    let σ_I : inertiaSubgroup p K L := wildToInertia ⟨(absGalRestrictNormed L σ₀)⁻¹, hwild⟩
    ∀ x : etaleH1 M.specialFibre (ZMod (ℓ ^ n)),
      cospecMap M ℓ n
          (etaleH1AutOfIso M.specialFibre (ZMod (ℓ ^ n)) (M.action.specialAut σ_I) x) =
        etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H σ₀)
          (cospecMap M ℓ n x) := by
  intro hwild σ_I x
  let S := strictHenselizationDVR p L
  let Λ := ZMod (ℓ ^ n)
  let y := (pbcSpecialEquiv M ℓ n).symm x
  have hxy : etaleConstantPullback (S.specialFibreToBaseChange M.model.str) Λ y = x :=
    (pbcSpecialEquiv M ℓ n).apply_symm_apply x
  let autR := autModelBaseChange S M σ_I
  have hpbc_aut : (pbcSpecialEquiv M ℓ n).symm
      (etaleH1AutOfIso M.specialFibre Λ (M.action.specialAut σ_I) x) =
      etaleConstantPullback autR.hom Λ y := by
    apply (pbcSpecialEquiv M ℓ n).injective
    rw [LinearEquiv.apply_symm_apply]
    change etaleH1AutOfIso M.specialFibre Λ (M.action.specialAut σ_I) x =
      etaleConstantPullback (S.specialFibreToBaseChange M.model.str) Λ
        (etaleConstantPullback autR.hom Λ y)
    rw [← etaleConstantPullback_iso_eq_etaleH1AutOfIso, ← hxy,
      etaleConstantPullback_comp (S.specialFibreToBaseChange M.model.str)
        (M.action.specialAut σ_I).hom
        (S.specialFibreToBaseChange M.model.str ≫ autR.hom)
        (specialFibreToBaseChange_comp_autModelBaseChange S M σ_I).symm Λ y,
      ← etaleConstantPullback_comp autR.hom (S.specialFibreToBaseChange M.model.str)
        (S.specialFibreToBaseChange M.model.str ≫ autR.hom) rfl Λ y]
  change etaleConstantPullback (geomFibreToModelBaseChange S M) Λ
      ((pbcSpecialEquiv M ℓ n).symm
        (etaleH1AutOfIso M.specialFibre Λ (M.action.specialAut σ_I) x)) =
    etaleH1AutOfIso (geomBaseChange H) Λ (baseGalIso H σ₀)
      (etaleConstantPullback (geomFibreToModelBaseChange S M) Λ y)
  rw [hpbc_aut, ← etaleConstantPullback_iso_eq_etaleH1AutOfIso,
    etaleConstantPullback_comp autR.hom (geomFibreToModelBaseChange S M)
      ((baseGalIso H σ₀).hom ≫ geomFibreToModelBaseChange S M)
      (geomFibreToModelBaseChange_comp_autModelBaseChange S M σ₀ hσ₀) Λ y,
    ← etaleConstantPullback_comp (geomFibreToModelBaseChange S M) (baseGalIso H σ₀).hom
      ((baseGalIso H σ₀).hom ≫ geomFibreToModelBaseChange S M) rfl Λ y]

/-- Corollary: if `σ₀ ∈ absWildInertia p K` restricts trivially to `L`, then `baseGalIso H σ₀`
acts as the identity on the image of `cospecMap M ℓ n`. -/
theorem cospecMap_eq_id_of_restrict_eq_one (M : SemistableModel p L H) [IsGalois K L]
    (ℓ n : ℕ) [Fact ℓ.Prime] (σ₀ : Field.absoluteGaloisGroup K)
    (hσ₀ : σ₀ ∈ absWildInertia p K) (hres : absGalRestrictNormed L σ₀ = 1)
    (x : etaleH1 M.specialFibre (ZMod (ℓ ^ n))) :
    etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H σ₀) (cospecMap M ℓ n x) =
      cospecMap M ℓ n x := by
  have heq := cospecMap_equivariant M ℓ n σ₀ hσ₀ x
  rw [← heq]
  congr 1
  have hσ_one : wildToInertia (⟨(absGalRestrictNormed L σ₀)⁻¹, by
      have h1 : absGalRestrictNormed L σ₀ ∈ wildInertiaSubgroup p K L := by
        rw [← (absUpperRamificationGroup_restrict_eq p L).2.2]
        exact Subgroup.mem_map_of_mem _ hσ₀
      exact Subgroup.inv_mem _ h1⟩ : wildInertiaSubgroup p K L) = 1 :=
    Subtype.ext (by simp [wildToInertia, hres])
  rw [hσ_one, M.action.specialAut_one, ← etaleConstantPullback_iso_eq_etaleH1AutOfIso,
    Iso.refl_hom]
  exact etaleConstantPullbackAddHom_id (ZMod (ℓ ^ n)) 1 x

end MainTheorems

end SimplyBranched.Conductors.DDMM
