/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.Definitions
public import SimplyBranched.Deformation.ExtLocalHelpers
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness

/-!
# Local-to-global `Ext¹` decomposition and formal local models

This file formalizes **Lemmas 2.4 and 2.5** of arXiv:2607.24454 §2:
1. `SimplyBranched.lemma_2_4`: over `k` of char `0`, `Ext¹_{𝒪_C}(Ω_{C/D}, 𝒪_C)` decomposes
   canonically as a `k`-vector space direct sum over the finite ramification locus `S` of `π`,
   with `z`-summand `Γ(C, W_z) / (m_z) ≃ 𝒪_{C, z} / (m_z) ≃ Ext¹_{𝒪_{C,z}}(Ω_{𝒪_{C,z}/𝒪_{D,π(z)}}, 𝒪_{C,z})`.
2. `SimplyBranched.lemma_2_5`: over an algebraically closed field `Ω` of char `0`,
   `m_z · 𝒪_{C, z} = (ϖ_z^{e_z - 1})` and `𝒪_{C, z} / (m_z) ≃ₐ[Ω] Ω[[X]] / (X^{e_z - 1})`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace SimplyBranched.Deformation

attribute [local implicit_reducible] CategoryTheory.Functor.sheafPushforwardContinuous

/-- `k`-module structure on `Abelian.Ext` induced by an explicit `Linear k 𝒞` instance. -/
@[instance_reducible]
def extModuleOfLinear {k : Type u} [Field k] {𝒞 : Type*} [Category.{u} 𝒞] [Abelian 𝒞]
    [HasExt.{u} 𝒞] (_instLin : Linear k 𝒞) (X Y : 𝒞) (n : ℕ) :
    Module k (Abelian.Ext.{u} X Y n) :=
  inferInstance

/-- `M₁ ≃ₗ[k] M₂` with explicit `Module k` instances on domain and codomain. -/
abbrev LinearEquivOn (k : Type u) {M₁ M₂ : Type*} [Field k]
    [AddCommMonoid M₁] [AddCommMonoid M₂]
    (_m₁ : Module k M₁) (_m₂ : Module k M₂) : Type _ :=
  M₁ ≃ₗ[k] M₂

/-- Pointwise `k`-module structure on a pi type with explicit fiber module instances. -/
@[instance_reducible]
def piModuleOf {ι : Type*} {M : ι → Type*} {k : Type u} [Field k]
    [∀ i, AddCommMonoid (M i)] (m : ∀ i, Module k (M i)) :
    Module k (∀ i, M i) :=
  @Pi.module ι M k _ _ m

/-- `k`-module structure on an ideal quotient induced by an explicit `Algebra k R`. -/
@[instance_reducible]
def idealQuotientModuleOf {k R : Type*} [Field k] [CommRing R]
    (_instAlg : Algebra k R) (I : Ideal R) :
    Module k (R ⧸ I) :=
  inferInstance

/-- `k`-algebra structure on an ideal quotient induced by an explicit `Algebra k R`. -/
@[instance_reducible]
def idealQuotientAlgebraOf {k R : Type*} [Field k] [CommRing R]
    (_instAlg : Algebra k R) (I : Ideal R) :
    Algebra k (R ⧸ I) :=
  inferInstance

/-- `A ≃ₐ[k] B` with explicit `Algebra k` instances on domain and codomain. -/
abbrev AlgEquivOn (k : Type u) {A B : Type*} [Field k] [CommRing A] [CommRing B]
    (_a₁ : Algebra k A) (_a₂ : Algebra k B) : Type _ :=
  A ≃ₐ[k] B

/-- `k`-linear equivalence between `R ⧸ I.restrictScalars k` and `R ⧸ I` over `_instAlg`. -/
def idealQuotientSubmoduleEquiv {k R : Type*} [Field k] [CommRing R]
    [_instAlg : Algebra k R] (I : Ideal R) :
    LinearEquivOn k (inferInstance : Module k (R ⧸ I.restrictScalars k))
      (idealQuotientModuleOf _instAlg I) where
  toFun := id
  map_add' _ _ := rfl
  map_smul' c x := by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective (p := I.restrictScalars k) x
    rw [← Submodule.Quotient.mk_smul, RingHom.id_apply]
    exact (congrArg (Ideal.Quotient.mk I) (Algebra.smul_def c r)).trans
      (Algebra.smul_def (R := k) (A := R ⧸ I) c (Ideal.Quotient.mk I r)).symm
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

/-- `k`-module structure on `ModuleCat` `Ext` induced by an explicit `Algebra k R`. -/
@[instance_reducible]
def moduleCatExtModuleOfAlgebra {k R : Type u} [Field k] [CommRing R] [Small.{u} R]
    (_instAlg : Algebra k R) (X Y : ModuleCat.{u} R) (n : ℕ) :
    Module k (Abelian.Ext.{u} X Y n) :=
  extModuleOfLinear (@ModuleCat.linearOverField k inferInstance R inferInstance _instAlg) X Y n

/-- Cotangent quotient isomorphism `Ω[S ⁄ R] ≃ₗ[S] S ⧸ (m)` over an explicit `Algebra R S`. -/
abbrev ChartCotangentQuotWith {R S : Type u} [CommRing R] [CommRing S]
    (_inst : Algebra R S) (m : S) : Type u :=
  Ω[S ⁄ R] ≃ₗ[S] (S ⧸ Ideal.span {m})

/-- Localization at a prime ideal of a domain is injective. -/
theorem isLocalization_atPrime_injective {A R : Type*} [CommRing A] [IsDomain A] [CommRing R]
    [Algebra A R] (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime R p] :
    Function.Injective (algebraMap A R) :=
  IsLocalization.injective (M := p.primeCompl) R fun _ ha =>
    mem_nonZeroDivisors_iff_ne_zero.mpr fun ha0 => ha (ha0 ▸ p.zero_mem)

/-- Relating `schemeSectionScalarHom` to `appLE`. -/
theorem schemeSectionScalarHom_eq_appLE {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (U : X.Opens) :
    schemeSectionScalarHom f (op U) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top).hom :=
  rfl

/-- The sheaf of relative differentials `Ω_{C/D}` viewed in `SheafOfModules C.toScheme.ringCatSheaf`. -/
def curveCoverCotangentSheaf {k : Type u} [Field k] {C D : SmoothCurve k} (π : CurveCover k C D) :
    SheafOfModules.{u} C.toScheme.ringCatSheaf :=
  Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials π.toHom.toLRSHom.toShHom

/-- Restriction of global constant sections along `C.str` commutes with taking stalks. -/
theorem smoothCurve_appLE_top_germ {k : Type u} [Field k] (C : SmoothCurve k)
    {W : C.toScheme.Opens} {x : C.toScheme} (hxW : x ∈ W) (c : k) :
    ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ ⊤ le_top ≫
        C.toScheme.presheaf.Γgerm x).hom c =
      (C.toScheme.presheaf.germ W x hxW).hom
        (((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ W le_top).hom c) :=
  congrArg (fun f => ((Scheme.ΓSpecIso (.of k)).inv ≫ f).hom c)
    ((congrArg (C.str.appLE ⊤ ⊤ le_top ≫ ·)
        (TopCat.Presheaf.germ_res C.toScheme.presheaf (homOfLE le_top) x hxW).symm).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.toScheme.presheaf.germ W x hxW)
          ((Category.assoc _ _ _).trans
            (congrArg (C.str.app ⊤ ≫ ·)
              (Functor.map_comp C.toScheme.presheaf _ _).symm)))))

section Lemma24

variable {k : Type u} [Field k] [CharZero k] {C D : SmoothCurve k}

/-- Two ideals of a commutative ring giving `R`-linearly isomorphic quotients are equal. -/
theorem ideal_eq_of_quot_linearEquiv {R : Type*} [CommRing R] (I J : Ideal R)
    (e : (R ⧸ I) ≃ₗ[R] (R ⧸ J)) : I = J := by
  have hiff : ∀ (K : Ideal R) (r : R), r ∈ K ↔ ∀ x : R ⧸ K, r • x = 0 := fun K r =>
    ⟨fun hr x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right a K hr),
    fun h => by
      have h1 := h (Ideal.Quotient.mk K 1)
      change Ideal.Quotient.mk K (r * 1) = 0 at h1
      rw [mul_one] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1⟩
  ext r
  rw [hiff I r, hiff J r]
  exact ⟨fun h y => by rw [← e.apply_symm_apply y, ← e.map_smul, h (e.symm y), map_zero],
    fun h x => e.injective (by rw [e.map_smul, h (e x), map_zero])⟩

/-- Helper: `localizationKaehlerQuotient` maps `1 ⊗ₜ D B_D B_C u` to `D R_D R_C (algebraMap u)`. -/
theorem localizationKaehlerQuotient_tmul_D {B_D B_C R_D R_C : Type u}
    [CommRing B_D] [CommRing B_C] [CommRing R_D] [CommRing R_C]
    [Algebra B_D B_C] [Algebra B_D R_D] [Algebra B_C R_C] [Algebra B_D R_C] [Algebra R_D R_C]
    [IsScalarTower B_D R_D R_C] [IsScalarTower B_D B_C R_C]
    (pD : Submonoid B_D) [IsLocalization pD R_D]
    (pC : Submonoid B_C) [IsLocalization pC R_C] (u : B_C) :
    localizationKaehlerQuotient pD pC (1 ⊗ₜ[B_C] KaehlerDifferential.D B_D B_C u) =
      KaehlerDifferential.D R_D R_C (algebraMap B_C R_C u) := by
  dsimp only [localizationKaehlerQuotient, LinearEquiv.trans_apply]
  change KaehlerDifferential.map B_D R_D R_C R_C
      (localizationKaehlerTop pC (1 ⊗ₜ[B_C] KaehlerDifferential.D B_D B_C u)) = _
  have he1 : localizationKaehlerTop pC (1 ⊗ₜ[B_C] KaehlerDifferential.D B_D B_C u) =
      KaehlerDifferential.D B_D R_C (algebraMap B_C R_C u) := by
    dsimp only [localizationKaehlerTop]
    change (((KaehlerDifferential.map B_D B_D B_C R_C).restrictScalars B_C).liftBaseChange R_C)
        (1 ⊗ₜ[B_C] KaehlerDifferential.D B_D B_C u) = _
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    exact KaehlerDifferential.map_D B_D B_D B_C R_C u
  rw [he1]
  exact KaehlerDifferential.map_D B_D R_D R_C R_C (algebraMap B_C R_C u)

/-- On any scheme `X`, germs of two affine-open generators of an ideal sheaf `I` at a common point
generate the same ideal in `X.presheaf.stalk x`. -/
theorem idealSheaf_germ_span_eq {X : Scheme.{u}} (I : X.IdealSheafData)
    {U₁ U₂ : X.affineOpens} {x : X} (hx₁ : x ∈ U₁.1) (hx₂ : x ∈ U₂.1)
    (g₁ : Γ(X, U₁.1)) (g₂ : Γ(X, U₂.1))
    (h₁ : I.ideal U₁ = Ideal.span {g₁}) (h₂ : I.ideal U₂ = Ideal.span {g₂}) :
    Ideal.span {(X.presheaf.germ U₁.1 x hx₁).hom g₁} =
      Ideal.span {(X.presheaf.germ U₂.1 x hx₂).hom g₂} := by
  obtain ⟨W, hW, hxW, hW_le⟩ :=
    exists_isAffineOpen_mem_and_subset (U := U₁.1 ⊓ U₂.1) (x := x) ⟨hx₁, hx₂⟩
  have hW₁ : (⟨W, hW⟩ : X.affineOpens) ≤ U₁ := hW_le.trans inf_le_left
  have hW₂ : (⟨W, hW⟩ : X.affineOpens) ≤ U₂ := hW_le.trans inf_le_right
  have hW₁' : W ≤ U₁.1 := hW₁
  have hW₂' : W ≤ U₂.1 := hW₂
  have hm₁ : Ideal.span {(X.presheaf.map (homOfLE hW₁').op).hom g₁} = I.ideal ⟨W, hW⟩ := by
    rw [← Set.image_singleton, ← Ideal.map_span, ← h₁]
    exact I.map_ideal hW₁
  have hm₂ : Ideal.span {(X.presheaf.map (homOfLE hW₂').op).hom g₂} = I.ideal ⟨W, hW⟩ := by
    rw [← Set.image_singleton, ← Ideal.map_span, ← h₂]
    exact I.map_ideal hW₂
  have hmap : Ideal.span {(X.presheaf.germ W x hxW).hom ((X.presheaf.map (homOfLE hW₁').op).hom g₁)} =
      Ideal.span {(X.presheaf.germ W x hxW).hom ((X.presheaf.map (homOfLE hW₂').op).hom g₂)} := by
    rw [← Set.image_singleton, ← Ideal.map_span, hm₁, ← hm₂, Ideal.map_span, Set.image_singleton]
  rw [TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hW₁') x hxW g₁,
    TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hW₂') x hxW g₂] at hmap
  exact hmap

/-- The ramification support `(ramificationIdealOfHom π.toHom).supportSet` is finite in `C`. -/
theorem ramificationSupport_finite (π : CurveCover k C D) :
    (ramificationIdealOfHom π.toHom).supportSet.Finite := by
  refine finite_of_isClosed_ne_univ_smoothCurve C
    (ramificationIdealOfHom π.toHom).isClosed_supportSet fun huniv => ?_
  have hmem : genericPoint C.toScheme ∈ (ramificationIdealOfHom π.toHom).supportSet :=
    huniv.symm ▸ Set.mem_univ _
  exact @ramificationIdeal_curve_not_mem_genericPoint k _ _ C D π hmem

/-- Canonical finset of ramification points of `π : C ⟶ D`. -/
def ramificationSupportFinset (π : CurveCover k C D) : Finset C.toScheme :=
  (ramificationSupport_finite π).toFinset

@[simp]
theorem mem_ramificationSupportFinset_iff (π : CurveCover k C D) {x : C.toScheme} :
    x ∈ ramificationSupportFinset π ↔ x ∈ (ramificationIdealOfHom π.toHom).supportSet :=
  Set.Finite.mem_toFinset _

theorem ne_genericPoint_of_mem_ramificationSupportFinset (π : CurveCover k C D)
    {x : C.toScheme} (hx : x ∈ ramificationSupportFinset π) :
    x ≠ genericPoint C.toScheme := by
  rw [mem_ramificationSupportFinset_iff] at hx
  intro heq
  subst heq
  exact @ramificationIdeal_curve_not_mem_genericPoint k _ _ C D π hx

omit [CharZero k] in
/-- Helper for `moduleOfDifferentials_stalk_subsingleton_of_notMem_ramification`. -/
theorem moduleOfDifferentials_stalk_subsingleton_aux (π : CurveCover k C D) {x : C.toScheme}
    {V : D.toScheme.affineOpens} {W : C.toScheme.affineOpens} (hxW : x ∈ W.1)
    (hWV : W.1 ≤ π.toHom ⁻¹ᵁ V.1) (g : Γ(C.toScheme, W.1))
    (hg_nmem : g ∉ (W.2.primeIdealOf ⟨x, hxW⟩).asIdeal)
    [_algV : Algebra Γ(D.toScheme, V.1) Γ(C.toScheme, W.1)]
    [_algC : Algebra Γ(C.toScheme, W.1) (C.toScheme.presheaf.stalk x)]
    [_algD : Algebra Γ(D.toScheme, V.1) (D.toScheme.presheaf.stalk (π.toHom.base x))]
    [_alg_f : Algebra (D.toScheme.presheaf.stalk (π.toHom.base x)) (C.toScheme.presheaf.stalk x)]
    [_algDC : Algebra Γ(D.toScheme, V.1) (C.toScheme.presheaf.stalk x)]
    [_tower1 : IsScalarTower Γ(D.toScheme, V.1) (D.toScheme.presheaf.stalk (π.toHom.base x))
      (C.toScheme.presheaf.stalk x)]
    [_tower2 : IsScalarTower Γ(D.toScheme, V.1) Γ(C.toScheme, W.1) (C.toScheme.presheaf.stalk x)]
    [_locC : IsLocalization.AtPrime (C.toScheme.presheaf.stalk x) (W.2.primeIdealOf ⟨x, hxW⟩).asIdeal]
    [_locD : IsLocalization.AtPrime (D.toScheme.presheaf.stalk (π.toHom.base x))
      (V.2.primeIdealOf ⟨π.toHom.base x, hWV hxW⟩).asIdeal]
    (eQuot : Ω[Γ(C.toScheme, W.1) ⁄ Γ(D.toScheme, V.1)] ≃ₗ[Γ(C.toScheme, W.1)]
      (Γ(C.toScheme, W.1) ⧸ Ideal.span {g})) :
    Subsingleton Ω[C.toScheme.presheaf.stalk x ⁄ D.toScheme.presheaf.stalk (π.toHom.base x)] := by
  let R_z := C.toScheme.presheaf.stalk x
  let B_y := D.toScheme.presheaf.stalk (π.toHom.base x)
  let p := W.2.primeIdealOf ⟨x, hxW⟩; let q := V.2.primeIdealOf ⟨π.toHom.base x, hWV hxW⟩
  let g_z : R_z := algebraMap Γ(C.toScheme, W.1) R_z g
  have hunit : IsUnit g_z := (IsLocalization.AtPrime.isUnit_to_map_iff R_z p.asIdeal g).mpr hg_nmem
  have hsub_quot : Subsingleton (R_z ⧸ Ideal.span {g_z}) :=
    Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hunit)
  let eStalkQuot : (R_z ⧸ Ideal.span {g_z}) ≃ₗ[R_z] Ω[R_z ⁄ B_y] :=
    ((Submodule.quotEquivOfEq _ _ (by rw [Ideal.map_span, Set.image_singleton])).symm.trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R_z (Ideal.span {g})).toLinearEquiv).trans
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R_z _) eQuot.symm).trans
        (localizationKaehlerQuotient q.asIdeal.primeCompl p.asIdeal.primeCompl))
  exact ⟨fun _ _ => eStalkQuot.symm.injective (hsub_quot.elim _ _)⟩

/-- Outside `ramificationSupportFinset π`, the stalk of `moduleOfDifferentials π` is trivial. -/
theorem moduleOfDifferentials_stalk_subsingleton_of_notMem_ramification
    (π : CurveCover k C D) {x : C.toScheme} (hx : x ∉ ramificationSupportFinset π) :
    Subsingleton (((ExtensionByZeroModules.toAb C.toScheme.ringCatSheaf).obj
      (curveCoverCotangentSheaf π)).stalk x) := by
  rw [mem_ramificationSupportFinset_iff] at hx
  obtain ⟨_U_S, V, W, hxW, _hVU, hWV, g, _hstdV, _hstdW, ⟨eQuot⟩, hideal⟩ :=
    exists_chart_ramificationIdeal_eq_span (DeformationOver.toRelativeCurveCover π) x
  dsimp only [DeformationOver.toRelativeCurveCover, SmoothCurve.toRelativeSmoothCurve] at V W hxW hWV g eQuot hideal
  let algV := Stacks.Smooth.algebraAppLE π.toHom hWV
  let p := W.2.primeIdealOf ⟨x, hxW⟩
  have hg_nmem : g ∉ p.asIdeal := by
    intro hmem; apply hx
    rw [Scheme.IdealSheafData.mem_supportSet_iff_of_mem hxW, hideal, Scheme.mem_zeroLocus_iff]
    intro f hf hbasic
    erw [Ideal.mem_span_singleton] at hf
    obtain ⟨c, rfl⟩ := hf
    have hbasic_g : x ∈ C.toScheme.basicOpen g := (C.toScheme.basicOpen_mul g c ▸ hbasic).1
    have hp_mem : p ∈ PrimeSpectrum.basicOpen g := by
      rw [← W.2.fromSpec_preimage_basicOpen g]
      show W.2.fromSpec p ∈ C.toScheme.basicOpen g
      rw [W.2.fromSpec_primeIdealOf ⟨x, hxW⟩]
      exact hbasic_g
    exact hp_mem hmem
  let algC := C.toScheme.presheaf.algebra_section_stalk ⟨x, hxW⟩
  let locC := W.2.isLocalization_stalk ⟨x, hxW⟩
  let algD := D.toScheme.presheaf.algebra_section_stalk ⟨π.toHom.base x, hWV hxW⟩
  let locD := V.2.isLocalization_stalk ⟨π.toHom.base x, hWV hxW⟩
  let alg_f := schemeStalkAlgebra π.toHom x
  let algDC : Algebra Γ(D.toScheme, V.1) (C.toScheme.presheaf.stalk x) :=
    (alg_f.algebraMap.comp algD.algebraMap).toAlgebra
  have tower1 : @IsScalarTower Γ(D.toScheme, V.1) (D.toScheme.presheaf.stalk (π.toHom.base x))
      (C.toScheme.presheaf.stalk x) algD.toSMul alg_f.toSMul algDC.toSMul :=
    @IsScalarTower.of_algebraMap_eq _ _ _ _ _ _ algD alg_f algDC fun _ => rfl
  have tower2 : @IsScalarTower Γ(D.toScheme, V.1) Γ(C.toScheme, W.1) (C.toScheme.presheaf.stalk x)
      algV.toSMul algC.toSMul algDC.toSMul :=
    @IsScalarTower.of_algebraMap_eq _ _ _ _ _ _ algV algC algDC fun d =>
      (Scheme.Hom.germ_stalkMap_apply π.toHom V.1 x (hWV hxW) d).trans (by
        dsimp only [Scheme.Hom.appLE]; exact (TopCat.Presheaf.germ_res_apply C.toScheme.presheaf _ x hxW _).symm)
  have hsub_kaehler : @Subsingleton (@KaehlerDifferential
      (D.toScheme.presheaf.stalk (π.toHom.base x)) (C.toScheme.presheaf.stalk x) _ _ alg_f) :=
    @moduleOfDifferentials_stalk_subsingleton_aux k _ C D π x V W hxW hWV g hg_nmem
      algV algC algD alg_f algDC tower1 tower2 locC locD eQuot
  dsimp only [curveCoverCotangentSheaf]
  exact (@moduleOfDifferentials_stalkLinearEquiv_kaehler _ _ π.toHom x).toEquiv.subsingleton

omit [CharZero k] in
theorem chart_res_shortExact {C D : SmoothCurve k} (π : CurveCover k C D)
    {V : D.toScheme.Opens} (hV : IsAffineOpen V)
    {W : C.toScheme.Opens} (hW : IsAffineOpen W) (hWV : W ≤ π.toHom ⁻¹ᵁ V)
    (hW_ne : Nonempty W)
    [algDC : Algebra Γ(D.toScheme, V) Γ(C.toScheme, W)]
    (h_algDC : algDC = Stacks.Smooth.algebraAppLE π.toHom hWV)
    (m : Γ(C.toScheme, W)) (hm_ne0 : m ≠ 0)
    (eQuot : ChartCotangentQuotWith algDC m)
    (ω_gen : Ω[Γ(C.toScheme, W) ⁄ Γ(D.toScheme, V)])
    (heQuot1 : eQuot ω_gen = Ideal.Quotient.mk (Ideal.span {m}) 1)
    (ω₀ : (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
      π.toHom.toLRSHom.toShHom).val.obj (op W))
    (hmω₀ : m • ω₀ = 0)
    (hgerm_ω₀ : ∀ (x : C.toScheme) (hx : x ∈ W),
      let _instAlgStalk := schemeStalkAlgebra π.toHom x
      let _instAlgD : Algebra Γ(D.toScheme, V) (D.toScheme.presheaf.stalk (π.toHom.base x)) :=
        D.toScheme.presheaf.algebra_section_stalk ⟨π.toHom.base x, hWV hx⟩
      let _instAlgC : Algebra Γ(C.toScheme, W) (C.toScheme.presheaf.stalk x) :=
        C.toScheme.presheaf.algebra_section_stalk ⟨x, hx⟩
      let _instAlgDC : Algebra Γ(D.toScheme, V) (C.toScheme.presheaf.stalk x) :=
        (_instAlgStalk.algebraMap.comp _instAlgD.algebraMap).toAlgebra
      let _locC : IsLocalization.AtPrime (C.toScheme.presheaf.stalk x)
          (hW.primeIdealOf ⟨x, hx⟩).asIdeal :=
        hW.isLocalization_stalk ⟨x, hx⟩
      let _locD : IsLocalization.AtPrime (D.toScheme.presheaf.stalk (π.toHom.base x))
          (hV.primeIdealOf ⟨π.toHom.base x, hWV hx⟩).asIdeal :=
        hV.isLocalization_stalk ⟨π.toHom.base x, hWV hx⟩
      have _t1 : IsScalarTower Γ(D.toScheme, V) (D.toScheme.presheaf.stalk (π.toHom.base x))
          (C.toScheme.presheaf.stalk x) := .of_algebraMap_eq fun _ => rfl
      have _t2 : IsScalarTower Γ(D.toScheme, V) Γ(C.toScheme, W) (C.toScheme.presheaf.stalk x) :=
        .of_algebraMap_eq fun d => by
          change (π.toHom.stalkMap x).hom (D.toScheme.presheaf.germ V _ (hWV hx) d) =
            C.toScheme.presheaf.germ W x hx (algDC.algebraMap d)
          rw [h_algDC]
          exact (Scheme.Hom.germ_stalkMap_apply π.toHom V x (hWV hx) d).trans
            (by dsimp only [Scheme.Hom.appLE]; exact (TopCat.Presheaf.germ_res_apply C.toScheme.presheaf _ x hx _).symm)
      (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom x)
        ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
            π.toHom.toLRSHom.toShHom).val.presheaf W x hx).hom ω₀) =
      localizationKaehlerQuotient
        (hV.primeIdealOf ⟨π.toHom.base x, hWV hx⟩).asIdeal.primeCompl
        (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        (1 ⊗ₜ[Γ(C.toScheme, W)] ω_gen)) :
    ∃ (q_res : SheafOfModules.unit (ExtensionByZeroModules.resRing W C.toScheme.ringCatSheaf) ⟶
        (ExtensionByZeroModules.jStar W C.toScheme.ringCatSheaf).obj
          (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials π.toHom.toLRSHom.toShHom))
      (hw : jShriekSmulUnit C.toScheme W m ≫ q_res = 0),
      (ShortComplex.mk (jShriekSmulUnit C.toScheme W m) q_res hw).ShortExact := by
  let Ω_π := Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials π.toHom.toLRSHom.toShHom
  let unitW := SheafOfModules.unit (ExtensionByZeroModules.resRing W C.toScheme.ringCatSheaf)
  let M_res := (ExtensionByZeroModules.jStar W C.toScheme.ringCatSheaf).obj Ω_π
  let ω_top : M_res.val.obj (op ⊤) :=
    Ω_π.val.map (homOfLE (opens_imF_le_self W ⊤)).op ω₀
  let q_res : unitW ⟶ M_res :=
    { val :=
        { app := fun U => ModuleCat.ofHom
            { toFun := fun r => (r : Γ(C.toScheme, (TopCat.Presheaf.imF W).obj U.unop)) •
                M_res.val.map (homOfLE le_top : U.unop ⟶ ⊤).op ω_top
              map_add' := fun _ _ => add_smul _ _ _
              map_smul' := fun r₁ r₂ => by
                change ((r₁ : _) * r₂) • _ = (r₁ : _) • (r₂ • _); exact mul_smul _ _ _ }
          naturality := fun {U V'} i => ModuleCat.hom_ext (LinearMap.ext fun r => by
            have hcomp : M_res.val.map i (M_res.val.map (homOfLE le_top : U.unop ⟶ ⊤).op ω_top) =
                M_res.val.map (homOfLE le_top : V'.unop ⟶ ⊤).op ω_top := by
              rw [← PresheafOfModules.map_comp_apply]; exact congrArg (M_res.val.map · ω_top) (opens_op_eq _ _)
            exact ((PresheafOfModules.map_smul M_res.val i r _).trans
              (congrArg (((ExtensionByZeroModules.resRing W C.toScheme.ringCatSheaf).obj.map i r) • ·)
                hcomp)).symm) } }
  have hcomp_res : jShriekSmulUnit C.toScheme W m ≫ q_res = 0 := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
      ModuleCat.hom_ext (LinearMap.ext fun (r : Γ(C.toScheme, (TopCat.Presheaf.imF W).obj U.unop)) => ?_))
    let m_top : (ExtensionByZeroModules.resRing W C.toScheme.ringCatSheaf).obj.obj (op ⊤) :=
      (C.toScheme.presheaf.map (homOfLE (opens_imF_le_self W ⊤)).op).hom m
    have hm_top : m_top • ω_top = 0 :=
      (PresheafOfModules.map_smul Ω_π.val (homOfLE (opens_imF_le_self W ⊤)).op m ω₀).symm.trans
        (by rw [hmω₀, map_zero]; rfl)
    let r' : (ExtensionByZeroModules.resRing W C.toScheme.ringCatSheaf).obj.obj U := r
    let mU : Γ(C.toScheme, (TopCat.Presheaf.imF W).obj U.unop) :=
      (C.toScheme.presheaf.map (homOfLE (opens_imF_le_self W U.unop)).op).hom m
    have hcomm_mul : mU * r = r * mU := mul_comm mU r
    let mU' : (ExtensionByZeroModules.resRing W C.toScheme.ringCatSheaf).obj.obj U := mU
    have hmU_eq : mU' =
        (ExtensionByZeroModules.resRing W C.toScheme.ringCatSheaf).obj.map
          (homOfLE le_top : U.unop ⟶ ⊤).op m_top := by
      change (C.toScheme.presheaf.map _).hom m = (C.toScheme.presheaf.map _ ≫ C.toScheme.presheaf.map _).hom m
      rw [← Functor.map_comp]
      exact congrArg (fun f => (C.toScheme.presheaf.map f).hom m) (opens_op_eq _ _)
    change q_res.val.app U (mU * r) = 0
    rw [hcomm_mul]
    change (r' * mU') •
        M_res.val.map (homOfLE le_top : U.unop ⟶ ⊤).op ω_top = 0
    rw [mul_smul, hmU_eq, ← PresheafOfModules.map_smul M_res.val, hm_top, map_zero, smul_zero]
  let S_res : ShortComplex (SheafOfModules.{u} (ExtensionByZeroModules.resRing W C.toScheme.ringCatSheaf)) :=
    ShortComplex.mk (jShriekSmulUnit C.toScheme W m) q_res hcomp_res
  have hS_res : S_res.ShortExact := by
    rw [AlgebraicGeometry.SheafOfModules.shortExact_iff_stalkFunctor_map_shortExact]
    intro x
    let xW : W := x
    let p := hW.primeIdealOf ⟨xW.1, xW.2⟩
    let q := hV.primeIdealOf ⟨π.toHom.base xW.1, hWV xW.2⟩
    let _instAlgStalk := schemeStalkAlgebra π.toHom xW.1
    let _instAlgD : Algebra Γ(D.toScheme, V) (D.toScheme.presheaf.stalk (π.toHom.base xW.1)) :=
      D.toScheme.presheaf.algebra_section_stalk ⟨π.toHom.base xW.1, hWV xW.2⟩
    let _instAlgC : Algebra Γ(C.toScheme, W) (C.toScheme.presheaf.stalk xW.1) :=
      C.toScheme.presheaf.algebra_section_stalk ⟨xW.1, xW.2⟩
    let _instAlgDC : Algebra Γ(D.toScheme, V) (C.toScheme.presheaf.stalk xW.1) :=
      (_instAlgStalk.algebraMap.comp _instAlgD.algebraMap).toAlgebra
    let _locC : IsLocalization.AtPrime (C.toScheme.presheaf.stalk xW.1) p.asIdeal :=
      hW.isLocalization_stalk ⟨xW.1, xW.2⟩
    let _locD : IsLocalization.AtPrime (D.toScheme.presheaf.stalk (π.toHom.base xW.1)) q.asIdeal :=
      hV.isLocalization_stalk ⟨π.toHom.base xW.1, hWV xW.2⟩
    have _t1 : IsScalarTower Γ(D.toScheme, V) (D.toScheme.presheaf.stalk (π.toHom.base xW.1))
        (C.toScheme.presheaf.stalk xW.1) := .of_algebraMap_eq fun _ => rfl
    have _t2 : IsScalarTower Γ(D.toScheme, V) Γ(C.toScheme, W) (C.toScheme.presheaf.stalk xW.1) :=
      .of_algebraMap_eq fun d => by
        change (π.toHom.stalkMap xW.1).hom (D.toScheme.presheaf.germ V _ (hWV xW.2) d) =
          C.toScheme.presheaf.germ W xW.1 xW.2 (algDC.algebraMap d)
        rw [h_algDC]
        exact (Scheme.Hom.germ_stalkMap_apply π.toHom V xW.1 (hWV xW.2) d).trans
          (by dsimp only [Scheme.Hom.appLE]; exact (TopCat.Presheaf.germ_res_apply C.toScheme.presheaf _ xW.1 xW.2 _).symm)
    have hdomW : IsDomain Γ(C.toScheme, W) :=
      smoothCurve_section_isDomain C W hW ⟨hW_ne.some.1, hW_ne.some.2⟩
    have hdom_stalk : IsDomain (C.toScheme.presheaf.stalk xW.1) :=
      IsLocalization.isDomain_of_atPrime (C.toScheme.presheaf.stalk xW.1) p.asIdeal
    have hm_stalk_ne0 : (C.toScheme.presheaf.germ W xW.1 xW.2).hom m ≠ 0 := by
      intro h0
      exact hm_ne0 (isLocalization_atPrime_injective p.asIdeal (h0.trans (map_zero _).symm))
    let isoU_ab : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
          (SheafOfModules.unit C.toScheme.ringCatSheaf).val.presheaf xW.1 ≅
        (forget₂ RingCat.{u} AddCommGrpCat.{u}).obj
          ((forget₂ CommRingCat.{u} RingCat.{u}).obj (C.toScheme.presheaf.stalk xW.1)) :=
      IsColimit.coconePointUniqueUpToIso
        (colimit.isColimit ((OpenNhds.inclusion xW.1).op ⋙
          (SheafOfModules.unit C.toScheme.ringCatSheaf).val.presheaf))
        (isColimitOfPreserves (forget₂ RingCat.{u} AddCommGrpCat.{u})
          (isColimitOfPreserves (forget₂ CommRingCat.{u} RingCat.{u})
            (colimit.isColimit ((OpenNhds.inclusion xW.1).op ⋙ C.toScheme.presheaf))))
    let eU : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
          (X := ExtensionByZeroModules.Usp W) unitW.val.presheaf x ≃+
        C.toScheme.presheaf.stalk xW.1 :=
      ((TopCat.Presheaf.stalkRestrictIso W
          (SheafOfModules.unit C.toScheme.ringCatSheaf).val.presheaf x).trans
        isoU_ab).addCommGroupIsoToAddEquiv
    have heU_germ : ∀ (U : Opens (ExtensionByZeroModules.Usp W)) (hxU : x ∈ U)
        (r : Γ(C.toScheme, (TopCat.Presheaf.imF W).obj U)),
        eU ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) unitW.val.presheaf U x hxU).hom r) =
          (C.toScheme.presheaf.germ ((TopCat.Presheaf.imF W).obj U) xW.1 ⟨x, hxU, rfl⟩).hom r := by
      intro U hxU r
      have h1 := ConcreteCategory.congr_hom
        (TopCat.Presheaf.stalkRestrictIso_germ W
          (SheafOfModules.unit C.toScheme.ringCatSheaf).val.presheaf U x hxU) r
      have h2 := ConcreteCategory.congr_hom
        (IsColimit.comp_coconePointUniqueUpToIso_hom
          (colimit.isColimit ((OpenNhds.inclusion xW.1).op ⋙
            (SheafOfModules.unit C.toScheme.ringCatSheaf).val.presheaf))
          (isColimitOfPreserves (forget₂ RingCat.{u} AddCommGrpCat.{u})
            (isColimitOfPreserves (forget₂ CommRingCat.{u} RingCat.{u})
              (colimit.isColimit ((OpenNhds.inclusion xW.1).op ⋙ C.toScheme.presheaf))))
          (op ⟨(TopCat.Presheaf.imF W).obj U, ⟨x, hxU, rfl⟩⟩)) r
      exact (congrArg isoU_ab.hom.hom h1).trans h2
    let _ := stalkObjSchemeModule C.toScheme xW.1 Ω_π
    let eLoc : (C.toScheme.presheaf.stalk xW.1 ⊗[Γ(C.toScheme, W)]
          KaehlerDifferential Γ(D.toScheme, V) Γ(C.toScheme, W)) ≃ₗ[
          C.toScheme.presheaf.stalk xW.1]
        KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom xW.1))
          (C.toScheme.presheaf.stalk xW.1) :=
      localizationKaehlerQuotient q.asIdeal.primeCompl p.asIdeal.primeCompl
    let eM_rest :=
      eLoc.symm.trans
        ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) eQuot).trans
          ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot (C.toScheme.presheaf.stalk xW.1)
            (Ideal.span {m})).symm.toLinearEquiv.trans
            (Submodule.quotEquivOfEq _ _ (by rw [Ideal.map_span, Set.image_singleton]))))
    let eM_tail :=
      (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom xW.1).trans eM_rest
    let eM : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
          (X := ExtensionByZeroModules.Usp W) M_res.val.presheaf x ≃+
        (C.toScheme.presheaf.stalk xW.1 ⧸ Ideal.span {(C.toScheme.presheaf.germ W xW.1 xW.2).hom m}) :=
      ((TopCat.Presheaf.stalkRestrictIso W Ω_π.val.presheaf x).addCommGroupIsoToAddEquiv).trans
        eM_tail.toAddEquiv
    have hf_comm : ∀ a : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
          (X := ExtensionByZeroModules.Usp W) unitW.val.presheaf x,
        eU ((ConcreteCategory.hom (AlgebraicGeometry.SheafOfModules.stalkMap
          (ExtensionByZeroModules.resRing W C.toScheme.ringCatSheaf) x
          (jShriekSmulUnit C.toScheme W m))) a) =
        (C.toScheme.presheaf.germ W xW.1 xW.2).hom m * eU a := by
      intro a
      obtain ⟨U, hxU, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) unitW.val.presheaf a
      let r' : Γ(C.toScheme, (TopCat.Presheaf.imF W).obj U) := r
      let mU : Γ(C.toScheme, (TopCat.Presheaf.imF W).obj U) :=
        (C.toScheme.presheaf.map (homOfLE (opens_imF_le_self W U)).op).hom m
      erw [AlgebraicGeometry.SheafOfModules.stalkMap_germ]
      change eU ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) unitW.val.presheaf U x hxU).hom
          (mU * r')) =
        (C.toScheme.presheaf.germ W xW.1 xW.2).hom m *
          eU ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) unitW.val.presheaf U x hxU).hom r')
      rw [heU_germ U hxU _, heU_germ U hxU r', map_mul]
      congr 1
      exact TopCat.Presheaf.germ_res_apply C.toScheme.presheaf (homOfLE (opens_imF_le_self W U)) xW.1 ⟨x, hxU, rfl⟩ m
    have hg_comm : ∀ a : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
          (X := ExtensionByZeroModules.Usp W) unitW.val.presheaf x,
        eM ((ConcreteCategory.hom (AlgebraicGeometry.SheafOfModules.stalkMap
          (ExtensionByZeroModules.resRing W C.toScheme.ringCatSheaf) x q_res)) a) =
        Ideal.Quotient.mk (Ideal.span {(C.toScheme.presheaf.germ W xW.1 xW.2).hom m}) (eU a) := by
      intro a
      obtain ⟨U, hxU, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) unitW.val.presheaf a
      erw [AlgebraicGeometry.SheafOfModules.stalkMap_germ]
      have hres_r : eU ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) unitW.val.presheaf U x hxU).hom r) =
          (C.toScheme.presheaf.germ ((TopCat.Presheaf.imF W).obj U) xW.1 ⟨x, hxU, rfl⟩).hom r :=
        heU_germ U hxU r
      rw [hres_r]
      let r_raw : Γ(C.toScheme, (TopCat.Presheaf.imF W).obj U) := r
      let r_st : (structureSheafRing C.toScheme.toSheafedSpace).obj.obj (op ((TopCat.Presheaf.imF W).obj U)) := r
      let ωU_res : M_res.val.obj (op U) := M_res.val.map (homOfLE le_top : U ⟶ ⊤).op ω_top
      let ωU_st : Ω_π.val.obj (op ((TopCat.Presheaf.imF W).obj U)) :=
        Ω_π.val.map (homOfLE (opens_imF_le_self W U)).op ω₀
      let ωU_res_st : Ω_π.val.obj (op ((TopCat.Presheaf.imF W).obj U)) := ωU_res
      have hωU : ωU_res_st = ωU_st := by
        change Ω_π.val.map ((TopCat.Presheaf.imF W).map (homOfLE le_top : U ⟶ ⊤)).op
            (Ω_π.val.map (homOfLE (opens_imF_le_self W ⊤)).op ω₀) =
          Ω_π.val.map (homOfLE (opens_imF_le_self W U)).op ω₀
        rw [← PresheafOfModules.map_comp_apply]
        rfl
      have hq_val : (q_res.val.app (op U) r : Ω_π.val.obj (op ((TopCat.Presheaf.imF W).obj U))) =
          r_st • ωU_st :=
        show (r_st • ωU_res_st : Ω_π.val.obj (op ((TopCat.Presheaf.imF W).obj U))) = r_st • ωU_st from
          congrArg (r_st • ·) hωU
      let St := AlgebraicGeometry.SheafOfModules.stalkObj
        (structureSheafRing C.toScheme.toRingedSpace) xW.1 Ω_π
      let rg : C.toScheme.presheaf.stalk xW.1 :=
        (C.toScheme.presheaf.germ ((TopCat.Presheaf.imF W).obj U) xW.1 ⟨x, hxU, rfl⟩).hom r_raw
      let sωU : St := (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω_π.val.presheaf
        ((TopCat.Presheaf.imF W).obj U) xW.1 ⟨x, hxU, rfl⟩).hom ωU_st
      let sω₀ : St := (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω_π.val.presheaf W xW.1 xW.2).hom ω₀
      have hg1 : ((TopCat.Presheaf.stalkRestrictIso W Ω_π.val.presheaf x).hom
            ((TopCat.Presheaf.germ M_res.val.presheaf U x hxU).hom (q_res.val.app (op U) r)) : St) =
          (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω_π.val.presheaf
            ((TopCat.Presheaf.imF W).obj U) xW.1 ⟨x, hxU, rfl⟩).hom (r_st • ωU_st) :=
        (congrArg (TopCat.Presheaf.stalkRestrictIso W Ω_π.val.presheaf x).hom
          (congrArg (TopCat.Presheaf.germ M_res.val.presheaf U x hxU).hom hq_val)).trans
          (congrArg (·.hom (r_st • ωU_st))
            (TopCat.Presheaf.stalkRestrictIso_germ W Ω_π.val.presheaf U x hxU))
      have hg2 : ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω_π.val.presheaf
            ((TopCat.Presheaf.imF W).obj U) xW.1 ⟨x, hxU, rfl⟩).hom (r_st • ωU_st) : St) =
          rg • sωU :=
        (stalkObjSchemeModule_smul C.toScheme xW.1 Ω_π ((TopCat.Presheaf.imF W).obj U)
          ⟨x, hxU, rfl⟩ r_raw ωU_st).symm
      have hg3 : sωU = sω₀ :=
        TopCat.Presheaf.germ_res_apply Ω_π.val.presheaf (homOfLE (opens_imF_le_self W U))
          xW.1 ⟨x, hxU, rfl⟩ ω₀
      have hgerm_q : ((TopCat.Presheaf.stalkRestrictIso W Ω_π.val.presheaf x).hom
            ((TopCat.Presheaf.germ M_res.val.presheaf U x hxU).hom (q_res.val.app (op U) r)) : St) =
          rg • sω₀ :=
        hg1.trans (hg2.trans (congrArg (rg • ·) hg3))
      have hω₀_tail : eM_tail sω₀ =
          Ideal.Quotient.mk (Ideal.span {(C.toScheme.presheaf.germ W xW.1 xW.2).hom m}) 1 := by
        have hstep1 : eM_tail sω₀ = eM_rest (eLoc (1 ⊗ₜ[Γ(C.toScheme, W)] ω_gen)) :=
          congrArg eM_rest (hgerm_ω₀ xW.1 xW.2)
        refine hstep1.trans ?_
        dsimp only [eM_rest, LinearEquiv.trans_apply]
        rw [LinearEquiv.symm_apply_apply,
          TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, heQuot1,
          map_one (Ideal.Quotient.mk (Ideal.span {m})), AlgEquiv.toLinearEquiv_apply]
        have h1 :
            (Algebra.TensorProduct.quotIdealMapEquivTensorQuot
              (C.toScheme.presheaf.stalk xW.1) (Ideal.span {m})).symm
              ((1 : C.toScheme.presheaf.stalk xW.1) ⊗ₜ[Γ(C.toScheme, W)]
                (1 : Γ(C.toScheme, W) ⧸ Ideal.span {m})) =
            Ideal.Quotient.mk
              (Ideal.map (algebraMap Γ(C.toScheme, W) (C.toScheme.presheaf.stalk xW.1))
                (Ideal.span {m}))
              (1 : C.toScheme.presheaf.stalk xW.1) := by
          rw [← Algebra.TensorProduct.one_def, map_one,
            ← map_one (Ideal.Quotient.mk
              (Ideal.map (algebraMap Γ(C.toScheme, W) (C.toScheme.presheaf.stalk xW.1))
                (Ideal.span {m})))]
        rw [h1]
        exact Submodule.quotEquivOfEq_mk _ _ _ (1 : C.toScheme.presheaf.stalk xW.1)
      have h_eM : eM ((TopCat.Presheaf.germ M_res.val.presheaf U x hxU).hom (q_res.val.app (op U) r)) =
          eM_tail ((TopCat.Presheaf.stalkRestrictIso W Ω_π.val.presheaf x).hom
            ((TopCat.Presheaf.germ M_res.val.presheaf U x hxU).hom (q_res.val.app (op U) r))) := rfl
      have h_map : eM_tail (rg • sω₀) =
          rg • Ideal.Quotient.mk (Ideal.span {(C.toScheme.presheaf.germ W xW.1 xW.2).hom m}) 1 :=
        (eM_tail.map_smul rg sω₀).trans (congrArg (rg • ·) hω₀_tail)
      exact h_eM.trans ((congrArg eM_tail hgerm_q).trans (h_map.trans (congrArg
        (Ideal.Quotient.mk (Ideal.span {(C.toScheme.presheaf.germ W xW.1 xW.2).hom m}))
        (mul_one rg))))
    have hf_map : (S_res.map (SheafOfModules.stalkFunctor
        (ExtensionByZeroModules.resRing W C.toScheme.ringCatSheaf) x)).f =
        AlgebraicGeometry.SheafOfModules.stalkMap
          (ExtensionByZeroModules.resRing W C.toScheme.ringCatSheaf) x
          (jShriekSmulUnit C.toScheme W m) := rfl
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      intro y hy
      have hy_g : (ConcreteCategory.hom (AlgebraicGeometry.SheafOfModules.stalkMap
          (ExtensionByZeroModules.resRing W C.toScheme.ringCatSheaf) x q_res)) y = 0 := hy
      have hy' : Ideal.Quotient.mk (Ideal.span {(C.toScheme.presheaf.germ W xW.1 xW.2).hom m}) (eU y) = 0 :=
        (hg_comm y).symm.trans ((congrArg eM hy_g).trans (map_zero eM))
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy'
      obtain ⟨c, hc⟩ := hy'
      refine ⟨eU.symm c, eU.injective ?_⟩
      exact (hf_comm (eU.symm c)).trans
        ((congrArg ((C.toScheme.presheaf.germ W xW.1 xW.2).hom m * ·)
          (eU.apply_symm_apply c)).trans hc.symm)
    · rw [ModuleCat.mono_iff_injective]
      intro a b hab
      rw [hf_map] at hab
      apply eU.injective
      apply mul_left_cancel₀ hm_stalk_ne0
      rw [← hf_comm a, ← hf_comm b]
      exact congrArg eU hab
    · rw [ModuleCat.epi_iff_surjective]
      intro y
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eM y)
      refine ⟨eU.symm r, eM.injective ?_⟩
      exact (hg_comm (eU.symm r)).trans
        ((congrArg (Ideal.Quotient.mk (Ideal.span {(C.toScheme.presheaf.germ W xW.1 xW.2).hom m}))
          (eU.apply_symm_apply r)).trans hr)
  exact ⟨q_res, hcomp_res, hS_res⟩

/-- Chart short exact sequence `0 → (j_W)_! 𝒪_W → (j_W)_! 𝒪_W → (j_W)_! (j_W^* Ω_π) → 0`
around any affine standard-smooth chart `W ≤ π⁻¹ V` (`Nonempty W`), with explicit multiplication
map `jShriekSmulUnit C.toScheme W m`. -/
theorem chart_shortExact_jShriek {C D : SmoothCurve k} (π : CurveCover k C D)
    {V : D.toScheme.Opens} (hV : IsAffineOpen V)
    {W : C.toScheme.Opens} (hW : IsAffineOpen W) (hWV : W ≤ π.toHom ⁻¹ᵁ V)
    (hW_ne : Nonempty W)
    (hstdV : RingHom.IsStandardSmoothOfRelativeDimension 1
      ((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appLE ⊤ V le_top).hom)
    (hstdW : RingHom.IsStandardSmoothOfRelativeDimension 1
      ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ W le_top).hom) :
    let Ω_π := curveCoverCotangentSheaf π
    ∃ (m : Γ(C.toScheme, W))
      (X₃ : SheafOfModules.{u} C.toScheme.ringCatSheaf)
      (g : (ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).obj
          (SheafOfModules.unit (ExtensionByZeroModules.resRing W C.toScheme.ringCatSheaf)) ⟶ X₃)
      (hw : (ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).map
          (jShriekSmulUnit C.toScheme W m) ≫ g = 0),
      X₃ = (ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).obj
        ((ExtensionByZeroModules.jStar W C.toScheme.ringCatSheaf).obj Ω_π) ∧
      (ShortComplex.mk
        ((ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).map
          (jShriekSmulUnit C.toScheme W m))
        g hw).ShortExact ∧
      m ≠ 0 ∧
      Nonempty (ChartCotangentQuotWith (Stacks.Smooth.algebraAppLE π.toHom hWV) m) ∧
      (ramificationIdealOfHom π.toHom).ideal ⟨W, hW⟩ = Ideal.span {m} := by
  let h_sh := π.toHom.toLRSHom.toShHom
  let Ω_π := Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials h_sh
  let algkD : Algebra k Γ(D.toScheme, V) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appLE ⊤ V le_top).hom.toAlgebra
  let algkC : Algebra k Γ(C.toScheme, W) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ W le_top).hom.toAlgebra
  let algDC : Algebra Γ(D.toScheme, V) Γ(C.toScheme, W) := Stacks.Smooth.algebraAppLE π.toHom hWV
  have htower : IsScalarTower k Γ(D.toScheme, V) Γ(C.toScheme, W) :=
    .of_algebraMap_eq fun c => by
      change ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ W le_top).hom c =
        (π.toHom.appLE V W hWV).hom (((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appLE ⊤ V le_top).hom c)
      have h_str : (Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ W le_top =
          (Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appLE ⊤ V le_top ≫ π.toHom.appLE V W hWV :=
        congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·)
          ((congrArg (fun f => f.appLE ⊤ W le_top) π.over.symm).trans
            (Scheme.Hom.appLE_comp_appLE π.toHom D.str ⊤ V W le_top hWV).symm)
      exact congrArg (fun f => f.hom c) h_str
  have hstdV' : Algebra.IsStandardSmoothOfRelativeDimension 1 k Γ(D.toScheme, V) :=
    hstdV.toAlgebra
  have hstdW' : Algebra.IsStandardSmoothOfRelativeDimension 1 k Γ(C.toScheme, W) :=
    hstdW.toAlgebra
  obtain ⟨eD⟩ := @kaehlerDifferentialEquivSelfOfIsStandardSmooth k Γ(D.toScheme, V) _ _ algkD hstdV'
  obtain ⟨eC⟩ := @kaehlerDifferentialEquivSelfOfIsStandardSmooth k Γ(C.toScheme, W) _ _ algkC hstdW'
  let α : Γ(C.toScheme, W) →ₗ[Γ(C.toScheme, W)] Ω[Γ(C.toScheme, W) ⁄ k] :=
    (KaehlerDifferential.mapBaseChange k Γ(D.toScheme, V) Γ(C.toScheme, W)).comp
      ((TensorProduct.AlgebraTensorModule.rid Γ(D.toScheme, V) Γ(C.toScheme, W)
          Γ(C.toScheme, W)).symm.trans
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Γ(C.toScheme, W) _)
          eD.symm)).toLinearMap
  let m : Γ(C.toScheme, W) := eC (α 1)
  have hex := KaehlerDifferential.exact_mapBaseChange_map k Γ(D.toScheme, V) Γ(C.toScheme, W)
  have hsurj : Function.Surjective
      (KaehlerDifferential.map k Γ(D.toScheme, V) Γ(C.toScheme, W) Γ(C.toScheme, W)) :=
    KaehlerDifferential.map_surjective k Γ(D.toScheme, V) Γ(C.toScheme, W)
  let ψ : Γ(C.toScheme, W) →ₗ[Γ(C.toScheme, W)] Ω[Γ(C.toScheme, W) ⁄ Γ(D.toScheme, V)] :=
    (KaehlerDifferential.map k Γ(D.toScheme, V) Γ(C.toScheme, W) Γ(C.toScheme, W)).comp
      eC.symm.toLinearMap
  have hψ_surj : Function.Surjective ψ := hsurj.comp eC.symm.surjective
  have hψ_ker : LinearMap.ker ψ = (Ideal.span {m} : Submodule Γ(C.toScheme, W) Γ(C.toScheme, W)) := by
    rw [LinearMap.ker_comp]
    have hker_eq : LinearMap.ker
        (KaehlerDifferential.map k Γ(D.toScheme, V) Γ(C.toScheme, W) Γ(C.toScheme, W)) =
        LinearMap.range α := by
      refine Submodule.ext fun z => (hex z).trans ?_
      dsimp only [α]
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr (LinearEquiv.surjective _),
        Submodule.map_top]
      exact Iff.rfl
    rw [hker_eq]
    refine Submodule.ext fun z => ?_
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearMap.mem_range,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, ?_⟩
      calc z = eC (eC.symm z) := (eC.apply_symm_apply z).symm
        _ = eC (α r) := congrArg eC hr.symm
        _ = eC (r • α 1) := congrArg eC (by rw [← map_smul, smul_eq_mul, mul_one])
        _ = r • eC (α 1) := eC.map_smul r (α 1)
        _ = m * r := by rw [smul_eq_mul, mul_comm]
    · rintro ⟨r, rfl⟩
      refine ⟨r, eC.injective ?_⟩
      calc eC (α r) = eC (r • α 1) := congrArg eC (by rw [← map_smul, smul_eq_mul, mul_one])
        _ = r • eC (α 1) := eC.map_smul r (α 1)
        _ = m * r := by rw [smul_eq_mul, mul_comm]
        _ = eC (eC.symm (m * r)) := (eC.apply_symm_apply (m * r)).symm
  let eQuot : Ω[Γ(C.toScheme, W) ⁄ Γ(D.toScheme, V)] ≃ₗ[Γ(C.toScheme, W)]
      (Γ(C.toScheme, W) ⧸ Ideal.span {m}) :=
    (ψ.quotKerEquivOfSurjective hψ_surj).symm.trans (Submodule.quotEquivOfEq _ _ hψ_ker)
  have hideal : (ramificationIdealOfHom π.toHom).ideal ⟨W, hW⟩ = Ideal.span {m} := by
    have hqc : (Stacks.Smooth.cotangentSheaf π.toHom).IsQuasicoherent :=
      isQuasicoherent_cotangentSheaf π.toHom
    have hft : (Stacks.Smooth.cotangentSheaf π.toHom).IsFiniteType :=
      isFiniteType_cotangentSheaf π.toHom
    have hft_cov : Algebra.FiniteType Γ(D.toScheme, V) Γ(C.toScheme, W) :=
      (RingHom.finiteType_algebraMap).mp (π.toHom.finiteType_appLE hV hW hWV)
    have hfinK : Module.Finite Γ(C.toScheme, W) Ω[Γ(C.toScheme, W) ⁄ Γ(D.toScheme, V)] :=
      KaehlerDifferential.finite _ _
    have hfinSec : Module.Finite Γ(C.toScheme, W) Γ(Stacks.Smooth.cotangentSheaf π.toHom, W) :=
      Module.Finite.equiv (cotangentSheafSectionsEquiv π.toHom hV hW hWV).symm
    dsimp only [ramificationIdealOfHom]
    rw [AlgebraicGeometry.fittingIdeal_ideal (Stacks.Smooth.cotangentSheaf π.toHom) 0 ⟨W, hW⟩,
      fittingIdeal_eq_of_linearEquiv_int (cotangentSheafSectionsEquiv π.toHom hV hW hWV) 0,
      fittingIdeal_eq_of_linearEquiv_int eQuot 0]
    exact ((fittingIdeal_basic_properties.{u, u, u, u} (R := Γ(C.toScheme, W))
      (M := Γ(C.toScheme, W) ⧸ Ideal.span {m})).2.2.2.2.2.2.2 (Ideal.span {m})).trans rfl
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    let η := genericPoint C.toScheme
    have hη_mem : η ∈ W := by
      obtain ⟨x₀, hx₀⟩ := hW_ne
      exact ((genericPoint_spec C.toScheme).specializes (Set.mem_univ x₀)).mem_open W.isOpen hx₀
    apply @ramificationIdeal_curve_not_mem_genericPoint k _ _ C D π
    rw [Scheme.IdealSheafData.mem_supportSet_iff_of_mem (U := ⟨W, hW⟩) hη_mem, hideal, hm0,
      Scheme.zeroLocus_span]
    simp only [Scheme.mem_zeroLocus_iff, Set.mem_singleton_iff, forall_eq, Scheme.basicOpen_zero]
    exact not_false
  let modkW : Module k (Ω_π.val.obj (op W)) :=
    Module.compHom (Ω_π.val.obj (op W)) (algebraMap k Γ(C.toScheme, W))
  have _tower_kW : IsScalarTower k Γ(C.toScheme, W) (Ω_π.val.obj (op W)) :=
    ⟨fun c r m' => by
      change (algebraMap k Γ(C.toScheme, W) c * r) • m' =
        algebraMap k Γ(C.toScheme, W) c • (r • m')
      rw [mul_smul]⟩
  let univD := Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h_sh
  let D_W : @Derivation k Γ(C.toScheme, W) (Ω_π.val.obj (op W)) _ _ _ algkC _ modkW :=
    { toFun := fun r => univD.d r
      map_add' := fun r₁ r₂ => map_add univD.d r₁ r₂
      map_smul' := fun c r => by
        let a : Γ(C.toScheme, W) := algebraMap k Γ(C.toScheme, W) c
        have hmul : univD.d (X := op W) (a * r) = a • univD.d (X := op W) r + r • univD.d (X := op W) a :=
          univD.d_mul a r
        have ha_eq : a = (C.toScheme.presheaf.map (homOfLE hWV).op).hom
            ((π.toHom.app V).hom (algebraMap k Γ(D.toScheme, V) c)) :=
          (IsScalarTower.algebraMap_apply k Γ(D.toScheme, V) Γ(C.toScheme, W) c).trans rfl
        have h0_V : univD.d (X := op (π.toHom ⁻¹ᵁ V))
            ((π.toHom.app V).hom (algebraMap k Γ(D.toScheme, V) c)) = 0 := by
          have h0' := univD.d_app
            (((Stacks.Smooth.inverseImageUnit π.toHom).hom.app (op V)).hom
              (algebraMap k Γ(D.toScheme, V) c))
          erw [Stacks.Smooth.inverseImageStructureApp_unit π.toHom V
            (algebraMap k Γ(D.toScheme, V) c)] at h0'
          exact h0'
        have h0_a : univD.d (X := op W) a = 0 := by
          have hd_map := univD.d_map (homOfLE hWV).op
            ((π.toHom.app V).hom (algebraMap k Γ(D.toScheme, V) c))
          exact (congrArg (univD.d (X := op W)) ha_eq).trans
            (hd_map.trans ((congrArg (Ω_π.val.map (homOfLE hWV).op) h0_V).trans (map_zero _)))
        have hterm : r • univD.d (X := op W) a = 0 :=
          (congrArg (r • ·) h0_a).trans (smul_zero _)
        change univD.d (X := op W) (a * r) = a • univD.d (X := op W) r
        exact hmul.trans ((congrArg (a • univD.d (X := op W) r + ·) hterm).trans (add_zero _))
      map_one_eq_zero' := univD.d_one (op W)
      leibniz' := fun r₁ r₂ => (univD.d_mul r₁ r₂).trans rfl }
  let liftD : Ω[Γ(C.toScheme, W) ⁄ k] →ₗ[Γ(C.toScheme, W)] Ω_π.val.obj (op W) :=
    let _ := algkC
    let _ := modkW
    D_W.liftKaehlerDifferential
  let ω₀ : Ω_π.val.obj (op W) := liftD (eC.symm 1)
  have hgerm_ω₀ : ∀ (x : C.toScheme) (hx : x ∈ W),
      let _instAlgStalk := schemeStalkAlgebra π.toHom x
      let _instAlgD : Algebra Γ(D.toScheme, V) (D.toScheme.presheaf.stalk (π.toHom.base x)) :=
        D.toScheme.presheaf.algebra_section_stalk ⟨π.toHom.base x, show π.toHom.base x ∈ V from hWV hx⟩
      let _instAlgC : Algebra Γ(C.toScheme, W) (C.toScheme.presheaf.stalk x) :=
        C.toScheme.presheaf.algebra_section_stalk ⟨x, hx⟩
      let _instAlgDC : Algebra Γ(D.toScheme, V) (C.toScheme.presheaf.stalk x) :=
        (_instAlgStalk.algebraMap.comp _instAlgD.algebraMap).toAlgebra
      let _locC : IsLocalization.AtPrime (C.toScheme.presheaf.stalk x)
          (hW.primeIdealOf ⟨x, hx⟩).asIdeal :=
        hW.isLocalization_stalk ⟨x, hx⟩
      let _locD : IsLocalization.AtPrime (D.toScheme.presheaf.stalk (π.toHom.base x))
          (hV.primeIdealOf ⟨π.toHom.base x, show π.toHom.base x ∈ V from hWV hx⟩).asIdeal :=
        hV.isLocalization_stalk ⟨π.toHom.base x, show π.toHom.base x ∈ V from hWV hx⟩
      have _t1 : IsScalarTower Γ(D.toScheme, V) (D.toScheme.presheaf.stalk (π.toHom.base x))
          (C.toScheme.presheaf.stalk x) := .of_algebraMap_eq fun _ => rfl
      have _t2 : IsScalarTower Γ(D.toScheme, V) Γ(C.toScheme, W) (C.toScheme.presheaf.stalk x) :=
        .of_algebraMap_eq fun d => by
          change (π.toHom.stalkMap x).hom (D.toScheme.presheaf.germ V _ (hWV hx) d) =
            C.toScheme.presheaf.germ W x hx ((π.toHom.appLE V W hWV).hom d)
          exact (Scheme.Hom.germ_stalkMap_apply π.toHom V x (hWV hx) d).trans
            (by rw [Scheme.Hom.appLE]; exact (TopCat.Presheaf.germ_res_apply C.toScheme.presheaf _ x hx _).symm)
      (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom x)
        ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω_π.val.presheaf W x hx).hom ω₀) =
      localizationKaehlerQuotient
          (hV.primeIdealOf ⟨π.toHom.base x, show π.toHom.base x ∈ V from hWV hx⟩).asIdeal.primeCompl
          (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
          (1 ⊗ₜ[Γ(C.toScheme, W)] ψ 1) := by
    intro x hx _instAlgStalk _instAlgD _instAlgC _instAlgDC _locC _locD _t1 _t2
    let p := hW.primeIdealOf ⟨x, hx⟩
    let q := hV.primeIdealOf ⟨π.toHom.base x, show π.toHom.base x ∈ V from hWV hx⟩
    let _modR_kaehler : Module Γ(C.toScheme, W)
        Ω[C.toScheme.presheaf.stalk x ⁄ D.toScheme.presheaf.stalk (π.toHom.base x)] :=
      Module.compHom _ (C.toScheme.presheaf.germ W x hx).hom
    have _tRC : IsScalarTower Γ(C.toScheme, W) (C.toScheme.presheaf.stalk x)
        Ω[C.toScheme.presheaf.stalk x ⁄ D.toScheme.presheaf.stalk (π.toHom.base x)] :=
      ⟨fun r s ω => by
        change ((C.toScheme.presheaf.germ W x hx).hom r * s) • ω =
          (C.toScheme.presheaf.germ W x hx).hom r • (s • ω)
        rw [mul_smul]⟩
    let germLin : Ω_π.val.obj (op W) →ₗ[Γ(C.toScheme, W)]
        Ω[C.toScheme.presheaf.stalk x ⁄ D.toScheme.presheaf.stalk (π.toHom.base x)] :=
      { toFun := fun s => (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom x)
          ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω_π.val.presheaf W x hx).hom s)
        map_add' := fun s₁ s₂ =>
          (congrArg (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom x)
            (map_add (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω_π.val.presheaf W x hx).hom
              (s₁ : Ω_π.val.presheaf.obj (op W)) (s₂ : Ω_π.val.presheaf.obj (op W)))).trans
            (map_add (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom x) _ _)
        map_smul' := fun r s =>
          (congrArg (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom x)
            (stalkObjSchemeModule_smul C.toScheme x Ω_π W hx r s).symm).trans
            ((moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom x).map_smul
              ((C.toScheme.presheaf.germ W x hx).hom r)
              ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω_π.val.presheaf W x hx).hom s)) }
    let eLoc : (C.toScheme.presheaf.stalk x ⊗[Γ(C.toScheme, W)] Ω[Γ(C.toScheme, W) ⁄ Γ(D.toScheme, V)]) ≃ₗ[C.toScheme.presheaf.stalk x]
        Ω[C.toScheme.presheaf.stalk x ⁄ D.toScheme.presheaf.stalk (π.toHom.base x)] :=
      localizationKaehlerQuotient q.asIdeal.primeCompl p.asIdeal.primeCompl
    let toStalk : Ω[Γ(C.toScheme, W) ⁄ Γ(D.toScheme, V)] →ₗ[Γ(C.toScheme, W)]
        Ω[C.toScheme.presheaf.stalk x ⁄ D.toScheme.presheaf.stalk (π.toHom.base x)] :=
      { toFun := fun v => eLoc ((1 : C.toScheme.presheaf.stalk x) ⊗ₜ[Γ(C.toScheme, W)] v)
        map_add' := fun v₁ v₂ => by rw [TensorProduct.tmul_add, map_add]
        map_smul' := fun r v => by
          calc eLoc ((1 : C.toScheme.presheaf.stalk x) ⊗ₜ[Γ(C.toScheme, W)] (r • v))
              = eLoc ((r • (1 : C.toScheme.presheaf.stalk x)) ⊗ₜ[Γ(C.toScheme, W)] v) :=
                  congrArg eLoc (TensorProduct.smul_tmul r (1 : C.toScheme.presheaf.stalk x) v).symm
            _ = eLoc (((C.toScheme.presheaf.germ W x hx).hom r * (1 : C.toScheme.presheaf.stalk x))
                  ⊗ₜ[Γ(C.toScheme, W)] v) := by
                  rw [Algebra.smul_def]; rfl
            _ = eLoc (((C.toScheme.presheaf.germ W x hx).hom r • (1 : C.toScheme.presheaf.stalk x))
                  ⊗ₜ[Γ(C.toScheme, W)] v) := by
                  rw [smul_eq_mul]
            _ = eLoc ((C.toScheme.presheaf.germ W x hx).hom r •
                  ((1 : C.toScheme.presheaf.stalk x) ⊗ₜ[Γ(C.toScheme, W)] v)) :=
                  congrArg eLoc (TensorProduct.smul_tmul' _ 1 v).symm
            _ = (C.toScheme.presheaf.germ W x hx).hom r •
                  eLoc ((1 : C.toScheme.presheaf.stalk x) ⊗ₜ[Γ(C.toScheme, W)] v) :=
                  eLoc.map_smul _ _
            _ = r • eLoc ((1 : C.toScheme.presheaf.stalk x) ⊗ₜ[Γ(C.toScheme, W)] v) := rfl }
    have hcomp_eq : germLin.comp liftD =
        toStalk.comp (KaehlerDifferential.map k Γ(D.toScheme, V) Γ(C.toScheme, W) Γ(C.toScheme, W)) := by
      refine LinearMap.ext fun ω => ?_
      have hspan : ω ∈ Submodule.span Γ(C.toScheme, W)
          (Set.range (KaehlerDifferential.D k Γ(C.toScheme, W))) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
      · rintro _ ⟨r, rfl⟩
        change germLin (liftD (KaehlerDifferential.D k Γ(C.toScheme, W) r)) =
          toStalk (KaehlerDifferential.map k Γ(D.toScheme, V) Γ(C.toScheme, W) Γ(C.toScheme, W)
            (KaehlerDifferential.D k Γ(C.toScheme, W) r))
        rw [Derivation.liftKaehlerDifferential_comp_D, KaehlerDifferential.map_D]
        change (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom x)
            ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω_π.val.presheaf W x hx).hom (univD.d r)) =
          eLoc (1 ⊗ₜ[Γ(C.toScheme, W)] KaehlerDifferential.D Γ(D.toScheme, V) Γ(C.toScheme, W) r)
        rw [moduleOfDifferentials_stalkLinearEquiv_kaehler_germ π.toHom x W hx r,
          localizationKaehlerQuotient_tmul_D q.asIdeal.primeCompl p.asIdeal.primeCompl r]
        rfl
      · rw [map_zero, map_zero]
      · intro ω₁ ω₂ _ _ h₁ h₂; rw [map_add, map_add, h₁, h₂]
      · intro r ω₁ _ h₁; rw [map_smul, map_smul, h₁]
    exact congrArg (fun f => f (eC.symm 1)) hcomp_eq
  have hmω₀ : m • ω₀ = 0 := by
    refine TopCat.Presheaf.section_ext ⟨Ω_π.val.presheaf, Ω_π.isSheaf⟩ W (m • ω₀) 0 fun x hx => ?_
    rw [map_zero]
    let _instAlgStalk := schemeStalkAlgebra π.toHom x
    let _instAlgD : Algebra Γ(D.toScheme, V) (D.toScheme.presheaf.stalk (π.toHom.base x)) :=
      D.toScheme.presheaf.algebra_section_stalk ⟨π.toHom.base x, hWV hx⟩
    let _instAlgC : Algebra Γ(C.toScheme, W) (C.toScheme.presheaf.stalk x) :=
      C.toScheme.presheaf.algebra_section_stalk ⟨x, hx⟩
    let _instAlgDC : Algebra Γ(D.toScheme, V) (C.toScheme.presheaf.stalk x) :=
      (_instAlgStalk.algebraMap.comp _instAlgD.algebraMap).toAlgebra
    let p := hW.primeIdealOf ⟨x, hx⟩
    let q := hV.primeIdealOf ⟨π.toHom.base x, hWV hx⟩
    let _locC : IsLocalization.AtPrime (C.toScheme.presheaf.stalk x) p.asIdeal :=
      hW.isLocalization_stalk ⟨x, hx⟩
    let _locD : IsLocalization.AtPrime (D.toScheme.presheaf.stalk (π.toHom.base x)) q.asIdeal :=
      hV.isLocalization_stalk ⟨π.toHom.base x, hWV hx⟩
    let _ := stalkObjSchemeModule C.toScheme x Ω_π
    apply (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom x).injective
    have h1 : (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom x)
          ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω_π.val.presheaf W x hx).hom (m • ω₀)) =
        (C.toScheme.presheaf.germ W x hx).hom m •
          (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom x)
            ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω_π.val.presheaf W x hx).hom ω₀) :=
      (congrArg (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom x)
        (stalkObjSchemeModule_smul C.toScheme x Ω_π W hx m ω₀).symm).trans
        ((moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom x).map_smul
          ((C.toScheme.presheaf.germ W x hx).hom m)
          ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω_π.val.presheaf W x hx).hom ω₀))
    have h2 : (C.toScheme.presheaf.germ W x hx).hom m •
          (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom x)
            ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω_π.val.presheaf W x hx).hom ω₀) = 0 := by
      rw [hgerm_ω₀ x hx]
      have hsm : (C.toScheme.presheaf.germ W x hx).hom m • (1 ⊗ₜ[Γ(C.toScheme, W)] ψ 1) =
          (1 : C.toScheme.presheaf.stalk x) ⊗ₜ[Γ(C.toScheme, W)] (m • ψ 1) := by
        calc (C.toScheme.presheaf.germ W x hx).hom m • (1 ⊗ₜ[Γ(C.toScheme, W)] ψ 1)
            = ((C.toScheme.presheaf.germ W x hx).hom m • (1 : C.toScheme.presheaf.stalk x)) ⊗ₜ[Γ(C.toScheme, W)] ψ 1 :=
                rfl
          _ = ((C.toScheme.presheaf.germ W x hx).hom m * (1 : C.toScheme.presheaf.stalk x)) ⊗ₜ[Γ(C.toScheme, W)] ψ 1 := by
                rw [smul_eq_mul]
          _ = (algebraMap Γ(C.toScheme, W) (C.toScheme.presheaf.stalk x) m *
                (1 : C.toScheme.presheaf.stalk x)) ⊗ₜ[Γ(C.toScheme, W)] ψ 1 :=
                rfl
          _ = (m • (1 : C.toScheme.presheaf.stalk x)) ⊗ₜ[Γ(C.toScheme, W)] ψ 1 := by
                rw [← Algebra.smul_def]
          _ = (1 : C.toScheme.presheaf.stalk x) ⊗ₜ[Γ(C.toScheme, W)] (m • ψ 1) :=
                TensorProduct.smul_tmul m 1 (ψ 1)
      have hmψ : m • ψ 1 = 0 := by
        apply eQuot.injective
        rw [eQuot.map_smul, map_zero]
        have h1' : eQuot (ψ 1) = Ideal.Quotient.mk (Ideal.span {m}) 1 := by
          dsimp only [eQuot]
          rw [LinearEquiv.trans_apply,
            (LinearEquiv.symm_apply_eq (ψ.quotKerEquivOfSurjective hψ_surj)).mpr
              (LinearMap.quotKerEquivOfSurjective_apply_mk ψ hψ_surj 1).symm]
          rfl
        rw [h1']
        change Ideal.Quotient.mk (Ideal.span {m}) (m * 1) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right 1 _ (Ideal.subset_span rfl))
      rw [← LinearEquiv.map_smul, hsm, hmψ, TensorProduct.tmul_zero, map_zero]
    exact h1.trans (h2.trans (map_zero _).symm)
  have heQuot1 : eQuot (ψ 1) = Ideal.Quotient.mk (Ideal.span {m}) 1 := by
    dsimp only [eQuot]
    rw [LinearEquiv.trans_apply,
      (LinearEquiv.symm_apply_eq (ψ.quotKerEquivOfSurjective hψ_surj)).mpr
        (LinearMap.quotKerEquivOfSurjective_apply_mk ψ hψ_surj 1).symm]
    rfl
  obtain ⟨q_res, hcomp_res, hS_res⟩ := chart_res_shortExact (algDC := algDC) π hV hW hWV hW_ne rfl
    m hm_ne0 eQuot (ψ 1) heQuot1 ω₀ hmω₀ hgerm_ω₀
  let S_res := ShortComplex.mk (jShriekSmulUnit C.toScheme W m) q_res hcomp_res
  refine ⟨m, (ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).obj
      ((ExtensionByZeroModules.jStar W C.toScheme.ringCatSheaf).obj Ω_π),
    (ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).map q_res, ?_, ?_, ?_,
    hm_ne0, ⟨eQuot⟩, hideal⟩
  · exact ((ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).map_comp _ _).symm.trans
      ((congrArg (ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).map hcomp_res).trans
        ((ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).map_zero _ _))
  · dsimp only [curveCoverCotangentSheaf, Ω_π, h_sh]
  · exact ExtensionByZeroModules.shortExact_map_jShriek W C.toScheme.ringCatSheaf S_res hS_res

/-- Isolating affine standard-smooth chart data around every `z : ramificationSupportFinset π`. -/
theorem chartAtRamification (π : CurveCover k C D) (z : ramificationSupportFinset π) :
    ∃ (V : D.toScheme.Opens) (W : C.toScheme.Opens)
      (_hV : IsAffineOpen V) (_hW : IsAffineOpen W)
      (_hzW : z.1 ∈ W) (_hWV : W ≤ π.toHom ⁻¹ᵁ V)
      (_hW_iso : ∀ z' ∈ ramificationSupportFinset π, z' ∈ W → z' = z.1)
      (_hstdV : RingHom.IsStandardSmoothOfRelativeDimension 1
        ((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appLE ⊤ V le_top).hom)
      (_hstdW : RingHom.IsStandardSmoothOfRelativeDimension 1
        ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ W le_top).hom),
      True := by
  classical
  obtain ⟨V, hV, hzV, -, hstdV⟩ :=
    smoothOfRelDimOne_exists_affine_standard (k := k) D.toRelativeSmoothCurve (π.toHom.base z.1) ⊤ trivial
  let S_other : Set C.toScheme := ↑((ramificationSupportFinset π).erase z.1)
  have hS_eq : S_other = ⋃ w : (ramificationSupportFinset π).erase z.1, ({w.1} : Set C.toScheme) := by
    ext x
    simp [S_other, and_comm]
  have hS_closed : IsClosed S_other := by
    rw [hS_eq]
    refine isClosed_iUnion_of_finite fun w => ?_
    have hw_ne : w.1 ≠ genericPoint C.toScheme :=
      ne_genericPoint_of_mem_ramificationSupportFinset π (Finset.erase_subset _ _ w.2)
    exact isClosed_singleton_of_ne_genericPoint C hw_ne
  let W₀ : C.toScheme.Opens := ⟨S_otherᶜ, hS_closed.isOpen_compl⟩ ⊓ π.toHom ⁻¹ᵁ V
  have hzW₀ : z.1 ∈ W₀ := ⟨fun hmem => Finset.ne_of_mem_erase (Finset.mem_coe.mp hmem) rfl, hzV⟩
  obtain ⟨W, hW, hzW, hW_le, hstdW⟩ :=
    smoothOfRelDimOne_exists_affine_standard (k := k) C.toRelativeSmoothCurve z.1 W₀ hzW₀
  refine ⟨V, W, hV, hW, hzW, hW_le.trans inf_le_right, fun z' hz'S hz'W => ?_, hstdV, hstdW, trivial⟩
  by_contra hne
  exact (hW_le.trans inf_le_left hz'W) (Finset.mem_erase.mpr ⟨hne, hz'S⟩)

/-- Pointwise `LinearEquivOn` product congruence over an index type. -/
def piLinearEquivCongrRight {k : Type u} [Field k] {ι : Type*}
    {M₁ M₂ : ι → Type*} [∀ i, AddCommMonoid (M₁ i)] [∀ i, AddCommMonoid (M₂ i)]
    {m₁ : ∀ i, Module k (M₁ i)} {m₂ : ∀ i, Module k (M₂ i)}
    (e : ∀ i, LinearEquivOn k (m₁ i) (m₂ i)) :
    LinearEquivOn k (piModuleOf m₁) (piModuleOf m₂) :=
  { toFun := fun f i => e i (f i)
    map_add' := fun f g => funext fun i => (e i).map_add (f i) (g i)
    map_smul' := fun c f => funext fun i => (e i).map_smul c (f i)
    invFun := fun f i => (e i).symm (f i)
    left_inv := fun f => funext fun i => (e i).symm_apply_apply (f i)
    right_inv := fun f => funext fun i => (e i).apply_symm_apply (f i) }

/-- The biproduct of chart-localized cotangent sheaves is isomorphic to `Ω_{C/D}`. -/
theorem isIso_biproduct_desc_jShriek (π : CurveCover k C D)
    (W : ramificationSupportFinset π → C.toScheme.Opens)
    (hzW : ∀ z, z.1 ∈ W z)
    (hW_iso : ∀ z (z' : C.toScheme), z' ∈ ramificationSupportFinset π → z' ∈ W z → z' = z.1)
    [_instFB_O : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf)] :
    IsIso (biproduct.desc fun z : ramificationSupportFinset π =>
      (ExtensionByZeroModules.jShriekAdjunction (W z) C.toScheme.ringCatSheaf).counit.app
        (curveCoverCotangentSheaf π)) := by
  classical
  let Ω_π := curveCoverCotangentSheaf π
  let M_comp : ramificationSupportFinset π → SheafOfModules.{u} C.toScheme.ringCatSheaf :=
    fun z => (ExtensionByZeroModules.jShriek (W z) C.toScheme.ringCatSheaf).obj
      ((ExtensionByZeroModules.jStar (W z) C.toScheme.ringCatSheaf).obj Ω_π)
  let Φ : (⨁ M_comp) ⟶ Ω_π :=
    biproduct.desc fun z =>
      (ExtensionByZeroModules.jShriekAdjunction (W z) C.toScheme.ringCatSheaf).counit.app Ω_π
  change IsIso Φ
  refine ExtensionByZeroModules.isIso_of_stalk_isIso C.toScheme.ringCatSheaf Φ fun x => ?_
  let S_x := ExtensionByZeroModules.toAb C.toScheme.ringCatSheaf ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have hS_x_add : S_x.Additive := ⟨fun {M₁ M₂} f g => toAb_stalk_map_add C.toScheme.ringCatSheaf x f g⟩
  have _ := hS_x_add
  let mapAdd {A B : SheafOfModules.{u} C.toScheme.ringCatSheaf} : (A ⟶ B) →+ (S_x.obj A ⟶ S_x.obj B) :=
    { toFun := S_x.map
      map_zero' := S_x.map_zero _ _
      map_add' := fun f g => hS_x_add.map_add }
  have htotal : (∑ z : ramificationSupportFinset π,
      S_x.map (biproduct.π M_comp z) ≫ S_x.map (biproduct.ι M_comp z)) = 𝟙 (S_x.obj (⨁ M_comp)) := by
    calc _ = ∑ z, mapAdd (biproduct.π M_comp z ≫ biproduct.ι M_comp z) := Finset.sum_congr rfl fun z _ => (S_x.map_comp _ _).symm
      _ = mapAdd (∑ z, biproduct.π M_comp z ≫ biproduct.ι M_comp z) := (map_sum mapAdd _ Finset.univ).symm
      _ = 𝟙 (S_x.obj (⨁ M_comp)) := by rw [biproduct.total]; dsimp only [mapAdd]; exact S_x.map_id _
  by_cases hxS : x ∈ ramificationSupportFinset π
  · let z₀ : ramificationSupportFinset π := ⟨x, hxS⟩
    have hzero_other : ∀ z : ramificationSupportFinset π, z ≠ z₀ → IsZero (S_x.obj (M_comp z)) :=
      fun z hne => ExtensionByZeroModules.isZero_stalk_jShriek (W z) C.toScheme.ringCatSheaf _ x
        fun hxW => hne (Subtype.ext (hW_iso z x hxS hxW).symm)
    have hiso_z₀ : IsIso (S_x.map ((ExtensionByZeroModules.jShriekAdjunction (W z₀)
        C.toScheme.ringCatSheaf).counit.app Ω_π)) :=
      isIso_stalk_jShriekCounit (W z₀) C.toScheme.ringCatSheaf Ω_π x (hzW z₀)
    let inv_map := inv (S_x.map ((ExtensionByZeroModules.jShriekAdjunction (W z₀)
      C.toScheme.ringCatSheaf).counit.app Ω_π)) ≫ S_x.map (biproduct.ι M_comp z₀)
    change IsIso (S_x.map Φ)
    refine ⟨⟨inv_map, ?_, by dsimp only [inv_map]; rw [Category.assoc, ← S_x.map_comp, biproduct.ι_desc]; exact IsIso.inv_hom_id _⟩⟩
    let postAdd : (S_x.obj (⨁ M_comp) ⟶ S_x.obj (⨁ M_comp)) →+ (S_x.obj (⨁ M_comp) ⟶ S_x.obj (⨁ M_comp)) :=
      { toFun := fun f => f ≫ S_x.map Φ ≫ inv_map, map_zero' := Limits.zero_comp, map_add' := fun _ _ => by rw [Preadditive.add_comp] }
    calc S_x.map Φ ≫ inv_map = 𝟙 _ ≫ S_x.map Φ ≫ inv_map := (Category.id_comp _).symm
      _ = postAdd (∑ z, S_x.map (biproduct.π M_comp z) ≫ S_x.map (biproduct.ι M_comp z)) := by rw [htotal]; rfl
      _ = ∑ z, S_x.map (biproduct.π M_comp z) ≫ (S_x.map (biproduct.ι M_comp z) ≫ S_x.map Φ ≫ inv_map) := by
            rw [map_sum postAdd]
            exact Finset.sum_congr rfl fun _ _ => by
              dsimp only [postAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
              exact Category.assoc _ _ _
      _ = S_x.map (biproduct.π M_comp z₀) ≫ (S_x.map (biproduct.ι M_comp z₀) ≫ S_x.map Φ ≫ inv_map) :=
            Finset.sum_eq_single z₀ (fun z _ hne => by
              rw [(hzero_other z hne).eq_of_src (S_x.map (biproduct.ι M_comp z)) 0, Limits.zero_comp, Limits.comp_zero])
              (fun h => absurd (Finset.mem_univ z₀) h)
      _ = S_x.map (biproduct.π M_comp z₀) ≫ S_x.map (biproduct.ι M_comp z₀) := by
            congr 1; dsimp only [inv_map]
            rw [← Category.assoc, ← S_x.map_comp, biproduct.ι_desc, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
      _ = 𝟙 (S_x.obj (⨁ M_comp)) := by
            rw [← htotal]
            symm
            exact Finset.sum_eq_single z₀ (fun z _ hne => by
              rw [(hzero_other z hne).eq_of_src (S_x.map (biproduct.ι M_comp z)) 0, Limits.comp_zero])
              (fun h => absurd (Finset.mem_univ z₀) h)
  · have _ : Subsingleton (S_x.obj Ω_π) :=
      moduleOfDifferentials_stalk_subsingleton_of_notMem_ramification π hxS
    have hzero_tgt : IsZero (S_x.obj Ω_π) :=
      AddCommGrpCat.isZero_of_subsingleton (S_x.obj Ω_π)
    have hzero_comp : ∀ z : ramificationSupportFinset π, IsZero (S_x.obj (M_comp z)) := fun z => by
      by_cases hxW : x ∈ W z
      · exact hzero_tgt.of_iso (asIso' (isIso_stalk_jShriekCounit (W z) C.toScheme.ringCatSheaf Ω_π x hxW))
      · exact ExtensionByZeroModules.isZero_stalk_jShriek (W z) C.toScheme.ringCatSheaf _ x hxW
    have hzero_src : IsZero (S_x.obj (⨁ M_comp)) := (Limits.IsZero.iff_id_eq_zero _).mpr (by
      rw [← htotal]; exact Finset.sum_eq_zero fun z _ => by
        rw [(hzero_comp z).eq_of_src (S_x.map (biproduct.ι M_comp z)) 0, Limits.comp_zero])
    exact ⟨⟨0, hzero_src.eq_of_src _ _, hzero_tgt.eq_of_src _ _⟩⟩

def extIsoLinearEquiv (R : Type*) [CommRing R] {𝒞 : Type*} [Category.{u} 𝒞]
    [Abelian 𝒞] [HasExt.{u} 𝒞] [Linear R 𝒞] {X₁ X₂ : 𝒞} (e : X₁ ≅ X₂) (Y : 𝒞) (n : ℕ) :
    Abelian.Ext.{u} X₁ Y n ≃ₗ[R] Abelian.Ext.{u} X₂ Y n :=
  { toFun := fun ξ => (Abelian.Ext.mk₀ e.inv).comp ξ (zero_add n)
    map_add' := fun _ _ => Abelian.Ext.comp_add _ _ _ _
    map_smul' := fun c ξ => Abelian.Ext.comp_smul (Abelian.Ext.mk₀ e.inv) ξ (zero_add n) c
    invFun := fun η => (Abelian.Ext.mk₀ e.hom).comp η (zero_add n)
    left_inv := fun _ => by
      dsimp only
      rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
        Abelian.Ext.mk₀_comp_mk₀, e.hom_inv_id, Abelian.Ext.mk₀_id_comp]
    right_inv := fun _ => by
      dsimp only
      rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
        Abelian.Ext.mk₀_comp_mk₀, e.inv_hom_id, Abelian.Ext.mk₀_id_comp] }

def quotEquivExtOneOfShortExact {k : Type u} [Field k]
    {𝒞 : Type*} [Category.{u} 𝒞] [Abelian 𝒞] [HasExt.{u} 𝒞] [_instLin : Linear k 𝒞]
    {S : ShortComplex 𝒞} (hS : S.ShortExact) (Y : 𝒞)
    (hExt : ∀ ζ : Abelian.Ext.{u} S.X₂ Y 1, ζ = 0)
    {N : Type*} [AddCommGroup N] [mN : Module k N]
    (eHom : LinearEquivOn k (@Linear.homModule k _ 𝒞 _ _ _instLin S.X₁ Y) mN)
    (Q : Submodule k N)
    (hrng : ∀ r : N, (∃ φ : S.X₂ ⟶ Y, eHom (S.f ≫ φ) = r) ↔ r ∈ Q) :
    LinearEquivOn k (inferInstance : Module k (N ⧸ Q))
      (extModuleOfLinear _instLin S.X₃ Y 1) := by
  let e_ext := extOneEquivHomQuotient (R := k) hS Y hExt
  let pre_rng := LinearMap.range (precompLinearMap k S.f Y)
  have hrng_eq : Submodule.map eHom.toLinearMap pre_rng = Q := by
    refine Submodule.ext fun r => ?_
    refine (?_ : (∃ a ∈ pre_rng, eHom a = r) ↔ _).trans (hrng r)
    exact ⟨fun ⟨a, ⟨φ, ha⟩, hr⟩ => ⟨φ, hr ▸ ha ▸ rfl⟩,
      fun ⟨φ, hr⟩ => ⟨precompLinearMap k S.f Y φ, ⟨φ, rfl⟩, hr⟩⟩
  exact (Submodule.Quotient.equiv pre_rng Q eHom hrng_eq).symm.trans e_ext

omit [CharZero k] in
/-- Single-chart `Ext¹` quotient identification for `extOne_cotangent_equiv_pi_chartQuot_aux`. -/
def chartExtOneEquivQuot_aux (C : SmoothCurve k)
    (W : C.toScheme.Opens) (_hW : IsAffineOpen W)
    (m : Γ(C.toScheme, W))
    (X₃ : SheafOfModules.{u} C.toScheme.ringCatSheaf)
    (g : (ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).obj
        (SheafOfModules.unit (ExtensionByZeroModules.resRing W C.toScheme.ringCatSheaf)) ⟶ X₃)
    (hw : (ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).map
        (jShriekSmulUnit C.toScheme W m) ≫ g = 0)
    (hSX : (ShortComplex.mk
        ((ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).map
          (jShriekSmulUnit C.toScheme W m)) g hw).ShortExact)
    [_instLin : Linear k (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    [_instHasExt : HasExt.{u} (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (h_lin : _instLin = schemeSectionLinear.{u} C.str) :
    LinearEquivOn k
      (extModuleOfLinear _instLin X₃ (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (idealQuotientModuleOf (schemeSectionScalarHom C.str (op W)).toAlgebra (Ideal.span {m})) := by
  let SX := ShortComplex.mk ((ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).map
    (jShriekSmulUnit C.toScheme W m)) g hw
  have hExt1_X2 : ∀ ζ : Abelian.Ext.{u} SX.X₂ (SheafOfModules.unit C.toScheme.ringCatSheaf) 1, ζ = 0 :=
    ext_jShriekUnit_eq_zero_of_pos C.toScheme W _hW (SheafOfModules.unit C.toScheme.ringCatSheaf) 1 one_pos
  let _instAlgW : Algebra k Γ(C.toScheme, W) := (schemeSectionScalarHom C.str (op W)).toAlgebra
  let e0 := jShriekUnitHomLinearEquiv C.str W
  let eHom : LinearEquivOn k
      (@Linear.homModule k _ (SheafOfModules.{u} C.toScheme.ringCatSheaf) _ _ _instLin
        SX.X₁ (SheafOfModules.unit C.toScheme.ringCatSheaf)) _instAlgW.toModule :=
    @LinearEquiv.mk k k _ _ (RingHom.id k) (RingHom.id k) _ _
      (SX.X₁ ⟶ SheafOfModules.unit C.toScheme.ringCatSheaf) Γ(C.toScheme, W) _ _
      (@Linear.homModule k _ (SheafOfModules.{u} C.toScheme.ringCatSheaf) _ _ _instLin
        SX.X₁ (SheafOfModules.unit C.toScheme.ringCatSheaf)) _instAlgW.toModule
      (@LinearMap.mk k k _ _ (RingHom.id k)
        (SX.X₁ ⟶ SheafOfModules.unit C.toScheme.ringCatSheaf) Γ(C.toScheme, W) _ _
        (@Linear.homModule k _ (SheafOfModules.{u} C.toScheme.ringCatSheaf) _ _ _instLin
          SX.X₁ (SheafOfModules.unit C.toScheme.ringCatSheaf)) _instAlgW.toModule
        { toFun := fun φ => e0 φ, map_add' := fun f g' => e0.map_add f g' }
        (fun c φ => by
          rw [RingHom.id_apply]
          have hsmul : @HSMul.hSMul k (SX.X₁ ⟶ SheafOfModules.unit C.toScheme.ringCatSheaf) _
              (@instHSMul _ _ (@Linear.homModule k _ (SheafOfModules.{u} C.toScheme.ringCatSheaf)
                _ _ _instLin SX.X₁ (SheafOfModules.unit C.toScheme.ringCatSheaf)).toSMul) c φ =
              @HSMul.hSMul k (SX.X₁ ⟶ SheafOfModules.unit C.toScheme.ringCatSheaf) _
              (@instHSMul _ _ (@Linear.homModule k _ (SheafOfModules.{u} C.toScheme.ringCatSheaf)
                _ _ (schemeSectionLinear.{u} C.str) SX.X₁
                (SheafOfModules.unit C.toScheme.ringCatSheaf)).toSMul) c φ := by rw [h_lin]
          change e0 (@HSMul.hSMul _ _ _ (@instHSMul _ _ (@Linear.homModule k _
            (SheafOfModules.{u} C.toScheme.ringCatSheaf) _ _ _instLin SX.X₁
            (SheafOfModules.unit C.toScheme.ringCatSheaf)).toSMul) c φ) = _
          rw [hsmul]; exact e0.map_smul c φ))
      (fun r => e0.symm r)
      (fun φ => by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; exact e0.toEquiv.left_inv φ)
      (fun r => by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; exact e0.toEquiv.right_inv r)
  have hrange_eq : ∀ r' : Γ(C.toScheme, W),
      (∃ φ : SX.X₂ ⟶ SheafOfModules.unit C.toScheme.ringCatSheaf, eHom (SX.f ≫ φ) = r') ↔
        r' ∈ (Ideal.span {m}).restrictScalars k := by
    intro r'
    change _ ↔ r' ∈ Ideal.span {m}
    rw [Ideal.mem_span_singleton]; constructor
    · rintro ⟨φ, rfl⟩
      change ∃ y, jShriekUnitHomLinearEquiv C.str W
        ((ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).map (jShriekSmulUnit C.toScheme W m) ≫ φ) =
        m * y
      rw [jShriekUnitHomLinearEquiv_precomp_smul]; exact ⟨_, rfl⟩
    · rintro ⟨r, rfl⟩
      refine ⟨(jShriekUnitHomLinearEquiv C.str W).symm r, ?_⟩
      change jShriekUnitHomLinearEquiv C.str W
        ((ExtensionByZeroModules.jShriek W C.toScheme.ringCatSheaf).map (jShriekSmulUnit C.toScheme W m) ≫
          (jShriekUnitHomLinearEquiv C.str W).symm r) = m * r
      rw [jShriekUnitHomLinearEquiv_precomp_smul, LinearEquiv.apply_symm_apply]
  let eQuot_loc := quotEquivExtOneOfShortExact hSX (SheafOfModules.unit C.toScheme.ringCatSheaf)
    hExt1_X2 eHom ((Ideal.span {m}).restrictScalars k) hrange_eq
  exact eQuot_loc.symm.trans
    (@idealQuotientSubmoduleEquiv k Γ(C.toScheme, W) _ _ _instAlgW (Ideal.span {m}))

omit [CharZero k] in
/-- Generic biproduct-chart `Ext¹` splitting helper abstracting `[Abelian 𝒞]` so Lean does not
reduce `SheafOfModules.instAbelian` during `LinearEquiv.trans`. -/
def extEquivPiChartsGeneric {𝒞 : Type*} [Category.{u} 𝒞] [Abelian 𝒞] [HasExt.{u} 𝒞]
    [_instLin : Linear k 𝒞] [HasFiniteBiproducts 𝒞]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (Ω_π Y : 𝒞) (M_comp : ι → 𝒞)
    (e_iso : Ω_π ≅ ⨁ M_comp)
    {Q : ι → Type u} [∀ z, AddCommMonoid (Q z)] {mQ : ∀ z, Module k (Q z)}
    (e_charts : ∀ z, LinearEquivOn k (extModuleOfLinear _instLin (M_comp z) Y 1) (mQ z)) :
    LinearEquivOn k (extModuleOfLinear _instLin Ω_π Y 1) (piModuleOf mQ) :=
  let e1 : LinearEquivOn k (extModuleOfLinear _instLin Ω_π Y 1)
      (piModuleOf fun z => extModuleOfLinear _instLin (M_comp z) Y 1) :=
    (extIsoLinearEquiv k e_iso Y 1).trans (biproductExtLinearEquiv (R := k) M_comp Y 1)
  e1.trans (piLinearEquivCongrRight e_charts)

/-- Single-chart `j_W!`-cotangent `Ext¹` quotient equivalence in pure term mode. -/
def chartJShriekExtOneEquivQuot_aux (π : CurveCover k C D)
    (V : ramificationSupportFinset π → D.toScheme.Opens)
    (W : ramificationSupportFinset π → C.toScheme.Opens)
    (hV : ∀ z, IsAffineOpen (V z)) (hW : ∀ z, IsAffineOpen (W z))
    (hzW : ∀ z, z.1 ∈ W z) (hWV : ∀ z, W z ≤ π.toHom ⁻¹ᵁ V z)
    (hstdV : ∀ z, RingHom.IsStandardSmoothOfRelativeDimension 1
      ((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appLE ⊤ (V z) le_top).hom)
    (hstdW : ∀ z, RingHom.IsStandardSmoothOfRelativeDimension 1
      ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ (W z) le_top).hom)
    [_instLin : Linear k (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    [_instHasExt : HasExt.{u} (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (h_lin : _instLin = schemeSectionLinear.{u} C.str)
    (z : ramificationSupportFinset π) :
    LinearEquivOn k
      (extModuleOfLinear _instLin
        ((ExtensionByZeroModules.jShriek (W z) C.toScheme.ringCatSheaf).obj
          ((ExtensionByZeroModules.jStar (W z) C.toScheme.ringCatSheaf).obj
            (curveCoverCotangentSheaf π)))
        (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (idealQuotientModuleOf (schemeSectionScalarHom C.str (op (W z))).toAlgebra
        (Ideal.span {(chart_shortExact_jShriek π (hV z) (hW z) (hWV z) ⟨⟨z.1, hzW z⟩⟩
          (hstdV z) (hstdW z)).choose})) :=
  let hspec := (chart_shortExact_jShriek π (hV z) (hW z) (hWV z) ⟨⟨z.1, hzW z⟩⟩
    (hstdV z) (hstdW z)).choose_spec
  let X₃ := hspec.choose
  let g := hspec.choose_spec.choose
  let hw := hspec.choose_spec.choose_spec.choose
  let hSX := hspec.choose_spec.choose_spec.choose_spec
  cast
    (congrArg (fun X => LinearEquivOn k
      (extModuleOfLinear _instLin X (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (idealQuotientModuleOf (schemeSectionScalarHom C.str (op (W z))).toAlgebra
        (Ideal.span {(chart_shortExact_jShriek π (hV z) (hW z) (hWV z) ⟨⟨z.1, hzW z⟩⟩
          (hstdV z) (hstdW z)).choose}))) hSX.1)
    (chartExtOneEquivQuot_aux C (W z) (hW z) _ X₃ g hw hSX.2.1 h_lin)

/-- Helper for `extOne_cotangent_equiv_pi_chartQuot` with explicit `Linear` and `HasFiniteBiproducts`
instances in context. -/
def extOne_cotangent_equiv_pi_chartQuot_aux (π : CurveCover k C D)
    (V : ramificationSupportFinset π → D.toScheme.Opens)
    (W : ramificationSupportFinset π → C.toScheme.Opens)
    (hV : ∀ z, IsAffineOpen (V z)) (hW : ∀ z, IsAffineOpen (W z))
    (hzW : ∀ z, z.1 ∈ W z) (hWV : ∀ z, W z ≤ π.toHom ⁻¹ᵁ V z)
    (hW_iso : ∀ z (z' : C.toScheme), z' ∈ ramificationSupportFinset π → z' ∈ W z → z' = z.1)
    (hstdV : ∀ z, RingHom.IsStandardSmoothOfRelativeDimension 1
      ((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appLE ⊤ (V z) le_top).hom)
    (hstdW : ∀ z, RingHom.IsStandardSmoothOfRelativeDimension 1
      ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ (W z) le_top).hom)
    [_instLin : Linear k (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    [_instFB_O : HasFiniteBiproducts (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    [_instHasExt : HasExt.{u} (SheafOfModules.{u} C.toScheme.ringCatSheaf)]
    (h_lin : _instLin = schemeSectionLinear.{u} C.str) :
    LinearEquivOn k
      (extModuleOfLinear _instLin
        (curveCoverCotangentSheaf π)
        (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (piModuleOf fun z : ramificationSupportFinset π =>
        idealQuotientModuleOf (schemeSectionScalarHom C.str (op (W z))).toAlgebra
          (Ideal.span {(chart_shortExact_jShriek π (hV z) (hW z) (hWV z) ⟨⟨z.1, hzW z⟩⟩
            (hstdV z) (hstdW z)).choose})) :=
  let _ := Classical.decEq (ramificationSupportFinset π)
  extEquivPiChartsGeneric (𝒞 := SheafOfModules.{u} C.toScheme.ringCatSheaf)
    (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf)
    (fun z => (ExtensionByZeroModules.jShriek (W z) C.toScheme.ringCatSheaf).obj
      ((ExtensionByZeroModules.jStar (W z) C.toScheme.ringCatSheaf).obj
        (curveCoverCotangentSheaf π)))
    (asIso' (isIso_biproduct_desc_jShriek π W hzW hW_iso)).symm
    (fun z => chartJShriekExtOneEquivQuot_aux π V W hV hW hzW hWV hstdV hstdW h_lin z)

/-- **Lemma 2.4 (Part A — global `Ext¹` chart splitting)**:
`Ext¹_{𝒪_C}(Ω_{C/D}, 𝒪_C) ≃ₗ[k] Π z : ramificationSupportFinset π, Γ(C, W_z) ⧸ Ideal.span {m_z}`. -/
def extOne_cotangent_equiv_pi_chartQuot (π : CurveCover k C D)
    (V : ramificationSupportFinset π → D.toScheme.Opens)
    (W : ramificationSupportFinset π → C.toScheme.Opens)
    (hV : ∀ z, IsAffineOpen (V z)) (hW : ∀ z, IsAffineOpen (W z))
    (hzW : ∀ z, z.1 ∈ W z) (hWV : ∀ z, W z ≤ π.toHom ⁻¹ᵁ V z)
    (hW_iso : ∀ z (z' : C.toScheme), z' ∈ ramificationSupportFinset π → z' ∈ W z → z' = z.1)
    (hstdV : ∀ z, RingHom.IsStandardSmoothOfRelativeDimension 1
      ((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appLE ⊤ (V z) le_top).hom)
    (hstdW : ∀ z, RingHom.IsStandardSmoothOfRelativeDimension 1
      ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ (W z) le_top).hom) :
    LinearEquivOn k
      (extModuleOfLinear (schemeSectionLinear.{u} C.str)
        (curveCoverCotangentSheaf π)
        (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (piModuleOf fun z : ramificationSupportFinset π =>
        idealQuotientModuleOf (schemeSectionScalarHom C.str (op (W z))).toAlgebra
          (Ideal.span {(chart_shortExact_jShriek π (hV z) (hW z) (hWV z) ⟨⟨z.1, hzW z⟩⟩
            (hstdV z) (hstdW z)).choose})) :=
  @extOne_cotangent_equiv_pi_chartQuot_aux k _ _ C D π V W hV hW hzW hWV hW_iso hstdV hstdW
    (schemeSectionLinear.{u} C.str) Abelian.hasFiniteBiproducts inferInstance rfl

/-- Helper for `chartSectionQuotEquivStalkQuot` with all localization instances in context. -/
def chartSectionQuotEquivStalkQuot_aux (π : CurveCover k C D)
    {z : C.toScheme} (hzS : z ∈ ramificationSupportFinset π)
    {W : C.toScheme.Opens} (hW : IsAffineOpen W) (hzW : z ∈ W)
    (hW_iso : ∀ z' ∈ ramificationSupportFinset π, z' ∈ W → z' = z)
    (m : Γ(C.toScheme, W))
    (hideal : (ramificationIdealOfHom π.toHom).ideal ⟨W, hW⟩ = Ideal.span {m})
    [_instAlgW : Algebra k Γ(C.toScheme, W)]
    [_instAlgStalk : Algebra k (C.toScheme.presheaf.stalk z)]
    [_instAlgWS : Algebra Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z)]
    [_tower : IsScalarTower k Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z)]
    [_locC : IsLocalization.AtPrime (C.toScheme.presheaf.stalk z) (hW.primeIdealOf ⟨z, hzW⟩).asIdeal] :
    (Γ(C.toScheme, W) ⧸ Ideal.span {m}) ≃ₐ[k]
      (C.toScheme.presheaf.stalk z ⧸
        Ideal.span {(algebraMap Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z)) m}) := by
  let p := hW.primeIdealOf ⟨z, hzW⟩
  have hz_ne : z ≠ genericPoint C.toScheme := ne_genericPoint_of_mem_ramificationSupportFinset π hzS
  have hp_max : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp (by
    have hpre : hW.fromSpec ⁻¹' ({z} : Set C.toScheme) = {p} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hqx => hW.fromSpec.isOpenEmbedding.injective
          (hqx.trans (hW.fromSpec_primeIdealOf ⟨z, hzW⟩).symm),
        by rintro rfl; exact hW.fromSpec_primeIdealOf ⟨z, hzW⟩⟩
    exact hpre ▸ (isClosed_singleton_of_ne_genericPoint C hz_ne).preimage hW.fromSpec.continuous)
  refine quotAlgEquivOfUniquePrime p m fun q hq hqm => ?_
  let z' : C.toScheme := hW.fromSpec ⟨q, hq⟩
  have hz'W : z' ∈ W := ((hW.isoSpec.inv).base ⟨q, hq⟩).2
  have hz'S : z' ∈ ramificationSupportFinset π := by
    rw [mem_ramificationSupportFinset_iff,
      Scheme.IdealSheafData.mem_supportSet_iff_of_mem (U := ⟨W, hW⟩) hz'W,
      hideal, Scheme.zeroLocus_span]
    simp only [Scheme.mem_zeroLocus_iff, Set.mem_singleton_iff, forall_eq]
    intro hbasic
    exact ((Set.ext_iff.mp (congrArg SetLike.coe (hW.fromSpec_preimage_basicOpen m)) ⟨q, hq⟩).mp hbasic) hqm
  have hz'_eq : z' = z := hW_iso z' hz'S hz'W
  have hpq : (⟨q, hq⟩ : PrimeSpectrum Γ(C.toScheme, W)) = p :=
    hW.fromSpec.isOpenEmbedding.injective (hz'_eq.trans (hW.fromSpec_primeIdealOf ⟨z, hzW⟩).symm)
  exact congrArg PrimeSpectrum.asIdeal hpq

/-- Localization mod `m_z` isomorphism `Γ(C, W_z) ⧸ Ideal.span {m_z} ≃ₐ[k] 𝒪_{C, z} ⧸ Ideal.span {germ_z m_z}`
for an isolating chart `(V_z, W_z)` around `z : ramificationSupportFinset π`. -/
def chartSectionQuotEquivStalkQuot (π : CurveCover k C D)
    {z : C.toScheme} (hzS : z ∈ ramificationSupportFinset π)
    {W : C.toScheme.Opens} (hW : IsAffineOpen W) (hzW : z ∈ W)
    (hW_iso : ∀ z' ∈ ramificationSupportFinset π, z' ∈ W → z' = z)
    (m : Γ(C.toScheme, W))
    (hideal : (ramificationIdealOfHom π.toHom).ideal ⟨W, hW⟩ = Ideal.span {m}) :
    AlgEquivOn k
      (idealQuotientAlgebraOf (schemeSectionScalarHom C.str (op W)).toAlgebra (Ideal.span {m}))
      (idealQuotientAlgebraOf (smoothCurveStalkAlgebra C z)
        (Ideal.span {(C.toScheme.presheaf.germ W z hzW).hom m})) := by
  let _instAlgW : Algebra k Γ(C.toScheme, W) := (schemeSectionScalarHom C.str (op W)).toAlgebra
  let _instAlgStalk : Algebra k (C.toScheme.presheaf.stalk z) := smoothCurveStalkAlgebra C z
  let _instAlgWS : Algebra Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z) :=
    C.toScheme.presheaf.algebra_section_stalk ⟨z, hzW⟩
  have _tower : IsScalarTower k Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z) :=
    .of_algebraMap_eq fun c => by
      change ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ ⊤ le_top ≫
          C.toScheme.presheaf.Γgerm z).hom c =
        (C.toScheme.presheaf.germ W z hzW).hom ((schemeSectionScalarHom C.str (op W)) c)
      rw [schemeSectionScalarHom_eq_appLE C.str W]
      exact smoothCurve_appLE_top_germ C hzW c
  let _locC : IsLocalization.AtPrime (C.toScheme.presheaf.stalk z) (hW.primeIdealOf ⟨z, hzW⟩).asIdeal :=
    hW.isLocalization_stalk ⟨z, hzW⟩
  exact @chartSectionQuotEquivStalkQuot_aux k _ _ C D π z hzS W hW hzW hW_iso m hideal
    _instAlgW _instAlgStalk _instAlgWS _tower _locC

/-- Helper for `stalkQuotEquivStalkExtOne` with all stalk/section instances in context. -/
def stalkQuotEquivStalkExtOne_aux (π : CurveCover k C D)
    {z : C.toScheme} {V : D.toScheme.Opens} (hV : IsAffineOpen V)
    {W : C.toScheme.Opens} (hW : IsAffineOpen W) (hzW : z ∈ W) (hWV : W ≤ π.toHom ⁻¹ᵁ V)
    (m : Γ(C.toScheme, W)) (hm_ne0 : m ≠ 0)
    [_instAlgStalk : Algebra k (C.toScheme.presheaf.stalk z)]
    [_instAlg_f : Algebra (D.toScheme.presheaf.stalk (π.toHom.base z)) (C.toScheme.presheaf.stalk z)]
    [_instAlgW : Algebra Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z)]
    [_instAlgV : Algebra Γ(D.toScheme, V) (D.toScheme.presheaf.stalk (π.toHom.base z))]
    [_instAlgVC : Algebra Γ(D.toScheme, V) (C.toScheme.presheaf.stalk z)]
    [_instAlgVW : Algebra Γ(D.toScheme, V) Γ(C.toScheme, W)]
    [_t1 : IsScalarTower Γ(D.toScheme, V) (D.toScheme.presheaf.stalk (π.toHom.base z))
      (C.toScheme.presheaf.stalk z)]
    [_t2 : IsScalarTower Γ(D.toScheme, V) Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z)]
    [_hdomW : IsDomain Γ(C.toScheme, W)]
    [_locC : IsLocalization.AtPrime (C.toScheme.presheaf.stalk z) (hW.primeIdealOf ⟨z, hzW⟩).asIdeal]
    [_locD : IsLocalization.AtPrime (D.toScheme.presheaf.stalk (π.toHom.base z))
      (hV.primeIdealOf ⟨π.toHom.base z, hWV hzW⟩).asIdeal]
    (eQuot : Ω[Γ(C.toScheme, W) ⁄ Γ(D.toScheme, V)] ≃ₗ[Γ(C.toScheme, W)]
      (Γ(C.toScheme, W) ⧸ Ideal.span {m})) :
    LinearEquivOn k
      (idealQuotientModuleOf _instAlgStalk
        (Ideal.span {algebraMap Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z) m}))
      (moduleCatExtModuleOfAlgebra _instAlgStalk
        (ModuleCat.of (C.toScheme.presheaf.stalk z)
          Ω[C.toScheme.presheaf.stalk z ⁄ D.toScheme.presheaf.stalk (π.toHom.base z)])
        (ModuleCat.of (C.toScheme.presheaf.stalk z) (C.toScheme.presheaf.stalk z)) 1) := by
  let R_z := C.toScheme.presheaf.stalk z
  let B_y := D.toScheme.presheaf.stalk (π.toHom.base z)
  let p := hW.primeIdealOf ⟨z, hzW⟩
  let q := hV.primeIdealOf ⟨π.toHom.base z, hWV hzW⟩
  have hdomR : IsDomain R_z := IsLocalization.isDomain_of_atPrime R_z p.asIdeal
  let m_z : R_z := algebraMap Γ(C.toScheme, W) R_z m
  have hm_z_ne0 : m_z ≠ 0 := fun h0 =>
    hm_ne0 (isLocalization_atPrime_injective p.asIdeal (h0.trans (map_zero _).symm))
  let eStalkQuot : (R_z ⧸ Ideal.span {m_z}) ≃ₗ[R_z] Ω[R_z ⁄ B_y] :=
    ((Submodule.quotEquivOfEq _ _ (by rw [Ideal.map_span, Set.image_singleton])).symm.trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R_z (Ideal.span {m})).toLinearEquiv).trans
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R_z _) eQuot.symm).trans
        (localizationKaehlerQuotient q.asIdeal.primeCompl p.asIdeal.primeCompl))
  let S_loc : ShortComplex (ModuleCat.{u} R_z) :=
    ShortComplex.mk
      (ModuleCat.ofHom (LinearMap.lsmul R_z R_z m_z))
      (ModuleCat.ofHom (eStalkQuot.toLinearMap.comp (Ideal.span {m_z}).mkQ))
      (by
        refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
        have hm0 : Ideal.Quotient.mk (Ideal.span {m_z}) (m_z * a) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mul_mem_right a (Ideal.span {m_z}) (Ideal.subset_span rfl))
        change eStalkQuot (Ideal.Quotient.mk (Ideal.span {m_z}) (m_z • a)) = 0
        rw [smul_eq_mul, hm0, map_zero])
  have hS_loc : S_loc.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      intro y hy
      have hy0 : Ideal.Quotient.mk (Ideal.span {m_z}) y = 0 :=
        eStalkQuot.injective (hy.trans (map_zero _).symm)
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy0
      exact hy0.imp fun c hc => hc.symm
    · rw [ModuleCat.mono_iff_injective]
      intro a b hab
      exact mul_left_cancel₀ hm_z_ne0 hab
    · rw [ModuleCat.epi_iff_surjective]
      intro ω
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eStalkQuot.symm ω)
      refine ⟨r, ?_⟩
      change eStalkQuot (Ideal.Quotient.mk (Ideal.span {m_z}) r) = ω
      rw [hr, eStalkQuot.apply_symm_apply]
  have hExt_proj : ∀ ζ : Abelian.Ext.{u} (ModuleCat.of R_z R_z) (ModuleCat.of R_z R_z) 1, ζ = 0 :=
    fun _ => Abelian.Ext.eq_zero_of_projective _
  let e_ext := extOneEquivHomQuotient (R := k) hS_loc (ModuleCat.of R_z R_z) hExt_proj
  let eHomFun : @LinearMap k k _ _ (RingHom.id k)
      (S_loc.X₁ ⟶ ModuleCat.of R_z R_z) R_z _ _
      (@Linear.homModule k _ (ModuleCat.{u} R_z) _ _ inferInstance S_loc.X₁ (ModuleCat.of R_z R_z))
      inferInstance :=
    @LinearMap.mk k k _ _ (RingHom.id k)
      (S_loc.X₁ ⟶ ModuleCat.of R_z R_z) R_z _ _
      (@Linear.homModule k _ (ModuleCat.{u} R_z) _ _ inferInstance S_loc.X₁ (ModuleCat.of R_z R_z))
      inferInstance
      { toFun := fun φ => φ.hom 1
        map_add' := fun _ _ => rfl }
      (fun c φ => by
        rw [RingHom.id_apply]
        change (algebraMap k R_z c) • (φ.hom 1) = c • (φ.hom 1)
        rw [smul_eq_mul, ← Algebra.smul_def])
  let eHom : LinearEquivOn k
      (@Linear.homModule k _ (ModuleCat.{u} R_z) _ _ inferInstance
        S_loc.X₁ (ModuleCat.of R_z R_z)) inferInstance :=
    @LinearEquiv.mk k k _ _ (RingHom.id k) (RingHom.id k) _ _
      (S_loc.X₁ ⟶ ModuleCat.of R_z R_z) R_z _ _
      (@Linear.homModule k _ (ModuleCat.{u} R_z) _ _ inferInstance
        S_loc.X₁ (ModuleCat.of R_z R_z)) inferInstance
      eHomFun
      (fun r => ModuleCat.ofHom (LinearMap.lsmul R_z R_z r))
      (fun φ => by
        refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
        change (φ.hom 1) * r = φ.hom r
        rw [mul_comm, ← smul_eq_mul, ← φ.hom.map_smul, smul_eq_mul, mul_one])
      (fun r => mul_one r)
  have hrng_eq : ∀ r : R_z,
      (∃ φ : S_loc.X₂ ⟶ ModuleCat.of R_z R_z, eHom (S_loc.f ≫ φ) = r) ↔
        r ∈ (Ideal.span {m_z}).restrictScalars k := by
    intro r
    change _ ↔ r ∈ Ideal.span {m_z}
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨φ, rfl⟩
      refine ⟨φ 1, ?_⟩
      change φ.hom (m_z • 1) = m_z * φ.hom 1
      rw [φ.hom.map_smul, smul_eq_mul]
    · rintro ⟨c, rfl⟩
      refine ⟨ModuleCat.ofHom (LinearMap.lsmul R_z R_z c), ?_⟩
      change c * (m_z • 1) = m_z * c
      rw [smul_eq_mul, mul_one, mul_comm]
  let e_sub := quotEquivExtOneOfShortExact hS_loc (ModuleCat.of R_z R_z) hExt_proj
    eHom ((Ideal.span {m_z}).restrictScalars k) hrng_eq
  exact (idealQuotientSubmoduleEquiv (Ideal.span {m_z})).symm.trans e_sub

/-- Stalk `Ext¹` identification:
`𝒪_{C, z} ⧸ Ideal.span {germ_z m_z} ≃ₗ[k] Ext¹_{𝒪_{C,z}}(Ω_{𝒪_{C,z} / 𝒪_{D, π(z)}}, 𝒪_{C,z})`. -/
def stalkQuotEquivStalkExtOne (π : CurveCover k C D)
    {z : C.toScheme} (_hzS : z ∈ ramificationSupportFinset π)
    {V : D.toScheme.Opens} (hV : IsAffineOpen V)
    {W : C.toScheme.Opens} (hW : IsAffineOpen W) (hzW : z ∈ W) (hWV : W ≤ π.toHom ⁻¹ᵁ V)
    (m : Γ(C.toScheme, W)) (hm_ne0 : m ≠ 0)
    (eQuot : ChartCotangentQuotWith (Stacks.Smooth.algebraAppLE π.toHom hWV) m) :
    LinearEquivOn k
      (idealQuotientModuleOf (smoothCurveStalkAlgebra C z)
        (Ideal.span {(C.toScheme.presheaf.germ W z hzW).hom m}))
      (moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra C z)
        (ModuleCat.of (C.toScheme.presheaf.stalk z)
          (@KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom.base z))
            (C.toScheme.presheaf.stalk z) _ _ (schemeStalkAlgebra π.toHom z)))
        (ModuleCat.of (C.toScheme.presheaf.stalk z) (C.toScheme.presheaf.stalk z)) 1) := by
  let _instAlgStalk : Algebra k (C.toScheme.presheaf.stalk z) := smoothCurveStalkAlgebra C z
  let _instAlg_f : Algebra (D.toScheme.presheaf.stalk (π.toHom.base z)) (C.toScheme.presheaf.stalk z) :=
    schemeStalkAlgebra π.toHom z
  let R_z := C.toScheme.presheaf.stalk z
  let B_y := D.toScheme.presheaf.stalk (π.toHom.base z)
  let _instAlgW : Algebra Γ(C.toScheme, W) R_z := C.toScheme.presheaf.algebra_section_stalk ⟨z, hzW⟩
  let _instAlgV : Algebra Γ(D.toScheme, V) B_y :=
    D.toScheme.presheaf.algebra_section_stalk ⟨π.toHom.base z, hWV hzW⟩
  let _instAlgVC : Algebra Γ(D.toScheme, V) R_z :=
    (_instAlg_f.algebraMap.comp _instAlgV.algebraMap).toAlgebra
  let _instAlgVW : Algebra Γ(D.toScheme, V) Γ(C.toScheme, W) := Stacks.Smooth.algebraAppLE π.toHom hWV
  have _t1 : IsScalarTower Γ(D.toScheme, V) B_y R_z := .of_algebraMap_eq fun _ => rfl
  have _t2 : IsScalarTower Γ(D.toScheme, V) Γ(C.toScheme, W) R_z :=
    .of_algebraMap_eq fun d => by
      change (π.toHom.stalkMap z).hom (D.toScheme.presheaf.germ V _ (hWV hzW) d) =
        C.toScheme.presheaf.germ W z hzW ((π.toHom.appLE V W hWV).hom d)
      exact (Scheme.Hom.germ_stalkMap_apply π.toHom V z (hWV hzW) d).trans (by
        dsimp only [Scheme.Hom.appLE]
        exact (TopCat.Presheaf.germ_res_apply C.toScheme.presheaf _ z hzW _).symm)
  have hdomW : IsDomain Γ(C.toScheme, W) := smoothCurve_section_isDomain C W hW ⟨z, hzW⟩
  let _locC : IsLocalization.AtPrime R_z (hW.primeIdealOf ⟨z, hzW⟩).asIdeal :=
    hW.isLocalization_stalk ⟨z, hzW⟩
  let _locD : IsLocalization.AtPrime B_y (hV.primeIdealOf ⟨π.toHom.base z, hWV hzW⟩).asIdeal :=
    hV.isLocalization_stalk ⟨π.toHom.base z, hWV hzW⟩
  exact @stalkQuotEquivStalkExtOne_aux k _ C D π z V hV W hW hzW hWV m hm_ne0
    _instAlgStalk _instAlg_f _instAlgW _instAlgV _instAlgVC _instAlgVW
    _t1 _t2 hdomW _locC _locD eQuot

end Lemma24

section Lemma25

/-- Over a smooth curve cover, the stalk map `𝒪_{D, π(z)} ⟶ 𝒪_{C, z}` is injective. -/
theorem stalkMap_injective_of_curveCover {k : Type u} [Field k] {C D : SmoothCurve k}
    (π : CurveCover k C D) (z : C.toScheme) :
    Function.Injective (π.toHom.stalkMap z).hom := by
  let _instAlg : Algebra (D.toScheme.presheaf.stalk (π.toHom.base z))
      (C.toScheme.presheaf.stalk z) := schemeStalkAlgebra π.toHom z
  have _flat : Module.Flat (D.toScheme.presheaf.stalk (π.toHom.base z))
      (C.toScheme.presheaf.stalk z) := Flat.stalkMap π.toHom z
  have _loc : IsLocalHom (algebraMap (D.toScheme.presheaf.stalk (π.toHom.base z))
      (C.toScheme.presheaf.stalk z)) := π.toHom.toLRSHom.prop z
  have _ff : Module.FaithfullyFlat (D.toScheme.presheaf.stalk (π.toHom.base z))
      (C.toScheme.presheaf.stalk z) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective _ _

/-- `k`-module structure on `IsLocalRing.ResidueField R` induced by `Algebra k R`. -/
@[instance_reducible]
def residueFieldModuleOf {k R : Type*} [Field k] [CommRing R] [IsLocalRing R]
    (_instAlg : Algebra k R) : Module k (IsLocalRing.ResidueField R) :=
  inferInstance

/-- Helper for `moduleFiniteOn_equiv` with typeclass `[Module k]` binders. -/
theorem moduleFiniteOn_equiv_inst {k M₁ M₂ : Type*} [Field k]
    [AddCommMonoid M₁] [AddCommMonoid M₂] [Module k M₁] [Module k M₂]
    (e : M₁ ≃ₗ[k] M₂) (h : Module.Finite k M₁) : Module.Finite k M₂ :=
  Module.Finite.equiv e

/-- Transfer `Module.Finite` along an explicit `LinearEquivOn`. -/
theorem moduleFiniteOn_equiv {k M₁ M₂ : Type*} [Field k]
    [AddCommMonoid M₁] [AddCommMonoid M₂] {m₁ : Module k M₁} {m₂ : Module k M₂}
    (e : LinearEquivOn k m₁ m₂) (h : @Module.Finite k M₁ _ _ m₁) :
    @Module.Finite k M₂ _ _ m₂ :=
  @moduleFiniteOn_equiv_inst k M₁ M₂ _ _ _ m₁ m₂ e h

/-- Any quotient of a finite-type `k`-algebra by a maximal ideal is finite over `k`. -/
theorem finite_quotient_maximal_of_finiteType {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (I : Ideal A) [hI : I.IsMaximal] :
    Module.Finite k (A ⧸ I) :=
  @finite_of_finite_type_of_isJacobsonRing k (A ⧸ I) _ (@Ideal.Quotient.field A _ I hI) _ _ _

/-- Helper for `finite_residueField_of_ne_genericPoint` with explicit algebra/localization binders. -/
theorem finite_residueField_of_ne_genericPoint_aux {k : Type u} [Field k] (C : SmoothCurve k)
    {z : C.toScheme} {W : C.toScheme.Opens} (hW : IsAffineOpen W) (hzW : z ∈ W)
    [_instAlg : Algebra k (C.toScheme.presheaf.stalk z)]
    [_algW : Algebra k Γ(C.toScheme, W)]
    [_algWS : Algebra Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z)]
    [_t1 : IsScalarTower k Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z)]
    [_hftW : Algebra.FiniteType k Γ(C.toScheme, W)]
    [_locC : IsLocalization.AtPrime (C.toScheme.presheaf.stalk z) (hW.primeIdealOf ⟨z, hzW⟩).asIdeal]
    (hp_max : (hW.primeIdealOf ⟨z, hzW⟩).asIdeal.IsMaximal) :
    Module.Finite k (IsLocalRing.ResidueField (C.toScheme.presheaf.stalk z)) := by
  let p := hW.primeIdealOf ⟨z, hzW⟩
  have hfinQ : Module.Finite k (Γ(C.toScheme, W) ⧸ p.asIdeal) :=
    @finite_quotient_maximal_of_finiteType k Γ(C.toScheme, W) _ _ _algW _hftW p.asIdeal hp_max
  let φ0 : Γ(C.toScheme, W) →ₐ[k] IsLocalRing.ResidueField (C.toScheme.presheaf.stalk z) :=
    (IsScalarTower.toAlgHom k (C.toScheme.presheaf.stalk z)
      (IsLocalRing.ResidueField (C.toScheme.presheaf.stalk z))).comp
      (IsScalarTower.toAlgHom k Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z))
  have hker : p.asIdeal ≤ RingHom.ker φ0.toRingHom := fun a ha => by
    rw [RingHom.mem_ker]
    change IsLocalRing.residue _ (algebraMap Γ(C.toScheme, W) _ a) = 0
    exact (IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ p.asIdeal a).mpr ha)
  let φ : (Γ(C.toScheme, W) ⧸ p.asIdeal) →ₐ[k]
      IsLocalRing.ResidueField (C.toScheme.presheaf.stalk z) :=
    Ideal.Quotient.liftₐ p.asIdeal φ0 hker
  have hφ_inj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun x hx => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change IsLocalRing.residue (C.toScheme.presheaf.stalk z)
        (algebraMap Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z) r) = 0 at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ p.asIdeal r).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp hx))
  have hbij : Function.Bijective φ := by
    refine ⟨hφ_inj, fun y => ?_⟩
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨r, t, rfl⟩ := IsLocalization.exists_mk'_eq p.asIdeal.primeCompl s
    have ht0 : φ (Ideal.Quotient.mk p.asIdeal t.1) ≠ 0 := by
      intro h0
      have hmem : t.1 ∈ p.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact hφ_inj (h0.trans (map_zero _).symm)
      exact t.2 hmem
    have ht0' : Ideal.Quotient.mk p.asIdeal t.1 ≠ 0 := fun h => ht0 (by rw [h, map_zero])
    obtain ⟨t_inv, ht_inv⟩ := Ideal.Quotient.exists_inv (hI := hp_max) ht0'
    refine ⟨Ideal.Quotient.mk p.asIdeal r * t_inv, ?_⟩
    apply mul_left_cancel₀ ht0
    rw [← map_mul, show Ideal.Quotient.mk p.asIdeal t.1 * (Ideal.Quotient.mk p.asIdeal r * t_inv) =
        Ideal.Quotient.mk p.asIdeal r * (Ideal.Quotient.mk p.asIdeal t.1 * t_inv) by ring,
      ht_inv, mul_one]
    change IsLocalRing.residue _ (algebraMap Γ(C.toScheme, W) _ r) =
      IsLocalRing.residue _ (algebraMap Γ(C.toScheme, W) _ t.1) *
        IsLocalRing.residue _ (IsLocalization.mk' _ r t)
    rw [← map_mul, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm t.1 r,
      IsLocalization.mk'_mul_cancel_right]
  exact moduleFiniteOn_equiv (AlgEquiv.ofBijective φ hbij).toLinearEquiv hfinQ

/-- For a closed point `z ≠ genericPoint C` of a `SmoothCurve k`, the residue field
`IsLocalRing.ResidueField (C.toScheme.presheaf.stalk z)` is finite-dimensional over `k`. -/
theorem finite_residueField_of_ne_genericPoint {k : Type u} [Field k] (C : SmoothCurve k)
    {z : C.toScheme} (hz : z ≠ genericPoint C.toScheme) :
    @Module.Finite k (IsLocalRing.ResidueField (C.toScheme.presheaf.stalk z)) _ _
      (residueFieldModuleOf (smoothCurveStalkAlgebra C z)) := by
  let _instAlg : Algebra k (C.toScheme.presheaf.stalk z) := smoothCurveStalkAlgebra C z
  obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := z) trivial
  let p := hW.primeIdealOf ⟨z, hzW⟩
  have hp_max : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp (by
    have hpre : hW.fromSpec ⁻¹' ({z} : Set C.toScheme) = {p} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hqx => hW.fromSpec.isOpenEmbedding.injective
          (hqx.trans (hW.fromSpec_primeIdealOf ⟨z, hzW⟩).symm),
        by rintro rfl; exact hW.fromSpec_primeIdealOf ⟨z, hzW⟩⟩
    exact hpre ▸ (isClosed_singleton_of_ne_genericPoint C hz).preimage hW.fromSpec.continuous)
  let _algW : Algebra k Γ(C.toScheme, W) := (schemeSectionScalarHom C.str (op W)).toAlgebra
  let _algWS : Algebra Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z) :=
    C.toScheme.presheaf.algebra_section_stalk ⟨z, hzW⟩
  have _t1 : IsScalarTower k Γ(C.toScheme, W) (C.toScheme.presheaf.stalk z) :=
    .of_algebraMap_eq fun c => by
      change ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ ⊤ le_top ≫
          C.toScheme.presheaf.Γgerm z).hom c =
        (C.toScheme.presheaf.germ W z hzW).hom ((schemeSectionScalarHom C.str (op W)) c)
      rw [schemeSectionScalarHom_eq_appLE C.str W]
      exact smoothCurve_appLE_top_germ C hzW c
  have hftW : @Algebra.FiniteType k Γ(C.toScheme, W) _ _ _algW := by
    rw [← @RingHom.finiteType_algebraMap _ _ _ _ _algW]
    have h_algMap : _algW.algebraMap =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ W le_top).hom :=
      schemeSectionScalarHom_eq_appLE C.str W
    rw [h_algMap]
    exact (C.str.finiteType_appLE (isAffineOpen_top _) hW le_top).comp
      (RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  let _locC : IsLocalization.AtPrime (C.toScheme.presheaf.stalk z) p.asIdeal :=
    hW.isLocalization_stalk ⟨z, hzW⟩
  exact @finite_residueField_of_ne_genericPoint_aux k _ C z W hW hzW _instAlg _algW _algWS _t1 hftW _locC hp_max

/-- In any DVR `R` over `k` with `Module.Finite k (ResidueField R)`, every quotient `R ⧸ (ϖ^n)`
is finite-dimensional over `k`. -/
theorem finite_dvr_quot_pow {k R : Type u} [Field k] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra k R]
    (hfin : Module.Finite k (IsLocalRing.ResidueField R)) (ϖ : R) (hϖ : Irreducible ϖ) (n : ℕ) :
    Module.Finite k (R ⧸ Ideal.span {ϖ ^ n}) := by
  induction n with
  | zero =>
    have htop : Ideal.span {ϖ ^ 0} = ⊤ := by rw [pow_zero, Ideal.span_singleton_one]
    have _sub : Subsingleton (R ⧸ Ideal.span {ϖ ^ 0}) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact Module.finite_def.mpr ⟨∅, Submodule.eq_top_iff'.mpr fun x => by
      rw [_sub.elim x 0]
      exact Submodule.zero_mem _⟩
  | succ m ih =>
    let Q := R ⧸ Ideal.span {ϖ ^ (m + 1)}
    let hle : Ideal.span {ϖ ^ (m + 1)} ≤ IsLocalRing.maximalIdeal R := by
      rw [hϖ.maximalIdeal_eq]; exact Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self ϖ (Nat.succ_ne_zero m))
    let q : Q →ₐ[k] IsLocalRing.ResidueField R :=
      Ideal.Quotient.liftₐ (Ideal.span {ϖ ^ (m + 1)})
        { toRingHom := IsLocalRing.residue R
          commutes' := fun c => by rw [IsScalarTower.algebraMap_apply k R (IsLocalRing.ResidueField R), IsLocalRing.ResidueField.algebraMap_eq]; rfl }
        (fun a ha => (IsLocalRing.residue_eq_zero_iff a).mpr (hle ha))
    let K : Submodule k Q := LinearMap.ker q.toLinearMap
    let e_quot : (Q ⧸ K) ≃ₗ[k] IsLocalRing.ResidueField R :=
      q.toLinearMap.quotKerEquivOfSurjective fun y => by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y; exact ⟨Ideal.Quotient.mk _ r, rfl⟩
    have _fin_quot : Module.Finite k (Q ⧸ K) := moduleFiniteOn_equiv e_quot.symm hfin
    let f_base : R →ₗ[k] K :=
      { toFun := fun r => ⟨Ideal.Quotient.mk (Ideal.span {ϖ ^ (m + 1)}) (ϖ * r), by
          change IsLocalRing.residue R (ϖ * r) = 0; rw [IsLocalRing.residue_eq_zero_iff, hϖ.maximalIdeal_eq]
          exact Ideal.mul_mem_right r _ (Ideal.subset_span rfl)⟩
        map_add' := fun a b => Subtype.ext (by change Ideal.Quotient.mk _ (ϖ * (a + b)) = Ideal.Quotient.mk _ (ϖ * a) + Ideal.Quotient.mk _ (ϖ * b); rw [mul_add, map_add])
        map_smul' := fun c a => Subtype.ext (by
          change Ideal.Quotient.mk _ (ϖ * (c • a)) = c • Ideal.Quotient.mk _ (ϖ * a); rw [Algebra.smul_def, Algebra.smul_def]
          change Ideal.Quotient.mk _ (ϖ * (algebraMap k R c * a)) = Ideal.Quotient.mk _ (algebraMap k R c) * Ideal.Quotient.mk _ (ϖ * a)
          rw [← map_mul]; congr 1; ring) }
    have hf_ker : (Ideal.span {ϖ ^ m}).restrictScalars k ≤ LinearMap.ker f_base := by
      intro r hr; change r ∈ Ideal.span {ϖ ^ m} at hr; rw [Ideal.mem_span_singleton] at hr
      obtain ⟨s, rfl⟩ := hr; rw [LinearMap.mem_ker]; refine Subtype.ext ?_
      change Ideal.Quotient.mk (Ideal.span {ϖ ^ (m + 1)}) (ϖ * (ϖ ^ m * s)) = 0
      rw [← mul_assoc, ← pow_succ']; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right s _ (Ideal.subset_span rfl))
    let mulϖ : (R ⧸ Ideal.span {ϖ ^ m}) →ₗ[k] K :=
      (Submodule.liftQ ((Ideal.span {ϖ ^ m}).restrictScalars k) f_base hf_ker).comp
        (idealQuotientSubmoduleEquiv (Ideal.span {ϖ ^ m})).symm.toLinearMap
    have hsurj : Function.Surjective mulϖ := by
      rintro ⟨x, hx⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change IsLocalRing.residue R r = 0 at hx
      rw [IsLocalRing.residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hx
      obtain ⟨r', rfl⟩ := hx
      exact ⟨Ideal.Quotient.mk _ r', Subtype.ext rfl⟩
    have _fin_K : Module.Finite k K := Module.Finite.of_surjective mulϖ hsurj
    exact @Module.Finite.of_submodule_quotient k Q _ _ _ K _fin_K _fin_quot

/-- `smoothCurveStalkAlgebra C x` agrees with the `appTop` algebra structure on the stalk at `x`. -/
theorem smoothCurveStalkAlgebra_eq_appTop {k : Type u} [Field k] (C : SmoothCurve k)
    (x : C.toScheme) :
    smoothCurveStalkAlgebra C x =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appTop ≫
        C.toScheme.presheaf.germ ⊤ x trivial).hom.toAlgebra := by
  refine Algebra.algebra_ext _ _ fun c => ?_
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ ⊤ le_top ≫
      C.toScheme.presheaf.Γgerm x).hom c =
    ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appTop ≫
      C.toScheme.presheaf.germ ⊤ x trivial).hom c
  exact congrArg (fun f => ((Scheme.ΓSpecIso (.of k)).inv ≫ f).hom c)
    ((Category.assoc _ _ _).trans
      (congrArg (C.str.app ⊤ ≫ ·)
        (TopCat.Presheaf.germ_res C.toScheme.presheaf
          (homOfLE (le_top : (⊤ : C.toScheme.Opens) ≤ C.str ⁻¹ᵁ ⊤)) x trivial)))

/-- Over a field `Ω`, if `Ω[R ⁄ Ω] ≃ₗ[R] R` for a DVR `R` whose residue field agrees with `Ω`,
then the image of `d(t)` for any uniformizer `t` is a unit in `R`. -/
theorem isUnit_kaehlerEquiv_irreducible {Ω R : Type u} [Field Ω] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra Ω R]
    (hres_bij : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R)))
    (e_K : Ω[R ⁄ Ω] ≃ₗ[R] R) {t : R} (ht : Irreducible t) :
    IsUnit (e_K (KaehlerDifferential.D Ω R t)) := by
  refine IsLocalRing.notMem_maximalIdeal.mp fun hmem => ?_
  have hall : ∀ r : R, e_K (KaehlerDifferential.D Ω R r) ∈ IsLocalRing.maximalIdeal R := by
    intro r
    obtain ⟨c, hc⟩ := hres_bij.2 (IsLocalRing.residue R r)
    have hsub : r - algebraMap Ω R c ∈ IsLocalRing.maximalIdeal R := by
      have hres_eq : IsLocalRing.residue R (algebraMap Ω R c) = IsLocalRing.residue R r :=
        (IsScalarTower.algebraMap_apply Ω R (IsLocalRing.ResidueField R) c).symm.trans hc
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hres_eq, sub_self]
    rw [ht.maximalIdeal_eq, Ideal.mem_span_singleton] at hsub
    obtain ⟨s, hs⟩ := hsub
    have hr : r = algebraMap Ω R c + t * s := eq_add_of_sub_eq' hs
    rw [hr, map_add, Derivation.map_algebraMap, zero_add, Derivation.leibniz,
      map_add, e_K.map_smul, e_K.map_smul, smul_eq_mul, smul_eq_mul]
    exact (IsLocalRing.maximalIdeal R).add_mem
      ((IsLocalRing.maximalIdeal R).mul_mem_right _ (ht.maximalIdeal_eq ▸ Ideal.subset_span rfl))
      ((IsLocalRing.maximalIdeal R).mul_mem_left s hmem)
  have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    have hsp : e_K.symm 1 ∈ Submodule.span R (Set.range (KaehlerDifferential.D Ω R)) := by
      rw [KaehlerDifferential.span_range_derivation]
      exact Submodule.mem_top
    have hall_span : ∀ ω ∈ Submodule.span R (Set.range (KaehlerDifferential.D Ω R)),
        e_K ω ∈ IsLocalRing.maximalIdeal R := fun ω hω => by
      induction hω using Submodule.span_induction with
      | mem _ h => obtain ⟨r, rfl⟩ := h; exact hall r
      | zero => rw [map_zero]; exact (IsLocalRing.maximalIdeal R).zero_mem
      | add _ _ _ _ hx hy => rw [map_add]; exact (IsLocalRing.maximalIdeal R).add_mem hx hy
      | smul a _ _ hx => rw [e_K.map_smul, smul_eq_mul]; exact (IsLocalRing.maximalIdeal R).mul_mem_left a hx
    have hm : e_K (e_K.symm 1) ∈ IsLocalRing.maximalIdeal R := hall_span (e_K.symm 1) hsp
    simpa only [LinearEquiv.apply_symm_apply] using hm
  exact (inferInstance : (IsLocalRing.maximalIdeal R).IsMaximal).ne_top
    ((Ideal.eq_top_iff_one _).mpr h1)

/-- Helper for `smoothCurve_residueFieldBijective_of_stalkAlgebra` with `[Algebra Ω stalk]` in scope. -/
theorem smoothCurve_residueFieldBijective_of_stalkAlgebra_aux {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (C : SmoothCurve Ω) {x : C.toScheme} (hx : x ≠ genericPoint C.toScheme)
    [_instAlg : Algebra Ω (C.toScheme.presheaf.stalk x)]
    (h_eq : _instAlg = ((Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appTop ≫
        C.toScheme.presheaf.germ ⊤ x trivial).hom.toAlgebra) :
    Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField (C.toScheme.presheaf.stalk x))) := by
  have h_hom : @algebraMap Ω (IsLocalRing.ResidueField (C.toScheme.presheaf.stalk x)) _ _
      (@IsLocalRing.ResidueField.algebra (C.toScheme.presheaf.stalk x) _ _ Ω _ _instAlg) =
      (smoothCurveResidueFieldAlgebra C x).algebraMap := by
    refine RingHom.ext fun c => ?_
    change IsLocalRing.residue (C.toScheme.presheaf.stalk x) (_instAlg.algebraMap c) =
      (smoothCurveResidueFieldAlgebra C x).algebraMap c
    rw [h_eq]
    rfl
  change Function.Bijective (@algebraMap Ω (IsLocalRing.ResidueField (C.toScheme.presheaf.stalk x)) _ _
    (@IsLocalRing.ResidueField.algebra (C.toScheme.presheaf.stalk x) _ _ Ω _ _instAlg))
  rw [h_hom]
  exact algebraMap_bijective_residueField_of_isAlgClosed C hx

/-- Over an algebraically closed field `Ω`, the residue-field map induced by
`smoothCurveStalkAlgebra C x` at a closed point `x ≠ genericPoint C` is bijective. -/
theorem smoothCurve_residueFieldBijective_of_stalkAlgebra {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (C : SmoothCurve Ω) {x : C.toScheme} (hx : x ≠ genericPoint C.toScheme) :
    @Function.Bijective Ω (IsLocalRing.ResidueField (C.toScheme.presheaf.stalk x))
      (@algebraMap Ω (IsLocalRing.ResidueField (C.toScheme.presheaf.stalk x)) _ _
        (@IsLocalRing.ResidueField.algebra (C.toScheme.presheaf.stalk x) _ _ Ω _
          (smoothCurveStalkAlgebra C x))) :=
  @smoothCurve_residueFieldBijective_of_stalkAlgebra_aux Ω _ _ C x hx (smoothCurveStalkAlgebra C x)
    (smoothCurveStalkAlgebra_eq_appTop C x)

/-- Helper computing `e' = e` in `lemma_2_5` with DVR/algebra instances in scope. -/
theorem lemma_2_5_local_e_eq {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {C D : SmoothCurve Ω} (π : CurveCover Ω C D)
    {z : C.toScheme} (hy : π.toHom.base z ≠ genericPoint D.toScheme)
    [_instDVR_C : IsDiscreteValuationRing (C.toScheme.presheaf.stalk z)]
    [_instDVR_D : IsDiscreteValuationRing (D.toScheme.presheaf.stalk (π.toHom.base z))]
    [_instAlg_f : Algebra (D.toScheme.presheaf.stalk (π.toHom.base z)) (C.toScheme.presheaf.stalk z)]
    (h_eq_f : _instAlg_f = schemeStalkAlgebra π.toHom z)
    [_instAlgΩ_C : Algebra Ω (C.toScheme.presheaf.stalk z)]
    (h_eq_alg : _instAlgΩ_C = smoothCurveStalkAlgebra C z)
    (hresC_bij : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField (C.toScheme.presheaf.stalk z))))
    {ϖ : C.toScheme.presheaf.stalk z} (hϖ : Irreducible ϖ)
    {u_y : D.toScheme.presheaf.stalk (π.toHom.base z)} (hu : Irreducible u_y)
    {e' : ℕ} {w : (C.toScheme.presheaf.stalk z)ˣ}
    (hute : algebraMap (D.toScheme.presheaf.stalk (π.toHom.base z))
        (C.toScheme.presheaf.stalk z) u_y * (w : C.toScheme.presheaf.stalk z) = ϖ ^ e')
    {e : ℕ}
    (hram : ∀ z_pt : π.fibrePts (canonicalClosedGeomPoint D hy),
      (pullback.fst π.toHom (canonicalClosedGeomPoint D hy).toHom).base z_pt = z →
      π.ramificationIdx (canonicalClosedGeomPoint D hy) z_pt = e) :
    e' = e := by
  let R_C := C.toScheme.presheaf.stalk z
  let R_D := D.toScheme.presheaf.stalk (π.toHom.base z)
  let y_hom : Spec (.of Ω) ⟶ D.toScheme := (canonicalClosedGeomPointHom D hy).1
  let y_gp : GeomPoint D.toScheme := ⟨Ω, y_hom⟩
  obtain ⟨e_gp, he_gp_eq⟩ := (canonicalClosedGeomPointHom D hy).2.1
  have hy_str : y_hom ≫ D.str = 𝟙 (Spec (.of Ω)) := (canonicalClosedGeomPointHom D hy).2.2
  let q_res := D.toScheme.fromSpecResidueField (π.toHom.base z)
  obtain ⟨z_pt, hz_pt_eq, _⟩ := (stalk_fibre_equiv_quot_maximalIdeal_aux π.toHom z).1
  obtain ⟨e_stalk_fib, he_stalk_fib⟩ :=
    (stalk_fibre_equiv_quot_maximalIdeal_aux π.toHom z).2 z_pt hz_pt_eq
  let iso_spec : Spec (D.toScheme.residueField (π.toHom.base z)) ≅ Spec (.of Ω) :=
    Scheme.Spec.mapIso e_gp.op
  have hq_eq : iso_spec.hom ≫ y_hom = q_res ≫ 𝟙 D.toScheme := by
    dsimp only [y_hom]
    rw [Category.comp_id, he_gp_eq, ← Category.assoc]
    exact (congrArg (· ≫ q_res) iso_spec.hom_inv_id).trans (Category.id_comp _)
  have hq_eq' : iso_spec.inv ≫ q_res = y_hom ≫ 𝟙 D.toScheme := by
    dsimp only [y_hom]
    rw [Category.comp_id, he_gp_eq]
    rfl
  let iso_qy : pullback q_res π.toHom ≅ pullback y_hom π.toHom :=
    { hom := pullback.map q_res π.toHom y_hom π.toHom iso_spec.hom (𝟙 _) (𝟙 _) hq_eq.symm (by simp)
      inv := pullback.map y_hom π.toHom q_res π.toHom iso_spec.inv (𝟙 _) (𝟙 _) hq_eq'.symm (by simp)
      hom_inv_id := by
        apply pullback.hom_ext <;> dsimp only [pullback.map]
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, iso_spec.hom_inv_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
            Category.comp_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext <;> dsimp only [pullback.map]
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, iso_spec.inv_hom_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
            Category.comp_id, Category.comp_id, Category.id_comp] }
  let iso_fib : pullback q_res π.toHom ≅ pullback π.toHom y_hom :=
    iso_qy.trans (pullbackSymmetry y_hom π.toHom)
  let a_pt : π.fibrePts y_gp := iso_fib.hom.base z_pt
  have hc : iso_fib.hom ≫ pullback.fst π.toHom y_hom = pullback.snd q_res π.toHom := by
    change (pullback.map q_res π.toHom y_hom π.toHom iso_spec.hom (𝟙 _) (𝟙 _) hq_eq.symm (by simp) ≫
        (pullbackSymmetry y_hom π.toHom).hom) ≫ pullback.fst π.toHom y_hom = pullback.snd q_res π.toHom
    dsimp only [pullback.map]
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd, Category.comp_id]
  have _iso_sm : IsIso (iso_fib.hom.stalkMap z_pt) :=
    ((AlgebraicGeometry.isIso_iff_isIso_stalkMap iso_fib.hom).mp inferInstance).2 z_pt
  have ha_pt_eq : (pullback.fst π.toHom y_gp.toHom).base a_pt = z := by
    change (iso_fib.hom ≫ pullback.fst π.toHom y_hom).base z_pt = z; rw [hc]; exact hz_pt_eq
  let e_fib_stalk : (geomFibre π.toHom y_gp).presheaf.stalk a_pt ≃+* (pullback q_res π.toHom).presheaf.stalk z_pt :=
    (asIso (iso_fib.hom.stalkMap z_pt)).commRingCatIsoToRingEquiv
  have h_map_eq : (IsLocalRing.maximalIdeal R_D).map (π.toHom.stalkMap z).hom = Ideal.span {ϖ ^ e'} := by
    rw [hu.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
    have hute_sm : (π.toHom.stalkMap z).hom u_y * (w : R_C) = ϖ ^ e' := by
      change _instAlg_f.algebraMap u_y * (w : R_C) = ϖ ^ e' at hute; rwa [h_eq_f] at hute
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨w, hute_sm⟩
  let e_ring := e_fib_stalk.trans (e_stalk_fib.trans (Ideal.quotEquivOfEq h_map_eq))
  let _instAlgF : Algebra Ω ((geomFibre π.toHom y_gp).presheaf.stalk a_pt) := geomFibreStalkAlgebra π.toHom y_gp a_pt
  have hcomm_ring : ∀ c : Ω, e_ring ((geomFibreStalkAlgebra π.toHom y_gp a_pt).algebraMap c) =
      Ideal.Quotient.mk (Ideal.span {ϖ ^ e'}) (algebraMap Ω R_C c) := fun c => by
    have hsnd_eq : pullback.snd π.toHom y_hom = pullback.fst π.toHom y_hom ≫ C.str := by
      calc pullback.snd π.toHom y_hom
          = pullback.snd π.toHom y_hom ≫ 𝟙 (Spec (.of Ω)) := (Category.comp_id _).symm
        _ = pullback.snd π.toHom y_hom ≫ (y_hom ≫ D.str) :=
            congrArg (pullback.snd π.toHom y_hom ≫ ·) hy_str.symm
        _ = (pullback.snd π.toHom y_hom ≫ y_hom) ≫ D.str := (Category.assoc _ _ _).symm
        _ = (pullback.fst π.toHom y_hom ≫ π.toHom) ≫ D.str := by rw [pullback.condition]
        _ = pullback.fst π.toHom y_hom ≫ (π.toHom ≫ D.str) := Category.assoc _ _ _
        _ = pullback.fst π.toHom y_hom ≫ C.str := by rw [π.over]
    let r_c : R_C := ((Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appTop ≫ C.toScheme.presheaf.germ ⊤ z (Opens.mem_top z)).hom c
    let a_pt' : (pullback π.toHom y_hom : Scheme) := a_pt
    have hmor_fib : (pullback.snd π.toHom y_hom).appTop ≫
          (pullback π.toHom y_hom).presheaf.germ ⊤ a_pt' (Opens.mem_top a_pt') ≫ iso_fib.hom.stalkMap z_pt =
        C.str.appTop ≫ C.toScheme.presheaf.germ ⊤ z (Opens.mem_top z) ≫
          (C.toScheme.presheaf.stalkCongr (.of_eq hz_pt_eq)).inv ≫
          (pullback.snd q_res π.toHom).stalkMap z_pt := by
      have happ : (pullback.snd π.toHom y_hom).appTop =
          C.str.appTop ≫ (pullback.fst π.toHom y_hom).appTop := by
        rw [show (pullback.snd π.toHom y_hom).appTop =
              (pullback.fst π.toHom y_hom ≫ C.str).appTop from congrArg Scheme.Hom.appTop hsnd_eq,
            Scheme.Hom.comp_appTop]
      have hg_fst : (pullback.fst π.toHom y_hom).appTop ≫
            (pullback π.toHom y_hom).presheaf.germ ⊤ a_pt' (Opens.mem_top a_pt') =
          C.toScheme.presheaf.germ ⊤ ((pullback.fst π.toHom y_hom).base a_pt') (Opens.mem_top _) ≫
            (pullback.fst π.toHom y_hom).stalkMap a_pt' :=
        (Scheme.Hom.germ_stalkMap (pullback.fst π.toHom y_hom) ⊤ a_pt' (Opens.mem_top a_pt')).symm
      have hst : (pullback.fst π.toHom y_hom).stalkMap a_pt' ≫ iso_fib.hom.stalkMap z_pt =
          (C.toScheme.presheaf.stalkCongr (.of_eq (congrArg (·.base z_pt) hc))).hom ≫
            (pullback.snd q_res π.toHom).stalkMap z_pt := by
        have h1 := (Scheme.Hom.stalkMap_comp iso_fib.hom (pullback.fst π.toHom y_hom) z_pt).symm
        exact h1.trans (Scheme.Hom.stalkMap_congr_hom (iso_fib.hom ≫ pullback.fst π.toHom y_hom)
          (pullback.snd q_res π.toHom) hc z_pt)
      have hlhs : C.toScheme.presheaf.germ ⊤ ((pullback.fst π.toHom y_hom).base a_pt') (Opens.mem_top _) ≫
            (C.toScheme.presheaf.stalkCongr (.of_eq (congrArg (·.base z_pt) hc))).hom =
          C.toScheme.presheaf.germ ⊤ ((pullback.snd q_res π.toHom).base z_pt) (Opens.mem_top _) := by
        erw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.germ_stalkSpecializes]
      have hrhs : C.toScheme.presheaf.germ ⊤ z (Opens.mem_top z) ≫
            (C.toScheme.presheaf.stalkCongr (.of_eq hz_pt_eq)).inv =
          C.toScheme.presheaf.germ ⊤ ((pullback.snd q_res π.toHom).base z_pt) (Opens.mem_top _) := by
        erw [TopCat.Presheaf.stalkCongr_inv, TopCat.Presheaf.germ_stalkSpecializes]
      have hmid : (pullback.fst π.toHom y_hom).appTop ≫
            (pullback π.toHom y_hom).presheaf.germ ⊤ a_pt' (Opens.mem_top a_pt') ≫ iso_fib.hom.stalkMap z_pt =
          C.toScheme.presheaf.germ ⊤ z (Opens.mem_top z) ≫
            (C.toScheme.presheaf.stalkCongr (.of_eq hz_pt_eq)).inv ≫
            (pullback.snd q_res π.toHom).stalkMap z_pt := by
        calc (pullback.fst π.toHom y_hom).appTop ≫
              (pullback π.toHom y_hom).presheaf.germ ⊤ a_pt' (Opens.mem_top a_pt') ≫ iso_fib.hom.stalkMap z_pt
            = ((pullback.fst π.toHom y_hom).appTop ≫
                (pullback π.toHom y_hom).presheaf.germ ⊤ a_pt' (Opens.mem_top a_pt')) ≫ iso_fib.hom.stalkMap z_pt := by
                rw [Category.assoc]
          _ = (C.toScheme.presheaf.germ ⊤ ((pullback.fst π.toHom y_hom).base a_pt') (Opens.mem_top _) ≫
                (pullback.fst π.toHom y_hom).stalkMap a_pt') ≫ iso_fib.hom.stalkMap z_pt := by
                rw [hg_fst]
          _ = C.toScheme.presheaf.germ ⊤ ((pullback.fst π.toHom y_hom).base a_pt') (Opens.mem_top _) ≫
                ((pullback.fst π.toHom y_hom).stalkMap a_pt' ≫ iso_fib.hom.stalkMap z_pt) := by
                rw [Category.assoc]
          _ = C.toScheme.presheaf.germ ⊤ ((pullback.fst π.toHom y_hom).base a_pt') (Opens.mem_top _) ≫
                ((C.toScheme.presheaf.stalkCongr (.of_eq (congrArg (·.base z_pt) hc))).hom ≫
                  (pullback.snd q_res π.toHom).stalkMap z_pt) := by
                exact congrArg (_ ≫ ·) hst
          _ = (C.toScheme.presheaf.germ ⊤ ((pullback.fst π.toHom y_hom).base a_pt') (Opens.mem_top _) ≫
                (C.toScheme.presheaf.stalkCongr (.of_eq (congrArg (·.base z_pt) hc))).hom) ≫
                (pullback.snd q_res π.toHom).stalkMap z_pt := by
                exact (Category.assoc _ _ _).symm
          _ = C.toScheme.presheaf.germ ⊤ ((pullback.snd q_res π.toHom).base z_pt) (Opens.mem_top _) ≫
                (pullback.snd q_res π.toHom).stalkMap z_pt := by
                exact congrArg (· ≫ _) hlhs
          _ = (C.toScheme.presheaf.germ ⊤ z (Opens.mem_top z) ≫
                (C.toScheme.presheaf.stalkCongr (.of_eq hz_pt_eq)).inv) ≫
                (pullback.snd q_res π.toHom).stalkMap z_pt := by
                exact congrArg (· ≫ _) hrhs.symm
          _ = C.toScheme.presheaf.germ ⊤ z (Opens.mem_top z) ≫
                (C.toScheme.presheaf.stalkCongr (.of_eq hz_pt_eq)).inv ≫
                (pullback.snd q_res π.toHom).stalkMap z_pt := by
                exact Category.assoc _ _ _
      calc (pullback.snd π.toHom y_hom).appTop ≫
            (pullback π.toHom y_hom).presheaf.germ ⊤ a_pt' (Opens.mem_top a_pt') ≫ iso_fib.hom.stalkMap z_pt
          = (C.str.appTop ≫ (pullback.fst π.toHom y_hom).appTop) ≫
              (pullback π.toHom y_hom).presheaf.germ ⊤ a_pt' (Opens.mem_top a_pt') ≫ iso_fib.hom.stalkMap z_pt := by
              rw [happ]
        _ = C.str.appTop ≫ ((pullback.fst π.toHom y_hom).appTop ≫
              (pullback π.toHom y_hom).presheaf.germ ⊤ a_pt' (Opens.mem_top a_pt') ≫ iso_fib.hom.stalkMap z_pt) := by
              rw [Category.assoc]
        _ = C.str.appTop ≫ C.toScheme.presheaf.germ ⊤ z (Opens.mem_top z) ≫
              (C.toScheme.presheaf.stalkCongr (.of_eq hz_pt_eq)).inv ≫
              (pullback.snd q_res π.toHom).stalkMap z_pt := congrArg (C.str.appTop ≫ ·) hmid
    have halg_fib : e_fib_stalk ((geomFibreStalkAlgebra π.toHom y_gp a_pt).algebraMap c) =
        ((C.toScheme.presheaf.stalkCongr (.of_eq hz_pt_eq)).inv ≫ (pullback.snd q_res π.toHom).stalkMap z_pt).hom r_c := by
      change (iso_fib.hom.stalkMap z_pt).hom (((Scheme.ΓSpecIso (.of Ω)).inv ≫ (pullback.snd π.toHom y_hom).appTop ≫
        (pullback π.toHom y_hom).presheaf.germ ⊤ a_pt (Opens.mem_top a_pt)).hom c) = _
      exact congrArg (fun φ => ((Scheme.ΓSpecIso (.of Ω)).inv ≫ φ).hom c) hmor_fib
    have halg_c : _instAlgΩ_C.algebraMap c = r_c :=
      congrArg (fun (a : Algebra Ω R_C) => a.algebraMap c) (h_eq_alg.trans (smoothCurveStalkAlgebra_eq_appTop C z))
    change (Ideal.quotEquivOfEq h_map_eq) (e_stalk_fib (e_fib_stalk ((geomFibreStalkAlgebra π.toHom y_gp a_pt).algebraMap c))) =
      Ideal.Quotient.mk (Ideal.span {ϖ ^ e'}) (_instAlgΩ_C.algebraMap c)
    rw [halg_fib, he_stalk_fib r_c, Ideal.quotEquivOfEq_mk, halg_c]
  let e_fib_alg : (geomFibre π.toHom y_gp).presheaf.stalk a_pt ≃ₐ[Ω]
      (R_C ⧸ Ideal.span {ϖ ^ e'}) :=
    { toRingEquiv := e_ring, commutes' := hcomm_ring }
  have hfin_fib : π.ramificationIdx y_gp a_pt = e' := by
    change @Module.finrank Ω ((geomFibre π.toHom y_gp).presheaf.stalk a_pt) _ _
      _instAlgF.toModule = e'
    rw [e_fib_alg.toLinearEquiv.finrank_eq,
      (dvrQuotEquivPolynomialQuot ϖ hϖ hresC_bij e').toLinearEquiv.finrank_eq]
    change Module.finrank Ω (AdjoinRoot ((Polynomial.X : Polynomial Ω) ^ e')) = e'
    rw [(AdjoinRoot.powerBasis' (Polynomial.monic_X_pow e')).finrank,
      AdjoinRoot.powerBasis'_dim, Polynomial.natDegree_X_pow]
  exact hfin_fib.symm.trans (hram a_pt ha_pt_eq)

/-- Pure ring-theoretic core of Lemma 2.5: if `algebraMap R_D R_C u_y = w⁻¹ * ϖ ^ e` for
uniformizers `u_y, ϖ`, and `Ω[B_C / B_D] ≃ B_C / (m)` localizes to `Ω[R_C / R_D]`, then
`Ideal.span {algebraMap B_C R_C m} = Ideal.span {ϖ ^ (e - 1)}` and
`R_C / (m_z) ≃ₐ[Ω] Ω[[X]] / (X^{e - 1})`. -/
theorem lemma_2_5_local_span {Ω : Type u} [Field Ω] [CharZero Ω]
    {R_D R_C B_D B_C : Type u} [CommRing R_D] [IsDomain R_D] [IsDiscreteValuationRing R_D]
    [CommRing R_C] [IsDomain R_C] [IsDiscreteValuationRing R_C]
    [CommRing B_D] [CommRing B_C]
    [Algebra Ω R_C] [Algebra Ω R_D] [Algebra R_D R_C] [IsScalarTower Ω R_D R_C]
    [Algebra B_D R_D] [Algebra B_C R_C] [Algebra B_D B_C] [Algebra B_D R_C]
    [IsScalarTower B_D R_D R_C] [IsScalarTower B_D B_C R_C]
    (pD : Submonoid B_D) [IsLocalization pD R_D]
    (pC : Submonoid B_C) [IsLocalization pC R_C]
    (hresC_bij : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R_C)))
    (hresD_bij : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R_D)))
    (e_KC : Ω[R_C ⁄ Ω] ≃ₗ[R_C] R_C) (e_KD : Ω[R_D ⁄ Ω] ≃ₗ[R_D] R_D)
    {ϖ : R_C} (hϖ : Irreducible ϖ) {u_y : R_D} (hu : Irreducible u_y)
    {e : ℕ} (he1 : 1 ≤ e) {w : R_Cˣ} (hute : algebraMap R_D R_C u_y * (w : R_C) = ϖ ^ e)
    (m : B_C) (eQuot : Ω[B_C ⁄ B_D] ≃ₗ[B_C] (B_C ⧸ Ideal.span {m})) :
    Ideal.span {algebraMap B_C R_C m} = Ideal.span {ϖ ^ (e - 1)} ∧
      Nonempty ((R_C ⧸ Ideal.span {algebraMap B_C R_C m}) ≃ₐ[Ω]
        (PowerSeries Ω ⧸ Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ (e - 1)})) := by
  let m_z : R_C := algebraMap B_C R_C m
  let eStalkQuot : (R_C ⧸ Ideal.span {m_z}) ≃ₗ[R_C] Ω[R_C ⁄ R_D] :=
    ((Submodule.quotEquivOfEq _ _ (by rw [Ideal.map_span, Set.image_singleton])).symm.trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R_C (Ideal.span {m})).toLinearEquiv).trans
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R_C _) eQuot.symm).trans
        (localizationKaehlerQuotient pD pC))
  have hu_ϖ : IsUnit (e_KC (KaehlerDifferential.D Ω R_C ϖ)) :=
    isUnit_kaehlerEquiv_irreducible hresC_bij e_KC hϖ
  obtain ⟨u_d, hud⟩ := isUnit_kaehlerEquiv_irreducible hresD_bij e_KD hu
  let α_stalk : R_C →ₗ[R_C] Ω[R_C ⁄ Ω] :=
    (KaehlerDifferential.mapBaseChange Ω R_D R_C).comp
      ((TensorProduct.AlgebraTensorModule.rid R_D R_C R_C).symm.trans
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R_C _) e_KD.symm)).toLinearMap
  have hα_val : α_stalk (algebraMap R_D R_C (u_d : R_D)) =
      KaehlerDifferential.D Ω R_C (algebraMap R_D R_C u_y) := by
    dsimp only [α_stalk]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      show (TensorProduct.AlgebraTensorModule.rid R_D R_C R_C).symm (algebraMap R_D R_C (u_d : R_D)) =
        (algebraMap R_D R_C (u_d : R_D)) ⊗ₜ[R_D] (1 : R_D) from (LinearEquiv.symm_apply_eq _).mpr (by simp),
      TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
      ← mul_one (algebraMap R_D R_C (u_d : R_D)), ← Algebra.smul_def, TensorProduct.smul_tmul,
      ← e_KD.symm.map_smul, smul_eq_mul, mul_one, hud, e_KD.symm_apply_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  let g_stalk : R_C := e_KC (α_stalk 1)
  have hg_ker : (R_C ⧸ Ideal.span {g_stalk}) ≃ₗ[R_C] Ω[R_C ⁄ R_D] := by
    let ψ_stalk : R_C →ₗ[R_C] Ω[R_C ⁄ R_D] := (KaehlerDifferential.map Ω R_D R_C R_C).comp e_KC.symm.toLinearMap
    have hψ_ker : LinearMap.ker ψ_stalk = Ideal.span {g_stalk} := by
      rw [LinearMap.ker_comp, show LinearMap.ker (KaehlerDifferential.map Ω R_D R_C R_C) = LinearMap.range α_stalk by
        refine Submodule.ext fun ω => (KaehlerDifferential.exact_mapBaseChange_map Ω R_D R_C ω).trans ?_
        dsimp only [α_stalk]; rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]; exact Iff.rfl]
      refine Submodule.ext fun r => ?_
      simp only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearMap.mem_range, Ideal.mem_span_singleton]
      exact ⟨fun ⟨a, ha⟩ => ⟨a, by
          calc r = e_KC (e_KC.symm r) := (e_KC.apply_symm_apply r).symm
            _ = e_KC (α_stalk a) := congrArg e_KC ha.symm
            _ = e_KC (a • α_stalk 1) := congrArg e_KC (by rw [← map_smul, smul_eq_mul, mul_one])
            _ = g_stalk * a := by rw [e_KC.map_smul, smul_eq_mul]; exact mul_comm _ _⟩,
        fun ⟨a, ha⟩ => ⟨a, by
          have hαa : α_stalk a = a • α_stalk 1 := by rw [← map_smul, smul_eq_mul, mul_one]
          rw [ha, hαa, mul_comm, ← smul_eq_mul, ← e_KC.map_smul, e_KC.symm_apply_apply]⟩⟩
    exact (Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans
      (ψ_stalk.quotKerEquivOfSurjective ((KaehlerDifferential.map_surjective Ω R_D R_C).comp e_KC.symm.surjective))
  have hute' : algebraMap R_D R_C u_y = (w⁻¹ : R_Cˣ) * ϖ ^ e := by
    calc algebraMap R_D R_C u_y
        = algebraMap R_D R_C u_y * ((w : R_C) * (w⁻¹ : R_Cˣ)) := by rw [Units.mul_inv, mul_one]
      _ = (algebraMap R_D R_C u_y * (w : R_C)) * (w⁻¹ : R_Cˣ) := (mul_assoc _ _ _).symm
      _ = (w⁻¹ : R_Cˣ) * ϖ ^ e := by rw [hute, mul_comm]
  let w' : R_Cˣ := w⁻¹
  have hD_comp : KaehlerDifferential.D Ω R_C (algebraMap R_D R_C u_y) =
      ϖ ^ (e - 1) • (((e : ℕ) : R_C) • (w' : R_C) • KaehlerDifferential.D Ω R_C ϖ +
        ϖ • KaehlerDifferential.D Ω R_C (w' : R_C)) := by
    have h1 : (w' : R_C) • (((e : ℕ) : R_C) • ϖ ^ (e - 1) • KaehlerDifferential.D Ω R_C ϖ) =
        ϖ ^ (e - 1) • (((e : ℕ) : R_C) • (w' : R_C) • KaehlerDifferential.D Ω R_C ϖ) := by
      rw [smul_smul, smul_smul, smul_smul, smul_smul]; congr 1; ring
    have h2 : (ϖ ^ e) • KaehlerDifferential.D Ω R_C (w' : R_C) =
        ϖ ^ (e - 1) • (ϖ • KaehlerDifferential.D Ω R_C (w' : R_C)) := by
      rw [show ϖ ^ e = ϖ ^ (e - 1) * ϖ from by rw [← pow_succ, Nat.sub_add_cancel he1], mul_smul]
    rw [hute', Derivation.leibniz, (KaehlerDifferential.D Ω R_C).leibniz_pow ϖ e,
      ← Nat.cast_smul_eq_nsmul R_C e, h1, h2, ← smul_add]
  have hv_unit : IsUnit (((e : ℕ) : R_C) * (w' : R_C) * e_KC (KaehlerDifferential.D Ω R_C ϖ) +
      ϖ * e_KC (KaehlerDifferential.D Ω R_C (w' : R_C))) := by
    have hu_e : IsUnit ((e : ℕ) : R_C) := by
      rw [← map_natCast (algebraMap Ω R_C)]
      exact (Ne.isUnit (Nat.cast_ne_zero.mpr (by omega))).map _
    have hv0 : IsUnit (((e : ℕ) : R_C) * (w' : R_C) * e_KC (KaehlerDifferential.D Ω R_C ϖ)) :=
      (hu_e.mul w'.isUnit).mul hu_ϖ
    have hm0 : ϖ * e_KC (KaehlerDifferential.D Ω R_C (w' : R_C)) ∈ IsLocalRing.maximalIdeal R_C :=
      (IsLocalRing.maximalIdeal R_C).mul_mem_right _ (hϖ.maximalIdeal_eq ▸ Ideal.subset_span rfl)
    refine IsLocalRing.notMem_maximalIdeal.mp fun hadd =>
      IsLocalRing.notMem_maximalIdeal.mpr hv0 ?_
    have hsub := (IsLocalRing.maximalIdeal R_C).sub_mem hadd hm0
    rw [add_sub_cancel_right] at hsub
    exact hsub
  obtain ⟨v_u, hv_u⟩ := hv_unit
  have hg_span : Ideal.span {g_stalk} = Ideal.span {ϖ ^ (e - 1)} := by
    have hmul_g : algebraMap R_D R_C (u_d : R_D) * g_stalk = (v_u : R_C) * ϖ ^ (e - 1) := by
      calc algebraMap R_D R_C (u_d : R_D) * g_stalk
          = e_KC (algebraMap R_D R_C (u_d : R_D) • α_stalk 1) := by rw [e_KC.map_smul, smul_eq_mul]
        _ = e_KC (α_stalk (algebraMap R_D R_C (u_d : R_D))) :=
            congrArg e_KC (show algebraMap R_D R_C (u_d : R_D) • α_stalk 1 =
              α_stalk (algebraMap R_D R_C (u_d : R_D)) from (by rw [← map_smul, smul_eq_mul, mul_one]))
        _ = e_KC (KaehlerDifferential.D Ω R_C (algebraMap R_D R_C u_y)) := congrArg e_KC hα_val
        _ = ϖ ^ (e - 1) * (((e : ℕ) : R_C) * (w' : R_C) * e_KC (KaehlerDifferential.D Ω R_C ϖ) +
              ϖ * e_KC (KaehlerDifferential.D Ω R_C (w' : R_C))) := by
              rw [hD_comp, e_KC.map_smul, map_add, e_KC.map_smul, e_KC.map_smul,
                e_KC.map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]
        _ = (v_u : R_C) * ϖ ^ (e - 1) := by rw [← hv_u, mul_comm]
    let u_cd : R_Cˣ := Units.map (algebraMap R_D R_C : R_D →* R_C) u_d
    have h_eq_g : g_stalk * ((v_u⁻¹ * u_cd : R_Cˣ) : R_C) = ϖ ^ (e - 1) := by
      calc g_stalk * ((v_u⁻¹ * u_cd : R_Cˣ) : R_C)
          = (v_u⁻¹ : R_Cˣ) * ((u_cd : R_C) * g_stalk) := by rw [Units.val_mul]; ring
        _ = (v_u⁻¹ : R_Cˣ) * ((v_u : R_C) * ϖ ^ (e - 1)) := by
            have hu_eq : (u_cd : R_C) = algebraMap R_D R_C (u_d : R_D) := rfl
            rw [hu_eq, hmul_g]
        _ = ϖ ^ (e - 1) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨v_u⁻¹ * u_cd, h_eq_g⟩
  have hm_span : Ideal.span {m_z} = Ideal.span {ϖ ^ (e - 1)} := by
    rw [← hg_span]
    exact ideal_eq_of_quot_linearEquiv (Ideal.span {m_z}) (Ideal.span {g_stalk})
      (eStalkQuot.trans hg_ker.symm)
  refine ⟨hm_span, ⟨?_⟩⟩
  exact ({ toRingEquiv := Ideal.quotEquivOfEq hm_span, commutes' := fun _ => rfl } :
      (R_C ⧸ Ideal.span {m_z}) ≃ₐ[Ω] (R_C ⧸ Ideal.span {ϖ ^ (e - 1)})).trans
    (dvrQuotEquivPowerSeriesQuot ϖ hϖ hresC_bij (e - 1))

end Lemma25

section ChartAndGlobal

variable {k : Type u} [Field k] [CharZero k] {C D : SmoothCurve k}

/-- For any isolating affine chart `(V, W)` around `z ∈ ramificationSupportFinset π`, the quotient
`Γ(C, W) ⧸ (m)` is finite-dimensional over `k`. -/
theorem finite_sectionQuot_of_chart (π : CurveCover k C D)
    {z : C.toScheme} (hzS : z ∈ ramificationSupportFinset π)
    {W : C.toScheme.Opens} (hW : IsAffineOpen W) (hzW : z ∈ W)
    (hW_iso : ∀ z' ∈ ramificationSupportFinset π, z' ∈ W → z' = z)
    (m : Γ(C.toScheme, W)) (hm_ne0 : m ≠ 0)
    (hideal : (ramificationIdealOfHom π.toHom).ideal ⟨W, hW⟩ = Ideal.span {m}) :
    @Module.Finite k (Γ(C.toScheme, W) ⧸ Ideal.span {m}) _ _
      (idealQuotientModuleOf (schemeSectionScalarHom C.str (op W)).toAlgebra (Ideal.span {m})) := by
  let _instAlgW : Algebra k Γ(C.toScheme, W) := (schemeSectionScalarHom C.str (op W)).toAlgebra
  have hz : z ≠ genericPoint C.toScheme := ne_genericPoint_of_mem_ramificationSupportFinset π hzS
  let R_z := C.toScheme.presheaf.stalk z
  let _instAlgStalk : Algebra k R_z := smoothCurveStalkAlgebra C z
  let _instDVR : IsDiscreteValuationRing R_z := isDiscreteValuationRing_stalk_of_ne_genericPoint C hz
  have hfin_res : @Module.Finite k (IsLocalRing.ResidueField R_z) _ _
      (residueFieldModuleOf _instAlgStalk) := finite_residueField_of_ne_genericPoint C hz
  let _instAlgW_R : Algebra Γ(C.toScheme, W) R_z := C.toScheme.presheaf.algebra_section_stalk ⟨z, hzW⟩
  let p := hW.primeIdealOf ⟨z, hzW⟩
  let _locC : IsLocalization.AtPrime R_z p.asIdeal := hW.isLocalization_stalk ⟨z, hzW⟩
  have hdomW : IsDomain Γ(C.toScheme, W) := smoothCurve_section_isDomain C W hW ⟨z, hzW⟩
  have hdomR : IsDomain R_z := IsLocalization.isDomain_of_atPrime R_z p.asIdeal
  let m_z : R_z := (C.toScheme.presheaf.germ W z hzW).hom m
  have hm_z_ne0 : m_z ≠ 0 := fun h0 =>
    hm_ne0 (isLocalization_atPrime_injective p.asIdeal (h0.trans (map_zero _).symm))
  obtain ⟨ϖ, hϖ⟩ := @IsDiscreteValuationRing.exists_irreducible R_z _ _ _instDVR
  obtain ⟨n, u, hmn⟩ := @IsDiscreteValuationRing.associated_pow_irreducible R_z _ _ _instDVR _ hm_z_ne0 ϖ hϖ
  have hspan_eq : Ideal.span {m_z} = Ideal.span {ϖ ^ n} :=
    Ideal.span_singleton_eq_span_singleton.mpr ⟨u, hmn⟩
  have hfin_pow : @Module.Finite k (R_z ⧸ Ideal.span {ϖ ^ n}) _ _
      (idealQuotientModuleOf _instAlgStalk (Ideal.span {ϖ ^ n})) :=
    @finite_dvr_quot_pow k R_z _ _ hdomR _instDVR _instAlgStalk hfin_res ϖ hϖ n
  let e_quot_eq : LinearEquivOn k
      (idealQuotientModuleOf _instAlgStalk (Ideal.span {ϖ ^ n}))
      (idealQuotientModuleOf _instAlgStalk (Ideal.span {m_z})) :=
    { toAddEquiv := (Ideal.quotEquivOfEq hspan_eq.symm).toAddEquiv
      map_smul' := fun c x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [RingHom.id_apply]; rfl }
  have hfin_stalk : @Module.Finite k (R_z ⧸ Ideal.span {m_z}) _ _
      (idealQuotientModuleOf _instAlgStalk (Ideal.span {m_z})) :=
    moduleFiniteOn_equiv e_quot_eq hfin_pow
  exact moduleFiniteOn_equiv
    (chartSectionQuotEquivStalkQuot π hzS hW hzW hW_iso m hideal).symm.toLinearEquiv
    hfin_stalk

/-- An isolating affine chart system around every point of `ramificationSupportFinset π`. -/
structure IsolatingCharts (π : CurveCover k C D) where
  V : ramificationSupportFinset π → D.toScheme.Opens
  W : ramificationSupportFinset π → C.toScheme.Opens
  hV : ∀ z, IsAffineOpen (V z)
  hW : ∀ z, IsAffineOpen (W z)
  hzW : ∀ z, z.1 ∈ W z
  hWV : ∀ z, W z ≤ π.toHom ⁻¹ᵁ V z
  hW_iso : ∀ z (z' : C.toScheme), z' ∈ ramificationSupportFinset π → z' ∈ W z → z' = z.1
  hstdV : ∀ z, RingHom.IsStandardSmoothOfRelativeDimension 1
    ((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appLE ⊤ (V z) le_top).hom
  hstdW : ∀ z, RingHom.IsStandardSmoothOfRelativeDimension 1
    ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ (W z) le_top).hom

/-- Existence of an isolating affine chart system around `ramificationSupportFinset π`. -/
theorem nonempty_isolatingCharts (π : CurveCover k C D) : Nonempty (IsolatingCharts π) := by
  classical
  let ch (z) := chartAtRamification π z
  exact ⟨⟨fun z => (ch z).choose, fun z => (ch z).choose_spec.choose,
    fun z => (ch z).choose_spec.choose_spec.1, fun z => (ch z).choose_spec.choose_spec.2.1,
    fun z => (ch z).choose_spec.choose_spec.2.2.1, fun z => (ch z).choose_spec.choose_spec.2.2.2.1,
    fun z => (ch z).choose_spec.choose_spec.2.2.2.2.1,
    fun z => (ch z).choose_spec.choose_spec.2.2.2.2.2.1,
    fun z => (ch z).choose_spec.choose_spec.2.2.2.2.2.2.1⟩⟩

/-- Canonical ramification generator on chart `charts.W z`. -/
def isolatingChartGen (π : CurveCover k C D) (charts : IsolatingCharts π)
    (z : ramificationSupportFinset π) : Γ(C.toScheme, charts.W z) :=
  (chart_shortExact_jShriek π (charts.hV z) (charts.hW z) (charts.hWV z)
    ⟨⟨z.1, charts.hzW z⟩⟩ (charts.hstdV z) (charts.hstdW z)).choose

/-- Stalk germ of `isolatingChartGen π charts z` at `z.1`. -/
abbrev isolatingChartStalkGen (π : CurveCover k C D) (charts : IsolatingCharts π)
    (z : ramificationSupportFinset π) : C.toScheme.presheaf.stalk z.1 :=
  (C.toScheme.presheaf.germ (charts.W z) z.1 (charts.hzW z)).hom (isolatingChartGen π charts z)

/-- Stalk-quotient decomposition for `Ext¹_{𝒪_C}(Ω_{C/D}, 𝒪_C)` using an `IsolatingCharts` system. -/
def extOne_cotangent_equiv_pi_stalkQuot (π : CurveCover k C D) (charts : IsolatingCharts π) :
    LinearEquivOn k
      (extModuleOfLinear (schemeSectionLinear.{u} C.str)
        (curveCoverCotangentSheaf π)
        (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (piModuleOf fun z : ramificationSupportFinset π =>
        idealQuotientModuleOf (smoothCurveStalkAlgebra C z.1)
          (Ideal.span {isolatingChartStalkGen π charts z})) := by
  refine (extOne_cotangent_equiv_pi_chartQuot π charts.V charts.W
    charts.hV charts.hW charts.hzW charts.hWV charts.hW_iso charts.hstdV charts.hstdW).trans
      (piLinearEquivCongrRight fun z => ?_)
  let m := isolatingChartGen π charts z
  let hspec := (chart_shortExact_jShriek π (charts.hV z) (charts.hW z) (charts.hWV z)
    ⟨⟨z.1, charts.hzW z⟩⟩ (charts.hstdV z) (charts.hstdW z)).choose_spec.choose_spec.choose_spec.choose_spec
  exact @AlgEquiv.toLinearEquiv k _ _ _ _ _ (idealQuotientAlgebraOf _ _)
    (idealQuotientAlgebraOf _ _) (chartSectionQuotEquivStalkQuot π z.2 (charts.hW z)
      (charts.hzW z) (charts.hW_iso z) m hspec.2.2.2.2)

/-- Local-`Ext¹` decomposition for `Ext¹_{𝒪_C}(Ω_{C/D}, 𝒪_C)` over `z ∈ ramificationSupportFinset π`. -/
def extOne_cotangent_equiv_pi_stalkExtOne (π : CurveCover k C D) (charts : IsolatingCharts π) :
    LinearEquivOn k
      (extModuleOfLinear (schemeSectionLinear.{u} C.str)
        (curveCoverCotangentSheaf π)
        (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (piModuleOf fun z : ramificationSupportFinset π =>
        moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra C z.1)
          (ModuleCat.of (C.toScheme.presheaf.stalk z.1)
            (@KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom.base z.1))
              (C.toScheme.presheaf.stalk z.1) _ _ (schemeStalkAlgebra π.toHom z.1)))
          (ModuleCat.of (C.toScheme.presheaf.stalk z.1) (C.toScheme.presheaf.stalk z.1)) 1) := by
  refine (extOne_cotangent_equiv_pi_stalkQuot π charts).trans (piLinearEquivCongrRight fun z => ?_)
  let m := isolatingChartGen π charts z
  let hspec := (chart_shortExact_jShriek π (charts.hV z) (charts.hW z) (charts.hWV z)
    ⟨⟨z.1, charts.hzW z⟩⟩ (charts.hstdV z) (charts.hstdW z)).choose_spec.choose_spec.choose_spec.choose_spec
  exact stalkQuotEquivStalkExtOne π z.2 (charts.hV z) (charts.hW z) (charts.hzW z)
    (charts.hWV z) m hspec.2.2.1 hspec.2.2.2.1.some

end ChartAndGlobal

end SimplyBranched.Deformation

open AlgebraicGeometry CategoryTheory SimplyBranched.Deformation

namespace SimplyBranched

/-- **Lemma 2.4**: over a field `k` of characteristic zero, `Ext¹_{𝒪_C}(Ω_{C/D}, 𝒪_C)` decomposes
canonically as a finite product of local `Ext¹` groups at the ramification points of `π`. -/
theorem lemma_2_4 {k : Type u} [Field k] [CharZero k] {C D : SmoothCurve k} (π : CurveCover k C D) :
    Nonempty (LinearEquivOn k
      (extModuleOfLinear (schemeSectionLinear.{u} C.str)
        (curveCoverCotangentSheaf π)
        (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (piModuleOf fun z : ramificationSupportFinset π =>
        moduleCatExtModuleOfAlgebra (smoothCurveStalkAlgebra C z.1)
          (ModuleCat.of (C.toScheme.presheaf.stalk z.1)
            (@KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom.base z.1))
              (C.toScheme.presheaf.stalk z.1) _ _ (schemeStalkAlgebra π.toHom z.1)))
          (ModuleCat.of (C.toScheme.presheaf.stalk z.1) (C.toScheme.presheaf.stalk z.1)) 1)) := by
  obtain ⟨charts⟩ := nonempty_isolatingCharts π
  exact ⟨extOne_cotangent_equiv_pi_stalkExtOne π charts⟩

/-- **Lemma 2.5**: over an algebraically closed field `Ω` of characteristic zero, at any closed
point `z`, `m_z · 𝒪_{C, z} = (ϖ_z^{e - 1})` and `𝒪_{C, z} ⧸ (m_z) ≃ₐ[Ω] Ω[[X]] ⧸ (X^{e - 1})`. -/
theorem lemma_2_5 {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {C D : SmoothCurve Ω} (π : CurveCover Ω C D)
    {z : C.toScheme} (hz : z ≠ genericPoint C.toScheme) :
    let hy : π.toHom.base z ≠ genericPoint D.toScheme := curveCover_map_ne_genericPoint π hz
    let _instDVR_C : IsDiscreteValuationRing (C.toScheme.presheaf.stalk z) :=
      isDiscreteValuationRing_stalk_of_ne_genericPoint C hz
    let _instDVR_D : IsDiscreteValuationRing (D.toScheme.presheaf.stalk (π.toHom.base z)) :=
      isDiscreteValuationRing_stalk_of_ne_genericPoint D hy
    ∃ (e : ℕ) (_he1 : 1 ≤ e),
      (z ∈ (ramificationIdealOfHom π.toHom).supportSet ↔ 2 ≤ e) ∧
      (∀ z_pt : π.fibrePts (canonicalClosedGeomPoint D hy),
        (pullback.fst π.toHom (canonicalClosedGeomPoint D hy).toHom).base z_pt = z →
        π.ramificationIdx (canonicalClosedGeomPoint D hy) z_pt = e) ∧
      (∀ (ϖ : C.toScheme.presheaf.stalk z) (_hϖ : Irreducible ϖ)
        {V : D.toScheme.Opens} (_hV : IsAffineOpen V)
        {W : C.toScheme.Opens} (_hW : IsAffineOpen W) (hzW : z ∈ W) (hWV : W ≤ π.toHom ⁻¹ᵁ V)
        (m : Γ(C.toScheme, W))
        (_eQuot : ChartCotangentQuotWith (Stacks.Smooth.algebraAppLE π.toHom hWV) m),
        Ideal.span {(C.toScheme.presheaf.germ W z hzW).hom m} = Ideal.span {ϖ ^ (e - 1)} ∧
        Nonempty (AlgEquivOn Ω
          (idealQuotientAlgebraOf (smoothCurveStalkAlgebra C z)
            (Ideal.span {(C.toScheme.presheaf.germ W z hzW).hom m}))
          (inferInstance : Algebra Ω (PowerSeries Ω ⧸ Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ (e - 1)})))) := by
  intro hy _instDVR_C _instDVR_D
  let R_C := C.toScheme.presheaf.stalk z
  let R_D := D.toScheme.presheaf.stalk (π.toHom.base z)
  let _instAlg_f : Algebra R_D R_C := schemeStalkAlgebra π.toHom z
  let _instAlgΩ_C : Algebra Ω R_C := smoothCurveStalkAlgebra C z
  let _instAlgΩ_D : Algebra Ω R_D := smoothCurveStalkAlgebra D (π.toHom.base z)
  have _tower_ΩDC : @IsScalarTower Ω R_D R_C _instAlgΩ_D.toSMul _instAlg_f.toSMul _instAlgΩ_C.toSMul :=
    @IsScalarTower.of_algebraMap_eq Ω R_D R_C _ _ _ _instAlgΩ_D _instAlg_f _instAlgΩ_C fun c => by
      let c_D : Γ(D.toScheme, ⊤) := (D.str.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom c)
      have h_str : C.str.appLE ⊤ ⊤ le_top = D.str.appLE ⊤ ⊤ le_top ≫ π.toHom.appLE ⊤ ⊤ le_top :=
        (congrArg (fun f => f.appLE ⊤ ⊤ le_top) π.over.symm).trans
          (Scheme.Hom.appLE_comp_appLE π.toHom D.str ⊤ ⊤ ⊤ le_top le_top).symm
      have hc1 : (C.str.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom c) =
          (π.toHom.appLE ⊤ ⊤ le_top).hom c_D :=
        congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom c)) h_str
      change (C.toScheme.presheaf.germ ⊤ z trivial).hom
          ((C.str.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom c)) =
        (π.toHom.stalkMap z).hom (D.toScheme.presheaf.germ ⊤ (π.toHom.base z) trivial c_D)
      rw [hc1]; dsimp only [Scheme.Hom.appLE]
      exact (TopCat.Presheaf.germ_res_apply C.toScheme.presheaf
          (homOfLE (le_top : ⊤ ≤ π.toHom ⁻¹ᵁ ⊤)) z trivial ((π.toHom.app ⊤).hom c_D)).trans
        (Scheme.Hom.germ_stalkMap_apply π.toHom ⊤ z trivial c_D).symm
  have hresC_bij := smoothCurve_residueFieldBijective_of_stalkAlgebra C hz
  have hresD_bij := smoothCurve_residueFieldBijective_of_stalkAlgebra D hy
  obtain ⟨e, he1, hsupp, _, hram⟩ := ramification_local_dichotomy π hz
  refine ⟨e, he1, hsupp, hram, fun ϖ hϖ V hV W hW hzW hWV m eQuot => ?_⟩
  let u_y := (@IsDiscreteValuationRing.exists_irreducible R_D _ _ _instDVR_D).choose
  have hu : Irreducible u_y := (@IsDiscreteValuationRing.exists_irreducible R_D _ _ _instDVR_D).choose_spec
  have hiny : _instAlg_f.algebraMap u_y ≠ 0 :=
    fun h0 => hu.ne_zero (stalkMap_injective_of_curveCover π z (h0.trans (map_zero _).symm))
  obtain ⟨e', w, hute⟩ := @IsDiscreteValuationRing.associated_pow_irreducible R_C _ _ _instDVR_C _ hiny ϖ hϖ
  have he'1 : 1 ≤ e' := by
    by_contra h0; have he0 : e' = 0 := by omega
    subst he0; rw [pow_zero] at hute
    exact hu.not_isUnit ((π.toHom.toLRSHom.prop z).map_nonunit u_y (isUnit_iff_exists_inv.mpr ⟨w, hute⟩))
  have he_eq : e' = e := @lemma_2_5_local_e_eq Ω _ _ _ C D π z hy _instDVR_C _instDVR_D _instAlg_f
    rfl _instAlgΩ_C rfl hresC_bij ϖ hϖ u_y hu e' w hute e hram
  subst he_eq
  let _instAlgV : Algebra Γ(D.toScheme, V) R_D := D.toScheme.presheaf.algebra_section_stalk ⟨π.toHom.base z, hWV hzW⟩
  let _instAlgW : Algebra Γ(C.toScheme, W) R_C := C.toScheme.presheaf.algebra_section_stalk ⟨z, hzW⟩
  let _instAlgVW : Algebra Γ(D.toScheme, V) Γ(C.toScheme, W) := Stacks.Smooth.algebraAppLE π.toHom hWV
  let _instAlgVC : Algebra Γ(D.toScheme, V) R_C := (_instAlg_f.algebraMap.comp _instAlgV.algebraMap).toAlgebra
  have _t1 : @IsScalarTower Γ(D.toScheme, V) R_D R_C _instAlgV.toSMul _instAlg_f.toSMul _instAlgVC.toSMul :=
    @IsScalarTower.of_algebraMap_eq _ _ _ _ _ _ _instAlgV _instAlg_f _instAlgVC fun _ => rfl
  have _t2 : @IsScalarTower Γ(D.toScheme, V) Γ(C.toScheme, W) R_C _instAlgVW.toSMul _instAlgW.toSMul _instAlgVC.toSMul :=
    @IsScalarTower.of_algebraMap_eq _ _ _ _ _ _ _instAlgVW _instAlgW _instAlgVC fun d =>
      (Scheme.Hom.germ_stalkMap_apply π.toHom V z (hWV hzW) d).trans (by
        dsimp only [Scheme.Hom.appLE]
        exact (TopCat.Presheaf.germ_res_apply C.toScheme.presheaf _ z hzW _).symm)
  let p := hW.primeIdealOf ⟨z, hzW⟩; let q := hV.primeIdealOf ⟨π.toHom.base z, hWV hzW⟩
  let _locC : IsLocalization.AtPrime R_C p.asIdeal := hW.isLocalization_stalk ⟨z, hzW⟩
  let _locD : IsLocalization.AtPrime R_D q.asIdeal := hV.isLocalization_stalk ⟨π.toHom.base z, hWV hzW⟩
  obtain ⟨e_KC⟩ := smoothCurve_stalk_kaehlerEquivSelf C z
  obtain ⟨e_KD⟩ := smoothCurve_stalk_kaehlerEquivSelf D (π.toHom.base z)
  exact @lemma_2_5_local_span Ω _ _ R_D R_C Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ _instDVR_D
    _ _ _instDVR_C _ _ _instAlgΩ_C _instAlgΩ_D _instAlg_f _tower_ΩDC _instAlgV _instAlgW
    _instAlgVW _instAlgVC _t1 _t2 q.asIdeal.primeCompl _locD p.asIdeal.primeCompl _locC
    hresC_bij hresD_bij e_KC e_KD ϖ hϖ u_y hu e' he1 w hute m eQuot

end SimplyBranched

