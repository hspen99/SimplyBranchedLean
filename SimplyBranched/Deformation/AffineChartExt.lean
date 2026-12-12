/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.Cotangent
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.AffineSections
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentLocal
public import StacksFrontier.AlgebraicGeometry.Modules.TildeExactness
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentBijective
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentLocalization
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentSheafScheme
public import StacksFrontier.AlgebraicGeometry.Smooth.TildeTransport
public import StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleExtensionByZero
public import StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleExtensionByZeroExact

/-!
# Short exact sequence for `(j_W)_! (j_W^* Ω_{C_A/D_A})` on a standard-smooth affine chart

For a curve cover `𝒟.cover : 𝒟.C_A ⟶ constCurve D A` and an affine open chart `W ≤ f⁻¹(V)`
where both `Γ(D_A, V)` and `Γ(C_A, W)` are standard smooth of relative dimension `1` over `A`,
this module constructs the short exact sequence
`0 → (j_W)_! 𝒪_W → (j_W)_! 𝒪_W → (j_W)_! (j_W^* Ω_{C_A/D_A}) → 0`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct ZeroObject

namespace SimplyBranched.Deformation

universe u

section AffineChartShortExact

/-- The sheaf-of-rings morphism built into Mathlib's `Scheme.Modules.restrictFunctor U.ι`. -/
def restrictRingHom (Y : Scheme.{u}) (U : Y.Opens) :
    U.toScheme.ringCatSheaf ⟶
      (U.ι.opensFunctor.sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology U.toScheme) (Opens.grothendieckTopology Y)).obj
        Y.ringCatSheaf :=
  ⟨Functor.whiskerRight
    ({ app := fun V => (U.ι.appIso V.unop).inv } :
      U.toScheme.presheaf ⟶ U.ι.opensFunctor.op ⋙ Y.presheaf)
    (forget₂ CommRingCat RingCat)⟩

/-- On an open subscheme `U` of `X`, `ExtensionByZeroModules.jStar` equals
`Scheme.Modules.restrictFunctor U.ι`. -/
theorem jStar_eq_restrictFunctor (Y : Scheme.{u}) (U : Y.Opens) :
    ExtensionByZeroModules.jStar U Y.ringCatSheaf = Scheme.Modules.restrictFunctor U.ι := by
  have hring : restrictRingHom Y U = 𝟙 (ExtensionByZeroModules.resRing U Y.ringCatSheaf) := by
    refine Sheaf.hom_ext ?_
    ext V r
    simp only [restrictRingHom, Functor.whiskerRight_app, Scheme.Opens.ι_appIso, Iso.refl_inv]
    rfl
  change ExtensionByZeroModules.jStar U Y.ringCatSheaf =
    SheafOfModules.pushforward (restrictRingHom Y U)
  rw [hring]
  rfl

/-- Congruence of `Scheme.Hom.appLE` under equality of scheme morphisms. -/
theorem appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    {U : Y.Opens} {V : X.Opens} (e₁ : V ≤ f ⁻¹ᵁ U) (e₂ : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V e₁ = g.appLE U V e₂ := by
  subst h
  rfl

/-- On an affine scheme `T`, `specModules (ModuleCat.of Γ(T, ⊤) Γ(T, ⊤))` is isomorphic to
the structure sheaf `SheafOfModules.unit T.ringCatSheaf`. -/
def specModulesUnitIso (T : Scheme.{u}) [IsAffine T] :
    Stacks.Modules.specModules (ModuleCat.of Γ(T, ⊤) Γ(T, ⊤)) ≅
      SheafOfModules.unit T.ringCatSheaf :=
  (Scheme.Modules.pushforward T.isoSpec.inv).mapIso
      (AlgebraicGeometry.tildeSelf (R := Γ(T, ⊤))) ≪≫
    (Scheme.Modules.pullbackIsoPushforward T.isoSpec.symm).symm.app
      (SheafOfModules.unit (Spec Γ(T, ⊤)).ringCatSheaf) ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback T.isoSpec.hom).symm.app
      (SheafOfModules.unit (Spec Γ(T, ⊤)).ringCatSheaf) ≪≫
    Scheme.Modules.restrictUnitIso T.isoSpec.hom

/-- Conjugating a short exact sequence by isomorphisms yields a short exact sequence. -/
theorem shortExact_of_isos {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞]
    {S : ShortComplex 𝒞} (hS : S.ShortExact) {A₁ A₂ A₃ : 𝒞}
    (e₁ : A₁ ≅ S.X₁) (e₂ : A₂ ≅ S.X₂) (e₃ : S.X₃ ≅ A₃) :
    (ShortComplex.mk (e₁.hom ≫ S.f ≫ e₂.inv) (e₂.hom ≫ S.g ≫ e₃.hom) (by
      rw [Category.assoc, Category.assoc, ← Category.assoc e₂.inv, Iso.inv_hom_id,
        Category.id_comp, ← Category.assoc S.f, S.zero, zero_comp, comp_zero])).ShortExact := by
  let e : S ≅ ShortComplex.mk (e₁.hom ≫ S.f ≫ e₂.inv) (e₂.hom ≫ S.g ≫ e₃.hom) (by
      rw [Category.assoc, Category.assoc, ← Category.assoc e₂.inv, Iso.inv_hom_id,
        Category.id_comp, ← Category.assoc S.f, S.zero, zero_comp, comp_zero]) :=
    ShortComplex.isoMk e₁.symm e₂.symm e₃ (by simp) (by simp)
  exact ShortComplex.shortExact_of_iso e hS

/-- Helper: `KaehlerDifferential.map` composes functorially along `A → S₁ → S₂`. -/
theorem kaehlerMap_comp_apply {R A S₁ S₂ : Type u} [CommRing R] [CommRing A]
    [CommRing S₁] [CommRing S₂] [Algebra R A] [Algebra R S₁] [Algebra R S₂]
    [Algebra A S₁] [Algebra A S₂] [Algebra S₁ S₂]
    [IsScalarTower R A S₁] [IsScalarTower R A S₂] [IsScalarTower R S₁ S₂]
    [IsScalarTower A S₁ S₂] (ω : Ω[A ⁄ R]) :
    KaehlerDifferential.map R R S₁ S₂ (KaehlerDifferential.map R R A S₁ ω) =
      KaehlerDifferential.map R R A S₂ ω := by
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨a, rfl⟩
    simp only [KaehlerDifferential.map_D]
    exact congrArg (KaehlerDifferential.D R S₂) (IsScalarTower.algebraMap_apply A S₁ S₂ a).symm
  · simp only [map_zero]
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy]
  · intro c x _ hx
    rw [LinearMap.map_smul, ← IsScalarTower.algebraMap_smul (R := A) S₁,
      LinearMap.map_smul, ← IsScalarTower.algebraMap_smul (R := S₁) S₂,
      ← IsScalarTower.algebraMap_apply A S₁ S₂ c,
      IsScalarTower.algebraMap_smul (R := A) S₂, hx, LinearMap.map_smul]

/-- Wrapper for `KaehlerDifferential.mapBaseChange` with explicit clean typeclass order. -/
def kaehlerMapBaseChangeRel {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A B] [Algebra A R] [Algebra B R] [IsScalarTower A B R] :
    R ⊗[B] Ω[B ⁄ A] →ₗ[R] Ω[R ⁄ A] :=
  KaehlerDifferential.mapBaseChange A B R

/-- Helper: a basis element `eB.symm 1` of `Ω[B ⁄ A]` remains a free unimodular element after
localization `B → Py`. -/
theorem localization_kaehler_retract {A B Py : Type u} [CommRing A] [CommRing B] [CommRing Py]
    [Algebra A B] [Algebra A Py] [Algebra B Py] [IsScalarTower A B Py]
    (p : Submonoid B) [IsLocalization p Py] (eB : Ω[B ⁄ A] ≃ₗ[B] B) :
    ∃ g : Ω[Py ⁄ A] →ₗ[Py] Py, g (KaehlerDifferential.map A A B Py (eB.symm 1)) = 1 := by
  have hloc : IsLocalizedModule p (KaehlerDifferential.map A A B Py) :=
    KaehlerDifferential.isLocalizedModule_map A B Py p
  let g₀ : Ω[Py ⁄ A] →ₗ[B] Py :=
    IsLocalizedModule.lift p (KaehlerDifferential.map A A B Py)
      ((Algebra.linearMap B Py).comp eB.toLinearMap) fun s => by
        have hu := IsLocalization.map_units Py s
        change IsUnit (algebraMap B (Module.End B Py) (s : B))
        have heq : algebraMap B (Module.End B Py) (s : B) =
            Algebra.lsmul B B Py (algebraMap B Py (s : B)) := by
          ext t
          simp [Module.algebraMap_end_apply, Algebra.smul_def]
        rw [heq]
        exact hu.map (Algebra.lsmul B B Py : Py →ₐ[B] Module.End B Py)
  let g : Ω[Py ⁄ A] →ₗ[Py] Py := g₀.extendScalarsOfIsLocalization p Py
  refine ⟨g, ?_⟩
  rw [LinearMap.extendScalarsOfIsLocalization_apply']
  have hl : g₀ ((KaehlerDifferential.map A A B Py) (eB.symm 1)) =
      ((Algebra.linearMap B Py).comp eB.toLinearMap) (eB.symm 1) := by
    rw [← LinearMap.comp_apply, IsLocalizedModule.lift_comp]
  rw [hl]
  simp

/-- Helper: stalkwise contradiction when a nonzero element `r` kills the determinant `m` of
`KaehlerDifferential.mapBaseChange A B R`. -/
theorem kaehlerMapBaseChange_stalk_contradiction
    {A B R Py Sx : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing Py] [CommRing Sx]
    [Algebra A B] [Algebra A R] [Algebra B R] [IsScalarTower A B R]
    [Algebra R Sx] [Algebra B Py] [Algebra A Py] [Algebra A Sx] [Algebra Py Sx]
    [Algebra B Sx] [IsScalarTower A B Py] [IsScalarTower A R Sx] [IsScalarTower A Py Sx]
    (hBPySx : IsScalarTower B Py Sx) (hBRSx : IsScalarTower B R Sx)
    (eB : Ω[B ⁄ A] ≃ₗ[B] B) (eR : Ω[R ⁄ A] ≃ₗ[R] R)
    (pPy : Submonoid B) [IsLocalization pPy Py]
    (hmb_inj : Function.Injective (KaehlerDifferential.mapBaseChange A Py Sx))
    {r m : R} (hrx_ne : algebraMap R Sx r ≠ 0)
    (hm : m = eR (KaehlerDifferential.mapBaseChange A B R (1 ⊗ₜ[B] eB.symm 1)))
    (hrm : r * m = 0) : False := by
  have ht_BPySx : IsScalarTower B Py Sx := hBPySx
  have ht_BRSx : IsScalarTower B R Sx := hBRSx
  have ht_ABSx : IsScalarTower A B Sx :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply A R Sx, IsScalarTower.algebraMap_apply A B R,
        ← IsScalarTower.algebraMap_apply B R Sx]
  let ωB : Ω[B ⁄ A] := eB.symm 1
  let rx : Sx := algebraMap R Sx r
  have hrmx : rx * algebraMap R Sx m = 0 := by
    rw [← RingHom.map_mul, hrm, map_zero]
  let ωPy : Ω[Py ⁄ A] := KaehlerDifferential.map A A B Py ωB
  have hzero_mb : KaehlerDifferential.mapBaseChange A Py Sx (rx ⊗ₜ[Py] ωPy) = 0 := by
    have hlhs : KaehlerDifferential.mapBaseChange A Py Sx (rx ⊗ₜ[Py] ωPy) =
        rx • KaehlerDifferential.map A A B Sx ωB := by
      rw [KaehlerDifferential.mapBaseChange_tmul]
      congr 1
      exact kaehlerMap_comp_apply ωB
    have hrhs : KaehlerDifferential.map A A B Sx ωB =
        KaehlerDifferential.map A A R Sx
          (KaehlerDifferential.mapBaseChange A B R (1 ⊗ₜ[B] ωB)) := by
      rw [KaehlerDifferential.mapBaseChange_tmul, one_smul]
      exact (kaehlerMap_comp_apply ωB).symm
    rw [hlhs, hrhs]
    have hm_eq : KaehlerDifferential.mapBaseChange A B R (1 ⊗ₜ[B] ωB) = m • eR.symm 1 := by
      rw [hm, ← eR.symm.map_smul, smul_eq_mul, mul_one, eR.symm_apply_apply]
    rw [hm_eq, LinearMap.map_smul, ← algebraMap_smul Sx m, smul_smul, hrmx, zero_smul]
  have htm_eq : rx ⊗ₜ[Py] ωPy = 0 := hmb_inj (by rw [hzero_mb, map_zero])
  obtain ⟨g, hg_ω⟩ := localization_kaehler_retract (Py := Py) pPy eB
  have hrx0 : (TensorProduct.rid Py Sx) (g.lTensor Sx (rx ⊗ₜ[Py] ωPy)) = 0 := by
    rw [htm_eq, map_zero, map_zero]
  rw [LinearMap.lTensor_tmul, hg_ω, TensorProduct.rid_tmul, one_smul] at hrx0
  exact hrx_ne hrx0

/-- Helper: given free rank-`1` Kähler differentials `Ω[B ⁄ A] ≃ₗ[B] B`, `Ω[R ⁄ A] ≃ₗ[R] R`,
and injectivity of `R ⊗[B] Ω[B ⁄ A] → Ω[R ⁄ A]`, build the short exact sequence
`0 → R' → R' → R' ⊗[R] Ω[R ⁄ B] → 0` across `eRing : R ≃+* R'`. -/
theorem affineStandard_module_shortExact {A B R R' : Type u} [CommRing A] [CommRing B]
    [CommRing R] [CommRing R'] [Algebra A B] [Algebra A R] [Algebra B R]
    [IsScalarTower A B R] [Algebra R R']
    (eRing : R ≃+* R') (heRing : ∀ r : R, eRing r = algebraMap R R' r)
    (eB : Ω[B ⁄ A] ≃ₗ[B] B) (eR : Ω[R ⁄ A] ≃ₗ[R] R)
    (hinj_mb : Function.Injective (KaehlerDifferential.mapBaseChange A B R)) :
    ∃ (f' : ModuleCat.of R' R' ⟶ ModuleCat.of R' R')
      (p' : ModuleCat.of R' R' ⟶ ModuleCat.of R' (R' ⊗[R] Ω[R ⁄ B]))
      (hcomp : f' ≫ p' = 0),
      (ShortComplex.mk f' p' hcomp).ShortExact := by
  let eTens : R ≃ₗ[R] (R ⊗[B] Ω[B ⁄ A]) :=
    (TensorProduct.AlgebraTensorModule.rid B R R).symm.trans
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) eB.symm)
  let φ : R →ₗ[R] R :=
    eR.toLinearMap ∘ₗ KaehlerDifferential.mapBaseChange A B R ∘ₗ eTens.toLinearMap
  let p : R →ₗ[R] Ω[R ⁄ B] :=
    KaehlerDifferential.map A B R R ∘ₗ eR.symm.toLinearMap
  have hφ_inj : Function.Injective φ :=
    (eR.injective.comp hinj_mb).comp eTens.injective
  have hp_surj : Function.Surjective p :=
    (KaehlerDifferential.map_surjective A B R).comp eR.symm.surjective
  have hex_φp : Function.Exact φ p := by
    intro y
    have hex0 := KaehlerDifferential.exact_mapBaseChange_map A B R (eR.symm y)
    constructor
    · intro hy
      obtain ⟨z, hz⟩ := hex0.mp hy
      refine ⟨eTens.symm z, ?_⟩
      change eR (KaehlerDifferential.mapBaseChange A B R (eTens (eTens.symm z))) = y
      rw [eTens.apply_symm_apply, hz, eR.apply_symm_apply]
    · rintro ⟨x, rfl⟩
      exact hex0.mpr ⟨eTens x, (eR.symm_apply_apply _).symm⟩
  let eAlg : R ≃ₐ[R] R' := { eRing with commutes' := fun r => by simp [heRing] }
  let e₀ : R' ≃ₗ[R] R := eAlg.symm.toLinearEquiv
  let eQuot : (R' ⊗[R] Ω[R ⁄ B]) ≃ₗ[R] Ω[R ⁄ B] :=
    (TensorProduct.congr e₀ (LinearEquiv.refl R _)).trans (TensorProduct.lid R _)
  let f' : ModuleCat.of R' R' ⟶ ModuleCat.of R' R' :=
    ModuleCat.ofHom
      { toFun := fun x => x * eRing (φ 1)
        map_add' := fun a b => add_mul a b _
        map_smul' := fun c a => by simp [smul_eq_mul, mul_assoc] }
  let p' : ModuleCat.of R' R' ⟶ ModuleCat.of R' (R' ⊗[R] Ω[R ⁄ B]) :=
    ModuleCat.ofHom
      { toFun := fun x => x ⊗ₜ[R] p 1
        map_add' := fun a b => TensorProduct.add_tmul a b _
        map_smul' := fun c a => by simp [TensorProduct.smul_tmul'] }
  have hf'_comm : ∀ x : R', e₀ (f' x) = φ (e₀ x) := fun x => by
    have h1 : e₀ (f' x) = eRing.symm x * φ 1 := by
      change eRing.symm (x * eRing (φ 1)) = _
      rw [map_mul, eRing.symm_apply_apply]
    have h2 : φ (e₀ x) = e₀ x * φ 1 := by
      simpa [smul_eq_mul, mul_one] using φ.map_smul (e₀ x) 1
    exact h1.trans h2.symm
  have hp'_comm : ∀ x : R', eQuot (p' x) = p (e₀ x) := fun x => by
    have h1 : eQuot (p' x) = e₀ x • p 1 := by
      change eRing.symm x • p 1 = _
      rfl
    have h2 : p (e₀ x) = e₀ x • p 1 := by
      simpa [mul_one] using p.map_smul (e₀ x) 1
    exact h1.trans h2.symm
  have hcomp_fp' : f' ≫ p' = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply eQuot.injective
    change eQuot (p' (f' x)) = eQuot 0
    rw [hp'_comm, hf'_comm, map_zero]
    exact (hex_φp (φ (e₀ x))).mpr ⟨e₀ x, rfl⟩
  refine ⟨f', p', hcomp_fp', ShortComplex.ShortExact.mk' ?_ ?_ ?_⟩
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro x
    constructor
    · intro hx
      have hpx0 : p (e₀ x) = 0 := by rw [← hp'_comm, hx, map_zero]
      obtain ⟨y, hy⟩ := (hex_φp (e₀ x)).mp hpx0
      refine ⟨eRing y, ?_⟩
      apply e₀.injective
      rw [hf'_comm]
      change φ (eRing.symm (eRing y)) = e₀ x
      rwa [eRing.symm_apply_apply]
    · rintro ⟨w, rfl⟩
      apply eQuot.injective
      rw [hp'_comm, hf'_comm, map_zero]
      exact (hex_φp _).mpr ⟨e₀ w, rfl⟩
  · rw [ModuleCat.mono_iff_injective]
    intro a b hab
    apply e₀.injective
    apply hφ_inj
    rw [← hf'_comm, ← hf'_comm, hab]
  · rw [ModuleCat.epi_iff_surjective]
    intro z
    obtain ⟨w, hw⟩ := hp_surj (eQuot z)
    refine ⟨eRing w, ?_⟩
    apply eQuot.injective
    rw [hp'_comm]
    change p (eRing.symm (eRing w)) = eQuot z
    rwa [eRing.symm_apply_apply]

/-- On an affine chart `W ≤ cov ⁻¹ᵁ V` where both `Γ(D_A, V)` and `Γ(C_A, W)` are standard
smooth of relative dimension `1` over `A`, the base-change map
`Γ(C_A, W) ⊗_{Γ(D_A, V)} Ω[Γ(D_A, V) ⁄ A] → Ω[Γ(C_A, W) ⁄ A]` is injective. -/
theorem kaehlerMapBaseChange_injective_of_affineStandard {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} {π : CurveCover k C D} {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [Algebra k A] {aug : A →ₐ[k] k} (𝒟 : DeformationOver π aug)
    {V : (constCurve D A).toScheme.Opens} (hV : IsAffineOpen V)
    {W : 𝒟.C_A.toScheme.Opens} (hW : IsAffineOpen W)
    (hWV : W ≤ 𝒟.cover.toHom ⁻¹ᵁ V) (hneW : Nonempty W)
    (hstdV : RingHom.IsStandardSmoothOfRelativeDimension 1
      (@algebraMap A Γ((constCurve D A).toScheme, V) _ _
        (relSmoothCurveSectionAlgebra (constCurve D A) V)))
    (hstdW : RingHom.IsStandardSmoothOfRelativeDimension 1
      (@algebraMap A Γ(𝒟.C_A.toScheme, W) _ _ (relSmoothCurveSectionAlgebra 𝒟.C_A W))) :
    let instAB : Algebra A Γ((constCurve D A).toScheme, V) :=
      relSmoothCurveSectionAlgebra (constCurve D A) V
    let instAR : Algebra A Γ(𝒟.C_A.toScheme, W) := relSmoothCurveSectionAlgebra 𝒟.C_A W
    let instBR : Algebra Γ((constCurve D A).toScheme, V) Γ(𝒟.C_A.toScheme, W) :=
      Stacks.Smooth.algebraAppLE 𝒟.cover.toHom hWV
    have instTower : IsScalarTower A Γ((constCurve D A).toScheme, V) Γ(𝒟.C_A.toScheme, W) := by
      refine IsScalarTower.of_algebraMap_eq fun a => ?_
      change ((Scheme.ΓSpecIso (.of A)).inv ≫ 𝒟.C_A.str.appLE ⊤ W le_top).hom a =
        (𝒟.cover.toHom.appLE V W hWV).hom
          (((Scheme.ΓSpecIso (.of A)).inv ≫ (constCurve D A).str.appLE ⊤ V le_top).hom a)
      have hcomp : (constCurve D A).str.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top _).ge) ≫
          𝒟.cover.toHom.appLE V W hWV = 𝒟.C_A.str.appLE ⊤ W le_top := by
        rw [Scheme.Hom.appLE_comp_appLE]
        exact appLE_congr_hom 𝒟.cover.over _ le_top
      rw [← hcomp]
      rfl
    Function.Injective (@kaehlerMapBaseChangeRel A Γ((constCurve D A).toScheme, V)
      Γ(𝒟.C_A.toScheme, W) _ _ _ instAB instAR instBR instTower) := by
  intro instAB instAR instBR instTower
  let B : Type u := Γ((constCurve D A).toScheme, V)
  let R : Type u := Γ(𝒟.C_A.toScheme, W)
  obtain ⟨⟨z0, hz0⟩⟩ := hneW
  have hnt_stR : Nontrivial (𝒟.C_A.toScheme.presheaf.stalk z0) := inferInstance
  have hntR : Nontrivial R :=
    RingHom.domain_nontrivial (𝒟.C_A.toScheme.presheaf.germ W z0 hz0).hom
  have hnt_stB : Nontrivial ((constCurve D A).toScheme.presheaf.stalk (𝒟.cover.toHom.base z0)) :=
    inferInstance
  have hntB : Nontrivial B :=
    RingHom.domain_nontrivial
      ((constCurve D A).toScheme.presheaf.germ V (𝒟.cover.toHom.base z0) (hWV hz0)).hom
  obtain ⟨-, -, -, -, ⟨eB⟩⟩ := smooth_flat_lci_of_standardSmoothOne hstdV
  obtain ⟨-, -, -, -, ⟨eR⟩⟩ := smooth_flat_lci_of_standardSmoothOne hstdW
  let ωB : @KaehlerDifferential A B _ _ instAB := eB.symm 1
  let m : R := eR (@kaehlerMapBaseChangeRel A B R _ _ _ instAB instAR instBR instTower
    (1 ⊗ₜ[B] ωB))
  let eTens : R ≃ₗ[R] (R ⊗[B] @KaehlerDifferential A B _ _ instAB) :=
    (TensorProduct.AlgebraTensorModule.rid B R R).symm.trans
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) eB.symm)
  let φ : R →ₗ[R] R :=
    eR.toLinearMap ∘ₗ (@kaehlerMapBaseChangeRel A B R _ _ _ instAB instAR instBR
      instTower) ∘ₗ eTens.toLinearMap
  have hφ_eq : ∀ r : R, φ r = r * m := fun r => by
    have htmul : eTens r = r ⊗ₜ[B] ωB := rfl
    have hm1 : (@kaehlerMapBaseChangeRel A B R _ _ _ instAB instAR instBR instTower)
        (r ⊗ₜ[B] ωB) = r • (@kaehlerMapBaseChangeRel A B R _ _ _ instAB instAR instBR
        instTower) (1 ⊗ₜ[B] ωB) := by
      rw [kaehlerMapBaseChangeRel, KaehlerDifferential.mapBaseChange_tmul,
        KaehlerDifferential.mapBaseChange_tmul, one_smul]
    change eR ((@kaehlerMapBaseChangeRel A B R _ _ _ instAB instAR instBR instTower)
      (eTens r)) = r * m
    rw [htmul, hm1, eR.map_smul, smul_eq_mul]
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hr0
    let I : Ideal R :=
      { carrier := {s : R | s * r = 0}
        zero_mem' := zero_mul r
        add_mem' := fun {a b} ha hb => by
          change (a + b) * r = 0
          rw [add_mul, ha, hb, add_zero]
        smul_mem' := fun c {a} ha => by
          change (c • a) * r = 0
          rw [smul_eq_mul, mul_assoc, ha, mul_zero] }
    have hI_ne : I ≠ ⊤ := by
      intro htop
      have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
      exact hr0 (by simpa [I] using h1)
    obtain ⟨𝔪, h𝔪_max, hI_le⟩ := Ideal.exists_le_maximal I hI_ne
    let 𝔭 : PrimeSpectrum R := ⟨𝔪, h𝔪_max.isPrime⟩
    let uW : W.toScheme := hW.isoSpec.inv.base 𝔭
    let x : 𝒟.C_A.toScheme := uW.1
    have hxW : x ∈ W := uW.2
    have hprime : hW.primeIdealOf ⟨x, hxW⟩ = 𝔭 := by
      change (hW.isoSpec.inv ≫ hW.isoSpec.hom).base 𝔭 = 𝔭
      rw [hW.isoSpec.inv_hom_id]
      rfl
    let y := 𝒟.cover.toHom.base x
    have hyV : y ∈ V := hWV hxW
    let Sx : Type u := 𝒟.C_A.toScheme.presheaf.stalk x
    let Py : Type u := (constCurve D A).toScheme.presheaf.stalk y
    let algRSx : Algebra R Sx := 𝒟.C_A.toScheme.presheaf.algebra_section_stalk ⟨x, hxW⟩
    let algBPy : Algebra B Py := (constCurve D A).toScheme.presheaf.algebra_section_stalk ⟨y, hyV⟩
    let algAPy : Algebra A Py := relSmoothCurveStalkAlgebra (constCurve D A) y
    let algASx : Algebra A Sx := relSmoothCurveStalkAlgebra 𝒟.C_A x
    let algPySx : Algebra Py Sx := schemeStalkAlgebra 𝒟.cover.toHom x
    let algBSx : Algebra B Sx := (RingHom.comp (𝒟.C_A.toScheme.presheaf.germ W x hxW).hom
      (@algebraMap B R _ _ instBR)).toAlgebra
    have hlocSx : @IsLocalization.AtPrime R _ Sx _ algRSx 𝔭.asIdeal 𝔭.isPrime := by
      rw [← hprime]
      exact hW.isLocalization_stalk ⟨x, hxW⟩
    have hlocPy : @IsLocalization.AtPrime B _ Py _ algBPy (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
        (hV.primeIdealOf ⟨y, hyV⟩).isPrime :=
      hV.isLocalization_stalk ⟨y, hyV⟩
    have ht_ABPy := @IsScalarTower.of_algebraMap_eq A B Py _ _ _ instAB algBPy algAPy fun a => by
      change ((Scheme.ΓSpecIso (.of A)).inv ≫ (constCurve D A).str.appTop ≫
        TopCat.Presheaf.germ (constCurve D A).toScheme.presheaf ⊤ y trivial).hom a =
        ((constCurve D A).toScheme.presheaf.germ V y hyV).hom
          (((Scheme.ΓSpecIso (.of A)).inv ≫ (constCurve D A).str.appLE ⊤ V le_top).hom a)
      exact (TopCat.Presheaf.germ_res_apply (constCurve D A).toScheme.presheaf
        (homOfLE (le_top : V ≤ (constCurve D A).str ⁻¹ᵁ ⊤)) y hyV _).symm
    have ht_ARSx := @IsScalarTower.of_algebraMap_eq A R Sx _ _ _ instAR algRSx algASx fun a => by
      change ((Scheme.ΓSpecIso (.of A)).inv ≫ 𝒟.C_A.str.appTop ≫
        TopCat.Presheaf.germ 𝒟.C_A.toScheme.presheaf ⊤ x trivial).hom a =
        (𝒟.C_A.toScheme.presheaf.germ W x hxW).hom
          (((Scheme.ΓSpecIso (.of A)).inv ≫ 𝒟.C_A.str.appLE ⊤ W le_top).hom a)
      exact (TopCat.Presheaf.germ_res_apply 𝒟.C_A.toScheme.presheaf
        (homOfLE (le_top : W ≤ 𝒟.C_A.str ⁻¹ᵁ ⊤)) x hxW _).symm
    have ht_BRSx := @IsScalarTower.of_algebraMap_eq B R Sx _ _ _ instBR algRSx algBSx fun _ => rfl
    have ht_BPySx := @IsScalarTower.of_algebraMap_eq B Py Sx _ _ _ algBPy algPySx algBSx fun b => by
      have hcomm : 𝒟.cover.toHom.appLE V W hWV ≫ 𝒟.C_A.toScheme.presheaf.germ W x hxW =
          (constCurve D A).toScheme.presheaf.germ V y hyV ≫ 𝒟.cover.toHom.stalkMap x := by
        rw [Scheme.Hom.appLE, Category.assoc, 𝒟.C_A.toScheme.presheaf.germ_res]
        exact (𝒟.cover.toHom.germ_stalkMap V x (hWV hxW)).symm
      exact congrArg (fun φ : Γ((constCurve D A).toScheme, V) ⟶ 𝒟.C_A.toScheme.presheaf.stalk x =>
        φ.hom b) hcomm
    have ht_APySx : IsScalarTower A Py Sx := relSmoothCurve_stalk_isScalarTower 𝒟 x
    have hrx_ne : (𝒟.C_A.toScheme.presheaf.germ W x hxW).hom r ≠ 0 := by
      intro hrx0
      obtain ⟨⟨s, hs_not⟩, hsr⟩ := (@IsLocalization.map_eq_zero_iff R _ 𝔭.asIdeal.primeCompl
        Sx _ algRSx hlocSx r).mp hrx0
      exact hs_not (hI_le (by simpa [I] using hsr))
    exact @kaehlerMapBaseChange_stalk_contradiction A B R Py Sx _ _ _ _ _
      instAB instAR instBR instTower algRSx algBPy algAPy algASx algPySx algBSx
      ht_ABPy ht_ARSx ht_APySx ht_BPySx ht_BRSx eB eR
      (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl hlocPy
      (curveCover_stalk_mapBaseChange_injective π aug 𝒟 x) r m hrx_ne rfl
      (by simpa [hφ_eq] using hr)
  exact fun x y hxy => eTens.symm.injective (hφ_inj (by
    change eR ((@kaehlerMapBaseChangeRel A B R _ _ _ instAB instAR instBR instTower)
      (eTens (eTens.symm x))) =
      eR ((@kaehlerMapBaseChangeRel A B R _ _ _ instAB instAR instBR instTower)
        (eTens (eTens.symm y)))
    simp [hxy]))

/-- Pushing forward `tilde` along `T.isoSpec.inv` preserves short exact sequences on an affine scheme. -/
theorem shortExact_map_tildePush {T : Scheme.{u}} [IsAffine T]
    {S : ShortComplex (ModuleCat.{u} Γ(T, ⊤))} (hS : S.ShortExact) :
    (S.map (tilde.functor Γ(T, ⊤) ⋙ Scheme.Modules.pushforward T.isoSpec.inv)).ShortExact := by
  have hLimTilde : PreservesFiniteLimits (tilde.functor Γ(T, ⊤)) :=
    AlgebraicGeometry.tilde.preservesFiniteLimits Γ(T, ⊤)
  have hColimTildeInst : PreservesColimitsOfSize.{0, 0} (tilde.functor Γ(T, ⊤)) :=
    (tilde.adjunction (R := Γ(T, ⊤))).leftAdjoint_preservesColimits
  have hColimTilde : PreservesFiniteColimits (tilde.functor Γ(T, ⊤)) := inferInstance
  have hAddTilde : (tilde.functor Γ(T, ⊤)).Additive :=
    Adjunction.left_adjoint_additive (tilde.adjunction (R := Γ(T, ⊤)))
  have hLimPushInst : PreservesLimitsOfSize.{0, 0}
      (Scheme.Modules.pushforward T.isoSpec.inv) :=
    (Scheme.Modules.pushforwardEquivOfIso
      T.isoSpec.symm).symm.toAdjunction.rightAdjoint_preservesLimits
  have hLimPush : PreservesFiniteLimits (Scheme.Modules.pushforward T.isoSpec.inv) :=
    inferInstance
  have hColimPushInst : PreservesColimitsOfSize.{0, 0}
      (Scheme.Modules.pushforward T.isoSpec.inv) :=
    (Scheme.Modules.pushforwardEquivOfIso
      T.isoSpec.symm).toAdjunction.leftAdjoint_preservesColimits
  have hColimPush : PreservesFiniteColimits (Scheme.Modules.pushforward T.isoSpec.inv) :=
    inferInstance
  have hAddPush : (Scheme.Modules.pushforward T.isoSpec.inv).Additive := inferInstance
  exact hS.map_of_exact (tilde.functor Γ(T, ⊤) ⋙ Scheme.Modules.pushforward T.isoSpec.inv)

/-- Transport a short exact sequence on `W.toScheme.Modules` whose ends match `𝒪_W` and
`restrictFunctor W.ι` along `(j_W)_!` to a short exact sequence on `Y.Modules`. -/
theorem shortExact_jShriek_of_restrict {Y : Scheme.{u}} (W : Y.Opens)
    (F : Y.Modules)
    (S : ShortComplex W.toScheme.Modules) (hS : S.ShortExact)
    (h1 : S.X₁ = SheafOfModules.unit W.toScheme.ringCatSheaf)
    (h2 : S.X₂ = SheafOfModules.unit W.toScheme.ringCatSheaf)
    (h3 : S.X₃ = (Scheme.Modules.restrictFunctor W.ι).obj F) :
    ∃ S' : ShortComplex (SheafOfModules.{u} Y.ringCatSheaf),
      S'.ShortExact ∧
      S'.X₁ = (ExtensionByZeroModules.jShriek W Y.ringCatSheaf).obj
        (SheafOfModules.unit (ExtensionByZeroModules.resRing W Y.ringCatSheaf)) ∧
      S'.X₂ = (ExtensionByZeroModules.jShriek W Y.ringCatSheaf).obj
        (SheafOfModules.unit (ExtensionByZeroModules.resRing W Y.ringCatSheaf)) ∧
      S'.X₃ = (ExtensionByZeroModules.jShriek W Y.ringCatSheaf).obj
        ((ExtensionByZeroModules.jStar W Y.ringCatSheaf).obj F) := by
  let S_res : ShortComplex (SheafOfModules.{u} (ExtensionByZeroModules.resRing W Y.ringCatSheaf)) :=
    S
  have hS_res : S_res.ShortExact := hS
  refine ⟨S_res.map (ExtensionByZeroModules.jShriek W Y.ringCatSheaf),
    ExtensionByZeroModules.shortExact_map_jShriek W Y.ringCatSheaf S_res hS_res, ?_, ?_, ?_⟩
  · exact congrArg ((ExtensionByZeroModules.jShriek W Y.ringCatSheaf).obj) h1
  · exact congrArg ((ExtensionByZeroModules.jShriek W Y.ringCatSheaf).obj) h2
  · have hr := congrArg ((ExtensionByZeroModules.jShriek W Y.ringCatSheaf).obj) h3
    rw [← jStar_eq_restrictFunctor Y W] at hr
    exact hr

/-- On a standard-smooth affine chart `W ≤ cov ⁻¹ᵁ V` of `𝒟.C_A`, there exists a short exact
sequence `0 → (j_W)_! 𝒪_W → (j_W)_! 𝒪_W → (j_W)_! (j_W^* Ω_{C_A/D_A}) → 0`. -/
theorem affine_jShriek_cotangent_shortExact {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} {π : CurveCover k C D} {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [Algebra k A] {aug : A →ₐ[k] k} (𝒟 : DeformationOver π aug)
    {V : (constCurve D A).toScheme.Opens} (hV : IsAffineOpen V)
    {W : 𝒟.C_A.toScheme.Opens} (hW : IsAffineOpen W)
    (hWV : W ≤ 𝒟.cover.toHom ⁻¹ᵁ V) (hneW : Nonempty W)
    (hstdV : RingHom.IsStandardSmoothOfRelativeDimension 1
      (@algebraMap A Γ((constCurve D A).toScheme, V) _ _
        (relSmoothCurveSectionAlgebra (constCurve D A) V)))
    (hstdW : RingHom.IsStandardSmoothOfRelativeDimension 1
      (@algebraMap A Γ(𝒟.C_A.toScheme, W) _ _ (relSmoothCurveSectionAlgebra 𝒟.C_A W))) :
    ∃ S : ShortComplex (SheafOfModules.{u} 𝒟.C_A.toScheme.ringCatSheaf),
      S.ShortExact ∧
      S.X₁ = (ExtensionByZeroModules.jShriek W 𝒟.C_A.toScheme.ringCatSheaf).obj
        (SheafOfModules.unit (ExtensionByZeroModules.resRing W 𝒟.C_A.toScheme.ringCatSheaf)) ∧
      S.X₂ = (ExtensionByZeroModules.jShriek W 𝒟.C_A.toScheme.ringCatSheaf).obj
        (SheafOfModules.unit (ExtensionByZeroModules.resRing W 𝒟.C_A.toScheme.ringCatSheaf)) ∧
      S.X₃ = (ExtensionByZeroModules.jShriek W 𝒟.C_A.toScheme.ringCatSheaf).obj
        ((ExtensionByZeroModules.jStar W 𝒟.C_A.toScheme.ringCatSheaf).obj
          (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
            𝒟.cover.toHom.toLRSHom.toShHom)) := by
  let f := 𝒟.cover.toHom
  let B : Type u := Γ((constCurve D A).toScheme, V)
  let R : Type u := Γ(𝒟.C_A.toScheme, W)
  have hAffW : IsAffine W.toScheme := hW
  let R' : Type u := Γ(W.toScheme, ⊤)
  let instAB : Algebra A B := relSmoothCurveSectionAlgebra (constCurve D A) V
  let instAR : Algebra A R := relSmoothCurveSectionAlgebra 𝒟.C_A W
  let instBR : Algebra B R := Stacks.Smooth.algebraAppLE f hWV
  have instTower : IsScalarTower A B R := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    change ((Scheme.ΓSpecIso (.of A)).inv ≫ 𝒟.C_A.str.appLE ⊤ W le_top).hom a =
      (f.appLE V W hWV).hom
        (((Scheme.ΓSpecIso (.of A)).inv ≫ (constCurve D A).str.appLE ⊤ V le_top).hom a)
    have hcomp : (constCurve D A).str.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top _).ge) ≫
        f.appLE V W hWV = 𝒟.C_A.str.appLE ⊤ W le_top := by
      rw [Scheme.Hom.appLE_comp_appLE]
      exact appLE_congr_hom 𝒟.cover.over _ le_top
    rw [← hcomp]
    rfl
  obtain ⟨⟨z0, hz0⟩⟩ := hneW
  have hnt_stR : Nontrivial (𝒟.C_A.toScheme.presheaf.stalk z0) := inferInstance
  have hntR : Nontrivial R :=
    RingHom.domain_nontrivial (𝒟.C_A.toScheme.presheaf.germ W z0 hz0).hom
  have hnt_stB : Nontrivial ((constCurve D A).toScheme.presheaf.stalk (f.base z0)) :=
    inferInstance
  have hntB : Nontrivial B :=
    RingHom.domain_nontrivial
      ((constCurve D A).toScheme.presheaf.germ V (f.base z0) (hWV hz0)).hom
  obtain ⟨-, -, -, -, ⟨eB⟩⟩ := smooth_flat_lci_of_standardSmoothOne hstdV
  obtain ⟨-, -, -, -, ⟨eR⟩⟩ := smooth_flat_lci_of_standardSmoothOne hstdW
  have htop : W.ι.appLE W ⊤ W.ι_preimage_self.ge = W.topIso.inv := by
    erw [Scheme.ofRestrict_appLE]
    change 𝒟.C_A.toScheme.presheaf.map _ = 𝒟.C_A.toScheme.presheaf.map _
    congr 1
  let eRing : R ≃+* R' :=
    RingEquiv.ofBijective (W.ι.appLE W ⊤ W.ι_preimage_self.ge).hom (by
      rw [htop]
      exact W.topIso.symm.commRingCatIsoToRingEquiv.bijective)
  let instAlgRR' : Algebra R R' := Stacks.Smooth.algebraAppLE W.ι W.ι_preimage_self.ge
  have hinj_mb : Function.Injective (@kaehlerMapBaseChangeRel A B R _ _ _ instAB instAR instBR
      instTower) :=
    kaehlerMapBaseChange_injective_of_affineStandard 𝒟 hV hW hWV ⟨⟨z0, hz0⟩⟩ hstdV hstdW
  obtain ⟨f', p0, hcomp0, hS0⟩ := @affineStandard_module_shortExact A B R R' _ _ _ _
    instAB instAR instBR instTower instAlgRR' eRing (fun _ => rfl) eB eR hinj_mb
  let P : W.toScheme.Modules := Stacks.Smooth.pullbackCotangentSheaf f W.ι
  have hP_qc : P.IsQuasicoherent :=
    Stacks.Smooth.isQuasicoherent_pullbackCotangentSheaf_opens f hV hW hWV
  let Q := (Scheme.Modules.pushforward W.toScheme.isoSpec.hom).obj P
  have hQ_qc : Q.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffinePushforward.isQuasicoherent_pushforward_of_isIso
      W.toScheme.isoSpec P
  let Mspec : ModuleCat.{u} Γ(W.toScheme, ⊤) := moduleSpecΓFunctor.obj Q
  let eMspec : Mspec ≃ₗ[R'] (R' ⊗[R] @KaehlerDifferential B R _ _ instBR) :=
    (AlgebraicGeometry.specΓSectionsEquiv W.toScheme P).trans
      (Stacks.Smooth.cotangentComparisonEquiv f W.ι hV hW hWV W.ι_preimage_self.ge).symm
  let eMspecIso : ModuleCat.of R' (R' ⊗[R] @KaehlerDifferential B R _ _ instBR) ≅ Mspec :=
    eMspec.symm.toModuleIso
  let SMod : ShortComplex (ModuleCat.{u} R') := ShortComplex.mk f' p0 hcomp0
  have hSMod : SMod.ShortExact := hS0
  let TildePush : ModuleCat.{u} Γ(W.toScheme, ⊤) ⥤ W.toScheme.Modules :=
    tilde.functor Γ(W.toScheme, ⊤) ⋙ Scheme.Modules.pushforward W.toScheme.isoSpec.inv
  have hSTilde : (SMod.map TildePush).ShortExact :=
    shortExact_map_tildePush (T := W.toScheme) hSMod
  let e12 : SheafOfModules.unit W.toScheme.ringCatSheaf ≅
      TildePush.obj (ModuleCat.of Γ(W.toScheme, ⊤) Γ(W.toScheme, ⊤)) :=
    (specModulesUnitIso W.toScheme).symm
  have hIsoQ : IsIso (Scheme.Modules.fromTildeΓ Q) :=
    (isQuasicoherent_iff_isIso_fromTildeΓ Q).mp hQ_qc
  let eQ : TildePush.obj SMod.X₃ ≅ P :=
    TildePush.mapIso eMspecIso ≪≫
      (Scheme.Modules.pushforward W.toScheme.isoSpec.inv).mapIso
        (@asIso _ _ _ _ (Scheme.Modules.fromTildeΓ Q) hIsoQ) ≪≫
      Stacks.Modules.pushforwardIsoSpecCompIso.app P
  let ePRestr : P ≅ (Scheme.Modules.restrictFunctor W.ι).obj (Stacks.Smooth.cotangentSheaf f) :=
    ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app (Stacks.Smooth.cotangentSheaf f)).symm
  have hSW := shortExact_of_isos hSTilde e12 e12 (eQ ≪≫ ePRestr)
  have hres := shortExact_jShriek_of_restrict W (Stacks.Smooth.cotangentSheaf f) _ hSW rfl rfl rfl
  rw [Stacks.Smooth.cotangentSheaf_eq f] at hres
  exact hres

end AffineChartShortExact

end SimplyBranched.Deformation
