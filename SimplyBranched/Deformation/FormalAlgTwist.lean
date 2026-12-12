/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.Deformation.Cotangent
public import SimplyBranched.Deformation.Definitions
public import SimplyBranched.Deformation.FormalTrunc
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHom
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.AffineBaseChangeLocality.GlobalSectionsAffineCase
public import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
public import StacksFrontier.AlgebraicGeometry.AffineMorphismCohomology.Normalized
public import StacksFrontier.AlgebraicGeometry.AmpleCohomologicalCriterion.Sections
public import StacksFrontier.AlgebraicGeometry.AmpleGlobalGeneration.Twist
public import StacksFrontier.AlgebraicGeometry.AmpleLocalGeneration.FromExtension
public import StacksFrontier.AlgebraicGeometry.AmplePullback.Basic
public import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Basic
public import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Quasicoherent
public import StacksFrontier.AlgebraicGeometry.Cohomology.Cech.AffineVanishing
public import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.AbelianCategory
public import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.QcohUniversalDeltaFunctor
public import StacksFrontier.AlgebraicGeometry.Cohomology.LocallyNoetherian.Coherent
public import StacksFrontier.AlgebraicGeometry.FiniteDirectImageCoherent.Basic
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.SpecTarget
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.BaseChange
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
public import StacksFrontier.AlgebraicGeometry.HProjective.Basic
public import StacksFrontier.AlgebraicGeometry.HProjectiveProper.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.FreeSheafMatrix
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentBaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
public import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso
public import StacksFrontier.AlgebraicGeometry.ProjNoetherian.Basic
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
public import StacksFrontier.AlgebraicGeometry.ProjTwistFunctor.Basic
public import StacksFrontier.AlgebraicGeometry.ProjTwistMono.Assembly
public import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.CechCohomologyIso
public import StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.ModelComparison
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.SerreComputation
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.SerreFiniteness
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.CechComparison
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.CechDegreewise
public import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedConnected
public import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.DenseSmoothOpen

/-!
# Serre vanishing, compatible twist presentations, and flat base change on curves

1. Closed-immersion projection formula and twists `𝒪(d)` on `Proj (polyGrading R n)`.
2. Serre finiteness and vanishing for coherent sheaves on `D` given `IsHProjective D.str`.
3. Compatible finite twist presentations `𝒪(-m₂)^{r₂} → 𝒪(-m₁)^{r₁} ↠ G → 0` with `H¹`-vanishing.
4. Flat base change `R ⊗[k] Γ(G, ⊤) ≃ₗ[R] Γ(p^* G, ⊤)` for quasi-coherent modules on `D`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

/-! ### Closed-immersion projection formula, twists on `Proj`, and Serre vanishing -/

section SerreVanishingCurve

open Stacks.SheafOfModules.Tensor
open Stacks.SheafOfModules.TensorStalkRingedSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Abelian sheaf-of-modules tensor product on a scheme `X`, matching `Stacks.SheafOfModules.Tensor`. -/
abbrev schemeTensor {X : Scheme.{u}} (F G : X.Modules) : X.Modules :=
  ((sheafTensor.{u, u, u, u, u} ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj F).obj G

theorem closedImmersion_pushforward_tensor_smul_eq_zero {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (G : Z.Modules) (H : X.Modules)
    (U : X.Opens) (a : Γ(X, U)) (ha : (i.app U).hom a = 0)
    (m : Γ(schemeTensor ((Scheme.Modules.pushforward i).obj G) H, U)) :
    a • m = 0 := by
  let F₁ : SheafOfModules.{u} (structureSheafRing X.toRingedSpace) :=
    (Scheme.Modules.pushforward i).obj G
  let H₁ : SheafOfModules.{u} (structureSheafRing X.toRingedSpace) := H
  let M₁ : SheafOfModules.{u} (structureSheafRing X.toRingedSpace) :=
    ((sheafTensor ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj F₁).obj H₁
  let m₁ : M₁.val.obj (op U) := m
  let a₀ : (structureSheafRing X.toRingedSpace).obj.obj (op U) := a
  change a₀ • m₁ = 0
  have hgerm : ∀ x : X, ∀ hx : x ∈ U, grpGerm X.toRingedSpace M₁.val x U hx (a₀ • m₁) = 0 := by
    intro x hx
    rw [stalkModule_germ_smul]
    let e := tensorStalkIso X.toRingedSpace x F₁ H₁
    apply e.injective
    rw [e.map_smul, map_zero]
    let r₀ : ringStalk X.toRingedSpace x := ringGerm X.toRingedSpace x U hx a
    have hr₀_kill : ∀ g : grpStalk X.toRingedSpace F₁.val x, r₀ • g = 0 := by
      intro g
      obtain ⟨V, hVU, hxV, g₀, rfl⟩ :=
        TopCat.Presheaf.exists_le_germ_eq F₁.val.presheaf g hx
      let g₁ : F₁.val.obj (op V) := g₀
      have hres_r : r₀ = ringGerm X.toRingedSpace x V hxV
          ((X.presheaf.map (homOfLE hVU).op).hom a) :=
        (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hVU) x hxV a).symm
      rw [hres_r]
      change (ringGerm X.toRingedSpace x V hxV) ((X.presheaf.map (homOfLE hVU).op).hom a) •
        grpGerm X.toRingedSpace F₁.val x V hxV g₁ = 0
      rw [← stalkModule_germ_smul]
      have hkill : (X.presheaf.map (homOfLE hVU).op).hom a • g₁ = 0 := by
        have hnat := congrArg (fun φ : Γ(X, U) ⟶ Γ(Z, i ⁻¹ᵁ V) => φ.hom a)
          (i.naturality (homOfLE hVU).op)
        change ((X.presheaf.map (homOfLE hVU).op ≫ i.app V).hom a) =
          ((i.app U ≫ Z.presheaf.map (homOfLE (Scheme.Hom.preimage_mono i hVU)).op).hom a) at hnat
        have hiV : (i.app V).hom ((X.presheaf.map (homOfLE hVU).op).hom a) = 0 := by
          change (X.presheaf.map (homOfLE hVU).op ≫ i.app V).hom a = 0
          rw [hnat]
          change (Z.presheaf.map (homOfLE (Scheme.Hom.preimage_mono i hVU)).op).hom
            ((i.app U).hom a) = 0
          rw [ha, map_zero]
        let rZ : Z.ringCatSheaf.obj.obj (op (i ⁻¹ᵁ V)) :=
          (i.app V).hom ((X.presheaf.map (homOfLE hVU).op).hom a)
        have hrZ : rZ = 0 := hiV
        let gZ : G.val.obj (op (i ⁻¹ᵁ V)) := g₁
        change rZ • gZ = (0 : G.val.obj (op (i ⁻¹ᵁ V)))
        rw [hrZ, zero_smul]
      rw [hkill, map_zero]
    have hkill_tensor : ∀ t : grpStalk X.toRingedSpace F₁.val x ⊗[ringStalk X.toRingedSpace x]
          grpStalk X.toRingedSpace H₁.val x, r₀ • t = 0 := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul g h =>
        rw [TensorProduct.smul_tmul', hr₀_kill g, TensorProduct.zero_tmul]
      | add t₁ t₂ h₁ h₂ =>
        rw [smul_add, h₁, h₂, add_zero]
    exact hkill_tensor _
  let Fsh : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨M₁.val.presheaf, M₁.isSheaf⟩
  have hloc : ∀ x : U, ∃ (W : X.Opens) (_ : x.1 ∈ W) (iW : W ⟶ U),
      M₁.val.presheaf.map iW.op (a₀ • m₁) = 0 := by
    intro x
    have hx := hgerm x.1 x.2
    have hx' : (TopCat.Presheaf.germ M₁.val.presheaf U x.1 x.2) (a₀ • m₁) =
        (TopCat.Presheaf.germ M₁.val.presheaf U x.1 x.2) 0 := by
      change grpGerm X.toRingedSpace M₁.val x.1 U x.2 (a₀ • m₁) =
        grpGerm X.toRingedSpace M₁.val x.1 U x.2 0
      rw [hx, map_zero]
    obtain ⟨W, hxW, iW, _, heq⟩ := TopCat.Presheaf.germ_eq M₁.val.presheaf x.1 x.2 x.2 (a₀ • m₁) 0 hx'
    refine ⟨W, hxW, iW, ?_⟩
    rw [heq, map_zero]
  choose W hxW iW hW0 using hloc
  change (a₀ • m₁ : Fsh.obj.obj (op U)) = 0
  refine TopCat.Sheaf.eq_of_locally_eq' Fsh W U iW (fun y hy => ?_) (a₀ • m₁) 0 (fun x => ?_)
  · exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
  · change M₁.val.presheaf.map (iW x).op (a₀ • m₁) = M₁.val.presheaf.map (iW x).op 0
    rw [hW0 x, map_zero]

/-- **Projection formula for a closed immersion**: `(i_* G) ⊗ H ≅ i_* (G ⊗ i^* H)`. -/
def closedImmersion_projectionFormula {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (G : Z.Modules) (H : X.Modules) :
    schemeTensor ((Scheme.Modules.pushforward i).obj G) H ≅
      (Scheme.Modules.pushforward i).obj
        (schemeTensor G ((Scheme.Modules.pullback i).obj H)) := by
  let M : X.Modules := schemeTensor ((Scheme.Modules.pushforward i).obj G) H
  have hunit : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) :=
    Stacks.ClosedImmersion.isIso_unit_app_of_smul_eq_zero i M
      (closedImmersion_pushforward_tensor_smul_eq_zero i G H)
  let e1 : M ≅ (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M) :=
    asIso ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M)
  let compIso := ((Stacks.RingedSpace.comparisonBifunctorIso i.toLRSHom.toShHom).app
    ((Scheme.Modules.pushforward i).obj G, H))
  have _ : (Scheme.Modules.pushforward i).Full := Stacks.ClosedImmersion.full_pushforward i
  have _ : (Scheme.Modules.pushforward i).Faithful := Stacks.ClosedImmersion.faithful_pushforward i
  have _ : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction i).counit.app G) :=
    inferInstance
  let eCounit : (Scheme.Modules.pullback i).obj ((Scheme.Modules.pushforward i).obj G) ≅ G :=
    asIso ((Scheme.Modules.pullbackPushforwardAdjunction i).counit.app G)
  let eTen : (Scheme.Modules.pullback i).obj M ≅
      schemeTensor G ((Scheme.Modules.pullback i).obj H) :=
    compIso ≪≫ ((Functor.uncurry.obj (sheafTensor ⟨Z.toRingedSpace.presheaf,
      Z.toRingedSpace.IsSheaf⟩)).mapIso (Iso.prod eCounit (Iso.refl _)))
  exact e1 ≪≫ (Scheme.Modules.pushforward i).mapIso eTen

/-- Multiplication helper on sections of `𝒪(a)` and `𝒪(b)` over an open `U` of `Proj 𝒮`. -/
def twistMulSection {R : Type u} [CommRing R] (n : ℕ) (a b : ℤ)
    (U : (Opens (ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)))ᵒᵖ)
    (u : (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) a).val.obj U)
    (v : (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) b).val.obj U) :
    (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (a + b)).val.obj U :=
  let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  ⟨fun x => u.1 x * v.1 x, by
    intro x
    obtain ⟨V, hxV, iV, k, m, s, hm, hs, hns, hau⟩ := u.2 x
    obtain ⟨W, hxW, iW, l, p, t, hp, ht, hnt, hbv⟩ := v.2 x
    refine ⟨V ⊓ W, ⟨hxV, hxW⟩, Opens.infLELeft _ _ ≫ iV,
      k + l, m * p, s * t, ?_, SetLike.mul_mem_graded hs ht,
      fun y => y.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem
        (hns (Opens.infLELeft V W y)) (hnt (Opens.infLERight V W y)), fun y => ?_⟩
    · change m * p ∈ integerGrading 𝒮 (((k + l : ℕ) : ℤ) + (a + b))
      rw [twistGrading_apply, integerGrading] at hm hp
      split_ifs at hm with hka
      · have hm' : m ∈ 𝒮 ((k : ℤ) + a).toNat := (mem_homogeneousSubmodule 𝒮 _ _).mp hm
        split_ifs at hp with hlb
        · have hp' : p ∈ 𝒮 ((l : ℤ) + b).toNat := (mem_homogeneousSubmodule 𝒮 _ _).mp hp
          have hpos : 0 ≤ ((k + l : ℕ) : ℤ) + (a + b) := by omega
          have hdeg : (((k + l : ℕ) : ℤ) + (a + b)).toNat =
              ((k : ℤ) + a).toNat + ((l : ℤ) + b).toNat := by omega
          rw [integerGrading]
          split_ifs
          rw [mem_homogeneousSubmodule, hdeg]
          exact SetLike.mul_mem_graded hm' hp'
        · have hp0 : p = 0 := hp
          simp [hp0]
      · have hm0 : m = 0 := hm
        simp [hm0]
    · have hau' : u.1 (iV (Opens.infLELeft V W y)) =
          LocalizedModule.mk m ⟨s, hns (Opens.infLELeft V W y)⟩ :=
        hau (Opens.infLELeft V W y)
      have hbv' : v.1 (iW (Opens.infLERight V W y)) =
          LocalizedModule.mk p ⟨t, hnt (Opens.infLERight V W y)⟩ :=
        hbv (Opens.infLERight V W y)
      exact (congrArg₂ (· * ·) hau' hbv').trans LocalizedModule.mk_mul_mk⟩

/-- Presheaf multiplication morphism `(𝒪(a)).val ⊗ (𝒪(b)).val ⟶ (𝒪(a + b)).val` on `Proj 𝒜`. -/
def twistMulPresheaf {R : Type u} [CommRing R] (n : ℕ) (a b : ℤ) :
    let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
    let 𝒪 := ProjectiveSpectrum.Proj.structureSheaf 𝒮
    PresheafOfModules.tensorObj (O := 𝒪.obj)
      (twistingSheaf 𝒮 a).val (twistingSheaf 𝒮 b).val ⟶
      (twistingSheaf 𝒮 (a + b)).val := by
  let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  let 𝒪 := ProjectiveSpectrum.Proj.structureSheaf 𝒮
  let φ : ∀ U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ,
      (PresheafOfModules.tensorObj (O := 𝒪.obj)
        (twistingSheaf 𝒮 a).val (twistingSheaf 𝒮 b).val).obj U ⟶
        (twistingSheaf 𝒮 (a + b)).val.obj U := fun U => by
    let R_U := 𝒪.obj.obj U
    let M₁ : ModuleCat.{u} R_U := (twistingSheaf 𝒮 a).val.obj U
    let M₂ : ModuleCat.{u} R_U := (twistingSheaf 𝒮 b).val.obj U
    let M₃ : ModuleCat.{u} R_U := (twistingSheaf 𝒮 (a + b)).val.obj U
    exact ModuleCat.MonoidalCategory.tensorLift (M₁ := M₁) (M₂ := M₂) (M₃ := M₃)
      (twistMulSection n a b U)
      (fun u₁ u₂ v => Subtype.ext (funext fun x => add_mul _ _ _))
      (fun r u v => Subtype.ext (funext fun x => by
        change (HomogeneousLocalization.val (r.1 x) • u.1 x) * v.1 x =
          HomogeneousLocalization.val (r.1 x) • (u.1 x * v.1 x)
        rw [smul_eq_mul, smul_eq_mul, mul_assoc]))
      (fun u v₁ v₂ => Subtype.ext (funext fun x => mul_add _ _ _))
      (fun r u v => Subtype.ext (funext fun x => by
        change u.1 x * (HomogeneousLocalization.val (r.1 x) • v.1 x) =
          HomogeneousLocalization.val (r.1 x) • (u.1 x * v.1 x)
        rw [smul_eq_mul, smul_eq_mul, mul_left_comm]))
  refine
    { app := φ
      naturality := fun {U V} f => by
        let R_U := 𝒪.obj.obj U
        let M₁ : ModuleCat.{u} R_U := (twistingSheaf 𝒮 a).val.obj U
        let M₂ : ModuleCat.{u} R_U := (twistingSheaf 𝒮 b).val.obj U
        let M₃ : ModuleCat.{u} R_U := (ModuleCat.restrictScalars (𝒪.obj.map f).hom).obj
          ((twistingSheaf 𝒮 (a + b)).val.obj V)
        refine ModuleCat.MonoidalCategory.tensor_ext (M₁ := M₁) (M₂ := M₂) (M₃ := M₃) fun u v => ?_
        exact Subtype.ext (funext fun x => rfl) }

/-- Multiplication morphism `𝒪(a) ⊗ 𝒪(b) ⟶ 𝒪(a + b)` on `Proj (polyGrading R n)`. -/
def twistMulHom {R : Type u} [CommRing R] (n : ℕ) (a b : ℤ) :
    schemeTensor (X := AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) a)
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) b) ⟶
      twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (a + b) :=
  let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  let 𝒪 : TopCat.Sheaf CommRingCat.{u} (ProjectiveSpectrum.top 𝒮) :=
    ProjectiveSpectrum.Proj.structureSheaf 𝒮
  ((sheafificationAdjunction 𝒪).homEquiv
    (PresheafOfModules.tensorObj (O := 𝒪.obj)
      (twistingSheaf 𝒮 a).val (twistingSheaf 𝒮 b).val)
    (twistingSheaf 𝒮 (a + b))).symm (twistMulPresheaf n a b)

/-- `twistMulHom` is an isomorphism for all integers `a b : ℤ`. -/
theorem isIso_twistMulHom {R : Type u} [CommRing R] (n : ℕ) (a b : ℤ) :
    IsIso (twistMulHom (R := R) n a b) := by
  let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  let P := AlgebraicGeometry.Proj 𝒮
  let 𝒪 : TopCat.Sheaf CommRingCat.{u} (ProjectiveSpectrum.top 𝒮) :=
    ProjectiveSpectrum.Proj.structureSheaf 𝒮
  let M : P.Modules := schemeTensor (X := P) (twistingSheaf 𝒮 a) (twistingSheaf 𝒮 b)
  let N : P.Modules := twistingSheaf 𝒮 (a + b)
  have _ : Stacks.SheafOfModules.IsInvertible P.toRingedSpace.presheaf P.ringCatSheaf.2
      (twistingSheaf 𝒮 a) :=
    Stacks.PowerFamilyBridge.instIsInvertible P.toRingedSpace.presheaf P.ringCatSheaf.2
      (twistingSheaf 𝒮 a)
  have _ : Stacks.SheafOfModules.IsInvertible P.toRingedSpace.presheaf P.ringCatSheaf.2
      (twistingSheaf 𝒮 b) :=
    Stacks.PowerFamilyBridge.instIsInvertible P.toRingedSpace.presheaf P.ringCatSheaf.2
      (twistingSheaf 𝒮 b)
  have _ : Stacks.SheafOfModules.IsInvertible P.toRingedSpace.presheaf P.ringCatSheaf.2 N :=
    Stacks.PowerFamilyBridge.instIsInvertible P.toRingedSpace.presheaf P.ringCatSheaf.2
      (twistingSheaf 𝒮 (a + b))
  have _ : Stacks.SheafOfModules.IsInvertible P.toRingedSpace.presheaf P.ringCatSheaf.2 M :=
    Stacks.SheafOfModules.isInvertible_tensorSheaf P.toRingedSpace.presheaf P.ringCatSheaf.2 _ _
  obtain ⟨VM, hVM, tM⟩ :=
    Stacks.SheafRankOne.exists_cover_trivialization_of_isInvertible
      (X := P.toRingedSpace) P.ringCatSheaf.2 M
  obtain ⟨VN, hVN, tN⟩ :=
    Stacks.SheafRankOne.exists_cover_trivialization_of_isInvertible
      (X := P.toRingedSpace) P.ringCatSheaf.2 N
  refine Stacks.AlgebraicGeometry.ProjTwistMono.isIso_of_locallySurjective_of_trivializations
    (M := M) (N := N) (twistMulHom (R := R) n a b) ?_ fun x => ?_
  · intro U w x hx
    have hcover : (⊤ : (Opens P)) = ⨆ i : Fin (n + 1), Proj.basicOpen 𝒮 (MvPolynomial.X i) :=
      (Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top R n).symm
    have hx_cov : x ∈ ⨆ i : Fin (n + 1), Proj.basicOpen 𝒮 (MvPolynomial.X i) := by
      rw [← hcover]
      trivial
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hx_cov
    obtain ⟨V₀, hxV₀, iV₀, k, m, s, hm, hs, hns, hwV₀⟩ := w.2 ⟨x, hx⟩
    let W : Opens (ProjectiveSpectrum.top 𝒮) := V₀ ⊓ Proj.basicOpen 𝒮 (MvPolynomial.X i)
    have hWV₀ : W ≤ V₀ := inf_le_left
    have hW_X : W ≤ Proj.basicOpen 𝒮 (MvPolynomial.X i) := inf_le_right
    have hWU : W ≤ U := hWV₀.trans (leOfHom iV₀)
    have hxW : x ∈ W := ⟨hxV₀, hxi⟩
    let p₀ : ℕ := (-b).toNat
    let q₀ : ℕ := ((p₀ : ℤ) + b).toNat
    have hpq : ((p₀ : ℤ) + b) = q₀ := by
      dsimp [p₀, q₀]
      omega
    have hXi_hom : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ∈ 𝒮 1 :=
      MvPolynomial.isHomogeneous_X R i
    have hp₀_hom : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ^ p₀ ∈ 𝒮 p₀ := by
      simpa using SetLike.pow_mem_graded p₀ hXi_hom
    have hq₀_hom : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ^ q₀ ∈ 𝒮 q₀ := by
      simpa using SetLike.pow_mem_graded q₀ hXi_hom
    have hXi_notMem : ∀ y : W, (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ∉
        y.1.asHomogeneousIdeal := fun y =>
      (Proj.mem_basicOpen 𝒮 _ _).mp (hW_X y.2)
    have hXip_notMem : ∀ y : W, ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ^ p₀) ∉
        y.1.asHomogeneousIdeal := fun y =>
      (Ideal.primeCompl y.1.asHomogeneousIdeal.toIdeal (hp := y.1.isPrime)).pow_mem
        (hXi_notMem y) p₀
    have hXiq_notMem : ∀ y : W, ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ^ q₀) ∉
        y.1.asHomogeneousIdeal := fun y =>
      (Ideal.primeCompl y.1.asHomogeneousIdeal.toIdeal (hp := y.1.isPrime)).pow_mem
        (hXi_notMem y) q₀
    let v : (twistingSheaf 𝒮 b).val.obj (op W) :=
      ⟨fun y => LocalizedModule.mk (MvPolynomial.X i ^ q₀) ⟨MvPolynomial.X i ^ p₀, hXip_notMem y⟩,
        fun y => ⟨W, y.2, 𝟙 _, p₀, MvPolynomial.X i ^ q₀, MvPolynomial.X i ^ p₀,
          by
            change MvPolynomial.X i ^ q₀ ∈ integerGrading 𝒮 ((p₀ : ℤ) + b)
            rw [hpq, integerGrading_natCast, mem_homogeneousSubmodule]
            exact hq₀_hom,
          hp₀_hom, hXip_notMem, fun _ => rfl⟩⟩
    let u : (twistingSheaf 𝒮 a).val.obj (op W) :=
      ⟨fun y => LocalizedModule.mk (m * MvPolynomial.X i ^ p₀)
          ⟨s * MvPolynomial.X i ^ q₀,
            (Ideal.primeCompl y.1.asHomogeneousIdeal.toIdeal (hp := y.1.isPrime)).mul_mem
              (hns ⟨y.1, hWV₀ y.2⟩) (hXiq_notMem y)⟩,
        fun y => ⟨W, y.2, 𝟙 _, k + q₀, m * MvPolynomial.X i ^ p₀, s * MvPolynomial.X i ^ q₀,
          by
            change m * MvPolynomial.X i ^ p₀ ∈ integerGrading 𝒮 (((k + q₀ : ℕ) : ℤ) + a)
            rw [twistGrading_apply, integerGrading] at hm
            split_ifs at hm with hka
            · have hm' : m ∈ 𝒮 ((k : ℤ) + a + b).toNat := by
                have hm0 := (mem_homogeneousSubmodule 𝒮 _ _).mp hm
                have hkn : ((k : ℤ) + (a + b)).toNat = ((k : ℤ) + a + b).toNat := by ring_nf
                rwa [← hkn]
              have hpos : 0 ≤ ((k + q₀ : ℕ) : ℤ) + a := by omega
              have hdeg : (((k + q₀ : ℕ) : ℤ) + a).toNat =
                  ((k : ℤ) + a + b).toNat + p₀ := by omega
              rw [integerGrading]
              split_ifs
              rw [mem_homogeneousSubmodule, hdeg]
              exact SetLike.mul_mem_graded hm' hp₀_hom
            · have hm0 : m = 0 := hm
              simp [hm0],
          SetLike.mul_mem_graded hs hq₀_hom,
          fun z => (Ideal.primeCompl z.1.asHomogeneousIdeal.toIdeal (hp := z.1.isPrime)).mul_mem
            (hns ⟨z.1, hWV₀ z.2⟩) (hXiq_notMem z),
          fun _ => rfl⟩⟩
    let R_W := 𝒪.obj.obj (op W)
    let u' : ModuleCat.{u} R_W := (twistingSheaf 𝒮 a).val.obj (op W)
    let v' : ModuleCat.{u} R_W := (twistingSheaf 𝒮 b).val.obj (op W)
    let uv : (PresheafOfModules.tensorObj (O := 𝒪.obj)
        (twistingSheaf 𝒮 a).val (twistingSheaf 𝒮 b).val).obj (op W) :=
      @TensorProduct.tmul R_W _ u' v' u'.isAddCommGroup.toAddCommMonoid
        v'.isAddCommGroup.toAddCommMonoid u'.isModule v'.isModule u v
    let t : Γ(M, W) :=
      toTensorSheafSection P.toRingedSpace (twistingSheaf 𝒮 a) (twistingSheaf 𝒮 b) (op W) uv
    refine ⟨W, hWU, t, ?_, hxW⟩
    have hadj := (sheafificationAdjunction 𝒪).homEquiv_unit
      (PresheafOfModules.tensorObj (O := 𝒪.obj)
        (twistingSheaf 𝒮 a).val (twistingSheaf 𝒮 b).val)
      (twistingSheaf 𝒮 (a + b)) (twistMulHom (R := R) n a b)
    have hunit : (sheafificationAdjunction 𝒪).homEquiv
        (PresheafOfModules.tensorObj (O := 𝒪.obj)
          (twistingSheaf 𝒮 a).val (twistingSheaf 𝒮 b).val)
        (twistingSheaf 𝒮 (a + b)) (twistMulHom (R := R) n a b) =
        twistMulPresheaf (R := R) n a b :=
      Equiv.apply_symm_apply _ _
    have htri : ((twistMulHom (R := R) n a b).val.app (op W)).hom t =
        ((twistMulPresheaf (R := R) n a b).app (op W)).hom uv :=
      congrArg (fun α => (PresheafOfModules.Hom.app α (op W)).hom uv) (hadj.symm.trans hunit)
    change ((twistMulHom (R := R) n a b).val.app (op W)).hom t = _
    rw [htri]
    refine Subtype.ext (funext fun y => ?_)
    have hw' : w.1 ⟨y.1, hWU y.2⟩ = LocalizedModule.mk m ⟨s, hns ⟨y.1, hWV₀ y.2⟩⟩ :=
      hwV₀ ⟨y.1, hWV₀ y.2⟩
    refine Eq.trans ?_ hw'.symm
    change u.1 y * v.1 y = LocalizedModule.mk m ⟨s, hns ⟨y.1, hWV₀ y.2⟩⟩
    change LocalizedModule.mk (m * MvPolynomial.X i ^ p₀) _ *
        LocalizedModule.mk (MvPolynomial.X i ^ q₀) _ = LocalizedModule.mk m _
    refine LocalizedModule.mk_mul_mk.trans (LocalizedModule.mk_eq.mpr ⟨1, ?_⟩)
    change (1 : MvPolynomial (Fin (n + 1)) R) •
        ((s : MvPolynomial (Fin (n + 1)) R) • (m * MvPolynomial.X i ^ p₀ * MvPolynomial.X i ^ q₀)) =
      (1 : MvPolynomial (Fin (n + 1)) R) •
        (((s * MvPolynomial.X i ^ q₀) * MvPolynomial.X i ^ p₀) • m)
    simp only [smul_eq_mul]
    ring
  · obtain ⟨y, hy⟩ := Opens.mem_iSup.mp (hVM ▸ (Opens.mem_top x))
    obtain ⟨z, hz⟩ := Opens.mem_iSup.mp (hVN ▸ (Opens.mem_top x))
    exact ⟨VM y ⊓ VN z, ⟨hy, hz⟩,
      ⟨(tM y).some.comp (homOfLE inf_le_left)⟩, ⟨(tN z).some.comp (homOfLE inf_le_right)⟩⟩

/-- Helper defining `𝒪_{Proj 𝒜} ⟶ 𝒪_{Proj 𝒜}(0)` natively in `SheafOfModules (projRingSheaf 𝒮)`. -/
def unitToTwistZeroSh {R : Type u} [CommRing R] (n : ℕ) :
    SheafOfModules.unit (Stacks.AlgebraicGeometry.ProjTwistFunctor.projRingSheaf
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) ⟶
      twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) 0 :=
  let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  let Rsh := Stacks.AlgebraicGeometry.ProjTwistFunctor.projRingSheaf 𝒮
  { val :=
      { app := fun U =>
          let R_U := Rsh.obj.obj U
          let M₀ : ModuleCat.{u} R_U := (SheafOfModules.unit Rsh).val.obj U
          let N₀ : ModuleCat.{u} R_U := (twistingSheaf 𝒮 0).val.obj U
          let l : M₀ →ₗ[R_U] N₀ :=
            { toAddHom :=
                { toFun := fun r =>
                    let r' : (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj.obj U := r
                    ⟨fun x => HomogeneousLocalization.val (r'.1 x), by
                      intro x
                      obtain ⟨V, hxV, iV, k, a, b, hb, hr⟩ := r'.2 x
                      refine ⟨V, hxV, iV, k, a.1, b.1, ?_, b.2, hb, fun y => ?_⟩
                      · have hk0 : (k : ℤ) + 0 = (k : ℤ) := Int.add_zero k
                        rw [twistGrading_apply, hk0, integerGrading_natCast, mem_homogeneousSubmodule]
                        exact a.2
                      · exact congrArg HomogeneousLocalization.val (hr y)⟩
                  map_add' := fun _ _ =>
                    Subtype.ext (funext fun _ => HomogeneousLocalization.val_add _ _) }
              map_smul' := fun r s => Subtype.ext (funext fun x => by
                let r' : (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj.obj U := r
                let s' : (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj.obj U := s
                change HomogeneousLocalization.val ((r' * s').1 x) =
                  HomogeneousLocalization.val (r'.1 x) • HomogeneousLocalization.val (s'.1 x)
                rw [smul_eq_mul, ← HomogeneousLocalization.val_mul]
                rfl) }
          ModuleCat.homEquiv.symm l
        naturality := fun _ =>
          ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext (funext fun _ => rfl)) } }

/-- Canonical morphism `𝒪_{Proj 𝒜} ⟶ 𝒪_{Proj 𝒜}(0)` sending a section to its pointwise value. -/
def unitToTwistZero {R : Type u} [CommRing R] (n : ℕ) :
    SheafOfModules.unit
        (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatSheaf ⟶
      twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) 0 :=
  unitToTwistZeroSh n

/-- `unitToTwistZero` is an isomorphism `𝒪_{Proj 𝒜} ≅ 𝒪_{Proj 𝒜}(0)`. -/
theorem isIso_unitToTwistZero {R : Type u} [CommRing R] (n : ℕ) :
    IsIso (unitToTwistZero (R := R) n) := by
  let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  let P := AlgebraicGeometry.Proj 𝒮
  let M : P.Modules := SheafOfModules.unit P.ringCatSheaf
  let N : P.Modules := twistingSheaf 𝒮 0
  have _ : Stacks.SheafOfModules.IsInvertible P.toRingedSpace.presheaf P.ringCatSheaf.2 M :=
    Stacks.SheafOfModules.isInvertible_unit _ _
  have _ : Stacks.SheafOfModules.IsInvertible P.toRingedSpace.presheaf P.ringCatSheaf.2 N :=
    Stacks.PowerFamilyBridge.instIsInvertible P.toRingedSpace.presheaf P.ringCatSheaf.2
      (twistingSheaf 𝒮 0)
  obtain ⟨VM, hVM, tM⟩ :=
    Stacks.SheafRankOne.exists_cover_trivialization_of_isInvertible
      (X := P.toRingedSpace) P.ringCatSheaf.2 M
  obtain ⟨VN, hVN, tN⟩ :=
    Stacks.SheafRankOne.exists_cover_trivialization_of_isInvertible
      (X := P.toRingedSpace) P.ringCatSheaf.2 N
  refine Stacks.AlgebraicGeometry.ProjTwistMono.isIso_of_locallySurjective_of_trivializations
    (M := M) (N := N) (unitToTwistZero (R := R) n) ?_ fun x => ?_
  · intro U w x hx
    obtain ⟨V, hxV, iV, k, m, s, hm, hs, hns, hwV⟩ := w.2 ⟨x, hx⟩
    have hm' : m ∈ 𝒮 k := by
      have hk0 : (k : ℤ) + 0 = (k : ℤ) := Int.add_zero k
      rw [twistGrading_apply, hk0, integerGrading_natCast, mem_homogeneousSubmodule] at hm
      exact hm
    let r : (SheafOfModules.unit P.ringCatSheaf).val.obj (op V) :=
      ⟨fun y => HomogeneousLocalization.mk ⟨k, ⟨m, hm'⟩, ⟨s, hs⟩, hns y⟩,
        fun y => ⟨V, y.2, 𝟙 _, k, ⟨m, hm'⟩, ⟨s, hs⟩, hns, fun _ => rfl⟩⟩
    refine ⟨V, leOfHom iV, r, ?_, hxV⟩
    refine Subtype.ext (funext fun y => ?_)
    have hw' : w.1 (iV y) = LocalizedModule.mk m ⟨s, hns y⟩ := hwV y
    change (((unitToTwistZero (R := R) n).val.app (op V)).hom r).1 y = w.1 (iV y)
    exact hw'.symm
  · obtain ⟨y, hy⟩ := Opens.mem_iSup.mp (hVM ▸ (Opens.mem_top x))
    obtain ⟨z, hz⟩ := Opens.mem_iSup.mp (hVN ▸ (Opens.mem_top x))
    exact ⟨VM y ⊓ VN z, ⟨hy, hz⟩,
      ⟨(tM y).some.comp (homOfLE inf_le_left)⟩, ⟨(tN z).some.comp (homOfLE inf_le_right)⟩⟩

/-- `𝒪(d) ⊗ 𝒪(1) ≅ 𝒪(d + 1)` on `Proj (polyGrading R n)`. -/
def twistSuccIso {R : Type u} [CommRing R] (n : ℕ) (d : ℤ) :
    schemeTensor (X := AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d)
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) 1) ≅
      twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (d + 1) :=
  have _ : IsIso (twistMulHom (R := R) n d 1) := isIso_twistMulHom n d 1
  asIso (twistMulHom (R := R) n d 1)

/-- Transport an isomorphism along `- ⊗ L` in `X.Modules` using invertibility of `L`. -/
def cancelTensorRightIso {X : Scheme.{u}} (L : X.Modules)
    [Stacks.SheafOfModules.IsInvertible X.toRingedSpace.presheaf X.ringCatSheaf.2 L]
    {M N : X.Modules} (e : schemeTensor M L ≅ schemeTensor N L) : M ≅ N :=
  let tens := (sheafTensor.{u, u, u, u, u}
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj L
  have _ : tens.IsEquivalence :=
    Stacks.ProjTwistFunctor.isEquivalence_tensorRightFunctor_of_isInvertible
      X.toRingedSpace.presheaf X.ringCatSheaf.2 L
  let eSh : @CategoryTheory.Iso (SheafOfModules.{u} _) SheafOfModules.instCategory
      (tens.obj M) (tens.obj N) := ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  let res := Functor.preimageIso tens eSh
  ⟨res.hom, res.inv, res.hom_inv_id, res.inv_hom_id⟩

/-- Functoriality of `schemeTensor` on `X.Modules` with explicit universe pins. -/
def schemeTensorMapIso {X : Scheme.{u}} {F F' G G' : X.Modules}
    (eF : F ≅ F') (eG : G ≅ G') :
    schemeTensor F G ≅ schemeTensor F' G' :=
  let T := sheafTensor.{u, u, u, u, u} ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩
  let isoL := (T.flip.obj G).mapIso ⟨eF.hom, eF.inv, eF.hom_inv_id, eF.inv_hom_id⟩
  let isoR := (T.obj F').mapIso ⟨eG.hom, eG.inv, eG.hom_inv_id, eG.inv_hom_id⟩
  let iso := isoL.trans isoR
  ⟨iso.hom, iso.inv, iso.hom_inv_id, iso.inv_hom_id⟩

/-- Helper for `tensorPowModule_twistingSheaf_iso` at non-negative integers. -/
def tensorPowModule_twistingSheaf_nat {R : Type u} [CommRing R] (n : ℕ) :
    ∀ m : ℕ,
      Stacks.Ample.tensorPowModule
          (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
          (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) 1) (m : ℤ) ≅
        twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (m : ℤ)
  | 0 =>
    (Stacks.Ample.tensorPowModuleZeroIso _ _) ≪≫
      @asIso _ _ _ _ (unitToTwistZero (R := R) n) (isIso_unitToTwistZero n)
  | m + 1 =>
    let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
    let P := AlgebraicGeometry.Proj 𝒮
    let L : P.Modules := twistingSheaf 𝒮 1
    let ih := tensorPowModule_twistingSheaf_nat n m
    let eOne := Stacks.Ample.tensorPowModuleOneIso P L
    let eAdd := (Stacks.Ample.tensorPowModuleAddIso P L (m : ℤ) 1).symm
    eqToIso (congrArg (Stacks.Ample.tensorPowModule P L) (Nat.cast_succ m)) ≪≫
      eAdd ≪≫ schemeTensorMapIso ih eOne ≪≫ twistSuccIso (R := R) n (m : ℤ) ≪≫
      eqToIso (congrArg (twistingSheaf 𝒮) (Nat.cast_succ m).symm)

/-- Helper for `tensorPowModule_twistingSheaf_iso` at negative integers. -/
def tensorPowModule_twistingSheaf_neg {R : Type u} [CommRing R] (n : ℕ) :
    ∀ m : ℕ,
      Stacks.Ample.tensorPowModule
          (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
          (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) 1)
          (Int.negSucc m) ≅
        twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (Int.negSucc m)
  | 0 =>
    let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
    let P := AlgebraicGeometry.Proj 𝒮
    let L : P.Modules := twistingSheaf 𝒮 1
    have _ : Stacks.SheafOfModules.IsInvertible P.toRingedSpace.presheaf P.ringCatSheaf.2 L :=
      Stacks.PowerFamilyBridge.instIsInvertible P.toRingedSpace.presheaf P.ringCatSheaf.2
        (twistingSheaf 𝒮 1)
    let ih := tensorPowModule_twistingSheaf_nat n 0
    let eOne := Stacks.Ample.tensorPowModuleOneIso P L
    have hadd : Int.negSucc 0 + 1 = ((0 : ℕ) : ℤ) := by omega
    cancelTensorRightIso L <|
      schemeTensorMapIso (Iso.refl _) eOne.symm ≪≫
      (Stacks.Ample.tensorPowModuleAddIso P L (Int.negSucc 0) 1) ≪≫
      eqToIso (congrArg (Stacks.Ample.tensorPowModule P L) hadd) ≪≫
      ih ≪≫ eqToIso (congrArg (twistingSheaf 𝒮) hadd.symm) ≪≫
      (twistSuccIso (R := R) n (Int.negSucc 0)).symm
  | m + 1 =>
    let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
    let P := AlgebraicGeometry.Proj 𝒮
    let L : P.Modules := twistingSheaf 𝒮 1
    have _ : Stacks.SheafOfModules.IsInvertible P.toRingedSpace.presheaf P.ringCatSheaf.2 L :=
      Stacks.PowerFamilyBridge.instIsInvertible P.toRingedSpace.presheaf P.ringCatSheaf.2
        (twistingSheaf 𝒮 1)
    let ih := tensorPowModule_twistingSheaf_neg n m
    let eOne := Stacks.Ample.tensorPowModuleOneIso P L
    have hadd : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
    cancelTensorRightIso L <|
      schemeTensorMapIso (Iso.refl _) eOne.symm ≪≫
      (Stacks.Ample.tensorPowModuleAddIso P L (Int.negSucc (m + 1)) 1) ≪≫
      eqToIso (congrArg (Stacks.Ample.tensorPowModule P L) hadd) ≪≫
      ih ≪≫ eqToIso (congrArg (twistingSheaf 𝒮) hadd.symm) ≪≫
      (twistSuccIso (R := R) n (Int.negSucc (m + 1))).symm

/-- `tensorPowModule (Proj 𝒮) (𝒪(1)) d ≅ 𝒪(d)` for every integer `d : ℤ`. -/
def tensorPowModule_twistingSheaf_iso {R : Type u} [CommRing R] (n : ℕ) :
    ∀ d : ℤ,
      Stacks.Ample.tensorPowModule
          (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
          (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) 1) d ≅
        twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d
  | Int.ofNat m => tensorPowModule_twistingSheaf_nat n m
  | Int.negSucc m => tensorPowModule_twistingSheaf_neg n m

/-! ### Embedded projective model of `D` and Serre finiteness & vanishing -/

/-- A `SmoothCurve k` is geometrically reduced over `k`. -/
theorem smoothCurve_geometricallyReduced {k : Type u} [Field k] (D : SmoothCurve k) :
    GeometricallyReduced D.str := by
  have _ : IsReduced D.toScheme := smoothCurve_isReduced D
  refine (AlgebraicGeometry.geometricallyReduced_iff_exists_dense_open_smooth D.str).mpr
    ⟨⊤, dense_univ, ?_⟩
  have hsm : Smooth D.str := inferInstance
  have hiso : Smooth ((⊤ : D.toScheme.Opens).ι) := inferInstance
  exact MorphismProperty.comp_mem (@Smooth) _ _ hiso hsm

/-- A `SmoothCurve k` is never affine. -/
theorem not_isAffine_smoothCurve {k : Type u} [Field k] (D : SmoothCurve k) :
    ¬ IsAffine D.toScheme := by
  intro haff
  have _ : GeometricallyReduced D.str := smoothCurve_geometricallyReduced D
  have hiso_app : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appTop) :=
    Stacks.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper k D.str
  have heq : D.toScheme.toSpecΓ ≫ Spec.map D.str.appTop ≫ (Spec (.of k)).isoSpec.inv = D.str := by
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
  have hiso_str : IsIso D.str := by
    have _ : IsIso D.toScheme.toSpecΓ := inferInstance
    have heq_app : D.str.appTop =
        (Scheme.ΓSpecIso (.of k)).hom ≫ ((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appTop) := by
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have _ : IsIso D.str.appTop := by
      rw [heq_app]
      infer_instance
    have _ : IsIso (Spec.map D.str.appTop) := inferInstance
    rw [← heq]
    infer_instance
  have _ : SmoothOfRelativeDimension 0 D.str := inferInstance
  have hne : Nonempty D.toScheme := (inferInstance : ConnectedSpace D.toScheme).toNonempty
  obtain ⟨x⟩ := hne
  have h01 := AlgebraicGeometry.SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension
    (n := 1) (m := 0) D.str x
  omega

/-- Finite biproducts exist in `X.Modules` because `X.Modules` is preadditive with finite
products. -/
instance schemeModulesHasFiniteBiproducts (X : Scheme.{u}) : HasFiniteBiproducts X.Modules :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- Embedding dimension `n = m + 1 > 0` for `D : SmoothCurve k` given an `H`-projective
embedding. -/
def projEmbedDimSucc {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) : ℕ :=
  let n := Classical.choose hproj
  n - 1

/-- Any `H`-projective closed immersion of a `SmoothCurve k` into `ℙⁿ_k` has `n = m + 1`. -/
theorem projEmbedDim_eq_succ {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) :
    Classical.choose hproj = projEmbedDimSucc D hproj + 1 := by
  let n := Classical.choose hproj
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · exfalso
    obtain ⟨i₀, hi₀, _⟩ := Classical.choose_spec hproj
    have _ : IsClosedImmersion i₀ := hi₀
    have _ : IsIso (Stacks.AlgebraicGeometry.ProjPolyChart.projCompare k n) :=
      Stacks.AlgebraicGeometry.ProjBaseChange.isIso_projCompare k n
    let ι₀ : D.toScheme ⟶
        AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
      i₀ ≫ (asIso (Stacks.AlgebraicGeometry.ProjPolyChart.projCompare k n)).inv
    have _ : IsClosedImmersion ι₀ := inferInstance
    let P0 := AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) k)
    have htop : Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) k)
        (MvPolynomial.X 0) = ⊤ := by
      have hs := Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top k 0
      rw [← hs]
      exact (ciSup_unique :
        (⨆ j : Fin 1,
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 1) k) (MvPolynomial.X j)) =
          _).symm
    have haffTop : IsAffineOpen (⊤ : P0.Opens) := by
      rw [← htop]
      exact Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X k 0) one_pos
    have haffP0 : IsAffine P0 := isAffine_of_isAffineOpen_top P0 haffTop
    have _ : IsAffine (AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) := by
      rw [show n = 0 from hn0]
      exact haffP0
    have haffD : IsAffine D.toScheme := isAffine_of_isAffineHom ι₀
    exact not_isAffine_smoothCurve D haffD
  · change n = n - 1 + 1
    omega

/-- Ambient projective space `Proj k[T₀, ..., T_{m+1}]` for `D`. -/
abbrev projAmbient {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) : Scheme.{u} :=
  AlgebraicGeometry.Proj
    (MvPolynomial.homogeneousSubmodule (Fin (projEmbedDimSucc D hproj + 1 + 1)) k)

/-- Closed immersion `D ⟶ Proj k[T₀, ..., T_{m+1}]` over `Spec k`. -/
def projEmbed {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) :
    D.toScheme ⟶ projAmbient D hproj :=
  let n := Classical.choose hproj
  let i₀ : D.toScheme ⟶ projectiveSpaceOver n (Spec (.of k)) :=
    Classical.choose (Classical.choose_spec hproj)
  let _ : IsIso (Stacks.AlgebraicGeometry.ProjPolyChart.projCompare k n) :=
    Stacks.AlgebraicGeometry.ProjBaseChange.isIso_projCompare k n
  let eqP : AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≅
      projAmbient D hproj :=
    eqToIso (congrArg (fun d => AlgebraicGeometry.Proj
      (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k)) (projEmbedDim_eq_succ D hproj))
  i₀ ≫ (asIso (Stacks.AlgebraicGeometry.ProjPolyChart.projCompare k n)).inv ≫ eqP.hom

instance isClosedImmersion_projEmbed {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) :
    IsClosedImmersion (projEmbed D hproj) := by
  dsimp [projEmbed]
  have _ : IsClosedImmersion (Classical.choose (Classical.choose_spec hproj)) :=
    (Classical.choose_spec (Classical.choose_spec hproj)).1
  have _ : IsIso (Stacks.AlgebraicGeometry.ProjPolyChart.projCompare k
      (Classical.choose hproj)) :=
    Stacks.AlgebraicGeometry.ProjBaseChange.isIso_projCompare k (Classical.choose hproj)
  infer_instance

/-- Pullback of `𝒪(d)` to `D.toScheme`, denoted `𝒪_D(d)`. -/
def twistBase {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) (d : ℤ) : D.toScheme.Modules :=
  (Scheme.Modules.pullback (projEmbed D hproj)).obj
    (twistingSheaf (MvPolynomial.homogeneousSubmodule
      (Fin (projEmbedDimSucc D hproj + 1 + 1)) k) d)

/-- `𝒪_D(d)` is invertible on `D`. -/
instance isInvertibleModule_twistBase {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) (d : ℤ) :
    Stacks.Ample.IsInvertibleModule D.toScheme (twistBase D hproj d) :=
  Stacks.InvertiblePullback.isInvertibleModule_pullback (projEmbed D hproj)
    (twistingSheaf _ d)

/-- `𝒪_D(1)` is ample on `D`. -/
theorem isAmple_twistBase_one {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) :
    Stacks.Ample.IsAmple D.toScheme (twistBase D hproj 1) :=
  Stacks.AmplePullback.isAmple_modulePullback_of_isAffineHom (projEmbed D hproj) _
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k (projEmbedDimSucc D hproj + 1))

/-- `𝒪_X(d)` pulled back along a morphism `ι : X ⟶ Proj k[T₀, ..., T_{m+1}]`. -/
abbrev pullbackTwist {k : Type u} [Field k] (X : Scheme.{u}) (m : ℕ)
    (ι : X ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k))
    (d : ℤ) : X.Modules :=
  (Scheme.Modules.pullback ι).obj
    (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k) d)

/-- `𝒪_X(d)` is invertible for any `ι : X ⟶ Proj`. -/
instance isInvertibleModule_pullbackTwist {k : Type u} [Field k] (X : Scheme.{u}) (m : ℕ)
    (ι : X ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k))
    (d : ℤ) :
    Stacks.Ample.IsInvertibleModule X (pullbackTwist X m ι d) :=
  Stacks.InvertiblePullback.isInvertibleModule_pullback ι (twistingSheaf _ d)

/-- Tensor product of twists along `ι : X ⟶ Proj`: `𝒪_X(a) ⊗ 𝒪_X(b) ≅ 𝒪_X(a + b)`. -/
def pullbackTwistTensorIso {k : Type u} [Field k] (X : Scheme.{u}) (m : ℕ)
    (ι : X ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k))
    (a b : ℤ) :
    schemeTensor (pullbackTwist X m ι a) (pullbackTwist X m ι b) ≅ pullbackTwist X m ι (a + b) :=
  let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k
  let P := AlgebraicGeometry.Proj 𝒮
  let A : P.Modules := twistingSheaf 𝒮 a
  let B : P.Modules := twistingSheaf 𝒮 b
  let _ : IsIso (twistMulHom (R := k) (m + 1) a b) := isIso_twistMulHom _ a b
  let c := ((Stacks.RingedSpace.comparisonBifunctorIso ι.toLRSHom.toShHom).app (A, B)).symm
  let compIso : schemeTensor (pullbackTwist X m ι a) (pullbackTwist X m ι b) ≅
      (Scheme.Modules.pullback ι).obj (schemeTensor A B) :=
    ⟨c.hom, c.inv, c.hom_inv_id, c.inv_hom_id⟩
  let eMulSch := asIso (twistMulHom (R := k) (m + 1) a b)
  let eMul : schemeTensor A B ≅ (twistingSheaf 𝒮 (a + b) : P.Modules) :=
    ⟨eMulSch.hom, eMulSch.inv, eMulSch.hom_inv_id, eMulSch.inv_hom_id⟩
  compIso ≪≫ (Scheme.Modules.pullback ι).mapIso eMul

/-- Helper for `tensorPowModule_pullbackTwist_iso` at non-negative integers. -/
def tensorPowModule_pullbackTwist_nat {k : Type u} [Field k] (X : Scheme.{u}) (m : ℕ)
    (ι : X ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k)) :
    ∀ r : ℕ, Stacks.Ample.tensorPowModule X (pullbackTwist X m ι 1) (r : ℤ) ≅
      pullbackTwist X m ι (r : ℤ)
  | 0 =>
    (Stacks.Ample.tensorPowModuleZeroIso _ _) ≪≫
      (Stacks.AlgebraicGeometry.ProjTwistMono.pullbackObjUnitIso ι).symm ≪≫
      (Scheme.Modules.pullback ι).mapIso
        (@asIso _ _ _ _ (unitToTwistZero (R := k) (m + 1)) (isIso_unitToTwistZero (m + 1)))
  | r + 1 =>
    let L := pullbackTwist X m ι 1
    let ih := tensorPowModule_pullbackTwist_nat X m ι r
    let eOne := Stacks.Ample.tensorPowModuleOneIso X L
    let eAdd := (Stacks.Ample.tensorPowModuleAddIso X L (r : ℤ) 1).symm
    eqToIso (congrArg (Stacks.Ample.tensorPowModule X L) (Nat.cast_succ r)) ≪≫
      eAdd ≪≫ schemeTensorMapIso ih eOne ≪≫ pullbackTwistTensorIso X m ι (r : ℤ) 1 ≪≫
      eqToIso (congrArg (pullbackTwist X m ι) (Nat.cast_succ r).symm)

/-- Helper for `tensorPowModule_pullbackTwist_iso` at negative integers. -/
def tensorPowModule_pullbackTwist_neg {k : Type u} [Field k] (X : Scheme.{u}) (m : ℕ)
    (ι : X ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k)) :
    ∀ r : ℕ, Stacks.Ample.tensorPowModule X (pullbackTwist X m ι 1) (Int.negSucc r) ≅
      pullbackTwist X m ι (Int.negSucc r)
  | 0 =>
    let L := pullbackTwist X m ι 1
    have _ : Stacks.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
        X.ringCatSheaf.2 L :=
      Stacks.PowerFamilyBridge.instIsInvertible X.toRingedSpace.presheaf
        X.ringCatSheaf.2 L
    let ih := tensorPowModule_pullbackTwist_nat X m ι 0
    let eOne := Stacks.Ample.tensorPowModuleOneIso X L
    have hadd : Int.negSucc 0 + 1 = ((0 : ℕ) : ℤ) := by omega
    cancelTensorRightIso L <|
      schemeTensorMapIso (Iso.refl _) eOne.symm ≪≫
      (Stacks.Ample.tensorPowModuleAddIso X L (Int.negSucc 0) 1) ≪≫
      eqToIso (congrArg (Stacks.Ample.tensorPowModule X L) hadd) ≪≫
      ih ≪≫ eqToIso (congrArg (pullbackTwist X m ι) hadd.symm) ≪≫
      (pullbackTwistTensorIso X m ι (Int.negSucc 0) 1).symm
  | r + 1 =>
    let L := pullbackTwist X m ι 1
    have _ : Stacks.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
        X.ringCatSheaf.2 L :=
      Stacks.PowerFamilyBridge.instIsInvertible X.toRingedSpace.presheaf
        X.ringCatSheaf.2 L
    let ih := tensorPowModule_pullbackTwist_neg X m ι r
    let eOne := Stacks.Ample.tensorPowModuleOneIso X L
    have hadd : Int.negSucc (r + 1) + 1 = Int.negSucc r := by omega
    cancelTensorRightIso L <|
      schemeTensorMapIso (Iso.refl _) eOne.symm ≪≫
      (Stacks.Ample.tensorPowModuleAddIso X L (Int.negSucc (r + 1)) 1) ≪≫
      eqToIso (congrArg (Stacks.Ample.tensorPowModule X L) hadd) ≪≫
      ih ≪≫ eqToIso (congrArg (pullbackTwist X m ι) hadd.symm) ≪≫
      (pullbackTwistTensorIso X m ι (Int.negSucc (r + 1)) 1).symm

/-- `tensorPowModule X (pullbackTwist X m ι 1) d ≅ pullbackTwist X m ι d` for every `d : ℤ`. -/
def tensorPowModule_pullbackTwist_iso {k : Type u} [Field k] (X : Scheme.{u}) (m : ℕ)
    (ι : X ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k)) :
    ∀ d : ℤ, Stacks.Ample.tensorPowModule X (pullbackTwist X m ι 1) d ≅
      pullbackTwist X m ι d
  | Int.ofNat r => tensorPowModule_pullbackTwist_nat X m ι r
  | Int.negSucc r => tensorPowModule_pullbackTwist_neg X m ι r

/-- Tensor product of twists on `D`: `twistBase D hproj a ⊗ twistBase D hproj b ≅ twistBase D hproj (a + b)`. -/
def twistBaseTensorIso {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) (a b : ℤ) :
    schemeTensor (twistBase D hproj a) (twistBase D hproj b) ≅ twistBase D hproj (a + b) :=
  pullbackTwistTensorIso D.toScheme (projEmbedDimSucc D hproj) (projEmbed D hproj) a b

/-- `tensorPowModule D (twistBase D hproj 1) d ≅ twistBase D hproj d` for every `d : ℤ`. -/
def tensorPowModule_twistBase_iso {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) (d : ℤ) :
    Stacks.Ample.tensorPowModule D.toScheme (twistBase D hproj 1) d ≅
      twistBase D hproj d :=
  tensorPowModule_pullbackTwist_iso D.toScheme (projEmbedDimSucc D hproj) (projEmbed D hproj) d

/-- Ambient projective space `Proj k[T₀, ..., T_{m+1}]` is locally Noetherian over any Noetherian ring. -/
theorem isLocallyNoetherian_proj_polyGrading (R : Type u) [CommRing R] [IsNoetherianRing R]
    (n : ℕ) :
    IsLocallyNoetherian
      (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) := by
  refine isLocallyNoetherian_of_affine_cover
    (S := fun i : Fin (n + 1) =>
      ⟨AlgebraicGeometry.Proj.basicOpen _ (MvPolynomial.X i),
        AlgebraicGeometry.Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X R i)
          Nat.one_pos⟩)
    ?_ (fun i => Stacks.ProjectiveChart.isNoetherianRing_sections i)
  exact Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top R n

private theorem eqToIso_proj_comp_projToSpecCoeff (k : Type u) [Field k] {n m : ℕ}
    (h : n = m) :
    (eqToIso (congrArg (fun d => AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k)) h)).hom ≫
      Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k m =
    Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k n := by
  subst h
  simp

/-- The closed immersion `projEmbed D hproj` lies over `Spec k` via `projToSpecCoeff`. -/
theorem projEmbed_comp_projToSpecCoeff {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) :
    projEmbed D hproj ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k
        (projEmbedDimSucc D hproj + 1) = D.str := by
  dsimp only [projEmbed]
  let n := Classical.choose hproj
  let i₀ : D.toScheme ⟶ projectiveSpaceOver n (Spec (.of k)) :=
    Classical.choose (Classical.choose_spec hproj)
  have hi₀_spec : i₀ ≫ (projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k)) = D.str :=
    (Classical.choose_spec (Classical.choose_spec hproj)).2
  have _ : IsIso (Stacks.AlgebraicGeometry.ProjPolyChart.projCompare k n) :=
    Stacks.AlgebraicGeometry.ProjBaseChange.isIso_projCompare k n
  have hcomp₁ := eqToIso_proj_comp_projToSpecCoeff k (projEmbedDim_eq_succ D hproj)
  have hcomp₂ : (asIso (Stacks.AlgebraicGeometry.ProjPolyChart.projCompare k n)).inv ≫
      Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k n =
      (projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k)) := by
    rw [Iso.inv_comp_eq]
    exact (Stacks.AlgebraicGeometry.ProjPolyChart.projCompare_fst k n).symm
  rw [Category.assoc, Category.assoc, hcomp₁, hcomp₂, hi₀_spec]

/-- Exactness helper in `ModuleCat k`: if `S.X₁ —f→ S.X₂ —g→ S.X₃` is exact and `S.X₁, S.X₃` are
finite `k`-modules, then `S.X₂` is a finite `k`-module. -/
theorem moduleFinite_middle_of_exact {k : Type u} [Field k]
    {S : ShortComplex (ModuleCat.{u} k)} (hS : S.Exact)
    [Module.Finite k S.X₁] [Module.Finite k S.X₃] : Module.Finite k S.X₂ := by
  have hker_eq : LinearMap.ker S.g.hom = LinearMap.range S.f.hom :=
    hS.moduleCat_range_eq_ker.symm
  have hfin_ker : Module.Finite k (LinearMap.ker S.g.hom) := by
    rw [hker_eq]
    exact Module.Finite.range S.f.hom
  have hfin_quot : Module.Finite k (S.X₂ ⧸ LinearMap.ker S.g.hom) := by
    let e : (S.X₂ ⧸ LinearMap.ker S.g.hom) ≃ₗ[k] LinearMap.range S.g.hom :=
      S.g.hom.quotKerEquivRange
    have _ : Module.Finite k (LinearMap.range S.g.hom) :=
      IsNoetherian.iff_fg.mp inferInstance
    exact Module.Finite.equiv e.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker S.g.hom)

/-- An additive functor into `ModuleCat k` preserves `Module.Finite` across a finite bilimit
indexed by `Fin r`. -/
theorem moduleFinite_of_isBilimit {k : Type u} [Field k] {C : Type*} [Category C]
    [Preadditive C] (G : C ⥤ ModuleCat.{u} k) [G.Additive] {r : ℕ}
    {X : Fin r → C} (b : Bicone X) (hb : b.IsBilimit)
    (hX : ∀ i, Module.Finite k (G.obj (X i))) : Module.Finite k (G.obj b.pt) := by
  have hbilim := Limits.isBilimitOfPreserves G hb
  let φ : ((i : Fin r) → G.obj (X i)) →ₗ[k] G.obj b.pt :=
    { toFun := fun f => ∑ i : Fin r, (G.map (b.ι i)).hom (f i)
      map_add' := fun f g => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun s f => by
        simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum] }
  have hsurj : Function.Surjective φ := by
    intro y
    refine ⟨fun i => (G.map (b.π i)).hom y, ?_⟩
    dsimp [φ]
    have hcomp : ∀ i : Fin r, (G.map (b.ι i)).hom ((G.map (b.π i)).hom y) =
        ((G.map (b.π i) ≫ G.map (b.ι i)).hom y) := fun _ => rfl
    simp_rw [hcomp]
    have hsum : (∑ i : Fin r, (G.map (b.π i) ≫ G.map (b.ι i)).hom y) =
        (∑ i : Fin r, (G.map (b.π i) ≫ G.map (b.ι i))).hom y := by
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, ModuleCat.hom_add, LinearMap.add_apply, ih]
    have htot : (∑ j : Fin r, (G.mapBicone b).π j ≫ (G.mapBicone b).ι j) =
        𝟙 (G.mapBicone b).pt :=
      Limits.IsBilimit.total hbilim
    change (∑ i : Fin r, G.map (b.π i) ≫ G.map (b.ι i)) = 𝟙 (G.obj b.pt) at htot
    rw [hsum, htot]
    rfl
  exact Module.Finite.of_surjective φ hsurj

theorem isZero_Hgroup_twistingSheaf_nonneg {k : Type u} [Field k] (m : ℕ)
    {d : ℤ} (hd : 0 ≤ d) {q : ℕ} (hq : 0 < q) :
    IsZero (Hgroup
      (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k)).ringCatSheaf
      ⊤ q (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k) d)) := by
  let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k
  let P := AlgebraicGeometry.Proj 𝒮
  refine (Stacks.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
    P.ringCatSheaf ⊤ q _).mp ?_
  have hzero_rsc : IsZero ((ModuleCat.restrictScalars
      (Stacks.ProjectiveSpace.Cohomology.coeffScalar k (m + 1))).obj
      (((SheafOfModules.evaluation P.ringCatSheaf (op ⊤)).rightDerived q).obj
        (twistingSheaf 𝒮 d))) := by
    change IsZero (Stacks.ProjectiveSpace.Cohomology.twistCohomology k (m + 1) d q)
    by_cases hqm : q < m + 1
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      exact (Stacks.ProjectiveSpace.Cohomology.serreTwistCohomology k m d).vanishing q'
        (by omega)
    · by_cases hqe : q = m + 1
      · subst hqe
        have hneg : -d - (((m + 1 : ℕ) : ℤ) + 1) < 0 := by omega
        have hbot : Stacks.ProjectiveSpace.Cohomology.twistChart k (m + 1)
            (-d - (((m + 1 : ℕ) : ℤ) + 1)) (∅ : Set (Fin (m + 1 + 1))) = ⊥ :=
          Stacks.ProjectiveSpace.Cohomology.twistChart_eq_bot_of_neg (R := k) (m + 1) hneg
        refine ((Stacks.ProjectiveSpace.Cohomology.serreTwistCohomology k m d).degreeTop).isZero_iff.mpr ?_
        have _ : Subsingleton (↥(Stacks.ProjectiveSpace.Cohomology.twistChart k (m + 1)
            (-d - (((m + 1 : ℕ) : ℤ) + 1)) (∅ : Set (Fin (m + 1 + 1))))) := by
          rw [hbot]
          infer_instance
        have _ : Subsingleton (↥(Stacks.ProjectiveSpace.Cohomology.twistChart k (m + 1)
            (-d - (((m + 1 : ℕ) : ℤ) + 1)) (∅ : Set (Fin (m + 1 + 1)))) →ₗ[k] k) :=
          ⟨fun f g => LinearMap.ext fun x => by
            rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
        exact ModuleCat.isZero_of_subsingleton _
      · have hgt : m + 1 < q := by omega
        have hz_proj : IsZero (Hgroup P.ringCatSheaf ⊤ q (twistingSheaf 𝒮 d)) :=
          @Stacks.ProjectiveCohomology.isZero_Hgroup_proj_of_lt k _ (m + 1)
            (twistingSheaf 𝒮 d)
            (Stacks.SheafOfModules.Scheme.isQuasicoherent_of_isInvertible P (twistingSheaf 𝒮 d))
            q hgt
        have hz_rd := (Stacks.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
          P.ringCatSheaf ⊤ q _).mpr hz_proj
        have hsub_rd : Subsingleton ↑(((SheafOfModules.evaluation P.ringCatSheaf (op ⊤)).rightDerived q).obj
            (twistingSheaf 𝒮 d)) :=
          ModuleCat.isZero_iff_subsingleton.mp hz_rd
        exact ModuleCat.isZero_iff_subsingleton.mpr
          (show Subsingleton ↑((ModuleCat.restrictScalars
            (Stacks.ProjectiveSpace.Cohomology.coeffScalar k (m + 1))).obj _) from hsub_rd)
  have hsub : Subsingleton ↑((ModuleCat.restrictScalars
      (Stacks.ProjectiveSpace.Cohomology.coeffScalar k (m + 1))).obj
      (((SheafOfModules.evaluation P.ringCatSheaf (op ⊤)).rightDerived q).obj
        (twistingSheaf 𝒮 d))) :=
    ModuleCat.isZero_iff_subsingleton.mp hzero_rsc
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (show Subsingleton ↑(((SheafOfModules.evaluation P.ringCatSheaf (op ⊤)).rightDerived q).obj
      (twistingSheaf 𝒮 d)) from hsub)

/-- Every invertible module on a locally Noetherian scheme is coherent. -/
theorem isCoherent_of_isInvertible {X : Scheme.{u}} [IsLocallyNoetherian X]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] : L.IsCoherent := by
  obtain ⟨q, hfree, hrank⟩ :=
    (Stacks.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule
      X L).exists_isFiniteLocallyFreeOfRankData
  have _ : q.IsLocallyFreeData := hfree
  have hqc : L.IsQuasicoherent := q.quasiCoherentData.isQuasicoherent
  have hft : L.IsFiniteType :=
    SheafOfModules.IsFiniteType.mk
      ⟨q, ⟨fun i => ⟨Finite.of_equiv (Fin 1) (hrank i).some.symm⟩⟩⟩
  have hand : L.IsQuasicoherent ∧ L.IsFiniteType := ⟨hqc, hft⟩
  exact ((Stacks.AlgebraicGeometry.CoherentTFAE.coherent_tfae X L).out 2 1).mp hand

/-- Any finite direct sum of coherent modules on a locally Noetherian scheme is coherent. -/
theorem isCoherent_biproduct_fin {X : Scheme.{u}} [IsLocallyNoetherian X] {r : ℕ}
    (M : X.Modules) [M.IsCoherent] :
    (biproduct fun _ : Fin r => M).IsCoherent := by
  induction r with
  | zero =>
    let B0 : X.Modules := biproduct fun _ : Fin 0 => M
    have hz : IsZero B0 := by
      rw [IsZero.iff_id_eq_zero]
      exact (biproduct.isLimit _).hom_ext fun ⟨i⟩ => i.elim0
    have hz_sh : @IsZero (SheafOfModules.{u} X.ringCatSheaf) SheafOfModules.instCategory B0 :=
      (@Limits.IsZero.iff_id_eq_zero (SheafOfModules.{u} X.ringCatSheaf)
        SheafOfModules.instCategory _ B0).mpr (hz.eq_of_tgt (𝟙 B0) 0)
    have hcoh := Stacks.SheafOfModules.isCoherent_of_isZero hz_sh
    exact ⟨hcoh.isFiniteType, hcoh.kernel_isFiniteType⟩
  | succ r ih =>
    let B1 : X.Modules := biproduct fun _ : Fin (r + 1) => M
    let B0 : X.Modules := biproduct fun _ : Fin r => M
    let f : M ⟶ B1 := biproduct.ι (fun _ : Fin (r + 1) => M) 0
    let g : B1 ⟶ B0 := biproduct.lift fun j : Fin r =>
      biproduct.π (fun _ : Fin (r + 1) => M) j.succ
    have hfg : f ≫ g = 0 := by
      apply biproduct.hom_ext
      intro j
      simp [f, g, Ne.symm (Fin.succ_ne_zero j)]
    let S : ShortComplex X.Modules := ShortComplex.mk f g hfg
    let r_ret : B1 ⟶ M := biproduct.π (fun _ : Fin (r + 1) => M) 0
    let s_sec : B0 ⟶ B1 := biproduct.desc fun j : Fin r =>
      biproduct.ι (fun _ : Fin (r + 1) => M) j.succ
    let sp : S.Splitting :=
      { r := r_ret
        s := s_sec
        f_r := by simp [S, f, r_ret]
        s_g := by
          apply biproduct.hom_ext'
          intro j
          apply biproduct.hom_ext
          intro k
          dsimp [S, s_sec, g]
          rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id,
            biproduct.ι_π, biproduct.ι_π]
          by_cases hjk : j = k
          · subst hjk
            simp
          · simp [hjk, Fin.succ_inj]
        id := by
          apply biproduct.hom_ext'
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · rw [Preadditive.comp_add, Category.comp_id, ← Category.assoc]
            have h1 : biproduct.ι (fun _ : Fin (r + 1) => M) 0 ≫ r_ret = 𝟙 M :=
              biproduct.ι_π_self _ 0
            have h2 : biproduct.ι (fun _ : Fin (r + 1) => M) 0 ≫ g = 0 := by
              apply biproduct.hom_ext
              intro k
              simp [g, Ne.symm (Fin.succ_ne_zero k)]
            dsimp [S]
            rw [h1, Category.id_comp, reassoc_of% h2, Limits.zero_comp, add_zero]
          · rw [Preadditive.comp_add, Category.comp_id, ← Category.assoc]
            have h1 : biproduct.ι (fun _ : Fin (r + 1) => M) j.succ ≫ r_ret = 0 := by
              simp [r_ret, Fin.succ_ne_zero j]
            have h2 : biproduct.ι (fun _ : Fin (r + 1) => M) j.succ ≫ g =
                biproduct.ι (fun _ : Fin r => M) j := by
              apply biproduct.hom_ext
              intro k
              simp [g, biproduct.ι_π, Fin.succ_inj]
            dsimp [S]
            rw [h1, Limits.zero_comp, zero_add, ← Category.assoc, h2, biproduct.ι_desc] }
    let M_sh : SheafOfModules.{u} X.ringCatSheaf := M
    let B1_sh : SheafOfModules.{u} X.ringCatSheaf := B1
    let B0_sh : SheafOfModules.{u} X.ringCatSheaf := B0
    let f_sh : M_sh ⟶ B1_sh := f
    let g_sh : B1_sh ⟶ B0_sh := g
    let S_sh : ShortComplex (SheafOfModules.{u} X.ringCatSheaf) :=
      ShortComplex.mk f_sh g_sh hfg
    let sp_sh : S_sh.Splitting :=
      { r := (sp.r : B1_sh ⟶ M_sh)
        s := (sp.s : B0_sh ⟶ B1_sh)
        f_r := sp.f_r
        s_g := sp.s_g
        id := sp.id }
    have hM_coh : M.IsCoherent := inferInstance
    have hM_stacks : Stacks.SheafOfModules.IsCoherent M_sh :=
      ⟨hM_coh.isFiniteType, hM_coh.kernel_isFiniteType⟩
    have hB0_stacks : Stacks.SheafOfModules.IsCoherent B0_sh :=
      ⟨ih.isFiniteType, ih.kernel_isFiniteType⟩
    have hB1_stacks := Stacks.SheafOfModules.isCoherent_X₂_of_shortExact
      sp_sh.shortExact hM_stacks hB0_stacks
    exact ⟨hB1_stacks.isFiniteType, hB1_stacks.kernel_isFiniteType⟩

/-- The center of a finite biproduct bicone of a coherent module is coherent. -/
theorem isCoherent_of_isBilimit_fin {X : Scheme.{u}} [IsLocallyNoetherian X] {r : ℕ}
    (M : X.Modules) [M.IsCoherent]
    (b : Limits.Bicone (fun _ : Fin r => M)) (hb : b.IsBilimit) :
    b.pt.IsCoherent := by
  let P_mod : X.Modules := biproduct fun _ : Fin r => M
  let P_sh : SheafOfModules.{u} X.ringCatSheaf := P_mod
  have hP_coh : P_mod.IsCoherent := isCoherent_biproduct_fin M
  have hP_stacks : Stacks.SheafOfModules.IsCoherent P_sh :=
    ⟨hP_coh.isFiniteType, hP_coh.kernel_isFiniteType⟩
  let e : P_mod ≅ b.pt :=
    (biproduct.isLimit fun _ : Fin r => M).conePointUniqueUpToIso hb.isLimit
  have hB_stacks := (Stacks.SheafOfModules.coherentModules X.ringCatSheaf).prop_of_iso
    (⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩ : P_sh ≅ b.pt)
    hP_stacks
  exact ⟨hB_stacks.isFiniteType, hB_stacks.kernel_isFiniteType⟩

theorem exists_coherent_twist_bicone {k : Type u} [Field k] (m : ℕ)
    (F : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k)).Modules)
    [F.IsCoherent] :
    ∃ (c : ℤ) (r : ℕ)
      (b_fin : Bicone (fun _ : Fin r =>
        (Stacks.Ample.tensorPowModule
          (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k))
          (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k) 1)
          (-c) :
          (AlgebraicGeometry.Proj
            (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k)).Modules)))
      (_ : b_fin.IsBilimit) (p : b_fin.pt ⟶ F) (_ : Epi p)
      (_ : twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k) (-c) ≅
        Stacks.Ample.tensorPowModule
          (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k))
          (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k) 1) (-c)),
      b_fin.pt.IsCoherent := by
  let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k
  let P := AlgebraicGeometry.Proj 𝒮
  let L_P : P.Modules := twistingSheaf 𝒮 1
  have hL_P_amp : Stacks.Ample.IsAmple P L_P :=
    Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k (m + 1)
  have _ : IsLocallyNoetherian P := isLocallyNoetherian_proj_polyGrading k (m + 1)
  have _ : CompactSpace P :=
    QuasiCompact.compactSpace_of_compactSpace (AlgebraicGeometry.Proj.toSpecZero 𝒮)
  obtain ⟨hFqc, hFft⟩ :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F)
  obtain ⟨c, ι, hfin_ι, -, b, hb, p, hp⟩ :=
    (Stacks.AmpleLocalGeneration.quasiSeparatedSpace_and_exists_epi_biproduct_of_isAmple
      L_P hL_P_amp).2 F hFqc hFft
  have _ : Finite ι := hfin_ι
  obtain ⟨r, ⟨eι⟩⟩ := Finite.exists_equiv_fin ι
  let b_sh : Limits.Bicone (fun _ : ι => (Stacks.Ample.tensorPowModule P L_P (-c) : P.Modules)) :=
    ⟨b.pt, b.π, b.ι, b.ι_π⟩
  have hb_sh : b_sh.IsBilimit := ⟨hb.isLimit, hb.isColimit⟩
  let b_fin := b_sh.whisker eι.symm
  have hb_fin : b_fin.IsBilimit := (b_sh.whiskerIsBilimitIff eι.symm).symm hb_sh
  have hTwC : (twistingSheaf 𝒮 (-c) : P.Modules).IsCoherent :=
    isCoherent_of_isInvertible (X := P) (twistingSheaf 𝒮 (-c))
  let eTw := tensorPowModule_twistingSheaf_iso (R := k) (m + 1) (-c)
  have hPow_stacks := (Stacks.SheafOfModules.coherentModules P.ringCatSheaf).prop_of_iso
    (show (twistingSheaf 𝒮 (-c) : P.Modules) ≅ Stacks.Ample.tensorPowModule P L_P (-c) from
      ⟨eTw.inv, eTw.hom, eTw.inv_hom_id, eTw.hom_inv_id⟩)
    ⟨hTwC.isFiniteType, hTwC.kernel_isFiniteType⟩
  have _ : (Stacks.Ample.tensorPowModule P L_P (-c)).IsCoherent :=
    ⟨hPow_stacks.isFiniteType, hPow_stacks.kernel_isFiniteType⟩
  have hB_coh : b.pt.IsCoherent :=
    isCoherent_of_isBilimit_fin (Stacks.Ample.tensorPowModule P L_P (-c)) b_fin hb_fin
  exact ⟨c, r, b_fin, hb_fin, p, hp, eTw.symm, hB_coh⟩

end SerreVanishingCurve

end SimplyBranched.Deformation
