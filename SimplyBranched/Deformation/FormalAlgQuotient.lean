/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgAlgebraLift
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.QuotSMulTop
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankSections

/-!
# Affine-chart quotient identification and level-`n` kernel vanishing

This module relates sections of `cokernel (scalarEndModule M a₀)` over an affine open `W` of a
scheme `X` (for quasi-coherent `M`) to `QuotSMulTop (res a₀) Γ(M, W)`, and proves that on
`W_U := (constCurveToCurve D (PowerSeries k)) ⁻¹ᵁ U.1` (`U : D.affineOpens`):

* `cokernelScalarEndSectionsEquivQuotSMulTop`: `QuotSMulTop a_W Γ(M, W.1) ≃ₗ[Γ(X, W.1)]
  Γ(cokernel (scalarEndModule M a₀), W.1)` intertwining `Submodule.Quotient.mk` and `cokernel.π`.
* `formalModuleLevelSectionHom` & `formalModuleLevelSectionMap`: the canonical level-`n`
  reduction maps out of `formalModule D hproj sys` onto the cover pushforwards at level `n`.
* `formalModule_level_section_surjective` & `ker_formalModuleLevelSectionMap`: on `W_U`, the
  level-`n` reduction is surjective with kernel `(t_W ^ (n + 1)) • ⊤`.
* `iInf_span_powerSeriesGlobalVar_eq_bot`: `⨅ n, Ideal.span {t_W ^ (n + 1)} = ⊥` in `Γ(D_∞, W_U)`.
* `formalModule_sections_eq_zero_of_forall_level`: a section of `formalModule` on `W_U` whose
  level-`n` reductions vanish for all `n : ℕ` is zero.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Pointwise TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

section ModuleCokernelQuotSMulTop

/-- Categorical object `ModuleCat.of R (QuotSMulTop r N)` for a bundled `ModuleCat R`. -/
abbrev quotSMulObj {R : CommRingCat.{u}} (r : R) (N : ModuleCat.{u} R) : ModuleCat.{u} R :=
  ModuleCat.of R (QuotSMulTop r N)

/-- Canonical quotient map `N ⟶ quotSMulObj r N`. -/
abbrev quotSMulπ {R : CommRingCat.{u}} (r : R) (N : ModuleCat.{u} R) : N ⟶ quotSMulObj r N :=
  ModuleCat.ofHom (Submodule.mkQ (r • (⊤ : Submodule R N)))

/-- Multiplication by `r` as a morphism `N ⟶ N` in `ModuleCat R`. -/
abbrev lsmulHom {R : CommRingCat.{u}} (r : R) (N : ModuleCat.{u} R) : N ⟶ N :=
  ModuleCat.ofHom (LinearMap.lsmul R N r)

/-- Multiplication by `r` composes with `quotSMulπ r N` to zero. -/
lemma lsmulHom_comp_quotSMulπ {R : CommRingCat.{u}} (r : R) (N : ModuleCat.{u} R) :
    lsmulHom r N ≫ quotSMulπ r N = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change Submodule.mkQ (r • (⊤ : Submodule R N)) (r • x) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_pointwise_smul x r ⊤ Submodule.mem_top

/-- In `ModuleCat R`, `quotSMulπ r N` is a categorical cokernel of `lsmulHom r N`. -/
def isColimitQuotSMulTop_mod {R : CommRingCat.{u}} (r : R) (N : ModuleCat.{u} R) :
    IsColimit (CokernelCofork.ofπ (quotSMulπ r N) (lsmulHom_comp_quotSMulπ r N)) :=
  CokernelCofork.IsColimit.ofπ (quotSMulπ r N) (lsmulHom_comp_quotSMulπ r N)
    (fun s hs => ModuleCat.ofHom (Submodule.liftQ (r • (⊤ : Submodule R N)) s.hom (by
      rw [← Submodule.ideal_span_singleton_smul]
      refine Submodule.smul_le.mpr fun a ha m _ => ?_
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      change s.hom ((r * c) • m) = 0
      rw [mul_comm, mul_smul, s.hom.map_smul]
      have hfm : (lsmulHom r N ≫ s).hom m = 0 := by
        rw [hs, ModuleCat.hom_zero, LinearMap.zero_apply]
      change s.hom (r • m) = 0 at hfm
      rw [hfm, smul_zero])))
    (fun _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
    (fun s _ m hm => by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (r • (⊤ : Submodule R N)) x
      change (quotSMulπ r N ≫ m).hom y = _
      rw [hm]
      rfl)

/-- In `ModuleCat R`, `Submodule.mkQ (r • ⊤)` is a categorical cokernel of multiplication by `r`. -/
def isColimitQuotSMulTop {R : Type u} [CommRing R] (r : R) (N : Type u)
    [AddCommGroup N] [Module R N] :
    let f : ModuleCat.of R N ⟶ ModuleCat.of R N := ModuleCat.ofHom (LinearMap.lsmul R N r)
    let π_Q : ModuleCat.of R N ⟶ ModuleCat.of R (QuotSMulTop r N) :=
      ModuleCat.ofHom (Submodule.mkQ (r • (⊤ : Submodule R N)))
    have hcomp : f ≫ π_Q = 0 := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      change Submodule.mkQ (r • (⊤ : Submodule R N)) (r • x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul x r ⊤ Submodule.mem_top
    IsColimit (CokernelCofork.ofπ π_Q hcomp) := by
  intro f π_Q hcomp
  refine CokernelCofork.IsColimit.ofπ π_Q hcomp
    (fun s hs => ModuleCat.ofHom (Submodule.liftQ (r • (⊤ : Submodule R N)) s.hom (by
      rw [← Submodule.ideal_span_singleton_smul]
      refine Submodule.smul_le.mpr fun a ha m _ => ?_
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      change s.hom ((r * c) • m) = 0
      rw [mul_comm, mul_smul, s.hom.map_smul]
      have hfm : (f ≫ s).hom m = 0 := by rw [hs, ModuleCat.hom_zero, LinearMap.zero_apply]
      change s.hom (r • m) = 0 at hfm
      rw [hfm, smul_zero])))
    (fun _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
    (fun s _ m hm => by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (r • (⊤ : Submodule R N)) x
      change (π_Q ≫ m).hom y = _
      rw [hm]
      rfl)

/-- On `Spec R`, `tilde.map (lsmul r)` coincides with `scalarEndModule (tilde M_0) ((ΓSpecIso R).inv r)`. -/
theorem tilde_map_lsmul_eq_scalarEndModule {R : CommRingCat.{u}} (M₀ : ModuleCat R) (r : R) :
    tilde.map (ModuleCat.ofHom (LinearMap.lsmul R M₀ r)) =
      scalarEndModule (tilde M₀) ((Scheme.ΓSpecIso R).inv.hom r) := by
  let adj := tilde.adjunction (R := R)
  apply (adj.homEquiv M₀ (tilde M₀)).injective
  have hu1 : adj.homEquiv M₀ (tilde M₀) (tilde.map (ModuleCat.ofHom (LinearMap.lsmul R M₀ r))) =
      adj.unit.app M₀ ≫
        moduleSpecΓFunctor.map (tilde.map (ModuleCat.ofHom (LinearMap.lsmul R M₀ r))) :=
    adj.homEquiv_unit M₀ (tilde M₀) _
  have hu2 : adj.homEquiv M₀ (tilde M₀) (scalarEndModule (tilde M₀) ((Scheme.ΓSpecIso R).inv.hom r)) =
      adj.unit.app M₀ ≫
        moduleSpecΓFunctor.map (scalarEndModule (tilde M₀) ((Scheme.ΓSpecIso R).inv.hom r)) :=
    adj.homEquiv_unit M₀ (tilde M₀) _
  refine hu1.trans (Eq.trans ?_ hu2.symm)
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have hL : ((adj.unit.app M₀ ≫ moduleSpecΓFunctor.map
        (tilde.map (ModuleCat.ofHom (LinearMap.lsmul R M₀ r)))).hom x) =
      r • (tilde.toOpen M₀ ⊤).hom x := by
    have hto := congrArg (fun φ : M₀ ⟶ (modulesSpecToSheaf.obj (tilde M₀)).presheaf.obj (.op ⊤) =>
        φ.hom x) (tilde.toOpen_map_app (ModuleCat.ofHom (LinearMap.lsmul R M₀ r)) ⊤)
    change _ = (tilde.toOpen M₀ ⊤).hom (r • x) at hto
    rw [(tilde.toOpen M₀ ⊤).hom.map_smul] at hto
    exact hto
  have hR : ((adj.unit.app M₀ ≫ moduleSpecΓFunctor.map
        (scalarEndModule (tilde M₀) ((Scheme.ΓSpecIso R).inv.hom r))).hom x) =
      r • (tilde.toOpen M₀ ⊤).hom x := by
    let x' : Γ(tilde M₀, ⊤) := (tilde.toOpen M₀ ⊤).hom x
    change ((scalarEndModule (tilde M₀) ((Scheme.ΓSpecIso R).inv.hom r)).val.app (.op ⊤)).hom
        x' = r • x'
    have hsm : ((scalarEndModule (tilde M₀) ((Scheme.ΓSpecIso R).inv.hom r)).val.app (.op ⊤)).hom
          x' =
        (((Spec R).presheaf.map (homOfLE (le_top : (⊤ : (Spec R).Opens) ≤ ⊤)).op).hom
          ((Scheme.ΓSpecIso R).inv.hom r)) • x' :=
      scalarEndModule_app (tilde M₀) ((Scheme.ΓSpecIso R).inv.hom r) ⊤ x'
    exact hsm.trans (Scheme.Modules.smul_Spec_def r x').symm
  exact hL.trans hR.symm

/-- `M.fromTildeΓ` intertwines `scalarEndModule · a` with itself. -/
theorem scalarEndModule_comp_fromTildeΓ {R : CommRingCat.{u}} (M : (Spec R).Modules)
    (a : Γ(Spec R, ⊤)) :
    scalarEndModule (tilde ((modulesSpecToSheaf.obj M).presheaf.obj (.op ⊤))) a ≫ M.fromTildeΓ =
      M.fromTildeΓ ≫ scalarEndModule M a := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun m => ?_))
  let M_tilde := tilde ((modulesSpecToSheaf.obj M).presheaf.obj (.op ⊤))
  let m' : Γ(M_tilde, U.unop) := m
  let fm' : Γ(M, U.unop) := (M.fromTildeΓ.val.app U).hom m'
  change (M.fromTildeΓ.val.app U).hom (((scalarEndModule M_tilde a).val.app U).hom m') =
    ((scalarEndModule M a).val.app U).hom fm'
  let r_U := ((Spec R).presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom a
  have h1 : ((scalarEndModule M_tilde a).val.app U).hom m' = r_U • m' :=
    scalarEndModule_app M_tilde a U.unop m'
  have h2 : ((scalarEndModule M a).val.app U).hom fm' = r_U • fm' :=
    scalarEndModule_app M a U.unop fm'
  exact (congrArg (M.fromTildeΓ.val.app U).hom h1).trans
    (((M.fromTildeΓ.val.app U).hom.map_smul r_U m').trans h2.symm)

/-- Restriction along `W.2.fromSpec` turns `scalarEndModule M a₀` into
`scalarEndModule (M.restrict _) a_spec`. -/
theorem restrictFunctor_fromSpec_scalarEndModule {X : Scheme.{u}} (M : X.Modules) (a₀ : Γ(X, ⊤))
    (W : X.affineOpens) :
    let f := W.2.fromSpec
    let _ : IsOpenImmersion f := W.2.isOpenImmersion_fromSpec
    let a_W : Γ(X, W.1) := (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom a₀
    (Scheme.Modules.restrictFunctor f).map (scalarEndModule M a₀) =
      scalarEndModule (M.restrict f) ((Scheme.ΓSpecIso Γ(X, W.1)).inv.hom a_W) := by
  intro f _ a_W
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun m => ?_))
  have he : f ''ᵁ ⊤ = W.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange, W.2.opensRange_fromSpec]
  have hr_top : (Scheme.ΓSpecIso Γ(X, W.1)).inv ≫ (f.appIso ⊤).inv =
      X.presheaf.map (eqToHom he).op := by
    rw [Iso.comp_inv_eq, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.appLE,
      W.2.fromSpec_app_self, Category.assoc, ← Functor.map_comp, ← op_comp]
    have hid : ∀ h : ⊤ ≤ f ⁻¹ᵁ W.1,
        homOfLE h ≫ eqToHom W.2.fromSpec_preimage_self = 𝟙 ⊤ := fun _ =>
      Subsingleton.elim _ _
    rw [hid, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
  have hnat_inv : (Spec Γ(X, W.1)).presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op ≫
        (f.appIso U.unop).inv =
      (f.appIso ⊤).inv ≫
        X.presheaf.map (homOfLE (Scheme.Hom.image_mono f (le_top : U.unop ≤ ⊤))).op :=
    f.appIso_inv_naturality (homOfLE (le_top : U.unop ≤ ⊤)).op
  have hscalar : ((f.appIso U.unop).inv).hom
        (((Spec Γ(X, W.1)).presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom
          ((Scheme.ΓSpecIso Γ(X, W.1)).inv.hom a_W)) =
      (X.presheaf.map (homOfLE (le_top : f ''ᵁ U.unop ≤ ⊤)).op).hom a₀ := by
    have h1 : (Scheme.ΓSpecIso Γ(X, W.1)).inv ≫
          (Spec Γ(X, W.1)).presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op ≫
          (f.appIso U.unop).inv =
        X.presheaf.map (eqToHom he).op ≫
          X.presheaf.map (homOfLE (Scheme.Hom.image_mono f (le_top : U.unop ≤ ⊤))).op := by
      rw [hnat_inv, ← Category.assoc, hr_top]
    have ha := congrArg (fun φ : Γ(X, W.1) ⟶ Γ(X, f ''ᵁ U.unop) => φ.hom a_W) h1
    change ((f.appIso U.unop).inv).hom
        (((Spec Γ(X, W.1)).presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom
          ((Scheme.ΓSpecIso Γ(X, W.1)).inv.hom a_W)) =
      (X.presheaf.map (homOfLE (Scheme.Hom.image_mono f (le_top : U.unop ≤ ⊤))).op).hom
        ((X.presheaf.map (eqToHom he).op).hom a_W) at ha
    rw [ha]
    dsimp only [a_W]
    simp only [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp]
    congr 2
  let r_U : Γ(Spec Γ(X, W.1), U.unop) :=
    ((Spec Γ(X, W.1)).presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom
      ((Scheme.ΓSpecIso Γ(X, W.1)).inv.hom a_W)
  let m0 : Γ(M.restrict f, U.unop) := m
  let m' : Γ(M, f ''ᵁ U.unop) := (M.restrictAppIso f U.unop).hom m0
  apply (ConcreteCategory.bijective_of_isIso (M.restrictAppIso f U.unop).hom).1
  have hLHS : (M.restrictAppIso f U.unop).hom
        ((((Scheme.Modules.restrictFunctor f).map (scalarEndModule M a₀)).val.app U).hom m0) =
      ((X.presheaf.map (homOfLE (le_top : f ''ᵁ U.unop ≤ ⊤)).op).hom a₀) • m' :=
    scalarEndModule_app M a₀ (f ''ᵁ U.unop) m'
  have hRHS : (M.restrictAppIso f U.unop).hom
        (((scalarEndModule (M.restrict f) ((Scheme.ΓSpecIso Γ(X, W.1)).inv.hom a_W)).val.app
          U).hom m0) =
      ((X.presheaf.map (homOfLE (le_top : f ''ᵁ U.unop ≤ ⊤)).op).hom a₀) • m' := by
    have hs0 : ((scalarEndModule (M.restrict f)
          ((Scheme.ΓSpecIso Γ(X, W.1)).inv.hom a_W)).val.app U).hom m0 = r_U • m0 :=
      scalarEndModule_app (M.restrict f) ((Scheme.ΓSpecIso Γ(X, W.1)).inv.hom a_W) U.unop m0
    have hs1 : (M.restrictAppIso f U.unop).hom (r_U • m0) =
        (((f.appIso U.unop).inv).hom r_U) • m' :=
      Scheme.Modules.smul_restrictAppIso_hom_apply f M U.unop r_U m0
    exact (congrArg (M.restrictAppIso f U.unop).hom hs0).trans
      (hs1.trans (congrArg (· • m') hscalar))
  exact hLHS.trans hRHS.symm

/-- Cokernel cofork on `tilde M_Γ ⟶ tilde (QuotSMulTop a_W M_Γ)` transported along `M'.fromTildeΓ`. -/
def cokernelTildeQuotCofork {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    (a₀ : Γ(X, ⊤)) (W : X.affineOpens) :
    let f := W.2.fromSpec
    let _ : IsOpenImmersion f := W.2.isOpenImmersion_fromSpec
    let R := Γ(X, W.1)
    let M' : (Spec R).Modules := M.restrict f
    let a_W : R := (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom a₀
    let a_spec : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv.hom a_W
    Cofork (scalarEndModule M' a_spec) 0 :=
  let f := W.2.fromSpec
  let _ : IsOpenImmersion f := W.2.isOpenImmersion_fromSpec
  let R := Γ(X, W.1)
  let M' : (Spec R).Modules := M.restrict f
  let a_W : R := (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom a₀
  let a_spec : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv.hom a_W
  let M_Γ : ModuleCat R := moduleSpecΓFunctor.obj M'
  let _ : M'.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor f M
  have hIso : IsIso M'.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M'
  let π_MΓ := quotSMulπ a_W M_Γ
  let smul_MΓ := lsmulHom a_W M_Γ
  have hzero_MΓ : smul_MΓ ≫ π_MΓ = 0 := lsmulHom_comp_quotSMulπ a_W M_Γ
  let e_tilde : tilde M_Γ ≅ M' := @asIso _ _ _ _ M'.fromTildeΓ hIso
  have hcomm : e_tilde.hom ≫ scalarEndModule M' a_spec =
      tilde.map smul_MΓ ≫ e_tilde.hom := by
    dsimp only [e_tilde, a_spec, smul_MΓ]
    rw [tilde_map_lsmul_eq_scalarEndModule M_Γ a_W]
    exact (scalarEndModule_comp_fromTildeΓ M' a_spec).symm
  CokernelCofork.ofπ (e_tilde.inv ≫ tilde.map π_MΓ) (by
    rw [← cancel_epi e_tilde.hom, comp_zero, ← Category.assoc _ (scalarEndModule M' a_spec),
      ← Category.assoc _ e_tilde.inv, hcomm]
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc, ← tilde.map_comp, hzero_MΓ, tilde.map_zero])

/-- `cokernelTildeQuotCofork` is a colimit cofork. -/
def isColimitCokernelTildeQuotCofork {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    (a₀ : Γ(X, ⊤)) (W : X.affineOpens) :
    IsColimit (cokernelTildeQuotCofork M a₀ W) := by
  let f := W.2.fromSpec
  let _ : IsOpenImmersion f := W.2.isOpenImmersion_fromSpec
  let R := Γ(X, W.1)
  let M' : (Spec R).Modules := M.restrict f
  let a_W : R := (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom a₀
  let a_spec : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv.hom a_W
  let M_Γ : ModuleCat R := moduleSpecΓFunctor.obj M'
  let _ : M'.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor f M
  have hIso : IsIso M'.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M'
  let e_tilde : tilde M_Γ ≅ M' := @asIso _ _ _ _ M'.fromTildeΓ hIso
  let π_MΓ := quotSMulπ a_W M_Γ
  let smul_MΓ := lsmulHom a_W M_Γ
  have hzero_MΓ : smul_MΓ ≫ π_MΓ = 0 := lsmulHom_comp_quotSMulπ a_W M_Γ
  let _ : PreservesColimitsOfSize.{u, u} (tilde.functor R) := inferInstance
  let hcol_t := isColimitCoforkMapOfIsColimit' (tilde.functor R) hzero_MΓ
    (isColimitQuotSMulTop_mod a_W M_Γ)
  have hcomm : e_tilde.hom ≫ scalarEndModule M' a_spec =
      tilde.map smul_MΓ ≫ e_tilde.hom := by
    dsimp only [e_tilde, a_spec, smul_MΓ]
    rw [tilde_map_lsmul_eq_scalarEndModule M_Γ a_W]
    exact (scalarEndModule_comp_fromTildeΓ M' a_spec).symm
  let mkS : ∀ {Z' : (Spec R).Modules} (s : M' ⟶ Z'),
      scalarEndModule M' a_spec ≫ s = 0 →
        CokernelCofork ((tilde.functor R).map smul_MΓ) := fun s hs =>
    CokernelCofork.ofπ (e_tilde.hom ≫ s) (by
      change tilde.map smul_MΓ ≫ e_tilde.hom ≫ s = 0
      rw [← Category.assoc, ← hcomm, Category.assoc, hs, comp_zero])
  refine CokernelCofork.IsColimit.ofπ _ (CokernelCofork.condition (cokernelTildeQuotCofork M a₀ W))
    (fun s hs => hcol_t.desc (mkS s hs))
    (fun s hs => by
      change (e_tilde.inv ≫ tilde.map π_MΓ) ≫ hcol_t.desc (mkS s hs) = s
      have hf : tilde.map π_MΓ ≫ hcol_t.desc (mkS s hs) = e_tilde.hom ≫ s :=
        hcol_t.fac (mkS s hs) .one
      exact (Category.assoc e_tilde.inv (tilde.map π_MΓ) (hcol_t.desc (mkS s hs))).trans
        ((congrArg (e_tilde.inv ≫ ·) hf).trans (Iso.inv_hom_id_assoc e_tilde s)))
    (fun s hs m hm => by
      change (e_tilde.inv ≫ tilde.map π_MΓ) ≫ m = s at hm
      refine Cofork.IsColimit.hom_ext hcol_t ?_
      have hf : tilde.map π_MΓ ≫ hcol_t.desc (mkS s hs) = e_tilde.hom ≫ s :=
        hcol_t.fac (mkS s hs) .one
      change tilde.map π_MΓ ≫ m = tilde.map π_MΓ ≫ hcol_t.desc (mkS s hs)
      have hm' : e_tilde.inv ≫ tilde.map π_MΓ ≫ m = s := (Category.assoc _ _ _).symm.trans hm
      exact (cancel_epi e_tilde.inv).mp (hm'.trans
        ((Iso.inv_hom_id_assoc e_tilde s).symm.trans (congrArg (e_tilde.inv ≫ ·) hf.symm))))

/-- Cokernel cofork `(restrictFunctor f).obj (cokernel (scalarEndModule M a₀))`. -/
def restrictCokernelCofork {X : Scheme.{u}} (M : X.Modules) (a₀ : Γ(X, ⊤))
    (W : X.affineOpens) :
    let f := W.2.fromSpec
    let _ : IsOpenImmersion f := W.2.isOpenImmersion_fromSpec
    let R := Γ(X, W.1)
    let M' : (Spec R).Modules := M.restrict f
    let a_W : R := (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom a₀
    let a_spec : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv.hom a_W
    Cofork (scalarEndModule M' a_spec) 0 :=
  let f := W.2.fromSpec
  let _ : IsOpenImmersion f := W.2.isOpenImmersion_fromSpec
  CokernelCofork.ofπ
    ((Scheme.Modules.restrictFunctor f).map (cokernel.π (scalarEndModule M a₀)))
    (by
      rw [← restrictFunctor_fromSpec_scalarEndModule M a₀ W, ← Functor.map_comp,
        cokernel.condition, Functor.map_zero])

/-- `restrictCokernelCofork` is a colimit cofork. -/
def isColimitRestrictCokernelCofork {X : Scheme.{u}} (M : X.Modules) (a₀ : Γ(X, ⊤))
    (W : X.affineOpens) :
    IsColimit (restrictCokernelCofork M a₀ W) := by
  let f := W.2.fromSpec
  let _ : IsOpenImmersion f := W.2.isOpenImmersion_fromSpec
  let R := Γ(X, W.1)
  let M' : (Spec R).Modules := M.restrict f
  let a_W : R := (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom a₀
  let a_spec : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv.hom a_W
  let _ : PreservesColimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor f) := inferInstance
  let hcol_r := isColimitOfHasCokernelOfPreservesColimit
    (Scheme.Modules.restrictFunctor f) (scalarEndModule M a₀)
  have hrest := restrictFunctor_fromSpec_scalarEndModule M a₀ W
  let mkS : ∀ {Z' : (Spec R).Modules} (s : M' ⟶ Z'),
      scalarEndModule M' a_spec ≫ s = 0 →
        CokernelCofork ((Scheme.Modules.restrictFunctor f).map (scalarEndModule M a₀)) :=
    fun s hs => CokernelCofork.ofπ s (by rw [hrest]; exact hs)
  refine CokernelCofork.IsColimit.ofπ _ (CokernelCofork.condition (restrictCokernelCofork M a₀ W))
    (fun s hs => hcol_r.desc (mkS s hs))
    (fun s hs => hcol_r.fac (mkS s hs) .one)
    (fun s hs m hm => by
      refine Cofork.IsColimit.hom_ext hcol_r ?_
      change (Scheme.Modules.restrictFunctor f).map (cokernel.π (scalarEndModule M a₀)) ≫ m =
        (Scheme.Modules.restrictFunctor f).map (cokernel.π (scalarEndModule M a₀)) ≫
          hcol_r.desc (mkS s hs)
      have hfac : (Scheme.Modules.restrictFunctor f).map (cokernel.π (scalarEndModule M a₀)) ≫
          hcol_r.desc (mkS s hs) = s := hcol_r.fac (mkS s hs) .one
      exact hm.trans hfac.symm)

/-- Canonical isomorphism `tilde (QuotSMulTop a_W M_Γ) ≅ (cokernel (scalarEndModule M a₀)).restrict f`. -/
def tildeQuotIsoRestrictCokernel {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    (a₀ : Γ(X, ⊤)) (W : X.affineOpens) :
    let f := W.2.fromSpec
    let _ : IsOpenImmersion f := W.2.isOpenImmersion_fromSpec
    let R := Γ(X, W.1)
    let M_Γ : ModuleCat R := moduleSpecΓFunctor.obj (M.restrict f)
    let a_W : R := (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom a₀
    tilde (quotSMulObj a_W M_Γ) ≅
      (cokernel (scalarEndModule M a₀)).restrict W.2.fromSpec :=
  (isColimitCokernelTildeQuotCofork M a₀ W).coconePointUniqueUpToIso
    (isColimitRestrictCokernelCofork M a₀ W)

/-- Compatibility of `tildeQuotIsoRestrictCokernel` with `cokernel.π`. -/
theorem tildeQuotIsoRestrictCokernel_comm {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    (a₀ : Γ(X, ⊤)) (W : X.affineOpens) :
    let f := W.2.fromSpec
    let _ : IsOpenImmersion f := W.2.isOpenImmersion_fromSpec
    let R := Γ(X, W.1)
    let M' : (Spec R).Modules := M.restrict f
    let M_Γ : ModuleCat R := moduleSpecΓFunctor.obj M'
    let a_W : R := (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom a₀
    let _ : M'.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor f M
    let _ : IsIso M'.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M'
    let π_MΓ := quotSMulπ a_W M_Γ
    inv M'.fromTildeΓ ≫ tilde.map π_MΓ ≫ (tildeQuotIsoRestrictCokernel M a₀ W).hom =
      (Scheme.Modules.restrictFunctor f).map (cokernel.π (scalarEndModule M a₀)) := by
  intro f _ R M' M_Γ a_W _ _ π_MΓ
  have hc := (isColimitCokernelTildeQuotCofork M a₀ W).comp_coconePointUniqueUpToIso_hom
    (isColimitRestrictCokernelCofork M a₀ W) .one
  have hc' : (inv M'.fromTildeΓ ≫ tilde.map π_MΓ) ≫ (tildeQuotIsoRestrictCokernel M a₀ W).hom =
      (Scheme.Modules.restrictFunctor f).map (cokernel.π (scalarEndModule M a₀)) := hc
  exact (Category.assoc _ _ _).symm.trans hc'

/-- For a quasi-coherent module `M` on `X`, global scalar `a₀ : Γ(X, ⊤)`, and affine open
`W : X.affineOpens`, sections of `cokernel (scalarEndModule M a₀)` over `W` identify
`Γ(X, W.1)`-linearly with `QuotSMulTop (res a₀) Γ(M, W.1)` compatibly with `cokernel.π`. -/
def cokernelScalarEndSectionsEquivQuotSMulTop {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] (a₀ : Γ(X, ⊤)) (W : X.affineOpens) :
    let a_W : Γ(X, W.1) := (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom a₀
    QuotSMulTop a_W Γ(M, W.1) ≃ₗ[Γ(X, W.1)] Γ(cokernel (scalarEndModule M a₀), W.1) :=
  let f := W.2.fromSpec
  let _ : IsOpenImmersion f := W.2.isOpenImmersion_fromSpec
  let R := Γ(X, W.1)
  let M' : (Spec R).Modules := M.restrict f
  let Q := cokernel (scalarEndModule M a₀)
  let Q' : (Spec R).Modules := Q.restrict f
  let M_Γ : ModuleCat R := moduleSpecΓFunctor.obj M'
  let a_W : R := (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom a₀
  let e_M_aff : M_Γ ≃ₗ[R] Γ(M, W.1) := affineSectionsLinearEquiv M W.2
  let e_Q_aff : moduleSpecΓFunctor.obj Q' ≃ₗ[R] Γ(Q, W.1) := affineSectionsLinearEquiv Q W.2
  let e_Q_top : quotSMulObj a_W M_Γ ≅
      moduleSpecΓFunctor.obj (tilde (quotSMulObj a_W M_Γ)) :=
    tilde.isoTop (quotSMulObj a_W M_Γ)
  let e_quot : QuotSMulTop a_W Γ(M, W.1) ≃ₗ[R] quotSMulObj a_W M_Γ :=
    QuotSMulTop.congr a_W e_M_aff.symm
  let e_sheaf : quotSMulObj a_W M_Γ ≃ₗ[R] Γ(Q, W.1) :=
    ((e_Q_top ≪≫ moduleSpecΓFunctor.mapIso (tildeQuotIsoRestrictCokernel M a₀ W)).toLinearEquiv).trans
      e_Q_aff
  e_quot.trans e_sheaf

/-- Under `cokernelScalarEndSectionsEquivQuotSMulTop`, `Submodule.Quotient.mk m` maps to
`((cokernel.π (scalarEndModule M a₀)).val.app (.op W.1)).hom m`. -/
@[simp]
theorem cokernelScalarEndSectionsEquivQuotSMulTop_mk {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] (a₀ : Γ(X, ⊤)) (W : X.affineOpens) (m : Γ(M, W.1)) :
    cokernelScalarEndSectionsEquivQuotSMulTop M a₀ W (Submodule.Quotient.mk m) =
      ((cokernel.π (scalarEndModule M a₀)).val.app (.op W.1)).hom m := by
  dsimp only [cokernelScalarEndSectionsEquivQuotSMulTop, LinearEquiv.trans_apply]
  let f := W.2.fromSpec
  let _ : IsOpenImmersion f := W.2.isOpenImmersion_fromSpec
  let R := Γ(X, W.1)
  let M' : (Spec R).Modules := M.restrict f
  let Q := cokernel (scalarEndModule M a₀)
  let M_Γ : ModuleCat R := moduleSpecΓFunctor.obj M'
  let a_W : R := (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom a₀
  let _ : M'.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor f M
  let _ : IsIso M'.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M'
  let e_M_aff : M_Γ ≃ₗ[R] Γ(M, W.1) := affineSectionsLinearEquiv M W.2
  let e_Q_aff : moduleSpecΓFunctor.obj (Q.restrict f) ≃ₗ[R] Γ(Q, W.1) :=
    affineSectionsLinearEquiv Q W.2
  let π_MΓ := quotSMulπ a_W M_Γ
  have hto_inv : (tilde.toOpen M_Γ ⊤).hom (e_M_aff.symm m) =
      ((moduleSpecΓFunctor.map (inv M'.fromTildeΓ)).hom (e_M_aff.symm m)) := by
    have heq : tilde.toOpen M_Γ ⊤ ≫ moduleSpecΓFunctor.map M'.fromTildeΓ = 𝟙 M_Γ :=
      (tilde.adjunction (R := R)).right_triangle_components M'
    have heq_inv : moduleSpecΓFunctor.map (inv M'.fromTildeΓ) ≫
        moduleSpecΓFunctor.map M'.fromTildeΓ = 𝟙 M_Γ := by
      rw [← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
    have heq2 : tilde.toOpen M_Γ ⊤ = moduleSpecΓFunctor.map (inv M'.fromTildeΓ) :=
      (cancel_mono (moduleSpecΓFunctor.map M'.fromTildeΓ)).mp (heq.trans heq_inv.symm)
    exact congrArg (fun φ : M_Γ ⟶ moduleSpecΓFunctor.obj (tilde M_Γ) =>
      φ.hom (e_M_aff.symm m)) heq2
  have h1 : (QuotSMulTop.congr a_W e_M_aff.symm) (Submodule.Quotient.mk m) =
      π_MΓ.hom (e_M_aff.symm m) := rfl
  rw [h1]
  change e_Q_aff ((moduleSpecΓFunctor.map (tildeQuotIsoRestrictCokernel M a₀ W).hom).hom
      ((tilde.toOpen (quotSMulObj a_W M_Γ) ⊤).hom (π_MΓ.hom (e_M_aff.symm m)))) = _
  have hpt : (tilde.toOpen (quotSMulObj a_W M_Γ) ⊤).hom
        (π_MΓ.hom (e_M_aff.symm m)) =
      (moduleSpecΓFunctor.map (tilde.map π_MΓ)).hom ((tilde.toOpen M_Γ ⊤).hom (e_M_aff.symm m)) :=
    congrArg (fun φ => φ.hom (e_M_aff.symm m)) (tilde.toOpen_map_app π_MΓ ⊤).symm
  rw [hpt, hto_inv]
  have hcomp : (moduleSpecΓFunctor.map (tildeQuotIsoRestrictCokernel M a₀ W).hom).hom
        ((moduleSpecΓFunctor.map (tilde.map π_MΓ)).hom
          ((moduleSpecΓFunctor.map (inv M'.fromTildeΓ)).hom (e_M_aff.symm m))) =
      (moduleSpecΓFunctor.map ((Scheme.Modules.restrictFunctor f).map
        (cokernel.π (scalarEndModule M a₀)))).hom (e_M_aff.symm m) := by
    have h1 : moduleSpecΓFunctor.map
          (inv M'.fromTildeΓ ≫ tilde.map π_MΓ ≫ (tildeQuotIsoRestrictCokernel M a₀ W).hom) =
        moduleSpecΓFunctor.map (inv M'.fromTildeΓ) ≫ moduleSpecΓFunctor.map (tilde.map π_MΓ) ≫
          moduleSpecΓFunctor.map (tildeQuotIsoRestrictCokernel M a₀ W).hom := by
      rw [Functor.map_comp, Functor.map_comp]
    have h2 := congrArg moduleSpecΓFunctor.map (tildeQuotIsoRestrictCokernel_comm M a₀ W)
    exact congrArg (fun φ : M_Γ ⟶ moduleSpecΓFunctor.obj (Q.restrict f) =>
      φ.hom (e_M_aff.symm m)) (h1.symm.trans h2)
  rw [hcomp]
  have he : f ''ᵁ ⊤ = W.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange, W.2.opensRange_fromSpec]
  have hinv : e_M_aff.symm m =
      (M.restrictAppIso f ⊤).inv (M.presheaf.map (eqToHom he).op m) := by
    apply e_M_aff.injective
    rw [e_M_aff.apply_symm_apply]
    symm
    change (M.presheaf.map (eqToHom he.symm).op).hom
        ((M.restrictAppIso f ⊤).hom
          ((M.restrictAppIso f ⊤).inv (M.presheaf.map (eqToHom he).op m))) = m
    have hri : (M.restrictAppIso f ⊤).hom
          ((M.restrictAppIso f ⊤).inv (M.presheaf.map (eqToHom he).op m)) =
        M.presheaf.map (eqToHom he).op m :=
      congrArg (fun φ : Γ(M, f ''ᵁ ⊤) ⟶ Γ(M, f ''ᵁ ⊤) =>
        φ.hom (M.presheaf.map (eqToHom he).op m)) (M.restrictAppIso f ⊤).inv_hom_id
    rw [hri]
    change (M.presheaf.map (eqToHom he).op ≫ M.presheaf.map (eqToHom he.symm).op).hom m = m
    rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  change (Q.presheaf.map (eqToHom he.symm).op).hom
      ((Q.restrictAppIso f ⊤).hom
        ((((Scheme.Modules.restrictFunctor f).map
          (cokernel.π (scalarEndModule M a₀))).val.app (.op ⊤)).hom (e_M_aff.symm m))) = _
  rw [hinv]
  change (Q.presheaf.map (eqToHom he.symm).op).hom
      (((cokernel.π (scalarEndModule M a₀)).val.app (.op (f ''ᵁ ⊤))).hom
        (M.presheaf.map (eqToHom he).op m)) = _
  have hnatQ := congrArg (Q.presheaf.map (eqToHom he.symm).op).hom
    (PresheafOfModules.naturality_apply (cokernel.π (scalarEndModule M a₀)).val (eqToHom he).op m)
  refine hnatQ.trans ?_
  change (Q.presheaf.map (eqToHom he).op ≫ Q.presheaf.map (eqToHom he.symm).op).hom
      (((cokernel.π (scalarEndModule M a₀)).val.app (.op W.1)).hom m) = _
  rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- Kernel and surjectivity of `(cokernel.π (scalarEndModule M a₀)).val.app (.op W.1)`. -/
theorem cokernel_pi_app_surjective {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    (a₀ : Γ(X, ⊤)) (W : X.affineOpens) :
    Function.Surjective ((cokernel.π (scalarEndModule M a₀)).val.app (.op W.1)).hom := by
  intro y
  obtain ⟨q, rfl⟩ := (cokernelScalarEndSectionsEquivQuotSMulTop M a₀ W).surjective y
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ q
  exact ⟨m, (cokernelScalarEndSectionsEquivQuotSMulTop_mk M a₀ W m).symm⟩

theorem cokernel_pi_app_eq_zero_iff {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    (a₀ : Γ(X, ⊤)) (W : X.affineOpens) (m : Γ(M, W.1)) :
    let a_W : Γ(X, W.1) := (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom a₀
    ((cokernel.π (scalarEndModule M a₀)).val.app (.op W.1)).hom m = 0 ↔
      m ∈ (a_W • (⊤ : Submodule Γ(X, W.1) Γ(M, W.1))) := by
  intro a_W
  refine Iff.trans
    (Iff.of_eq (congrArg (· = 0) (cokernelScalarEndSectionsEquivQuotSMulTop_mk M a₀ W m).symm))
    ((cokernelScalarEndSectionsEquivQuotSMulTop M a₀ W).map_eq_zero_iff.trans
      (Submodule.Quotient.mk_eq_zero _))

end ModuleCokernelQuotSMulTop

section FormalModuleLevelReduction

variable {k : Type u} [Field k] (D : SmoothCurve k)
variable (hproj : Stacks.HProjective.IsHProjective D.str)
variable {C : SmoothCurve k} {π : CurveCover k C D} (sys : CompatibleFormalSystem π)

/-- Canonical morphism `formalModule D hproj sys ⟶ (powerSeriesToTruncImm D n)_* (𝒜_n)` in
`D_∞.Modules`, whose component on `O : D_∞.Opens` is the level-`n` restriction map on sections. -/
def formalModuleLevelSectionHom (n : ℕ) :
    formalModule D hproj sys ⟶
      (Scheme.Modules.pushforward (powerSeriesToTruncImm D n)).obj
        (Stacks.Morphisms.pushforwardStructureSheaf (sys.defAt n).cover.toHom) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (powerSeriesToTruncImm D n)).homEquiv _ _
    (formalModulePullbackIso D hproj sys n).hom

/-- Generic adjunction-unit factorization of `homEquiv M N e.hom` through
`cokernel.π (scalarEndModule M a)`. -/
lemma cokernel_adj_homEquiv_eq {X Y : Scheme.{u}} (p : X ⟶ Y) [IsClosedImmersion p]
    (M : Y.Modules) (N : X.Modules) (a : Γ(Y, ⊤))
    (ha0 : (p.appTop).hom a = 0)
    (hker : ∀ (W : Y.affineOpens) (x : Γ(Y, W.1)),
      (p.app W.1).hom x = 0 →
        x ∈ Ideal.span {Y.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op a})
    (e : (Scheme.Modules.pullback p).obj M ≅ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv M N e.hom =
      cokernel.π (scalarEndModule M a) ≫
        (cokernelScalarEndIsoPushforwardPullback p M a ha0 hker).hom ≫
        (Scheme.Modules.pushforward p).map e.hom := by
  rw [(Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv_unit,
    ← cokernel_pi_comp_cokernelScalarEndIsoPushforwardPullback p M a ha0 hker, Category.assoc]

/-- Surjectivity on affine open sections of `(pullbackPushforwardAdjunction p).homEquiv M N e.hom`
when `p` is locally cut out by `a : Γ(Y, ⊤)` and `M` is quasi-coherent. -/
theorem cokernel_adj_homEquiv_app_surjective {X Y : Scheme.{u}} (p : X ⟶ Y) [IsClosedImmersion p]
    (M : Y.Modules) [M.IsQuasicoherent] (N : X.Modules) (a : Γ(Y, ⊤))
    (ha0 : (p.appTop).hom a = 0)
    (hker : ∀ (W : Y.affineOpens) (x : Γ(Y, W.1)),
      (p.app W.1).hom x = 0 →
        x ∈ Ideal.span {Y.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op a})
    (e : (Scheme.Modules.pullback p).obj M ≅ N) (W : Y.affineOpens) :
    Function.Surjective
      ((((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv M N e.hom).val.app
        (.op W.1)).hom) := by
  let iso_cok := cokernelScalarEndIsoPushforwardPullback p M a ha0 hker
  have hcomp := cokernel_adj_homEquiv_eq p M N a ha0 hker e
  let φ_iso := (iso_cok.hom ≫ (Scheme.Modules.pushforward p).map e.hom).val.app (.op W.1)
  have hmap_eq : ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv M N e.hom).val.app
        (.op W.1) =
      (cokernel.π (scalarEndModule M a)).val.app (.op W.1) ≫ φ_iso :=
    congrArg (fun f => f.val.app (.op W.1)) hcomp
  have hiso_app : IsIso φ_iso := by
    let iso_full : cokernel (scalarEndModule M a) ≅ (Scheme.Modules.pushforward p).obj N :=
      iso_cok ≪≫ (Scheme.Modules.pushforward p).mapIso e
    change IsIso (iso_full.hom.val.app (.op W.1))
    exact ((SheafOfModules.evaluation _ (.op W.1)).mapIso iso_full).isIso_hom
  intro y
  let y₀ := (@inv _ _ _ _ φ_iso hiso_app).hom y
  obtain ⟨m, hm⟩ := cokernel_pi_app_surjective M a W y₀
  refine ⟨m, ?_⟩
  have happly := congrArg (fun k : M.val.obj (.op W.1) ⟶ _ => k.hom m) hmap_eq
  exact happly.trans ((congrArg φ_iso.hom hm).trans
    (congrArg (fun k : ((Scheme.Modules.pushforward p).obj N).val.obj (.op W.1) ⟶ _ => k.hom y)
      (@IsIso.inv_hom_id _ _ _ _ φ_iso hiso_app)))

/-- Kernel on affine open sections of `(pullbackPushforwardAdjunction p).homEquiv M N e.hom`
when `p` is locally cut out by `a : Γ(Y, ⊤)` and `M` is quasi-coherent. -/
theorem cokernel_adj_homEquiv_app_eq_zero_iff {X Y : Scheme.{u}} (p : X ⟶ Y) [IsClosedImmersion p]
    (M : Y.Modules) [M.IsQuasicoherent] (N : X.Modules) (a : Γ(Y, ⊤))
    (ha0 : (p.appTop).hom a = 0)
    (hker : ∀ (W : Y.affineOpens) (x : Γ(Y, W.1)),
      (p.app W.1).hom x = 0 →
        x ∈ Ideal.span {Y.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op a})
    (e : (Scheme.Modules.pullback p).obj M ≅ N) (W : Y.affineOpens) (m : Γ(M, W.1)) :
    ((((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv M N e.hom).val.app
        (.op W.1)).hom m) = 0 ↔
      m ∈ ((Y.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom a •
        (⊤ : Submodule Γ(Y, W.1) Γ(M, W.1))) := by
  let iso_cok := cokernelScalarEndIsoPushforwardPullback p M a ha0 hker
  have hcomp := cokernel_adj_homEquiv_eq p M N a ha0 hker e
  let φ_iso := (iso_cok.hom ≫ (Scheme.Modules.pushforward p).map e.hom).val.app (.op W.1)
  have hmap_eq : ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv M N e.hom).val.app
        (.op W.1) =
      (cokernel.π (scalarEndModule M a)).val.app (.op W.1) ≫ φ_iso :=
    congrArg (fun f => f.val.app (.op W.1)) hcomp
  have _ : IsIso φ_iso := by
    let iso_full : cokernel (scalarEndModule M a) ≅ (Scheme.Modules.pushforward p).obj N :=
      iso_cok ≪≫ (Scheme.Modules.pushforward p).mapIso e
    change IsIso (iso_full.hom.val.app (.op W.1))
    exact ((SheafOfModules.evaluation _ (.op W.1)).mapIso iso_full).isIso_hom
  have hinj : Function.Injective φ_iso.hom :=
    (ModuleCat.mono_iff_injective φ_iso).mp inferInstance
  have happly : ((((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv M N e.hom).val.app
        (.op W.1)).hom m) =
      φ_iso.hom (((cokernel.π (scalarEndModule M a)).val.app (.op W.1)).hom m) :=
    congrArg (fun k : M.val.obj (.op W.1) ⟶ _ => k.hom m) hmap_eq
  have hpi_iff : ((((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv M N e.hom).val.app
        (.op W.1)).hom m) = 0 ↔
      ((cokernel.π (scalarEndModule M a)).val.app (.op W.1)).hom m = 0 :=
    (Iff.of_eq (congrArg (· = 0) happly)).trans (hinj.eq_iff' (map_zero φ_iso.hom))
  exact hpi_iff.trans (cokernel_pi_app_eq_zero_iff M a W m)

/-- Factorization of `formalModuleLevelSectionHom` through `cokernel.π (scalarEndModule M a_n)`. -/
lemma formalModuleLevelSectionHom_eq (n : ℕ) :
    let M := formalModule D hproj sys
    let p_n := powerSeriesToTruncImm D n
    let a_n := powerSeriesGlobalVar D n
    let iso_cok := cokernelScalarEndIsoPushforwardPullback p_n M a_n
      (appTop_powerSeriesGlobalVar_eq_zero D n)
      (fun W a ha => (mem_ker_powerSeriesToTruncImm_app D n W a).mp ha)
    let e_n := formalModulePullbackIso D hproj sys n
    formalModuleLevelSectionHom D hproj sys n =
      cokernel.π (scalarEndModule M a_n) ≫ iso_cok.hom ≫
        (Scheme.Modules.pushforward p_n).map e_n.hom :=
  cokernel_adj_homEquiv_eq (powerSeriesToTruncImm D n) (formalModule D hproj sys)
    ((coverModuleSeq sys).atLevel n) (powerSeriesGlobalVar D n)
    (appTop_powerSeriesGlobalVar_eq_zero D n)
    (fun W a ha => (mem_ker_powerSeriesToTruncImm_app D n W a).mp ha)
    (formalModulePullbackIso D hproj sys n)

/-- On sections over any open `O : D_∞.Opens`, `formalModuleLevelSectionHom` restricts sections of
`formalModule D hproj sys` to `(sys.defAt n).C_A.toScheme` over `cover_n⁻¹ (i_n⁻¹ O)`. -/
def formalModuleLevelSectionMap (n : ℕ) (O : (constCurve D (PowerSeries k)).toScheme.Opens) :
    Γ(formalModule D hproj sys, O) →ₗ[Γ((constCurve D (PowerSeries k)).toScheme, O)]
      Γ((Scheme.Modules.pushforward (powerSeriesToTruncImm D n)).obj
        (Stacks.Morphisms.pushforwardStructureSheaf (sys.defAt n).cover.toHom), O) :=
  ((formalModuleLevelSectionHom D hproj sys n).val.app (.op O)).hom

/-- On any affine open `W : D_∞.affineOpens`, `formalModuleLevelSectionMap D hproj sys n W.1` is
surjective. -/
theorem formalModule_level_section_surjective (n : ℕ)
    (W : (constCurve D (PowerSeries k)).toScheme.affineOpens) :
    Function.Surjective (formalModuleLevelSectionMap D hproj sys n W.1) := by
  have _ : (formalModule D hproj sys).IsQuasicoherent := isQuasicoherent_formalModule D hproj sys
  exact cokernel_adj_homEquiv_app_surjective (powerSeriesToTruncImm D n)
    (formalModule D hproj sys) ((coverModuleSeq sys).atLevel n) (powerSeriesGlobalVar D n)
    (appTop_powerSeriesGlobalVar_eq_zero D n)
    (fun W a ha => (mem_ker_powerSeriesToTruncImm_app D n W a).mp ha)
    (formalModulePullbackIso D hproj sys n) W

/-- On any affine open `W : D_∞.affineOpens`, the kernel of `formalModuleLevelSectionMap D hproj sys n W.1`
is `t_W ^ (n + 1) • ⊤`. -/
theorem ker_formalModuleLevelSectionMap (n : ℕ)
    (W : (constCurve D (PowerSeries k)).toScheme.affineOpens) (m : Γ(formalModule D hproj sys, W.1)) :
    let D_inf := (constCurve D (PowerSeries k)).toScheme
    let t_W : Γ(D_inf, W.1) := (D_inf.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom
      (powerSeriesGlobalVar D 0)
    formalModuleLevelSectionMap D hproj sys n W.1 m = 0 ↔
      m ∈ ((t_W ^ (n + 1)) • (⊤ : Submodule Γ(D_inf, W.1) Γ(formalModule D hproj sys, W.1))) := by
  intro D_inf t_W
  have _ : (formalModule D hproj sys).IsQuasicoherent := isQuasicoherent_formalModule D hproj sys
  have h1 := cokernel_adj_homEquiv_app_eq_zero_iff (powerSeriesToTruncImm D n)
    (formalModule D hproj sys) ((coverModuleSeq sys).atLevel n) (powerSeriesGlobalVar D n)
    (appTop_powerSeriesGlobalVar_eq_zero D n)
    (fun W a ha => (mem_ker_powerSeriesToTruncImm_app D n W a).mp ha)
    (formalModulePullbackIso D hproj sys n) W m
  have ha_eq : (D_inf.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom
        (powerSeriesGlobalVar D n) = t_W ^ (n + 1) := by
    dsimp only [t_W]
    rw [powerSeriesGlobalVar_eq_pow D n, map_pow]
  exact h1.trans (Iff.of_eq (congrArg (fun r : Γ(D_inf, W.1) =>
    m ∈ r • (⊤ : Submodule Γ(D_inf, W.1) Γ(formalModule D hproj sys, W.1))) ha_eq))

/-- On `W_U := (constCurveToCurve D (PowerSeries k)) ⁻¹ᵁ U.1` (`U : D.toScheme.affineOpens`), the
intersection of the ideals generated by `t_W ^ (n + 1)` is `⊥`. -/
theorem iInf_span_powerSeriesGlobalVar_eq_bot (U : D.toScheme.affineOpens) :
    let D_inf := (constCurve D (PowerSeries k)).toScheme
    let W_U := (constCurveToCurve D (PowerSeries k)) ⁻¹ᵁ U.1
    let t_W : Γ(D_inf, W_U) := (D_inf.presheaf.map (homOfLE (le_top : W_U ≤ ⊤)).op).hom
      (powerSeriesGlobalVar D 0)
    (⨅ n : ℕ, Ideal.span {t_W ^ (n + 1)} : Ideal Γ(D_inf, W_U)) = ⊥ := by
  intro D_inf W_U t_W
  let R := Γ(D_inf, W_U)
  let A := Γ(D.toScheme, U.1)
  have hWaff : IsAffineOpen W_U :=
    @IsAffineOpen.preimage _ _ U.1 U.2 (constCurveToCurve D (PowerSeries k)) inferInstance
  let hpb := isPullback_constCurve D (PowerSeries k)
  have hle_top : (⊤ : (Spec (.of (PowerSeries k))).Opens) ≤
      baseSpecMap k (PowerSeries k) ⁻¹ᵁ ⊤ := le_top
  have hle_U : U.1 ≤ D.str ⁻¹ᵁ ⊤ := le_top
  have hinf : W_U = (constCurveToCurve D (PowerSeries k)) ⁻¹ᵁ U.1 ⊓
      (constCurve D (PowerSeries k)).str ⁻¹ᵁ ⊤ := by
    dsimp only [W_U]
    ext z; simp
  have hiso := isIso_pushoutSection_of_isAffineOpen hpb hle_top hle_U hinf
    (isAffineOpen_top (Spec (.of k))) (isAffineOpen_top (Spec (.of (PowerSeries k)))) U.2
  have hpush0 := ((isIso_pushoutSection_iff hpb hle_top hle_U hinf).mp hiso).flip
  let _algkA : Algebra k A := ((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appLE ⊤ U.1 hle_U).hom.toAlgebra
  let _algPSR : Algebra (PowerSeries k) R :=
    ((Scheme.ΓSpecIso (.of (PowerSeries k))).inv ≫
      (constCurve D (PowerSeries k)).str.appLE ⊤ W_U le_top).hom.toAlgebra
  let _algAR : Algebra A R :=
    ((constCurveToCurve D (PowerSeries k)).appLE U.1 W_U le_rfl).hom.toAlgebra
  let _algkR : Algebra k R := (_algPSR.algebraMap.comp (algebraMap k (PowerSeries k))).toAlgebra
  have _t1 : IsScalarTower k (PowerSeries k) R :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _t2 : IsScalarTower k A R :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change (((Scheme.ΓSpecIso (.of (PowerSeries k))).inv ≫
          (constCurve D (PowerSeries k)).str.appLE ⊤ W_U le_top).hom
          (algebraMap k (PowerSeries k) c)) =
        (((constCurveToCurve D (PowerSeries k)).appLE U.1 W_U le_rfl).hom
          (((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appLE ⊤ U.1 hle_U).hom c))
      have hsq : (Scheme.ΓSpecIso (.of k)).inv ≫
            (baseSpecMap k (PowerSeries k)).appLE ⊤ ⊤ hle_top ≫
            (constCurve D (PowerSeries k)).str.appLE ⊤ W_U le_top =
          (Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appLE ⊤ U.1 hle_U ≫
            (constCurveToCurve D (PowerSeries k)).appLE U.1 W_U le_rfl := by
        congr 1
        have hL := Scheme.Hom.appLE_comp_appLE (constCurve D (PowerSeries k)).str
          (baseSpecMap k (PowerSeries k)) ⊤ ⊤ W_U hle_top le_top
        have hR := Scheme.Hom.appLE_comp_appLE (constCurveToCurve D (PowerSeries k))
          D.str ⊤ U.1 W_U hle_U le_rfl
        exact hL.trans ((congrArg (fun φ : (constCurve D (PowerSeries k)).toScheme ⟶ Spec (.of k) =>
          φ.appLE ⊤ W_U le_top) hpb.w.symm).trans hR.symm)
      have hnat : (Scheme.ΓSpecIso (.of k)).inv ≫
            (baseSpecMap k (PowerSeries k)).appLE ⊤ ⊤ hle_top =
          CommRingCat.ofHom (algebraMap k (PowerSeries k)) ≫
            (Scheme.ΓSpecIso (.of (PowerSeries k))).inv := by
        have happ : (baseSpecMap k (PowerSeries k)).appLE ⊤ ⊤ hle_top =
            (baseSpecMap k (PowerSeries k)).appTop := rfl
        rw [happ]
        exact (Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom (algebraMap k (PowerSeries k)))).symm
      have hsq' : CommRingCat.ofHom (algebraMap k (PowerSeries k)) ≫
            (Scheme.ΓSpecIso (.of (PowerSeries k))).inv ≫
            (constCurve D (PowerSeries k)).str.appLE ⊤ W_U le_top =
          (Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appLE ⊤ U.1 hle_U ≫
            (constCurveToCurve D (PowerSeries k)).appLE U.1 W_U le_rfl := by
        rw [← Category.assoc, ← hnat, Category.assoc, hsq]
      exact congrArg (fun φ : CommRingCat.of k ⟶ CommRingCat.of R => φ.hom c) hsq'
  have hpush_cat : IsPushout (CommRingCat.ofHom (algebraMap k (PowerSeries k)))
      (CommRingCat.ofHom (algebraMap k A))
      (CommRingCat.ofHom (algebraMap (PowerSeries k) R))
      (CommRingCat.ofHom (algebraMap A R)) := by
    refine hpush0.of_iso' (Scheme.ΓSpecIso (.of k)).symm
      (Scheme.ΓSpecIso (.of (PowerSeries k))).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [Iso.symm_hom, Iso.symm_hom]
      have happ : (baseSpecMap k (PowerSeries k)).appLE ⊤ ⊤ hle_top =
          (baseSpecMap k (PowerSeries k)).appTop := rfl
      rw [happ]
      exact (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (algebraMap k (PowerSeries k)))).symm
    · rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id]; rfl
    · rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id]; rfl
    · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
  have hpush_alg : Algebra.IsPushout k (PowerSeries k) A R :=
    (CommRingCat.isPushout_iff_isPushout (R := k) (S := A) (R' := PowerSeries k) (S' := R)).mp
      hpush_cat
  let e_alg : PowerSeries k ⊗[k] A ≃ₐ[PowerSeries k] R :=
    Algebra.IsPushout.equiv k (PowerSeries k) A R
  have htW_eq : algebraMap (PowerSeries k) R (PowerSeries.X : PowerSeries k) = t_W := by
    change ((constCurve D (PowerSeries k)).str.appLE ⊤ W_U le_top).hom
        (((Scheme.ΓSpecIso (.of (PowerSeries k))).inv).hom (PowerSeries.X : PowerSeries k)) = t_W
    have hmap : (constCurve D (PowerSeries k)).str.appTop ≫
          D_inf.presheaf.map (homOfLE (le_top : W_U ≤ ⊤)).op =
        (constCurve D (PowerSeries k)).str.appLE ⊤ W_U le_top := by
      have h1 : (constCurve D (PowerSeries k)).str.appTop =
          (constCurve D (PowerSeries k)).str.appLE ⊤ ⊤ (by simp) := by
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; rfl
      exact (congrArg (· ≫ D_inf.presheaf.map (homOfLE (le_top : W_U ≤ ⊤)).op) h1).trans
        (Scheme.Hom.appLE_map (constCurve D (PowerSeries k)).str (U := ⊤) (V := ⊤) (V' := W_U)
          (by simp) (homOfLE (le_top : W_U ≤ ⊤)).op)
    rw [← hmap]
    dsimp only [t_W, powerSeriesGlobalVar]
    rw [pow_one]
    rfl
  rw [eq_bot_iff]
  intro r hr
  rw [Submodule.mem_bot]
  have hr_n : ∀ n : ℕ, ∃ y : PowerSeries k ⊗[k] A,
      e_alg.symm r = (PowerSeries.X : PowerSeries k) ^ (n + 1) • y := by
    intro n
    have hmem := Ideal.mem_iInf.mp hr n
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    refine ⟨e_alg.symm a, ?_⟩
    have h1 := congrArg e_alg.symm ha
    rw [map_mul, map_pow, ← htW_eq, e_alg.symm.commutes, ← map_pow, ← Algebra.smul_def] at h1
    exact h1
  let b := Module.Free.chooseBasis k A
  let b' := b.baseChange (PowerSeries k)
  have hrepr : b'.repr (e_alg.symm r) = 0 := by
    ext i m
    obtain ⟨y, hy⟩ := hr_n m
    have hdvd : (PowerSeries.X : PowerSeries k) ^ (m + 1) ∣ b'.repr (e_alg.symm r) i := by
      rw [hy, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
    exact ((PowerSeries.X_pow_dvd_iff.mp hdvd) m (Nat.lt_succ_self m)).trans (map_zero _).symm
  have he0 : e_alg.symm r = 0 := b'.repr.injective (hrepr.trans (map_zero _).symm)
  exact e_alg.symm.injective (he0.trans (map_zero _).symm)

/-- A section of `formalModule D hproj sys` on `W_U = constCurveToCurve⁻¹ U` vanishes if its
level-`n` reductions vanish for all `n : ℕ`. -/
theorem formalModule_sections_eq_zero_of_forall_level (U : D.toScheme.affineOpens)
    (m : Γ(formalModule D hproj sys, (constCurveToCurve D (PowerSeries k)) ⁻¹ᵁ U.1))
    (hm : ∀ n : ℕ, formalModuleLevelSectionMap D hproj sys n
      ((constCurveToCurve D (PowerSeries k)) ⁻¹ᵁ U.1) m = 0) :
    m = 0 := by
  let D_inf := (constCurve D (PowerSeries k)).toScheme
  let W_U := (constCurveToCurve D (PowerSeries k)) ⁻¹ᵁ U.1
  have hWaff : IsAffineOpen W_U :=
    @IsAffineOpen.preimage _ _ U.1 U.2 (constCurveToCurve D (PowerSeries k)) inferInstance
  let W : D_inf.affineOpens := ⟨W_U, hWaff⟩
  let R := Γ(D_inf, W_U)
  let M := formalModule D hproj sys
  have _ : M.IsQuasicoherent := isQuasicoherent_formalModule D hproj sys
  have _ : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M :=
    (isFiniteLocallyFreeOfRank_formalModule D hproj sys).isFiniteLocallyFree
  have hproj_M : Module.Projective R Γ(M, W_U) :=
    (AlgebraicGeometry.SheafOfModules.module_finite_and_projective_sections M W).2
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hproj_M
  let t_W : R := (D_inf.presheaf.map (homOfLE (le_top : W_U ≤ ⊤)).op).hom
    (powerSeriesGlobalVar D 0)
  have hm_mem : ∀ n : ℕ, m ∈ (t_W ^ (n + 1)) • (⊤ : Submodule R Γ(M, W_U)) := fun n =>
    (ker_formalModuleLevelSectionMap D hproj sys n W m).mp (hm n)
  have hcoord : ∀ (p : Γ(M, W_U)) (n : ℕ), s m p ∈ Ideal.span {t_W ^ (n + 1)} := by
    intro p n
    obtain ⟨y, _, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists m (t_W ^ (n + 1)) ⊤).mp (hm_mem n)
    rw [← hy, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact Ideal.mem_span_singleton.mpr ⟨s y p, rfl⟩
  have hs0 : s m = 0 := by
    ext p
    have hp : s m p ∈ (⨅ n : ℕ, Ideal.span {t_W ^ (n + 1)} : Ideal R) :=
      Ideal.mem_iInf.mpr (hcoord p)
    rw [iInf_span_powerSeriesGlobalVar_eq_bot D U] at hp
    exact hp
  have hinj : Function.Injective s := fun x y hxy => by
    have h1 := congrArg (Finsupp.linearCombination R id) hxy
    have hx : Finsupp.linearCombination R id (s x) = x :=
      congrArg (fun f : Γ(M, W_U) →ₗ[R] Γ(M, W_U) => f x) hs
    have hy : Finsupp.linearCombination R id (s y) = y :=
      congrArg (fun f : Γ(M, W_U) →ₗ[R] Γ(M, W_U) => f y) hs
    exact hx.symm.trans (h1.trans hy)
  exact hinj (hs0.trans (map_zero s).symm)

end FormalModuleLevelReduction

end SimplyBranched.Deformation
