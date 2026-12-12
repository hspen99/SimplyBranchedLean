/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.AffineChartExt
public import SimplyBranched.Deformation.FormalTrunc
public import SimplyBranched.Deformation.Prop23
public import SimplyBranched.Deformation.SimplyBranchedOpen
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Helper lemmas for local-to-global `Ext¹` decomposition and formal local models

This module collects reusable infrastructure for `SimplyBranched/Deformation/ExtLocal.lean`:
1. `k`-linear structure on `SheafOfModules X.ringCatSheaf` induced by `s : X ⟶ Spec (.of k)`,
   compatibility with `Abelian.Ext` and finite biproducts (`biproductExtLinearEquiv`), and
   `k`-linearity on sections over open subschemes (`jShriekUnitHomLinearEquiv`).
2. Quotients of DVRs and formal power series modulo `(ϖ^m)` / `(X^m)`, plus explicit
   degree-`n` coordinate extraction functionals (`powerSeriesQuotCoeff`).
3. Single-point localization modulo an ideal (`quotAlgEquivOfUniquePrime`) and multi-point
   Chinese Remainder Theorem splitting of Artinian quotients (`artinianQuotAlgEquivPiAtPrime`).
4. Hyperplane avoidance for finite-dimensional `k`-spaces under arbitrary base change
   (`exists_avoid_finite_subspaces_baseChange`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace SimplyBranched.Deformation

section SchemeModuleLinear

attribute [local implicit_reducible] CategoryTheory.Functor.sheafPushforwardContinuous

theorem comp_add_hom {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {A B C : 𝒞}
    (u : A ⟶ B) (v₁ v₂ : B ⟶ C) : u ≫ (v₁ + v₂) = u ≫ v₁ + u ≫ v₂ := by
  rw [Preadditive.comp_add]

variable {k : Type u} [Field k]

/-- Scalar ring homomorphism `k →+* Γ(X, U)` induced by a morphism `s : X ⟶ Spec (.of k)`. -/
def schemeSectionScalarHom {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (U : (Opens X)ᵒᵖ) :
    k →+* (X.ringCatSheaf.obj.obj U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ U.unop le_top).hom

theorem schemeSectionScalarHom_res {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (c : k) :
    (X.presheaf.map i).hom (schemeSectionScalarHom s U c) =
      schemeSectionScalarHom s V c := by
  dsimp only [schemeSectionScalarHom]
  change (s.appLE ⊤ U.unop le_top ≫ X.presheaf.map i).hom
      ((Scheme.ΓSpecIso (.of k)).inv.hom c) =
    (s.appLE ⊤ V.unop le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)
  exact congrArg (·.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c))
    (Scheme.Hom.appLE_map s le_top i)

/-- Multiplication by a base scalar `c : k` on a sheaf of `𝒪_X`-modules. -/
def schemeSmul {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (c : k) (M : SheafOfModules.{u} X.ringCatSheaf) : M ⟶ M where
  val :=
    { app := fun U => ModuleCat.ofHom (X := M.val.obj U) (Y := M.val.obj U)
        { toFun := fun m => schemeSectionScalarHom s U c • m
          map_add' := fun m₁ m₂ => smul_add _ m₁ m₂
          map_smul' := fun r m => by
            change schemeSectionScalarHom s U c • (r • m) =
              r • (schemeSectionScalarHom s U c • m)
            rw [← mul_smul, ← mul_smul]
            let a : Γ(X, U.unop) := schemeSectionScalarHom s U c
            let b : Γ(X, U.unop) := r
            exact congrArg (· • m) (mul_comm a b) }
      naturality := fun {U V} i => by
        refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
        dsimp
        rw [PresheafOfModules.map_smul]
        congr 1
        exact (schemeSectionScalarHom_res s i c).symm }

theorem comp_schemeSmul {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (c : k)
    {M N : SheafOfModules.{u} X.ringCatSheaf} (f : M ⟶ N) :
    f ≫ schemeSmul s c N = schemeSmul s c M ≫ f := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun m => ?_))
  change schemeSectionScalarHom s U c • f.val.app U m =
    f.val.app U (schemeSectionScalarHom s U c • m)
  exact ((f.val.app U).hom.map_smul _ m).symm

theorem schemeSmul_one {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (M : SheafOfModules.{u} X.ringCatSheaf) : schemeSmul s 1 M = 𝟙 M := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun m => ?_))
  change schemeSectionScalarHom s U 1 • m = m
  rw [map_one, one_smul]

theorem schemeSmul_mul {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (c d : k)
    (M : SheafOfModules.{u} X.ringCatSheaf) :
    schemeSmul s (c * d) M = schemeSmul s c M ≫ schemeSmul s d M := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun m => ?_))
  change schemeSectionScalarHom s U (c * d) • m =
    schemeSectionScalarHom s U d • (schemeSectionScalarHom s U c • m)
  let a : Γ(X, U.unop) := schemeSectionScalarHom s U c
  let b : Γ(X, U.unop) := schemeSectionScalarHom s U d
  have hcomm : a * b = b * a := mul_comm a b
  exact (congrArg (· • m) ((map_mul (schemeSectionScalarHom s U) c d).trans hcomm)).trans
    (mul_smul (schemeSectionScalarHom s U d) (schemeSectionScalarHom s U c) m)

theorem schemeSmul_add {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (c d : k)
    (M : SheafOfModules.{u} X.ringCatSheaf) :
    schemeSmul s (c + d) M = schemeSmul s c M + schemeSmul s d M := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun m => ?_))
  change schemeSectionScalarHom s U (c + d) • m =
    schemeSectionScalarHom s U c • m + schemeSectionScalarHom s U d • m
  rw [map_add, add_smul]

theorem schemeSmul_zero {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (M : SheafOfModules.{u} X.ringCatSheaf) :
    schemeSmul s 0 M = 0 := by
  have h := schemeSmul_add s 0 0 M
  rw [add_zero] at h
  exact add_left_cancel (a := schemeSmul s 0 M) (h.symm.trans (add_zero _).symm)

/-- `k`-module structure on morphisms of `𝒪_X`-modules for a scheme `X` over `Spec k`. -/
@[instance_reducible]
def schemeHomModule {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (M N : SheafOfModules.{u} X.ringCatSheaf) : Module k (M ⟶ N) where
  smul c f := schemeSmul s c M ≫ f
  one_smul f := by change schemeSmul s 1 M ≫ f = f; rw [schemeSmul_one, Category.id_comp]
  mul_smul c d f := by
    change schemeSmul s (c * d) M ≫ f = schemeSmul s c M ≫ schemeSmul s d M ≫ f
    rw [schemeSmul_mul, Category.assoc]
  smul_zero c := by change schemeSmul s c M ≫ (0 : M ⟶ N) = 0; simp
  smul_add c f g := by
    change schemeSmul s c M ≫ (f + g) = schemeSmul s c M ≫ f + schemeSmul s c M ≫ g
    exact comp_add_hom (schemeSmul s c M) f g
  add_smul c d f := by
    change schemeSmul s (c + d) M ≫ f = schemeSmul s c M ≫ f + schemeSmul s d M ≫ f
    rw [schemeSmul_add, Preadditive.add_comp]
  zero_smul f := by
    change schemeSmul s 0 M ≫ f = 0
    rw [schemeSmul_zero, Limits.zero_comp]

/-- `k`-linear category structure on `SheafOfModules X.ringCatSheaf` induced by `s : X ⟶ Spec (.of k)`. -/
@[instance_reducible]
def schemeSectionLinear {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) :
    Linear k (SheafOfModules.{u} X.ringCatSheaf) where
  homModule := schemeHomModule s
  smul_comp _ _ _ c f g := by
    change (schemeSmul s c _ ≫ f) ≫ g = schemeSmul s c _ ≫ f ≫ g
    rw [Category.assoc]
  comp_smul _ _ _ f c g := by
    change f ≫ schemeSmul s c _ ≫ g = schemeSmul s c _ ≫ f ≫ g
    rw [← Category.assoc, comp_schemeSmul, Category.assoc]

/-- Endomorphism of `𝒪_W` on the open subspace `W` multiplying by a fixed section `m : Γ(X, W)`. -/
def jShriekSmulUnit (X : Scheme.{u}) (W : X.Opens) (m : Γ(X, W)) :
    SheafOfModules.unit (ExtensionByZeroModules.resRing W X.ringCatSheaf) ⟶
      SheafOfModules.unit (ExtensionByZeroModules.resRing W X.ringCatSheaf) where
  val :=
    { app := fun V => ModuleCat.ofHom
        (X := (SheafOfModules.unit (ExtensionByZeroModules.resRing W X.ringCatSheaf)).val.obj V)
        (Y := (SheafOfModules.unit (ExtensionByZeroModules.resRing W X.ringCatSheaf)).val.obj V)
        { toFun := fun (x : Γ(X, (TopCat.Presheaf.imF W).obj V.unop)) =>
            ((X.presheaf.map (homOfLE (opens_imF_le_self W V.unop)).op).hom m * x :
              Γ(X, (TopCat.Presheaf.imF W).obj V.unop))
          map_add' := fun (x y : Γ(X, (TopCat.Presheaf.imF W).obj V.unop)) => mul_add _ x y
          map_smul' := fun r (x : Γ(X, (TopCat.Presheaf.imF W).obj V.unop)) => by
            let mV : Γ(X, (TopCat.Presheaf.imF W).obj V.unop) :=
              (X.presheaf.map (homOfLE (opens_imF_le_self W V.unop)).op).hom m
            let rV : Γ(X, (TopCat.Presheaf.imF W).obj V.unop) := r
            change mV * (rV * x) = rV * (mV * x)
            ring }
      naturality := fun {U V} i => ModuleCat.hom_ext (LinearMap.ext fun (x : Γ(X, (TopCat.Presheaf.imF W).obj U.unop)) =>
        (congrArg (· * (X.presheaf.map ((TopCat.Presheaf.imF W).map i.unop).op).hom x)
          (congrArg (fun φ => φ.hom m)
            ((X.presheaf.map_comp _ _).symm.trans
              (congrArg X.presheaf.map (opens_op_eq _ _)))).symm).trans
          (map_mul (X.presheaf.map ((TopCat.Presheaf.imF W).map i.unop).op).hom _ x).symm) }

/-- `k`-linear isomorphism identifying `(j_W)_! 𝒪_W ⟶ 𝒪_X` with `Γ(X, W)` (via `jShriekAdjunction`)
where `k` acts on `Γ(X, W)` via `schemeSectionScalarHom s (op W)`. -/
def jShriekUnitHomLinearEquiv {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (W : X.Opens) :
    let _instLin := schemeSectionLinear s
    let _instAlg : Algebra k Γ(X, W) := (schemeSectionScalarHom s (op W)).toAlgebra
    (((ExtensionByZeroModules.jShriek W X.ringCatSheaf).obj
      (SheafOfModules.unit (ExtensionByZeroModules.resRing W X.ringCatSheaf))) ⟶
      SheafOfModules.unit X.ringCatSheaf) ≃ₗ[k] Γ(X, W) := by
  let _instLin := schemeSectionLinear s
  let _instAlg : Algebra k Γ(X, W) := (schemeSectionScalarHom s (op W)).toAlgebra
  let adj := ExtensionByZeroModules.jShriekAdjunction W X.ringCatSheaf
  let unitW := SheafOfModules.unit (ExtensionByZeroModules.resRing W X.ringCatSheaf)
  let G := SheafOfModules.unit X.ringCatSheaf
  let G_res := (ExtensionByZeroModules.jStar W X.ringCatSheaf).obj G
  let resTop : X.presheaf.obj (op ((TopCat.Presheaf.imF W).obj ⊤)) ⟶ X.presheaf.obj (op W) :=
    X.presheaf.map (homOfLE (opens_imF_top_eq W).ge).op
  let eval1 : (unitW ⟶ G_res) → Γ(X, W) := fun ψ =>
    resTop.hom (ψ.val.app (op ⊤) (1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤)))
  let ofSec : Γ(X, W) → (unitW ⟶ G_res) := fun g =>
    { val :=
        { app := fun V => ModuleCat.ofHom
            (X := unitW.val.obj V) (Y := G_res.val.obj V)
            { toFun := fun (r : Γ(X, (TopCat.Presheaf.imF W).obj V.unop)) =>
                (r * (X.presheaf.map (homOfLE (opens_imF_le_self W V.unop)).op).hom g :
                  Γ(X, (TopCat.Presheaf.imF W).obj V.unop))
              map_add' := fun (r₁ r₂ : Γ(X, (TopCat.Presheaf.imF W).obj V.unop)) =>
                add_mul r₁ r₂ _
              map_smul' := fun r₁ (r₂ : Γ(X, (TopCat.Presheaf.imF W).obj V.unop)) => by
                let a₁ : Γ(X, (TopCat.Presheaf.imF W).obj V.unop) := r₁
                let gV : Γ(X, (TopCat.Presheaf.imF W).obj V.unop) :=
                  (X.presheaf.map (homOfLE (opens_imF_le_self W V.unop)).op).hom g
                change (a₁ * r₂) * gV = a₁ * (r₂ * gV)
                ring }
          naturality := fun {U V} i => ModuleCat.hom_ext (LinearMap.ext fun (r : Γ(X, (TopCat.Presheaf.imF W).obj U.unop)) =>
            (congrArg ((X.presheaf.map ((TopCat.Presheaf.imF W).map i.unop).op).hom r * ·)
              (congrArg (fun φ => φ.hom g)
                ((X.presheaf.map_comp _ _).symm.trans
                  (congrArg X.presheaf.map (opens_op_eq _ _)))).symm).trans
              (map_mul (X.presheaf.map ((TopCat.Presheaf.imF W).map i.unop).op).hom r _).symm) } }
  let e_res : (unitW ⟶ G_res) ≃ Γ(X, W) :=
    { toFun := eval1
      invFun := ofSec
      left_inv := fun ψ => by
        refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
          ModuleCat.hom_ext (LinearMap.ext fun (r : (ExtensionByZeroModules.resRing W X.ringCatSheaf).obj.obj U) => ?_))
        dsimp only [eval1, ofSec]
        let i : (op (⊤ : Opens (ExtensionByZeroModules.Usp W))) ⟶ U := (homOfLE le_top).op
        have hnat := congrArg (fun f => f (1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤)))
          (ψ.val.naturality i)
        change ψ.val.app U ((ExtensionByZeroModules.resRing W X.ringCatSheaf).obj.map i
            (1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤))) =
          G_res.val.map i (ψ.val.app (op ⊤) (1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤))) at hnat
        have h1 : ψ.val.app U (r • (ExtensionByZeroModules.resRing W X.ringCatSheaf).obj.map i
            (1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤))) =
            r • ψ.val.app U ((ExtensionByZeroModules.resRing W X.ringCatSheaf).obj.map i
              (1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤))) :=
          (ψ.val.app U).hom.map_smul r _
        have hres : r • ((ExtensionByZeroModules.resRing W X.ringCatSheaf).obj.map i
            (1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤))) = r := by
          show r * ((ExtensionByZeroModules.resRing W X.ringCatSheaf).obj.map i) 1 = r
          rw [map_one, mul_one]
        have hcomp_app : ((X.presheaf.map (homOfLE (opens_imF_le_self W U.unop)).op).hom
            (resTop.hom (ψ.val.app (op ⊤) (1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤)))) :
              G_res.val.obj U) =
            G_res.val.map i (ψ.val.app (op ⊤) (1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤))) := by
          change ((resTop ≫ X.presheaf.map (homOfLE (opens_imF_le_self W U.unop)).op).hom _) =
            ((X.presheaf.map ((TopCat.Presheaf.imF W).map i.unop).op).hom _)
          dsimp only [resTop]
          rw [← Functor.map_comp]
          congr 2
        exact ((congrArg (ψ.val.app U) hres.symm).trans
          (h1.trans (congrArg (r • ·) (hnat.trans hcomp_app.symm)))).symm
      right_inv := fun g => by
        dsimp only [eval1, ofSec, resTop]
        change (X.presheaf.map (homOfLE (opens_imF_top_eq W).ge).op).hom
          ((1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤)) *
            (X.presheaf.map (homOfLE (opens_imF_le_self W ⊤)).op).hom g) = g
        rw [one_mul]
        change ((X.presheaf.map _ ≫ X.presheaf.map _).hom g) = g
        rw [← Functor.map_comp, show (homOfLE (opens_imF_le_self W ⊤)).op ≫
            (homOfLE (opens_imF_top_eq W).ge).op = 𝟙 (op W) from opens_op_eq _ _,
          X.presheaf.map_id]
        rfl }
  let e_total := (adj.homEquiv unitW G).trans e_res
  refine
    { toFun := e_total
      invFun := e_total.symm
      left_inv := e_total.left_inv
      right_inv := e_total.right_inv
      map_add' := fun f₁ f₂ => by
        dsimp only [e_total, Equiv.trans_apply, e_res]
        have hadd : adj.homEquiv unitW G (f₁ + f₂) =
            adj.homEquiv unitW G f₁ + adj.homEquiv unitW G f₂ :=
          (adj.homEquiv_apply unitW G (f₁ + f₂)).trans
            (((congrArg (adj.unit.app unitW ≫ ·)
                ((ExtensionByZeroModules.jStar W X.ringCatSheaf).map_add)).trans
              (comp_add_hom (adj.unit.app unitW) _ _)).trans
              (congrArg₂ (· + ·) (adj.homEquiv_apply unitW G f₁).symm
                (adj.homEquiv_apply unitW G f₂).symm))
        exact (congrArg eval1 hadd).trans (map_add resTop.hom _ _)
      map_smul' := fun c f => by
        dsimp only [e_total, Equiv.trans_apply, e_res, eval1, resTop]
        have hcomm : schemeSmul s c ((ExtensionByZeroModules.jShriek W X.ringCatSheaf).obj unitW) ≫ f =
            f ≫ schemeSmul s c G := (comp_schemeSmul s c f).symm
        change (X.presheaf.map (homOfLE (opens_imF_top_eq W).ge).op).hom
            (((adj.homEquiv unitW G)
              (schemeSmul s c ((ExtensionByZeroModules.jShriek W X.ringCatSheaf).obj unitW) ≫ f)).val.app
              (op ⊤) (1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤))) =
          ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ W le_top).hom c *
            (X.presheaf.map (homOfLE (opens_imF_top_eq W).ge).op).hom
              ((adj.homEquiv unitW G f).val.app (op ⊤)
                (1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤)))
        rw [hcomm, adj.homEquiv_naturality_right]
        let s0 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤) :=
          schemeSectionScalarHom s (op ((TopCat.Presheaf.imF W).obj ⊤)) c
        let v0 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤) :=
          (adj.homEquiv unitW G f).val.app (op ⊤) (1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤))
        change (X.presheaf.map (homOfLE (opens_imF_top_eq W).ge).op).hom (s0 * v0) = _
        rw [map_mul, schemeSectionScalarHom_res]
        rfl }

theorem jShriekUnitHomLinearEquiv_precomp_smul {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (W : X.Opens) (m : Γ(X, W))
    (f : ((ExtensionByZeroModules.jShriek W X.ringCatSheaf).obj
      (SheafOfModules.unit (ExtensionByZeroModules.resRing W X.ringCatSheaf))) ⟶
      SheafOfModules.unit X.ringCatSheaf) :
    jShriekUnitHomLinearEquiv s W
      ((ExtensionByZeroModules.jShriek W X.ringCatSheaf).map (jShriekSmulUnit X W m) ≫ f) =
      m * jShriekUnitHomLinearEquiv s W f := by
  let adj := ExtensionByZeroModules.jShriekAdjunction W X.ringCatSheaf
  let unitW := SheafOfModules.unit (ExtensionByZeroModules.resRing W X.ringCatSheaf)
  let G := SheafOfModules.unit X.ringCatSheaf
  let resTop := X.presheaf.map (homOfLE (opens_imF_top_eq W).ge).op
  change resTop.hom (((adj.homEquiv unitW G)
      ((ExtensionByZeroModules.jShriek W X.ringCatSheaf).map (jShriekSmulUnit X W m) ≫ f)).val.app (op ⊤)
        (1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤))) =
    m * resTop.hom ((adj.homEquiv unitW G f).val.app (op ⊤)
      (1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤)))
  let mTop : Γ(X, (TopCat.Presheaf.imF W).obj ⊤) :=
    (X.presheaf.map (homOfLE (opens_imF_le_self W ⊤)).op).hom m
  have h1 := congrArg (fun ψ => ψ.val.app (op ⊤) (1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤)))
    (adj.homEquiv_naturality_left (jShriekSmulUnit X W m) f)
  have h2 := ((adj.homEquiv unitW G f).val.app (op ⊤)).hom.map_smul mTop
    (1 : Γ(X, (TopCat.Presheaf.imF W).obj ⊤))
  have h3 : resTop.hom mTop = m :=
    congrArg (fun φ => φ.hom m)
      (((X.presheaf.map_comp _ _).symm.trans
        (congrArg X.presheaf.map (opens_op_eq _ _))).trans
        (X.presheaf.map_id (op W)))
  exact ((congrArg resTop.hom (h1.trans h2)).trans
    (map_mul resTop.hom mTop _)).trans (congrArg (· * _) h3)

end SchemeModuleLinear

section BiproductExt

variable {R : Type*} [CommRing R] {𝒞 : Type*} [Category.{u} 𝒞] [Abelian 𝒞]
  [Linear R 𝒞] [HasExt.{u} 𝒞]

/-- Finite biproduct decomposition of `Abelian.Ext`: `Ext (⨁ F) Y n ≃ₗ[R] ∀ i, Ext (F i) Y n`. -/
def biproductExtLinearEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    [HasFiniteBiproducts 𝒞] (F : ι → 𝒞) (Y : 𝒞) (n : ℕ) :
    Abelian.Ext.{u} (⨁ F) Y n ≃ₗ[R] (i : ι) → Abelian.Ext.{u} (F i) Y n :=
  { toAddEquiv := Abelian.Ext.biproductAddEquiv (biproduct.isBilimit F) Y n
    map_smul' := fun c ξ => by
      ext i
      change (Abelian.Ext.mk₀ (biproduct.ι F i)).comp (c • ξ) (zero_add n) =
        c • (Abelian.Ext.mk₀ (biproduct.ι F i)).comp ξ (zero_add n)
      simp }

/-- Precomposition linear map `(X₂ ⟶ Y) →ₗ[R] (X₁ ⟶ Y)` along `f : X₁ ⟶ X₂`. -/
def precompLinearMap (R : Type*) [CommRing R] {𝒞 : Type*} [Category.{u} 𝒞]
    [Preadditive 𝒞] [Linear R 𝒞] {X₁ X₂ : 𝒞} (f : X₁ ⟶ X₂) (Y : 𝒞) :
    (X₂ ⟶ Y) →ₗ[R] (X₁ ⟶ Y) where
  toFun φ := f ≫ φ
  map_add' _ _ := by rw [Preadditive.comp_add]
  map_smul' _ _ := by simp only [RingHom.id_apply, Linear.comp_smul]

/-- Exact sequence quotient isomorphism for a short exact sequence `0 → X₁ → X₂ → X₃ → 0`
when `Ext^1 X₂ Y = 0`: `((X₁ ⟶ Y) ⧸ range (S.f ≫ ·)) ≃ₗ[R] Ext^1 X₃ Y`. -/
def extOneEquivHomQuotient {S : ShortComplex 𝒞} (hS : S.ShortExact) (Y : 𝒞)
    (hExt1_X2 : ∀ ζ : Abelian.Ext.{u} S.X₂ Y 1, ζ = 0) :
    ((S.X₁ ⟶ Y) ⧸ LinearMap.range (precompLinearMap R S.f Y)) ≃ₗ[R]
      Abelian.Ext.{u} S.X₃ Y 1 := by
  let preF := precompLinearMap R S.f Y
  let δlin : (S.X₁ ⟶ Y) →ₗ[R] Abelian.Ext.{u} S.X₃ Y 1 :=
    (Abelian.Ext.bilinearCompOfLinear R S.X₃ S.X₁ Y 1 0 1 (add_zero 1) hS.extClass).comp
      (Abelian.Ext.linearEquiv₀ (R := R) (X := S.X₁) (Y := Y)).symm.toLinearMap
  have hδ_surj : Function.Surjective δlin := by
    intro ζ
    obtain ⟨α, hα⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS Y ζ (hExt1_X2 _) (add_zero 1)
    refine ⟨(Abelian.Ext.linearEquiv₀ (R := R)) α, ?_⟩
    dsimp only [δlin]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Abelian.Ext.bilinearCompOfLinear_apply_apply]
    rw [LinearEquiv.symm_apply_apply]
    exact hα
  have hδ_ker : LinearMap.ker δlin = LinearMap.range preF := by
    ext φ
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    dsimp only [δlin]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Abelian.Ext.bilinearCompOfLinear_apply_apply,
      Abelian.Ext.linearEquiv₀_symm_apply]
    constructor
    · intro h0
      obtain ⟨β, hβ⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS Y (Abelian.Ext.mk₀ φ)
        (add_zero 1) h0
      refine ⟨(Abelian.Ext.linearEquiv₀ (R := R)) β, ?_⟩
      apply (Abelian.Ext.linearEquiv₀ (R := R) (X := S.X₁) (Y := Y)).symm.injective
      change Abelian.Ext.mk₀ (S.f ≫ Abelian.Ext.linearEquiv₀ (R := R) β) = Abelian.Ext.mk₀ φ
      rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_linearEquiv₀_apply]
      exact hβ
    · rintro ⟨ψ, rfl⟩
      have hcomp : Abelian.Ext.mk₀ (preF ψ) =
          (Abelian.Ext.mk₀ S.f).comp (Abelian.Ext.mk₀ ψ) (zero_add 0) :=
        (Abelian.Ext.mk₀_comp_mk₀ S.f ψ).symm
      rw [hcomp]
      exact hS.extClass_comp_assoc (Abelian.Ext.mk₀ ψ)
  exact (Submodule.quotEquivOfEq (LinearMap.range preF) (LinearMap.ker δlin) hδ_ker.symm).trans
    (δlin.quotKerEquivOfSurjective hδ_surj)

end BiproductExt

section DVRAndPowerSeries

/-- Quotient equivalence `Ω[[X]] / (X^m) ≃ₐ[Ω] Ω[X] / (X^m)` for every `m : ℕ`. -/
def powerSeriesQuotEquivPolynomialQuot (Ω : Type u) [Field Ω] :
    (m : ℕ) →
      (PowerSeries Ω ⧸ Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ m}) ≃ₐ[Ω]
        (Polynomial Ω ⧸ Ideal.span {(Polynomial.X : Polynomial Ω) ^ m})
  | 0 =>
    let htopPS : Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ 0} = ⊤ := by
      rw [pow_zero, Ideal.span_singleton_one]
    let htopPoly : Ideal.span {(Polynomial.X : Polynomial Ω) ^ 0} = ⊤ := by
      rw [pow_zero, Ideal.span_singleton_one]
    let _subPS : Subsingleton (PowerSeries Ω ⧸ Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ 0}) :=
      Ideal.Quotient.subsingleton_iff.mpr htopPS
    let _subPoly : Subsingleton (Polynomial Ω ⧸ Ideal.span {(Polynomial.X : Polynomial Ω) ^ 0}) :=
      Ideal.Quotient.subsingleton_iff.mpr htopPoly
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => (mul_zero 0).symm
      map_add' := fun _ _ => (add_zero 0).symm
      commutes' := fun _ => Subsingleton.elim _ _ }
  | n + 1 =>
    (Ideal.quotientEquivAlgOfEq Ω (ker_truncToTruncPoly Ω n).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (truncToTruncPoly_surjective Ω n))

@[simp]
theorem powerSeriesQuotEquivPolynomialQuot_mk_X (Ω : Type u) [Field Ω] (m : ℕ) :
    powerSeriesQuotEquivPolynomialQuot Ω m
        (Ideal.Quotient.mk _ PowerSeries.X) =
      Ideal.Quotient.mk _ Polynomial.X := by
  cases m with
  | zero =>
    have htopPoly : Ideal.span {(Polynomial.X : Polynomial Ω) ^ 0} = ⊤ := by
      rw [pow_zero, Ideal.span_singleton_one]
    exact @Subsingleton.elim _ (Ideal.Quotient.subsingleton_iff.mpr htopPoly) _ _
  | succ n =>
    cases n with
    | zero =>
      change truncToTruncPoly Ω 0 PowerSeries.X = Ideal.Quotient.mk _ Polynomial.X
      dsimp only [truncToTruncPoly, AlgHom.coe_mk, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk]
      rw [PowerSeries.trunc_one_X]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (by rw [pow_one]))).symm
    | succ k =>
      change truncToTruncPoly Ω (k + 1) PowerSeries.X =
        Ideal.Quotient.mk _ Polynomial.X
      dsimp only [truncToTruncPoly, AlgHom.coe_mk, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk]
      rw [PowerSeries.trunc_X]

/-- Degree-`n` coefficient functional on `Ω[[X]] / (X^m)` whenever `n < m`. -/
def powerSeriesQuotCoeff (Ω : Type u) [Field Ω] {m n : ℕ} (hnm : n < m) :
    (PowerSeries Ω ⧸ Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ m}) →ₗ[Ω] Ω :=
  ((Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ m}).restrictScalars Ω).liftQ
    (PowerSeries.coeff n)
    (fun f hf => by
      rw [LinearMap.mem_ker]
      rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
        PowerSeries.X_pow_dvd_iff] at hf
      exact hf n hnm)

@[simp]
theorem powerSeriesQuotCoeff_mk (Ω : Type u) [Field Ω] {m n : ℕ} (hnm : n < m)
    (f : PowerSeries Ω) :
    powerSeriesQuotCoeff Ω hnm (Ideal.Quotient.mk _ f) = PowerSeries.coeff n f :=
  Submodule.liftQ_apply _ _ f

theorem powerSeriesQuotCoeff_ne_zero (Ω : Type u) [Field Ω] {m n : ℕ} (hnm : n < m) :
    powerSeriesQuotCoeff Ω hnm ≠ 0 := by
  intro h0
  have h1 : powerSeriesQuotCoeff Ω hnm (Ideal.Quotient.mk _ (PowerSeries.X ^ n)) = 0 := by
    rw [h0]; rfl
  rw [powerSeriesQuotCoeff_mk, PowerSeries.coeff_X_pow_self] at h1
  exact one_ne_zero h1

/-- Quotient of a DVR `R` with residue field `Ω` by `(ϖ^m)` is `Ω`-algebra isomorphic to
`Ω[X] / (X^m)`. -/
def dvrQuotEquivPolynomialQuot {Ω R : Type u} [Field Ω] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra Ω R] (ϖ : R) (hϖ : Irreducible ϖ)
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R))) :
    (m : ℕ) →
      (R ⧸ Ideal.span {ϖ ^ m}) ≃ₐ[Ω]
        (Polynomial Ω ⧸ Ideal.span {(Polynomial.X : Polynomial Ω) ^ m})
  | 0 =>
    let htopR : Ideal.span {ϖ ^ 0} = ⊤ := by rw [pow_zero, Ideal.span_singleton_one]
    let htopP : Ideal.span {(Polynomial.X : Polynomial Ω) ^ 0} = ⊤ := by
      rw [pow_zero, Ideal.span_singleton_one]
    let _subR : Subsingleton (R ⧸ Ideal.span {ϖ ^ 0}) :=
      Ideal.Quotient.subsingleton_iff.mpr htopR
    let _subP : Subsingleton (Polynomial Ω ⧸ Ideal.span {(Polynomial.X : Polynomial Ω) ^ 0}) :=
      Ideal.Quotient.subsingleton_iff.mpr htopP
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => (mul_zero 0).symm
      map_add' := fun _ _ => (add_zero 0).symm
      commutes' := fun _ => Subsingleton.elim _ _ }
  | m₀ + 1 =>
    let eRes : Ω ≃+* IsLocalRing.ResidueField R := RingEquiv.ofBijective _ hres
    let φ0 : Polynomial Ω →ₐ[Ω] (R ⧸ Ideal.span {ϖ ^ (m₀ + 1)}) :=
      Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {ϖ ^ (m₀ + 1)}) ϖ)
    have hker : Ideal.span {(Polynomial.X : Polynomial Ω) ^ (m₀ + 1)} ≤ RingHom.ker φ0.toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      dsimp only [φ0]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X,
        ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    let φ : (Polynomial Ω ⧸ Ideal.span {(Polynomial.X : Polynomial Ω) ^ (m₀ + 1)}) →ₐ[Ω]
        (R ⧸ Ideal.span {ϖ ^ (m₀ + 1)}) :=
      Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial Ω) ^ (m₀ + 1)}) φ0 hker
    have hres_inj : Function.Injective (algebraMap Ω (IsLocalRing.ResidueField R)) :=
      RingHom.injective _
    have haeval_mem : ∀ m : ℕ, ∀ p : Polynomial Ω,
        Polynomial.aeval ϖ p ∈ Ideal.span {ϖ ^ m} ↔ Polynomial.X ^ m ∣ p := by
      intro m
      induction m with
      | zero =>
        intro p
        simp only [pow_zero, Ideal.span_singleton_one, Submodule.mem_top, one_dvd]
      | succ n ih =>
        intro p
        constructor
        · intro hp
          have hp_max : Polynomial.aeval ϖ p ∈ IsLocalRing.maximalIdeal R := by
            rw [hϖ.maximalIdeal_eq]
            exact (Ideal.span_singleton_le_span_singleton.mpr
              (dvd_pow_self ϖ (Nat.succ_ne_zero n))) hp
          have hp_decomp := congrArg (Polynomial.aeval (R := Ω) (A := R) ϖ)
            (Polynomial.X_mul_divX_add p)
          rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hp_decomp
          have h0_mem : algebraMap Ω R (p.coeff 0) ∈ IsLocalRing.maximalIdeal R := by
            have hX_mem : ϖ * Polynomial.aeval ϖ p.divX ∈ IsLocalRing.maximalIdeal R := by
              rw [hϖ.maximalIdeal_eq]
              exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
            have heq : algebraMap Ω R (p.coeff 0) =
                Polynomial.aeval ϖ p - ϖ * Polynomial.aeval ϖ p.divX :=
              eq_sub_of_add_eq' hp_decomp
            rw [heq]
            exact Ideal.sub_mem _ hp_max hX_mem
          have hc0 : p.coeff 0 = 0 := by
            apply hres_inj
            rw [IsScalarTower.algebraMap_apply Ω R (IsLocalRing.ResidueField R),
              map_zero (algebraMap Ω _), IsLocalRing.ResidueField.algebraMap_eq]
            exact (IsLocalRing.residue_eq_zero_iff _).mpr h0_mem
          have hp_mul : p = Polynomial.X * p.divX := by
            have hd := Polynomial.X_mul_divX_add p
            rw [hc0, map_zero, add_zero] at hd
            exact hd.symm
          rw [hp_mul, map_mul, Polynomial.aeval_X, Ideal.mem_span_singleton] at hp
          obtain ⟨s, hs⟩ := hp
          have hdiv_mem : Polynomial.aeval ϖ p.divX ∈ Ideal.span {ϖ ^ n} := by
            rw [Ideal.mem_span_singleton]
            refine ⟨s, ?_⟩
            apply mul_left_cancel₀ hϖ.ne_zero
            calc ϖ * Polynomial.aeval ϖ p.divX = ϖ ^ (n + 1) * s := hs
              _ = ϖ * (ϖ ^ n * s) := by rw [pow_succ', mul_assoc]
          have hdvd := (ih p.divX).mp hdiv_mem
          rw [hp_mul, pow_succ']
          exact mul_dvd_mul_left Polynomial.X hdvd
        · rintro ⟨q, rfl⟩
          rw [map_mul, map_pow, Polynomial.aeval_X]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hsurj_mod : ∀ m : ℕ, ∀ r : R,
        ∃ p : Polynomial Ω, r - Polynomial.aeval ϖ p ∈ Ideal.span {ϖ ^ m} := by
      intro m
      induction m with
      | zero =>
        intro r
        exact ⟨0, by rw [pow_zero, Ideal.span_singleton_one]; exact Submodule.mem_top⟩
      | succ n ih =>
        intro r
        let c₀ : Ω := eRes.symm (IsLocalRing.residue R r)
        have hdiff_max : r - algebraMap Ω R c₀ ∈ IsLocalRing.maximalIdeal R := by
          rw [← IsLocalRing.residue_eq_zero_iff, map_sub]
          have hc : IsLocalRing.residue R (algebraMap Ω R c₀) = IsLocalRing.residue R r := by
            change algebraMap Ω (IsLocalRing.ResidueField R) c₀ = IsLocalRing.residue R r
            exact eRes.apply_symm_apply (IsLocalRing.residue R r)
          rw [hc, sub_self]
        rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hdiff_max
        obtain ⟨r₁, hr₁⟩ := hdiff_max
        obtain ⟨p₁, hp₁⟩ := ih r₁
        rw [Ideal.mem_span_singleton] at hp₁
        obtain ⟨s, hs⟩ := hp₁
        refine ⟨Polynomial.C c₀ + Polynomial.X * p₁, ?_⟩
        rw [Ideal.mem_span_singleton]
        refine ⟨s, ?_⟩
        rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        calc r - (algebraMap Ω R c₀ + ϖ * Polynomial.aeval ϖ p₁)
            = (r - algebraMap Ω R c₀) - ϖ * Polynomial.aeval ϖ p₁ := by ring
          _ = ϖ * (r₁ - Polynomial.aeval ϖ p₁) := by rw [hr₁]; ring
          _ = ϖ * (ϖ ^ n * s) := by rw [hs]
          _ = ϖ ^ (n + 1) * s := by rw [pow_succ', mul_assoc]
    have hmk : ∀ p : Polynomial Ω, φ (Ideal.Quotient.mk _ p) =
        Ideal.Quotient.mk (Ideal.span {ϖ ^ (m₀ + 1)}) (Polynomial.aeval ϖ p) := by
      intro p
      change φ0 p = _
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, map_add, map_add]
      | monomial n c =>
        dsimp only [φ0]
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X,
          IsScalarTower.algebraMap_apply Ω R (R ⧸ Ideal.span {ϖ ^ (m₀ + 1)}),
          Ideal.Quotient.algebraMap_eq]
    have hbij : Function.Bijective φ := by
      constructor
      · intro a b hab
        rw [← sub_eq_zero, ← map_sub] at hab
        suffices hsub : a - b = 0 from sub_eq_zero.mp hsub
        obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (a - b)
        rw [← hp] at hab ⊢
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← haeval_mem (m₀ + 1) p]
        rw [hmk p, Ideal.Quotient.eq_zero_iff_mem] at hab
        exact hab
      · intro y
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨p, hp⟩ := hsurj_mod (m₀ + 1) r
        refine ⟨Ideal.Quotient.mk _ p, ?_⟩
        rw [hmk p, Ideal.Quotient.eq]
        exact (neg_sub r (Polynomial.aeval ϖ p)) ▸ Submodule.neg_mem _ hp
    (AlgEquiv.ofBijective φ hbij).symm

/-- Quotient of a DVR `R` with residue field `Ω` by `(ϖ^m)` is `Ω`-algebra isomorphic to
`Ω[[X]] / (X^m)`, sending `mk ϖ` to `mk X`. -/
def dvrQuotEquivPowerSeriesQuot {Ω R : Type u} [Field Ω] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra Ω R] (ϖ : R) (hϖ : Irreducible ϖ)
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R))) (m : ℕ) :
    (R ⧸ Ideal.span {ϖ ^ m}) ≃ₐ[Ω]
      (PowerSeries Ω ⧸ Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ m}) :=
  (dvrQuotEquivPolynomialQuot ϖ hϖ hres m).trans (powerSeriesQuotEquivPolynomialQuot Ω m).symm

@[simp]
theorem dvrQuotEquivPowerSeriesQuot_mk_uniformizer {Ω R : Type u} [Field Ω] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra Ω R] (ϖ : R) (hϖ : Irreducible ϖ)
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R))) (m : ℕ) :
    dvrQuotEquivPowerSeriesQuot ϖ hϖ hres m (Ideal.Quotient.mk _ ϖ) =
      Ideal.Quotient.mk _ PowerSeries.X := by
  dsimp only [dvrQuotEquivPowerSeriesQuot, AlgEquiv.trans_apply]
  apply (powerSeriesQuotEquivPolynomialQuot Ω m).injective
  rw [(powerSeriesQuotEquivPolynomialQuot Ω m).apply_symm_apply,
    powerSeriesQuotEquivPolynomialQuot_mk_X]
  cases m with
  | zero =>
    have htopP : Ideal.span {(Polynomial.X : Polynomial Ω) ^ 0} = ⊤ := by
      rw [pow_zero, Ideal.span_singleton_one]
    exact @Subsingleton.elim _ (Ideal.Quotient.subsingleton_iff.mpr htopP) _ _
  | succ m₀ =>
    dsimp only [dvrQuotEquivPolynomialQuot]
    rw [AlgEquiv.symm_apply_eq]
    exact (Polynomial.aeval_X (Ideal.Quotient.mk (Ideal.span {ϖ ^ (m₀ + 1)}) ϖ)).symm

/-- Composing a nonzero linear functional with a surjective linear map remains nonzero. -/
theorem linearMap_comp_ne_zero_of_surjective {Ω V W : Type*} [Field Ω] [AddCommGroup V]
    [AddCommGroup W] [Module Ω V] [Module Ω W] {f : V →ₗ[Ω] Ω} {g : W →ₗ[Ω] V}
    (hf : f ≠ 0) (hg : Function.Surjective g) : f.comp g ≠ 0 := by
  intro h0
  apply hf
  ext v
  obtain ⟨w, rfl⟩ := hg v
  exact congrArg (fun φ : W →ₗ[Ω] Ω => φ w) h0

end DVRAndPowerSeries

section LocalizationAndArtinianCRT

/-- Single-point localization modulo `(m)`: when `p` is maximal in `R` and the unique prime ideal
containing `m`, `R ⧸ (m) ≃ₐ[k] S ⧸ (algebraMap R S m)` for `[IsLocalization.AtPrime S p]`. -/
def quotAlgEquivOfUniquePrime {k R S : Type u} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (p : Ideal R) [p.IsMaximal] [IsLocalization.AtPrime S p] (m : R)
    (hm_unique : ∀ q : Ideal R, q.IsPrime → m ∈ q → q = p) :
    (R ⧸ Ideal.span {m}) ≃ₐ[k] (S ⧸ Ideal.span {algebraMap R S m}) := by
  by_cases hmp : m ∈ p
  · have hunit : ∀ s ∈ p.primeCompl, IsUnit (Ideal.Quotient.mk (Ideal.span {m}) s) := by
      intro s hs
      have htop : Ideal.span {m} ⊔ Ideal.span {s} = ⊤ := by
        by_contra hne
        obtain ⟨q, hq_max, hq_le⟩ := Ideal.exists_le_maximal _ hne
        have hqm : m ∈ q := hq_le (Submodule.mem_sup_left (Ideal.subset_span rfl))
        have hqs : s ∈ q := hq_le (Submodule.mem_sup_right (Ideal.subset_span rfl))
        have hqp : q = p := hm_unique q hq_max.isPrime hqm
        exact hs (hqp ▸ hqs)
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
      obtain ⟨a, ha, b, hb, hab⟩ := htop
      rw [Ideal.mem_span_singleton] at hb
      obtain ⟨u, rfl⟩ := hb
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ u, ?_⟩
      rw [← map_mul, Ideal.Quotient.mk_eq_one_iff_sub_mem]
      have h1 : s * u - 1 = -a := by rw [← hab]; ring
      rw [h1]
      exact Submodule.neg_mem _ ha
    let toS : (R ⧸ Ideal.span {m}) →ₐ[k] (S ⧸ Ideal.span {algebraMap R S m}) :=
      Ideal.Quotient.liftₐ (Ideal.span {m})
        ((Ideal.Quotient.mkₐ k _).comp (IsScalarTower.toAlgHom k R S))
        (fun a ha => by
          change Ideal.Quotient.mk _ (algebraMap R S a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          rw [Ideal.mem_span_singleton] at ha
          obtain ⟨u, rfl⟩ := ha
          exact ⟨algebraMap R S u, by rw [map_mul]⟩)
    let liftS : S →ₐ[k] (R ⧸ Ideal.span {m}) :=
      { toRingHom := IsLocalization.lift (M := p.primeCompl)
          (g := (Ideal.Quotient.mk (Ideal.span {m})).comp (RingHom.id R))
          (fun ⟨s, hs⟩ => hunit s hs)
        commutes' := fun c => by
          rw [IsScalarTower.algebraMap_eq k R S, RingHom.comp_apply]
          change IsLocalization.lift (M := p.primeCompl)
              (g := (Ideal.Quotient.mk (Ideal.span {m})).comp (RingHom.id R))
              (fun ⟨s, hs⟩ => hunit s hs) (algebraMap R S (algebraMap k R c)) = _
          rw [IsLocalization.lift_eq]
          rfl }
    have hkerS : Ideal.span {algebraMap R S m} ≤ RingHom.ker liftS.toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change IsLocalization.lift (M := p.primeCompl)
          (g := (Ideal.Quotient.mk (Ideal.span {m})).comp (RingHom.id R))
          (fun ⟨s, hs⟩ => hunit s hs) (algebraMap R S m) = 0
      rw [IsLocalization.lift_eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    let fromS : (S ⧸ Ideal.span {algebraMap R S m}) →ₐ[k] (R ⧸ Ideal.span {m}) :=
      Ideal.Quotient.liftₐ (Ideal.span {algebraMap R S m}) liftS hkerS
    refine AlgEquiv.ofAlgHom toS fromS ?_ ?_
    · apply AlgHom.ext
      intro y
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨r, t, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl s
      change toS (fromS (Ideal.Quotient.mk _ (IsLocalization.mk' S r t))) =
        Ideal.Quotient.mk _ (IsLocalization.mk' S r t)
      have hfrom : fromS (Ideal.Quotient.mk _ (IsLocalization.mk' S r t)) =
          Ideal.Quotient.mk (Ideal.span {m}) r * ↑(hunit t.1 t.2).unit⁻¹ := by
        change IsLocalization.lift (M := p.primeCompl)
            (g := (Ideal.Quotient.mk (Ideal.span {m})).comp (RingHom.id R))
            (fun ⟨s, hs⟩ => hunit s hs) (IsLocalization.mk' S r t) = _
        rw [IsLocalization.lift_mk'_spec]
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [mul_comm (Ideal.Quotient.mk _ r), ← mul_assoc, (hunit t.1 t.2).mul_val_inv, one_mul]
      have hmk_mul : toS (Ideal.Quotient.mk _ t.1) * toS ↑(hunit t.1 t.2).unit⁻¹ = 1 := by
        rw [← map_mul, (hunit t.1 t.2).mul_val_inv, map_one]
      have hto_r : toS (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (algebraMap R S r) := rfl
      have hto_t : toS (Ideal.Quotient.mk _ t.1) = Ideal.Quotient.mk _ (algebraMap R S t.1) := rfl
      rw [hfrom, map_mul, hto_r]
      have ht_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {algebraMap R S m}) (algebraMap R S t.1)) :=
        (IsLocalization.map_units S t).map (Ideal.Quotient.mk _)
      apply ht_unit.mul_left_cancel
      rw [← hto_t, ← mul_assoc, mul_comm (toS (Ideal.Quotient.mk _ t.1)), mul_assoc, hmk_mul,
        mul_one, hto_t, ← map_mul (Ideal.Quotient.mk _), IsLocalization.mul_mk'_eq_mk'_of_mul,
        IsLocalization.mk'_mul_cancel_left]
    · apply AlgHom.ext
      intro x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change liftS (algebraMap R S r) = Ideal.Quotient.mk _ r
      change IsLocalization.lift (M := p.primeCompl)
          (g := (Ideal.Quotient.mk (Ideal.span {m})).comp (RingHom.id R))
          (fun ⟨s, hs⟩ => hunit s hs) (algebraMap R S r) = _
      rw [IsLocalization.lift_eq]
      rfl
  · have htopR : Ideal.span {m} = ⊤ := by
      by_contra hne
      obtain ⟨q, hq_max, hq_le⟩ := Ideal.exists_le_maximal _ hne
      have hqm : m ∈ q := hq_le (Ideal.subset_span rfl)
      exact hmp ((hm_unique q hq_max.isPrime hqm) ▸ hqm)
    have htopS : Ideal.span {algebraMap R S m} = ⊤ := by
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
      exact ((IsLocalization.AtPrime.isUnit_to_map_iff S p m).mpr hmp).exists_right_inv.imp
        fun u hu => hu.symm
    let _subR : Subsingleton (R ⧸ Ideal.span {m}) := Ideal.Quotient.subsingleton_iff.mpr htopR
    let _subS : Subsingleton (S ⧸ Ideal.span {algebraMap R S m}) :=
      Ideal.Quotient.subsingleton_iff.mpr htopS
    exact
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => (mul_zero 0).symm
        map_add' := fun _ _ => (add_zero 0).symm
        commutes' := fun _ => Subsingleton.elim _ _ }

@[simp]
theorem quotAlgEquivOfUniquePrime_mk {k R S : Type u} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (p : Ideal R) [p.IsMaximal] [IsLocalization.AtPrime S p] (m : R)
    (hm_unique : ∀ q : Ideal R, q.IsPrime → m ∈ q → q = p) (r : R) :
    quotAlgEquivOfUniquePrime (k := k) (S := S) p m hm_unique (Ideal.Quotient.mk _ r) =
      Ideal.Quotient.mk _ (algebraMap R S r) := by
  dsimp only [quotAlgEquivOfUniquePrime]
  split_ifs with hmp
  · rfl
  · have htopS : Ideal.span {algebraMap R S m} = ⊤ := by
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
      exact ((IsLocalization.AtPrime.isUnit_to_map_iff S p m).mpr hmp).exists_right_inv.imp
        fun u hu => hu.symm
    let _subS : Subsingleton (S ⧸ Ideal.span {algebraMap R S m}) :=
      Ideal.Quotient.subsingleton_iff.mpr htopS
    exact Subsingleton.elim _ _

/-- Artinian Chinese Remainder splitting of `A ⧸ I` over a field `Ω` into its localizations at the
finitely many maximal ideals of `A ⧸ I`. -/
def artinianQuotAlgEquivPiAtPrime {Ω A : Type u} [Field Ω] [CommRing A] [Algebra Ω A]
    (I : Ideal A) [FiniteDimensional Ω (A ⧸ I)]
    (S_loc : MaximalSpectrum (A ⧸ I) → Type u)
    [∀ M, CommRing (S_loc M)] [∀ M, Algebra Ω (S_loc M)] [∀ M, Algebra A (S_loc M)]
    [∀ M, IsScalarTower Ω A (S_loc M)]
    [∀ M, IsLocalization.AtPrime (S_loc M) (M.asIdeal.comap (Ideal.Quotient.mk I))] :
    (A ⧸ I) ≃ₐ[Ω]
      ∀ M : MaximalSpectrum (A ⧸ I), S_loc M ⧸ I.map (algebraMap A (S_loc M)) := by
  let B := A ⧸ I
  let _instArt : IsArtinianRing B := isArtinian_of_tower Ω inferInstance
  let _instFin : Finite (MaximalSpectrum B) := inferInstance
  let m : ℕ := Classical.choose (IsArtinianRing.isNilpotent_nilradical (R := B))
  have hm : nilradical B ^ m = ⊥ := Classical.choose_spec (IsArtinianRing.isNilpotent_nilradical (R := B))
  let n := m + 1
  have hn : nilradical B ^ n = ⊥ := by rw [pow_succ, hm, Ideal.bot_mul]
  let eqvPi : B ≃ₐ[Ω] ∀ M : MaximalSpectrum B, B ⧸ M.asIdeal ^ n :=
    ((AlgEquiv.quotientBot Ω B).symm.trans (Ideal.quotientEquivAlgOfEq Ω hn.symm)).trans
      { toRingEquiv := (IsArtinianRing.quotNilradicalPowEquivPi B n).toRingEquiv
        commutes' := fun _ => rfl }
  let compIso (M : MaximalSpectrum B) :
      (B ⧸ M.asIdeal ^ n) ≃ₐ[Ω] (S_loc M ⧸ I.map (algebraMap A (S_loc M))) := by
    let pM := M.asIdeal.comap (Ideal.Quotient.mk I)
    let toLoc : A →ₐ[Ω] (S_loc M ⧸ I.map (algebraMap A (S_loc M))) :=
      (Ideal.Quotient.mkₐ Ω _).comp (IsScalarTower.toAlgHom Ω A (S_loc M))
    have hkerI : I ≤ RingHom.ker toLoc.toRingHom := fun a ha => by
      rw [RingHom.mem_ker]
      change Ideal.Quotient.mk _ (algebraMap A (S_loc M) a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ ha
    let fromB : B →ₐ[Ω] (S_loc M ⧸ I.map (algebraMap A (S_loc M))) :=
      Ideal.Quotient.liftₐ I toLoc hkerI
    let _decM : DecidableEq (MaximalSpectrum B) := Classical.decEq _
    let eM_B : B := eqvPi.symm (Pi.single M 1)
    have heM_nmem : eM_B ∉ M.asIdeal := by
      intro hmem
      have hev : eqvPi eM_B M = 1 := by
        dsimp only [eM_B]
        rw [eqvPi.apply_symm_apply, Pi.single_eq_same]
      have hev_eq : (Ideal.Quotient.mk (M.asIdeal ^ n)) eM_B = 1 := hev
      have hsub : eM_B - 1 ∈ M.asIdeal ^ n := Ideal.Quotient.eq_zero_iff_mem.mp (by
        rw [map_sub, map_one, hev_eq, sub_self])
      have hle : M.asIdeal ^ n ≤ M.asIdeal := Ideal.pow_le_self (Nat.succ_ne_zero m)
      have h1mem : (1 : B) ∈ M.asIdeal := by
        have hsub1 := Ideal.sub_mem _ hmem (hle hsub)
        simpa using hsub1
      exact M.isMaximal.ne_top ((Ideal.eq_top_iff_one M.asIdeal).mpr h1mem)
    let sM : A := Classical.choose (Ideal.Quotient.mk_surjective eM_B)
    have hsM_eq : Ideal.Quotient.mk I sM = eM_B :=
      Classical.choose_spec (Ideal.Quotient.mk_surjective eM_B)
    have hsM_nmem : sM ∉ pM := fun hmem => heM_nmem (hsM_eq ▸ hmem)
    have hkerMn : M.asIdeal ^ n ≤ RingHom.ker fromB.toRingHom := by
      intro b hb
      rw [RingHom.mem_ker]
      have hprod0 : b * eM_B = 0 := by
        apply eqvPi.injective
        rw [map_mul, map_zero]
        ext M'
        by_cases hMM' : M' = M
        · subst hMM'
          have hb0 : eqvPi b M' = 0 := by
            change Ideal.Quotient.mk (M'.asIdeal ^ n) b = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hb
          simp [hb0]
        · have he0 : eqvPi eM_B M' = 0 := by
            dsimp only [eM_B]
            rw [eqvPi.apply_symm_apply, Pi.single_eq_of_ne hMM']
          simp [he0]
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      have ha_mem : a * sM ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hsM_eq]
        exact hprod0
      let sM_el : pM.primeCompl := ⟨sM, hsM_nmem⟩
      have hunit : IsUnit (Ideal.Quotient.mk (I.map (algebraMap A (S_loc M)))
          (algebraMap A (S_loc M) sM)) :=
        (IsLocalization.map_units (S_loc M) sM_el).map (Ideal.Quotient.mk _)
      have hmul0 : fromB (Ideal.Quotient.mk I a) *
          Ideal.Quotient.mk _ (algebraMap A (S_loc M) sM) = 0 := by
        change Ideal.Quotient.mk _ (algebraMap A (S_loc M) a * algebraMap A (S_loc M) sM) = 0
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ ha_mem
      exact hunit.mul_left_eq_zero.mp hmul0
    let fromB_quot : (B ⧸ M.asIdeal ^ n) →ₐ[Ω] (S_loc M ⧸ I.map (algebraMap A (S_loc M))) :=
      Ideal.Quotient.liftₐ (M.asIdeal ^ n) fromB hkerMn
    have hunit_mk : ∀ s ∈ pM.primeCompl, IsUnit (Ideal.Quotient.mk (M.asIdeal ^ n)
        (Ideal.Quotient.mk I s)) := by
      intro s hs
      have htop : M.asIdeal ^ n ⊔ Ideal.span {Ideal.Quotient.mk I s} = ⊤ := by
        by_contra hne
        obtain ⟨q, hq_max, hq_le⟩ := Ideal.exists_le_maximal _ hne
        have hqm : M.asIdeal ≤ q :=
          hq_max.isPrime.le_of_pow_le (le_sup_left.trans hq_le)
        have hsq : Ideal.Quotient.mk I s ∈ q := hq_le (Submodule.mem_sup_right (Ideal.subset_span rfl))
        exact hs (show Ideal.Quotient.mk I s ∈ M.asIdeal from
          (M.isMaximal.eq_of_le hq_max.ne_top hqm).symm ▸ hsq)
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
      obtain ⟨a, ha, b, hb, hab⟩ := htop
      rw [Ideal.mem_span_singleton] at hb
      obtain ⟨u, rfl⟩ := hb
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ u, ?_⟩
      rw [← map_mul, Ideal.Quotient.mk_eq_one_iff_sub_mem]
      have hdiff : Ideal.Quotient.mk I s * u - 1 = -a := by rw [← hab]; ring
      rw [hdiff]
      exact Submodule.neg_mem _ ha
    let toLocB : S_loc M →ₐ[Ω] (B ⧸ M.asIdeal ^ n) :=
      { toRingHom := IsLocalization.lift (M := pM.primeCompl)
          (g := (Ideal.Quotient.mk (M.asIdeal ^ n)).comp (Ideal.Quotient.mk I))
          (fun ⟨s, hs⟩ => hunit_mk s hs)
        commutes' := fun c => by
          rw [IsScalarTower.algebraMap_eq Ω A (S_loc M), RingHom.comp_apply]
          change IsLocalization.lift (M := pM.primeCompl)
              (g := (Ideal.Quotient.mk (M.asIdeal ^ n)).comp (Ideal.Quotient.mk I))
              (fun ⟨s, hs⟩ => hunit_mk s hs) (algebraMap A (S_loc M) (algebraMap Ω A c)) = _
          rw [IsLocalization.lift_eq]
          rfl }
    have hkerJ : I.map (algebraMap A (S_loc M)) ≤ RingHom.ker toLocB.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change IsLocalization.lift (M := pM.primeCompl)
          (g := (Ideal.Quotient.mk (M.asIdeal ^ n)).comp (Ideal.Quotient.mk I))
          (fun ⟨s, hs⟩ => hunit_mk s hs) (algebraMap A (S_loc M) a) = 0
      rw [IsLocalization.lift_eq, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha,
        map_zero]
    let toB_quot : (S_loc M ⧸ I.map (algebraMap A (S_loc M))) →ₐ[Ω] (B ⧸ M.asIdeal ^ n) :=
      Ideal.Quotient.liftₐ _ toLocB hkerJ
    refine AlgEquiv.ofAlgHom fromB_quot toB_quot ?_ ?_
    · apply AlgHom.ext; intro y
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨r, t, rfl⟩ := IsLocalization.exists_mk'_eq pM.primeCompl s
      have hto : toB_quot (Ideal.Quotient.mk _ (IsLocalization.mk' (S_loc M) r t)) =
          Ideal.Quotient.mk (M.asIdeal ^ n) (Ideal.Quotient.mk I r) *
            ↑(hunit_mk t.1 t.2).unit⁻¹ := by
        change IsLocalization.lift (M := pM.primeCompl)
            (g := (Ideal.Quotient.mk (M.asIdeal ^ n)).comp (Ideal.Quotient.mk I))
            (fun ⟨s, hs⟩ => hunit_mk s hs) (IsLocalization.mk' (S_loc M) r t) = _
        rw [IsLocalization.lift_mk'_spec]
        simp only [RingHom.comp_apply]
        rw [mul_comm (Ideal.Quotient.mk (M.asIdeal ^ n) (Ideal.Quotient.mk I r)), ← mul_assoc,
          (hunit_mk t.1 t.2).mul_val_inv, one_mul]
      have hfrom_t : fromB_quot (Ideal.Quotient.mk (M.asIdeal ^ n) (Ideal.Quotient.mk I t.1)) =
          Ideal.Quotient.mk _ (algebraMap A (S_loc M) t.1) := rfl
      have ht_unit : IsUnit (Ideal.Quotient.mk (I.map (algebraMap A (S_loc M)))
          (algebraMap A (S_loc M) t.1)) :=
        (IsLocalization.map_units (S_loc M) t).map (Ideal.Quotient.mk _)
      have hu_mul : Ideal.Quotient.mk (I.map (algebraMap A (S_loc M)))
            (algebraMap A (S_loc M) t.1) *
          fromB_quot ↑(hunit_mk t.1 t.2).unit⁻¹ = 1 := by
        rw [← hfrom_t, ← map_mul, (hunit_mk t.1 t.2).mul_val_inv, map_one]
      apply ht_unit.mul_left_cancel
      change Ideal.Quotient.mk _ (algebraMap A (S_loc M) t.1) *
          fromB_quot (toB_quot _) = _
      rw [hto, map_mul, mul_comm (fromB_quot (Ideal.Quotient.mk (M.asIdeal ^ n) (Ideal.Quotient.mk I r))),
        ← mul_assoc, hu_mul, one_mul]
      change Ideal.Quotient.mk _ (algebraMap A (S_loc M) r) =
        Ideal.Quotient.mk _ (algebraMap A (S_loc M) t.1) *
          Ideal.Quotient.mk _ (IsLocalization.mk' (S_loc M) r t)
      rw [← map_mul (Ideal.Quotient.mk _), IsLocalization.mul_mk'_eq_mk'_of_mul,
        IsLocalization.mk'_mul_cancel_left]
    · apply AlgHom.ext; intro x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      change IsLocalization.lift (M := pM.primeCompl)
          (g := (Ideal.Quotient.mk (M.asIdeal ^ n)).comp (Ideal.Quotient.mk I))
          (fun ⟨s, hs⟩ => hunit_mk s hs) (algebraMap A (S_loc M) a) = _
      rw [IsLocalization.lift_eq]
      rfl
  exact eqvPi.trans (AlgEquiv.piCongrRight compIso)

@[simp]
theorem artinianQuotAlgEquivPiAtPrime_mk {Ω A : Type u} [Field Ω] [CommRing A] [Algebra Ω A]
    (I : Ideal A) [FiniteDimensional Ω (A ⧸ I)]
    (S_loc : MaximalSpectrum (A ⧸ I) → Type u)
    [∀ M, CommRing (S_loc M)] [∀ M, Algebra Ω (S_loc M)] [∀ M, Algebra A (S_loc M)]
    [∀ M, IsScalarTower Ω A (S_loc M)]
    [∀ M, IsLocalization.AtPrime (S_loc M) (M.asIdeal.comap (Ideal.Quotient.mk I))]
    (a : A) (M : MaximalSpectrum (A ⧸ I)) :
    artinianQuotAlgEquivPiAtPrime (Ω := Ω) I S_loc (Ideal.Quotient.mk I a) M =
      Ideal.Quotient.mk _ (algebraMap A (S_loc M) a) := by
  dsimp only [artinianQuotAlgEquivPiAtPrime]
  rw [AlgEquiv.trans_apply, AlgEquiv.piCongrRight_apply]
  simp only [AlgEquiv.trans_apply, AlgEquiv.coe_mk, RingEquiv.toEquiv_eq_coe,
    AlgEquiv.toEquiv_eq_coe, AlgEquiv.quotientBot_symm_mk,
    IsArtinianRing.quotNilradicalPowEquivPi, Ideal.quotientEquivAlgOfEq_mk,
    AlgEquiv.ofAlgHom_apply]
  rfl

end LocalizationAndArtinianCRT

section HyperplaneAvoidance

/-- Finite union of proper subspaces of any vector space over an infinite field cannot cover the
whole space. -/
theorem exists_avoid_finite_subspaces {k : Type*} [Field k] [Infinite k]
    {V : Type*} [AddCommGroup V] [Module k V] (S : Finset (Submodule k V))
    (hproper : ∀ W ∈ S, W ≠ ⊤) : ∃ v : V, ∀ W ∈ S, v ∉ W := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert W S' hW_nmem ih =>
    obtain ⟨x, hx⟩ := ih (fun U hU => hproper U (Finset.mem_insert_of_mem hU))
    by_cases hxW : x ∈ W
    · have hWne : W ≠ ⊤ := hproper W (Finset.mem_insert_self W S')
      obtain ⟨y, hyW⟩ : ∃ y : V, y ∉ W := by
        by_contra h
        push Not at h
        exact hWne (eq_top_iff.mpr fun v _ => h v)
      have hfin_U : ∀ U ∈ insert W S', {t : k | x + t • y ∈ U}.Finite := by
        intro U hU
        refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => ?_
        by_contra hne
        have hdiff : (t₁ - t₂) • y ∈ U := by
          have : (t₁ - t₂) • y = (x + t₁ • y) - (x + t₂ • y) := by
            rw [sub_smul]; abel
          rw [this]
          exact U.sub_mem ht₁ ht₂
        have hyU : y ∈ U := by
          have hinv : (t₁ - t₂)⁻¹ • ((t₁ - t₂) • y) ∈ U := U.smul_mem _ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hinv
        have hxU : x ∈ U := by
          have : x = (x + t₁ • y) - t₁ • y := by abel
          rw [this]
          exact U.sub_mem ht₁ (U.smul_mem _ hyU)
        rcases Finset.mem_insert.mp hU with rfl | hU'
        · exact hyW hyU
        · exact hx U hU' hxU
      have hfin : (⋃ U ∈ insert W S', {t : k | x + t • y ∈ U}).Finite :=
        (Finset.finite_toSet (insert W S')).biUnion fun U hU => hfin_U U hU
      obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hfin).nonempty
      refine ⟨x + t • y, fun U hU hmem => ht.2 ?_⟩
      exact Set.mem_biUnion hU hmem
    · exact ⟨x, fun U hU => by
        rcases Finset.mem_insert.mp hU with rfl | hU'
        · exact hxW
        · exact hx U hU'⟩

/-- Base-change hyperplane avoidance: given finite-dimensional `V` over `[Infinite k]` and
finitely many proper `K`-subspaces of `K ⊗[k] V`, some `k`-vector `v : V` satisfies
`1 ⊗ₜ[k] v ∉ H` for all `H`. -/
theorem exists_avoid_finite_subspaces_baseChange {k K : Type u} [Field k] [Infinite k] [Field K]
    [Algebra k K] {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (S : Finset (Submodule K (K ⊗[k] V))) (hproper : ∀ H ∈ S, H ≠ ⊤) :
    ∃ v : V, ∀ H ∈ S, (1 : K) ⊗ₜ[k] v ∉ H := by
  classical
  let restrictH (H : Submodule K (K ⊗[k] V)) : Submodule k V :=
    { carrier := {v : V | (1 : K) ⊗ₜ[k] v ∈ H}
      add_mem' := fun {v₁ v₂} hv₁ hv₂ => by
        change (1 : K) ⊗ₜ[k] (v₁ + v₂) ∈ H
        rw [TensorProduct.tmul_add]
        exact H.add_mem hv₁ hv₂
      zero_mem' := by
        change (1 : K) ⊗ₜ[k] (0 : V) ∈ H
        rw [TensorProduct.tmul_zero]
        exact H.zero_mem
      smul_mem' := fun c {v} hv => by
        change (1 : K) ⊗ₜ[k] (c • v) ∈ H
        have heq : (1 : K) ⊗ₜ[k] (c • v) = (algebraMap k K c) • ((1 : K) ⊗ₜ[k] v) := by
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
            smul_eq_mul, mul_one]
        rw [heq]
        exact H.smul_mem (algebraMap k K c) hv }
  let b := Module.finBasis k V
  let bK := b.baseChange K
  have hproper_k : ∀ W ∈ S.image restrictH, W ≠ ⊤ := by
    intro W hW
    rw [Finset.mem_image] at hW
    obtain ⟨H, hH, rfl⟩ := hW
    intro htop
    apply hproper H hH
    rw [eq_top_iff, ← bK.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [Module.Basis.baseChange_apply]
    show b i ∈ restrictH H
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨v, hv⟩ := exists_avoid_finite_subspaces (S.image restrictH) hproper_k
  exact ⟨v, fun H hH hmem => hv (restrictH H) (Finset.mem_image_of_mem restrictH hH) hmem⟩

end HyperplaneAvoidance

end SimplyBranched.Deformation
