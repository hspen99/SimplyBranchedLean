/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.AffineChartExt
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.Basic
public import StacksFrontier.AlgebraicGeometry.Cohomology.Cech.AffineVanishing
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison
public import StacksFrontier.Topology.Sheaves.Cohomology.Locality.CohomologyVanishesLocally
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen
public import StacksFrontier.Topology.Sheaves.Modules.Exactness
public import StacksFrontier.Topology.Sheaves.Modules.Skyscraper
public import StacksFrontier.Topology.Sheaves.Modules.StalkSkyscraperAdjunction
public import StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleExtensionByZero
public import StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleExtensionByZeroExact
public import StacksFrontier.Topology.Sheaves.Stalk.Restrict

/-!
# Global `Ext²` vanishing and compatible Artinian lifts (Proposition 2.3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

attribute [local instance] HasDerivedCategory.standard

section GlobalExtVanishingAndTower

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct

section ExtVanishingHelpers

theorem opens_imF_top_eq {X : TopCat.{u}} (W : Opens X) :
    (TopCat.Presheaf.imF W).obj ⊤ = W := by
  simp

theorem opens_imF_le_self {X : TopCat.{u}} (W : Opens X)
    (T' : Opens (ExtensionByZeroModules.Usp W)) :
    (TopCat.Presheaf.imF W).obj T' ≤ W :=
  le_trans ((TopCat.Presheaf.imF W).monotone le_top) (opens_imF_top_eq W).le

/-- Evaluating a sheaf of `𝒪_X`-modules on an open `W` is naturally isomorphic to
`Hom_{𝒪_X}((j_W)_! 𝒪_W, -)` (topological-space version over an explicit sheaf of rings `O`). -/
def secF_iso_preadditiveCoyoneda_jShriekUnit_top {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (W : Opens X) :
    secF O W ≅
      preadditiveCoyoneda.obj (Opposite.op
        ((ExtensionByZeroModules.jShriek W O).obj
          (SheafOfModules.unit (ExtensionByZeroModules.resRing W O)))) := by
  let jUnit := (ExtensionByZeroModules.jShriek W O).obj
    (SheafOfModules.unit (ExtensionByZeroModules.resRing W O))
  let toSection (M : SheafOfModules.{u} O) (s : M.val.obj (op W)) :
      ((ExtensionByZeroModules.jStar W O).obj M).sections :=
    PresheafOfModules.sectionsMk
      (fun T' => M.val.presheaf.map (homOfLE (opens_imF_le_self W T'.unop)).op s)
      (fun {T₁' T₂'} g => by
        have hm : (homOfLE (opens_imF_le_self W T₁'.unop)).op ≫
            ((TopCat.Presheaf.imF W).map g.unop).op =
            (homOfLE (opens_imF_le_self W T₂'.unop)).op := Subsingleton.elim _ _
        have h1 := ConcreteCategory.comp_apply
          (M.val.presheaf.map (homOfLE (opens_imF_le_self W T₁'.unop)).op)
          (M.val.presheaf.map ((TopCat.Presheaf.imF W).map g.unop).op) s
        have h2 := ConcreteCategory.congr_hom
          ((M.val.presheaf.map_comp (homOfLE (opens_imF_le_self W T₁'.unop)).op
            ((TopCat.Presheaf.imF W).map g.unop).op).symm.trans
            (congrArg M.val.presheaf.map hm)) s
        exact h1.symm.trans h2)
  let ofMor (M : SheafOfModules.{u} O) (φ : jUnit ⟶ M) : M.val.obj (op W) :=
    M.val.presheaf.map (eqToHom (congrArg op (opens_imF_top_eq W)))
      ((((ExtensionByZeroModules.jStar W O).obj M).unitHomEquiv
        ((ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M φ)).val (op ⊤))
  let compEquiv (M : SheafOfModules.{u} O) :
      (jUnit ⟶ M) ≃+ ↥((secF O W).obj M) :=
    { toFun := ofMor M
      invFun := fun s => ((ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M).symm
        ((((ExtensionByZeroModules.jStar W O).obj M).unitHomEquiv).symm (toSection M s))
      left_inv := fun φ => by
        refine ((ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M).injective ?_
        rw [Equiv.apply_symm_apply]
        refine ((ExtensionByZeroModules.jStar W O).obj M).unitHomEquiv.injective ?_
        rw [Equiv.apply_symm_apply]
        ext T'
        have hmor : (eqToHom (congrArg op (opens_imF_top_eq W)) ≫
            (homOfLE (opens_imF_le_self W T'.unop)).op :
            op ((TopCat.Presheaf.imF W).obj ⊤) ⟶ op ((TopCat.Presheaf.imF W).obj T'.unop)) =
            ((TopCat.Presheaf.imF W).map (homOfLE (le_top : T'.unop ≤ ⊤))).op :=
          Subsingleton.elim _ _
        let z := (((ExtensionByZeroModules.jStar W O).obj M).unitHomEquiv
          ((ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M φ)).val (op ⊤)
        have h1 := ConcreteCategory.comp_apply
          (M.val.presheaf.map (eqToHom (congrArg op (opens_imF_top_eq W))))
          (M.val.presheaf.map (homOfLE (opens_imF_le_self W T'.unop)).op) z
        have h2 := ConcreteCategory.congr_hom
          ((M.val.presheaf.map_comp (eqToHom (congrArg op (opens_imF_top_eq W)))
            (homOfLE (opens_imF_le_self W T'.unop)).op).symm.trans
            (congrArg M.val.presheaf.map hmor)) z
        set g := (ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M φ
        have hnat := PresheafOfModules.naturality_apply g.val
          (homOfLE (le_top : T'.unop ≤ ⊤)).op
          (1 : (ExtensionByZeroModules.resRing W O).obj.obj (op ⊤))
        erw [PresheafOfModules.unit_map_one] at hnat
        exact h1.symm.trans (h2.trans hnat.symm)
      right_inv := fun s => by
        let t := toSection M s
        have h1 : (((ExtensionByZeroModules.jStar W O).obj M).unitHomEquiv
            ((ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M
              (((ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M).symm
                ((((ExtensionByZeroModules.jStar W O).obj M).unitHomEquiv).symm t)))).val (op ⊤) =
            t.val (op ⊤) := by
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have h2 : M.val.presheaf.map (eqToHom (congrArg op (opens_imF_top_eq W)))
            (M.val.presheaf.map (homOfLE (opens_imF_le_self W ⊤)).op s) = s := by
          have hc1 := ConcreteCategory.comp_apply
            (M.val.presheaf.map (homOfLE (opens_imF_le_self W ⊤)).op)
            (M.val.presheaf.map (eqToHom (congrArg op (opens_imF_top_eq W)))) s
          have hid : ((homOfLE (opens_imF_le_self W ⊤)).op ≫
              eqToHom (congrArg op (opens_imF_top_eq W)) : op W ⟶ op W) = 𝟙 (op W) :=
            Subsingleton.elim _ _
          have hc2 := ConcreteCategory.congr_hom
            ((M.val.presheaf.map_comp _ _).symm.trans
              ((congrArg M.val.presheaf.map hid).trans (M.val.presheaf.map_id (op W)))) s
          exact hc1.symm.trans (hc2.trans (ConcreteCategory.id_apply s))
        exact (congrArg (M.val.presheaf.map (eqToHom (congrArg op (opens_imF_top_eq W)))).hom
          h1).trans h2
      map_add' := fun φ₁ φ₂ => by
        have hadj : (ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M
            (φ₁ + φ₂) =
            (ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M φ₁ +
            (ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M φ₂ := by
          simp only [Adjunction.homEquiv_unit, Functor.map_add, Preadditive.comp_add]
        have hunit : ∀ g₁ g₂ : SheafOfModules.unit (ExtensionByZeroModules.resRing W O) ⟶
            (ExtensionByZeroModules.jStar W O).obj M,
            ((((ExtensionByZeroModules.jStar W O).obj M).unitHomEquiv (g₁ + g₂)).val (op ⊤)) =
            (((ExtensionByZeroModules.jStar W O).obj M).unitHomEquiv g₁).val (op ⊤) +
            (((ExtensionByZeroModules.jStar W O).obj M).unitHomEquiv g₂).val (op ⊤) :=
          fun _ _ => rfl
        have hsum : (((ExtensionByZeroModules.jStar W O).obj M).unitHomEquiv
            ((ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M (φ₁ + φ₂))).val
              (op ⊤) =
            (((ExtensionByZeroModules.jStar W O).obj M).unitHomEquiv
              ((ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M φ₁)).val (op ⊤) +
            (((ExtensionByZeroModules.jStar W O).obj M).unitHomEquiv
              ((ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M φ₂)).val (op ⊤) := by
          rw [hadj, hunit]
        exact (congrArg (M.val.presheaf.map (eqToHom (congrArg op (opens_imF_top_eq W)))).hom
          hsum).trans
          (map_add (M.val.presheaf.map (eqToHom (congrArg op (opens_imF_top_eq W)))).hom _ _) }
  refine (NatIso.ofComponents (fun M => (compEquiv M).toAddCommGrpIso) (fun {M₁ M₂} p => ?_)).symm
  ext φ
  change ofMor M₂ (φ ≫ p) = (p.val.app (op W)) (ofMor M₁ φ)
  have hadj : (ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M₂ (φ ≫ p) =
      (ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M₁ φ ≫
        (ExtensionByZeroModules.jStar W O).map p :=
    Adjunction.homEquiv_naturality_right _ _ _
  have h1 : ofMor M₂ (φ ≫ p) =
      M₂.val.presheaf.map (eqToHom (congrArg op (opens_imF_top_eq W)))
        (p.val.app (op ((TopCat.Presheaf.imF W).obj ⊤))
          ((((ExtensionByZeroModules.jStar W O).obj M₁).unitHomEquiv
            ((ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M₁ φ)).val (op ⊤))) := by
    change M₂.val.presheaf.map (eqToHom (congrArg op (opens_imF_top_eq W)))
      ((((ExtensionByZeroModules.jStar W O).obj M₂).unitHomEquiv
        ((ExtensionByZeroModules.jShriekAdjunction W O).homEquiv _ M₂ (φ ≫ p))).val
          (op ⊤)) = _
    rw [hadj]
    rfl
  exact h1.trans (PresheafOfModules.naturality_apply p.val
    (eqToHom (congrArg op (opens_imF_top_eq W))) _).symm

/-- Evaluating a sheaf of `𝒪_X`-modules on an open `W` is naturally isomorphic to
`Hom_{𝒪_X}((j_W)_! 𝒪_W, -)`. -/
def secF_iso_preadditiveCoyoneda_jShriekUnit (X : Scheme.{u}) (W : X.Opens) :
    secF X.ringCatSheaf W ≅
      preadditiveCoyoneda.obj (Opposite.op
        ((ExtensionByZeroModules.jShriek W X.ringCatSheaf).obj
          (SheafOfModules.unit (ExtensionByZeroModules.resRing W X.ringCatSheaf)))) :=
  secF_iso_preadditiveCoyoneda_jShriekUnit_top
    (X := X.toPresheafedSpace.carrier) X.ringCatSheaf W

/-- For an affine open `W` of a scheme `X`, a quasi-coherent module `G`, and `n > 0`,
`Ext^n_{𝒪_X}((j_W)_! 𝒪_W, G) = 0`. -/
theorem ext_jShriekUnit_eq_zero_of_pos (X : Scheme.{u}) (W : X.Opens) (hW : IsAffineOpen W)
    (G : SheafOfModules.{u} X.ringCatSheaf)
    [hG : (G : X.Modules).IsQuasicoherent] (n : ℕ) (hn : 0 < n)
    (ξ : Abelian.Ext.{u} ((ExtensionByZeroModules.jShriek W X.ringCatSheaf).obj
      (SheafOfModules.unit (ExtensionByZeroModules.resRing W X.ringCatSheaf))) G n) :
    ξ = 0 := by
  let jUnit := (ExtensionByZeroModules.jShriek W X.ringCatSheaf).obj
    (SheafOfModules.unit (ExtensionByZeroModules.resRing W X.ringCatSheaf))
  obtain ⟨e⟩ := ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived
    (secF X.ringCatSheaf W) jUnit (secF_iso_preadditiveCoyoneda_jShriekUnit X W) n
  have h0 : IsZero (Hgroup X.ringCatSheaf W n G) :=
    @Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X (G : X.Modules) hG W hW n hn
  have h0' : IsZero ((Abelian.extFunctorObj jUnit n).obj G) :=
    h0.of_iso (e.app G)
  have hid : (𝟙 ((Abelian.extFunctorObj jUnit n).obj G)) = 0 := h0'.eq_of_src _ _
  exact congrArg (fun φ : (Abelian.extFunctorObj jUnit n).obj G ⟶ _ => φ.hom ξ) hid

/-- If `S` is a short exact sequence `0 → j_! 𝒪_W → j_! 𝒪_W → F → 0` with `W` affine and `G`
quasi-coherent, then `Ext²(F, G) = 0`. -/
theorem ext_shortExact_jShriekUnit_eq_zero (X : Scheme.{u}) (W : X.Opens) (hW : IsAffineOpen W)
    (G : SheafOfModules.{u} X.ringCatSheaf) [hG : (G : X.Modules).IsQuasicoherent]
    (S : ShortComplex (SheafOfModules.{u} X.ringCatSheaf))
    (hS : S.ShortExact)
    (hX₁ : S.X₁ = (ExtensionByZeroModules.jShriek W X.ringCatSheaf).obj
      (SheafOfModules.unit (ExtensionByZeroModules.resRing W X.ringCatSheaf)))
    (hX₂ : S.X₂ = (ExtensionByZeroModules.jShriek W X.ringCatSheaf).obj
      (SheafOfModules.unit (ExtensionByZeroModules.resRing W X.ringCatSheaf)))
    (ξ : Abelian.Ext.{u} S.X₃ G 2) : ξ = 0 := by
  have hex := Abelian.Ext.contravariant_sequence_exact₃' hS G 1 2 (by omega)
  rw [ShortComplex.ab_exact_iff_function_exact] at hex
  have hcast0 : ∀ {M₁ M₂ : SheafOfModules.{u} X.ringCatSheaf} {m : ℕ} (hM : M₁ = M₂)
      (y : Abelian.Ext.{u} M₁ G m), (∀ z : Abelian.Ext.{u} M₂ G m, z = 0) → y = 0 := by
    intro M₁ M₂ m hM y hz
    cases hM
    exact hz y
  have hzero₂ : ((Abelian.Ext.mk₀ S.g).precomp G (zero_add 2)) ξ = 0 :=
    hcast0 hX₂ _ (fun z => ext_jShriekUnit_eq_zero_of_pos X W hW G 2 (by omega) z)
  obtain ⟨η, hη⟩ := (hex ξ).mp hzero₂
  have hη0 : η = 0 :=
    hcast0 hX₁ _ (fun z => ext_jShriekUnit_eq_zero_of_pos X W hW G 1 (by omega) z)
  rw [← hη, hη0, map_zero]

end ExtVanishingHelpers

section StalkDifferentialsIso

noncomputable def ringStalkRingCatIso (X : Scheme.{u}) (x : X) :
    TopCat.Presheaf.stalk (C := RingCat.{u}) (structureSheafRing X.toRingedSpace).obj x ≅
      (forget₂ CommRingCat.{u} RingCat.{u}).obj (X.presheaf.stalk x) :=
  IsColimit.coconePointUniqueUpToIso
    (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ (structureSheafRing X.toRingedSpace).obj))
    (isColimitOfPreserves (forget₂ CommRingCat.{u} RingCat.{u})
      (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ X.presheaf)))

/-- The canonical ring isomorphism identifying the `RingCat`-stalk of `structureSheafRing X`
with `X.presheaf.stalk x`. -/
@[instance_reducible]
def ringStalkRingEquiv (X : Scheme.{u}) (x : X) :
    TopCat.Presheaf.stalk (C := RingCat.{u}) (structureSheafRing X.toRingedSpace).obj x ≃+*
      X.presheaf.stalk x :=
  (ringStalkRingCatIso X x).ringCatIsoToRingEquiv

theorem ringStalkRingEquiv_germ (X : Scheme.{u}) (x : X) (U : X.Opens) (hx : x ∈ U)
    (r : Γ(X, U)) :
    ringStalkRingEquiv X x ((TopCat.Presheaf.germ (C := RingCat.{u})
      (structureSheafRing X.toRingedSpace).obj U x hx).hom r) =
      (X.presheaf.germ U x hx).hom r := by
  change ((ringStalkRingCatIso X x).hom.hom)
      ((colimit.ι ((OpenNhds.inclusion x).op ⋙
        (structureSheafRing X.toRingedSpace).obj) (op ⟨U, hx⟩)).hom r) = _
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ (structureSheafRing X.toRingedSpace).obj))
    (isColimitOfPreserves (forget₂ CommRingCat.{u} RingCat.{u})
      (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ X.presheaf)))
    (op ⟨U, hx⟩)
  exact (ConcreteCategory.comp_apply
    (colimit.ι ((OpenNhds.inclusion x).op ⋙ (structureSheafRing X.toRingedSpace).obj) (op ⟨U, hx⟩))
    (ringStalkRingCatIso X x).hom r).symm.trans (ConcreteCategory.congr_hom h r)

@[instance_reducible]
def stalkObjSchemeModule (X : Scheme.{u}) (x : X)
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) :
    Module (X.presheaf.stalk x)
      (AlgebraicGeometry.SheafOfModules.stalkObj (structureSheafRing X.toRingedSpace) x M) :=
  Module.compHom _ (ringStalkRingEquiv X x).symm.toRingHom

@[instance_reducible]
def stalkObjSchemeBaseModule {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) :
    Module (S.presheaf.stalk (f x))
      (AlgebraicGeometry.SheafOfModules.stalkObj (structureSheafRing X.toRingedSpace) x M) :=
  @Module.compHom (X.presheaf.stalk x) (S.presheaf.stalk (f x)) _ _ _
    (stalkObjSchemeModule X x M) _ (f.stalkMap x).hom

theorem stalkObjSchemeModule_smul (X : Scheme.{u}) (x : X)
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (U : X.Opens) (hx : x ∈ U) (r : Γ(X, U)) (m : M.val.obj (op U)) :
    @HSMul.hSMul _ _ _
      (@instHSMul _ _ (stalkObjSchemeModule X x M).toSMul)
      ((X.presheaf.germ U x hx).hom r)
      ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M.val.presheaf U x hx).hom m) =
      (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M.val.presheaf U x hx).hom (r • m) := by
  have hg := AlgebraicGeometry.SheafOfModules.germ_hom_smul
    (structureSheafRing X.toRingedSpace) x M.val U hx r m
  have hr : (ringStalkRingEquiv X x).symm ((X.presheaf.germ U x hx).hom r) =
      (TopCat.Presheaf.germ (C := RingCat.{u})
        (structureSheafRing X.toRingedSpace).obj U x hx).hom r :=
    (ringStalkRingEquiv X x).symm_apply_eq.mpr (ringStalkRingEquiv_germ X x U hx r).symm
  change ((ringStalkRingEquiv X x).symm ((X.presheaf.germ U x hx).hom r)) •
      ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M.val.presheaf U x hx).hom m) = _
  rw [hr]
  exact hg.symm

/-- Auxiliary derivation on the stalk `𝒪_{X, x}` into the stalk of `moduleOfDifferentials`,
mapping `germ r` to `germ (d r)`. -/
def stalkKaehlerDerivation {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    let _ := schemeStalkAlgebra f x
    let _ := stalkObjSchemeModule X x
      (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials f.toLRSHom.toShHom)
    let _ := stalkObjSchemeBaseModule f x
      (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials f.toLRSHom.toShHom)
    Derivation (S.presheaf.stalk (f x)) (X.presheaf.stalk x)
      (AlgebraicGeometry.SheafOfModules.stalkObj (structureSheafRing X.toRingedSpace) x
        (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials f.toLRSHom.toShHom)) := by
  let _ := schemeStalkAlgebra f x
  let h := f.toLRSHom.toShHom
  let O := structureSheafRing X.toRingedSpace
  let Ω := Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials h
  let _ := stalkObjSchemeModule X x Ω
  let _ := stalkObjSchemeBaseModule f x Ω
  have hd_germ_eq : ∀ {U₁ U₂ : X.Opens} (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂)
      (r₁ : Γ(X, U₁)) (r₂ : Γ(X, U₂)),
      (X.presheaf.germ U₁ x hx₁).hom r₁ = (X.presheaf.germ U₂ x hx₂).hom r₂ →
      (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω.val.presheaf U₁ x hx₁).hom
          ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d r₁) =
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω.val.presheaf U₂ x hx₂).hom
          ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d r₂) := by
    intro U₁ U₂ hx₁ hx₂ r₁ r₂ hrg
    obtain ⟨W, hxW, i₁, i₂, hi⟩ := TopCat.Presheaf.germ_eq X.presheaf x hx₁ hx₂ r₁ r₂ hrg
    have hd₁ := (Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d_map i₁.op r₁
    have hd₂ := (Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d_map i₂.op r₂
    have hdeq : Ω.val.presheaf.map i₁.op
        ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d r₁) =
        Ω.val.presheaf.map i₂.op
        ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d r₂) :=
      hd₁.symm.trans ((congrArg
        ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d (X := op W)) hi).trans hd₂)
    calc
      (TopCat.Presheaf.germ Ω.val.presheaf U₁ x hx₁).hom _ =
          (TopCat.Presheaf.germ Ω.val.presheaf W x hxW).hom (Ω.val.presheaf.map i₁.op _) :=
        (TopCat.Presheaf.germ_res_apply Ω.val.presheaf i₁ x hxW _).symm
      _ = (TopCat.Presheaf.germ Ω.val.presheaf W x hxW).hom (Ω.val.presheaf.map i₂.op _) :=
        congrArg _ hdeq
      _ = (TopCat.Presheaf.germ Ω.val.presheaf U₂ x hx₂).hom _ :=
        TopCat.Presheaf.germ_res_apply Ω.val.presheaf i₂ x hxW _
  let raw_d (z : X.presheaf.stalk x) :
      AlgebraicGeometry.SheafOfModules.stalkObj O x Ω :=
    let U := (TopCat.Presheaf.exists_germ_eq X.presheaf z).choose
    let hxU := (TopCat.Presheaf.exists_germ_eq X.presheaf z).choose_spec.choose
    let r := (TopCat.Presheaf.exists_germ_eq X.presheaf z).choose_spec.choose_spec.choose
    (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω.val.presheaf U x hxU).hom
      ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d r)
  have hraw_germ : ∀ (U : X.Opens) (hx : x ∈ U) (r : Γ(X, U)),
      raw_d ((X.presheaf.germ U x hx).hom r) =
      (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω.val.presheaf U x hx).hom
        ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d r) := by
    intro U hx r
    have hsp := (TopCat.Presheaf.exists_germ_eq X.presheaf
      ((X.presheaf.germ U x hx).hom r)).choose_spec.choose_spec.choose_spec
    exact hd_germ_eq _ hx _ r hsp
  have hleibniz : ∀ z₁ z₂ : X.presheaf.stalk x,
      raw_d (z₁ * z₂) = z₁ • raw_d z₂ + z₂ • raw_d z₁ := fun z₁ z₂ => by
    obtain ⟨U₁, hx₁, r₁, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf z₁
    obtain ⟨U₂, hx₂, r₂, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf z₂
    let W := U₁ ⊓ U₂
    have hxW : x ∈ W := ⟨hx₁, hx₂⟩
    let r₁' := (X.presheaf.map (homOfLE inf_le_left : W ⟶ U₁).op).hom r₁
    let r₂' := (X.presheaf.map (homOfLE inf_le_right : W ⟶ U₂).op).hom r₂
    have hg₁ : (X.presheaf.germ U₁ x hx₁).hom r₁ = (X.presheaf.germ W x hxW).hom r₁' :=
      (TopCat.Presheaf.germ_res_apply X.presheaf _ x hxW r₁).symm
    have hg₂ : (X.presheaf.germ U₂ x hx₂).hom r₂ = (X.presheaf.germ W x hxW).hom r₂' :=
      (TopCat.Presheaf.germ_res_apply X.presheaf _ x hxW r₂).symm
    have hmul_eq : (X.presheaf.germ U₁ x hx₁).hom r₁ * (X.presheaf.germ U₂ x hx₂).hom r₂ =
        (X.presheaf.germ W x hxW).hom (r₁' * r₂') :=
      (congrArg₂ (· * ·) hg₁ hg₂).trans (map_mul (X.presheaf.germ W x hxW).hom r₁' r₂').symm
    have ht1 : (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω.val.presheaf W x hxW).hom
        (r₁' • (Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d r₂') =
        ((X.presheaf.germ U₁ x hx₁).hom r₁) •
          raw_d ((X.presheaf.germ U₂ x hx₂).hom r₂) := by
      refine (stalkObjSchemeModule_smul X x Ω W hxW r₁' _).symm.trans ?_
      exact congrArg₂ (· • ·) hg₁.symm
        ((congrArg raw_d hg₂).trans (hraw_germ W hxW r₂')).symm
    have ht2 : (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω.val.presheaf W x hxW).hom
        (r₂' • (Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d r₁') =
        ((X.presheaf.germ U₂ x hx₂).hom r₂) •
          raw_d ((X.presheaf.germ U₁ x hx₁).hom r₁) := by
      refine (stalkObjSchemeModule_smul X x Ω W hxW r₂' _).symm.trans ?_
      exact congrArg₂ (· • ·) hg₂.symm
        ((congrArg raw_d hg₁).trans (hraw_germ W hxW r₁')).symm
    exact (congrArg raw_d hmul_eq).trans ((hraw_germ W hxW (r₁' * r₂')).trans
      ((congrArg _
        ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d_mul r₁' r₂')).trans
        ((map_add _ _ _).trans (congrArg₂ (· + ·) ht1 ht2))))
  have hmap_alg : ∀ a : S.presheaf.stalk (f x), raw_d (algebraMap _ _ a) = 0 := fun a => by
    obtain ⟨V', hxV', s, rfl⟩ := TopCat.Presheaf.exists_germ_eq S.presheaf a
    have halg : algebraMap (S.presheaf.stalk (f x)) (X.presheaf.stalk x)
        ((S.presheaf.germ V' (f x) hxV').hom s) =
        (X.presheaf.germ (f ⁻¹ᵁ V') x hxV').hom ((f.app V').hom s) :=
      f.germ_stalkMap_apply V' x hxV' s
    have h0 := (Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d_app
      (((Stacks.Smooth.inverseImageUnit f).hom.app (op V')).hom s)
    erw [Stacks.Smooth.inverseImageStructureApp_unit f V' s] at h0
    exact (congrArg raw_d halg).trans ((hraw_germ _ _ _).trans ((congrArg _ h0).trans (map_zero _)))
  exact
    { toFun := raw_d
      map_add' := fun z₁ z₂ => by
        obtain ⟨U₁, hx₁, r₁, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf z₁
        obtain ⟨U₂, hx₂, r₂, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf z₂
        let W := U₁ ⊓ U₂
        have hxW : x ∈ W := ⟨hx₁, hx₂⟩
        let r₁' := (X.presheaf.map (homOfLE inf_le_left : W ⟶ U₁).op).hom r₁
        let r₂' := (X.presheaf.map (homOfLE inf_le_right : W ⟶ U₂).op).hom r₂
        have hg₁ : (X.presheaf.germ U₁ x hx₁).hom r₁ = (X.presheaf.germ W x hxW).hom r₁' :=
          (TopCat.Presheaf.germ_res_apply X.presheaf _ x hxW r₁).symm
        have hg₂ : (X.presheaf.germ U₂ x hx₂).hom r₂ = (X.presheaf.germ W x hxW).hom r₂' :=
          (TopCat.Presheaf.germ_res_apply X.presheaf _ x hxW r₂).symm
        have hadd_eq : (X.presheaf.germ U₁ x hx₁).hom r₁ + (X.presheaf.germ U₂ x hx₂).hom r₂ =
            (X.presheaf.germ W x hxW).hom (r₁' + r₂') :=
          (congrArg₂ (· + ·) hg₁ hg₂).trans (map_add (X.presheaf.germ W x hxW).hom r₁' r₂').symm
        exact (congrArg raw_d hadd_eq).trans ((hraw_germ W hxW (r₁' + r₂')).trans
          ((congrArg _
            (map_add (Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d
              r₁' r₂')).trans
          ((map_add _ _ _).trans (congrArg₂ (· + ·)
            ((congrArg raw_d hg₁).trans (hraw_germ W hxW r₁')).symm
            ((congrArg raw_d hg₂).trans (hraw_germ W hxW r₂')).symm))))
      map_smul' := fun a z => by
        refine (congrArg raw_d (Algebra.smul_def a z)).trans ?_
        refine (hleibniz _ z).trans ?_
        erw [hmap_alg a, smul_zero, add_zero]
        rfl
      map_one_eq_zero' := by
        have h1 : (1 : X.presheaf.stalk x) = (X.presheaf.germ ⊤ x trivial).hom 1 :=
          (map_one (X.presheaf.germ ⊤ x trivial).hom).symm
        exact (congrArg raw_d h1).trans ((hraw_germ ⊤ trivial 1).trans
          ((congrArg (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω.val.presheaf ⊤ x trivial).hom
            ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d_one (op ⊤))).trans
            (map_zero _)))
      leibniz' := hleibniz }

theorem stalkKaehlerDerivation_germ {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    (U : X.Opens) (hx : x ∈ U) (r : Γ(X, U)) :
    stalkKaehlerDerivation f x ((X.presheaf.germ U x hx).hom r) =
      (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
        (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
          f.toLRSHom.toShHom).val.presheaf U x hx).hom
        ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation
          f.toLRSHom.toShHom).d r) := by
  let h := f.toLRSHom.toShHom
  let Ω := Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials h
  dsimp [stalkKaehlerDerivation]
  set ex := TopCat.Presheaf.exists_germ_eq X.presheaf ((X.presheaf.germ U x hx).hom r)
  obtain ⟨W, hxW, i₁, i₂, hi⟩ :=
    TopCat.Presheaf.germ_eq X.presheaf x ex.choose_spec.choose hx _ r
      ex.choose_spec.choose_spec.choose_spec
  have hd₁ := (Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d_map i₁.op
    ex.choose_spec.choose_spec.choose
  have hd₂ := (Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d_map i₂.op r
  have hdeq : Ω.val.presheaf.map i₁.op
      ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d
        ex.choose_spec.choose_spec.choose) =
      Ω.val.presheaf.map i₂.op
        ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d r) :=
    hd₁.symm.trans ((congrArg
      ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d (X := op W)) hi).trans hd₂)
  exact (TopCat.Presheaf.germ_res_apply Ω.val.presheaf i₁ x hxW _).symm.trans
    ((congrArg _ hdeq).trans (TopCat.Presheaf.germ_res_apply Ω.val.presheaf i₂ x hxW _))

/-- For any morphism of schemes `f : X ⟶ S` and `x : X`, the stalk of `moduleOfDifferentials`
at `x` is canonically `𝒪_{X, x}`-linearly isomorphic to `Ω[𝒪_{X, x} / 𝒪_{S, f x}]`,
sending `germ (d r)` to `D (germ r)`. -/
def moduleOfDifferentials_stalkLinearEquiv_kaehler {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    let _ := schemeStalkAlgebra f x
    let _ := stalkObjSchemeModule X x
      (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials f.toLRSHom.toShHom)
    AlgebraicGeometry.SheafOfModules.stalkObj (structureSheafRing X.toRingedSpace) x
        (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials f.toLRSHom.toShHom) ≃ₗ[
      X.presheaf.stalk x]
      KaehlerDifferential (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
  let _ := schemeStalkAlgebra f x
  let h := f.toLRSHom.toShHom
  let O := structureSheafRing X.toRingedSpace
  let Ω := Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials h
  let _ := stalkObjSchemeModule X x Ω
  let _ := stalkObjSchemeBaseModule f x Ω
  let _ : @IsScalarTower (S.presheaf.stalk (f x)) (X.presheaf.stalk x)
      (AlgebraicGeometry.SheafOfModules.stalkObj O x Ω)
      (schemeStalkAlgebra f x).toSMul (stalkObjSchemeModule X x Ω).toSMul
      (stalkObjSchemeBaseModule f x Ω).toSMul :=
    ⟨fun r a m => (stalkObjSchemeModule X x Ω).mul_smul ((f.stalkMap x).hom r) a m⟩
  let M_K : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) O.obj x) :=
    (ModuleCat.restrictScalars (ringStalkRingEquiv X x).toRingHom).obj
      (ModuleCat.of (X.presheaf.stalk x)
        (KaehlerDifferential (S.presheaf.stalk (f x)) (X.presheaf.stalk x)))
  let sky : X.Modules := AlgebraicGeometry.SheafOfModules.skyscraperObj O x M_K
  let d_fun (U : X.Opens) : Γ(X, U) →+ Γ(sky, U) :=
    AddMonoidHom.mk'
      (fun r => fun (hx : PLift (x ∈ U)) =>
        KaehlerDifferential.D (S.presheaf.stalk (f x)) (X.presheaf.stalk x)
          ((X.presheaf.germ U x hx.down).hom r))
      (fun a b => funext fun hx => by simp only [map_add]; rfl)
  have hmul : ∀ (U : X.Opens) (a b : Γ(X, U)),
      d_fun U (a * b) = a • d_fun U b + b • d_fun U a := fun U a b =>
    funext fun hx => by
      have hs1 := AlgebraicGeometry.SheafOfModules.skyscraperModule_smul_apply O x M_K (op U) a
        (d_fun U b) hx
      have hs2 := AlgebraicGeometry.SheafOfModules.skyscraperModule_smul_apply O x M_K (op U) b
        (d_fun U a) hx
      have hs1' : (a • d_fun U b) hx =
          ((X.presheaf.germ U x hx.down).hom a) • d_fun U b hx := by
        refine hs1.trans ?_
        change (ringStalkRingEquiv X x ((TopCat.Presheaf.germ (C := RingCat.{u})
          O.obj U x hx.down).hom a)) • d_fun U b hx = _
        rw [ringStalkRingEquiv_germ]
      have hs2' : (b • d_fun U a) hx =
          ((X.presheaf.germ U x hx.down).hom b) • d_fun U a hx := by
        refine hs2.trans ?_
        change (ringStalkRingEquiv X x ((TopCat.Presheaf.germ (C := RingCat.{u})
          O.obj U x hx.down).hom b)) • d_fun U a hx = _
        rw [ringStalkRingEquiv_germ]
      refine ((congrArg (KaehlerDifferential.D (S.presheaf.stalk (f x)) (X.presheaf.stalk x))
        (map_mul (X.presheaf.germ U x hx.down).hom a b)).trans
        (Derivation.leibniz (KaehlerDifferential.D (S.presheaf.stalk (f x)) (X.presheaf.stalk x))
          ((X.presheaf.germ U x hx.down).hom a) ((X.presheaf.germ U x hx.down).hom b))).trans ?_
      exact congrArg₂ (· + ·) hs1'.symm hs2'.symm
  have hmap : ∀ {U V : (X.Opens)ᵒᵖ} (g : U ⟶ V) (r : Γ(X, U.unop)),
      (sky.presheaf.map g).hom (d_fun U.unop r) = d_fun V.unop ((X.presheaf.map g).hom r) :=
    fun {U V} g r => funext fun hx =>
      congrArg (KaehlerDifferential.D (S.presheaf.stalk (f x)) (X.presheaf.stalk x))
        (TopCat.Presheaf.germ_res_apply X.presheaf g.unop x hx.down r).symm
  have hbase : ∀ (V' : S.Opens) (r : Γ(S, V')), d_fun (f ⁻¹ᵁ V') ((f.app V').hom r) = 0 :=
    fun V' r => funext fun hx => by
      have hg : (X.presheaf.germ (f ⁻¹ᵁ V') x hx.down).hom ((f.app V').hom r) =
          algebraMap (S.presheaf.stalk (f x)) (X.presheaf.stalk x)
            ((S.presheaf.germ V' (f x) hx.down).hom r) :=
        (f.germ_stalkMap_apply V' x hx.down r).symm
      exact (congrArg (KaehlerDifferential.D (S.presheaf.stalk (f x)) (X.presheaf.stalk x)) hg).trans
        ((KaehlerDifferential.D (S.presheaf.stalk (f x)) (X.presheaf.stalk x)).map_algebraMap _)
  let D_sky : Stacks.Sheaves.RingedSpaceDifferentials.SDerivation h sky :=
    { d := fun {U} => d_fun U.unop
      d_mul := fun {U} a b => hmul U.unop a b
      d_map := fun {U V} g r => (hmap g r).symm
      d_app := fun {U} t =>
        Stacks.Smooth.apply_inverseImageStructureApp_eq_zero f sky (fun V₀ => d_fun V₀)
          hmul hmap hbase U t }
  let huni := Stacks.Sheaves.Differentials.universalDerivation_isUniversal _ _ _ sky D_sky
  let φ_sky : Ω ⟶ sky := huni.choose
  have hφ_sky : (Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).postcomp φ_sky.val =
      D_sky := huni.choose_spec.1
  let Φ_cat : AlgebraicGeometry.SheafOfModules.stalkObj O x Ω ⟶ M_K :=
    AlgebraicGeometry.SheafOfModules.stalkSkyscraperDown O x Ω M_K φ_sky
  let Φ : AlgebraicGeometry.SheafOfModules.stalkObj O x Ω →ₗ[X.presheaf.stalk x]
      KaehlerDifferential (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    { toFun := Φ_cat.hom
      map_add' := fun a b => map_add Φ_cat.hom a b
      map_smul' := fun r a => by
        have hsm := map_smul Φ_cat.hom ((ringStalkRingEquiv X x).symm r) a
        have hr : ((ringStalkRingEquiv X x).symm r :
            TopCat.Presheaf.stalk (C := RingCat.{u}) O.obj x) • Φ_cat.hom a =
            (RingHom.id (X.presheaf.stalk x)) r • Φ_cat.hom a := by
          change (ringStalkRingEquiv X x ((ringStalkRingEquiv X x).symm r)) • Φ_cat.hom a =
            (RingHom.id (X.presheaf.stalk x)) r • Φ_cat.hom a
          rw [RingEquiv.apply_symm_apply]
          rfl
        exact hsm.trans hr }
  have hΦ_germ : ∀ (U : X.Opens) (hx : x ∈ U) (r : Γ(X, U)),
      Φ ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω.val.presheaf U x hx).hom
        ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d r)) =
      KaehlerDifferential.D (S.presheaf.stalk (f x)) (X.presheaf.stalk x)
        ((X.presheaf.germ U x hx).hom r) := by
    intro U hx r
    have hdown := AlgebraicGeometry.SheafOfModules.stalkSkyscraperDown_germ O x Ω M_K φ_sky U hx
      ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d r)
    have hpost : φ_sky.val.app (op U)
        ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d r) = D_sky.d r :=
      congrArg (fun δ => δ.d r) hφ_sky
    exact hdown.trans (congrArg (fun t => t ⟨hx⟩) hpost)
  let Ψ : KaehlerDifferential (S.presheaf.stalk (f x)) (X.presheaf.stalk x) →ₗ[X.presheaf.stalk x]
      AlgebraicGeometry.SheafOfModules.stalkObj O x Ω :=
    (stalkKaehlerDerivation f x).liftKaehlerDifferential
  have hΨ_D : ∀ z, Ψ (KaehlerDifferential.D (S.presheaf.stalk (f x)) (X.presheaf.stalk x) z) =
      stalkKaehlerDerivation f x z :=
    fun z => Derivation.liftKaehlerDifferential_comp_D (stalkKaehlerDerivation f x) z
  refine LinearEquiv.ofLinearMap Φ Ψ ?_ ?_
  · refine Derivation.liftKaehlerDifferential_unique _ _ ?_
    ext z
    obtain ⟨U, hxU, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf z
    change Φ (Ψ (KaehlerDifferential.D _ _ _)) = KaehlerDifferential.D _ _ _
    rw [hΨ_D, stalkKaehlerDerivation_germ, hΦ_germ]
  · let Ψ_cat : M_K ⟶ AlgebraicGeometry.SheafOfModules.stalkObj O x Ω :=
      ModuleCat.ofHom (X := M_K) (Y := AlgebraicGeometry.SheafOfModules.stalkObj O x Ω)
        { toFun := (Ψ : M_K → AlgebraicGeometry.SheafOfModules.stalkObj O x Ω)
          map_add' := Ψ.map_add
          map_smul' := fun c m =>
            (Ψ.map_smul (ringStalkRingEquiv X x c) m).trans
              (congrArg (· • Ψ m) ((ringStalkRingEquiv X x).symm_apply_apply c)) }
    let toSky : Ω ⟶ AlgebraicGeometry.SheafOfModules.skyscraperObj O x
        (AlgebraicGeometry.SheafOfModules.stalkObj O x Ω) :=
      AlgebraicGeometry.SheafOfModules.stalkSkyscraperUp O x Ω _ (𝟙 _)
    have hcomp_eq : φ_sky ≫ (AlgebraicGeometry.SheafOfModules.skyscraperFunctor O x).map Ψ_cat =
        toSky := by
      refine Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials_hom_ext ?_
      intro U r
      funext hx
      have hpost_l : ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).postcomp
          (φ_sky ≫ (AlgebraicGeometry.SheafOfModules.skyscraperFunctor O x).map Ψ_cat).val).d r
          hx =
          Ψ (D_sky.d r hx) := by
        have hpost0 := congrArg (fun δ => δ.d r) hφ_sky
        change Ψ_cat.hom ((φ_sky.val.app U
          ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d r)) hx) = _
        erw [hpost0]
        rfl
      have hpost_r : ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).postcomp
          toSky.val).d r hx =
          (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω.val.presheaf U.unop x hx.down).hom
            ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d r) := rfl
      erw [hpost_l, hpost_r]
      exact (hΨ_D _).trans (stalkKaehlerDerivation_germ f x U.unop hx.down r)
    have hdown := congrArg (AlgebraicGeometry.SheafOfModules.stalkSkyscraperDown O x Ω _) hcomp_eq
    have hdown_r : AlgebraicGeometry.SheafOfModules.stalkSkyscraperDown O x Ω _ toSky = 𝟙 _ :=
      AlgebraicGeometry.SheafOfModules.stalkSkyscraperDown_up O x Ω _ (𝟙 _)
    have hdown_l : AlgebraicGeometry.SheafOfModules.stalkSkyscraperDown O x Ω _
        (φ_sky ≫ (AlgebraicGeometry.SheafOfModules.skyscraperFunctor O x).map Ψ_cat) =
        Φ_cat ≫ Ψ_cat := by
      have hu := AlgebraicGeometry.SheafOfModules.stalkSkyscraperUp_naturality_right O x Ω
        Φ_cat Ψ_cat
      have hup : AlgebraicGeometry.SheafOfModules.stalkSkyscraperUp O x Ω M_K Φ_cat = φ_sky :=
        AlgebraicGeometry.SheafOfModules.stalkSkyscraperUp_down O x Ω M_K φ_sky
      rw [hup] at hu
      exact (congrArg (AlgebraicGeometry.SheafOfModules.stalkSkyscraperDown O x Ω _)
        hu.symm).trans
        (AlgebraicGeometry.SheafOfModules.stalkSkyscraperDown_up O x Ω _ (Φ_cat ≫ Ψ_cat))
    have hcat : Φ_cat ≫ Ψ_cat = 𝟙 _ := hdown_l.symm.trans (hdown.trans hdown_r)
    ext m
    exact congrArg
      (fun k : AlgebraicGeometry.SheafOfModules.stalkObj O x Ω ⟶
        AlgebraicGeometry.SheafOfModules.stalkObj O x Ω => k.hom m) hcat

theorem moduleOfDifferentials_stalkLinearEquiv_kaehler_germ {X S : Scheme.{u}} (f : X ⟶ S)
    (x : X) (U : X.Opens) (hx : x ∈ U) (r : Γ(X, U)) :
    (moduleOfDifferentials_stalkLinearEquiv_kaehler f x)
        ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
            f.toLRSHom.toShHom).val.presheaf U x hx).hom
          ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation
            f.toLRSHom.toShHom).d r)) =
      @KaehlerDifferential.D (S.presheaf.stalk (f x)) (X.presheaf.stalk x) _ _
        (schemeStalkAlgebra f x) ((X.presheaf.germ U x hx).hom r) := by
  let alg_f := schemeStalkAlgebra f x
  let h := f.toLRSHom.toShHom
  let O := structureSheafRing X.toRingedSpace
  let Ω := Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials h
  let mod_Ω := stalkObjSchemeModule X x Ω
  let mod_base := stalkObjSchemeBaseModule f x Ω
  let tower_Ω : @IsScalarTower (S.presheaf.stalk (f x)) (X.presheaf.stalk x)
      (AlgebraicGeometry.SheafOfModules.stalkObj O x Ω)
      alg_f.toSMul mod_Ω.toSMul mod_base.toSMul :=
    ⟨fun r a m => mod_Ω.mul_smul ((f.stalkMap x).hom r) a m⟩
  have hsymm : (moduleOfDifferentials_stalkLinearEquiv_kaehler f x).symm
      (@KaehlerDifferential.D (S.presheaf.stalk (f x)) (X.presheaf.stalk x) _ _ alg_f
        ((X.presheaf.germ U x hx).hom r)) =
      (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Ω.val.presheaf U x hx).hom
        ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation h).d r) := by
    change (@Derivation.liftKaehlerDifferential (S.presheaf.stalk (f x)) (X.presheaf.stalk x) _ _
        alg_f _ _ mod_base mod_Ω tower_Ω (stalkKaehlerDerivation f x))
        (@KaehlerDifferential.D (S.presheaf.stalk (f x)) (X.presheaf.stalk x) _ _ alg_f
          ((X.presheaf.germ U x hx).hom r)) = _
    exact (@Derivation.liftKaehlerDifferential_comp_D (S.presheaf.stalk (f x))
      (X.presheaf.stalk x) _ _ alg_f _ _ mod_base mod_Ω tower_Ω (stalkKaehlerDerivation f x)
      ((X.presheaf.germ U x hx).hom r)).trans (stalkKaehlerDerivation_germ f x U hx r)
  exact (congrArg (moduleOfDifferentials_stalkLinearEquiv_kaehler f x) hsymm.symm).trans
    ((moduleOfDifferentials_stalkLinearEquiv_kaehler f x).apply_symm_apply _)

end StalkDifferentialsIso

section FiniteClosedSupport

/-- Any nonempty affine open of a smooth proper curve over a field has integral-domain
sections. -/
theorem smoothCurve_section_isDomain {k : Type u} [Field k] (C : SmoothCurve k)
    (W : C.toScheme.Opens) (_ : IsAffineOpen W) (hne : (W : Set C.toScheme).Nonempty) :
    IsDomain Γ(C.toScheme, W) :=
  @IsIntegral.component_integral C.toScheme (smoothCurve_isIntegral C) W
    ⟨⟨hne.some, hne.some_mem⟩⟩

/-- Every finite curve cover `π : C ⟶ D` in characteristic zero is unramified (`Ω¹_{C/D, x} = 0`)
outside a finite closed subset `Z ⊂ C` consisting of closed points. -/
theorem exists_finite_closed_kaehler_support_base {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} (π : CurveCover k C D) :
    ∃ Z : Set C.toScheme, Z.Finite ∧ IsClosed Z ∧
      (∀ x₀ ∈ Z, IsClosed ({x₀} : Set C.toScheme)) ∧
      (∀ x₀ : C.toScheme, x₀ ∉ Z →
        let _ := schemeStalkAlgebra π.toHom x₀
        Subsingleton (KaehlerDifferential
          (D.toScheme.presheaf.stalk (π.toHom x₀)) (C.toScheme.presheaf.stalk x₀))) := by
  obtain ⟨R, hR_closed, hR_sub⟩ := curveCover_exists_finite_closed_support_etale π
  refine ⟨(R : Set C.toScheme), R.finite_toSet, ?_, hR_closed, hR_sub⟩
  have hcl : IsClosed (⋃ a ∈ R, ({a} : Set C.toScheme)) :=
    isClosed_biUnion_finset (fun a ha => hR_closed a ha)
  have heq : (⋃ a ∈ R, ({a} : Set C.toScheme)) = (R : Set C.toScheme) := by
    ext z
    simp
  rwa [heq] at hcl

end FiniteClosedSupport

section DeformationStalkVanishing

/-- Helper: on any affine open `W` of `𝒟.C_A`, pulling back sections along
`deformationReductionMap 𝒟` is surjective with kernel `(ker aug).map (algebraMap A Γ(C_A, W))`. -/
theorem deformationReduction_affineOpen_surjective_ker {k : Type u} [Field k]
    {C D : SmoothCurve k} {π : CurveCover k C D} {A : Type u} [CommRing A] [IsLocalRing A]
    [Algebra k A] {aug : A →ₐ[k] k} (𝒟 : DeformationOver π aug)
    (W : 𝒟.C_A.toScheme.Opens) (hW_aff : IsAffineOpen W)
    [Algebra A Γ(𝒟.C_A.toScheme, W)]
    (halg_W : algebraMap A Γ(𝒟.C_A.toScheme, W) =
      ((Scheme.ΓSpecIso (.of A)).inv ≫ 𝒟.C_A.str.appLE ⊤ W le_top).hom)
    [Algebra A k] (halg_k : ∀ a : A, algebraMap A k a = aug a) :
    let W₀ : C.toScheme.Opens := (deformationReductionMap 𝒟) ⁻¹ᵁ W
    Function.Surjective ((deformationReductionMap 𝒟).appLE W W₀ le_rfl).hom ∧
      RingHom.ker ((deformationReductionMap 𝒟).appLE W W₀ le_rfl).hom =
        (RingHom.ker aug.toRingHom).map (algebraMap A Γ(𝒟.C_A.toScheme, W)) := by
  intro W₀
  let ι : (𝒟.C_A.fibre (reductionPoint aug)).toScheme ⟶ 𝒟.C_A.toScheme :=
    pullback.snd (reductionPoint aug) 𝒟.C_A.str
  let W₁ : (𝒟.C_A.fibre (reductionPoint aug)).toScheme.Opens := ι ⁻¹ᵁ W
  let g_W : W₁.toScheme ⟶ W.toScheme :=
    IsOpenImmersion.lift W.ι (W₁.ι ≫ ι) (fun _ ⟨w, hw⟩ => by subst hw; exact ⟨⟨_, w.2⟩, rfl⟩)
  have hsq1 : IsPullback g_W W₁.ι W.ι ι := by
    refine IsOpenImmersion.isPullback g_W W₁.ι W.ι ι (IsOpenImmersion.lift_fac _ _ _).symm ?_
    ext z
    simp [W₁, Scheme.Opens.opensRange_ι]
  have hsq_pb : IsPullback (W₁.ι ≫ pullback.fst (reductionPoint aug) 𝒟.C_A.str) g_W
      (reductionPoint aug) (W.ι ≫ 𝒟.C_A.str) :=
    (hsq1.paste_vert (IsPullback.of_hasPullback (reductionPoint aug) 𝒟.C_A.str).flip).flip
  have hι_top : ∀ {Z : Scheme.{u}} (U : Z.Opens),
      U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
    intro Z U
    erw [Scheme.ofRestrict_appLE]
    change Z.presheaf.map _ = Z.presheaf.map _
    congr 1
  have hW_top : 𝒟.C_A.str.appLE ⊤ W le_top ≫ W.topIso.inv = (W.ι ≫ 𝒟.C_A.str).appTop := by
    erw [← hι_top W, Scheme.Hom.appLE_comp_appLE, ← Scheme.Hom.app_eq_appLE]
  have hW_map : W.ι ≫ 𝒟.C_A.str =
      hW_aff.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A Γ(𝒟.C_A.toScheme, W))) := by
    refine AlgebraicGeometry.ext_to_Spec ?_
    change (Scheme.ΓSpecIso (.of A)).inv ≫ (W.ι ≫ 𝒟.C_A.str).appTop =
      (Scheme.ΓSpecIso (.of A)).inv ≫
        (Spec.map (CommRingCat.ofHom (algebraMap A Γ(𝒟.C_A.toScheme, W)))).appTop ≫
          hW_aff.isoSpec.hom.appTop
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, halg_W]
    change (Scheme.ΓSpecIso (.of A)).inv ≫ (W.ι ≫ 𝒟.C_A.str).appTop =
      ((Scheme.ΓSpecIso (.of A)).inv ≫ 𝒟.C_A.str.appLE ⊤ W le_top) ≫
        (Scheme.ΓSpecIso Γ(𝒟.C_A.toScheme, W)).inv ≫ hW_aff.isoSpec.hom.appTop
    rw [IsAffineOpen.isoSpec_hom_appTop, Iso.inv_hom_id_assoc, Category.assoc, hW_top]
  have hred_map : reductionPoint aug =
      Spec.map (CommRingCat.ofHom (algebraMap A k)) :=
    congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) (RingHom.ext fun a => (halg_k a).symm)
  have hsq_spec : IsPullback (W₁.ι ≫ pullback.fst (reductionPoint aug) 𝒟.C_A.str)
      (g_W ≫ hW_aff.isoSpec.hom) (Spec.map (CommRingCat.ofHom (algebraMap A k)))
      (Spec.map (CommRingCat.ofHom (algebraMap A Γ(𝒟.C_A.toScheme, W)))) := by
    refine hsq_pb.of_iso (Iso.refl _) (Iso.refl _) hW_aff.isoSpec (Iso.refl _)
      (by simp) (by simp) (by simp [hred_map]) (by simp [hW_map])
  let pbIso : W₁.toScheme ≅ Spec (.of (k ⊗[A] Γ(𝒟.C_A.toScheme, W))) :=
    hsq_spec.isoPullback ≪≫ pullbackSpecIso A k Γ(𝒟.C_A.toScheme, W)
  let redW₀ : W₀.toScheme ≅ W₁.toScheme :=
    IsOpenImmersion.isoOfRangeEq (W₀.ι ≫ 𝒟.redIso.inv) W₁.ι (by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨⟨𝒟.redIso.inv.base w.1, w.2⟩, rfl⟩
      · rintro ⟨u, rfl⟩
        refine ⟨⟨𝒟.redIso.hom.base u.1, ?_⟩, ?_⟩
        · change (𝒟.redIso.hom ≫ deformationReductionMap 𝒟).base u.1 ∈ W
          rw [show deformationReductionMap 𝒟 = 𝒟.redIso.inv ≫ ι from rfl,
            ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
          exact u.2
        · change (𝒟.redIso.hom ≫ 𝒟.redIso.inv).base u.1 = u.1
          rw [Iso.hom_inv_id, Scheme.Hom.id_base, TopCat.id_app])
  have hredW₀_hom : redW₀.hom ≫ g_W ≫ W.ι = W₀.ι ≫ deformationReductionMap 𝒟 := by
    have hg : g_W ≫ W.ι = W₁.ι ≫ ι := IsOpenImmersion.lift_fac _ _ _
    rw [hg, IsOpenImmersion.isoOfRangeEq_hom_fac_assoc]
    rfl
  let eW₀_spec : W₀.toScheme ≅ Spec (.of (k ⊗[A] Γ(𝒟.C_A.toScheme, W))) :=
    redW₀ ≪≫ pbIso
  have heW₀_comp : eW₀_spec.inv ≫ W₀.ι ≫ deformationReductionMap 𝒟 =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := A) (A := k)
          (B := Γ(𝒟.C_A.toScheme, W))).toRingHom) ≫
        hW_aff.isoSpec.inv ≫ W.ι := by
    have hpb_snd : pbIso.inv ≫ g_W ≫ hW_aff.isoSpec.hom =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := A) (A := k)
            (B := Γ(𝒟.C_A.toScheme, W))).toRingHom) := by
      change (pullbackSpecIso A k Γ(𝒟.C_A.toScheme, W)).inv ≫ hsq_spec.isoPullback.inv ≫
        g_W ≫ hW_aff.isoSpec.hom = _
      rw [hsq_spec.isoPullback_inv_snd, pullbackSpecIso_inv_snd]
      rfl
    calc
      eW₀_spec.inv ≫ W₀.ι ≫ deformationReductionMap 𝒟 =
          pbIso.inv ≫ redW₀.inv ≫ W₀.ι ≫ deformationReductionMap 𝒟 := Category.assoc _ _ _
      _ = pbIso.inv ≫ redW₀.inv ≫ redW₀.hom ≫ g_W ≫ W.ι := by rw [hredW₀_hom]
      _ = pbIso.inv ≫ g_W ≫ W.ι := by rw [Iso.inv_hom_id_assoc]
      _ = (pbIso.inv ≫ g_W ≫ hW_aff.isoSpec.hom) ≫ hW_aff.isoSpec.inv ≫ W.ι := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := by rw [hpb_snd]
  let φ_W : Γ(𝒟.C_A.toScheme, W) →+* Γ(C.toScheme, W₀) :=
    ((deformationReductionMap 𝒟).appLE W W₀ le_rfl).hom
  let e_inv_top : Γ(W₀.toScheme, ⊤) ≅
      Γ(Spec (.of (k ⊗[A] Γ(𝒟.C_A.toScheme, W))), ⊤) :=
    { hom := eW₀_spec.inv.appTop
      inv := eW₀_spec.hom.appTop
      hom_inv_id := by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id]; rfl
      inv_hom_id := by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id]; rfl }
  let e_sec_iso : Γ(C.toScheme, W₀) ≅ CommRingCat.of (k ⊗[A] Γ(𝒟.C_A.toScheme, W)) :=
    W₀.topIso.symm ≪≫ e_inv_top ≪≫
      Scheme.ΓSpecIso (.of (k ⊗[A] Γ(𝒟.C_A.toScheme, W)))
  let e_sec : Γ(C.toScheme, W₀) ≃+* (k ⊗[A] Γ(𝒟.C_A.toScheme, W)) :=
    e_sec_iso.commRingCatIsoToRingEquiv
  have he_sec_comp : ∀ r : Γ(𝒟.C_A.toScheme, W), e_sec (φ_W r) = 1 ⊗ₜ[A] r := by
    intro r
    let γ : W₀.toScheme ⟶ W.toScheme := redW₀.hom ≫ g_W
    have hγ_ι : γ ≫ W.ι = W₀.ι ≫ deformationReductionMap 𝒟 := hredW₀_hom
    have hγ_spec : eW₀_spec.inv ≫ γ ≫ hW_aff.isoSpec.hom =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := A) (A := k)
            (B := Γ(𝒟.C_A.toScheme, W))).toRingHom) := by
      have hc : eW₀_spec.inv ≫ γ ≫ W.ι =
          Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := A) (A := k)
              (B := Γ(𝒟.C_A.toScheme, W))).toRingHom) ≫
            hW_aff.isoSpec.inv ≫ W.ι := by
        rw [hγ_ι]
        exact heW₀_comp
      have hc' : eW₀_spec.inv ≫ γ =
          Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := A) (A := k)
              (B := Γ(𝒟.C_A.toScheme, W))).toRingHom) ≫
            hW_aff.isoSpec.inv := by
        rw [← cancel_mono W.ι]
        simpa only [Category.assoc] using hc
      calc
        eW₀_spec.inv ≫ γ ≫ hW_aff.isoSpec.hom =
            (eW₀_spec.inv ≫ γ) ≫ hW_aff.isoSpec.hom := (Category.assoc _ _ _).symm
        _ = _ := by rw [hc', Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hγ_appLE : W.topIso.inv ≫ γ.appTop ≫ W₀.topIso.hom =
        (deformationReductionMap 𝒟).appLE W W₀ le_rfl := by
      have hcomp := Scheme.Hom.appLE_comp_appLE γ W.ι ⊤ (U := W) (V := ⊤)
        W.ι_preimage_self.ge (by simp)
      have hcomp' : W.ι.appLE W ⊤ W.ι_preimage_self.ge ≫ γ.appTop =
          (γ ≫ W.ι).appLE W ⊤ (by
            rw [hγ_ι, Scheme.Hom.comp_preimage]
            exact W₀.ι_preimage_self.ge) := by
        simpa [Scheme.Hom.app_eq_appLE] using hcomp
      have hcomp2 := Scheme.Hom.appLE_comp_appLE W₀.ι (deformationReductionMap 𝒟) ⊤ (U := W)
        (V := W₀) le_rfl W₀.ι_preimage_self.ge
      have hcongr : ∀ (φ : W₀.toScheme ⟶ 𝒟.C_A.toScheme) (hφ : γ ≫ W.ι = φ)
          (h₁ : ⊤ ≤ (γ ≫ W.ι) ⁻¹ᵁ W) (h₂ : ⊤ ≤ φ ⁻¹ᵁ W),
          (γ ≫ W.ι).appLE W ⊤ h₁ = φ.appLE W ⊤ h₂ := by
        intro φ hφ _ _
        subst hφ
        rfl
      rw [hι_top W] at hcomp'
      rw [← Category.assoc, hcomp',
        hcongr _ hγ_ι _ (by rw [Scheme.Hom.comp_preimage]; exact W₀.ι_preimage_self.ge),
        ← hcomp2, hι_top W₀, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have happ : (eW₀_spec.inv ≫ γ ≫ hW_aff.isoSpec.hom).appTop =
        (Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := A) (A := k)
            (B := Γ(𝒟.C_A.toScheme, W))).toRingHom)).appTop :=
      congrArg Scheme.Hom.appTop hγ_spec
    have happ' : (Scheme.ΓSpecIso _).inv ≫ hW_aff.isoSpec.hom.appTop ≫ γ.appTop ≫
        eW₀_spec.inv.appTop =
        (Scheme.ΓSpecIso _).inv ≫
          (Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := A) (A := k)
              (B := Γ(𝒟.C_A.toScheme, W))).toRingHom)).appTop := by
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Category.assoc] at happ
      exact congrArg ((Scheme.ΓSpecIso _).inv ≫ ·) happ
    rw [IsAffineOpen.isoSpec_hom_appTop] at happ'
    have happ'' : (W.topIso.inv ≫ γ.appTop ≫ W₀.topIso.hom) ≫
        (W₀.topIso.inv ≫ eW₀_spec.inv.appTop ≫
          (Scheme.ΓSpecIso (.of (k ⊗[A] Γ(𝒟.C_A.toScheme, W)))).hom) =
        CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := A) (A := k)
            (B := Γ(𝒟.C_A.toScheme, W))).toRingHom := by
      have hstep := congrArg
        (· ≫ (Scheme.ΓSpecIso (.of (k ⊗[A] Γ(𝒟.C_A.toScheme, W)))).hom) happ'
      simp only [Category.assoc] at hstep
      erw [← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id] at hstep
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc] using hstep
    rw [hγ_appLE] at happ''
    change e_sec_iso.hom.hom (φ_W r) = _
    exact congrArg (fun f : CommRingCat.of Γ(𝒟.C_A.toScheme, W) ⟶ _ => f.hom r) happ''
  let I_sec : Ideal Γ(𝒟.C_A.toScheme, W) :=
    (RingHom.ker aug.toRingHom).map (algebraMap A Γ(𝒟.C_A.toScheme, W))
  let toQuot : (k ⊗[A] Γ(𝒟.C_A.toScheme, W)) →ₐ[A] (Γ(𝒟.C_A.toScheme, W) ⧸ I_sec) :=
    Algebra.TensorProduct.lift
      { toFun := fun c => Ideal.Quotient.mk I_sec
          (algebraMap A Γ(𝒟.C_A.toScheme, W) (algebraMap k A c))
        map_one' := by simp
        map_mul' := fun x y => by simp only [map_mul]
        map_zero' := by simp
        map_add' := fun x y => by simp only [map_add]
        commutes' := fun a => by
          change Ideal.Quotient.mk I_sec (algebraMap A Γ(𝒟.C_A.toScheme, W)
              (algebraMap k A (algebraMap A k a))) =
            Ideal.Quotient.mk I_sec (algebraMap A Γ(𝒟.C_A.toScheme, W) a)
          rw [halg_k a, Ideal.Quotient.eq]
          have hsub : a - algebraMap k A (aug a) ∈ RingHom.ker aug.toRingHom := by
            simp [RingHom.mem_ker, aug.commutes]
          have hmap : algebraMap A Γ(𝒟.C_A.toScheme, W) (a - algebraMap k A (aug a)) ∈ I_sec :=
            Ideal.mem_map_of_mem _ hsub
          rw [map_sub] at hmap
          have hneg := I_sec.neg_mem hmap
          rw [neg_sub] at hneg
          exact hneg }
      (Ideal.Quotient.mkₐ A I_sec)
      (fun _ _ => Commute.all _ _)
  refine ⟨?_, ?_⟩
  · intro y
    have hmem : ∀ z : k ⊗[A] Γ(𝒟.C_A.toScheme, W),
        ∃ r : Γ(𝒟.C_A.toScheme, W), (1 : k) ⊗ₜ[A] r = z := by
      intro z
      refine TensorProduct.inductionOn z ?_ ?_
      · intro c r
        refine ⟨algebraMap A Γ(𝒟.C_A.toScheme, W) (algebraMap k A c) * r, ?_⟩
        have hc : c = algebraMap A k (algebraMap k A c) := by
          rw [halg_k, aug.commutes]
          rfl
        rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, ← hc, mul_one]
      · rintro z₁ z₂ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
        exact ⟨r₁ + r₂, TensorProduct.tmul_add _ _ _⟩
    obtain ⟨r, hr⟩ := hmem (e_sec y)
    exact ⟨r, e_sec.injective ((he_sec_comp r).trans hr)⟩
  · refine Ideal.ext (fun r => ?_)
    rw [RingHom.mem_ker]
    constructor
    · intro hr0
      have h1 : (1 : k) ⊗ₜ[A] r = 0 := by
        rw [← he_sec_comp, hr0, map_zero]
      have h2 := congrArg toQuot h1
      rw [map_zero, Algebra.TensorProduct.lift_tmul, map_one, one_mul] at h2
      change Ideal.Quotient.mk I_sec r = 0 at h2
      rw [Ideal.Quotient.eq_zero_iff_mem] at h2
      exact h2
    · intro hrI
      apply e_sec.injective
      rw [he_sec_comp, map_zero]
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb => by rw [TensorProduct.tmul_add, ha, hb, add_zero])
        (fun s _ _ ha => by
          rw [smul_eq_mul, show ((1 : k) ⊗ₜ[A] (s * _)) = ((1 : k) ⊗ₜ[A] s) * ((1 : k) ⊗ₜ[A] _)
            from by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], ha, mul_zero]) hrI
      rintro _ ⟨a, ha, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker] at ha
      change aug a = 0 at ha
      rw [← mul_one (algebraMap A Γ(𝒟.C_A.toScheme, W) a), ← Algebra.smul_def,
        ← TensorProduct.smul_tmul, Algebra.smul_def, halg_k a, ha, zero_mul, TensorProduct.zero_tmul]

/-- For a deformation `𝒟 : DeformationOver π aug` over a local Artinian `k`-algebra `A`,
the stalk map `(deformationReductionMap 𝒟).stalkMap x₀ : 𝒪_{C_A, x} →+* 𝒪_{C, x₀}` is surjective
with kernel `(ker aug).map (algebraMap A 𝒪_{C_A, x})`. -/
theorem deformationReduction_stalkMap_surjective_ker {k : Type u} [Field k]
    {C D : SmoothCurve k} {π : CurveCover k C D} {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [Algebra k A] {aug : A →ₐ[k] k} (𝒟 : DeformationOver π aug)
    (x₀ : C.toScheme) :
    let x := (deformationReductionMap 𝒟).base x₀
    Function.Surjective ((deformationReductionMap 𝒟).stalkMap x₀).hom ∧
      RingHom.ker ((deformationReductionMap 𝒟).stalkMap x₀).hom =
        (RingHom.ker aug.toRingHom).map
          ((TopCat.Presheaf.germ 𝒟.C_A.toScheme.presheaf ⊤ x trivial).hom.comp
            ((Scheme.ΓSpecIso (.of A)).inv ≫ 𝒟.C_A.str.appTop).hom) := by
  intro x
  refine ⟨(isClosedImmersion_deformationReductionMap 𝒟).stalkMap_surjective x₀, ?_⟩
  obtain ⟨_, ⟨W, hW_aff, rfl⟩, hxW, -⟩ :=
    𝒟.C_A.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  change IsAffineOpen W at hW_aff
  let W₀ : C.toScheme.Opens := (deformationReductionMap 𝒟) ⁻¹ᵁ W
  have hx₀W₀ : x₀ ∈ W₀ := hxW
  have hW₀_aff : IsAffineOpen W₀ :=
    @IsAffineOpen.preimage _ _ W hW_aff (deformationReductionMap 𝒟)
      (@isAffineHom_of_isClosedImmersion _ _ _ (isClosedImmersion_deformationReductionMap 𝒟))
  let algC_W := 𝒟.C_A.toScheme.presheaf.algebra_section_stalk ⟨x, hxW⟩
  let algC0_W0 := C.toScheme.presheaf.algebra_section_stalk ⟨x₀, hx₀W₀⟩
  have hlocW : @IsLocalization.AtPrime (R := Γ(𝒟.C_A.toScheme, W))
      (S := 𝒟.C_A.toScheme.presheaf.stalk x) _ _ algC_W
      ((hW_aff.primeIdealOf ⟨x, hxW⟩).asIdeal) _ :=
    hW_aff.isLocalization_stalk ⟨x, hxW⟩
  have hlocW₀ : @IsLocalization.AtPrime (R := Γ(C.toScheme, W₀))
      (S := C.toScheme.presheaf.stalk x₀) _ _ algC0_W0
      ((hW₀_aff.primeIdealOf ⟨x₀, hx₀W₀⟩).asIdeal) _ :=
    hW₀_aff.isLocalization_stalk ⟨x₀, hx₀W₀⟩
  let algA_W : Algebra A Γ(𝒟.C_A.toScheme, W) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫ 𝒟.C_A.str.appLE ⊤ W le_top).hom.toAlgebra
  let algA_k : Algebra A k := aug.toRingHom.toAlgebra
  let φ_W : Γ(𝒟.C_A.toScheme, W) →+* Γ(C.toScheme, W₀) :=
    ((deformationReductionMap 𝒟).appLE W W₀ le_rfl).hom
  obtain ⟨hsurj_φW, hker_φW⟩ :=
    @deformationReduction_affineOpen_surjective_ker k _ C D π A _ _ _ aug 𝒟
      W hW_aff algA_W rfl algA_k (fun _ => rfl)
  let I_sec : Ideal Γ(𝒟.C_A.toScheme, W) :=
    (RingHom.ker aug.toRingHom).map (@algebraMap A Γ(𝒟.C_A.toScheme, W) _ _ algA_W)
  have hcomap_pq : ((hW₀_aff.primeIdealOf ⟨x₀, hx₀W₀⟩).asIdeal).comap φ_W =
      (hW_aff.primeIdealOf ⟨x, hxW⟩).asIdeal :=
    congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE W hW_aff W₀ hW₀_aff le_rfl hx₀W₀)
  refine Ideal.ext (fun s => ?_)
  have halg_comp : ((TopCat.Presheaf.germ 𝒟.C_A.toScheme.presheaf ⊤ x trivial).hom.comp
      ((Scheme.ΓSpecIso (.of A)).inv ≫ 𝒟.C_A.str.appTop).hom) =
      (TopCat.Presheaf.germ 𝒟.C_A.toScheme.presheaf W x hxW).hom.comp
        (@algebraMap A Γ(𝒟.C_A.toScheme, W) _ _ algA_W) := by
    ext a
    exact (TopCat.Presheaf.germ_res_apply 𝒟.C_A.toScheme.presheaf
      (homOfLE (le_top : W ≤ 𝒟.C_A.str ⁻¹ᵁ ⊤)) x hxW
      ((𝒟.C_A.str.appTop).hom ((Scheme.ΓSpecIso (.of A)).inv.hom a))).symm
  rw [halg_comp, ← Ideal.map_map]
  constructor
  · intro hs
    rw [RingHom.mem_ker] at hs
    obtain ⟨⟨r, u⟩, hru⟩ := @IsLocalization.surj Γ(𝒟.C_A.toScheme, W) _
      ((hW_aff.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl) (𝒟.C_A.toScheme.presheaf.stalk x)
      _ algC_W hlocW s
    have hu_unit : IsUnit ((𝒟.C_A.toScheme.presheaf.germ W x hxW).hom u.1) :=
      @IsLocalization.map_units _ _ _ _ _ algC_W hlocW u
    have hgr0 : ((deformationReductionMap 𝒟).stalkMap x₀).hom
        ((𝒟.C_A.toScheme.presheaf.germ W x hxW).hom r) = 0 := by
      have hm := congrArg ((deformationReductionMap 𝒟).stalkMap x₀).hom hru
      rw [map_mul, hs, zero_mul] at hm
      exact hm.symm
    have hg0 : (C.toScheme.presheaf.germ W₀ x₀ hx₀W₀).hom (φ_W r) = 0 := by
      change (C.toScheme.presheaf.germ _ x₀ hx₀W₀).hom
        (((deformationReductionMap 𝒟).appLE W _ le_rfl).hom r) = 0
      erw [← Scheme.Hom.app_eq_appLE, ← (deformationReductionMap 𝒟).germ_stalkMap_apply W x₀ hx₀W₀ r]
      exact hgr0
    obtain ⟨⟨t₀, ht₀⟩, ht₀_eq⟩ := (@IsLocalization.map_eq_zero_iff Γ(C.toScheme, W₀) _
      ((hW₀_aff.primeIdealOf ⟨x₀, hx₀W₀⟩).asIdeal.primeCompl) (C.toScheme.presheaf.stalk x₀)
      _ algC0_W0 hlocW₀ (φ_W r)).mp hg0
    obtain ⟨t, rfl⟩ := hsurj_φW t₀
    have ht_nmem : t ∈ ((hW_aff.primeIdealOf ⟨x, hxW⟩).asIdeal).primeCompl := by
      change t ∉ (hW_aff.primeIdealOf ⟨x, hxW⟩).asIdeal
      rw [← hcomap_pq, Ideal.mem_comap]
      exact ht₀
    have htr_ker : t * r ∈ RingHom.ker φ_W := by
      rw [RingHom.mem_ker, map_mul]
      exact ht₀_eq
    rw [hker_φW] at htr_ker
    have htr_map : (𝒟.C_A.toScheme.presheaf.germ W x hxW).hom (t * r) ∈
        Ideal.map (𝒟.C_A.toScheme.presheaf.germ W x hxW).hom I_sec :=
      Ideal.mem_map_of_mem _ htr_ker
    have htu_unit : IsUnit ((𝒟.C_A.toScheme.presheaf.germ W x hxW).hom t *
        (𝒟.C_A.toScheme.presheaf.germ W x hxW).hom u.1) :=
      (@IsLocalization.map_units _ _ _ _ _ algC_W hlocW ⟨t, ht_nmem⟩).mul hu_unit
    have hs_eq : s = ((htu_unit.unit⁻¹ : (𝒟.C_A.toScheme.presheaf.stalk x)ˣ) :
        𝒟.C_A.toScheme.presheaf.stalk x) *
        (𝒟.C_A.toScheme.presheaf.germ W x hxW).hom (t * r) := by
      have hm1 : (𝒟.C_A.toScheme.presheaf.germ W x hxW).hom (t * r) =
          ((htu_unit.unit : (𝒟.C_A.toScheme.presheaf.stalk x)ˣ) :
            𝒟.C_A.toScheme.presheaf.stalk x) * s := by
        have hru' : s * (𝒟.C_A.toScheme.presheaf.germ W x hxW).hom u.1 =
            (𝒟.C_A.toScheme.presheaf.germ W x hxW).hom r := hru
        rw [map_mul, ← hru']
        change _ * _ = (_ * _) * s
        ring
      calc
        s = ((htu_unit.unit⁻¹ : _) : 𝒟.C_A.toScheme.presheaf.stalk x) *
            (((htu_unit.unit : _) : 𝒟.C_A.toScheme.presheaf.stalk x) * s) := by
          rw [← mul_assoc]
          have : ((htu_unit.unit⁻¹ : _) : 𝒟.C_A.toScheme.presheaf.stalk x) *
              ((htu_unit.unit : _) : 𝒟.C_A.toScheme.presheaf.stalk x) = 1 :=
            Units.inv_mul _
          rw [this, one_mul]
        _ = _ := by rw [← hm1]
    rw [hs_eq]
    exact Ideal.mul_mem_left _ _ htr_map
  · intro hs
    rw [RingHom.mem_ker]
    rw [Ideal.map_map, ← halg_comp] at hs
    refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun c _ _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hs
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker] at hi
    erw [RingHom.coe_comp, Function.comp_apply,
      (deformationReductionMap 𝒟).germ_stalkMap_apply ⊤ x₀ trivial]
    have hstr : deformationReductionMap 𝒟 ≫ 𝒟.C_A.str = C.str ≫ reductionPoint aug := by
      have hfib : (constCurveFibreIso D aug).inv ≫
          ((constCurve D A).fibre (reductionPoint aug)).str = D.str := by
        rw [← constCurveFibreIso_hom_str D aug, ← Category.assoc, Iso.inv_hom_id,
          Category.id_comp]
      have hcond : pullback.snd (reductionPoint aug) (constCurve D A).str ≫
          (constCurve D A).str =
          ((constCurve D A).fibre (reductionPoint aug)).str ≫ reductionPoint aug :=
        pullback.condition.symm
      rw [← 𝒟.cover.over, ← Category.assoc, deformationReductionMap_comp_cover, Category.assoc]
      dsimp only [constCurveReductionMap]
      have hfib_assoc : (constCurveFibreIso D aug).inv ≫
          ((constCurve D A).fibre (reductionPoint aug)).str ≫ reductionPoint aug =
          D.str ≫ reductionPoint aug := by
        rw [← Category.assoc, hfib]
      erw [Category.assoc, hcond, hfib_assoc, ← Category.assoc, π.over]
    have happ_i : ((deformationReductionMap 𝒟).appTop).hom
        (((Scheme.ΓSpecIso (.of A)).inv ≫ 𝒟.C_A.str.appTop).hom i) =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appTop).hom (aug.toRingHom i) := by
      have hc := congrArg Scheme.Hom.appTop hstr
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hc
      have hc' := congrArg (fun f : CommRingCat.of A ⟶ _ => f.hom i)
        (congrArg ((Scheme.ΓSpecIso (.of A)).inv ≫ ·) hc)
      dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, reductionPoint] at hc'
      refine hc'.trans ?_
      have hnat := congrArg (fun f : CommRingCat.of A ⟶ _ => (C.str.appTop).hom (f.hom i))
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom aug.toRingHom))
      dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hnat
      exact hnat.symm
    erw [happ_i, hi, map_zero, map_zero]

/-- Helper: if `φ_S : S ↠ S₀` has kernel `I`, commutes with a surjective map `φ_R : R ↠ R₀`,
and `D : R → S → Ω[S/R]` kills `I` in a quotient `q : Ω[S/R] ↠+ Q` compatible with `φ_S`,
then `Ω[S₀/R₀] = 0` forces `Q = 0`. -/
theorem quotient_kaehler_subsingleton_of_surj {R S R₀ S₀ Q : Type u}
    [CommRing R] [CommRing S] [Algebra R S]
    [CommRing R₀] [CommRing S₀] [Algebra R₀ S₀]
    [AddCommGroup Q] [Module S₀ Q] [Module R₀ Q] [IsScalarTower R₀ S₀ Q]
    (φ_S : S →+* S₀) (hsurj_S : Function.Surjective φ_S)
    (φ_R : R →+* R₀) (hsurj_R : Function.Surjective φ_R)
    (hcomm : ∀ r : R, φ_S (algebraMap R S r) = algebraMap R₀ S₀ (φ_R r))
    (I : Ideal S) (hker_S : RingHom.ker φ_S = I)
    (q : Ω[S⁄R] →+ Q)
    (hq_surj : Function.Surjective q)
    (hq_ker : ∀ s ∈ I, q (KaehlerDifferential.D R S s) = 0)
    (hq_smul : ∀ (a : S) (ω : Ω[S⁄R]), q (a • ω) = φ_S a • q ω)
    (het : Subsingleton Ω[S₀⁄R₀]) :
    Subsingleton Q := by
  let raw_δ (z : S₀) : Q := q (KaehlerDifferential.D R S (hsurj_S z).choose)
  have hraw_δ_eq : ∀ s : S, raw_δ (φ_S s) = q (KaehlerDifferential.D R S s) := fun s => by
    have hdiff : (hsurj_S (φ_S s)).choose - s ∈ I := by
      rw [← hker_S, RingHom.mem_ker, map_sub, (hsurj_S (φ_S s)).choose_spec, sub_self]
    have h0 := hq_ker _ hdiff
    rw [map_sub, map_sub, sub_eq_zero] at h0
    exact h0
  have hleibniz : ∀ a b : S₀, raw_δ (a * b) = a • raw_δ b + b • raw_δ a := fun a b => by
    obtain ⟨a', rfl⟩ := hsurj_S a
    obtain ⟨b', rfl⟩ := hsurj_S b
    rw [← map_mul, hraw_δ_eq, hraw_δ_eq, hraw_δ_eq, Derivation.leibniz, map_add,
      hq_smul, hq_smul]
  have hmap_alg : ∀ w : R₀, raw_δ (algebraMap R₀ S₀ w) = 0 := fun w => by
    obtain ⟨w', rfl⟩ := hsurj_R w
    rw [← hcomm w', hraw_δ_eq, (KaehlerDifferential.D R S).map_algebraMap, map_zero]
  let δ : Derivation R₀ S₀ Q :=
    { toFun := raw_δ
      map_add' := fun a b => by
        obtain ⟨a', rfl⟩ := hsurj_S a
        obtain ⟨b', rfl⟩ := hsurj_S b
        rw [← map_add, hraw_δ_eq, hraw_δ_eq, hraw_δ_eq, map_add, map_add]
      map_smul' := fun r a => by
        change raw_δ (r • a) = r • raw_δ a
        rw [Algebra.smul_def, hleibniz, hmap_alg, smul_zero, add_zero, algebraMap_smul S₀]
      map_one_eq_zero' := by
        change raw_δ 1 = 0
        rw [← map_one φ_S, hraw_δ_eq, Derivation.map_one_eq_zero, map_zero]
      leibniz' := hleibniz }
  have hδ0 : ∀ z : S₀, δ z = 0 := fun z => by
    have hL := (Derivation.liftKaehlerDifferential_comp_D δ z).symm
    have hk0 : KaehlerDifferential.D R₀ S₀ z = 0 := Subsingleton.elim _ _
    rw [hk0, map_zero] at hL
    exact hL
  have hqD0 : ∀ s : S, q (KaehlerDifferential.D R S s) = 0 := fun s =>
    (hraw_δ_eq s).symm.trans (hδ0 (φ_S s))
  have hq0 : ∀ ω : Ω[S⁄R], q ω = 0 := fun ω => by
    have hspan : ω ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction ?_ (map_zero q)
      (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun c _ _ ha => by rw [hq_smul, ha, smul_zero]) hspan
    rintro _ ⟨s, rfl⟩
    exact hqD0 s
  refine ⟨fun q₁ q₂ => ?_⟩
  obtain ⟨ω₁, rfl⟩ := hq_surj q₁
  obtain ⟨ω₂, rfl⟩ := hq_surj q₂
  exact (hq0 ω₁).trans (hq0 ω₂).symm

/-- Stalk Kähler vanishing for a deformation `𝒟` from Kähler vanishing on the special fiber `π`. -/
theorem kaehler_subsingleton_of_reduction_stalk {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} {π : CurveCover k C D} {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [Algebra k A] {aug : A →ₐ[k] k} (𝒟 : DeformationOver π aug)
    {x₀ : C.toScheme}
    [alg_f : Algebra
      ((constCurve D A).toScheme.presheaf.stalk
        (𝒟.cover.toHom.base ((deformationReductionMap 𝒟).base x₀)))
      (𝒟.C_A.toScheme.presheaf.stalk ((deformationReductionMap 𝒟).base x₀))]
    (halg_f : alg_f = schemeStalkAlgebra 𝒟.cover.toHom ((deformationReductionMap 𝒟).base x₀))
    [alg_π : Algebra (D.toScheme.presheaf.stalk (π.toHom.base x₀)) (C.toScheme.presheaf.stalk x₀)]
    (halg_π : alg_π = schemeStalkAlgebra π.toHom x₀)
    (het : Subsingleton (KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom.base x₀))
      (C.toScheme.presheaf.stalk x₀))) :
    Subsingleton (KaehlerDifferential
      ((constCurve D A).toScheme.presheaf.stalk
        (𝒟.cover.toHom.base ((deformationReductionMap 𝒟).base x₀)))
      (𝒟.C_A.toScheme.presheaf.stalk ((deformationReductionMap 𝒟).base x₀))) := by
  let x := (deformationReductionMap 𝒟).base x₀
  let f := 𝒟.cover.toHom
  let y := f x
  let y₀ := π.toHom x₀
  have hcomp_cov : deformationReductionMap 𝒟 ≫ f = π.toHom ≫ constCurveReductionMap D aug :=
    deformationReductionMap_comp_cover 𝒟
  have hy_eq : y = (constCurveReductionMap D aug).base y₀ := by
    change (deformationReductionMap 𝒟 ≫ f).base x₀ = (π.toHom ≫ constCurveReductionMap D aug).base x₀
    rw [hcomp_cov]
  let φ_C : 𝒟.C_A.toScheme.presheaf.stalk x →+* C.toScheme.presheaf.stalk x₀ :=
    ((deformationReductionMap 𝒟).stalkMap x₀).hom
  let φ_D_cong : (constCurve D A).toScheme.presheaf.stalk y →+*
      (constCurve D A).toScheme.presheaf.stalk ((constCurveReductionMap D aug).base y₀) :=
    ((constCurve D A).toScheme.presheaf.stalkCongr (Inseparable.of_eq hy_eq)).hom.hom
  have hci_red : IsClosedImmersion (constCurveReductionMap D aug) :=
    @IsClosedImmersion.comp _ _ _ (constCurveFibreIso D aug).inv
      (pullback.snd (reductionPoint aug) (constCurve D A).str) inferInstance
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (reductionPoint aug) (constCurve D A).str)
        (isClosedImmersion_reductionPoint aug))
  have hsurj_D_red : Function.Surjective ((constCurveReductionMap D aug).stalkMap y₀).hom :=
    hci_red.stalkMap_surjective y₀
  let φ_R : (constCurve D A).toScheme.presheaf.stalk y →+* D.toScheme.presheaf.stalk y₀ :=
    ((constCurveReductionMap D aug).stalkMap y₀).hom.comp φ_D_cong
  have hsurj_R : Function.Surjective φ_R :=
    hsurj_D_red.comp
      ((ConcreteCategory.bijective_of_isIso
        ((constCurve D A).toScheme.presheaf.stalkCongr (Inseparable.of_eq hy_eq)).hom).2)
  obtain ⟨hsurj_C, hker_C⟩ := deformationReduction_stalkMap_surjective_ker 𝒟 x₀
  let gA : A →+* 𝒟.C_A.toScheme.presheaf.stalk x :=
    (TopCat.Presheaf.germ 𝒟.C_A.toScheme.presheaf ⊤ x trivial).hom.comp
      ((Scheme.ΓSpecIso (.of A)).inv ≫ 𝒟.C_A.str.appTop).hom
  let I_C : Ideal (𝒟.C_A.toScheme.presheaf.stalk x) := (RingHom.ker aug.toRingHom).map gA
  have hnilA : IsNilpotent (Ideal.jacobson (⊥ : Ideal A)) :=
    IsArtinianRing.isNilpotent_jacobson_bot
  have hker_le_jac : RingHom.ker aug.toRingHom ≤ Ideal.jacobson (⊥ : Ideal A) := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    intro a ha
    rw [RingHom.mem_ker] at ha
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 : IsUnit (aug a) := hu.map aug.toRingHom
    change aug a = 0 at ha
    rw [ha] at h1
    exact zero_ne_one (isUnit_zero_iff.mp h1)
  obtain ⟨N, hN⟩ := hnilA
  have hI_pow : I_C ^ N = ⊥ := by
    rw [← Ideal.map_pow]
    have hpow : (RingHom.ker aug.toRingHom) ^ N = ⊥ :=
      le_bot_iff.mp ((Ideal.pow_right_mono hker_le_jac N).trans (le_of_eq hN))
    rw [hpow, Ideal.map_bot]
  let Ω_x := KaehlerDifferential ((constCurve D A).toScheme.presheaf.stalk y)
    (𝒟.C_A.toScheme.presheaf.stalk x)
  let subI : Submodule (𝒟.C_A.toScheme.presheaf.stalk x) Ω_x :=
    I_C • (⊤ : Submodule (𝒟.C_A.toScheme.presheaf.stalk x) Ω_x)
  let Q := Ω_x ⧸ subI
  let ψ_ring : (𝒟.C_A.toScheme.presheaf.stalk x ⧸ I_C) ≃+* C.toScheme.presheaf.stalk x₀ :=
    (Ideal.quotEquivOfEq hker_C.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj_C)
  let modQ_C0 : Module (C.toScheme.presheaf.stalk x₀) Q :=
    @Module.compHom (𝒟.C_A.toScheme.presheaf.stalk x ⧸ I_C) (C.toScheme.presheaf.stalk x₀)
      Q _ _ inferInstance _ ψ_ring.symm.toRingHom
  let mod_base_δ : Module (D.toScheme.presheaf.stalk y₀) Q :=
    @Module.compHom (C.toScheme.presheaf.stalk x₀) (D.toScheme.presheaf.stalk y₀)
      Q _ _ modQ_C0 _ (@algebraMap _ _ _ _ alg_π)
  let tower_δ : @IsScalarTower (D.toScheme.presheaf.stalk y₀) (C.toScheme.presheaf.stalk x₀) Q
      alg_π.toSMul modQ_C0.toSMul mod_base_δ.toSMul :=
    ⟨fun r a m => by
      rw [Algebra.smul_def]
      exact modQ_C0.mul_smul (@algebraMap _ _ _ _ alg_π r) a m⟩
  have hsmul_C0 : ∀ (a' : 𝒟.C_A.toScheme.presheaf.stalk x) (ω : Ω_x),
      @HSMul.hSMul (C.toScheme.presheaf.stalk x₀) Q Q
        (@instHSMul _ _ modQ_C0.toSMul) (φ_C a') (Submodule.Quotient.mk ω) =
        Submodule.Quotient.mk (a' • ω) := by
    intro a' ω
    have hmk : ψ_ring (Ideal.Quotient.mk I_C a') = φ_C a' := rfl
    change @HSMul.hSMul (𝒟.C_A.toScheme.presheaf.stalk x ⧸ I_C) Q Q
        (@instHSMul _ _ (inferInstance : Module (𝒟.C_A.toScheme.presheaf.stalk x ⧸ I_C) Q).toSMul)
        (ψ_ring.symm (φ_C a')) (Submodule.Quotient.mk ω) = _
    rw [← hmk, ψ_ring.symm_apply_apply]
    rfl
  have hD_I : ∀ s ∈ I_C, KaehlerDifferential.D ((constCurve D A).toScheme.presheaf.stalk y)
      (𝒟.C_A.toScheme.presheaf.stalk x) s ∈ subI := by
    intro s hs
    refine Submodule.span_induction ?_
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c s' hs' ha => by
        rw [smul_eq_mul, Derivation.leibniz]
        exact Submodule.add_mem _ (Submodule.smul_mem _ c ha)
          (Submodule.smul_mem_smul hs' Submodule.mem_top)) hs
    rintro _ ⟨a, ha, rfl⟩
    have halg_a : gA a = algebraMap ((constCurve D A).toScheme.presheaf.stalk y)
        (𝒟.C_A.toScheme.presheaf.stalk x)
        ((TopCat.Presheaf.germ (constCurve D A).toScheme.presheaf ⊤ y trivial).hom
          (((Scheme.ΓSpecIso (.of A)).inv ≫ (constCurve D A).str.appTop).hom a)) := by
      have hc : (constCurve D A).str.appTop ≫ f.appTop = 𝒟.C_A.str.appTop := by
        rw [← Scheme.Hom.comp_appTop, 𝒟.cover.over]
      have hc' : ((Scheme.ΓSpecIso (.of A)).inv ≫ (constCurve D A).str.appTop) ≫ f.appTop =
          (Scheme.ΓSpecIso (.of A)).inv ≫ 𝒟.C_A.str.appTop := by
        rw [Category.assoc, hc]
      have hc'' : (f.appTop).hom (((Scheme.ΓSpecIso (.of A)).inv ≫
            (constCurve D A).str.appTop).hom a) =
          ((Scheme.ΓSpecIso (.of A)).inv ≫ 𝒟.C_A.str.appTop).hom a :=
        congrArg (fun k : CommRingCat.of A ⟶ Γ(𝒟.C_A.toScheme, ⊤) => k.hom a) hc'
      have hg := f.germ_stalkMap_apply ⊤ x trivial
        (((Scheme.ΓSpecIso (.of A)).inv ≫ (constCurve D A).str.appTop).hom a)
      have hst_f : (f.stalkMap x).hom
          ((TopCat.Presheaf.germ (constCurve D A).toScheme.presheaf ⊤ y trivial).hom
            (((Scheme.ΓSpecIso (.of A)).inv ≫ (constCurve D A).str.appTop).hom a)) =
          algebraMap ((constCurve D A).toScheme.presheaf.stalk y)
            (𝒟.C_A.toScheme.presheaf.stalk x)
            ((TopCat.Presheaf.germ (constCurve D A).toScheme.presheaf ⊤ y trivial).hom
              (((Scheme.ΓSpecIso (.of A)).inv ≫ (constCurve D A).str.appTop).hom a)) := by
        rw [halg_f]
        rfl
      calc
        gA a = (𝒟.C_A.toScheme.presheaf.germ ⊤ x trivial).hom
            ((f.appTop).hom (((Scheme.ΓSpecIso (.of A)).inv ≫
              (constCurve D A).str.appTop).hom a)) :=
          congrArg (𝒟.C_A.toScheme.presheaf.germ ⊤ x trivial).hom hc''.symm
        _ = (𝒟.C_A.toScheme.presheaf.germ (f ⁻¹ᵁ ⊤) x trivial).hom
            ((f.app ⊤).hom (((Scheme.ΓSpecIso (.of A)).inv ≫
              (constCurve D A).str.appTop).hom a)) := rfl
        _ = _ := hg.symm.trans hst_f
    rw [halg_a, (KaehlerDifferential.D ((constCurve D A).toScheme.presheaf.stalk y)
      (𝒟.C_A.toScheme.presheaf.stalk x)).map_algebraMap]
    exact Submodule.zero_mem _
  have hcomm_stalk : ∀ w : (constCurve D A).toScheme.presheaf.stalk y,
      φ_C (algebraMap ((constCurve D A).toScheme.presheaf.stalk y)
        (𝒟.C_A.toScheme.presheaf.stalk x) w) =
        algebraMap (D.toScheme.presheaf.stalk y₀) (C.toScheme.presheaf.stalk x₀) (φ_R w) := by
    intro w
    have hsq1 : (deformationReductionMap 𝒟 ≫ f).stalkMap x₀ =
        ((constCurve D A).toScheme.presheaf.stalkCongr (Inseparable.of_eq hy_eq)).hom ≫
          ((constCurveReductionMap D aug).stalkMap y₀ ≫ π.toHom.stalkMap x₀) := by
      refine (Scheme.Hom.stalkMap_congr_hom _ _ hcomp_cov x₀).trans ?_
      rw [Scheme.Hom.stalkMap_comp]
      rfl
    have hcomp_stalk := congrArg (fun k : _ ⟶ C.toScheme.presheaf.stalk x₀ => k.hom w) hsq1
    have hst_f : algebraMap ((constCurve D A).toScheme.presheaf.stalk y)
        (𝒟.C_A.toScheme.presheaf.stalk x) w = (f.stalkMap x).hom w := by
      rw [halg_f]
      rfl
    have hst_π : algebraMap (D.toScheme.presheaf.stalk y₀) (C.toScheme.presheaf.stalk x₀)
        (φ_R w) = (π.toHom.stalkMap x₀).hom (φ_R w) := by
      rw [halg_π]
      rfl
    rw [hst_f, hst_π]
    change φ_C ((f.stalkMap x).hom w) = (π.toHom.stalkMap x₀).hom (φ_R w)
    rw [Scheme.Hom.stalkMap_comp] at hcomp_stalk
    exact hcomp_stalk
  have hQ_sub : Subsingleton Q :=
    @quotient_kaehler_subsingleton_of_surj
      ((constCurve D A).toScheme.presheaf.stalk y) (𝒟.C_A.toScheme.presheaf.stalk x)
      (D.toScheme.presheaf.stalk y₀) (C.toScheme.presheaf.stalk x₀) Q
      _ _ alg_f _ _ alg_π _ modQ_C0 mod_base_δ tower_δ
      φ_C hsurj_C φ_R hsurj_R hcomm_stalk I_C hker_C
      (Submodule.mkQ subI).toAddMonoidHom (Submodule.Quotient.mk_surjective subI)
      (fun s hs => by
        change Submodule.Quotient.mk (KaehlerDifferential.D ((constCurve D A).toScheme.presheaf.stalk y)
          (𝒟.C_A.toScheme.presheaf.stalk x) s) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact hD_I s hs)
      (fun a' ω => (hsmul_C0 a' ω).symm) het
  have htop_eq : (⊤ : Submodule (𝒟.C_A.toScheme.presheaf.stalk x) Ω_x) = subI := by
    rw [eq_comm, Submodule.eq_top_iff']
    intro ω
    rw [← Submodule.Quotient.mk_eq_zero]
    exact @Subsingleton.elim _ hQ_sub _ _
  have hbot_eq : (⊤ : Submodule (𝒟.C_A.toScheme.presheaf.stalk x) Ω_x) = ⊥ := by
    have hpow : ∀ n : ℕ,
        (⊤ : Submodule (𝒟.C_A.toScheme.presheaf.stalk x) Ω_x) = I_C ^ n • ⊤ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Submodule.mul_smul]
        change ⊤ = I_C ^ n • subI
        rw [← htop_eq]
        exact ih
    have hN' := hpow N
    rw [hI_pow, Submodule.bot_smul] at hN'
    exact hN'
  exact ⟨fun a b => by
    have ha : a ∈ (⊥ : Submodule (𝒟.C_A.toScheme.presheaf.stalk x) Ω_x) := by
      rw [← hbot_eq]; trivial
    have hb : b ∈ (⊥ : Submodule (𝒟.C_A.toScheme.presheaf.stalk x) Ω_x) := by
      rw [← hbot_eq]; trivial
    rw [Submodule.mem_bot] at ha hb
    exact ha.trans hb.symm⟩

/-- Outside the reduction `R_A` of the branch/ramification support `Z`, the stalk of
`moduleOfDifferentials` on `𝒟.C_A` vanishes. -/
theorem moduleOfDifferentials_stalk_subsingleton_of_notMem {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} {π : CurveCover k C D} {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [Algebra k A] {aug : A →ₐ[k] k} (𝒟 : DeformationOver π aug)
    {x₀ : C.toScheme}
    (het : let _ := schemeStalkAlgebra π.toHom x₀
      Subsingleton (KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom x₀))
        (C.toScheme.presheaf.stalk x₀))) :
    let x := (deformationReductionMap 𝒟).base x₀
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
      ((ExtensionByZeroModules.toAb (structureSheafRing 𝒟.C_A.toScheme.toRingedSpace)).obj
        (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
          𝒟.cover.toHom.toLRSHom.toShHom))) := by
  intro x
  let f := 𝒟.cover.toHom
  let O := structureSheafRing 𝒟.C_A.toScheme.toRingedSpace
  let Ω := Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials f.toLRSHom.toShHom
  let e_stalk := @moduleOfDifferentials_stalkLinearEquiv_kaehler _ _ f x
  have hΩ_sub := @kaehler_subsingleton_of_reduction_stalk k _ _ C D π A _ _ _ _ aug 𝒟 x₀
    (schemeStalkAlgebra f x) rfl (schemeStalkAlgebra π.toHom x₀) rfl het
  have hstalk_sub : Subsingleton (AlgebraicGeometry.SheafOfModules.stalkObj O x Ω) :=
    ⟨fun a b => e_stalk.injective (@Subsingleton.elim _ hΩ_sub _ _)⟩
  exact @AddCommGrpCat.isZero_of_subsingleton _ hstalk_sub

end DeformationStalkVanishing

section ExtTwoVanishing

/-- Helper: explicit `IsIso` composition without local `haveI`. -/
theorem isIso_comp' {𝒞 : Type*} [Category 𝒞] {X Y Z : 𝒞} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsIso f) (hg : IsIso g) : IsIso (f ≫ g) :=
  @IsIso.comp_isIso _ _ _ _ _ f g hf hg

/-- Helper: explicit `asIso` without local `haveI`. -/
def asIso' {𝒞 : Type*} [Category 𝒞] {X Y : 𝒞} {f : X ⟶ Y} (hf : IsIso f) : X ≅ Y :=
  @asIso _ _ _ _ f hf

/-- Helper: explicit `IsIso` cancellation on the left without local `haveI`. -/
theorem isIso_of_comp_left' {𝒞 : Type*} [Category 𝒞] {X Y Z : 𝒞} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsIso f) (hfg : IsIso (f ≫ g)) : IsIso g :=
  @IsIso.of_isIso_comp_left _ _ _ _ _ f g hf hfg

/-- Helper: explicit `Functor.map_isIso` without local `haveI`. -/
theorem isIso_map' {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟)
    {X Y : 𝒞} {f : X ⟶ Y} (hf : IsIso f) : IsIso (F.map f) :=
  (F.mapIso (asIso' hf)).isIso_hom

/-- Stalkwise additivity of `ExtensionByZeroModules.toAb O ⋙ stalkFunctor`. -/
theorem toAb_stalk_map_add {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (x : X) {M N : SheafOfModules.{u} O} (f g : M ⟶ N) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((ExtensionByZeroModules.toAb O).map (f + g)) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ((ExtensionByZeroModules.toAb O).map f) +
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ((ExtensionByZeroModules.toAb O).map g) := by
  have htoAb : (ExtensionByZeroModules.toAb O).map (f + g) =
      (ExtensionByZeroModules.toAb O).map f + (ExtensionByZeroModules.toAb O).map g := rfl
  rw [htoAb]
  exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_add

/-- For an open `U ⊆ X` and a point `x ∈ U`, the adjunction counit `(j_U)_! (j_U^* M) ⟶ M`
induces an isomorphism on stalks at `x`. -/
theorem isIso_stalk_jShriekCounit {X : TopCat.{u}} (U : Opens X)
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (M : SheafOfModules.{u} O) (x : X) (hx : x ∈ U) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((ExtensionByZeroModules.toAb O).map
        ((ExtensionByZeroModules.jShriekAdjunction U O).counit.app M))) := by
  have hunit := ExtensionByZeroModules.isIso_jShriekAdjunction_unit U O
  have hunit_app : IsIso ((ExtensionByZeroModules.jShriekAdjunction U O).unit.app
      ((ExtensionByZeroModules.jStar U O).obj M)) :=
    (NatTrans.isIso_iff_isIso_app _).mp hunit _
  let u_iso := asIso' hunit_app
  have htri := (ExtensionByZeroModules.jShriekAdjunction U O).right_triangle_components M
  have hmap_eq : (ExtensionByZeroModules.jStar U O).map
      ((ExtensionByZeroModules.jShriekAdjunction U O).counit.app M) = u_iso.inv := by
    calc
      (ExtensionByZeroModules.jStar U O).map
          ((ExtensionByZeroModules.jShriekAdjunction U O).counit.app M)
        = (u_iso.inv ≫ u_iso.hom) ≫ (ExtensionByZeroModules.jStar U O).map
            ((ExtensionByZeroModules.jShriekAdjunction U O).counit.app M) := by
          rw [u_iso.inv_hom_id, Category.id_comp]
      _ = u_iso.inv ≫ ((ExtensionByZeroModules.jShriekAdjunction U O).unit.app _ ≫
            (ExtensionByZeroModules.jStar U O).map
              ((ExtensionByZeroModules.jShriekAdjunction U O).counit.app M)) := by
          rw [Category.assoc]
          rfl
      _ = u_iso.inv := by
          rw [htri]
          exact Category.comp_id _
  have hmap_iso : IsIso ((ExtensionByZeroModules.jStar U O).map
      ((ExtensionByZeroModules.jShriekAdjunction U O).counit.app M)) := by
    rw [hmap_eq]
    exact u_iso.symm.isIso_hom
  have hstalkU : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (⟨x, hx⟩ :
        ExtensionByZeroModules.Usp U)).map
      (Functor.whiskerLeft (TopCat.Presheaf.imF U).op
        ((ExtensionByZeroModules.toAb O).map
          ((ExtensionByZeroModules.jShriekAdjunction U O).counit.app M)))) := by
    rw [← ExtensionByZeroModules.toAb_jStar_map U O]
    exact isIso_map' _ (isIso_map' _ hmap_iso)
  exact (TopCat.Presheaf.isIso_stalkFunctor_map_whiskerLeft_iff U
    ((ExtensionByZeroModules.toAb O).obj _) ((ExtensionByZeroModules.toAb O).obj M)
    ((ExtensionByZeroModules.toAb O).map ((ExtensionByZeroModules.jShriekAdjunction U O).counit.app M))
    ⟨x, hx⟩).mp hstalkU

/-- `Ext²` vanishes along isomorphisms in the first variable. -/
theorem extTwo_eq_zero_of_isIso {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [HasExt.{u} 𝒞]
    {M₁ M₂ G : 𝒞} (e : M₁ ≅ M₂) (h₂ : ∀ η : Abelian.Ext.{u} M₂ G 2, η = 0)
    (ξ : Abelian.Ext.{u} M₁ G 2) : ξ = 0 := by
  have h0 : (Abelian.Ext.mk₀ e.inv).comp ξ (zero_add 2) = 0 := h₂ _
  calc
    ξ = (Abelian.Ext.mk₀ (𝟙 M₁)).comp ξ (zero_add 2) := (Abelian.Ext.mk₀_id_comp ξ).symm
    _ = (Abelian.Ext.mk₀ (e.hom ≫ e.inv)).comp ξ (zero_add 2) := by rw [Iso.hom_inv_id]
    _ = (Abelian.Ext.mk₀ e.hom).comp ((Abelian.Ext.mk₀ e.inv).comp ξ (zero_add 2)) (zero_add 2) :=
      (Abelian.Ext.mk₀_comp_mk₀_assoc e.hom e.inv ξ).symm
    _ = 0 := by rw [h0, Abelian.Ext.comp_zero]

/-- Stalkwise `IsIso` composition for `ExtensionByZeroModules.toAb O`. -/
theorem stalk_toAb_comp_isIso {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {M₁ M₂ M₃ : SheafOfModules.{u} O} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (x : X)
    (hf : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((ExtensionByZeroModules.toAb O).map f)))
    (hg : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((ExtensionByZeroModules.toAb O).map g))) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((ExtensionByZeroModules.toAb O).map (f ≫ g))) := by
  rw [Functor.map_comp, Functor.map_comp]
  exact isIso_comp' hf hg

/-- `j_W^* f` is an isomorphism whenever `toAb.map f` is a stalkwise isomorphism at all points of `W`. -/
theorem stalk_jStar_isIso {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (W : Opens X)
    {M N : SheafOfModules.{u} O} (f : M ⟶ N)
    (hf : ∀ y : ExtensionByZeroModules.Usp W,
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y.1).map
        ((ExtensionByZeroModules.toAb O).map f))) :
    IsIso ((ExtensionByZeroModules.jStar W O).map f) := by
  refine ExtensionByZeroModules.isIso_of_stalk_isIso (ExtensionByZeroModules.resRing W O) _
    fun y => ?_
  rw [ExtensionByZeroModules.toAb_jStar_map W O]
  exact (TopCat.Presheaf.isIso_stalkFunctor_map_whiskerLeft_iff W
    ((ExtensionByZeroModules.toAb O).obj M) ((ExtensionByZeroModules.toAb O).obj N)
    ((ExtensionByZeroModules.toAb O).map f) y).mpr (hf y)

/-- If a sheaf of `O`-modules has zero stalks at every point, then `Ext²(M, G) = 0`. -/
theorem extTwo_empty_support_eq_zero {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (M G : SheafOfModules.{u} O)
    (hzero : ∀ x : X, IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
      ((ExtensionByZeroModules.toAb O).obj M)))
    (ξ : Abelian.Ext.{u} M G 2) : ξ = 0 := by
  have h0iso : IsIso (0 : M ⟶ M) := by
    refine ExtensionByZeroModules.isIso_of_stalk_isIso O (0 : M ⟶ M) fun x => ?_
    have hx0 := hzero x
    have h0map : (ExtensionByZeroModules.toAb O).map (0 : M ⟶ M) = 0 := rfl
    rw [h0map, (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_zero]
    exact ⟨⟨0, hx0.eq_of_src _ _, hx0.eq_of_src _ _⟩⟩
  have h1eq : (𝟙 M : M ⟶ M) = 0 := ((asIso' h0iso).inv_hom_id).symm.trans comp_zero
  calc
    ξ = (Abelian.Ext.mk₀ (𝟙 M)).comp ξ (zero_add 2) := (Abelian.Ext.mk₀_id_comp ξ).symm
    _ = (Abelian.Ext.mk₀ (0 : M ⟶ M)).comp ξ (zero_add 2) := by rw [h1eq]
    _ = 0 := by rw [Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]

/-- On `𝒟.C_A`, if a sheaf of modules `M` vanishes on stalks outside a finite set `S` of closed
points and receives a map `c : M ⟶ Ω` that is a stalkwise isomorphism on an open neighborhood `U`
of `S`, then `Ext²(M, G) = 0` for every quasi-coherent `G`. -/
theorem extTwo_finset_support_eq_zero {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} {π : CurveCover k C D} {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [Algebra k A] {aug : A →ₐ[k] k} (𝒟 : DeformationOver π aug)
    (G : SheafOfModules.{u} 𝒟.C_A.toScheme.ringCatSheaf)
    [hG : (G : 𝒟.C_A.toScheme.Modules).IsQuasicoherent]
    (S : Finset 𝒟.C_A.toScheme)
    (hS_closed : ∀ z ∈ S, IsClosed ({z} : Set 𝒟.C_A.toScheme)) :
    ∀ (M : SheafOfModules.{u} 𝒟.C_A.toScheme.ringCatSheaf),
      (∀ x : 𝒟.C_A.toScheme, x ∉ (S : Set 𝒟.C_A.toScheme) →
        IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
          ((ExtensionByZeroModules.toAb 𝒟.C_A.toScheme.ringCatSheaf).obj M))) →
      (∃ (U : Opens 𝒟.C_A.toScheme.carrier) (c : M ⟶
          Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
            𝒟.cover.toHom.toLRSHom.toShHom),
        (S : Set 𝒟.C_A.toScheme) ⊆ (U : Set 𝒟.C_A.toScheme) ∧
        ∀ x : 𝒟.C_A.toScheme, x ∈ U →
          IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
            ((ExtensionByZeroModules.toAb 𝒟.C_A.toScheme.ringCatSheaf).map c))) →
      ∀ ξ : Abelian.Ext.{u} M G 2, ξ = 0 := by
  classical
  let X := 𝒟.C_A.toScheme
  let O : Sheaf (Opens.grothendieckTopology X) RingCat.{u} := X.ringCatSheaf
  let Ω := Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
    𝒟.cover.toHom.toLRSHom.toShHom
  induction S using Finset.induction_on with
  | empty =>
    intro M hzero _ ξ
    exact extTwo_empty_support_eq_zero 𝒟.C_A.toScheme.ringCatSheaf M G
      (fun x => hzero x (by simp)) ξ
  | insert z S' hz_nmem ih =>
    intro M hzero ⟨U, c, hSU, hc_iso⟩ ξ
    have hS'_closed : ∀ w ∈ S', IsClosed ({w} : Set X) :=
      fun w hw => hS_closed w (Finset.mem_insert_of_mem hw)
    have hz_closed : IsClosed ({z} : Set X) := hS_closed z (Finset.mem_insert_self z S')
    have hS'_set_closed : IsClosed (S' : Set X) := by
      have heq : (S' : Set X) = ⋃ w ∈ S', ({w} : Set X) := by ext x; simp
      rw [heq]
      exact isClosed_biUnion_finset hS'_closed
    let U₁ : Opens X.carrier := ⟨({z} : Set X)ᶜ, hz_closed.isOpen_compl⟩
    let U₂ : Opens X.carrier := ⟨(S' : Set X)ᶜ, hS'_set_closed.isOpen_compl⟩
    let M₁ := (ExtensionByZeroModules.jShriek U₁ O).obj ((ExtensionByZeroModules.jStar U₁ O).obj M)
    let M₂ := (ExtensionByZeroModules.jShriek U₂ O).obj ((ExtensionByZeroModules.jStar U₂ O).obj M)
    let c₁ : M₁ ⟶ M := (ExtensionByZeroModules.jShriekAdjunction U₁ O).counit.app M
    let c₂ : M₂ ⟶ M := (ExtensionByZeroModules.jShriekAdjunction U₂ O).counit.app M
    let φ : M₁ ⊞ M₂ ⟶ M := biprod.desc c₁ c₂
    have hφ_iso : IsIso φ := by
      refine ExtensionByZeroModules.isIso_of_stalk_isIso O φ fun x => ?_
      let F := ExtensionByZeroModules.toAb O ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
      by_cases hxz : x = z
      · subst hxz
        have hM₁_0 : IsZero (F.obj M₁) :=
          ExtensionByZeroModules.isZero_stalk_jShriek U₁ O _ x (by simp [U₁])
        have hinr : IsIso (F.map (biprod.inr : M₂ ⟶ M₁ ⊞ M₂)) := by
          refine ⟨⟨F.map biprod.snd, ?_, ?_⟩⟩
          · rw [← F.map_comp, biprod.inr_snd, F.map_id]
          · have htot : F.map (𝟙 (M₁ ⊞ M₂)) =
                F.map ((biprod.fst : M₁ ⊞ M₂ ⟶ M₁) ≫ (biprod.inl : M₁ ⟶ M₁ ⊞ M₂)) +
                  F.map ((biprod.snd : M₁ ⊞ M₂ ⟶ M₂) ≫ (biprod.inr : M₂ ⟶ M₁ ⊞ M₂)) := by
              rw [← (biprod.total :
                (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) ≫ (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) +
                  (biprod.snd : M₁ ⊞ M₂ ⟶ M₂) ≫ (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) = 𝟙 (M₁ ⊞ M₂))]
              exact toAb_stalk_map_add O x _ _
            have h0 : F.map ((biprod.fst : M₁ ⊞ M₂ ⟶ M₁) ≫ (biprod.inl : M₁ ⟶ M₁ ⊞ M₂)) = 0 := by
              rw [F.map_comp, hM₁_0.eq_of_tgt (F.map (biprod.fst : M₁ ⊞ M₂ ⟶ M₁)) 0, zero_comp]
            rw [F.map_id, h0, zero_add, F.map_comp] at htot
            exact htot.symm
        have hc₂ : IsIso (F.map c₂) :=
          isIso_stalk_jShriekCounit U₂ O M x (by simpa [U₂] using hz_nmem)
        have hcomp : IsIso (F.map (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) ≫ F.map φ) := by
          rw [← F.map_comp, biprod.inr_desc]
          exact hc₂
        exact isIso_of_comp_left' hinr hcomp
      · by_cases hxS' : x ∈ S'
        · have hM₂_0 : IsZero (F.obj M₂) :=
            ExtensionByZeroModules.isZero_stalk_jShriek U₂ O _ x (by simp [U₂, hxS'])
          have hinl : IsIso (F.map (biprod.inl : M₁ ⟶ M₁ ⊞ M₂)) := by
            refine ⟨⟨F.map (biprod.fst : M₁ ⊞ M₂ ⟶ M₁), ?_, ?_⟩⟩
            · rw [← F.map_comp, biprod.inl_fst, F.map_id]
            · have htot : F.map (𝟙 (M₁ ⊞ M₂)) =
                  F.map ((biprod.fst : M₁ ⊞ M₂ ⟶ M₁) ≫ (biprod.inl : M₁ ⟶ M₁ ⊞ M₂)) +
                    F.map ((biprod.snd : M₁ ⊞ M₂ ⟶ M₂) ≫ (biprod.inr : M₂ ⟶ M₁ ⊞ M₂)) := by
                rw [← (biprod.total :
                  (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) ≫ (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) +
                    (biprod.snd : M₁ ⊞ M₂ ⟶ M₂) ≫ (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) = 𝟙 (M₁ ⊞ M₂))]
                exact toAb_stalk_map_add O x _ _
              have h0 : F.map ((biprod.snd : M₁ ⊞ M₂ ⟶ M₂) ≫ (biprod.inr : M₂ ⟶ M₁ ⊞ M₂)) = 0 := by
                rw [F.map_comp, hM₂_0.eq_of_tgt (F.map (biprod.snd : M₁ ⊞ M₂ ⟶ M₂)) 0, zero_comp]
              rw [F.map_id, h0, add_zero, F.map_comp] at htot
              exact htot.symm
          have hc₁ : IsIso (F.map c₁) :=
            isIso_stalk_jShriekCounit U₁ O M x (by simpa [U₁] using hxz)
          have hcomp : IsIso (F.map (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) ≫ F.map φ) := by
            rw [← F.map_comp, biprod.inl_desc]
            exact hc₁
          exact isIso_of_comp_left' hinl hcomp
        · have hx_not : x ∉ (insert z S' : Finset X) := by simp [hxz, hxS']
          have hM_0 : IsZero (F.obj M) := hzero x hx_not
          have hc₁_iso : IsIso (F.map c₁) :=
            isIso_stalk_jShriekCounit U₁ O M x (by simpa [U₁] using hxz)
          have hc₂_iso : IsIso (F.map c₂) :=
            isIso_stalk_jShriekCounit U₂ O M x (by simpa [U₂] using hxS')
          have hM₁_0 : IsZero (F.obj M₁) := hM_0.of_iso (asIso' hc₁_iso)
          have hM₂_0 : IsZero (F.obj M₂) := hM_0.of_iso (asIso' hc₂_iso)
          have hsum_0 : IsZero (F.obj (M₁ ⊞ M₂)) := by
            refine (Limits.IsZero.iff_id_eq_zero _).mpr ?_
            have htot : F.map (𝟙 (M₁ ⊞ M₂)) =
                F.map ((biprod.fst : M₁ ⊞ M₂ ⟶ M₁) ≫ (biprod.inl : M₁ ⟶ M₁ ⊞ M₂)) +
                  F.map ((biprod.snd : M₁ ⊞ M₂ ⟶ M₂) ≫ (biprod.inr : M₂ ⟶ M₁ ⊞ M₂)) := by
              rw [← (biprod.total :
                (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) ≫ (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) +
                  (biprod.snd : M₁ ⊞ M₂ ⟶ M₂) ≫ (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) = 𝟙 (M₁ ⊞ M₂))]
              exact toAb_stalk_map_add O x _ _
            have h1 : F.map ((biprod.fst : M₁ ⊞ M₂ ⟶ M₁) ≫ (biprod.inl : M₁ ⟶ M₁ ⊞ M₂)) = 0 := by
              rw [F.map_comp, hM₁_0.eq_of_tgt (F.map (biprod.fst : M₁ ⊞ M₂ ⟶ M₁)) 0, zero_comp]
            have h2 : F.map ((biprod.snd : M₁ ⊞ M₂ ⟶ M₂) ≫ (biprod.inr : M₂ ⟶ M₁ ⊞ M₂)) = 0 := by
              rw [F.map_comp, hM₂_0.eq_of_tgt (F.map (biprod.snd : M₁ ⊞ M₂ ⟶ M₂)) 0, zero_comp]
            rw [F.map_id, h1, h2, add_zero] at htot
            exact htot
          exact ⟨⟨0, hsum_0.eq_of_src _ _, hM_0.eq_of_src _ _⟩⟩
    have hM₁_0 : ∀ x : X, x ∉ (S' : Set X) →
        IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
          ((ExtensionByZeroModules.toAb O).obj M₁)) := by
      intro x hx
      by_cases hxU₁ : x ∈ U₁
      · have hxz : x ≠ z := by simpa [U₁] using hxU₁
        have hc₁ : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
            ((ExtensionByZeroModules.toAb O).map c₁)) :=
          isIso_stalk_jShriekCounit U₁ O M x hxU₁
        exact (hzero x (by simp [hxz, hx])).of_iso (asIso' hc₁)
      · exact ExtensionByZeroModules.isZero_stalk_jShriek U₁ O _ x hxU₁
    have hM₁_match : ∃ (U' : Opens X.carrier) (c' : M₁ ⟶ Ω),
        (S' : Set X) ⊆ (U' : Set X) ∧
        ∀ x : X, x ∈ U' →
          IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
            ((ExtensionByZeroModules.toAb O).map c')) := by
      refine ⟨U ⊓ U₁, c₁ ≫ c, fun x hx => ?_, fun x hx => ?_⟩
      · exact ⟨hSU (Finset.mem_insert_of_mem hx), fun heq => hz_nmem (heq ▸ hx)⟩
      · exact stalk_toAb_comp_isIso O c₁ c x
          (isIso_stalk_jShriekCounit U₁ O M x hx.2) (hc_iso x hx.1)
    have hExtM₁ : ∀ η : Abelian.Ext.{u} M₁ G 2, η = 0 := ih hS'_closed M₁ hM₁_0 hM₁_match
    have hExtM₂ : ∀ η : Abelian.Ext.{u} M₂ G 2, η = 0 := by
      intro η
      have hM₂_0 : ∀ x : X, x ≠ z →
          IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
            ((ExtensionByZeroModules.toAb O).obj M₂)) := by
        intro x hxz
        by_cases hxU₂ : x ∈ U₂
        · have hxS' : x ∉ S' := by simpa [U₂] using hxU₂
          have hc₂ : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
              ((ExtensionByZeroModules.toAb O).map c₂)) :=
            isIso_stalk_jShriekCounit U₂ O M x hxU₂
          exact (hzero x (by simp [hxz, hxS'])).of_iso (asIso' hc₂)
        · exact ExtensionByZeroModules.isZero_stalk_jShriek U₂ O _ x hxU₂
      obtain ⟨V, hV, hzV, -, hstdV⟩ :=
        smoothOfRelDimOne_exists_affine_standard (k := k) (constCurve D A)
          (𝒟.cover.toHom.base z) ⊤ trivial
      let W₀ : X.Opens := U ⊓ (U₂ ⊓ 𝒟.cover.toHom ⁻¹ᵁ V)
      have hzW₀ : z ∈ W₀ := ⟨hSU (Finset.mem_insert_self z S'), hz_nmem, hzV⟩
      obtain ⟨W, hW, hzW, hW_le, hstdW⟩ :=
        smoothOfRelDimOne_exists_affine_standard (k := k) 𝒟.C_A z W₀ hzW₀
      have hWU : W ≤ U := hW_le.trans inf_le_left
      have hWU₂ : W ≤ U₂ := hW_le.trans (inf_le_right.trans inf_le_left)
      have hWV : W ≤ 𝒟.cover.toHom ⁻¹ᵁ V := hW_le.trans (inf_le_right.trans inf_le_right)
      obtain ⟨SX, hSX, hSX₁, hSX₂, hSX₃⟩ :=
        affine_jShriek_cotangent_shortExact 𝒟 hV hW hWV ⟨⟨z, hzW⟩⟩ hstdV hstdW
      have hSX_0 : ∀ ζ : Abelian.Ext.{u} SX.X₃ G 2, ζ = 0 :=
        fun ζ => ext_shortExact_jShriekUnit_eq_zero X W hW G SX hSX hSX₁ hSX₂ ζ
      have hcounit_iso : IsIso ((ExtensionByZeroModules.jShriekAdjunction W O).counit.app M₂) :=
        ExtensionByZeroModules.counit_isIso_of_stalk_isZero W O M₂ fun x hxW =>
          hM₂_0 x (fun heq => hxW (heq ▸ hzW))
      have hrest_iso : IsIso ((ExtensionByZeroModules.jStar W O).map (c₂ ≫ c)) :=
        stalk_jStar_isIso O W (c₂ ≫ c) fun y =>
          stalk_toAb_comp_isIso O c₂ c y.1
            (isIso_stalk_jShriekCounit U₂ O M y.1 (hWU₂ y.2)) (hc_iso y.1 (hWU y.2))
      let eM₂ : M₂ ≅ SX.X₃ :=
        (asIso' hcounit_iso).symm ≪≫
          (ExtensionByZeroModules.jShriek W O).mapIso (asIso' hrest_iso) ≪≫
          eqToIso hSX₃.symm
      exact extTwo_eq_zero_of_isIso eM₂ hSX_0 η
    let e_b : M₁ ⊞ M₂ ≅ M := asIso' hφ_iso
    have hExtSum : ∀ ζ : Abelian.Ext.{u} (M₁ ⊞ M₂) G 2, ζ = 0 := fun ζ => by
      have hinj := (Abelian.Ext.biprodAddEquiv (X₁ := M₁) (X₂ := M₂) (Y := G) (n := 2)).injective
      apply hinj
      rw [map_zero]
      exact Prod.ext (hExtM₁ _) (hExtM₂ _)
    exact extTwo_eq_zero_of_isIso e_b.symm hExtSum ξ

/-- For any deformation `𝒟` over `A` and any quasi-coherent `𝒪_{C_A}`-module `G`,
`Abelian.Ext.{u} (moduleOfDifferentials 𝒟.cover) G 2 = 0`. -/
theorem extTwo_moduleOfDifferentials_eq_zero {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} {π : CurveCover k C D} {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [Algebra k A] {aug : A →ₐ[k] k} (𝒟 : DeformationOver π aug)
    (G : SheafOfModules.{u} 𝒟.C_A.toScheme.ringCatSheaf)
    [hG : (G : 𝒟.C_A.toScheme.Modules).IsQuasicoherent]
    (Ω : SheafOfModules.{u} 𝒟.C_A.toScheme.ringCatSheaf)
    (hΩ : Ω = (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
      𝒟.cover.toHom.toLRSHom.toShHom : SheafOfModules.{u} 𝒟.C_A.toScheme.ringCatSheaf))
    (ξ : Abelian.Ext.{u} Ω G 2) :
    ξ = 0 := by
  obtain ⟨Z, hZ_fin, -, hZ_pt, hZ_het⟩ := exists_finite_closed_kaehler_support_base π
  let Z_A : Set 𝒟.C_A.toScheme := (deformationReductionMap 𝒟).base '' Z
  have hZA_fin : Z_A.Finite := hZ_fin.image _
  let S : Finset 𝒟.C_A.toScheme := hZA_fin.toFinset
  have hS_closed : ∀ z ∈ S, IsClosed ({z} : Set 𝒟.C_A.toScheme) := by
    intro z hz
    rw [Set.Finite.mem_toFinset] at hz
    obtain ⟨x₀, hx₀, rfl⟩ := hz
    have hci : IsClosedImmersion (deformationReductionMap 𝒟) :=
      isClosedImmersion_deformationReductionMap 𝒟
    have hmap := hci.isClosedEmbedding.isClosedMap
    rw [← Set.image_singleton]
    exact hmap {x₀} (hZ_pt x₀ hx₀)
  refine extTwo_finset_support_eq_zero 𝒟 G S hS_closed Ω (fun x hx => ?_)
    ⟨⊤, (eqToIso hΩ).hom, Set.subset_univ _, fun _ _ =>
      isIso_map' _ (isIso_map' _ (eqToIso hΩ).isIso_hom)⟩
    ξ
  obtain ⟨x₀, rfl⟩ := (bijective_deformationReductionMap_base 𝒟).2 x
  have hx₀Z : x₀ ∉ Z := fun hmem => hx ((Set.Finite.mem_toFinset hZA_fin).mpr ⟨x₀, hmem, rfl⟩)
  have htoAb_eq : (ExtensionByZeroModules.toAb
      (structureSheafRing 𝒟.C_A.toScheme.toRingedSpace)).obj
        (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
          𝒟.cover.toHom.toLRSHom.toShHom) =
      (ExtensionByZeroModules.toAb 𝒟.C_A.toScheme.ringCatSheaf).obj Ω := by
    rw [hΩ]
    rfl
  rw [← htoAb_eq]
  exact moduleOfDifferentials_stalk_subsingleton_of_notMem 𝒟 (hZ_het x₀ hx₀Z)

end ExtTwoVanishing

section Prop22AndProp23

/-- Global `Ext²(L^•_{C_A/D_A}, G)` vanishes for every quasi-coherent `G` on `𝒟.C_A`. -/
theorem cotangentExtTwo_eq_zero_of_deformation {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} {π : CurveCover k C D} {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [Algebra k A] {aug : A →ₐ[k] k} (𝒟 : DeformationOver π aug)
    (G : SheafOfModules.{u} 𝒟.C_A.toScheme.ringCatSheaf)
    [hG : (G : 𝒟.C_A.toScheme.Modules).IsQuasicoherent]
    (ξ : Stacks.Sheaves.RingedSpaceCotangent.cotangentExt
      𝒟.cover.toHom.toLRSHom.toShHom G 2) :
    ξ = 0 := by
  let O : Sheaf (Opens.grothendieckTopology 𝒟.C_A.toScheme) RingCat.{u} :=
    𝒟.C_A.toScheme.ringCatSheaf
  let Ω : SheafOfModules.{u} O := Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
    𝒟.cover.toHom.toLRSHom.toShHom
  let eHom : Abelian.Ext.{u} Ω G 2 ≃
      ShiftedHom ((DerivedCategory.singleFunctor (SheafOfModules.{u} O) 0).obj Ω)
        ((DerivedCategory.singleFunctor (SheafOfModules.{u} O) 0).obj G) ((2 : ℕ) : ℤ) :=
    Abelian.Ext.homEquiv
  have hshift_eq : ∀ u v : ShiftedHom
      ((DerivedCategory.singleFunctor (SheafOfModules.{u} O) 0).obj Ω)
      ((DerivedCategory.singleFunctor (SheafOfModules.{u} O) 0).obj G) ((2 : ℕ) : ℤ),
      u = v := fun u v => by
    have hpre : eHom.symm u = eHom.symm v :=
      (extTwo_moduleOfDifferentials_eq_zero 𝒟 G Ω rfl _).trans
        (extTwo_moduleOfDifferentials_eq_zero 𝒟 G Ω rfl _).symm
    exact eHom.symm.injective hpre
  obtain ⟨e⟩ := curveCover_cotangentComplexDerived_iso_single π aug 𝒟
  exact (cancel_epi e.inv).mp (hshift_eq (e.inv ≫ ξ)
    (e.inv ≫ (0 : Stacks.Sheaves.RingedSpaceCotangent.cotangentExt
      𝒟.cover.toHom.toLRSHom.toShHom G 2)))

/-- **Proposition 2.3 (unobstructed Artinian lifting of curve covers)**:
for any small Artinian extension `E : SmallExtension k A' A` and any deformation
`𝒟 : DeformationOver π E.aug`, a lifted deformation `LiftOfDeformation π E 𝒟` exists. -/
theorem proposition_2_3 {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} {π : CurveCover k C D} {A' A : Type u} [CommRing A'] [CommRing A]
    [Algebra k A'] [Algebra k A] [IsLocalRing A'] [IsLocalRing A]
    [IsArtinianRing A'] [IsArtinianRing A]
    (E : SmallExtension k A' A) (𝒟 : DeformationOver π E.aug) :
    Nonempty (LiftOfDeformation π E 𝒟) :=
  (prop_2_2_obstruction_eq_zero_iff E 𝒟).mp
    (cotangentExtTwo_eq_zero_of_deformation 𝒟 (pulledIdeal E 𝒟)
      (prop_2_2_obstruction E 𝒟))

/-- Compatibility of `constCurveBaseChangeIso` with `baseThickening` for a `SmallExtension`. -/
theorem constCurveBaseChangeIso_hom_comp_baseThickening {k A' A : Type u} [Field k]
    [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
    [IsLocalRing A'] [IsLocalRing A] [IsArtinianRing A'] [IsArtinianRing A]
    (E : SmallExtension k A' A) (D : SmoothCurve k) :
    (DeformationOver.constCurveBaseChangeIso D E.proj).hom ≫ baseThickening E D =
      pullback.snd (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) (constCurve D A').str := by
  apply pullback.hom_ext
  · change ((DeformationOver.constCurveBaseChangeIso D E.proj).hom ≫ baseThickening E D) ≫
        (constCurve D A').str =
      pullback.snd (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) (constCurve D A').str ≫
        (constCurve D A').str
    rw [Category.assoc]
    have hbt_fst : baseThickening E D ≫ (constCurve D A').str =
        (constCurve D A).str ≫ Spec.map (CommRingCat.ofHom E.proj.toRingHom) := by
      dsimp only [baseThickening, constCurve, RelativeSmoothCurve.baseChange,
        RelativeSmoothCurve.str, SmoothCurve.toRelativeSmoothCurve]
      simp
    rw [hbt_fst, ← Category.assoc, DeformationOver.constCurveBaseChangeIso_hom_fst]
    exact pullback.condition
  · change ((DeformationOver.constCurveBaseChangeIso D E.proj).hom ≫ baseThickening E D) ≫
        pullback.snd (baseSpecMap k A') D.str =
      pullback.snd (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) (constCurve D A').str ≫
        pullback.snd (baseSpecMap k A') D.str
    have hbt_snd : baseThickening E D ≫ pullback.snd (baseSpecMap k A') D.str =
        pullback.snd (baseSpecMap k A) D.str := by
      dsimp only [baseThickening]
      exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    have hpb_snd : (DeformationOver.constCurveBaseChangeIso D E.proj).hom ≫
          pullback.snd (baseSpecMap k A) D.str =
        pullback.snd (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) (constCurve D A').str ≫
          pullback.snd (baseSpecMap k A') D.str := by
      dsimp only [DeformationOver.constCurveBaseChangeIso]
      exact pullback.lift_snd _ _ _
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hbt_snd).trans hpb_snd)

/-- Restricting a first-order deformation `𝒟₁` along `TruncPoly.proj 0 ≤ 1` yields a lift from
order `0` to order `1`. -/
def zeroLiftOfFirstOrder {k : Type u} [Field k] {C D : SmoothCurve k}
    {π : CurveCover k C D} (𝒟₁ : DeformationOver π (TruncPoly.aug 1)) :
    LiftOfDeformation π (TruncPoly.smallExtension (k := k) 0)
      (𝒟₁.baseChange (TruncPoly.proj (Nat.zero_le 1)) (TruncPoly.comp_aug (Nat.zero_le 1))) where
  𝒟' := 𝒟₁
  i := pullback.snd (Spec.map (CommRingCat.ofHom (TruncPoly.proj (Nat.zero_le 1)).toRingHom))
    𝒟₁.C_A.str
  i_cover := by
    let E₀ := TruncPoly.smallExtension (k := k) 0
    have hcomp := constCurveBaseChangeIso_hom_comp_baseThickening E₀ D
    change pullback.snd _ 𝒟₁.C_A.str ≫ 𝒟₁.cover.toHom =
      ((𝒟₁.cover.baseChange (Spec.map (CommRingCat.ofHom E₀.proj.toRingHom))).toHom ≫
        (DeformationOver.constCurveBaseChangeIso D E₀.proj).hom) ≫ baseThickening E₀ D
    rw [Category.assoc, hcomp]
    dsimp only [RelativeCurveCover.baseChange]
    exact pullback_map_snd.symm
  isPullback_str :=
    (IsPullback.of_hasPullback
      (Spec.map (CommRingCat.ofHom (TruncPoly.proj (Nat.zero_le 1)).toRingHom)) 𝒟₁.C_A.str).flip
  red_compat := by
    let E₀ := TruncPoly.smallExtension (k := k) 0
    let 𝒟₀ := 𝒟₁.baseChange (TruncPoly.proj (Nat.zero_le 1)) (TruncPoly.comp_aug (Nat.zero_le 1))
    refine ⟨𝒟₀.redIso ≪≫ 𝒟₁.redIso.symm, ?_, by
      change (𝒟₀.redIso ≪≫ 𝒟₁.redIso.symm).hom ≫ 𝒟₁.redIso.hom = 𝒟₀.redIso.hom
      simp⟩
    let p_fst := pullback.fst (reductionPoint E₀.aug) 𝒟₀.C_A.str
    let p_proj := pullback.snd (Spec.map (CommRingCat.ofHom E₀.proj.toRingHom)) 𝒟₁.C_A.str
    let p_snd := pullback.snd (reductionPoint E₀.aug) 𝒟₀.C_A.str ≫ p_proj
    let q_snd := pullback.snd (reductionPoint E₀.aug') 𝒟₁.C_A.str
    have hpb_lift : p_fst ≫ reductionPoint E₀.aug' = p_snd ≫ 𝒟₁.C_A.str := by
      have hred : reductionPoint E₀.aug ≫ Spec.map (CommRingCat.ofHom E₀.proj.toRingHom) =
          reductionPoint E₀.aug' := by
        rw [reductionPoint, reductionPoint, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (congrArg AlgHom.toRingHom E₀.comp_aug))
      have hpb_proj : 𝒟₀.C_A.str ≫ Spec.map (CommRingCat.ofHom E₀.proj.toRingHom) = p_proj ≫ 𝒟₁.C_A.str :=
        pullback.condition
      rw [← hred, ← Category.assoc, pullback.condition (f := reductionPoint E₀.aug) (g := 𝒟₀.C_A.str),
        Category.assoc, hpb_proj]
      exact (Category.assoc (pullback.snd (reductionPoint E₀.aug) 𝒟₀.C_A.str) p_proj 𝒟₁.C_A.str).symm
    have hfst_eq : 𝒟₀.redIso.hom = pullback.lift p_fst p_snd hpb_lift ≫ 𝒟₁.redIso.hom := rfl
    have hsnd : 𝒟₀.redIso.hom ≫ 𝒟₁.redIso.inv ≫ q_snd = p_snd :=
      let q_snd' : (𝒟₁.C_A.fibre (reductionPoint (TruncPoly.aug 1))).toScheme ⟶ 𝒟₁.C_A.toScheme :=
        pullback.snd (reductionPoint (TruncPoly.aug 1)) 𝒟₁.C_A.str
      have h_inv : (𝒟₁.redIso.hom ≫ 𝒟₁.redIso.inv) ≫ q_snd' = q_snd' :=
        (congrArg (· ≫ q_snd') 𝒟₁.redIso.hom_inv_id).trans (Category.id_comp q_snd')
      have h_assoc : 𝒟₁.redIso.hom ≫ (𝒟₁.redIso.inv ≫ q_snd') = q_snd' :=
        (Category.assoc 𝒟₁.redIso.hom 𝒟₁.redIso.inv q_snd').symm.trans h_inv
      have h1 : (pullback.lift p_fst p_snd hpb_lift ≫ 𝒟₁.redIso.hom) ≫ (𝒟₁.redIso.inv ≫ q_snd') = p_snd :=
        ((Category.assoc (pullback.lift p_fst p_snd hpb_lift) 𝒟₁.redIso.hom (𝒟₁.redIso.inv ≫ q_snd')).trans
          (congrArg (pullback.lift p_fst p_snd hpb_lift ≫ ·) h_assoc)).trans
          (pullback.lift_snd p_fst p_snd hpb_lift)
      (congrArg (· ≫ 𝒟₁.redIso.inv ≫ q_snd') hfst_eq).trans h1
    exact (Category.assoc 𝒟₀.redIso.hom 𝒟₁.redIso.inv q_snd).trans hsnd

/-- Auxiliary inductive sequence of lifted deformations from order `m + 1`. -/
def liftedTower {k : Type u} [Field k] [CharZero k] {C D : SmoothCurve k}
    {π : CurveCover k C D} (𝒟₁ : DeformationOver π (TruncPoly.aug 1)) :
    ∀ m : ℕ, DeformationOver π (TruncPoly.aug (m + 1))
  | 0 => 𝒟₁
  | m + 1 =>
    (Classical.choice (proposition_2_3 (TruncPoly.smallExtension (m + 1)) (liftedTower 𝒟₁ m))).𝒟'

/-- Compatible Artinian lifting sequence indexed by all `n : ℕ` extending `𝒟₁`. -/
def compatibleDeformationSeq {k : Type u} [Field k] [CharZero k] {C D : SmoothCurve k}
    {π : CurveCover k C D} (𝒟₁ : DeformationOver π (TruncPoly.aug 1)) :
    ∀ n : ℕ, DeformationOver π (TruncPoly.aug n)
  | 0 => 𝒟₁.baseChange (TruncPoly.proj (Nat.zero_le 1)) (TruncPoly.comp_aug (Nat.zero_le 1))
  | m + 1 => liftedTower 𝒟₁ m

/-- Any first-order deformation `𝒟₁ : DeformationOver π (TruncPoly.aug 1)` lifts to a
compatible system `(𝒟 : ∀ n, DeformationOver π (TruncPoly.aug n))` over `k[t]/(t^{n+1})` with
`𝒟 1 = 𝒟₁` and `LiftOfDeformation (TruncPoly.smallExtension n) (𝒟 n)` lifting to `𝒟 (n + 1)`
for all `n : ℕ`. -/
theorem exists_compatible_system_of_firstOrder {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} {π : CurveCover k C D}
    (𝒟₁ : DeformationOver π (TruncPoly.aug 1)) :
    ∃ (𝒟 : ∀ n : ℕ, DeformationOver π (TruncPoly.aug n)),
      𝒟 1 = 𝒟₁ ∧
      ∀ n : ℕ, ∃ L : LiftOfDeformation π (TruncPoly.smallExtension n) (𝒟 n),
        L.𝒟' = 𝒟 (n + 1) := by
  refine ⟨compatibleDeformationSeq 𝒟₁, rfl, fun n => ?_⟩
  cases n with
  | zero => exact ⟨zeroLiftOfFirstOrder 𝒟₁, rfl⟩
  | succ m =>
    exact ⟨Classical.choice (proposition_2_3 (TruncPoly.smallExtension (m + 1))
      (liftedTower 𝒟₁ m)), rfl⟩

end Prop22AndProp23

end GlobalExtVanishingAndTower

end SimplyBranched.Deformation

namespace SimplyBranched

/-- **Proposition 2.2 (Illusie III.2.1.2.3 & III.2.1.3.3)**:
obstruction criterion and existence of an `Ext¹`-torsor structure on lift classes of a deformation
of a curve cover along a small Artinian extension (see `Deformation.prop_2_2_torsor` for the
canonical torsor instance). -/
theorem proposition_2_2 {k : Type u} [Field k] {C D : SmoothCurve k} {π : CurveCover k C D}
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
    [IsLocalRing A'] [IsLocalRing A] [IsArtinianRing A'] [IsArtinianRing A]
    (E : Deformation.SmallExtension k A' A) (𝒟 : Deformation.DeformationOver π E.aug) :
    (Deformation.prop_2_2_obstruction E 𝒟 = 0 ↔ Nonempty (Deformation.LiftOfDeformation π E 𝒟)) ∧
      (Nonempty (Deformation.LiftOfDeformation π E 𝒟) →
        Nonempty (AddTorsor
          (Stacks.Sheaves.RingedSpaceCotangent.cotangentExt
            𝒟.cover.toHom.toLRSHom.toShHom (Deformation.pulledIdeal E 𝒟) 1)
          (Deformation.LiftOfDeformation.Classes π E 𝒟))) :=
  ⟨Deformation.prop_2_2_obstruction_eq_zero_iff E 𝒟,
    fun hne => ⟨Deformation.prop_2_2_torsor E 𝒟 hne⟩⟩

/-- **Proposition 2.3 (unobstructedness of deformations of curve covers over Artinian rings)**. -/
theorem proposition_2_3 {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} {π : CurveCover k C D} {A' A : Type u} [CommRing A'] [CommRing A]
    [Algebra k A'] [Algebra k A] [IsLocalRing A'] [IsLocalRing A]
    [IsArtinianRing A'] [IsArtinianRing A]
    (E : Deformation.SmallExtension k A' A) (𝒟 : Deformation.DeformationOver π E.aug) :
    Nonempty (Deformation.LiftOfDeformation π E 𝒟) :=
  Deformation.proposition_2_3 E 𝒟

end SimplyBranched
