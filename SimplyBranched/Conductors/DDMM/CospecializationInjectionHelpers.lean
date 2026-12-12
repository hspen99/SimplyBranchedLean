/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.EtaleCohomologyDefs
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CupProductRestriction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ConstantSheafInverseImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.RestrictionComposition

/-!
# Pullback and Constant-Sheaf `Ext` Bridge for Cospecialization

Auxiliary functoriality and bridge results for constant-sheaf étale cohomology used by
`SimplyBranched.Conductors.DDMM.CospecializationInjection`:
1. `etaleConstantPullbackAddHom` and `etaleConstantPullback`: functorial pullback on constant-sheaf
   étale cohomology (`etaleConstantPullbackAddHom_comp`, `etaleConstantPullbackAddHom_id`, and
   `etaleConstantPullback_iso_eq_etaleH1AutOfIso`).
2. `etaleModuleExtAddEquiv` and `etaleModuleExtAddEquiv_constantExtRestriction`: canonical additive
   equivalence `Ext^q_Λ(Λ_X, Λ_X) ≃+ H^q_ét(X, Λ)` intertwining `constantExtRestriction` with
   `etaleConstantPullbackAddHom`, plus morphism-composition functoriality
   `constantExtRestriction_comp_morphism`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched SimplyBranched.WildConductor

universe u

/-! ## Section 1: Pullback on Constant-Sheaf Étale Cohomology and Automorphism Compatibility -/

section ConstantPullback

/-- The inverse of the canonical comparison between two left adjoints of `G` transposes to the
unit of the first adjunction. -/
lemma homEquiv_leftAdjointUniq_inv_app {C D : Type*} [Category* C] [Category* D]
    {F F' : C ⥤ D} {G : D ⥤ C} (adj1 : F ⊣ G) (adj2 : F' ⊣ G) (x : C) :
    adj2.homEquiv _ _ ((adj1.leftAdjointUniq adj2).inv.app x) = adj1.unit.app x := by
  rw [Adjunction.homEquiv_unit, ← Adjunction.unit_leftAdjointUniq_hom_app adj1 adj2,
    Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- Naturality of `etaleCohomologyRestrictionMap` in the coefficient sheaf at universe `u + 1`. -/
lemma etaleCohomologyRestrictionMap_map {X Y : Scheme.{u}} (π : X ⟶ Y)
    {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : F ⟶ G) (q : ℕ)
    (x : Sheaf.H.{u + 1} F q) :
    Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} π G q
        (Sheaf.H.map.{u + 1} φ q x) =
      Sheaf.H.map.{u + 1} ((Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} π).map φ) q
        (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} π F q x) := by
  rw [Stacks.EtaleCohomology.etaleCohomologyRestrictionMap_apply.{u, 0, u + 1},
    Stacks.EtaleCohomology.etaleCohomologyRestrictionMap_apply.{u, 0, u + 1}, Sheaf.H.map_apply,
    Sheaf.H.map_apply, Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    Abelian.Ext.comp_assoc_of_third_deg_zero]

/-- Two-step composition equality on `Sheaf.H.map`. -/
lemma sheafH_map_double_eq_double {X : Scheme.{u}}
    {F₁ F₂ F₃ F₄ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (a : F₁ ⟶ F₂) (b : F₂ ⟶ F₄) (c : F₁ ⟶ F₃) (d : F₃ ⟶ F₄)
    (h : a ≫ b = c ≫ d) (q : ℕ) (x : Sheaf.H.{u + 1} F₁ q) :
    Sheaf.H.map.{u + 1} b q (Sheaf.H.map.{u + 1} a q x) =
      Sheaf.H.map.{u + 1} d q (Sheaf.H.map.{u + 1} c q x) := by
  rw [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, h]

/-- Three-step vs two-step composition equality on `Sheaf.H.map`. -/
lemma sheafH_map_triple_eq_double {X : Scheme.{u}}
    {F₁ F₂ F₃ F₄ F₅ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (a : F₁ ⟶ F₂) (b : F₂ ⟶ F₃) (c : F₃ ⟶ F₅)
    (d : F₁ ⟶ F₄) (e : F₄ ⟶ F₅) (h : a ≫ b ≫ c = d ≫ e) (q : ℕ)
    (x : Sheaf.H.{u + 1} F₁ q) :
    Sheaf.H.map.{u + 1} c q (Sheaf.H.map.{u + 1} b q (Sheaf.H.map.{u + 1} a q x)) =
      Sheaf.H.map.{u + 1} e q (Sheaf.H.map.{u + 1} d q x) := by
  rw [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, h]

/-- Degree-`q` pullback map `H^q_ét(X, Λ) →+ H^q_ét(Y, Λ)` along a morphism `g : Y ⟶ X`,
built from `Stacks.EtaleCohomology.etaleCohomologyRestrictionMap` and the canonical
constant-sheaf inverse-image comparison. -/
def etaleConstantPullbackAddHom {X Y : Scheme.{u}} (g : Y ⟶ X) (Λ : Type) [CommRing Λ] (q : ℕ) :
    Sheaf.H.{u + 1} (etaleConstSheaf X Λ) q →+ Sheaf.H.{u + 1} (etaleConstSheaf Y Λ) q :=
  ((Abelian.Ext.mk₀.{u + 1}
        ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} g).app
          (AddCommGrpCat.of (ULift.{u + 1, 0} Λ))).hom).postcomp _ (add_zero q)).comp
    (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} g
      (etaleConstSheaf X Λ) q)

lemma etaleConstantPullbackAddHom_apply {X Y : Scheme.{u}} (g : Y ⟶ X) (Λ : Type) [CommRing Λ]
    (q : ℕ) (x : Sheaf.H.{u + 1} (etaleConstSheaf X Λ) q) :
    etaleConstantPullbackAddHom g Λ q x =
      Sheaf.H.map.{u + 1} ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} g).hom.app
        (AddCommGrpCat.of (ULift.{u + 1, 0} Λ))) q
        (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} g
          (etaleConstSheaf X Λ) q x) := rfl

/-- Degree-`1` `Λ`-linear pullback map `etaleH1 X Λ →ₗ[Λ] etaleH1 Y Λ` along `g : Y ⟶ X`. -/
def etaleConstantPullback {X Y : Scheme.{u}} (g : Y ⟶ X) (Λ : Type) [CommRing Λ] :
    etaleH1 X Λ →ₗ[Λ] etaleH1 Y Λ where
  toAddHom := (etaleConstantPullbackAddHom g Λ 1).toAddHom
  map_smul' r x := by
    let A := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
    let x' : Sheaf.H.{u + 1} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) 1 := x
    let τ := (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} g).hom.app A
    let φ := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).map (etaleSMulHom.{u} Λ r)
    let ψ := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).map (etaleSMulHom.{u} Λ r)
    exact (congrArg (Sheaf.H.map.{u + 1} τ 1) (etaleCohomologyRestrictionMap_map g φ 1 x')).trans
      (sheafH_map_double_eq_double
        ((Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} g).map φ) τ τ ψ
        ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} g).hom.naturality
          (etaleSMulHom.{u} Λ r)) 1 _)

/-- Functoriality of `etaleConstantPullbackAddHom` under composition of morphisms. -/
theorem etaleConstantPullbackAddHom_comp {X Y Z : Scheme.{u}} (a : Y ⟶ X) (b : Z ⟶ Y)
    (ba : Z ⟶ X) (hba : ba = b ≫ a) (Λ : Type) [CommRing Λ] (q : ℕ)
    (x : Sheaf.H.{u + 1} (etaleConstSheaf X Λ) q) :
    etaleConstantPullbackAddHom b Λ q (etaleConstantPullbackAddHom a Λ q x) =
      etaleConstantPullbackAddHom ba Λ q x := by
  let A := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
  let C_X := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A
  let x' : Sheaf.H.{u + 1} C_X q := x
  let τ_a := (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} a).hom.app A
  let τ_b := (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} b).hom.app A
  let τ_ba := (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} ba).hom.app A
  exact (congrArg (Sheaf.H.map.{u + 1} τ_b q)
      (etaleCohomologyRestrictionMap_map b τ_a q
        (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} a C_X q x'))).trans <|
    (sheafH_map_double_eq_double
      ((Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} b).map τ_a) τ_b
      ((Stacks.EtaleCohomology.etaleAbelianInverseImageCompIso'.{u, 0} b a ba hba).inv.app C_X) τ_ba
      (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso_comp.{u, 0} a b ba hba A) q _).trans <|
    congrArg (Sheaf.H.map.{u + 1} τ_ba q)
      (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap_comp.{u, 0, u + 1} a b ba hba C_X q x')

/-- Functoriality of `etaleConstantPullback` under composition of morphisms. -/
theorem etaleConstantPullback_comp {X Y Z : Scheme.{u}} (a : Y ⟶ X) (b : Z ⟶ Y)
    (ba : Z ⟶ X) (hba : ba = b ≫ a) (Λ : Type) [CommRing Λ] (x : etaleH1 X Λ) :
    etaleConstantPullback b Λ (etaleConstantPullback a Λ x) = etaleConstantPullback ba Λ x :=
  etaleConstantPullbackAddHom_comp a b ba hba Λ 1 x

/-- Pullback along the identity morphism is the identity on constant-sheaf étale cohomology. -/
theorem etaleConstantPullbackAddHom_id {X : Scheme.{u}} (Λ : Type) [CommRing Λ] (q : ℕ)
    (x : Sheaf.H.{u + 1} (etaleConstSheaf X Λ) q) :
    etaleConstantPullbackAddHom (𝟙 X) Λ q x = x := by
  let e_id : 𝟭 X.Etale ≅ Stacks.EtaleCohomology.smallEtaleBaseChange (𝟙 X) :=
    NatIso.ofComponents
      (fun V => MorphismProperty.Over.isoMk
        { hom := Limits.pullback.lift (𝟙 V.left) V.hom
            ((Category.id_comp V.hom).trans (Category.comp_id V.hom).symm)
          inv := Limits.pullback.fst V.hom (𝟙 X)
          hom_inv_id := Limits.pullback.lift_fst _ _ _
          inv_hom_id := by
            apply Limits.pullback.hom_ext
            · exact (Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
                  ((Category.comp_id _).trans (Category.id_comp _).symm))
            · exact (Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
                  ((Limits.pullback.condition (f := V.hom) (g := 𝟙 X)).trans
                    ((Category.comp_id _).trans (Category.id_comp _).symm))) }
        (Limits.pullback.lift_snd _ _ _))
      (fun {U V} f => MorphismProperty.Over.Hom.ext (by
        let wU : 𝟙 U.left ≫ U.hom = U.hom ≫ 𝟙 X :=
          (Category.id_comp U.hom).trans (Category.comp_id U.hom).symm
        let wV : 𝟙 V.left ≫ V.hom = V.hom ≫ 𝟙 X :=
          (Category.id_comp V.hom).trans (Category.comp_id V.hom).symm
        have hfst : ((Stacks.EtaleCohomology.smallEtaleBaseChange (𝟙 X)).map f).left ≫
            Limits.pullback.fst V.hom (𝟙 X) = Limits.pullback.fst U.hom (𝟙 X) ≫ f.left :=
          Limits.pullback.lift_fst _ _ _
        have hsnd : ((Stacks.EtaleCohomology.smallEtaleBaseChange (𝟙 X)).map f).left ≫
            Limits.pullback.snd V.hom (𝟙 X) = Limits.pullback.snd U.hom (𝟙 X) :=
          Limits.pullback.lift_snd _ _ _
        apply Limits.pullback.hom_ext
        · have hL : (f.left ≫ Limits.pullback.lift (𝟙 V.left) V.hom wV) ≫
              Limits.pullback.fst V.hom (𝟙 X) = f.left :=
            (Category.assoc _ _ _).trans
              ((congrArg (f.left ≫ ·) (Limits.pullback.lift_fst (𝟙 V.left) V.hom wV)).trans
                (Category.comp_id f.left))
          have hR : (Limits.pullback.lift (𝟙 U.left) U.hom wU ≫
              ((Stacks.EtaleCohomology.smallEtaleBaseChange (𝟙 X)).map f).left) ≫
              Limits.pullback.fst V.hom (𝟙 X) = f.left :=
            (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) hfst).trans
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ f.left) (Limits.pullback.lift_fst (𝟙 U.left) U.hom wU)).trans
                    (Category.id_comp f.left))))
          exact hL.trans hR.symm
        · have hL : (f.left ≫ Limits.pullback.lift (𝟙 V.left) V.hom wV) ≫
              Limits.pullback.snd V.hom (𝟙 X) = U.hom :=
            (Category.assoc _ _ _).trans
              ((congrArg (f.left ≫ ·) (Limits.pullback.lift_snd (𝟙 V.left) V.hom wV)).trans
                (MorphismProperty.Over.w f))
          have hR : (Limits.pullback.lift (𝟙 U.left) U.hom wU ≫
              ((Stacks.EtaleCohomology.smallEtaleBaseChange (𝟙 X)).map f).left) ≫
              Limits.pullback.snd V.hom (𝟙 X) = U.hom :=
            (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) hsnd).trans (Limits.pullback.lift_snd (𝟙 U.left) U.hom wU))
          exact hL.trans hR.symm))
  let θ : Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} (𝟙 X) ≅
      𝟭 (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    Stacks.EtaleCohomology.etaleSheafInverseImageComparison X (𝟙 X) e_id AddCommGrpCat.{u + 1}
  let A_Z := AddCommGrpCat.of (ULift.{u + 1, 0} ℤ)
  let A_Λ := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
  let C_Z := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A_Z
  let C_Λ := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A_Λ
  have hθ_hom : ∀ A : AddCommGrpCat.{u + 1},
      θ.hom.app ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) =
        (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} (𝟙 X)).hom.app A :=
    fun A => Stacks.EtaleCohomology.etaleSheafInverseImageComparison_app_constantSheaf.{u, 0}
      (𝟙 X) e_id A
  have hθ_inv : ∀ A : AddCommGrpCat.{u + 1},
      θ.inv.app ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) =
        (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} (𝟙 X)).inv.app A :=
    fun A => by
      have h1 : θ.app ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) =
          (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} (𝟙 X)).app A :=
        Iso.ext (hθ_hom A)
      exact congrArg Iso.inv h1
  have _ : EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    CategoryTheory.IsGrothendieckAbelian.enoughInjectives
  have _ : PreservesFiniteLimits (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} (𝟙 X)) :=
    Stacks.EtaleCohomology.etaleAbelianInverseImage_preservesFiniteLimits.{u, 0} (𝟙 X)
  have _ : (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} (𝟙 X)).IsLeftAdjoint :=
    Stacks.EtaleCohomology.etaleAbelianInverseImage_isLeftAdjoint.{u, 0} (𝟙 X)
  have _ : (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} (𝟙 X)).Additive :=
    Stacks.EtaleCohomology.etaleAbelianInverseImage_additive.{u, 0} (𝟙 X)
  let x' : Abelian.Ext.{u + 1} C_Z C_Λ q := x
  have hnat := Stacks.ExtFunctorial.mk₀_comp_mapExactFunctor θ.hom C_Z q x'
  change ((Abelian.Ext.mk₀.{u + 1}
        ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} (𝟙 X)).inv.app
          A_Z)).comp
      (x'.mapExactFunctor (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} (𝟙 X)))
        (zero_add q)).comp
      (Abelian.Ext.mk₀.{u + 1}
        ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} (𝟙 X)).hom.app A_Λ))
      (add_zero q) = x'
  calc ((Abelian.Ext.mk₀.{u + 1}
          ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} (𝟙 X)).inv.app
            A_Z)).comp
        (x'.mapExactFunctor (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} (𝟙 X)))
          (zero_add q)).comp
        (Abelian.Ext.mk₀.{u + 1}
          ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} (𝟙 X)).hom.app A_Λ))
        (add_zero q)
      = ((Abelian.Ext.mk₀.{u + 1} (θ.inv.app C_Z)).comp
          (x'.mapExactFunctor (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} (𝟙 X)))
            (zero_add q)).comp
          (Abelian.Ext.mk₀.{u + 1} (θ.hom.app C_Λ)) (add_zero q) :=
        (congrArg (fun f => ((Abelian.Ext.mk₀.{u + 1} f).comp _ (zero_add q)).comp _ (add_zero q))
          (hθ_inv A_Z).symm).trans
          (congrArg (fun f =>
            ((Abelian.Ext.mk₀.{u + 1} (θ.inv.app C_Z)).comp
              (x'.mapExactFunctor (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} (𝟙 X)))
                (zero_add q)).comp (Abelian.Ext.mk₀.{u + 1} f) (add_zero q))
            (hθ_hom A_Λ).symm)
    _ = (Abelian.Ext.mk₀.{u + 1} (θ.inv.app C_Z)).comp
          ((x'.mapExactFunctor (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} (𝟙 X))).comp
            (Abelian.Ext.mk₀.{u + 1} (θ.hom.app C_Λ)) (add_zero q)) (zero_add q) :=
        Abelian.Ext.comp_assoc_of_third_deg_zero _ _ _ _
    _ = (Abelian.Ext.mk₀.{u + 1} (θ.inv.app C_Z)).comp
          ((Abelian.Ext.mk₀.{u + 1} (θ.hom.app C_Z)).comp
            (x'.mapExactFunctor (𝟭 _)) (zero_add q)) (zero_add q) :=
        congrArg ((Abelian.Ext.mk₀.{u + 1} (θ.inv.app C_Z)).comp · (zero_add q)) hnat.symm
    _ = (Abelian.Ext.mk₀.{u + 1} (θ.inv.app C_Z ≫ θ.hom.app C_Z)).comp
          (x'.mapExactFunctor (𝟭 _)) (zero_add q) :=
        Abelian.Ext.mk₀_comp_mk₀_assoc _ _ _
    _ = x' :=
        (congrArg (fun f => (Abelian.Ext.mk₀.{u + 1} f).comp _ (zero_add q))
          (Iso.inv_hom_id_app θ C_Z)).trans <|
          (Abelian.Ext.mk₀_id_comp _).trans (Stacks.ExtFunctorial.mapExactFunctor_id C_Z q x')

/-- Natural isomorphism `smallEtaleBaseChange h.hom ≅ etaleMap h.inv` for an automorphism
`h : X ≅ X`. -/
def etaleBaseChangeIsoMapInv {X : Scheme.{u}} (h : X ≅ X) :
    Stacks.EtaleCohomology.smallEtaleBaseChange h.hom ≅ etaleMap h.inv :=
  NatIso.ofComponents
    (fun V => MorphismProperty.Over.isoMk
      { hom := Limits.pullback.fst V.hom h.hom
        inv := Limits.pullback.lift (𝟙 V.left) (V.hom ≫ h.inv)
          ((Category.id_comp V.hom).trans
            ((Category.comp_id V.hom).symm.trans
              ((congrArg (V.hom ≫ ·) h.inv_hom_id.symm).trans
                (Category.assoc V.hom h.inv h.hom).symm)))
        hom_inv_id := by
          apply Limits.pullback.hom_ext
          · exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
                ((Category.comp_id _).trans (Category.id_comp _).symm))
          · exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ h.inv) (Limits.pullback.condition (f := V.hom) (g := h.hom))).trans
                    ((Category.assoc _ _ _).trans
                      ((congrArg (_ ≫ ·) h.hom_inv_id).trans
                        ((Category.comp_id _).trans (Category.id_comp _).symm))))))
        inv_hom_id := Limits.pullback.lift_fst _ _ _ }
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ h.inv) (Limits.pullback.condition (f := V.hom) (g := h.hom))).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) h.hom_inv_id).trans (Category.comp_id _))))))
    (fun f => MorphismProperty.Over.Hom.ext (by
      change ((Stacks.EtaleCohomology.smallEtaleBaseChange h.hom).map f).left ≫
          Limits.pullback.fst _ h.hom = Limits.pullback.fst _ h.hom ≫ f.left
      exact Limits.pullback.lift_fst _ _ _))

/-- Natural isomorphism `etaleAbelianDirectImage h.hom ≅ (etaleSheafEquiv h).inverse`. -/
def etaleDirectImageIsoEquiv {X : Scheme.{u}} (h : X ≅ X) :
    Stacks.EtaleCohomology.etaleAbelianDirectImage.{u, 0} h.hom ≅ (etaleSheafEquiv h).inverse :=
  Functor.sheafPushforwardContinuousIso (etaleBaseChangeIsoMapInv h) AddCommGrpCat.{u + 1}
    X.smallEtaleTopology X.smallEtaleTopology

/-- Natural isomorphism `etaleAbelianInverseImage h.hom ≅ (etaleSheafEquiv h).functor`. -/
def etaleInverseImageIsoEquiv {X : Scheme.{u}} (h : X ≅ X) :
    Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} h.hom ≅ (etaleSheafEquiv h).functor :=
  Adjunction.leftAdjointUniq
    (Stacks.EtaleCohomology.etaleAbelianInverseImageDirectImageAdj.{u, 0} h.hom)
    ((etaleSheafEquiv h).toAdjunction.ofNatIsoRight (etaleDirectImageIsoEquiv h).symm)

set_option backward.isDefEq.respectTransparency false in
/-- `etaleConstSheafPullbackHom h A` followed by `etaleConstSheafPullbackInv h A` is the
identity. -/
lemma etaleConstSheafPullbackHom_comp_inv {X : Scheme.{u}} (h : X ≅ X)
    (A : AddCommGrpCat.{u + 1}) :
    etaleConstSheafPullbackHom h A ≫ etaleConstSheafPullbackInv h A =
      𝟙 ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) := by
  let C_A := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A
  let Ψ := (etaleSheafEquiv h).inverse
  let hT := isTerminal_etaleTerminal X
  let adjC := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} hT
  have hmap_comp : ∀ {U V W : X.Etale} (f : V ⟶ U) (g : W ⟶ V),
      C_A.obj.map f.op ≫ C_A.obj.map g.op = C_A.obj.map (g ≫ f).op :=
    fun f g => (C_A.obj.map_comp f.op g.op).symm.trans (congrArg C_A.obj.map op_comp.symm)
  apply (adjC.homEquiv A C_A).injective
  have h1 : adjC.unit.app A ≫ (etaleConstSheafPullbackHom h A).hom.app (op (etaleTerminal X)) =
      adjC.unit.app A ≫ C_A.obj.map
        (hT.from ((etaleMap h.hom).obj (etaleTerminal X))).op :=
    (Adjunction.homEquiv_unit adjC A _ _).symm.trans ((adjC.homEquiv A _).right_inv _)
  have h2 : adjC.unit.app A ≫
        (etaleConstSheafPullbackHom h.symm A).hom.app (op (etaleTerminal X)) =
      adjC.unit.app A ≫ C_A.obj.map
        (hT.from ((etaleMap h.inv).obj (etaleTerminal X))).op :=
    (Adjunction.homEquiv_unit adjC A _ _).symm.trans ((adjC.homEquiv A _).right_inv _)
  have hcounit_u : ((etaleSheafEquiv h).counitIso.hom.app C_A).hom.app
        (op (etaleTerminal X)) =
      C_A.obj.map ((etaleMapInvCompIso h.symm).inv.app (etaleTerminal X)).op := by
    simp [etaleSheafEquiv]
    exact Category.id_comp _
  have hnat := (etaleConstSheafPullbackHom h.symm A).hom.naturality
    (hT.from ((etaleMap h.hom).obj (etaleTerminal X))).op
  have hcomp3 : C_A.obj.map (hT.from ((etaleMap h.inv).obj (etaleTerminal X))).op ≫
        C_A.obj.map ((etaleMap h.inv).map (hT.from ((etaleMap h.hom).obj (etaleTerminal X)))).op ≫
        C_A.obj.map ((etaleMapInvCompIso h.symm).inv.app (etaleTerminal X)).op =
      𝟙 (C_A.obj.obj (op (etaleTerminal X))) := by
    have hid : (etaleMapInvCompIso h.symm).inv.app (etaleTerminal X) ≫
        (etaleMap h.inv).map (hT.from ((etaleMap h.hom).obj (etaleTerminal X))) ≫
        hT.from ((etaleMap h.inv).obj (etaleTerminal X)) = 𝟙 (etaleTerminal X) :=
      hT.hom_ext _ _
    refine (congrArg (C_A.obj.map _ ≫ ·) (hmap_comp _ _)).trans ?_
    refine (hmap_comp _ _).trans ?_
    exact (congrArg C_A.obj.map ((congrArg Quiver.Hom.op
      ((Category.assoc _ _ _).trans hid)).trans op_id)).trans (C_A.obj.map_id _)
  refine (Adjunction.homEquiv_unit adjC A C_A _).trans (Eq.trans ?_
    (Adjunction.homEquiv_unit adjC A C_A (𝟙 C_A)).symm)
  change adjC.unit.app A ≫ (etaleConstSheafPullbackHom h A).hom.app (op (etaleTerminal X)) ≫
    (etaleConstSheafPullbackHom h.symm A).hom.app (op ((etaleMap h.hom).obj (etaleTerminal X))) ≫
    ((etaleSheafEquiv h).counitIso.hom.app C_A).hom.app (op (etaleTerminal X)) =
    adjC.unit.app A ≫ 𝟙 _
  calc adjC.unit.app A ≫ (etaleConstSheafPullbackHom h A).hom.app (op (etaleTerminal X)) ≫
        (etaleConstSheafPullbackHom h.symm A).hom.app
          (op ((etaleMap h.hom).obj (etaleTerminal X))) ≫
        ((etaleSheafEquiv h).counitIso.hom.app C_A).hom.app (op (etaleTerminal X))
      = (adjC.unit.app A ≫ C_A.obj.map
          (hT.from ((etaleMap h.hom).obj (etaleTerminal X))).op) ≫
        (etaleConstSheafPullbackHom h.symm A).hom.app
          (op ((etaleMap h.hom).obj (etaleTerminal X))) ≫
        ((etaleSheafEquiv h).counitIso.hom.app C_A).hom.app (op (etaleTerminal X)) :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)
    _ = adjC.unit.app A ≫ (C_A.obj.map
          (hT.from ((etaleMap h.hom).obj (etaleTerminal X))).op ≫
        (etaleConstSheafPullbackHom h.symm A).hom.app
          (op ((etaleMap h.hom).obj (etaleTerminal X)))) ≫
        ((etaleSheafEquiv h).counitIso.hom.app C_A).hom.app (op (etaleTerminal X)) :=
          (Category.assoc _ _ _).trans (congrArg (adjC.unit.app A ≫ ·) (Category.assoc _ _ _).symm)
    _ = (adjC.unit.app A ≫ (etaleConstSheafPullbackHom h.symm A).hom.app (op (etaleTerminal X))) ≫
        (Ψ.obj C_A).obj.map (hT.from ((etaleMap h.hom).obj (etaleTerminal X))).op ≫
        ((etaleSheafEquiv h).counitIso.hom.app C_A).hom.app (op (etaleTerminal X)) :=
          (congrArg (adjC.unit.app A ≫ ·)
            ((congrArg (· ≫ _) hnat).trans (Category.assoc _ _ _))).trans
            (Category.assoc _ _ _).symm
    _ = adjC.unit.app A ≫ C_A.obj.map
          (hT.from ((etaleMap h.inv).obj (etaleTerminal X))).op ≫
        C_A.obj.map
          ((etaleMap h.inv).map (hT.from ((etaleMap h.hom).obj (etaleTerminal X)))).op ≫
        C_A.obj.map ((etaleMapInvCompIso h.symm).inv.app (etaleTerminal X)).op :=
          (congrArg (· ≫ _) h2).trans
            ((Category.assoc _ _ _).trans
              (congrArg (adjC.unit.app A ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hcounit_u))))
    _ = adjC.unit.app A ≫ 𝟙 _ :=
          congrArg (adjC.unit.app A ≫ ·) hcomp3

/-- Evaluation of `(etaleAbelianInverseImageConstantIso h.hom).inv` on the unit over the
base-changed terminal object of `X.Etale`. -/
lemma etaleAbelianInverseImageConstantIso_inv_app_unit {X : Scheme.{u}} (h : X ≅ X)
    (A : AddCommGrpCat.{u + 1}) :
    let hT' := (Stacks.EtaleCohomology.etaleSiteTerminalIsTerminal X).isTerminalObj
      (Stacks.EtaleCohomology.smallEtaleBaseChange h.hom)
    let adjC' := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} hT'
    let adj1 := Stacks.EtaleCohomology.etaleAbelianInverseImageDirectImageAdj.{u, 0} h.hom
    adjC'.unit.app A ≫
        ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} h.hom).inv.app
          A).hom.app (op ((Stacks.EtaleCohomology.smallEtaleBaseChange h.hom).obj
            (Stacks.EtaleCohomology.etaleSiteTerminal X))) =
      (constantSheafAdj _ _ (Stacks.EtaleCohomology.etaleSiteTerminalIsTerminal X)).unit.app A ≫
        (adj1.unit.app ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A)).hom.app
          (op (Stacks.EtaleCohomology.etaleSiteTerminal X)) := by
  intro hT' adjC' adj1
  have hconst := homEquiv_leftAdjointUniq_inv_app
    ((constantSheafAdj _ _ (Stacks.EtaleCohomology.etaleSiteTerminalIsTerminal X)).comp adj1)
    adjC' A
  exact (Adjunction.homEquiv_unit adjC' A _ _).symm.trans
    (hconst.trans (Adjunction.comp_unit_app _ adj1 A))

set_option backward.isDefEq.respectTransparency false in
/-- Explicit formula for the unit of the transported equivalence adjunction at the terminal object
of `X.Etale`. -/
lemma etaleAdjEquiv_unit_app_siteTerminal {X : Scheme.{u}} (h : X ≅ X)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    let adj2 := (etaleSheafEquiv h).toAdjunction.ofNatIsoRight (etaleDirectImageIsoEquiv h).symm
    (adj2.unit.app F).hom.app (op (Stacks.EtaleCohomology.etaleSiteTerminal X)) =
      F.obj.map
        ((etaleMapInvCompIso h).hom.app (Stacks.EtaleCohomology.etaleSiteTerminal X)).op ≫
      F.obj.map
        ((etaleMap h.hom).map
          ((etaleBaseChangeIsoMapInv h).hom.app (Stacks.EtaleCohomology.etaleSiteTerminal X))).op := by
  intro adj2
  simp [adj2, etaleDirectImageIsoEquiv, etaleSheafEquiv]
  exact congrArg (_ ≫ ·) (Category.id_comp _)

/-- Evaluation of `(etaleAbelianInverseImageConstantIso h.hom).inv ≫ etaleInverseImageIsoEquiv.hom`
at the base-changed terminal object. -/
lemma etaleAbelianInverseImageConstantIso_inv_comp_equiv_app_terminal {X : Scheme.{u}} (h : X ≅ X)
    (A : AddCommGrpCat.{u + 1}) :
    let C_A := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A
    let hT' := (Stacks.EtaleCohomology.etaleSiteTerminalIsTerminal X).isTerminalObj
      (Stacks.EtaleCohomology.smallEtaleBaseChange h.hom)
    let adjC' := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} hT'
    let adj2 := (etaleSheafEquiv h).toAdjunction.ofNatIsoRight (etaleDirectImageIsoEquiv h).symm
    adjC'.unit.app A ≫
        ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} h.hom).inv.app A ≫
          (etaleInverseImageIsoEquiv h).hom.app C_A).hom.app
            (op ((Stacks.EtaleCohomology.smallEtaleBaseChange h.hom).obj
              (Stacks.EtaleCohomology.etaleSiteTerminal X))) =
      (constantSheafAdj _ _ (Stacks.EtaleCohomology.etaleSiteTerminalIsTerminal X)).unit.app A ≫
        (adj2.unit.app C_A).hom.app (op (Stacks.EtaleCohomology.etaleSiteTerminal X)) := by
  intro C_A hT' adjC' adj2
  let adj1 := Stacks.EtaleCohomology.etaleAbelianInverseImageDirectImageAdj.{u, 0} h.hom
  have hconst_app := etaleAbelianInverseImageConstantIso_inv_app_unit h A
  have hsec : adj1.unit.app C_A ≫
      (Stacks.EtaleCohomology.etaleAbelianDirectImage.{u, 0} h.hom).map
        ((etaleInverseImageIsoEquiv h).hom.app C_A) = adj2.unit.app C_A :=
    Adjunction.unit_leftAdjointUniq_hom_app adj1 adj2 C_A
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ ((etaleInverseImageIsoEquiv h).hom.app C_A).hom.app
      (op ((Stacks.EtaleCohomology.smallEtaleBaseChange h.hom).obj
        (Stacks.EtaleCohomology.etaleSiteTerminal X)))) hconst_app).trans <|
      (Category.assoc _ _ _).trans <|
        congrArg ((constantSheafAdj _ _
          (Stacks.EtaleCohomology.etaleSiteTerminalIsTerminal X)).unit.app A ≫ ·)
          (congrArg (fun t => t.hom.app (op (Stacks.EtaleCohomology.etaleSiteTerminal X))) hsec)

/-- Compatibility of `etaleAbelianInverseImageConstantIso h.hom` with `etaleInverseImageIsoEquiv h`
and `etaleConstSheafPullbackHom h`. -/
lemma etaleAbelianInverseImageConstantIso_inv_comp_equiv {X : Scheme.{u}} (h : X ≅ X)
    (A : AddCommGrpCat.{u + 1}) :
    (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} h.hom).inv.app A ≫
      (etaleInverseImageIsoEquiv h).hom.app
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) =
      etaleConstSheafPullbackHom h A := by
  let Φ := (etaleSheafEquiv h).functor
  let C_A := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A
  let adj2 := (etaleSheafEquiv h).toAdjunction.ofNatIsoRight (etaleDirectImageIsoEquiv h).symm
  let hT := isTerminal_etaleTerminal X
  let adjC := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} hT
  have hmap_comp : ∀ {U V W : X.Etale} (f : V ⟶ U) (g : W ⟶ V),
      C_A.obj.map f.op ≫ C_A.obj.map g.op = C_A.obj.map (g ≫ f).op :=
    fun f g => (C_A.obj.map_comp f.op g.op).symm.trans (congrArg C_A.obj.map op_comp.symm)
  apply (adjC.homEquiv A (Φ.obj C_A)).injective
  have h1 := (adjC.homEquiv A (Φ.obj C_A)).right_inv
    (adjC.unit.app A ≫ C_A.obj.map (hT.from ((etaleMap h.hom).obj (etaleTerminal X))).op)
  have hT' := (Stacks.EtaleCohomology.etaleSiteTerminalIsTerminal X).isTerminalObj
    (Stacks.EtaleCohomology.smallEtaleBaseChange h.hom)
  let adjC' := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} hT'
  let u0 : etaleTerminal X ⟶ (Stacks.EtaleCohomology.smallEtaleBaseChange h.hom).obj
      (Stacks.EtaleCohomology.etaleSiteTerminal X) := hT'.from (etaleTerminal X)
  have hunit_rel : adjC'.unit.app A ≫ C_A.obj.map u0.op = adjC.unit.app A :=
    (congrArg (· ≫ C_A.obj.map u0.op)
      (Stacks.ConstantSheaf.constantSheafAdj_unit_app_eq X.smallEtaleTopology
        AddCommGrpCat.{u + 1} hT' A)).trans
      ((Stacks.ConstantSheaf.constantSheafSection_restrict X.smallEtaleTopology
          AddCommGrpCat.{u + 1} A u0).trans
        (Stacks.ConstantSheaf.constantSheafAdj_unit_app_eq X.smallEtaleTopology
          AddCommGrpCat.{u + 1} hT A).symm)
  have hnat_lhs := ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0}
      h.hom).inv.app A ≫ (etaleInverseImageIsoEquiv h).hom.app C_A).hom.naturality u0.op
  have hunit_t : (constantSheafAdj _ _
      (Stacks.EtaleCohomology.etaleSiteTerminalIsTerminal X)).unit.app A =
    adjC.unit.app A ≫ C_A.obj.map
      (hT.from (Stacks.EtaleCohomology.etaleSiteTerminal X)).op :=
    (Stacks.ConstantSheaf.constantSheafAdj_unit_app_eq X.smallEtaleTopology
      AddCommGrpCat.{u + 1} (Stacks.EtaleCohomology.etaleSiteTerminalIsTerminal X) A).trans
      ((Stacks.ConstantSheaf.constantSheafSection_restrict X.smallEtaleTopology
          AddCommGrpCat.{u + 1} A
          (hT.from (Stacks.EtaleCohomology.etaleSiteTerminal X))).symm.trans
        (congrArg (· ≫ _)
          (Stacks.ConstantSheaf.constantSheafAdj_unit_app_eq X.smallEtaleTopology
            AddCommGrpCat.{u + 1} hT A).symm))
  have hcomp4 : (C_A.obj.map (hT.from (Stacks.EtaleCohomology.etaleSiteTerminal X)).op ≫
      (C_A.obj.map ((etaleMapInvCompIso h).hom.app
        (Stacks.EtaleCohomology.etaleSiteTerminal X)).op ≫
      C_A.obj.map ((etaleMap h.hom).map
        ((etaleBaseChangeIsoMapInv h).hom.app
          (Stacks.EtaleCohomology.etaleSiteTerminal X))).op)) ≫
      C_A.obj.map ((etaleMap h.hom).map u0).op =
    C_A.obj.map (hT.from ((etaleMap h.hom).obj (etaleTerminal X))).op := by
    refine (congrArg (fun t => (C_A.obj.map _ ≫ t) ≫ _) (hmap_comp _ _)).trans ?_
    refine (congrArg (· ≫ _) (hmap_comp _ _)).trans ?_
    exact (hmap_comp _ _).trans
      (congrArg (fun m : (etaleMap h.hom).obj (etaleTerminal X) ⟶ etaleTerminal X =>
        C_A.obj.map m.op) (hT.hom_ext _ _))
  have hnat_u : adjC.unit.app A ≫
      ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} h.hom).inv.app A ≫
        (etaleInverseImageIsoEquiv h).hom.app C_A).hom.app (op (etaleTerminal X)) =
      adjC.unit.app A ≫ C_A.obj.map
        (hT.from ((etaleMap h.hom).obj (etaleTerminal X))).op := by
    let f_inv := (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} h.hom).inv.app A ≫
      (etaleInverseImageIsoEquiv h).hom.app C_A
    have hs1 : adjC.unit.app A ≫ f_inv.hom.app (op (etaleTerminal X)) =
        (adjC'.unit.app A ≫ C_A.obj.map u0.op) ≫ f_inv.hom.app (op (etaleTerminal X)) :=
      congrArg (· ≫ _) hunit_rel.symm
    have hs2 : (adjC'.unit.app A ≫ C_A.obj.map u0.op) ≫ f_inv.hom.app (op (etaleTerminal X)) =
        (adjC'.unit.app A ≫ f_inv.hom.app
          (op ((Stacks.EtaleCohomology.smallEtaleBaseChange h.hom).obj
            (Stacks.EtaleCohomology.etaleSiteTerminal X)))) ≫ (Φ.obj C_A).obj.map u0.op :=
      (Category.assoc _ _ _).trans
        ((congrArg (adjC'.unit.app A ≫ ·) hnat_lhs).trans (Category.assoc _ _ _).symm)
    have hs3 : (adjC'.unit.app A ≫ f_inv.hom.app
          (op ((Stacks.EtaleCohomology.smallEtaleBaseChange h.hom).obj
            (Stacks.EtaleCohomology.etaleSiteTerminal X)))) ≫ (Φ.obj C_A).obj.map u0.op =
        ((constantSheafAdj _ _ (Stacks.EtaleCohomology.etaleSiteTerminalIsTerminal X)).unit.app A ≫
          (adj2.unit.app C_A).hom.app (op (Stacks.EtaleCohomology.etaleSiteTerminal X))) ≫
          (Φ.obj C_A).obj.map u0.op :=
      congrArg (· ≫ (Φ.obj C_A).obj.map u0.op)
        (etaleAbelianInverseImageConstantIso_inv_comp_equiv_app_terminal h A)
    have hs4 : ((constantSheafAdj _ _
          (Stacks.EtaleCohomology.etaleSiteTerminalIsTerminal X)).unit.app A ≫
          (adj2.unit.app C_A).hom.app (op (Stacks.EtaleCohomology.etaleSiteTerminal X))) ≫
          (Φ.obj C_A).obj.map u0.op =
        ((adjC.unit.app A ≫ C_A.obj.map (hT.from (Stacks.EtaleCohomology.etaleSiteTerminal X)).op) ≫
          C_A.obj.map
            ((etaleMapInvCompIso h).hom.app (Stacks.EtaleCohomology.etaleSiteTerminal X)).op ≫
          C_A.obj.map
            ((etaleMap h.hom).map
              ((etaleBaseChangeIsoMapInv h).hom.app
                (Stacks.EtaleCohomology.etaleSiteTerminal X))).op) ≫
          C_A.obj.map ((etaleMap h.hom).map u0).op :=
      (congrArg (fun t =>
          (t ≫ (adj2.unit.app C_A).hom.app (op (Stacks.EtaleCohomology.etaleSiteTerminal X))) ≫
            (Φ.obj C_A).obj.map u0.op) hunit_t).trans
        (congrArg (fun t =>
          ((adjC.unit.app A ≫
            C_A.obj.map (hT.from (Stacks.EtaleCohomology.etaleSiteTerminal X)).op) ≫ t) ≫
            (Φ.obj C_A).obj.map u0.op) (etaleAdjEquiv_unit_app_siteTerminal h C_A))
    have hs5 : ((adjC.unit.app A ≫
          C_A.obj.map (hT.from (Stacks.EtaleCohomology.etaleSiteTerminal X)).op) ≫
          C_A.obj.map
            ((etaleMapInvCompIso h).hom.app (Stacks.EtaleCohomology.etaleSiteTerminal X)).op ≫
          C_A.obj.map
            ((etaleMap h.hom).map
              ((etaleBaseChangeIsoMapInv h).hom.app
                (Stacks.EtaleCohomology.etaleSiteTerminal X))).op) ≫
          C_A.obj.map ((etaleMap h.hom).map u0).op =
        adjC.unit.app A ≫ C_A.obj.map
          (hT.from ((etaleMap h.hom).obj (etaleTerminal X))).op :=
      (congrArg (· ≫ _) (Category.assoc _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (adjC.unit.app A ≫ ·) hcomp4))
    exact hs1.trans (hs2.trans (hs3.trans (hs4.trans hs5)))
  exact (Adjunction.homEquiv_unit adjC A (Φ.obj C_A) _).trans (hnat_u.trans h1.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Pullback along an automorphism `h : X ≅ X` agrees with `etaleH1AutOfIso X Λ h`. -/
theorem etaleConstantPullback_iso_eq_etaleH1AutOfIso {X : Scheme.{u}} (Λ : Type) [CommRing Λ]
    (h : X ≅ X) (x : etaleH1 X Λ) :
    etaleConstantPullback h.hom Λ x = etaleH1AutOfIso X Λ h x := by
  let Φ := (etaleSheafEquiv h).functor
  let ρ := etaleInverseImageIsoEquiv h
  have htri2 : ∀ A : AddCommGrpCat.{u + 1},
      ρ.inv.app ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) ≫
        (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} h.hom).hom.app A =
      etaleConstSheafPullbackInv h A := fun A => by
    let C_A := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A
    let isoA := (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} h.hom).app A
    calc ρ.inv.app C_A ≫ isoA.hom
        = ρ.inv.app C_A ≫ isoA.hom ≫
            (etaleConstSheafPullbackHom h A ≫ etaleConstSheafPullbackInv h A) :=
          congrArg (ρ.inv.app C_A ≫ ·)
            ((Category.comp_id isoA.hom).symm.trans
              (congrArg (isoA.hom ≫ ·) (etaleConstSheafPullbackHom_comp_inv h A).symm))
      _ = ρ.inv.app C_A ≫
            (isoA.hom ≫ isoA.inv ≫ ρ.hom.app C_A) ≫ etaleConstSheafPullbackInv h A :=
          congrArg (ρ.inv.app C_A ≫ ·)
            ((congrArg (isoA.hom ≫ ·)
              (congrArg (· ≫ etaleConstSheafPullbackInv h A)
                (etaleAbelianInverseImageConstantIso_inv_comp_equiv h A).symm)).trans
              (Category.assoc _ _ _).symm)
      _ = etaleConstSheafPullbackInv h A :=
          (congrArg (ρ.inv.app C_A ≫ ·)
            (congrArg (· ≫ etaleConstSheafPullbackInv h A)
              ((Category.assoc isoA.hom isoA.inv (ρ.hom.app C_A)).symm.trans
                ((congrArg (· ≫ ρ.hom.app C_A) isoA.hom_inv_id).trans (Category.id_comp _))))).trans
            (Iso.inv_hom_id_app_assoc ρ C_A _)
  let A_Z := AddCommGrpCat.of (ULift.{u + 1, 0} ℤ)
  let A_Λ := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
  let C_Z := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A_Z
  let C_Λ := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A_Λ
  have _ : EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    CategoryTheory.IsGrothendieckAbelian.enoughInjectives
  let x' : Abelian.Ext.{u + 1} C_Z C_Λ 1 := x
  have hnat_ext := Stacks.ExtFunctorial.mk₀_comp_mapExactFunctor ρ.hom C_Z 1 x'
  change ((Abelian.Ext.mk₀.{u + 1}
        ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} h.hom).inv.app A_Z)).comp
      (x'.mapExactFunctor (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} h.hom))
        (zero_add 1)).comp
      (Abelian.Ext.mk₀.{u + 1}
        ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} h.hom).hom.app A_Λ))
      (add_zero 1) =
    ((Abelian.Ext.mk₀.{u + 1} (etaleConstSheafPullbackHom h A_Z)).comp
      (x'.mapExactFunctor Φ) (zero_add 1)).comp
      (Abelian.Ext.mk₀.{u + 1} (etaleConstSheafPullbackInv h A_Λ)) (add_zero 1)
  symm
  calc ((Abelian.Ext.mk₀.{u + 1} (etaleConstSheafPullbackHom h A_Z)).comp
          (x'.mapExactFunctor Φ) (zero_add 1)).comp
          (Abelian.Ext.mk₀.{u + 1} (etaleConstSheafPullbackInv h A_Λ)) (add_zero 1)
      = ((Abelian.Ext.mk₀.{u + 1}
            ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} h.hom).inv.app A_Z)).comp
          ((Abelian.Ext.mk₀.{u + 1} (ρ.hom.app C_Z)).comp
            (x'.mapExactFunctor Φ) (zero_add 1)) (zero_add 1)).comp
          (Abelian.Ext.mk₀.{u + 1} (etaleConstSheafPullbackInv h A_Λ)) (add_zero 1) := by
          rw [← etaleAbelianInverseImageConstantIso_inv_comp_equiv h A_Z,
            ← Abelian.Ext.mk₀_comp_mk₀_assoc]
    _ = (Abelian.Ext.mk₀.{u + 1}
            ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} h.hom).inv.app A_Z)).comp
          (((x'.mapExactFunctor (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} h.hom)).comp
            (Abelian.Ext.mk₀.{u + 1} (ρ.hom.app C_Λ)) (add_zero 1)).comp
            (Abelian.Ext.mk₀.{u + 1} (ρ.inv.app C_Λ ≫
              (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} h.hom).hom.app A_Λ))
              (add_zero 1)) (zero_add 1) := by
          rw [hnat_ext, ← htri2 A_Λ, Abelian.Ext.comp_assoc_of_third_deg_zero]
    _ = (Abelian.Ext.mk₀.{u + 1}
            ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} h.hom).inv.app A_Z)).comp
          ((x'.mapExactFunctor (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} h.hom)).comp
            (Abelian.Ext.mk₀.{u + 1}
              ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} h.hom).hom.app A_Λ))
              (add_zero 1)) (zero_add 1) := by
          rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
            Iso.hom_inv_id_app_assoc]
    _ = ((Abelian.Ext.mk₀.{u + 1}
            ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} h.hom).inv.app A_Z)).comp
          (x'.mapExactFunctor (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} h.hom))
            (zero_add 1)).comp
          (Abelian.Ext.mk₀.{u + 1}
            ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} h.hom).hom.app A_Λ))
            (add_zero 1) :=
          (Abelian.Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm

end ConstantPullback

/-! ## Section 2: Bridge between `Ext^q_Λ(Λ_X, Λ_X)` and `H^q_ét(X, Λ)` -/

section ConstantExtBridge

/-- Additive equivalence `Ext^q_Λ(Λ_X, Λ_X) ≃+ H^q_ét(X, Λ)` obtained by forgetting the `Λ`-module
structure and transporting along `constantSheafForget₂Iso`. -/
def etaleModuleExtAddEquiv (X : Scheme.{u}) (Λ : Type) [CommRing Λ] (q : ℕ) :
    Abelian.Ext.{u + 1}
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology)
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology) q ≃+
      Sheaf.H.{u + 1} (etaleConstSheaf X Λ) q :=
  let iso : (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian X Λ).obj
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology) ≅
      etaleConstSheaf X Λ :=
    (Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ X.smallEtaleTopology).app
      (ModuleCat.of Λ (ULift.{u + 1, 0} Λ))
  (Stacks.EtaleCohomology.extForgetSheafHAddEquiv Λ X _ q).trans
    { toFun := Sheaf.H.map.{u + 1} iso.hom q
      invFun := Sheaf.H.map.{u + 1} iso.inv q
      left_inv := fun z => by rw [← Sheaf.H.map_comp_apply, iso.hom_inv_id, Sheaf.H.map_id_apply]
      right_inv := fun z => by rw [← Sheaf.H.map_comp_apply, iso.inv_hom_id, Sheaf.H.map_id_apply]
      map_add' := fun a b => map_add _ a b }

/-- Transposition formula for `(constantSheafForget₂Iso Λ Z).inv` composed with the underlying
abelian map of a morphism out of the constant module sheaf. -/
lemma constantSheafForget₂Iso_inv_comp_map {Z : Scheme.{u}} {T : Z.Etale} (hT : IsTerminal T)
    (Λ : Type) [CommRing Λ]
    {P : Stacks.EtaleCohomology.EtaleModules.{u, 0} Λ Z}
    (a : Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ Z.smallEtaleTopology ⟶ P) :
    let N := ModuleCat.of Λ (ULift.{u + 1, 0} Λ)
    (Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ Z.smallEtaleTopology).inv.app N ≫
      (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Z Λ).map a =
    ((Stacks.EtaleCohomology.etaleAbelianConstantAdj Z hT).homEquiv
      ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj N)
      ((Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Z Λ).obj P)).symm
      ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map
        ((Stacks.EtaleCohomology.etaleModuleConstantAdj Λ Z hT).homEquiv N P a)) := by
  intro N
  have _ : Z.smallEtaleTopology.PreservesSheafification
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) :=
    Stacks.ModuleSheaf.preservesSheafification_forget₂.{u + 1} Λ Z.smallEtaleTopology
  set ā := (Stacks.EtaleCohomology.etaleModuleConstantAdj Λ Z hT).homEquiv N P a
  have ha : (constantSheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ)).map ā ≫
      (Stacks.EtaleCohomology.etaleModuleConstantAdj Λ Z hT).counit.app P = a :=
    (Adjunction.homEquiv_counit
      (Stacks.EtaleCohomology.etaleModuleConstantAdj Λ Z hT) N P ā).symm.trans
      (Equiv.symm_apply_apply _ a)
  have hw := constantSheafAdj_counit_w Z.smallEtaleTopology
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) P hT
  have hn := (constantCommuteCompose Z.smallEtaleTopology
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).inv.naturality ā
  have key := ((constantCommuteCompose Z.smallEtaleTopology
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).app
    (P.obj.obj (op T))).inv_comp_eq.2 hw.symm
  refine (congrArg ((constantCommuteCompose Z.smallEtaleTopology
        (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).inv.app N ≫ ·)
      ((congrArg (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Z Λ).map ha.symm).trans
        ((Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Z Λ).map_comp _ _))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) key)))).trans ?_
  exact (Adjunction.homEquiv_counit
    (Stacks.EtaleCohomology.etaleAbelianConstantAdj Z hT) _ _ _).symm

/-- Compatibility of `constantSheafForget₂Iso` with inverse-image constant-sheaf comparisons. -/
lemma constantSheafForget₂Iso_inverseImage_comm {X Y : Scheme.{u}} (g : Y ⟶ X)
    (Λ : Type) [CommRing Λ] :
    let N := ModuleCat.of Λ (ULift.{u + 1, 0} Λ)
    let M := Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology
    ((Stacks.EtaleCohomology.etaleModuleUnderlyingAbelianInverseImageIso Λ g).hom.app M) ≫
      (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y Λ).map
        ((Stacks.EtaleCohomology.etaleModuleInverseImageConstantIso.{u, 0} Λ g).hom.app N) ≫
      (Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ Y.smallEtaleTopology).hom.app N =
    (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} g).map
      ((Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ X.smallEtaleTopology).hom.app N) ≫
      (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} g).hom.app
        ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj N) := by
  intro N M
  have hinv :
      (Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ Y.smallEtaleTopology).inv.app N ≫
        (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y Λ).map
          ((Stacks.EtaleCohomology.etaleModuleInverseImageConstantIso.{u, 0} Λ g).inv.app N) =
      (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} g).inv.app
          ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj N) ≫
        (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} g).map
          ((Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ X.smallEtaleTopology).inv.app N) ≫
        (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelianInverseImageIso Λ g).hom.app M := by
    let hTX := Stacks.EtaleCohomology.etaleSiteTerminalIsTerminal X
    let hTY := hTX.isTerminalObj (Stacks.EtaleCohomology.smallEtaleBaseChange g)
    have _ : X.smallEtaleTopology.PreservesSheafification
        (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) :=
      Stacks.ModuleSheaf.preservesSheafification_forget₂.{u + 1} Λ X.smallEtaleTopology
    have _ : Y.smallEtaleTopology.PreservesSheafification
        (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) :=
      Stacks.ModuleSheaf.preservesSheafification_forget₂.{u + 1} Λ Y.smallEtaleTopology
    apply ((Stacks.EtaleCohomology.etaleAbelianConstantAdj Y hTY).homEquiv
      ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj N) _).injective
    have hL := constantSheafForget₂Iso_inv_comp_map hTY Λ
      ((Stacks.EtaleCohomology.etaleModuleInverseImageConstantIso.{u, 0} Λ g).inv.app N)
    have hAmod : (Stacks.EtaleCohomology.etaleModuleConstantAdj Λ Y hTY).homEquiv N _
        ((Stacks.EtaleCohomology.etaleModuleInverseImageConstantIso.{u, 0} Λ g).inv.app N) =
        ((Stacks.EtaleCohomology.etaleModuleConstantAdj Λ X hTX).comp
          (Stacks.EtaleCohomology.etaleModuleInverseImageAdj.{u, 0} Λ g)).unit.app N :=
      homEquiv_leftAdjointUniq_inv_app
        ((Stacks.EtaleCohomology.etaleModuleConstantAdj Λ X hTX).comp
          (Stacks.EtaleCohomology.etaleModuleInverseImageAdj.{u, 0} Λ g))
        (Stacks.EtaleCohomology.etaleModuleConstantAdj Λ Y hTY) N
    have hAab : (Stacks.EtaleCohomology.etaleAbelianConstantAdj Y hTY).homEquiv
        ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj N) _
        ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} g).inv.app
          ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj N)) =
        ((Stacks.EtaleCohomology.etaleAbelianConstantAdj X hTX).comp
          (Stacks.EtaleCohomology.etaleAbelianInverseImageDirectImageAdj.{u, 0} g)).unit.app
          ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj N) :=
      homEquiv_leftAdjointUniq_inv_app
        ((Stacks.EtaleCohomology.etaleAbelianConstantAdj X hTX).comp
          (Stacks.EtaleCohomology.etaleAbelianInverseImageDirectImageAdj.{u, 0} g))
        (Stacks.EtaleCohomology.etaleAbelianConstantAdj Y hTY)
        ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj N)
    rw [Adjunction.comp_unit_app] at hAmod hAab
    have key : (Stacks.EtaleCohomology.etaleAbelianConstantAdj X hTX).unit.app
          ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj N) ≫
        ((sheafSections X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (op (Stacks.EtaleCohomology.etaleSiteTerminal X))).map
          ((Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ X.smallEtaleTopology).inv.app N ≫
            (Stacks.EtaleCohomology.etaleAbelianInverseImageDirectImageAdj.{u, 0} g).unit.app
              ((Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian X Λ).obj M) ≫
            ((Stacks.EtaleCohomology.smallEtaleBaseChange g).sheafPushforwardContinuous
              AddCommGrpCat.{u + 1} X.smallEtaleTopology Y.smallEtaleTopology).map
              ((Stacks.EtaleCohomology.etaleModuleUnderlyingAbelianInverseImageIso Λ g).hom.app M)) =
        (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map
          ((Stacks.EtaleCohomology.etaleModuleConstantAdj Λ X hTX).unit.app N ≫
            ((sheafSections X.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj
              (op (Stacks.EtaleCohomology.etaleSiteTerminal X))).map
              ((Stacks.EtaleCohomology.etaleModuleInverseImageAdj.{u, 0} Λ g).unit.app M)) :=
      (congrArg (fun t =>
          (Stacks.EtaleCohomology.etaleAbelianConstantAdj X hTX).unit.app _ ≫
            ((sheafSections X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
              (op (Stacks.EtaleCohomology.etaleSiteTerminal X))).map
              ((Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ X.smallEtaleTopology).inv.app N ≫ t))
          (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelianInverseImageIso_unit' Λ g M).symm).trans <|
        (Adjunction.homEquiv_unit (Stacks.EtaleCohomology.etaleAbelianConstantAdj X hTX) _ _ _).symm.trans <|
          (congrArg ((Stacks.EtaleCohomology.etaleAbelianConstantAdj X hTX).homEquiv _ _)
            (constantSheafForget₂Iso_inv_comp_map hTX Λ
              ((Stacks.EtaleCohomology.etaleModuleInverseImageAdj.{u, 0} Λ g).unit.app M))).trans <|
            (Equiv.apply_symm_apply _ _).trans <|
              congrArg (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map
                (Adjunction.homEquiv_unit (Stacks.EtaleCohomology.etaleModuleConstantAdj Λ X hTX) _ _ _)
    have nat := (Stacks.EtaleCohomology.etaleAbelianInverseImageDirectImageAdj.{u, 0} g).unit.naturality
      ((Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ X.smallEtaleTopology).inv.app N)
    refine (congrArg _ hL).trans ((Equiv.apply_symm_apply _ _).trans ?_)
    refine (congrArg (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map hAmod).trans ?_
    refine key.symm.trans ?_
    refine Eq.trans ?_ (Adjunction.homEquiv_naturality_right
      (Stacks.EtaleCohomology.etaleAbelianConstantAdj Y hTY)
      ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} g).inv.app
        ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj N))
      ((Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} g).map
        ((Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ X.smallEtaleTopology).inv.app N) ≫
        (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelianInverseImageIso Λ g).hom.app M)).symm
    refine Eq.trans ?_ (congrArg (fun t => t ≫ _) hAab.symm)
    refine (congrArg (fun t =>
      (Stacks.EtaleCohomology.etaleAbelianConstantAdj X hTX).unit.app
          ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj N) ≫
        ((sheafSections X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (op (Stacks.EtaleCohomology.etaleSiteTerminal X))).map t)
      ((reassoc_of% nat)
        (((Stacks.EtaleCohomology.smallEtaleBaseChange g).sheafPushforwardContinuous
            AddCommGrpCat.{u + 1} X.smallEtaleTopology Y.smallEtaleTopology).map
          ((Stacks.EtaleCohomology.etaleModuleUnderlyingAbelianInverseImageIso Λ g).hom.app M)))).trans ?_
    simp only [Functor.map_comp]
    rfl
  have h1 : (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} g).map
        ((Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ X.smallEtaleTopology).inv.app N) ≫
      (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelianInverseImageIso Λ g).hom.app M =
      (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} g).hom.app
          ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj N) ≫
        (Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ Y.smallEtaleTopology).inv.app N ≫
        (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y Λ).map
          ((Stacks.EtaleCohomology.etaleModuleInverseImageConstantIso.{u, 0} Λ g).inv.app N) := by
    rw [hinv, Iso.hom_inv_id_app_assoc]
  have hcancelX : (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} g).map
        ((Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ X.smallEtaleTopology).hom.app N) ≫
      (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} g).map
        ((Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ X.smallEtaleTopology).inv.app N) =
      𝟙 _ :=
    ((Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} g).map_comp _ _).symm.trans
      ((congrArg (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} g).map
        (Iso.hom_inv_id_app _ N)).trans
        ((Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} g).map_id _))
  have hcancelY : (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y Λ).map
        ((Stacks.EtaleCohomology.etaleModuleInverseImageConstantIso.{u, 0} Λ g).inv.app N) ≫
      (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y Λ).map
        ((Stacks.EtaleCohomology.etaleModuleInverseImageConstantIso.{u, 0} Λ g).hom.app N) =
      𝟙 _ :=
    ((Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y Λ).map_comp _ _).symm.trans
      ((congrArg (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y Λ).map
        (Iso.inv_hom_id_app _ N)).trans
        ((Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y Λ).map_id _))
  have hp1 : (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y Λ).map
        ((Stacks.EtaleCohomology.etaleModuleInverseImageConstantIso.{u, 0} Λ g).inv.app N) ≫
      (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y Λ).map
        ((Stacks.EtaleCohomology.etaleModuleInverseImageConstantIso.{u, 0} Λ g).hom.app N) ≫
      (Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ Y.smallEtaleTopology).hom.app N =
      (Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ Y.smallEtaleTopology).hom.app N :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hcancelY).trans (Category.id_comp _))
  have hp2 : ((Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ Y.smallEtaleTopology).inv.app N ≫
        (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y Λ).map
          ((Stacks.EtaleCohomology.etaleModuleInverseImageConstantIso.{u, 0} Λ g).inv.app N)) ≫
      (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y Λ).map
        ((Stacks.EtaleCohomology.etaleModuleInverseImageConstantIso.{u, 0} Λ g).hom.app N) ≫
      (Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ Y.smallEtaleTopology).hom.app N =
      𝟙 _ :=
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hp1).trans (Iso.inv_hom_id_app _ N))
  calc ((Stacks.EtaleCohomology.etaleModuleUnderlyingAbelianInverseImageIso Λ g).hom.app M) ≫
        (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y Λ).map
          ((Stacks.EtaleCohomology.etaleModuleInverseImageConstantIso.{u, 0} Λ g).hom.app N) ≫
        (Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ Y.smallEtaleTopology).hom.app N
      = (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} g).map
          ((Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ X.smallEtaleTopology).hom.app N) ≫
        ((Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} g).map
          ((Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ X.smallEtaleTopology).inv.app N) ≫
          (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelianInverseImageIso Λ g).hom.app M) ≫
        (Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y Λ).map
          ((Stacks.EtaleCohomology.etaleModuleInverseImageConstantIso.{u, 0} Λ g).hom.app N) ≫
        (Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ Y.smallEtaleTopology).hom.app N :=
          (Category.id_comp _).symm.trans
            ((congrArg (· ≫ _) hcancelX.symm).trans
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)))
    _ = (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} g).map
          ((Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ X.smallEtaleTopology).hom.app N) ≫
        (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} g).hom.app
          ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj N) :=
          congrArg (_ ≫ ·)
            ((congrArg (· ≫ _) h1).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) hp2).trans (Category.comp_id _))))

/-- **`etaleModuleExtAddEquiv` intertwines `constantExtRestriction` with
`etaleConstantPullbackAddHom`.** -/
theorem etaleModuleExtAddEquiv_constantExtRestriction {X Y : Scheme.{u}} (g : Y ⟶ X)
    (Λ : Type) [CommRing Λ] (q : ℕ)
    (a : Abelian.Ext.{u + 1}
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology)
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology) q) :
    etaleModuleExtAddEquiv Y Λ q (Stacks.EtaleCohomology.constantExtRestriction Λ g q a) =
      etaleConstantPullbackAddHom g Λ q (etaleModuleExtAddEquiv X Λ q a) := by
  let N := ModuleCat.of Λ (ULift.{u + 1, 0} Λ)
  let A := (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj N
  let M := Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology
  let isoX := (Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ X.smallEtaleTopology).hom.app N
  let isoY := (Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ Y.smallEtaleTopology).hom.app N
  let z := Stacks.EtaleCohomology.extForgetSheafH Λ X M q a
  have h1 : Stacks.EtaleCohomology.extForgetSheafH Λ Y _ q
        (Stacks.EtaleCohomology.constantExtRestriction Λ g q a) =
      Sheaf.H.map.{u + 1}
        ((Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y Λ).map
          ((Stacks.EtaleCohomology.etaleModuleInverseImageConstantIso.{u, 0} Λ g).hom.app N)) q
        (Sheaf.H.map.{u + 1}
          ((Stacks.EtaleCohomology.etaleModuleUnderlyingAbelianInverseImageIso Λ g).hom.app M) q
          (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} g
            ((Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian X Λ).obj M) q z)) := by
    rw [Stacks.EtaleCohomology.constantExtRestriction_eq,
      Stacks.EtaleCohomology.extForgetSheafH_comp_mk₀,
      Stacks.EtaleCohomology.extForgetSheafH_etaleModuleExtRestriction]
    rfl
  exact (congrArg (Sheaf.H.map.{u + 1} isoY q) h1).trans <|
    (sheafH_map_triple_eq_double
      ((Stacks.EtaleCohomology.etaleModuleUnderlyingAbelianInverseImageIso Λ g).hom.app M)
      ((Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian Y Λ).map
        ((Stacks.EtaleCohomology.etaleModuleInverseImageConstantIso.{u, 0} Λ g).hom.app N))
      isoY
      ((Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} g).map isoX)
      ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} g).hom.app A)
      (constantSheafForget₂Iso_inverseImage_comm g Λ) q
      (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} g
        ((Stacks.EtaleCohomology.etaleModuleUnderlyingAbelian X Λ).obj M) q z)).trans <|
    congrArg (Sheaf.H.map.{u + 1}
        ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} g).hom.app A) q)
      (etaleCohomologyRestrictionMap_map g isoX q z).symm

/-- Functoriality of `constantExtRestriction` under composition of morphisms of schemes. -/
theorem constantExtRestriction_comp_morphism {X Y Z : Scheme.{u}} (a : Y ⟶ X) (b : Z ⟶ Y)
    (ba : Z ⟶ X) (hba : ba = b ≫ a) (Λ : Type) [CommRing Λ] (q : ℕ)
    (x : Abelian.Ext.{u + 1}
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology)
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology) q) :
    Stacks.EtaleCohomology.constantExtRestriction Λ b q
        (Stacks.EtaleCohomology.constantExtRestriction Λ a q x) =
      Stacks.EtaleCohomology.constantExtRestriction Λ ba q x := by
  apply (etaleModuleExtAddEquiv Z Λ q).injective
  rw [etaleModuleExtAddEquiv_constantExtRestriction, etaleModuleExtAddEquiv_constantExtRestriction,
    etaleModuleExtAddEquiv_constantExtRestriction,
    etaleConstantPullbackAddHom_comp a b ba hba Λ q]

end ConstantExtBridge

end SimplyBranched.Conductors.DDMM
