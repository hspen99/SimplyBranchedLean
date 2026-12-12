/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.Definitions
public import SimplyBranched.Deformation.FormalTrunc
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.AffineOpenHom
public import StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.RelativeSpec
public import StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Reduction
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.LocalAtTarget
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
public import StacksFrontier.AlgebraicGeometry.RelativeSpec.PullbackSquare

/-!
# Relative `Spec` algebra equivalence, base-change recovery, and finite locally free rank

This module establishes the relative-spectrum infrastructure needed to algebraise a compatible
formal system of finite locally free curve covers over `Spec k[[t]]`:

1. `pushforwardAlgebraIso`: for any scheme `S` and quasi-coherent `𝒪_S`-algebra `A`,
   `pushforwardAlgebra (relativeSpecToBase A) ≅ A`.
2. `isFiniteLocallyFreeOfRank_relativeSpecToBase`: if `A.underlyingModule` is finite locally
   free of rank `r`, then `relativeSpecToBase A` is `IsFiniteLocallyFreeOfRank r`.
3. `homToRelativeSpec` and `isoPullback_relativeSpecToBase_of_isPushout`: universal property
   into `relativeSpec A` and recovery of base changes `C ≅ pullback (relativeSpecToBase A) g`
   from local pushout squares on affine charts.
4. `CompatibleFormalSystem.ofFirstOrderLiftSeq`: builds a `CompatibleFormalSystem` from a
   sequence of `LiftOfDeformation` witnesses.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace SimplyBranched.Deformation

open Stacks.AffineAlgebraEquivalence
open Stacks.RelativeSpec

section PushforwardAlgebraIso

variable {S : Scheme.{u}} (A : AlgebraSheaf S) [A.IsQuasicoherent]

/-- The chart `Spec (A.sections U.1) ⟶ relativeSpec A` over an affine open `U` of `S`. -/
def relativeSpecChart (U : S.affineOpens) :
    Spec (AlgebraSheaf.sections A U.1) ⟶ relativeSpec A :=
  colimit.ι (relativeSpecGluingData A).functor U

instance isOpenImmersion_relativeSpecChart (U : S.affineOpens) :
    IsOpenImmersion (relativeSpecChart A U) :=
  MorphismProperty.of_isPullback
    ((relativeSpecGluingData A).isPullback_natTrans_ι_toBase U)
    (inferInstanceAs (IsOpenImmersion U.1.ι))

/-- The open range of `relativeSpecChart A U` is `(relativeSpecToBase A) ⁻¹ᵁ U.1`. -/
theorem relativeSpecChart_opensRange (U : S.affineOpens) :
    (relativeSpecChart A U).opensRange = relativeSpecToBase A ⁻¹ᵁ U.1 := by
  have h := (relativeSpecGluingData A).toBase_preimage_eq_opensRange_ι U
  change relativeSpecToBase A ⁻¹ᵁ (U.1.ι).opensRange = (relativeSpecChart A U).opensRange at h
  rw [Scheme.Opens.opensRange_ι] at h
  exact h.symm

/-- Each chart lies entirely in `(relativeSpecToBase A) ⁻¹ᵁ U.1`. -/
theorem relativeSpecChart_preimage (U : S.affineOpens) :
    relativeSpecChart A U ⁻¹ᵁ (relativeSpecToBase A ⁻¹ᵁ U.1) = ⊤ := by
  rw [← relativeSpecChart_opensRange A U, Scheme.Hom.preimage_opensRange]

/-- Each chart followed by `relativeSpecToBase A` factors through `Spec (A.hom) ≫ U.2.fromSpec`. -/
theorem relativeSpecChart_comp_toBase (U : S.affineOpens) :
    relativeSpecChart A U ≫ relativeSpecToBase A =
      Spec.map (A.hom.hom.app (.op U.1)) ≫ U.2.fromSpec := by
  have hi : relativeSpecChart A U ≫ relativeSpecToBase A =
      (Spec.map (A.hom.hom.app (.op U.1)) ≫ U.2.isoSpec.inv) ≫ U.1.ι :=
    (relativeSpecGluingData A).ι_toBase U
  exact hi.trans ((Category.assoc _ _ _).trans
    (congrArg (Spec.map (A.hom.hom.app (.op U.1)) ≫ ·) U.2.isoSpec_inv_ι))

/-- Canonical ring isomorphism `Γ(relativeSpec A, (relativeSpecToBase A)⁻¹ U) ≅ A.sections U`
over an affine open `U` of `S`. -/
def relativeSpecSectionsIso (U : S.affineOpens) :
    Γ(relativeSpec A, relativeSpecToBase A ⁻¹ᵁ U.1) ≅ AlgebraSheaf.sections A U.1 :=
  let _ : IsIso ((relativeSpecChart A U).app (relativeSpecToBase A ⁻¹ᵁ U.1)) :=
    (relativeSpecChart A U).isIso_app _ (relativeSpecChart_opensRange A U).ge
  let _ : IsIso (homOfLE (relativeSpecChart_preimage A U).ge) :=
    ⟨⟨homOfLE (relativeSpecChart_preimage A U).le, rfl, rfl⟩⟩
  let _ : IsIso ((relativeSpecChart A U).appLE (relativeSpecToBase A ⁻¹ᵁ U.1) ⊤
      (relativeSpecChart_preimage A U).ge) := IsIso.comp_isIso
  asIso ((relativeSpecChart A U).appLE (relativeSpecToBase A ⁻¹ᵁ U.1) ⊤
    (relativeSpecChart_preimage A U).ge) ≪≫ Scheme.ΓSpecIso (AlgebraSheaf.sections A U.1)

theorem relativeSpecSectionsIso_hom (U : S.affineOpens) :
    (relativeSpecSectionsIso A U).hom =
      (relativeSpecChart A U).appLE (relativeSpecToBase A ⁻¹ᵁ U.1) ⊤
          (relativeSpecChart_preimage A U).ge ≫
        (Scheme.ΓSpecIso (AlgebraSheaf.sections A U.1)).hom := rfl

/-- Naturality of `relativeSpecSectionsIso` with respect to inclusions `U ≤ V` of affine opens. -/
theorem relativeSpecSectionsIso_naturality {U V : S.affineOpens} (h : (U : S.Opens) ≤ V.1) :
    (relativeSpec A).presheaf.map (homOfLE ((relativeSpecToBase A).preimage_mono h)).op ≫
        (relativeSpecSectionsIso A U).hom =
      (relativeSpecSectionsIso A V).hom ≫ A.right.obj.map (homOfLE h).op := by
  have hw : Spec.map (A.right.obj.map (homOfLE h).op) ≫ relativeSpecChart A V =
      relativeSpecChart A U :=
    colimit.w (relativeSpecGluingData A).functor (homOfLE h)
  have hpreV : (⊤ : (Spec (AlgebraSheaf.sections A U.1)).Opens) ≤
      relativeSpecChart A U ⁻¹ᵁ (relativeSpecToBase A ⁻¹ᵁ V.1) :=
    (relativeSpecChart_preimage A U).ge.trans
      ((relativeSpecChart A U).preimage_mono ((relativeSpecToBase A).preimage_mono h))
  have hpreW : (⊤ : (Spec (AlgebraSheaf.sections A U.1)).Opens) ≤
      (Spec.map (A.right.obj.map (homOfLE h).op) ≫ relativeSpecChart A V) ⁻¹ᵁ
        (relativeSpecToBase A ⁻¹ᵁ V.1) :=
    hw ▸ hpreV
  have h1 : (relativeSpec A).presheaf.map (homOfLE ((relativeSpecToBase A).preimage_mono h)).op ≫
      (relativeSpecChart A U).appLE (relativeSpecToBase A ⁻¹ᵁ U.1) ⊤
        (relativeSpecChart_preimage A U).ge =
      (relativeSpecChart A U).appLE (relativeSpecToBase A ⁻¹ᵁ V.1) ⊤ hpreV :=
    Scheme.Hom.map_appLE _ (relativeSpecChart_preimage A U).ge
      (homOfLE ((relativeSpecToBase A).preimage_mono h)).op
  have h2 : (relativeSpecChart A U).appLE (relativeSpecToBase A ⁻¹ᵁ V.1) ⊤ hpreV =
      (relativeSpecChart A V).appLE (relativeSpecToBase A ⁻¹ᵁ V.1) ⊤
          (relativeSpecChart_preimage A V).ge ≫
        (Spec.map (A.right.obj.map (homOfLE h).op)).appTop := by
    rw [appLE_congr_hom hw.symm hpreV hpreW]
    rw [← appLE_top_top (Spec.map (A.right.obj.map (homOfLE h).op)) le_top]
    exact (Scheme.Hom.appLE_comp_appLE (Spec.map (A.right.obj.map (homOfLE h).op))
      (relativeSpecChart A V) (relativeSpecToBase A ⁻¹ᵁ V.1) ⊤ ⊤
      (relativeSpecChart_preimage A V).ge le_top).symm
  rw [relativeSpecSectionsIso_hom, relativeSpecSectionsIso_hom, ← Category.assoc, h1, h2,
    Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc]

/-- Compatibility of `relativeSpecSectionsIso` with the `𝒪_S`-algebra structure map. -/
theorem relativeSpecSectionsIso_w (U : S.affineOpens) :
    (relativeSpecToBase A).app U.1 ≫ (relativeSpecSectionsIso A U).hom =
      A.hom.hom.app (.op U.1) := by
  have h1 : (⊤ : (Spec (AlgebraSheaf.sections A U.1)).Opens) ≤
      (relativeSpecChart A U ≫ relativeSpecToBase A) ⁻¹ᵁ U.1 :=
    Eq.mpr (congrArg (⊤ ≤ ·) (Scheme.Hom.comp_preimage (relativeSpecChart A U)
      (relativeSpecToBase A) U.1)) (relativeSpecChart_preimage A U).ge
  have h2eq : (Spec.map (A.hom.hom.app (.op U.1)) ≫ U.2.fromSpec) ⁻¹ᵁ U.1 = ⊤ :=
    (Scheme.Hom.comp_preimage _ _ _).trans
      ((congrArg (Spec.map (A.hom.hom.app (.op U.1)) ⁻¹ᵁ ·)
        U.2.fromSpec_preimage_self).trans (Scheme.Hom.preimage_top _))
  have h2 : (⊤ : (Spec (AlgebraSheaf.sections A U.1)).Opens) ≤
      (Spec.map (A.hom.hom.app (.op U.1)) ≫ U.2.fromSpec) ⁻¹ᵁ U.1 :=
    h2eq.ge
  have hcomp : (relativeSpecToBase A).app U.1 ≫
      (relativeSpecChart A U).appLE (relativeSpecToBase A ⁻¹ᵁ U.1) ⊤
        (relativeSpecChart_preimage A U).ge =
      (relativeSpecChart A U ≫ relativeSpecToBase A).appLE U.1 ⊤ h1 :=
    (congrArg (· ≫ _) (Scheme.Hom.app_eq_appLE (relativeSpecToBase A))).trans
      (Scheme.Hom.appLE_comp_appLE (relativeSpecChart A U) (relativeSpecToBase A)
        U.1 (relativeSpecToBase A ⁻¹ᵁ U.1) ⊤ le_rfl (relativeSpecChart_preimage A U).ge)
  have hspec : (Spec.map (A.hom.hom.app (.op U.1)) ≫ U.2.fromSpec).appLE U.1 ⊤ h2 =
      U.2.fromSpec.appLE U.1 ⊤ U.2.fromSpec_preimage_self.ge ≫
        (Spec.map (A.hom.hom.app (.op U.1))).appTop :=
    (Scheme.Hom.appLE_comp_appLE (Spec.map (A.hom.hom.app (.op U.1))) U.2.fromSpec
      U.1 ⊤ ⊤ U.2.fromSpec_preimage_self.ge le_top).symm.trans
      (congrArg (_ ≫ ·) (appLE_top_top (Spec.map (A.hom.hom.app (.op U.1))) le_top))
  have hfrom : U.2.fromSpec.appLE U.1 ⊤ U.2.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso Γ(S, U.1)).inv :=
    (congrArg (· ≫ _) U.2.fromSpec_app_self).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·)
          ((Functor.map_comp _ _ _).symm.trans
            ((congrArg (Spec Γ(S, U.1)).presheaf.map
              (Subsingleton.elim ((eqToHom U.2.fromSpec_preimage_self).op ≫
                (homOfLE U.2.fromSpec_preimage_self.ge).op)
                (𝟙 (op (⊤ : (Spec Γ(S, U.1)).Opens))))).trans
              ((Spec Γ(S, U.1)).presheaf.map_id _)))).trans
          (Category.comp_id _)))
  have hleft : (relativeSpecToBase A).app U.1 ≫ (relativeSpecSectionsIso A U).hom =
      (U.2.fromSpec.appLE U.1 ⊤ U.2.fromSpec_preimage_self.ge ≫
        (Spec.map (A.hom.hom.app (.op U.1))).appTop) ≫
        (Scheme.ΓSpecIso (AlgebraSheaf.sections A U.1)).hom :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (Scheme.ΓSpecIso (AlgebraSheaf.sections A U.1)).hom)
        (hcomp.trans ((appLE_congr_hom (relativeSpecChart_comp_toBase A U) h1 h2).trans hspec)))
  exact hleft.trans
    ((congrArg (fun k => (k ≫ (Spec.map (A.hom.hom.app (.op U.1))).appTop) ≫
        (Scheme.ΓSpecIso (AlgebraSheaf.sections A U.1)).hom) hfrom).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Scheme.ΓSpecIso_naturality (A.hom.hom.app (.op U.1)))).trans
          (Iso.inv_hom_id_assoc _ _))))

lemma isBasis_affineOpens_range (X : Scheme.{u}) :
    Opens.IsBasis (Set.range fun V : X.affineOpens ↦ (V : X.Opens)) := by
  simpa using X.isBasis_affineOpens

/-- Natural transformation on the basis of affine opens defining `pushforwardAlgebraIso`. -/
def pushforwardAlgebraIsoNat :
    (inducedFunctor (Subtype.val : S.affineOpens → S.Opens)).op ⋙
        (pushforwardAlgebra (relativeSpecToBase A)).right.obj ⟶
      (inducedFunctor (Subtype.val : S.affineOpens → S.Opens)).op ⋙ A.right.obj where
  app U := (relativeSpecSectionsIso A U.unop).hom
  naturality {_U _V} f :=
    relativeSpecSectionsIso_naturality A (leOfHom ((inducedFunctor _).map f.unop))

/-- The canonical isomorphism `pushforwardAlgebra (relativeSpecToBase A) ≅ A` of sheaves of
`𝒪_S`-algebras. -/
def pushforwardAlgebraIso : pushforwardAlgebra (relativeSpecToBase A) ≅ A := by
  have hbasis : Opens.IsBasis (Set.range (Subtype.val : S.affineOpens → S.Opens)) :=
    isBasis_affineOpens_range S
  let φ_presheaf : (pushforwardAlgebra (relativeSpecToBase A)).right.obj ⟶ A.right.obj :=
    TopCat.Sheaf.restrictHomEquivHom _ A.right hbasis (pushforwardAlgebraIsoNat A)
  let φ : (pushforwardAlgebra (relativeSpecToBase A)).right ⟶ A.right := ⟨φ_presheaf⟩
  have hφ_app : ∀ U : S.affineOpens, φ.hom.app (.op U.1) = (relativeSpecSectionsIso A U).hom :=
    fun U => TopCat.Sheaf.extend_hom_app _ A.right hbasis (pushforwardAlgebraIsoNat A) U
  have hφ_iso : IsIso φ :=
    TopCat.Sheaf.isIso_iff_isIso_basis hbasis fun U => by
      rw [hφ_app U]
      exact (relativeSpecSectionsIso A U).isIso_hom
  let _ : IsIso φ := hφ_iso
  refine Under.isoMk (asIso φ) ?_
  apply Sheaf.hom_ext
  refine TopCat.Sheaf.hom_ext S.sheaf.obj A.right hbasis fun U => ?_
  change (relativeSpecToBase A).app U.1 ≫ φ.hom.app (.op U.1) = A.hom.hom.app (.op U.1)
  rw [hφ_app U]
  exact relativeSpecSectionsIso_w A U

@[simp]
theorem pushforwardAlgebraIso_hom_app (U : S.affineOpens) :
    (pushforwardAlgebraIso A).hom.right.hom.app (.op U.1) =
      (relativeSpecSectionsIso A U).hom :=
  TopCat.Sheaf.extend_hom_app _ A.right (isBasis_affineOpens_range S)
    (pushforwardAlgebraIsoNat A) U

end PushforwardAlgebraIso

section FiniteLocallyFreeOfRank

/-- An isomorphism of `𝒪_S`-algebra sheaves induces an isomorphism of their underlying
`𝒪_S`-modules. -/
def underlyingModuleIsoOfAlgebraIso {S : Scheme.{u}} {A B : AlgebraSheaf S} (ε : A ≅ B) :
    AlgebraSheaf.underlyingModule A ≅ AlgebraSheaf.underlyingModule B :=
  let eRing : AlgebraSheaf.ringSheaf A ≅ AlgebraSheaf.ringSheaf B :=
    (sheafCompose (_root_.Opens.grothendieckTopology S)
      (forget₂ CommRingCat RingCat)).mapIso ((Under.forget S.sheaf).mapIso ε)
  have hw : AlgebraSheaf.structureMap A ≫ eRing.hom = AlgebraSheaf.structureMap B := by
    dsimp only [AlgebraSheaf.structureMap, eRing]
    exact (Functor.map_comp _ _ _).symm.trans
      (congrArg (sheafCompose (_root_.Opens.grothendieckTopology S)
        (forget₂ CommRingCat RingCat)).map (Under.w ε.hom))
  have hwinv : AlgebraSheaf.structureMap B ≫ eRing.inv = AlgebraSheaf.structureMap A :=
    (congrArg (· ≫ eRing.inv) hw.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) eRing.hom_inv_id).trans (Category.comp_id _)))
  let homM : AlgebraSheaf.underlyingModule A ⟶ AlgebraSheaf.underlyingModule B :=
    { val :=
        { app := fun U => ModuleCat.ofHom
            (X := (AlgebraSheaf.underlyingModule A).val.obj U)
            (Y := (AlgebraSheaf.underlyingModule B).val.obj U)
            { toFun := (eRing.hom.hom.app U).hom
              map_add' := map_add _
              map_smul' := fun r x =>
                ((eRing.hom.hom.app U).hom.map_mul
                  ((AlgebraSheaf.structureMap A).hom.app U r) x).trans
                  (congrArg (· * (eRing.hom.hom.app U).hom x)
                    (congrArg (fun k : S.ringCatSheaf ⟶ AlgebraSheaf.ringSheaf B =>
                      (k.hom.app U).hom r) hw)) }
          naturality := fun {U V} f => ModuleCat.hom_ext (LinearMap.ext fun x =>
            congrArg (fun k : (AlgebraSheaf.ringSheaf A).obj.obj U ⟶
              (AlgebraSheaf.ringSheaf B).obj.obj V => k.hom x)
              (eRing.hom.hom.naturality f)) } }
  let invM : AlgebraSheaf.underlyingModule B ⟶ AlgebraSheaf.underlyingModule A :=
    { val :=
        { app := fun U => ModuleCat.ofHom
            (X := (AlgebraSheaf.underlyingModule B).val.obj U)
            (Y := (AlgebraSheaf.underlyingModule A).val.obj U)
            { toFun := (eRing.inv.hom.app U).hom
              map_add' := map_add _
              map_smul' := fun r x =>
                ((eRing.inv.hom.app U).hom.map_mul
                  ((AlgebraSheaf.structureMap B).hom.app U r) x).trans
                  (congrArg (· * (eRing.inv.hom.app U).hom x)
                    (congrArg (fun k : S.ringCatSheaf ⟶ AlgebraSheaf.ringSheaf A =>
                      (k.hom.app U).hom r) hwinv)) }
          naturality := fun {U V} f => ModuleCat.hom_ext (LinearMap.ext fun x =>
            congrArg (fun k : (AlgebraSheaf.ringSheaf B).obj.obj U ⟶
              (AlgebraSheaf.ringSheaf A).obj.obj V => k.hom x)
              (eRing.inv.hom.naturality f)) } }
  { hom := homM
    inv := invM
    hom_inv_id := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
      ModuleCat.hom_ext (LinearMap.ext fun x =>
        congrArg (fun k : AlgebraSheaf.ringSheaf A ⟶ AlgebraSheaf.ringSheaf A =>
          (k.hom.app U).hom x) eRing.hom_inv_id))
    inv_hom_id := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
      ModuleCat.hom_ext (LinearMap.ext fun x =>
        congrArg (fun k : AlgebraSheaf.ringSheaf B ⟶ AlgebraSheaf.ringSheaf B =>
          (k.hom.app U).hom x) eRing.inv_hom_id)) }

/-- If the underlying `𝒪_S`-module of a quasi-coherent `𝒪_S`-algebra `A` is finite locally free
of rank `r`, then `relativeSpecToBase A` is `IsFiniteLocallyFreeOfRank r`. -/
theorem isFiniteLocallyFreeOfRank_relativeSpecToBase {S : Scheme.{u}} (A : AlgebraSheaf S)
    [A.IsQuasicoherent] (r : ℕ)
    (hM : Scheme.Modules.IsFiniteLocallyFreeOfRank (AlgebraSheaf.underlyingModule A) r) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (relativeSpecToBase A) r := by
  rw [Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_pointwise]
  refine ⟨inferInstance, ?_⟩
  have e : AlgebraSheaf.underlyingModule A ≅
      Stacks.Morphisms.pushforwardStructureSheaf (relativeSpecToBase A) :=
    underlyingModuleIsoOfAlgebraIso (pushforwardAlgebraIso A).symm
  exact Scheme.Modules.IsFiniteLocallyFreeOfRank.of_iso e hM

end FiniteLocallyFreeOfRank

section UniversalPropertyAndPullback

variable {S : Scheme.{u}} (A : AlgebraSheaf S) [A.IsQuasicoherent]

theorem ιTopIso_comp_homOfLE_appTop {Z : Scheme.{u}} {U V : Z.Opens} (h : U ≤ V) :
    ιTopIso V ≫ (Z.homOfLE h).appTop = Z.presheaf.map (homOfLE h).op ≫ ιTopIso U := by
  have h1 : (⊤ : (U.toScheme).Opens) ≤ (Z.homOfLE h ≫ V.ι) ⁻¹ᵁ V := by
    rw [Z.homOfLE_ι]
    exact U.ι_preimage_self.ge.trans (U.ι.preimage_mono h)
  have h2 : ιTopIso U = U.ι.appLE U ⊤ U.ι_preimage_self.ge := rfl
  rw [← appLE_comp_ι (Z.homOfLE h),
    appLE_congr_hom (Z.homOfLE_ι h) h1 (U.ι_preimage_self.ge.trans (U.ι.preimage_mono h)), h2]
  exact (Scheme.Hom.map_appLE U.ι U.ι_preimage_self.ge (homOfLE h).op).symm

/-- Open cover of `Z` by preimages of affine opens of `S` along `q : Z ⟶ S`. -/
def affinePreimageCover {Z : Scheme.{u}} (q : Z ⟶ S) : Z.OpenCover :=
  Scheme.openCoverOfIsOpenCover Z _
    (q.iSup_preimage_eq_top (iSup_affineOpens_eq_top S))

/-- Local morphism `(q⁻¹ V) ⟶ relativeSpec A` over an affine open `V` of `S`. -/
def localHomToRelativeSpec {Z : Scheme.{u}} (q : Z ⟶ S)
    (θ : A ⟶ pushforwardAlgebra q) (V : S.affineOpens) :
    (q ⁻¹ᵁ V.1).toScheme ⟶ relativeSpec A :=
  homOfAppLE (isAffineOpen_preimage_relativeSpecToBase A V) (q ⁻¹ᵁ V.1).toScheme
    ((relativeSpecSectionsIso A V).hom ≫ θ.right.hom.app (.op V.1) ≫ ιTopIso (q ⁻¹ᵁ V.1))

theorem localHomToRelativeSpec_le_preimage {Z : Scheme.{u}} (q : Z ⟶ S)
    (θ : A ⟶ pushforwardAlgebra q) (V : S.affineOpens) :
    (⊤ : ((q ⁻¹ᵁ V.1).toScheme).Opens) ≤
      localHomToRelativeSpec A q θ V ⁻¹ᵁ (relativeSpecToBase A ⁻¹ᵁ V.1) :=
  homOfAppLE_le_preimage (isAffineOpen_preimage_relativeSpecToBase A V) _ _

theorem localHomToRelativeSpec_appLE {Z : Scheme.{u}} (q : Z ⟶ S)
    (θ : A ⟶ pushforwardAlgebra q) (V : S.affineOpens) :
    (localHomToRelativeSpec A q θ V).appLE (relativeSpecToBase A ⁻¹ᵁ V.1) ⊤
        (localHomToRelativeSpec_le_preimage A q θ V) =
      (relativeSpecSectionsIso A V).hom ≫ θ.right.hom.app (.op V.1) ≫ ιTopIso (q ⁻¹ᵁ V.1) :=
  homOfAppLE_appLE (isAffineOpen_preimage_relativeSpecToBase A V) _ _

theorem localHomToRelativeSpec_comp_toBase {Z : Scheme.{u}} (q : Z ⟶ S)
    (θ : A ⟶ pushforwardAlgebra q) (V : S.affineOpens) :
    localHomToRelativeSpec A q θ V ≫ relativeSpecToBase A = (q ⁻¹ᵁ V.1).ι ≫ q := by
  have h1 : (⊤ : ((q ⁻¹ᵁ V.1).toScheme).Opens) ≤
      (localHomToRelativeSpec A q θ V ≫ relativeSpecToBase A) ⁻¹ᵁ V.1 :=
    (Eq.mp (congrArg (⊤ ≤ ·) (Scheme.Hom.comp_preimage (localHomToRelativeSpec A q θ V)
      (relativeSpecToBase A) V.1).symm) (localHomToRelativeSpec_le_preimage A q θ V))
  have h2 : (⊤ : ((q ⁻¹ᵁ V.1).toScheme).Opens) ≤ ((q ⁻¹ᵁ V.1).ι ≫ q) ⁻¹ᵁ V.1 := by
    rw [Scheme.Hom.comp_preimage, (q ⁻¹ᵁ V.1).ι_preimage_self]
  refine eq_of_appLE_eq V.2 h1 h2 ?_
  have e1 : (localHomToRelativeSpec A q θ V ≫ relativeSpecToBase A).appLE V.1 ⊤ h1 =
      (relativeSpecToBase A).appLE V.1 (relativeSpecToBase A ⁻¹ᵁ V.1) le_rfl ≫
        (localHomToRelativeSpec A q θ V).appLE (relativeSpecToBase A ⁻¹ᵁ V.1) ⊤
          (localHomToRelativeSpec_le_preimage A q θ V) :=
    (Scheme.Hom.appLE_comp_appLE _ (relativeSpecToBase A)
      V.1 (relativeSpecToBase A ⁻¹ᵁ V.1) ⊤ le_rfl _).symm
  have e2 : ((q ⁻¹ᵁ V.1).ι ≫ q).appLE V.1 ⊤ h2 =
      q.appLE V.1 (q ⁻¹ᵁ V.1) le_rfl ≫ ιTopIso (q ⁻¹ᵁ V.1) :=
    (Scheme.Hom.appLE_comp_appLE _ q V.1 (q ⁻¹ᵁ V.1) ⊤ le_rfl _).symm
  have hw : A.hom.hom.app (.op V.1) ≫ θ.right.hom.app (.op V.1) = q.app V.1 :=
    congrArg (fun k : S.sheaf ⟶ (pushforwardAlgebra q).right => k.hom.app (.op V.1))
      (Under.w θ)
  have heq1 : (localHomToRelativeSpec A q θ V ≫ relativeSpecToBase A).appLE V.1 ⊤ h1 =
      (relativeSpecToBase A).app V.1 ≫ (relativeSpecSectionsIso A V).hom ≫
        θ.right.hom.app (.op V.1) ≫ ιTopIso (q ⁻¹ᵁ V.1) :=
    e1.trans ((congrArg (· ≫ _) (Scheme.Hom.appLE_eq_app (relativeSpecToBase A))).trans
      (congrArg ((relativeSpecToBase A).app V.1 ≫ ·) (localHomToRelativeSpec_appLE A q θ V)))
  have heq2 : (relativeSpecToBase A).app V.1 ≫ (relativeSpecSectionsIso A V).hom ≫
        θ.right.hom.app (.op V.1) ≫ ιTopIso (q ⁻¹ᵁ V.1) =
      q.app V.1 ≫ ιTopIso (q ⁻¹ᵁ V.1) :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ θ.right.hom.app (.op V.1) ≫ ιTopIso (q ⁻¹ᵁ V.1))
        (relativeSpecSectionsIso_w A V))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ιTopIso (q ⁻¹ᵁ V.1)) hw))
  have heq3 : q.app V.1 ≫ ιTopIso (q ⁻¹ᵁ V.1) = ((q ⁻¹ᵁ V.1).ι ≫ q).appLE V.1 ⊤ h2 :=
    (congrArg (· ≫ ιTopIso (q ⁻¹ᵁ V.1)) (Scheme.Hom.appLE_eq_app q).symm).trans e2.symm
  exact heq1.trans (heq2.trans heq3)

theorem algebraSections_naturality_eq {Z : Scheme.{u}} (q : Z ⟶ S)
    (θ : A ⟶ pushforwardAlgebra q) {V V' : S.affineOpens} (h : (V' : S.Opens) ≤ V.1) :
    (relativeSpecSectionsIso A V).hom ≫ θ.right.hom.app (.op V.1) ≫
        Z.presheaf.map (homOfLE (q.preimage_mono h)).op =
      (relativeSpec A).presheaf.map
          (homOfLE ((relativeSpecToBase A).preimage_mono h)).op ≫
        (relativeSpecSectionsIso A V').hom ≫ θ.right.hom.app (.op V'.1) := by
  have hθ_nat : A.right.obj.map (homOfLE h).op ≫ θ.right.hom.app (.op V'.1) =
      θ.right.hom.app (.op V.1) ≫ Z.presheaf.map (homOfLE (q.preimage_mono h)).op :=
    θ.right.hom.naturality (homOfLE h).op
  exact (congrArg ((relativeSpecSectionsIso A V).hom ≫ ·) hθ_nat.symm).trans
    (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ θ.right.hom.app (.op V'.1))
        (relativeSpecSectionsIso_naturality A h).symm)).trans
      (Category.assoc _ _ _))

theorem homOfLE_comp_localHomToRelativeSpec {Z : Scheme.{u}} (q : Z ⟶ S)
    (θ : A ⟶ pushforwardAlgebra q) {V V' : S.affineOpens} (h : (V' : S.Opens) ≤ V.1) :
    Z.homOfLE (q.preimage_mono h) ≫ localHomToRelativeSpec A q θ V =
      localHomToRelativeSpec A q θ V' := by
  have hU : relativeSpecToBase A ⁻¹ᵁ V'.1 ≤ relativeSpecToBase A ⁻¹ᵁ V.1 :=
    (relativeSpecToBase A).preimage_mono h
  have h1 : (⊤ : ((q ⁻¹ᵁ V'.1).toScheme).Opens) ≤
      (Z.homOfLE (q.preimage_mono h) ≫ localHomToRelativeSpec A q θ V) ⁻¹ᵁ
        (relativeSpecToBase A ⁻¹ᵁ V.1) := by
    rw [Scheme.Hom.comp_preimage, ← Scheme.Hom.preimage_top (Z.homOfLE (q.preimage_mono h))]
    exact (Z.homOfLE (q.preimage_mono h)).preimage_mono
      (localHomToRelativeSpec_le_preimage A q θ V)
  have h2 : (⊤ : ((q ⁻¹ᵁ V'.1).toScheme).Opens) ≤
      (localHomToRelativeSpec A q θ V') ⁻¹ᵁ (relativeSpecToBase A ⁻¹ᵁ V.1) :=
    (localHomToRelativeSpec_le_preimage A q θ V').trans
      ((localHomToRelativeSpec A q θ V').preimage_mono hU)
  refine eq_of_appLE_eq (isAffineOpen_preimage_relativeSpecToBase A V) h1 h2 ?_
  have e2 : (⊤ : ((q ⁻¹ᵁ V'.1).toScheme).Opens) ≤ (Z.homOfLE (q.preimage_mono h)) ⁻¹ᵁ ⊤ := le_top
  have e1 : (Z.homOfLE (q.preimage_mono h) ≫ localHomToRelativeSpec A q θ V).appLE
        (relativeSpecToBase A ⁻¹ᵁ V.1) ⊤ h1 =
      (localHomToRelativeSpec A q θ V).appLE (relativeSpecToBase A ⁻¹ᵁ V.1) ⊤
          (localHomToRelativeSpec_le_preimage A q θ V) ≫
        (Z.homOfLE (q.preimage_mono h)).appTop :=
    (Scheme.Hom.appLE_comp_appLE _ (localHomToRelativeSpec A q θ V)
      (relativeSpecToBase A ⁻¹ᵁ V.1) ⊤ ⊤ _ e2).symm.trans
      (congrArg (_ ≫ ·) (appLE_top_top _ e2))
  have e3 : (relativeSpec A).presheaf.map (homOfLE hU).op ≫
        (localHomToRelativeSpec A q θ V').appLE (relativeSpecToBase A ⁻¹ᵁ V'.1) ⊤
          (localHomToRelativeSpec_le_preimage A q θ V') =
      (localHomToRelativeSpec A q θ V').appLE (relativeSpecToBase A ⁻¹ᵁ V.1) ⊤ h2 :=
    Scheme.Hom.map_appLE _ (localHomToRelativeSpec_le_preimage A q θ V') (homOfLE hU).op
  have s₁ : (Z.homOfLE (q.preimage_mono h) ≫ localHomToRelativeSpec A q θ V).appLE
        (relativeSpecToBase A ⁻¹ᵁ V.1) ⊤ h1 =
      ((relativeSpecSectionsIso A V).hom ≫ θ.right.hom.app (.op V.1) ≫
        ιTopIso (q ⁻¹ᵁ V.1)) ≫ (Z.homOfLE (q.preimage_mono h)).appTop :=
    e1.trans (congrArg (· ≫ (Z.homOfLE (q.preimage_mono h)).appTop)
      (localHomToRelativeSpec_appLE A q θ V))
  have s₂ : ((relativeSpecSectionsIso A V).hom ≫ θ.right.hom.app (.op V.1) ≫
        ιTopIso (q ⁻¹ᵁ V.1)) ≫ (Z.homOfLE (q.preimage_mono h)).appTop =
      ((relativeSpecSectionsIso A V).hom ≫ θ.right.hom.app (.op V.1) ≫
        Z.presheaf.map (homOfLE (q.preimage_mono h)).op) ≫ ιTopIso (q ⁻¹ᵁ V'.1) :=
    (Category.assoc _ _ _).trans
      ((congrArg ((relativeSpecSectionsIso A V).hom ≫ ·)
        ((Category.assoc _ _ _).trans
          ((congrArg (θ.right.hom.app (.op V.1) ≫ ·)
            (ιTopIso_comp_homOfLE_appTop (q.preimage_mono h))).trans
            (Category.assoc _ _ _).symm))).trans
        (Category.assoc _ _ _).symm)
  have s₃ : ((relativeSpecSectionsIso A V).hom ≫ θ.right.hom.app (.op V.1) ≫
        Z.presheaf.map (homOfLE (q.preimage_mono h)).op) ≫ ιTopIso (q ⁻¹ᵁ V'.1) =
      ((relativeSpec A).presheaf.map (homOfLE hU).op ≫
        (relativeSpecSectionsIso A V').hom ≫ θ.right.hom.app (.op V'.1)) ≫
        ιTopIso (q ⁻¹ᵁ V'.1) :=
    congrArg (· ≫ ιTopIso (q ⁻¹ᵁ V'.1)) (algebraSections_naturality_eq A q θ h)
  have s₄ : ((relativeSpec A).presheaf.map (homOfLE hU).op ≫
        (relativeSpecSectionsIso A V').hom ≫ θ.right.hom.app (.op V'.1)) ≫
        ιTopIso (q ⁻¹ᵁ V'.1) =
      (relativeSpec A).presheaf.map (homOfLE hU).op ≫
        (localHomToRelativeSpec A q θ V').appLE (relativeSpecToBase A ⁻¹ᵁ V'.1) ⊤
          (localHomToRelativeSpec_le_preimage A q θ V') :=
    (Category.assoc _ _ _).trans
      (congrArg ((relativeSpec A).presheaf.map (homOfLE hU).op ≫ ·)
        ((Category.assoc _ _ _).trans (localHomToRelativeSpec_appLE A q θ V').symm))
  exact s₁.trans (s₂.trans (s₃.trans (s₄.trans e3)))

theorem resLE_comp_localHomToRelativeSpec {Z Z' : Scheme.{u}} (q : Z ⟶ S)
    (θ : A ⟶ pushforwardAlgebra q) {V W : S.affineOpens} (hWV : (W : S.Opens) ≤ V.1)
    (p : Z' ⟶ Z) (u : Z' ⟶ (q ⁻¹ᵁ V.1).toScheme) (hu : u ≫ (q ⁻¹ᵁ V.1).ι = p) :
    (p ⁻¹ᵁ (q ⁻¹ᵁ W.1)).ι ≫ u ≫ localHomToRelativeSpec A q θ V =
      p.resLE (q ⁻¹ᵁ W.1) (p ⁻¹ᵁ (q ⁻¹ᵁ W.1)) le_rfl ≫
        localHomToRelativeSpec A q θ W := by
  have hr : p.resLE (q ⁻¹ᵁ W.1) (p ⁻¹ᵁ (q ⁻¹ᵁ W.1)) le_rfl ≫ (q ⁻¹ᵁ W.1).ι =
      (p ⁻¹ᵁ (q ⁻¹ᵁ W.1)).ι ≫ p := Scheme.Hom.resLE_comp_ι p le_rfl
  have hrq : p.resLE (q ⁻¹ᵁ W.1) (p ⁻¹ᵁ (q ⁻¹ᵁ W.1)) le_rfl ≫
      Z.homOfLE (q.preimage_mono hWV) = (p ⁻¹ᵁ (q ⁻¹ᵁ W.1)).ι ≫ u := by
    rw [← cancel_mono (q ⁻¹ᵁ V.1).ι, Category.assoc, Z.homOfLE_ι, hr, Category.assoc, hu]
  rw [← Category.assoc, ← hrq, Category.assoc, homOfLE_comp_localHomToRelativeSpec A q θ hWV]

theorem localHomToRelativeSpec_comp_eq {Z Z' : Scheme.{u}} (q : Z ⟶ S)
    (θ : A ⟶ pushforwardAlgebra q) {V V' : S.affineOpens}
    {u : Z' ⟶ (q ⁻¹ᵁ V.1).toScheme} {u' : Z' ⟶ (q ⁻¹ᵁ V'.1).toScheme}
    (hu : u ≫ (q ⁻¹ᵁ V.1).ι = u' ≫ (q ⁻¹ᵁ V'.1).ι) :
    u ≫ localHomToRelativeSpec A q θ V = u' ≫ localHomToRelativeSpec A q θ V' := by
  refine Scheme.hom_ext_of_forall _ _ fun z => ?_
  have hz1 : (u ≫ (q ⁻¹ᵁ V.1).ι).base z ∈ q ⁻¹ᵁ V.1 :=
    le_preimage_of_comp_ι u (show z ∈ (⊤ : Z'.Opens) from trivial)
  have hz2 : (u ≫ (q ⁻¹ᵁ V.1).ι).base z ∈ q ⁻¹ᵁ V'.1 := by
    rw [hu]
    exact le_preimage_of_comp_ι u' (show z ∈ (⊤ : Z'.Opens) from trivial)
  obtain ⟨W₀, hW₀, hzW, hWle⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
    (show q.base ((u ≫ (q ⁻¹ᵁ V.1).ι).base z) ∈ V.1 ⊓ V'.1 from ⟨hz1, hz2⟩)
  let W : S.affineOpens := ⟨W₀, hW₀⟩
  refine ⟨(u ≫ (q ⁻¹ᵁ V.1).ι) ⁻¹ᵁ (q ⁻¹ᵁ W.1), hzW, ?_⟩
  rw [resLE_comp_localHomToRelativeSpec A q θ (hWle.trans inf_le_left) _ u rfl]
  exact (resLE_comp_localHomToRelativeSpec A q θ (hWle.trans inf_le_right) _ u' hu.symm).symm

/-- Universal morphism `Z ⟶ relativeSpec A` induced by `q : Z ⟶ S` and an `𝒪_S`-algebra
morphism `θ : A ⟶ pushforwardAlgebra q`. -/
def homToRelativeSpec {Z : Scheme.{u}} (q : Z ⟶ S) (θ : A ⟶ pushforwardAlgebra q) :
    Z ⟶ relativeSpec A :=
  (affinePreimageCover q).glueMorphisms (fun V => localHomToRelativeSpec A q θ V)
    fun _ _ => localHomToRelativeSpec_comp_eq A q θ Limits.pullback.condition

@[reassoc (attr := simp)]
theorem homToRelativeSpec_comp_toBase {Z : Scheme.{u}} (q : Z ⟶ S)
    (θ : A ⟶ pushforwardAlgebra q) :
    homToRelativeSpec A q θ ≫ relativeSpecToBase A = q := by
  refine (affinePreimageCover q).hom_ext _ _ fun (V : S.affineOpens) => ?_
  change (q ⁻¹ᵁ V.1).ι ≫ homToRelativeSpec A q θ ≫ relativeSpecToBase A = (q ⁻¹ᵁ V.1).ι ≫ q
  rw [← Category.assoc]
  have hι : (q ⁻¹ᵁ V.1).ι ≫ homToRelativeSpec A q θ = localHomToRelativeSpec A q θ V := by
    dsimp only [homToRelativeSpec]
    exact (affinePreimageCover q).ι_glueMorphisms _ _ V
  rw [hι]
  exact localHomToRelativeSpec_comp_toBase A q θ V

theorem homToRelativeSpec_preimage {Z : Scheme.{u}} (q : Z ⟶ S)
    (θ : A ⟶ pushforwardAlgebra q) (V : S.Opens) :
    q ⁻¹ᵁ V ≤ homToRelativeSpec A q θ ⁻¹ᵁ (relativeSpecToBase A ⁻¹ᵁ V) := by
  rw [← Scheme.Hom.comp_preimage, homToRelativeSpec_comp_toBase]

theorem homToRelativeSpec_appLE {Z : Scheme.{u}} (q : Z ⟶ S)
    (θ : A ⟶ pushforwardAlgebra q) (V : S.affineOpens) :
    (homToRelativeSpec A q θ).appLE (relativeSpecToBase A ⁻¹ᵁ V.1) (q ⁻¹ᵁ V.1)
        (homToRelativeSpec_preimage A q θ V.1) =
      (relativeSpecSectionsIso A V).hom ≫ θ.right.hom.app (.op V.1) := by
  have hι : (q ⁻¹ᵁ V.1).ι ≫ homToRelativeSpec A q θ = localHomToRelativeSpec A q θ V := by
    dsimp only [homToRelativeSpec]
    exact (affinePreimageCover q).ι_glueMorphisms _ _ V
  have hle : (⊤ : ((q ⁻¹ᵁ V.1).toScheme).Opens) ≤
      ((q ⁻¹ᵁ V.1).ι ≫ homToRelativeSpec A q θ) ⁻¹ᵁ (relativeSpecToBase A ⁻¹ᵁ V.1) := by
    rw [Scheme.Hom.comp_preimage, ← (q ⁻¹ᵁ V.1).ι_preimage_self]
    exact (q ⁻¹ᵁ V.1).ι.preimage_mono (homToRelativeSpec_preimage A q θ V.1)
  have key : (homToRelativeSpec A q θ).appLE (relativeSpecToBase A ⁻¹ᵁ V.1) (q ⁻¹ᵁ V.1)
        (homToRelativeSpec_preimage A q θ V.1) ≫ ιTopIso (q ⁻¹ᵁ V.1) =
      ((relativeSpecSectionsIso A V).hom ≫ θ.right.hom.app (.op V.1)) ≫
        ιTopIso (q ⁻¹ᵁ V.1) :=
    (Scheme.Hom.appLE_comp_appLE (q ⁻¹ᵁ V.1).ι (homToRelativeSpec A q θ)
      (relativeSpecToBase A ⁻¹ᵁ V.1) (q ⁻¹ᵁ V.1) ⊤
      (homToRelativeSpec_preimage A q θ V.1) (q ⁻¹ᵁ V.1).ι_preimage_self.ge).trans
      ((appLE_congr_hom hι hle (localHomToRelativeSpec_le_preimage A q θ V)).trans
        ((localHomToRelativeSpec_appLE A q θ V).trans (Category.assoc _ _ _).symm))
  exact (cancel_mono (ιTopIso (q ⁻¹ᵁ V.1))).mp key

/-- Uniqueness of morphisms `Z ⟶ relativeSpec A` over `q : Z ⟶ S` from their `appLE` maps
on affine opens of `S`. -/
theorem homToRelativeSpec_unique {Z : Scheme.{u}} (q : Z ⟶ S) {f₁ f₂ : Z ⟶ relativeSpec A}
    (h₁ : f₁ ≫ relativeSpecToBase A = q) (h₂ : f₂ ≫ relativeSpecToBase A = q)
    (happ : ∀ V : S.affineOpens,
      f₁.appLE (relativeSpecToBase A ⁻¹ᵁ V.1) (q ⁻¹ᵁ V.1)
          (by rw [← Scheme.Hom.comp_preimage, h₁]) =
        f₂.appLE (relativeSpecToBase A ⁻¹ᵁ V.1) (q ⁻¹ᵁ V.1)
          (by rw [← Scheme.Hom.comp_preimage, h₂])) :
    f₁ = f₂ := by
  refine Scheme.hom_ext_of_forall f₁ f₂ fun z => ?_
  have hx : q.base z ∈ ⨆ V : S.affineOpens, (V : S.Opens) := by
    rw [iSup_affineOpens_eq_top S]
    trivial
  obtain ⟨V, hzV⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨q ⁻¹ᵁ V.1, hzV, ?_⟩
  have hle1 : (⊤ : ((q ⁻¹ᵁ V.1).toScheme).Opens) ≤
      ((q ⁻¹ᵁ V.1).ι ≫ f₁) ⁻¹ᵁ (relativeSpecToBase A ⁻¹ᵁ V.1) := by
    rw [Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage f₁, h₁, (q ⁻¹ᵁ V.1).ι_preimage_self]
  have hle2 : (⊤ : ((q ⁻¹ᵁ V.1).toScheme).Opens) ≤
      ((q ⁻¹ᵁ V.1).ι ≫ f₂) ⁻¹ᵁ (relativeSpecToBase A ⁻¹ᵁ V.1) := by
    rw [Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage f₂, h₂, (q ⁻¹ᵁ V.1).ι_preimage_self]
  refine eq_of_appLE_eq (isAffineOpen_preimage_relativeSpecToBase A V) hle1 hle2 ?_
  have e1 : ((q ⁻¹ᵁ V.1).ι ≫ f₁).appLE (relativeSpecToBase A ⁻¹ᵁ V.1) ⊤ hle1 =
      f₁.appLE (relativeSpecToBase A ⁻¹ᵁ V.1) (q ⁻¹ᵁ V.1)
          (by rw [← Scheme.Hom.comp_preimage, h₁]) ≫ ιTopIso (q ⁻¹ᵁ V.1) :=
    (Scheme.Hom.appLE_comp_appLE (q ⁻¹ᵁ V.1).ι f₁ (relativeSpecToBase A ⁻¹ᵁ V.1)
      (q ⁻¹ᵁ V.1) ⊤ (by rw [← Scheme.Hom.comp_preimage, h₁])
      (q ⁻¹ᵁ V.1).ι_preimage_self.ge).symm
  have e2 : ((q ⁻¹ᵁ V.1).ι ≫ f₂).appLE (relativeSpecToBase A ⁻¹ᵁ V.1) ⊤ hle2 =
      f₂.appLE (relativeSpecToBase A ⁻¹ᵁ V.1) (q ⁻¹ᵁ V.1)
          (by rw [← Scheme.Hom.comp_preimage, h₂]) ≫ ιTopIso (q ⁻¹ᵁ V.1) :=
    (Scheme.Hom.appLE_comp_appLE (q ⁻¹ᵁ V.1).ι f₂ (relativeSpecToBase A ⁻¹ᵁ V.1)
      (q ⁻¹ᵁ V.1) ⊤ (by rw [← Scheme.Hom.comp_preimage, h₂])
      (q ⁻¹ᵁ V.1).ι_preimage_self.ge).symm
  exact e1.trans ((congrArg (· ≫ ιTopIso (q ⁻¹ᵁ V.1)) (happ V)).trans e2.symm)

/-- Compatibility of `homToRelativeSpec` with precomposition `u : Z' ⟶ Z`. -/
theorem homToRelativeSpec_comp {Z Z' : Scheme.{u}} (q : Z ⟶ S) (q' : Z' ⟶ S)
    (u : Z' ⟶ Z) (hu : u ≫ q = q')
    (θ : A ⟶ pushforwardAlgebra q) (θ' : A ⟶ pushforwardAlgebra q')
    (hθ : ∀ V : S.affineOpens,
      θ'.right.hom.app (.op V.1) =
        θ.right.hom.app (.op V.1) ≫ u.appLE (q ⁻¹ᵁ V.1) (q' ⁻¹ᵁ V.1)
          (by rw [← Scheme.Hom.comp_preimage, hu])) :
    u ≫ homToRelativeSpec A q θ = homToRelativeSpec A q' θ' := by
  refine homToRelativeSpec_unique A q'
    (by rw [Category.assoc, homToRelativeSpec_comp_toBase, hu])
    (homToRelativeSpec_comp_toBase A q' θ') fun V => ?_
  have e1 : (u ≫ homToRelativeSpec A q θ).appLE (relativeSpecToBase A ⁻¹ᵁ V.1) (q' ⁻¹ᵁ V.1)
        (by rw [← Scheme.Hom.comp_preimage, Category.assoc,
          homToRelativeSpec_comp_toBase, hu]) =
      (homToRelativeSpec A q θ).appLE (relativeSpecToBase A ⁻¹ᵁ V.1) (q ⁻¹ᵁ V.1)
          (homToRelativeSpec_preimage A q θ V.1) ≫
        u.appLE (q ⁻¹ᵁ V.1) (q' ⁻¹ᵁ V.1) (by rw [← Scheme.Hom.comp_preimage, hu]) :=
    (Scheme.Hom.appLE_comp_appLE u (homToRelativeSpec A q θ)
      (relativeSpecToBase A ⁻¹ᵁ V.1) (q ⁻¹ᵁ V.1) (q' ⁻¹ᵁ V.1)
      (homToRelativeSpec_preimage A q θ V.1) _).symm
  exact e1.trans
    ((congrArg (· ≫ u.appLE (q ⁻¹ᵁ V.1) (q' ⁻¹ᵁ V.1) _) (homToRelativeSpec_appLE A q θ V)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg ((relativeSpecSectionsIso A V).hom ≫ ·) (hθ V).symm).trans
          (homToRelativeSpec_appLE A q' θ' V).symm)))

theorem specMap_comp_isoSpec_inv_resLE {Y Z : Scheme.{u}} (f : Z ⟶ Y)
    {U : Y.Opens} (hU : IsAffineOpen U) {W : Z.Opens} (hW : IsAffineOpen W) (hWU : W ≤ f ⁻¹ᵁ U) :
    hW.isoSpec.hom ≫ Spec.map (f.appLE U W hWU) ≫ hU.isoSpec.inv = f.resLE U W hWU := by
  let _ : IsAffine U.toScheme := hU
  refine ext_of_isAffine ?_
  calc (hW.isoSpec.hom ≫ Spec.map (f.appLE U W hWU) ≫ hU.isoSpec.inv).appTop
      = hU.isoSpec.inv.appTop ≫ (Spec.map (f.appLE U W hWU)).appTop ≫
          hW.isoSpec.hom.appTop := by
          rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Category.assoc]
    _ = U.topIso.hom ≫ f.appLE U W hWU ≫ W.topIso.inv := by
          rw [hU.isoSpec_inv_appTop, Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc,
            ← Category.assoc, hW.isoSpec_hom_appTop, Category.assoc, Iso.inv_hom_id_assoc]
    _ = (f.resLE U W hWU).appTop := (Scheme.Hom.resLE_app_top f hWU).symm

theorem isPullback_relativeSpecChart (V : S.affineOpens) :
    IsPullback
      (Spec.map (A.hom.hom.app (.op V.1)) ≫ V.2.isoSpec.inv)
      (relativeSpecChart A V)
      V.1.ι
      (relativeSpecToBase A) :=
  (relativeSpecGluingData A).isPullback_natTrans_ι_toBase V

def chartIsoPreimageOfRelativeSpec (V : S.affineOpens) :
    Spec (AlgebraSheaf.sections A V.1) ≅ (relativeSpecToBase A ⁻¹ᵁ V.1).toScheme :=
  (isPullback_relativeSpecChart A V).isoIsPullback V.1.toScheme (relativeSpec A)
    (isPullback_morphismRestrict (relativeSpecToBase A) V.1)

theorem chartIsoPreimageOfRelativeSpec_hom_morphismRestrict (V : S.affineOpens) :
    (chartIsoPreimageOfRelativeSpec A V).hom ≫ (relativeSpecToBase A ∣_ V.1) =
      Spec.map (A.hom.hom.app (.op V.1)) ≫ V.2.isoSpec.inv :=
  (isPullback_relativeSpecChart A V).isoIsPullback_hom_fst V.1.toScheme (relativeSpec A)
    (isPullback_morphismRestrict (relativeSpecToBase A) V.1)

theorem chartIsoPreimageOfRelativeSpec_hom_ι (V : S.affineOpens) :
    (chartIsoPreimageOfRelativeSpec A V).hom ≫ (relativeSpecToBase A ⁻¹ᵁ V.1).ι =
      relativeSpecChart A V :=
  (isPullback_relativeSpecChart A V).isoIsPullback_hom_snd V.1.toScheme (relativeSpec A)
    (isPullback_morphismRestrict (relativeSpecToBase A) V.1)

theorem chartIsoPreimageOfRelativeSpec_inv_appTop_comp (V : S.affineOpens) :
    (chartIsoPreimageOfRelativeSpec A V).inv.appTop ≫ (relativeSpecToBase A ⁻¹ᵁ V.1).topIso.hom =
      (Scheme.ΓSpecIso (AlgebraSheaf.sections A V.1)).hom ≫
        (relativeSpecSectionsIso A V).inv := by
  let p := relativeSpecToBase A
  have hι : (p ⁻¹ᵁ V.1).ι.appLE (p ⁻¹ᵁ V.1) ⊤ (p ⁻¹ᵁ V.1).ι_preimage_self.ge =
      ιTopIso (p ⁻¹ᵁ V.1) := rfl
  have htopiso : ιTopIso (p ⁻¹ᵁ V.1) ≫ (p ⁻¹ᵁ V.1).topIso.hom = 𝟙 Γ(relativeSpec A, p ⁻¹ᵁ V.1) :=
    ((congrArg (· ≫ (p ⁻¹ᵁ V.1).topIso.hom)
        ((relativeSpec A).presheaf.map_comp _ _).symm).trans
      ((relativeSpec A).presheaf.map_comp _ _).symm).trans
      ((congrArg (relativeSpec A).presheaf.map (Subsingleton.elim _ (𝟙 _))).trans
        ((relativeSpec A).presheaf.map_id _))
  have hl : (relativeSpecSectionsIso A V).hom ≫ (Scheme.ΓSpecIso _).inv ≫
      (chartIsoPreimageOfRelativeSpec A V).inv.appTop ≫ (p ⁻¹ᵁ V.1).topIso.hom = 𝟙 _ := by
    rw [relativeSpecSectionsIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
    have hchart : (chartIsoPreimageOfRelativeSpec A V).inv ≫ relativeSpecChart A V =
        (p ⁻¹ᵁ V.1).ι := by
      rw [← chartIsoPreimageOfRelativeSpec_hom_ι A V, Iso.inv_hom_id_assoc]
    have hpre_ch : (⊤ : ((p ⁻¹ᵁ V.1).toScheme).Opens) ≤
        ((chartIsoPreimageOfRelativeSpec A V).inv ≫ relativeSpecChart A V) ⁻¹ᵁ
          (p ⁻¹ᵁ V.1) := by
      rw [hchart]; exact (p ⁻¹ᵁ V.1).ι_preimage_self.ge
    have happ1 := Scheme.Hom.appLE_comp_appLE (chartIsoPreimageOfRelativeSpec A V).inv
      (relativeSpecChart A V) (p ⁻¹ᵁ V.1) ⊤ ⊤ (relativeSpecChart_preimage A V).ge le_top
    rw [appLE_top_top (chartIsoPreimageOfRelativeSpec A V).inv le_top,
      appLE_congr_hom hchart hpre_ch (p ⁻¹ᵁ V.1).ι_preimage_self.ge, hι] at happ1
    rw [← Category.assoc, happ1, htopiso]
  calc (chartIsoPreimageOfRelativeSpec A V).inv.appTop ≫ (p ⁻¹ᵁ V.1).topIso.hom
      = ((Scheme.ΓSpecIso _).hom ≫ (Scheme.ΓSpecIso _).inv) ≫
          ((chartIsoPreimageOfRelativeSpec A V).inv.appTop ≫ (p ⁻¹ᵁ V.1).topIso.hom) := by
          rw [Iso.hom_inv_id, Category.id_comp]
    _ = (Scheme.ΓSpecIso _).hom ≫ ((relativeSpecSectionsIso A V).inv ≫
          (relativeSpecSectionsIso A V).hom) ≫ (Scheme.ΓSpecIso _).inv ≫
          ((chartIsoPreimageOfRelativeSpec A V).inv.appTop ≫ (p ⁻¹ᵁ V.1).topIso.hom) := by
          rw [Iso.inv_hom_id, Category.id_comp, Category.assoc]
    _ = (Scheme.ΓSpecIso _).hom ≫ (relativeSpecSectionsIso A V).inv ≫
          ((relativeSpecSectionsIso A V).hom ≫ (Scheme.ΓSpecIso _).inv ≫
            (chartIsoPreimageOfRelativeSpec A V).inv.appTop ≫ (p ⁻¹ᵁ V.1).topIso.hom) := by
          simp only [Category.assoc]
    _ = (Scheme.ΓSpecIso _).hom ≫ (relativeSpecSectionsIso A V).inv := by
          rw [hl, Category.comp_id]

theorem isPullback_of_isPushout_affineChart {T C : Scheme.{u}}
    (g : T ⟶ S) (h : C ⟶ T) [IsAffineHom h] (θ : A ⟶ pushforwardAlgebra (h ≫ g))
    (V : S.affineOpens) (W : T.affineOpens) (hWV : W.1 ≤ g ⁻¹ᵁ V.1)
    (hsq : IsPushout
      (A.hom.hom.app (.op V.1))
      (g.appLE V.1 W.1 hWV)
      (θ.right.hom.app (.op V.1) ≫
        C.presheaf.map (homOfLE (by rw [Scheme.Hom.comp_preimage]; exact h.preimage_mono hWV)).op)
      (h.app W.1)) :
    IsPullback
      ((homToRelativeSpec A (h ≫ g) θ).resLE (relativeSpecToBase A ⁻¹ᵁ V.1) (h ⁻¹ᵁ W.1)
        (by rw [← Scheme.Hom.comp_preimage, homToRelativeSpec_comp_toBase,
          Scheme.Hom.comp_preimage]; exact h.preimage_mono hWV))
      (h ∣_ W.1)
      (relativeSpecToBase A ∣_ V.1)
      (g.resLE V.1 W.1 hWV) := by
  let f' := homToRelativeSpec A (h ≫ g) θ
  let p := relativeSpecToBase A
  let hWaff : IsAffineOpen (h ⁻¹ᵁ W.1) := W.2.preimage h
  have hpre_C : h ⁻¹ᵁ W.1 ≤ (h ≫ g) ⁻¹ᵁ V.1 := by
    rw [Scheme.Hom.comp_preimage]
    exact h.preimage_mono hWV
  have hpre_f' : h ⁻¹ᵁ W.1 ≤ f' ⁻¹ᵁ (p ⁻¹ᵁ V.1) := by
    rw [← Scheme.Hom.comp_preimage, homToRelativeSpec_comp_toBase]
    exact hpre_C
  let _ : PreservesLimit (cospan (A.hom.hom.app (.op V.1)).op (g.appLE V.1 W.1 hWV).op)
      Scheme.Spec := inferInstance
  let cSpec : IsPullback
      (Spec.map (θ.right.hom.app (.op V.1) ≫ C.presheaf.map (homOfLE hpre_C).op))
      (Spec.map (h.app W.1))
      (Spec.map (A.hom.hom.app (.op V.1)))
      (Spec.map (g.appLE V.1 W.1 hWV)) :=
    ⟨⟨(Spec.map_comp _ _).symm.trans ((congrArg Spec.map hsq.w).trans (Spec.map_comp _ _))⟩,
      ⟨isLimitPullbackConeMapOfIsLimit Scheme.Spec hsq.op.flip.w hsq.op.flip.isLimit⟩⟩
  let eTL : Spec Γ(C, h ⁻¹ᵁ W.1) ≅ (h ⁻¹ᵁ W.1).toScheme := hWaff.isoSpec.symm
  let eTR : Spec (AlgebraSheaf.sections A V.1) ≅ (p ⁻¹ᵁ V.1).toScheme :=
    chartIsoPreimageOfRelativeSpec A V
  let eBL : Spec Γ(T, W.1) ≅ W.1.toScheme := W.2.isoSpec.symm
  let eBR : Spec Γ(S, V.1) ≅ V.1.toScheme := V.2.isoSpec.symm
  refine cSpec.of_iso eTL eTR eBL eBR ?_ ?_ ?_ ?_
  · let _ : IsAffine (p ⁻¹ᵁ V.1).toScheme := isAffineOpen_preimage_relativeSpecToBase A V
    rw [← Iso.eq_comp_inv]
    refine ext_of_isAffine ?_
    have hcompTop : (f'.resLE (p ⁻¹ᵁ V.1) (h ⁻¹ᵁ W.1) hpre_f').appTop =
        (p ⁻¹ᵁ V.1).topIso.hom ≫ f'.appLE (p ⁻¹ᵁ V.1) (h ⁻¹ᵁ W.1) hpre_f' ≫
          (h ⁻¹ᵁ W.1).topIso.inv :=
      Scheme.Hom.resLE_app_top _ _
    have hf'app : f'.appLE (p ⁻¹ᵁ V.1) (h ⁻¹ᵁ W.1) hpre_f' =
        (relativeSpecSectionsIso A V).hom ≫ θ.right.hom.app (.op V.1) ≫
          C.presheaf.map (homOfLE hpre_C).op := by
      have hres_app : f'.appLE (p ⁻¹ᵁ V.1) (h ⁻¹ᵁ W.1) hpre_f' =
          f'.appLE (p ⁻¹ᵁ V.1) ((h ≫ g) ⁻¹ᵁ V.1) (homToRelativeSpec_preimage A (h ≫ g) θ V.1) ≫
            C.presheaf.map (homOfLE hpre_C).op :=
        (Scheme.Hom.appLE_map f' (homToRelativeSpec_preimage A (h ≫ g) θ V.1)
          (homOfLE hpre_C).op).symm
      exact hres_app.trans
        ((congrArg (· ≫ C.presheaf.map (homOfLE hpre_C).op)
          (homToRelativeSpec_appLE A (h ≫ g) θ V)).trans (Category.assoc _ _ _))
    have hbot_inv : (h ⁻¹ᵁ W.1).topIso.inv ≫ eTL.hom.appTop =
        (Scheme.ΓSpecIso Γ(C, h ⁻¹ᵁ W.1)).inv := by
      dsimp only [eTL]
      rw [Iso.symm_hom, hWaff.isoSpec_inv_appTop, ← Category.assoc,
        (h ⁻¹ᵁ W.1).topIso.inv_hom_id, Category.id_comp]
    have hlhs : ((eTL.hom ≫ f'.resLE (p ⁻¹ᵁ V.1) (h ⁻¹ᵁ W.1) hpre_f') ≫ eTR.inv).appTop =
        (Spec.map (θ.right.hom.app (.op V.1) ≫ C.presheaf.map (homOfLE hpre_C).op)).appTop := by
      calc ((eTL.hom ≫ f'.resLE (p ⁻¹ᵁ V.1) (h ⁻¹ᵁ W.1) hpre_f') ≫ eTR.inv).appTop
          = eTR.inv.appTop ≫ (f'.resLE (p ⁻¹ᵁ V.1) (h ⁻¹ᵁ W.1) hpre_f').appTop ≫
              eTL.hom.appTop := by
              rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
        _ = eTR.inv.appTop ≫ (p ⁻¹ᵁ V.1).topIso.hom ≫
              f'.appLE (p ⁻¹ᵁ V.1) (h ⁻¹ᵁ W.1) hpre_f' ≫
              (h ⁻¹ᵁ W.1).topIso.inv ≫ eTL.hom.appTop := by
              rw [hcompTop]
              simp only [Category.assoc]
        _ = ((Scheme.ΓSpecIso (AlgebraSheaf.sections A V.1)).hom ≫
                (relativeSpecSectionsIso A V).inv) ≫
              ((relativeSpecSectionsIso A V).hom ≫ θ.right.hom.app (.op V.1) ≫
                C.presheaf.map (homOfLE hpre_C).op) ≫
              (Scheme.ΓSpecIso Γ(C, h ⁻¹ᵁ W.1)).inv := by
              rw [← Category.assoc eTR.inv.appTop,
                chartIsoPreimageOfRelativeSpec_inv_appTop_comp A V, hf'app, hbot_inv]
        _ = (Scheme.ΓSpecIso (AlgebraSheaf.sections A V.1)).hom ≫
              ((θ.right.hom.app (.op V.1) ≫ C.presheaf.map (homOfLE hpre_C).op) ≫
                (Scheme.ΓSpecIso Γ(C, h ⁻¹ᵁ W.1)).inv) :=
              (Category.assoc _ _ _).trans
                (congrArg ((Scheme.ΓSpecIso (AlgebraSheaf.sections A V.1)).hom ≫ ·)
                  ((congrArg ((relativeSpecSectionsIso A V).inv ≫ ·)
                      (Category.assoc _ _ _)).trans
                    (((Category.assoc _ _ _).symm.trans
                      (congrArg (· ≫ ((θ.right.hom.app (.op V.1) ≫
                          C.presheaf.map (homOfLE hpre_C).op) ≫
                          (Scheme.ΓSpecIso Γ(C, h ⁻¹ᵁ W.1)).inv))
                        (relativeSpecSectionsIso A V).inv_hom_id)).trans
                      (Category.id_comp _))))
        _ = (Spec.map (θ.right.hom.app (.op V.1) ≫ C.presheaf.map (homOfLE hpre_C).op)).appTop ≫
              (Scheme.ΓSpecIso Γ(C, h ⁻¹ᵁ W.1)).hom ≫
              (Scheme.ΓSpecIso Γ(C, h ⁻¹ᵁ W.1)).inv :=
              ((Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ (Scheme.ΓSpecIso Γ(C, h ⁻¹ᵁ W.1)).inv)
                  (Scheme.ΓSpecIso_naturality
                    (θ.right.hom.app (.op V.1) ≫ C.presheaf.map (homOfLE hpre_C).op)).symm)).trans
                (Category.assoc _ _ _)
        _ = (Spec.map (θ.right.hom.app (.op V.1) ≫ C.presheaf.map (homOfLE hpre_C).op)).appTop :=
              (congrArg
                ((Spec.map (θ.right.hom.app (.op V.1) ≫
                  C.presheaf.map (homOfLE hpre_C).op)).appTop ≫ ·)
                (Scheme.ΓSpecIso Γ(C, h ⁻¹ᵁ W.1)).hom_inv_id).trans (Category.comp_id _)
    exact hlhs.symm
  · have h0 := specMap_comp_isoSpec_inv_resLE h W.2 hWaff le_rfl
    rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.resLE_eq_morphismRestrict] at h0
    dsimp only [eTL, eBL]
    exact hWaff.isoSpec.eq_inv_comp.mpr h0
  · exact (chartIsoPreimageOfRelativeSpec_hom_morphismRestrict A V).symm
  · dsimp only [eBL, eBR]
    exact W.2.isoSpec.eq_inv_comp.mpr (specMap_comp_isoSpec_inv_resLE g V.2 W.2 hWV)

/-- Recovery of `C` as `pullback (relativeSpecToBase A) g` over `T` when `h : C ⟶ T` is affine
and the algebra morphism `θ : A ⟶ pushforwardAlgebra (h ≫ g)` fits in local pushout squares on an
affine cover of `T`. -/
def isoPullback_relativeSpecToBase_of_isPushout {T C : Scheme.{u}}
    (g : T ⟶ S) (h : C ⟶ T) [IsAffineHom h] (θ : A ⟶ pushforwardAlgebra (h ≫ g))
    (hpush : ∀ t : T, ∃ (V : S.affineOpens) (W : T.affineOpens) (_ : t ∈ W.1)
      (hWV : W.1 ≤ g ⁻¹ᵁ V.1),
      IsPushout
        (A.hom.hom.app (.op V.1))
        (g.appLE V.1 W.1 hWV)
        (θ.right.hom.app (.op V.1) ≫
          C.presheaf.map (homOfLE (by rw [Scheme.Hom.comp_preimage]; exact h.preimage_mono hWV)).op)
        (h.app W.1)) :
    { e : C ≅ pullback (relativeSpecToBase A) g //
      e.hom ≫ pullback.snd (relativeSpecToBase A) g = h ∧
      e.hom ≫ pullback.fst (relativeSpecToBase A) g = homToRelativeSpec A (h ≫ g) θ } := by
  let p := relativeSpecToBase A
  let f' := homToRelativeSpec A (h ≫ g) θ
  let w : f' ≫ p = h ≫ g := homToRelativeSpec_comp_toBase A (h ≫ g) θ
  let P := pullback p g
  let g' := pullback.fst p g
  let p' := pullback.snd p g
  let Φ : C ⟶ P := pullback.lift f' h w
  have hΦ_snd : Φ ≫ p' = h := pullback.lift_snd f' h w
  have hΦ_fst : Φ ≫ g' = f' := pullback.lift_fst f' h w
  let _ : IsAffineHom p := isAffineHom_relativeSpecToBase A
  let _ : IsAffineHom p' :=
    isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback p g)
      (isAffineHom_relativeSpecToBase A)
  let V_of (t : T) : S.affineOpens := (hpush t).choose
  let W_of (t : T) : T.affineOpens := (hpush t).choose_spec.choose
  have htW (t : T) : t ∈ (W_of t).1 := (hpush t).choose_spec.choose_spec.1
  have hWV_of (t : T) : (W_of t).1 ≤ g ⁻¹ᵁ (V_of t).1 :=
    (hpush t).choose_spec.choose_spec.2.choose
  have hsq_of (t : T) := (hpush t).choose_spec.choose_spec.2.choose_spec
  have hcov : (⨆ t : T, p' ⁻¹ᵁ (W_of t).1) = ⊤ := by
    refine top_le_iff.mp fun x _ => ?_
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨p'.base x, htW (p'.base x)⟩
  have hiso_loc : ∀ t : T, IsIso (Φ ∣_ (p' ⁻¹ᵁ (W_of t).1)) := by
    intro t
    let V := V_of t
    let W := W_of t
    have hWV : W.1 ≤ g ⁻¹ᵁ V.1 := hWV_of t
    have hsq := hsq_of t
    have h_Φ : h ⁻¹ᵁ W.1 ≤ Φ ⁻¹ᵁ (p' ⁻¹ᵁ W.1) := by
      rw [← Scheme.Hom.comp_preimage, hΦ_snd]
    have heq : Φ ⁻¹ᵁ (p' ⁻¹ᵁ W.1) = h ⁻¹ᵁ W.1 := by
      rw [← Scheme.Hom.comp_preimage, hΦ_snd]
    have sqP := Stacks.AlgebraicGeometry.AffineBaseChangeIso.innerIsPullback
      (IsPullback.of_hasPullback p g) hWV
    have sqC := isPullback_of_isPushout_affineChart A g h θ V W hWV hsq
    let uIso := sqC.isoIsPullback _ _ sqP
    let Φ_res := Φ.resLE (p' ⁻¹ᵁ W.1) (h ⁻¹ᵁ W.1) h_Φ
    have hΦ_eq : Φ_res = uIso.hom := by
      refine sqP.hom_ext ?_ ?_
      · dsimp only [uIso]
        rw [sqC.isoIsPullback_hom_fst (p ⁻¹ᵁ V.1).toScheme W.1.toScheme sqP]
        rw [← cancel_mono (p ⁻¹ᵁ V.1).ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
          ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hΦ_fst,
          Scheme.Hom.resLE_comp_ι]
      · dsimp only [uIso]
        rw [sqC.isoIsPullback_hom_snd (p ⁻¹ᵁ V.1).toScheme W.1.toScheme sqP]
        rw [← cancel_mono W.1.ι, Category.assoc, morphismRestrict_ι,
          ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hΦ_snd,
          morphismRestrict_ι]
    have hiso_res : IsIso Φ_res := by
      rw [hΦ_eq]
      infer_instance
    have hres_eq : Φ ∣_ (p' ⁻¹ᵁ W.1) = (C.isoOfEq heq).hom ≫ Φ_res := by
      rw [← cancel_mono (p' ⁻¹ᵁ W.1).ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
        morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
    rw [hres_eq]
    infer_instance
  have hiso_Φ : IsIso Φ := by
    rw [← MorphismProperty.isomorphisms.iff,
      IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
        (fun t : T => p' ⁻¹ᵁ (W_of t).1) hcov]
    intro t
    rw [MorphismProperty.isomorphisms.iff]
    exact hiso_loc t
  exact ⟨asIso Φ, hΦ_snd, hΦ_fst⟩

end UniversalPropertyAndPullback

section CompatibleFormalSystemFromLifts

/-- Compatibility of `constCurveBaseChangeIso` with `baseThickening` for a `SmallExtension`. -/
private theorem constCurveBaseChangeIso_hom_comp_baseThickening {k A' A : Type u} [Field k]
    [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
    [IsLocalRing A'] [IsLocalRing A] [IsArtinianRing A'] [IsArtinianRing A]
    (E : SmallExtension k A' A) (D : SmoothCurve k) :
    (DeformationOver.constCurveBaseChangeIso D E.proj).hom ≫ baseThickening E D =
      pullback.snd (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) (constCurve D A').str := by
  apply pullback.hom_ext
  · have hbt_fst : baseThickening E D ≫ (constCurve D A').str =
        (constCurve D A).str ≫ Spec.map (CommRingCat.ofHom E.proj.toRingHom) :=
      pullback.lift_fst _ _ _
    have hc1 : ((DeformationOver.constCurveBaseChangeIso D E.proj).hom ≫ baseThickening E D) ≫
          (constCurve D A').str =
        ((DeformationOver.constCurveBaseChangeIso D E.proj).hom ≫ (constCurve D A).str) ≫
          Spec.map (CommRingCat.ofHom E.proj.toRingHom) :=
      (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hbt_fst).trans (Category.assoc _ _ _).symm)
    have hc2 : (DeformationOver.constCurveBaseChangeIso D E.proj).hom ≫ (constCurve D A).str =
        pullback.fst (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) (constCurve D A').str :=
      DeformationOver.constCurveBaseChangeIso_hom_fst D E.proj
    exact hc1.trans ((congrArg (· ≫ _) hc2).trans pullback.condition)
  · have hbt_snd : baseThickening E D ≫ pullback.snd (baseSpecMap k A') D.str =
        pullback.snd (baseSpecMap k A) D.str :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    have hpb_snd : (DeformationOver.constCurveBaseChangeIso D E.proj).hom ≫
          pullback.snd (baseSpecMap k A) D.str =
        pullback.snd (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) (constCurve D A').str ≫
          pullback.snd (baseSpecMap k A') D.str :=
      pullback.lift_snd _ _ _
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hbt_snd).trans hpb_snd)

/-- A `LiftOfDeformation` exhibits the base change of `L.𝒟'` back to `A` as isomorphic to `𝒟`. -/
theorem DeformationOver.isomorphic_baseChange_of_lift {k : Type u} [Field k]
    {C D : SmoothCurve k} {π : CurveCover k C D} {A' A : Type u}
    [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
    [IsLocalRing A'] [IsLocalRing A] [IsArtinianRing A'] [IsArtinianRing A]
    {E : SmallExtension k A' A} {𝒟 : DeformationOver π E.aug}
    (L : LiftOfDeformation π E 𝒟) :
    DeformationOver.Isomorphic (L.𝒟'.baseChange E.proj E.comp_aug) 𝒟 := by
  let 𝒟_red := L.𝒟'.baseChange E.proj E.comp_aug
  let e : 𝒟_red.C_A.toScheme ≅ 𝒟.C_A.toScheme := L.isPullback_str.flip.isoPullback.symm
  have hfst_iso : L.isPullback_str.flip.isoPullback.hom ≫ 𝒟_red.C_A.str = 𝒟.C_A.str :=
    L.isPullback_str.flip.isoPullback_hom_fst
  have he_str : e.hom ≫ 𝒟.C_A.str = 𝒟_red.C_A.str :=
    (congrArg (e.hom ≫ ·) hfst_iso.symm).trans
      (((Category.assoc e.hom e.inv 𝒟_red.C_A.str).symm.trans
        (congrArg (· ≫ 𝒟_red.C_A.str) e.hom_inv_id)).trans (Category.id_comp _))
  have hsnd_iso : L.isPullback_str.flip.isoPullback.hom ≫
        pullback.snd (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) L.𝒟'.C_A.str = L.i :=
    L.isPullback_str.flip.isoPullback_hom_snd
  have he_i : e.hom ≫ L.i =
      pullback.snd (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) L.𝒟'.C_A.str :=
    (congrArg (e.hom ≫ ·) hsnd_iso.symm).trans
      (((Category.assoc e.hom e.inv _).symm.trans
        (congrArg (· ≫ _) e.hom_inv_id)).trans (Category.id_comp _))
  have he_cover : e.hom ≫ 𝒟.cover.toHom = 𝒟_red.cover.toHom := by
    apply pullback.hom_ext
    · exact ((Category.assoc e.hom 𝒟.cover.toHom (constCurve D A).str).trans
        (congrArg (e.hom ≫ ·) 𝒟.cover.over)).trans (he_str.trans 𝒟_red.cover.over.symm)
    · have hbt_snd : baseThickening E D ≫ pullback.snd (baseSpecMap k A') D.str =
          pullback.snd (baseSpecMap k A) D.str :=
        (pullback.lift_snd _ _ _).trans (Category.comp_id _)
      have hred_bt : 𝒟_red.cover.toHom ≫ baseThickening E D =
          pullback.snd (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) L.𝒟'.C_A.str ≫
            L.𝒟'.cover.toHom := by
        change ((L.𝒟'.cover.baseChange (Spec.map (CommRingCat.ofHom E.proj.toRingHom))).toHom ≫
            (DeformationOver.constCurveBaseChangeIso D E.proj).hom) ≫ baseThickening E D = _
        exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (constCurveBaseChangeIso_hom_comp_baseThickening E D)).trans
            (pullback.lift_snd _ _ _))
      have hLHS : (e.hom ≫ 𝒟.cover.toHom) ≫ pullback.snd (baseSpecMap k A) D.str =
          (pullback.snd (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) L.𝒟'.C_A.str ≫
            L.𝒟'.cover.toHom) ≫ pullback.snd (baseSpecMap k A') D.str :=
        (Category.assoc e.hom _ _).trans
          ((congrArg (e.hom ≫ ·)
            ((congrArg (𝒟.cover.toHom ≫ ·) hbt_snd.symm).trans
              ((Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ pullback.snd (baseSpecMap k A') D.str) L.i_cover.symm)))).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ pullback.snd (baseSpecMap k A') D.str)
                ((Category.assoc e.hom L.i L.𝒟'.cover.toHom).symm.trans
                  (congrArg (· ≫ L.𝒟'.cover.toHom) he_i)))))
      have hRHS : 𝒟_red.cover.toHom ≫ pullback.snd (baseSpecMap k A) D.str =
          (pullback.snd (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) L.𝒟'.C_A.str ≫
            L.𝒟'.cover.toHom) ≫ pullback.snd (baseSpecMap k A') D.str :=
        (congrArg (𝒟_red.cover.toHom ≫ ·) hbt_snd.symm).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ pullback.snd (baseSpecMap k A') D.str) hred_bt))
      exact hLHS.trans hRHS.symm
  obtain ⟨e₀, he₀_snd, he₀_red⟩ := L.red_compat
  have hred_eq : reductionPoint E.aug ≫ Spec.map (CommRingCat.ofHom E.proj.toRingHom) =
      reductionPoint E.aug' := by
    rw [reductionPoint, reductionPoint, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (congrArg AlgHom.toRingHom E.comp_aug))
  let q_fst := pullback.fst (reductionPoint E.aug) 𝒟_red.C_A.str
  let q_snd := pullback.snd (reductionPoint E.aug) 𝒟_red.C_A.str ≫ e.hom
  have hq_comm : q_fst ≫ reductionPoint E.aug = q_snd ≫ 𝒟.C_A.str :=
    (pullback.condition (f := reductionPoint E.aug) (g := 𝒟_red.C_A.str)).trans
      ((congrArg (pullback.snd (reductionPoint E.aug) 𝒟_red.C_A.str ≫ ·) he_str.symm).trans
        (Category.assoc _ _ _).symm)
  let e_fib_hom : pullback (reductionPoint E.aug) 𝒟_red.C_A.str ⟶
      pullback (reductionPoint E.aug) 𝒟.C_A.str :=
    pullback.lift q_fst q_snd hq_comm
  let p_fst' := pullback.fst (reductionPoint E.aug) 𝒟.C_A.str
  let p_snd' := pullback.snd (reductionPoint E.aug) 𝒟.C_A.str ≫ e.inv
  have heinv : e.inv ≫ 𝒟_red.C_A.str = 𝒟.C_A.str :=
    (congrArg (e.inv ≫ ·) he_str.symm).trans
      (((Category.assoc e.inv e.hom 𝒟.C_A.str).symm.trans
        (congrArg (· ≫ 𝒟.C_A.str) e.inv_hom_id)).trans (Category.id_comp _))
  have hp_comm : p_fst' ≫ reductionPoint E.aug = p_snd' ≫ 𝒟_red.C_A.str :=
    (pullback.condition (f := reductionPoint E.aug) (g := 𝒟.C_A.str)).trans
      ((congrArg (pullback.snd (reductionPoint E.aug) 𝒟.C_A.str ≫ ·) heinv.symm).trans
        (Category.assoc _ _ _).symm)
  let e_fib_inv : pullback (reductionPoint E.aug) 𝒟.C_A.str ⟶
      pullback (reductionPoint E.aug) 𝒟_red.C_A.str :=
    pullback.lift p_fst' p_snd' hp_comm
  let e_fib : pullback (reductionPoint E.aug) 𝒟_red.C_A.str ≅
      pullback (reductionPoint E.aug) 𝒟.C_A.str :=
    { hom := e_fib_hom
      inv := e_fib_inv
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          exact pullback.lift_fst q_fst q_snd hq_comm
        · rw [Category.assoc, pullback.lift_snd]
          dsimp only [p_snd']
          rw [← Category.assoc, pullback.lift_snd]
          dsimp only [q_snd]
          rw [Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          exact pullback.lift_fst p_fst' p_snd' hp_comm
        · rw [Category.assoc, pullback.lift_snd]
          dsimp only [q_snd]
          rw [← Category.assoc, pullback.lift_snd]
          dsimp only [p_snd']
          rw [Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp] }
  let e_fib_scheme : (𝒟_red.C_A.fibre (reductionPoint E.aug)).toScheme ≅
      (𝒟.C_A.fibre (reductionPoint E.aug)).toScheme := e_fib
  have hpb_proj : 𝒟_red.C_A.str ≫ Spec.map (CommRingCat.ofHom E.proj.toRingHom) =
      pullback.snd (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) L.𝒟'.C_A.str ≫ L.𝒟'.C_A.str :=
    pullback.condition
  have hpb_lift : pullback.fst (reductionPoint E.aug) 𝒟_red.C_A.str ≫ reductionPoint E.aug' =
      (pullback.snd (reductionPoint E.aug) 𝒟_red.C_A.str ≫
        pullback.snd (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) L.𝒟'.C_A.str) ≫
        L.𝒟'.C_A.str :=
    (congrArg (_ ≫ ·) hred_eq.symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Spec.map (CommRingCat.ofHom E.proj.toRingHom))
          (pullback.condition (f := reductionPoint E.aug) (g := 𝒟_red.C_A.str))).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hpb_proj).trans (Category.assoc _ _ _).symm))))
  have hstr_L : L.𝒟'.redIso.hom ≫ C.str = pullback.fst (reductionPoint E.aug') L.𝒟'.C_A.str :=
    L.𝒟'.redIso_str
  have hstr_D : 𝒟.redIso.hom ≫ C.str = pullback.fst (reductionPoint E.aug) 𝒟.C_A.str :=
    𝒟.redIso_str
  have hf0 : e₀.hom ≫ pullback.fst (reductionPoint E.aug') L.𝒟'.C_A.str =
      pullback.fst (reductionPoint E.aug) 𝒟.C_A.str :=
    (congrArg (e₀.hom ≫ ·) hstr_L.symm).trans
      (((Category.assoc e₀.hom L.𝒟'.redIso.hom C.str).symm.trans
        (congrArg (· ≫ C.str) he₀_red)).trans hstr_D)
  have hfib_compat : e_fib_scheme.hom ≫ e₀.hom =
      pullback.lift
        (pullback.fst (reductionPoint E.aug) 𝒟_red.C_A.str)
        (pullback.snd (reductionPoint E.aug) 𝒟_red.C_A.str ≫
          pullback.snd (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) L.𝒟'.C_A.str)
        hpb_lift := by
    apply pullback.hom_ext
    · exact ((Category.assoc e_fib_scheme.hom e₀.hom _).trans
        ((congrArg (e_fib_scheme.hom ≫ ·) hf0).trans (pullback.lift_fst q_fst q_snd hq_comm))).trans
        (pullback.lift_fst _ _ hpb_lift).symm
    · exact ((Category.assoc e_fib_scheme.hom e₀.hom _).trans
        ((congrArg (e_fib_scheme.hom ≫ ·) he₀_snd).trans
          ((Category.assoc _ _ L.i).symm.trans
            ((congrArg (· ≫ L.i) (pullback.lift_snd q_fst q_snd hq_comm)).trans
              ((Category.assoc _ e.hom L.i).trans (congrArg (_ ≫ ·) he_i)))))).trans
        (pullback.lift_snd _ _ hpb_lift).symm
  have hred_iso_eq : 𝒟_red.redIso.hom =
      pullback.lift
        (pullback.fst (reductionPoint E.aug) 𝒟_red.C_A.str)
        (pullback.snd (reductionPoint E.aug) 𝒟_red.C_A.str ≫
          pullback.snd (Spec.map (CommRingCat.ofHom E.proj.toRingHom)) L.𝒟'.C_A.str)
        hpb_lift ≫ L.𝒟'.redIso.hom := rfl
  refine ⟨⟨e, he_cover, e_fib_scheme, pullback.lift_snd q_fst q_snd hq_comm, ?_⟩⟩
  exact ((congrArg (e_fib_scheme.hom ≫ ·) he₀_red.symm).trans
    ((Category.assoc e_fib_scheme.hom e₀.hom L.𝒟'.redIso.hom).symm.trans
      (congrArg (· ≫ L.𝒟'.redIso.hom) hfib_compat))).trans hred_iso_eq.symm

/-- Assemble a `CompatibleFormalSystem π` from a sequence of deformations over `TruncPoly k n`
and `LiftOfDeformation` witnesses between successive levels. -/
def CompatibleFormalSystem.ofFirstOrderLiftSeq {k : Type u} [Field k]
    {C D : SmoothCurve k} {π : CurveCover k C D}
    (𝒟 : ∀ n : ℕ, DeformationOver π (TruncPoly.aug (k := k) n))
    (hL : ∀ n : ℕ, ∃ L : LiftOfDeformation π (TruncPoly.smallExtension (k := k) n) (𝒟 n),
      L.𝒟' = 𝒟 (n + 1)) :
    CompatibleFormalSystem π where
  defAt := 𝒟
  compat n := by
    obtain ⟨L, hL'⟩ := hL n
    have hiso := DeformationOver.isomorphic_baseChange_of_lift L
    rw [hL'] at hiso
    exact hiso

end CompatibleFormalSystemFromLifts

end SimplyBranched.Deformation

