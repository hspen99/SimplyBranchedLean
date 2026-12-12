/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreCohomologyExact

/-!
# Special-Fibre Étale Cohomology: Wild-Inertia Equivariance

For a semistable model `M : SemistableModel p L H` with special fibre `X₀ = M.specialFibre` and any
commutative ring `Λ`, building on `SimplyBranched.Conductors.DDMM.SpecialFibreCohomologyExact` (which
re-exports `SpecialFibreCohomologyBase` and establishes the normalization exact sequence on `H¹` and
the `H²` pullback isomorphism), this module proves wild-inertia equivariance:
- `componentsH1Aut` and `componentsH1Aut_fixed_apply`
- `specialFibreH1ToComponents_equivariant`
- `graphH1ToSpecialFibre_equivariant`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.EtaleCohomology
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

section WildEquivariance

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

/-- `Λ`-linear pullback on `etaleH1`, typed directly over `etaleH1` to avoid
`instModuleEtaleH1` vs `instModuleEtaleConstSheafH` unification under dependent products. -/
def etaleH1Pullback {X Y : Scheme.{u}} (f : Y ⟶ X) (Λ : Type) [CommRing Λ] :
    etaleH1 X Λ →ₗ[Λ] etaleH1 Y Λ where
  toFun x := etaleHqPullback f Λ 1 x
  map_add' x y := (etaleHqPullback f Λ 1).map_add x y
  map_smul' r x := (etaleHqPullback f Λ 1).map_smul r x

lemma etaleH1Pullback_apply {X Y : Scheme.{u}} (f : Y ⟶ X) (Λ : Type) [CommRing Λ]
    (x : etaleH1 X Λ) :
    etaleH1Pullback f Λ x = etaleHqPullback f Λ 1 x := rfl

lemma etaleH1Pullback_eq_etaleH1AutOfIso {X : Scheme.{u}} (Λ : Type) [CommRing Λ]
    (h : X ≅ X) (x : etaleH1 X Λ) :
    etaleH1Pullback h.hom Λ x = etaleH1AutOfIso X Λ h x :=
  (etaleH1Pullback_apply h.hom Λ x).trans (etaleHqPullback_eq_etaleH1AutOfIso Λ h x)

/-- Abstract permutation-weighted linear endomorphism of a dependent product `∀ v, F v`
(isolates `LinearMap.pi`/`LinearMap.proj`/`Pi.module` checking from concrete cohomology types). -/
def piPermLinearMap {Λ : Type*} [CommRing Λ] {V : Type*} (F : V → Type*)
    [∀ v, AddCommGroup (F v)] [∀ v, Module Λ (F v)]
    (σ : V → V) (f : ∀ v, F (σ v) →ₗ[Λ] F v) :
    (∀ v, F v) →ₗ[Λ] (∀ v, F v) :=
  LinearMap.pi fun v => (f v).comp (LinearMap.proj (R := Λ) (φ := F) (σ v))

/-- Induced `Λ`-linear endomorphism of `∀ v, etaleH1 (C v) Λ` given by `M.action.compIso σ`. -/
def componentsH1Aut (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ : inertiaSubgroup p K L) :
    (∀ v : M.graph.V, etaleH1 (M.graph.C v).toScheme Λ) →ₗ[Λ]
      (∀ v : M.graph.V, etaleH1 (M.graph.C v).toScheme Λ) :=
  piPermLinearMap (fun v => etaleH1 (M.graph.C v).toScheme Λ) (M.graph.actionV.smul σ)
    (fun v => etaleH1Pullback (M.action.compIso σ v).hom Λ)

/-- At a fixed vertex `v` (`σ • v = v`), the `(v, v)`-component of `componentsH1Aut` agrees with
`etaleH1AutOfIso (M.graph.C v).toScheme Λ (M.graph.compAut σ v hv)`. -/
lemma componentsH1Aut_fixed_apply (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ : inertiaSubgroup p K L) (v : M.graph.V) (hv : M.graph.actionV.smul σ v = v)
    (α : ∀ w : M.graph.V, etaleH1 (M.graph.C w).toScheme Λ) :
    componentsH1Aut M Λ σ α v =
      etaleH1AutOfIso (M.graph.C v).toScheme Λ (M.graph.compAut σ v hv) (α v) := by
  have hgen : ∀ (w : M.graph.V) (hw : w = v) (f : (M.graph.C v).toScheme ⟶ (M.graph.C w).toScheme),
      etaleH1Pullback f Λ (α w) =
        etaleH1Pullback (f ≫ eqToHom (congrArg (fun u => (M.graph.C u).toScheme) hw)) Λ (α v) := by
    rintro w rfl f
    exact congrArg (fun g => etaleH1Pullback g Λ (α w)) (Category.comp_id f).symm
  have h1 := hgen (M.graph.actionV.smul σ v) hv (M.action.compIso σ v).hom
  have h2 := congrArg (fun g => etaleH1Pullback g Λ (α v)) (M.action.compIso_eq_compAut σ v hv)
  exact h1.trans (h2.trans (etaleH1Pullback_eq_etaleH1AutOfIso Λ (M.graph.compAut σ v hv) (α v)))

lemma smallEtalePullbackAbConstantIso_comp_hom_app {W Y Z : Scheme.{u}}
    (f : W ⟶ Y) (g : Y ⟶ Z) (fg : W ⟶ Z) (hfg : fg = f ≫ g) (A : AddCommGrpCat.{u + 1}) :
    (smallEtalePullbackAbComp' f g fg hfg).inv.app (etaleConstObj Z A) ≫
      (smallEtalePullbackAb f).map ((smallEtalePullbackAbConstantIso g).hom.app A :
        (smallEtalePullbackAb g).obj (etaleConstObj Z A) ⟶ etaleConstObj Y A) ≫
      ((smallEtalePullbackAbConstantIso f).hom.app A :
        (smallEtalePullbackAb f).obj (etaleConstObj Y A) ⟶ etaleConstObj W A) =
    ((smallEtalePullbackAbConstantIso fg).hom.app A :
      (smallEtalePullbackAb fg).obj (etaleConstObj Z A) ⟶ etaleConstObj W A) := by
  have h := congrArg (fun e => e.hom.app A) (smallEtalePullbackAbConstantIso_comp f g fg hfg)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Category.id_comp] at h
  apply (cancel_epi ((smallEtalePullbackAbComp' f g fg hfg).hom.app (etaleConstObj Z A))).mp
  rw [Iso.hom_inv_id_app_assoc]; exact h.symm

lemma etaleHqPullback_comp {W Y Z : Scheme.{u}} (f : W ⟶ Y) (g : Y ⟶ Z) (fg : W ⟶ Z)
    (hfg : fg = f ≫ g) (Λ : Type) [CommRing Λ] (q : ℕ)
    (x : Sheaf.H.{u + 1} (etaleConstSheaf Z Λ) q) :
    etaleHqPullback f Λ q (etaleHqPullback g Λ q x) = etaleHqPullback fg Λ q x := by
  let A : AddCommGrpCat.{u + 1} := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
  let ψg : (smallEtalePullbackAb g).obj (etaleConstObj Z A) ⟶ etaleConstObj Y A :=
    (smallEtalePullbackAbConstantIso g).hom.app A
  let ψf : (smallEtalePullbackAb f).obj (etaleConstObj Y A) ⟶ etaleConstObj W A :=
    (smallEtalePullbackAbConstantIso f).hom.app A
  exact (etaleHqPullback_apply f Λ q _).trans
    ((congrArg (etaleCohomologyPullback f ψf q) (etaleHqPullback_apply g Λ q x)).trans
      ((etaleCohomologyPullback_comp f g fg hfg ψg ψf q x).trans
        ((congrArg (fun φ => etaleCohomologyPullback fg φ q x)
          (smallEtalePullbackAbConstantIso_comp_hom_app f g fg hfg A)).trans
          (etaleHqPullback_apply fg Λ q x).symm)))

/-- **Right-square equivariance**: `specialFibreH1ToComponents M Λ` intertwines
`etaleH1AutOfIso M.specialFibre Λ (M.action.specialAut σ)` with `componentsH1Aut M Λ σ`. -/
theorem specialFibreH1ToComponents_equivariant (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ : inertiaSubgroup p K L) (x : etaleH1 M.specialFibre Λ) :
    componentsH1Aut M Λ σ (specialFibreH1ToComponents M Λ x) =
      specialFibreH1ToComponents M Λ
        (etaleH1AutOfIso M.specialFibre Λ (M.action.specialAut σ) x) := by
  funext v
  exact (etaleH1Pullback_apply (M.action.compIso σ v).hom Λ _).trans
    ((etaleHqPullback_comp (M.action.compIso σ v).hom (M.norm.ν_v (M.graph.actionV.smul σ v))
      (M.norm.ν_v v ≫ (M.action.specialAut σ).hom) (M.action.compIso_ν σ v).symm Λ 1 x).trans
      ((etaleHqPullback_comp (M.norm.ν_v v) (M.action.specialAut σ).hom
        (M.norm.ν_v v ≫ (M.action.specialAut σ).hom) rfl Λ 1 x).symm.trans
        (congrArg (etaleHqPullback (M.norm.ν_v v) Λ 1)
          (etaleHqPullback_eq_etaleH1AutOfIso Λ (M.action.specialAut σ) x))))

lemma smallEtalePushforwardAb_preservesBiproductsOfShape {X Y : Scheme.{u}} (f : X ⟶ Y)
    (ι : Type u) [Fintype ι] :
    PreservesBiproductsOfShape ι (smallEtalePushforwardAb f) := by
  have _ : PreservesLimitsOfSize.{0, 0} (smallEtalePushforwardAb f) :=
    (smallEtaleAdjunctionAb f).rightAdjoint_preservesLimits
  have _ : PreservesLimitsOfSize.{u, u} (smallEtalePushforwardAb f) :=
    (smallEtaleAdjunctionAb f).rightAdjoint_preservesLimits
  exact preservesBiproductsOfShape_of_preservesProductsOfShape (smallEtalePushforwardAb f)

lemma smallEtalePushforwardAb_mapBiproduct_π {X Y : Scheme.{u}} (f : X ⟶ Y)
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (G : ι → Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    [PreservesBiproductsOfShape ι (smallEtalePushforwardAb f)] (i : ι) :
    ((smallEtalePushforwardAb f).mapBiproduct G).hom ≫
        biproduct.π ((smallEtalePushforwardAb f).obj ∘ G) i =
      (smallEtalePushforwardAb f).map (biproduct.π G i) :=
  (congrArg (· ≫ biproduct.π ((smallEtalePushforwardAb f).obj ∘ G) i)
    ((smallEtalePushforwardAb f).mapBiproduct_hom G)).trans
    (biproduct.lift_π (fun j => (smallEtalePushforwardAb f).map (biproduct.π G j)) i)

abbrev normWildGV (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] :
    M.graph.V → Sheaf M.specialFibre.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  fun v => (smallEtalePushforwardAb (M.norm.ν_v v)).obj
    (etaleConstObj (M.graph.C v).toScheme (AddCommGrpCat.of (ULift.{u + 1, 0} Λ)))

abbrev normWildGE (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] :
    M.graph.E → Sheaf M.specialFibre.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  fun e => (smallEtalePushforwardAb (nodeClosedPoint M e)).obj
    (etaleConstObj (Spec (.of (residueAlgCl L))) (AddCommGrpCat.of (ULift.{u + 1, 0} Λ)))

abbrev normWildPsi1 (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ_I : inertiaSubgroup p K L) :
    (smallEtalePullbackAb (M.action.specialAut σ_I).hom).obj (normShortComplex M Λ).X₁ ⟶
      (normShortComplex M Λ).X₁ :=
  (smallEtalePullbackAbConstantIso (M.action.specialAut σ_I).hom).hom.app
    (AddCommGrpCat.of (ULift.{u + 1, 0} Λ))

def normWildEta2Comp (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ_I : inertiaSubgroup p K L) (v : M.graph.V) :
    ⨁ normWildGV M Λ ⟶
      (smallEtalePushforwardAb (M.action.specialAut σ_I).hom).obj (normWildGV M Λ v) :=
  let A := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
  biproduct.π (normWildGV M Λ) (M.graph.actionV.smul σ_I v) ≫
    (smallEtalePushforwardAb (M.norm.ν_v (M.graph.actionV.smul σ_I v))).map
      (constSheafPushforwardUnit (M.action.compIso σ_I v).hom A) ≫
    (smallEtalePushforwardAbComp' (M.action.compIso σ_I v).hom
      (M.norm.ν_v (M.graph.actionV.smul σ_I v))
      (M.norm.ν_v v ≫ (M.action.specialAut σ_I).hom)
      (M.action.compIso_ν σ_I v).symm).hom.app _ ≫
    (smallEtalePushforwardAbComp' (M.norm.ν_v v) (M.action.specialAut σ_I).hom
      (M.norm.ν_v v ≫ (M.action.specialAut σ_I).hom) rfl).inv.app _

def normWildEta2 (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ_I : inertiaSubgroup p K L) :
    ⨁ normWildGV M Λ ⟶
      (smallEtalePushforwardAb (M.action.specialAut σ_I).hom).obj (⨁ normWildGV M Λ) :=
  have _ := smallEtalePushforwardAb_preservesBiproductsOfShape (M.action.specialAut σ_I).hom M.graph.V
  biproduct.lift (normWildEta2Comp M Λ σ_I) ≫
    ((smallEtalePushforwardAb (M.action.specialAut σ_I).hom).mapBiproduct (normWildGV M Λ)).inv

def normWildPsi2 (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ_I : inertiaSubgroup p K L) :
    (smallEtalePullbackAb (M.action.specialAut σ_I).hom).obj (normShortComplex M Λ).X₂ ⟶
      (normShortComplex M Λ).X₂ :=
  ((smallEtaleAdjunctionAb (M.action.specialAut σ_I).hom).homEquiv
    (⨁ normWildGV M Λ) (⨁ normWildGV M Λ)).symm (normWildEta2 M Λ σ_I)

def normWildEta3Comp (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ_I : inertiaSubgroup p K L) (e : M.graph.E) :
    ⨁ normWildGE M Λ ⟶
      (smallEtalePushforwardAb (M.action.specialAut σ_I).hom).obj (normWildGE M Λ e) :=
  biproduct.π (normWildGE M Λ) (M.graph.actionE.smul σ_I e) ≫
    (smallEtalePushforwardAbComp' (nodeClosedPoint M e) (M.action.specialAut σ_I).hom
      (nodeClosedPoint M (M.graph.actionE.smul σ_I e))
      (nodeClosedPoint_comp_specialAut M σ_I e).symm).inv.app _

def normWildEta3 (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ_I : inertiaSubgroup p K L) :
    ⨁ normWildGE M Λ ⟶
      (smallEtalePushforwardAb (M.action.specialAut σ_I).hom).obj (⨁ normWildGE M Λ) :=
  have _ := smallEtalePushforwardAb_preservesBiproductsOfShape (M.action.specialAut σ_I).hom M.graph.E
  biproduct.lift (normWildEta3Comp M Λ σ_I) ≫
    ((smallEtalePushforwardAb (M.action.specialAut σ_I).hom).mapBiproduct (normWildGE M Λ)).inv

def normWildPsi3 (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ_I : inertiaSubgroup p K L) :
    (smallEtalePullbackAb (M.action.specialAut σ_I).hom).obj (normShortComplex M Λ).X₃ ⟶
      (normShortComplex M Λ).X₃ :=
  ((smallEtaleAdjunctionAb (M.action.specialAut σ_I).hom).homEquiv
    (⨁ normWildGE M Λ) (⨁ normWildGE M Λ)).symm (normWildEta3 M Λ σ_I)

lemma normWildEta2_π (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ_I : inertiaSubgroup p K L) (v : M.graph.V) :
    normWildEta2 M Λ σ_I ≫
        (smallEtalePushforwardAb (M.action.specialAut σ_I).hom).map
          (biproduct.π (normWildGV M Λ) v) =
      normWildEta2Comp M Λ σ_I v := by
  have _ := smallEtalePushforwardAb_preservesBiproductsOfShape (M.action.specialAut σ_I).hom M.graph.V
  exact (Category.assoc _ _ _).trans ((congrArg (biproduct.lift (normWildEta2Comp M Λ σ_I) ≫ ·)
    ((Iso.inv_comp_eq ((smallEtalePushforwardAb (M.action.specialAut σ_I).hom).mapBiproduct
      (normWildGV M Λ))).mpr
      (smallEtalePushforwardAb_mapBiproduct_π (M.action.specialAut σ_I).hom
        (normWildGV M Λ) v).symm)).trans (biproduct.lift_π (normWildEta2Comp M Λ σ_I) v))

lemma normWildEta3_π (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ_I : inertiaSubgroup p K L) (e : M.graph.E) :
    normWildEta3 M Λ σ_I ≫
        (smallEtalePushforwardAb (M.action.specialAut σ_I).hom).map
          (biproduct.π (normWildGE M Λ) e) =
      normWildEta3Comp M Λ σ_I e := by
  have _ := smallEtalePushforwardAb_preservesBiproductsOfShape (M.action.specialAut σ_I).hom M.graph.E
  exact (Category.assoc _ _ _).trans ((congrArg (biproduct.lift (normWildEta3Comp M Λ σ_I) ≫ ·)
    ((Iso.inv_comp_eq ((smallEtalePushforwardAb (M.action.specialAut σ_I).hom).mapBiproduct
      (normWildGE M Λ))).mpr
      (smallEtalePushforwardAb_mapBiproduct_π (M.action.specialAut σ_I).hom
        (normWildGE M Λ) e).symm)).trans (biproduct.lift_π (normWildEta3Comp M Λ σ_I) e))

lemma hom_ext_mapBiproduct {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {ι : Type*}
    (P : C ⥤ D) [P.PreservesZeroMorphisms] (G : ι → C) [HasBiproduct G]
    [PreservesBiproduct G P] {A : D} (f g : A ⟶ P.obj (⨁ G))
    (h : ∀ i : ι, f ≫ P.map (biproduct.π G i) = g ≫ P.map (biproduct.π G i)) : f = g := by
  apply (Iso.cancel_iso_hom_right f g (P.mapBiproduct G)).mp
  apply biproduct.hom_ext; intro i
  have hπ : (P.mapBiproduct G).hom ≫ biproduct.π (P.obj ∘ G) i = P.map (biproduct.π G i) :=
    (congrArg (· ≫ biproduct.π (P.obj ∘ G) i) (P.mapBiproduct_hom G)).trans
      (biproduct.lift_π (fun j => P.map (biproduct.π G j)) i)
  exact (Category.assoc f _ _).trans ((congrArg (f ≫ ·) hπ).trans
    ((h i).trans ((congrArg (g ≫ ·) hπ.symm).trans (Category.assoc g _ _).symm)))

lemma constSheafPushforwardUnit_square {W X Y Z : Scheme.{u}}
    (c : W ⟶ X) (ν' : X ⟶ Z) (ν : W ⟶ Y) (h : Y ⟶ Z)
    (hcomm : ν ≫ h = c ≫ ν') (A : AddCommGrpCat.{u + 1}) :
    constSheafPushforwardUnit ν' A ≫
        (smallEtalePushforwardAb ν').map (constSheafPushforwardUnit c A) ≫
        (smallEtalePushforwardAbComp' c ν' (ν ≫ h) hcomm).hom.app (etaleConstObj W A) ≫
        (smallEtalePushforwardAbComp' ν h (ν ≫ h) rfl).inv.app (etaleConstObj W A) =
      constSheafPushforwardUnit h A ≫
        (smallEtalePushforwardAb h).map (constSheafPushforwardUnit ν A) := by
  have h1 : constSheafPushforwardUnit ν' A ≫
        (smallEtalePushforwardAb ν').map (constSheafPushforwardUnit c A) ≫
        (smallEtalePushforwardAbComp' c ν' (ν ≫ h) hcomm).hom.app (etaleConstObj W A) ≫
        (smallEtalePushforwardAbComp' ν h (ν ≫ h) rfl).inv.app (etaleConstObj W A) =
      constSheafPushforwardUnit (ν ≫ h) A ≫
        (smallEtalePushforwardAbComp' ν h (ν ≫ h) rfl).inv.app (etaleConstObj W A) :=
    (congrArg (constSheafPushforwardUnit ν' A ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (constSheafPushforwardUnit_comp c ν' (ν ≫ h) hcomm A)))
  have h2 : constSheafPushforwardUnit h A ≫
        (smallEtalePushforwardAb h).map (constSheafPushforwardUnit ν A) =
      constSheafPushforwardUnit (ν ≫ h) A ≫
        (smallEtalePushforwardAbComp' ν h (ν ≫ h) rfl).inv.app (etaleConstObj W A) :=
    (Iso.eq_comp_inv ((smallEtalePushforwardAbComp' ν h (ν ≫ h) rfl).app
      (etaleConstObj W A))).mpr
      ((Category.assoc _ _ _).trans (constSheafPushforwardUnit_comp ν h (ν ≫ h) rfl A))
  exact h1.trans h2.symm

lemma smallEtalePushforwardAb_pentagon_branch {T W X Y Z : Scheme.{u}}
    (pt₀ : T ⟶ W) (c : W ⟶ X) (ν₀ : W ⟶ Y) (ν₁ : X ⟶ Z) (h : Y ⟶ Z)
    (ie : T ⟶ Y) (ie' : T ⟶ Z)
    (hν : ν₀ ≫ h = c ≫ ν₁) (hpt₀ : ie = pt₀ ≫ ν₀)
    (hpt₁ : ie' = (pt₀ ≫ c) ≫ ν₁) (hie : ie' = ie ≫ h)
    (A : AddCommGrpCat.{u + 1}) :
    (smallEtalePushforwardAb ν₁).map (constSheafPushforwardUnit (pt₀ ≫ c) A) ≫
        (smallEtalePushforwardAbComp' (pt₀ ≫ c) ν₁ ie' hpt₁).hom.app (etaleConstObj T A) ≫
        (smallEtalePushforwardAbComp' ie h ie' hie).inv.app (etaleConstObj T A) =
      (smallEtalePushforwardAb ν₁).map (constSheafPushforwardUnit c A) ≫
        (smallEtalePushforwardAbComp' c ν₁ (ν₀ ≫ h) hν).hom.app (etaleConstObj W A) ≫
        (smallEtalePushforwardAbComp' ν₀ h (ν₀ ≫ h) rfl).inv.app (etaleConstObj W A) ≫
        (smallEtalePushforwardAb h).map
          ((smallEtalePushforwardAb ν₀).map (constSheafPushforwardUnit pt₀ A) ≫
            (smallEtalePushforwardAbComp' pt₀ ν₀ ie hpt₀).hom.app (etaleConstObj T A)) := by
  have hpt_all : ie' = pt₀ ≫ (ν₀ ≫ h) := by
    rw [hpt₁, Category.assoc, ← hν]
  have hunit : constSheafPushforwardUnit (pt₀ ≫ c) A =
      constSheafPushforwardUnit c A ≫
        (smallEtalePushforwardAb c).map (constSheafPushforwardUnit pt₀ A) ≫
        (smallEtalePushforwardAbComp' pt₀ c (pt₀ ≫ c) rfl).hom.app (etaleConstObj T A) :=
    (constSheafPushforwardUnit_comp pt₀ c (pt₀ ≫ c) rfl A).symm
  have hnat : (smallEtalePushforwardAb ν₁).map
        ((smallEtalePushforwardAb c).map (constSheafPushforwardUnit pt₀ A)) ≫
        (smallEtalePushforwardAbComp' c ν₁ (ν₀ ≫ h) hν).hom.app
          ((smallEtalePushforwardAb pt₀).obj (etaleConstObj T A)) =
      (smallEtalePushforwardAbComp' c ν₁ (ν₀ ≫ h) hν).hom.app (etaleConstObj W A) ≫
        (smallEtalePushforwardAb (ν₀ ≫ h)).map (constSheafPushforwardUnit pt₀ A) := by
    have h1 := (smallEtalePushforwardAbComp' c ν₁ (ν₀ ≫ h) hν).hom.naturality
      (constSheafPushforwardUnit pt₀ A)
    dsimp only [Functor.comp_map, Functor.comp_obj] at h1
    exact h1
  have hnat2 : (smallEtalePushforwardAb (ν₀ ≫ h)).map (constSheafPushforwardUnit pt₀ A) ≫
        (smallEtalePushforwardAbComp' ν₀ h (ν₀ ≫ h) rfl).inv.app
          ((smallEtalePushforwardAb pt₀).obj (etaleConstObj T A)) =
      (smallEtalePushforwardAbComp' ν₀ h (ν₀ ≫ h) rfl).inv.app (etaleConstObj W A) ≫
        (smallEtalePushforwardAb h).map
          ((smallEtalePushforwardAb ν₀).map (constSheafPushforwardUnit pt₀ A)) := by
    have h2 := (smallEtalePushforwardAbComp' ν₀ h (ν₀ ≫ h) rfl).inv.naturality
      (constSheafPushforwardUnit pt₀ A)
    dsimp only [Functor.comp_map, Functor.comp_obj] at h2
    exact h2
  have hpent1 := smallEtalePushforwardAbComp'_assoc_app pt₀ c ν₁ (pt₀ ≫ c) rfl
    (ν₀ ≫ h) hν ie' hpt₁ hpt_all (etaleConstObj T A)
  have hpent2 := smallEtalePushforwardAbComp'_assoc_app pt₀ ν₀ h ie hpt₀
    (ν₀ ≫ h) rfl ie' hie hpt_all (etaleConstObj T A)
  have hpent2_inv :
      (smallEtalePushforwardAbComp' pt₀ (ν₀ ≫ h) ie' hpt_all).hom.app (etaleConstObj T A) ≫
        (smallEtalePushforwardAbComp' ie h ie' hie).inv.app (etaleConstObj T A) =
      (smallEtalePushforwardAbComp' ν₀ h (ν₀ ≫ h) rfl).inv.app
          ((smallEtalePushforwardAb pt₀).obj (etaleConstObj T A)) ≫
        (smallEtalePushforwardAb h).map
          ((smallEtalePushforwardAbComp' pt₀ ν₀ ie hpt₀).hom.app (etaleConstObj T A)) := by
    apply (Iso.comp_inv_eq ((smallEtalePushforwardAbComp' ie h ie' hie).app
      (etaleConstObj T A))).mpr
    dsimp only [Iso.app_hom]
    rw [Category.assoc, hpent2, Iso.inv_hom_id_app_assoc]
  rw [hunit, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  congr 1
  rw [← Category.assoc ((smallEtalePushforwardAb ν₁).map
      ((smallEtalePushforwardAbComp' pt₀ c (pt₀ ≫ c) rfl).hom.app (etaleConstObj T A))),
    hpent1, Category.assoc, hpent2_inv,
    ← Category.assoc ((smallEtalePushforwardAb ν₁).map _), hnat, Category.assoc,
    ← Category.assoc ((smallEtalePushforwardAb (ν₀ ≫ h)).map _), hnat2, Category.assoc,
    ← Functor.map_comp]

theorem normWild_comm₁₂ (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ_I : inertiaSubgroup p K L) :
    (smallEtalePullbackAb (M.action.specialAut σ_I).hom).map (normShortComplex M Λ).f ≫
        normWildPsi2 M Λ σ_I =
      normWildPsi1 M Λ σ_I ≫ (normShortComplex M Λ).f := by
  let h := M.action.specialAut σ_I; let P := smallEtalePushforwardAb h.hom
  let A := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
  let G_V := normWildGV M Λ; let S_f : etaleConstObj M.specialFibre A ⟶ ⨁ G_V := (normShortComplex M Λ).f
  have _ := smallEtalePushforwardAb_preservesBiproductsOfShape h.hom M.graph.V
  have hfπ : ∀ w : M.graph.V, S_f ≫ biproduct.π G_V w = constSheafPushforwardUnit (M.norm.ν_v w) A :=
    fun w => biproduct.lift_π (fun u => constSheafPushforwardUnit (M.norm.ν_v u) A) w
  have h₁₂_adj : S_f ≫ normWildEta2 M Λ σ_I = constSheafPushforwardUnit h.hom A ≫ P.map S_f :=
    hom_ext_mapBiproduct P G_V (S_f ≫ normWildEta2 M Λ σ_I)
      (constSheafPushforwardUnit h.hom A ≫ P.map S_f) fun v => by
      let v' := M.graph.actionV.smul σ_I v
      let β_v :=
        (smallEtalePushforwardAb (M.norm.ν_v v')).map
          (constSheafPushforwardUnit (M.action.compIso σ_I v).hom A) ≫
        (smallEtalePushforwardAbComp' (M.action.compIso σ_I v).hom (M.norm.ν_v v')
          (M.norm.ν_v v ≫ h.hom) (M.action.compIso_ν σ_I v).symm).hom.app
          (etaleConstObj (M.graph.C v).toScheme A) ≫
        (smallEtalePushforwardAbComp' (M.norm.ν_v v) h.hom (M.norm.ν_v v ≫ h.hom) rfl).inv.app
          (etaleConstObj (M.graph.C v).toScheme A)
      exact (Category.assoc S_f (normWildEta2 M Λ σ_I) (P.map (biproduct.π G_V v))).trans
        ((congrArg (S_f ≫ ·) (normWildEta2_π M Λ σ_I v)).trans
          ((Category.assoc S_f (biproduct.π G_V v') β_v).symm.trans
            ((congrArg (· ≫ β_v) (hfπ v')).trans
              ((constSheafPushforwardUnit_square (M.action.compIso σ_I v).hom (M.norm.ν_v v')
                  (M.norm.ν_v v) h.hom (M.action.compIso_ν σ_I v).symm A).trans
                ((congrArg (fun m => constSheafPushforwardUnit h.hom A ≫ P.map m)
                    (hfπ v).symm).trans
                  ((congrArg (constSheafPushforwardUnit h.hom A ≫ ·)
                      (P.map_comp S_f (biproduct.π G_V v))).trans
                    (Category.assoc (constSheafPushforwardUnit h.hom A)
                      (P.map S_f) (P.map (biproduct.π G_V v))).symm))))))
  apply ((smallEtaleAdjunctionAb h.hom).homEquiv (etaleConstObj M.specialFibre A) (⨁ G_V)).injective
  exact (((smallEtaleAdjunctionAb h.hom).homEquiv_naturality_left S_f (normWildPsi2 M Λ σ_I)).trans
    (congrArg (S_f ≫ ·) (((smallEtaleAdjunctionAb h.hom).homEquiv (⨁ G_V) (⨁ G_V)).apply_symm_apply
      (normWildEta2 M Λ σ_I)))).trans
    (h₁₂_adj.trans ((smallEtaleAdjunctionAb h.hom).homEquiv_naturality_right
      (normWildPsi1 M Λ σ_I) S_f).symm)

theorem normWild_branch (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ_I : inertiaSubgroup p K L) (e : M.graph.E)
    (v₀ v₁ : M.graph.V) (hv : v₁ = M.graph.actionV.smul σ_I v₀)
    (pt₀ : Spec (.of (residueAlgCl L)) ⟶ (M.graph.C v₀).toScheme)
    (pt₁ : Spec (.of (residueAlgCl L)) ⟶ (M.graph.C v₁).toScheme)
    (hpt₀ : nodeClosedPoint M e = pt₀ ≫ M.norm.ν_v v₀)
    (hpt₁ : nodeClosedPoint M (M.graph.actionE.smul σ_I e) = pt₁ ≫ M.norm.ν_v v₁)
    (hwild : pt₀ ≫ (M.action.compIso σ_I v₀).hom ≫
      eqToHom (congrArg (fun v => (M.graph.C v).toScheme) hv.symm) = pt₁) :
    let h := M.action.specialAut σ_I; let P := smallEtalePushforwardAb h.hom
    let A := AddCommGrpCat.of (ULift.{u + 1, 0} Λ); let e' := M.graph.actionE.smul σ_I e
    (biproduct.π (normWildGV M Λ) v₁ ≫
        (smallEtalePushforwardAb (M.norm.ν_v v₁)).map (constSheafPushforwardUnit pt₁ A) ≫
        (smallEtalePushforwardAbComp' pt₁ (M.norm.ν_v v₁) (nodeClosedPoint M e') hpt₁).hom.app
          (etaleConstObj (Spec (.of (residueAlgCl L))) A)) ≫
      (smallEtalePushforwardAbComp' (nodeClosedPoint M e) h.hom (nodeClosedPoint M e')
        (nodeClosedPoint_comp_specialAut M σ_I e).symm).inv.app
          (etaleConstObj (Spec (.of (residueAlgCl L))) A) =
    normWildEta2 M Λ σ_I ≫ P.map (biproduct.π (normWildGV M Λ) v₀ ≫
      (smallEtalePushforwardAb (M.norm.ν_v v₀)).map (constSheafPushforwardUnit pt₀ A) ≫
      (smallEtalePushforwardAbComp' pt₀ (M.norm.ν_v v₀) (nodeClosedPoint M e) hpt₀).hom.app
        (etaleConstObj (Spec (.of (residueAlgCl L))) A)) := by
  intro h P A e'
  subst hv; simp only [eqToHom_refl, Category.comp_id] at hwild; subst hwild
  let v' := M.graph.actionV.smul σ_I v₀
  let sk := Spec (.of (residueAlgCl L))
  let m₀ :=
    (smallEtalePushforwardAb (M.norm.ν_v v₀)).map (constSheafPushforwardUnit pt₀ A) ≫
      (smallEtalePushforwardAbComp' pt₀ (M.norm.ν_v v₀) (nodeClosedPoint M e) hpt₀).hom.app
        (etaleConstObj sk A)
  let a₁ := (smallEtalePushforwardAb (M.norm.ν_v v')).map
    (constSheafPushforwardUnit (M.action.compIso σ_I v₀).hom A)
  let a₂ := (smallEtalePushforwardAbComp' (M.action.compIso σ_I v₀).hom (M.norm.ν_v v')
    (M.norm.ν_v v₀ ≫ h.hom) (M.action.compIso_ν σ_I v₀).symm).hom.app
    (etaleConstObj (M.graph.C v₀).toScheme A)
  let a₃ := (smallEtalePushforwardAbComp' (M.norm.ν_v v₀) h.hom (M.norm.ν_v v₀ ≫ h.hom) rfl).inv.app
    (etaleConstObj (M.graph.C v₀).toScheme A)
  let β := a₁ ≫ a₂ ≫ a₃
  let u₁ := (smallEtalePushforwardAb (M.norm.ν_v v')).map
    (constSheafPushforwardUnit (pt₀ ≫ (M.action.compIso σ_I v₀).hom) A)
  let u₂ := (smallEtalePushforwardAbComp' (pt₀ ≫ (M.action.compIso σ_I v₀).hom)
    (M.norm.ν_v v') (nodeClosedPoint M e') hpt₁).hom.app (etaleConstObj sk A)
  let u₃ := (smallEtalePushforwardAbComp' (nodeClosedPoint M e) h.hom (nodeClosedPoint M e')
    (nodeClosedPoint_comp_specialAut M σ_I e).symm).inv.app (etaleConstObj sk A)
  have hinner : u₁ ≫ u₂ ≫ u₃ = a₁ ≫ a₂ ≫ a₃ ≫ P.map m₀ :=
    smallEtalePushforwardAb_pentagon_branch pt₀ (M.action.compIso σ_I v₀).hom
      (M.norm.ν_v v₀) (M.norm.ν_v v') h.hom (nodeClosedPoint M e) (nodeClosedPoint M e')
      (M.action.compIso_ν σ_I v₀).symm hpt₀ hpt₁ (nodeClosedPoint_comp_specialAut M σ_I e).symm A
  have hassoc1 : (biproduct.π (normWildGV M Λ) v' ≫ u₁ ≫ u₂) ≫ u₃ =
      biproduct.π (normWildGV M Λ) v' ≫ u₁ ≫ u₂ ≫ u₃ :=
    (Category.assoc (biproduct.π (normWildGV M Λ) v') (u₁ ≫ u₂) u₃).trans
      (congrArg (biproduct.π (normWildGV M Λ) v' ≫ ·) (Category.assoc u₁ u₂ u₃))
  have hassoc2 : a₁ ≫ a₂ ≫ a₃ ≫ P.map m₀ = β ≫ P.map m₀ :=
    (congrArg (a₁ ≫ ·) (Category.assoc a₂ a₃ (P.map m₀)).symm).trans
      (Category.assoc a₁ (a₂ ≫ a₃) (P.map m₀)).symm
  have hR : biproduct.π (normWildGV M Λ) v' ≫ (β ≫ P.map m₀) =
      normWildEta2 M Λ σ_I ≫ P.map (biproduct.π (normWildGV M Λ) v₀ ≫ m₀) :=
    (Category.assoc (biproduct.π (normWildGV M Λ) v') β (P.map m₀)).symm.trans
      ((congrArg (· ≫ P.map m₀) (normWildEta2_π M Λ σ_I v₀).symm).trans
        ((Category.assoc (normWildEta2 M Λ σ_I) (P.map (biproduct.π (normWildGV M Λ) v₀))
            (P.map m₀)).trans
          (congrArg (normWildEta2 M Λ σ_I ≫ ·)
            (P.map_comp (biproduct.π (normWildGV M Λ) v₀) m₀).symm)))
  exact hassoc1.trans ((congrArg (biproduct.π (normWildGV M Λ) v' ≫ ·)
    (hinner.trans hassoc2)).trans hR)

theorem normWild_comm₂₃ (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ : wildInertiaSubgroup p K L) :
    let σ_I := wildToInertia σ
    (smallEtalePullbackAb (M.action.specialAut σ_I).hom).map (normShortComplex M Λ).g ≫
        normWildPsi3 M Λ σ_I =
      normWildPsi2 M Λ σ_I ≫ (normShortComplex M Λ).g := by
  intro σ_I
  let h := M.action.specialAut σ_I; let P := smallEtalePushforwardAb h.hom
  let A := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
  let G_V := normWildGV M Λ; let G_E := normWildGE M Λ
  let S_g : ⨁ G_V ⟶ ⨁ G_E := (normShortComplex M Λ).g
  have _ := smallEtalePushforwardAb_preservesBiproductsOfShape h.hom M.graph.E
  have hSg : ∀ e₀ : M.graph.E, S_g ≫ biproduct.π G_E e₀ = normEvDst M A e₀ - normEvSrc M A e₀ :=
    fun e₀ => biproduct.lift_π (fun e₁ => normEvDst M A e₁ - normEvSrc M A e₁) e₀
  have h₂₃_adj : S_g ≫ normWildEta3 M Λ σ_I = normWildEta2 M Λ σ_I ≫ P.map S_g :=
    hom_ext_mapBiproduct P G_E (S_g ≫ normWildEta3 M Λ σ_I)
      (normWildEta2 M Λ σ_I ≫ P.map S_g) fun e => by
      let e' := M.graph.actionE.smul σ_I e
      let α_e := (smallEtalePushforwardAbComp' (nodeClosedPoint M e) h.hom
        (nodeClosedPoint M e') (nodeClosedPoint_comp_specialAut M σ_I e).symm).inv.app
        (etaleConstObj (Spec (.of (residueAlgCl L))) A)
      have hLHS : (S_g ≫ normWildEta3 M Λ σ_I) ≫ P.map (biproduct.π G_E e) =
          normEvDst M A e' ≫ α_e - normEvSrc M A e' ≫ α_e :=
        (Category.assoc S_g (normWildEta3 M Λ σ_I) (P.map (biproduct.π G_E e))).trans
          ((congrArg (S_g ≫ ·) (normWildEta3_π M Λ σ_I e)).trans
            ((Category.assoc S_g (biproduct.π G_E e') α_e).symm.trans
              ((congrArg (· ≫ α_e) (hSg e')).trans
                (Preadditive.sub_comp (normEvDst M A e') (normEvSrc M A e') α_e))))
      have hRHS : (normWildEta2 M Λ σ_I ≫ P.map S_g) ≫ P.map (biproduct.π G_E e) =
          normWildEta2 M Λ σ_I ≫ P.map (normEvDst M A e) -
            normWildEta2 M Λ σ_I ≫ P.map (normEvSrc M A e) :=
        (Category.assoc (normWildEta2 M Λ σ_I) (P.map S_g) (P.map (biproduct.π G_E e))).trans
          ((congrArg (normWildEta2 M Λ σ_I ≫ ·) (P.map_comp S_g (biproduct.π G_E e)).symm).trans
            ((congrArg (fun m => normWildEta2 M Λ σ_I ≫ P.map m) (hSg e)).trans
              ((congrArg (normWildEta2 M Λ σ_I ≫ ·)
                  (P.map_sub (f := normEvDst M A e) (g := normEvSrc M A e))).trans
                (Preadditive.comp_sub (normWildEta2 M Λ σ_I)
                  (P.map (normEvDst M A e)) (P.map (normEvSrc M A e))))))
      have hmid :
          normEvDst M A e' ≫ α_e - normEvSrc M A e' ≫ α_e =
            normWildEta2 M Λ σ_I ≫ P.map (normEvDst M A e) -
              normWildEta2 M Λ σ_I ≫ P.map (normEvSrc M A e) :=
        congrArg₂ (· - ·)
          (normWild_branch M Λ σ_I e (M.graph.dst e) (M.graph.dst e') (M.graph.dst_smul σ_I e)
            (pDstPoint M e) (pDstPoint M e') (pDstPoint_comp_ν M e).symm (pDstPoint_comp_ν M e').symm
            (pDstPoint_comp_compIso_wild M σ e))
          (normWild_branch M Λ σ_I e (M.graph.src e) (M.graph.src e') (M.graph.src_smul σ_I e)
            (pSrcPoint M e) (pSrcPoint M e') (pSrcPoint_comp_ν M e).symm (pSrcPoint_comp_ν M e').symm
            (pSrcPoint_comp_compIso_wild M σ e))
      exact hLHS.trans (hmid.trans hRHS.symm)
  apply ((smallEtaleAdjunctionAb h.hom).homEquiv (⨁ G_V) (⨁ G_E)).injective
  exact (((smallEtaleAdjunctionAb h.hom).homEquiv_naturality_left S_g (normWildPsi3 M Λ σ_I)).trans
    (congrArg (S_g ≫ ·) (((smallEtaleAdjunctionAb h.hom).homEquiv (⨁ G_E) (⨁ G_E)).apply_symm_apply
      (normWildEta3 M Λ σ_I)))).trans
    (h₂₃_adj.trans (((smallEtaleAdjunctionAb h.hom).homEquiv_naturality_right (normWildPsi2 M Λ σ_I) S_g).trans
      (congrArg (· ≫ P.map S_g) (((smallEtaleAdjunctionAb h.hom).homEquiv (⨁ G_V) (⨁ G_V)).apply_symm_apply
        (normWildEta2 M Λ σ_I)))).symm)

lemma smallEtalePullbackAb_counit_comp_pushforwardComp_inv {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (hfg : fg = f ≫ g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    let α := (smallEtalePushforwardAbComp' f g fg hfg).inv.app F
    (smallEtalePullbackAbComp' f g fg hfg).inv.app ((smallEtalePushforwardAb fg).obj F) ≫
      (smallEtalePullbackAb f).map
        (((smallEtaleAdjunctionAb g).homEquiv ((smallEtalePushforwardAb fg).obj F)
          ((smallEtalePushforwardAb f).obj F)).symm α) ≫
      smallEtaleCounit f F =
    smallEtaleCounit fg F := by
  intro α
  have hsymm : ((smallEtaleAdjunctionAb g).homEquiv ((smallEtalePushforwardAb fg).obj F)
        ((smallEtalePushforwardAb f).obj F)).symm α =
      (smallEtalePullbackAb g).map α ≫ smallEtaleCounit g ((smallEtalePushforwardAb f).obj F) :=
    (smallEtaleAdjunctionAb g).homEquiv_counit _ _ α
  have hinv_c : (smallEtalePullbackAbComp' f g fg hfg).inv.app
        ((smallEtalePushforwardAb g).obj ((smallEtalePushforwardAb f).obj F)) ≫
      (smallEtalePullbackAb f).map (smallEtaleCounit g ((smallEtalePushforwardAb f).obj F)) ≫
      smallEtaleCounit f F =
      (smallEtalePullbackAb fg).map ((smallEtalePushforwardAbComp' f g fg hfg).hom.app F) ≫
        smallEtaleCounit fg F :=
    smallEtalePullbackAbComp'_inv_counit f g fg hfg F
  have hnat_α := (smallEtalePullbackAbComp' f g fg hfg).inv.naturality α
  dsimp only [Functor.comp_map, Functor.comp_obj] at hnat_α
  rw [hsymm, Functor.map_comp, Category.assoc, ← Category.assoc, ← hnat_α,
    Category.assoc, hinv_c, ← Functor.map_comp_assoc]
  simp only [α, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

lemma sheafHIntegralPushforwardEquiv_pullback_of_comp {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) [IsIntegralHom f] [IsIntegralHom fg]
    (hfg : fg = f ≫ g) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    {B : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}}
    {B' : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (ψ : (smallEtalePullbackAb g).obj B ⟶ B')
    (π_f : B' ⟶ (smallEtalePushforwardAb f).obj F)
    (π_fg : B ⟶ (smallEtalePushforwardAb fg).obj F)
    (hcomm : ψ ≫ π_f = (smallEtalePullbackAb g).map π_fg ≫
      ((smallEtaleAdjunctionAb g).homEquiv ((smallEtalePushforwardAb fg).obj F)
        ((smallEtalePushforwardAb f).obj F)).symm
        ((smallEtalePushforwardAbComp' f g fg hfg).inv.app F))
    (q : ℕ) (y : Sheaf.H.{u + 1} B q) :
    sheafHIntegralPushforwardEquiv f F q
        (Sheaf.H.map.{u + 1} π_f q (etaleCohomologyPullback g ψ q y)) =
      sheafHIntegralPushforwardEquiv fg F q (Sheaf.H.map.{u + 1} π_fg q y) := by
  let α := (smallEtalePushforwardAbComp' f g fg hfg).inv.app F
  let α_adj := ((smallEtaleAdjunctionAb g).homEquiv ((smallEtalePushforwardAb fg).obj F)
    ((smallEtalePushforwardAb f).obj F)).symm α
  have hstep1 : Sheaf.H.map.{u + 1} π_f q (etaleCohomologyPullback g ψ q y) =
      etaleCohomologyPullback g α_adj q (Sheaf.H.map.{u + 1} π_fg q y) :=
    (etaleCohomologyPullback_comp_mk₀ g ψ π_f q y).trans
      ((congrArg (fun φ => etaleCohomologyPullback g φ q y) hcomm).trans
        (etaleCohomologyPullback_mk₀_comp g π_fg α_adj q y).symm)
  have hstep2 := etaleCohomologyPullback_comp f g fg hfg α_adj (smallEtaleCounit f F) q
    (Sheaf.H.map.{u + 1} π_fg q y)
  have hcou := smallEtalePullbackAb_counit_comp_pushforwardComp_inv f g fg hfg F
  exact (sheafHIntegralPushforwardEquiv_apply f F q _).trans
    ((congrArg (etaleCohomologyPullback f (smallEtaleCounit f F) q) hstep1).trans
      (hstep2.trans ((congrArg (fun φ => etaleCohomologyPullback fg φ q
        (Sheaf.H.map.{u + 1} π_fg q y)) hcou).trans
        (sheafHIntegralPushforwardEquiv_apply fg F q _).symm)))

theorem normWild_pull_H0 (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ_I : inertiaSubgroup p K L) (g : M.graph.E → Λ) :
    normX3H0Equiv M Λ
        (etaleCohomologyPullback (M.action.specialAut σ_I).hom (normWildPsi3 M Λ σ_I) 0
          ((normX3H0Equiv M Λ).symm g)) =
      fun e => g (M.graph.actionE.smul σ_I e) := by
  let h := M.action.specialAut σ_I; let P := smallEtalePushforwardAb h.hom; let Q := smallEtalePullbackAb h.hom
  let A := AddCommGrpCat.of (ULift.{u + 1, 0} Λ); let sk := Spec (.of (residueAlgCl L))
  let G_E := normWildGE M Λ; let y : Sheaf.H.{u + 1} (⨁ G_E) 0 := (normX3H0Equiv M Λ).symm g
  funext e; let e' := M.graph.actionE.smul σ_I e
  let α_e := (smallEtalePushforwardAbComp' (nodeClosedPoint M e) h.hom (nodeClosedPoint M e')
    (nodeClosedPoint_comp_specialAut M σ_I e).symm).inv.app (etaleConstObj sk A)
  have hcomp_π : normWildPsi3 M Λ σ_I ≫ biproduct.π G_E e =
      Q.map (biproduct.π G_E e') ≫ ((smallEtaleAdjunctionAb h.hom).homEquiv (G_E e') (G_E e)).symm α_e := by
    apply ((smallEtaleAdjunctionAb h.hom).homEquiv (⨁ G_E) (G_E e)).injective
    exact ((((smallEtaleAdjunctionAb h.hom).homEquiv_naturality_right (normWildPsi3 M Λ σ_I) (biproduct.π G_E e)).trans
      (congrArg (· ≫ P.map (biproduct.π G_E e))
        (((smallEtaleAdjunctionAb h.hom).homEquiv (⨁ G_E) (⨁ G_E)).apply_symm_apply
          (normWildEta3 M Λ σ_I)))).trans (normWildEta3_π M Λ σ_I e)).trans
      (((smallEtaleAdjunctionAb h.hom).homEquiv_naturality_left (biproduct.π G_E e') _).trans
        (congrArg (biproduct.π G_E e' ≫ ·)
          (((smallEtaleAdjunctionAb h.hom).homEquiv (G_E e') (G_E e)).apply_symm_apply α_e))).symm
  have hpull := sheafHIntegralPushforwardEquiv_pullback_of_comp (nodeClosedPoint M e) h.hom
    (nodeClosedPoint M e') (nodeClosedPoint_comp_specialAut M σ_I e).symm (etaleConstSheaf sk Λ)
    (normWildPsi3 M Λ σ_I) (biproduct.π G_E e) (biproduct.π G_E e') hcomp_π 0 y
  exact (normX3H0Equiv_apply M Λ _ e).trans
    ((congrArg (etaleH0ConnectedEquiv sk Λ) hpull).trans
      ((normX3H0Equiv_apply M Λ y e').symm.trans
        (congrFun ((normX3H0Equiv M Λ).apply_symm_apply g) e')))

lemma etaleHqPullback_normX1HqEquiv (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ_I : inertiaSubgroup p K L) (q : ℕ)
    (z : Sheaf.H.{u + 1} (normShortComplex M Λ).X₁ q) :
    etaleHqPullback (M.action.specialAut σ_I).hom Λ q (normX1HqEquiv M Λ q z) =
      normX1HqEquiv M Λ q
        (etaleCohomologyPullback (M.action.specialAut σ_I).hom (normWildPsi1 M Λ σ_I) q z) :=
  etaleHqPullback_apply (M.action.specialAut σ_I).hom Λ q (normX1HqEquiv M Λ q z)

/-- **Left-square wild-inertia equivariance**: for `σ : wildInertiaSubgroup p K L`
(`σ_I := wildToInertia σ`), `graphH1ToSpecialFibre M Λ` intertwines `graphH1Aut M Λ σ_I` with
`etaleH1AutOfIso M.specialFibre Λ (M.action.specialAut σ_I)`. -/
theorem graphH1ToSpecialFibre_equivariant (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (σ : wildInertiaSubgroup p K L) (x : graphH1 M Λ) :
    let σ_I := wildToInertia σ
    etaleH1AutOfIso M.specialFibre Λ (M.action.specialAut σ_I)
        (graphH1ToSpecialFibre M Λ x) =
      graphH1ToSpecialFibre M Λ (graphH1Aut M Λ σ_I x) := by
  intro σ_I; refine Submodule.Quotient.induction_on _ x fun g => ?_
  have hSE := normShortComplex_shortExact M Λ
  rw [graphH1Aut_mk, graphH1ToSpecialFibre_mk, graphH1ToSpecialFibre_mk]
  have hcomp_ext := etaleCohomologyPullback_comp_extClass (M.action.specialAut σ_I).hom hSE hSE
    (normWildPsi1 M Λ σ_I) (normWildPsi2 M Λ σ_I) (normWildPsi3 M Λ σ_I)
    (normWild_comm₁₂ M Λ σ_I) (normWild_comm₂₃ M Λ σ) 0 ((normX3H0Equiv M Λ).symm g)
  exact (etaleHqPullback_eq_etaleH1AutOfIso Λ (M.action.specialAut σ_I) _).symm.trans
    ((etaleHqPullback_normX1HqEquiv M Λ σ_I 1 _).trans
      (congrArg (normX1HqEquiv M Λ 1)
        (hcomp_ext.symm.trans (congrArg (·.comp hSE.extClass (zero_add 1))
          (((normX3H0Equiv M Λ).symm_apply_apply _).symm.trans
            (congrArg (normX3H0Equiv M Λ).symm (normWild_pull_H0 M Λ σ_I g)))))))

end WildEquivariance

end SimplyBranched.Conductors.DDMM
