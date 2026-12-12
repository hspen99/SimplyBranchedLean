/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ComponentTraceFixedPt
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilFormulaEtaleCohomologyCurve
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.JacobianDimension
public import StacksFrontier.CategoryTheory.Abelian.ExtMapFunctorial

/-!
# Étale `H¹` Rank, Projective Line Vanishing, and Automorphism Trace for Smooth Hyperelliptic Curves

Proves the two main theorems of the smooth-component trace pipeline:
1. `etaleH1_projectiveLine_vanishing`: for any `X ≅ ℙ¹_k` over an algebraically closed field `k`
   with `ℓ ≠ 0` in `k` and `n ≥ 1`, `etaleH1 X (ZMod (ℓ ^ n))` is free of finrank `0` and
   `Subsingleton`.
2. `smooth_hyperelliptic_etaleH1_rank_and_trace`: for a smooth hyperelliptic curve
   `π : C → ℙ¹_k` with model `y² = c·f(x)` over an algebraically closed field `k` of
   characteristic `p > 2`, `etaleH1 C (ZMod (ℓ ^ n))` is free and finite over `ZMod (ℓ ^ n)` of
   finrank `deg f + deg f % 2 - 2`, and any `p`-power-order automorphism `φ` over `ψ_A1` has trace
   `(|{α ∈ roots(f) | ψ_A1(α) = α}| + deg f % 2 - 2 : ZMod (ℓ ^ n))`.
3. `smooth_component_etaleH1_trace`: combined rank and trace theorem for `ℙ¹` and smooth
   hyperelliptic components.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open Stacks.EtaleCohomology Stacks.Kummer

universe u

/-! ## Section 1: Étale Cohomology Bridge (`etaleH1` vs `Stacks.EtaleCohomology`) -/

/-- Naturality of the constant-sheaf adjunction unit across any morphism between terminal objects. -/
private lemma constantSheafAdj_unit_comp_map {C : Type*} [Category C]
    (J : GrothendieckTopology C) (D : Type*) [Category D] [HasWeakSheafify J D]
    {T₁ T₂ : C} (hT₁ : IsTerminal T₁) (hT₂ : IsTerminal T₂) (g : T₂ ⟶ T₁) (A : D) :
    (constantSheafAdj J D hT₁).unit.app A ≫ ((constantSheaf J D).obj A).obj.map g.op =
      (constantSheafAdj J D hT₂).unit.app A := by
  have hunit : ∀ {T : C} (hT : IsTerminal T),
      (constantSheafAdj J D hT).unit.app A =
        (toSheafify J ((Functor.const Cᵒᵖ).obj A)).app (op T) := fun {T} hT => by
    simp [constantSheafAdj, constantPresheafAdj_unit_app, sheafificationAdjunction_unit_app]; rfl
  rw [hunit hT₁, hunit hT₂]
  have hnat := (toSheafify J ((Functor.const Cᵒᵖ).obj A)).naturality g.op
  change 𝟙 A ≫ (toSheafify J ((Functor.const Cᵒᵖ).obj A)).app (op T₂) =
    (toSheafify J ((Functor.const Cᵒᵖ).obj A)).app (op T₁) ≫
      ((constantSheaf J D).obj A).obj.map g.op at hnat
  rw [Category.id_comp] at hnat
  exact hnat.symm

/-- For an isomorphism `φ : X ≅ X`, `smallEtaleBaseChange φ.hom` is naturally isomorphic to
`etaleMap φ.inv`. -/
private def smallEtaleBaseChangeIsoEtaleMap {X : Scheme.{u}} (φ : X ≅ X) :
    Stacks.EtaleCohomology.smallEtaleBaseChange φ.hom ≅ etaleMap φ.inv :=
  NatIso.ofComponents
    (fun U =>
      { hom := MorphismProperty.Over.homMk (pullback.fst U.hom φ.hom)
          (by
            change pullback.fst U.hom φ.hom ≫ (U.hom ≫ φ.inv) = pullback.snd U.hom φ.hom
            rw [← Category.assoc, pullback.condition, Category.assoc, Iso.hom_inv_id, Category.comp_id])
        inv := MorphismProperty.Over.homMk
          (pullback.lift (𝟙 U.left) (U.hom ≫ φ.inv)
            ((Category.id_comp U.hom).trans
              ((Category.comp_id U.hom).symm.trans
                ((congrArg (U.hom ≫ ·) φ.inv_hom_id.symm).trans
                  (Category.assoc U.hom φ.inv φ.hom).symm))))
          (by dsimp [Stacks.EtaleCohomology.smallEtaleBaseChange]; exact pullback.lift_snd _ _ _)
        hom_inv_id := MorphismProperty.Over.Hom.ext (by
          change pullback.fst U.hom φ.hom ≫ pullback.lift (𝟙 U.left) (U.hom ≫ φ.inv) _ =
            𝟙 (pullback U.hom φ.hom)
          refine pullback.hom_ext ?_ ?_
          · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
              (Category.comp_id _))).trans (Category.id_comp _).symm
          · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
              (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.inv) pullback.condition).trans
                ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) φ.hom_inv_id).trans
                  (Category.comp_id _)))))))).trans (Category.id_comp _).symm)
        inv_hom_id := MorphismProperty.Over.Hom.ext (by
          dsimp
          exact pullback.lift_fst _ _ _) })
    (fun {U V} g => MorphismProperty.Over.Hom.ext (by
      dsimp [Stacks.EtaleCohomology.smallEtaleBaseChange, etaleMap, MorphismProperty.Over.pullback]
      exact pullback.lift_fst _ _ _))

set_option backward.isDefEq.respectTransparency false in
/-- `etaleConstSheafPullbackHom φ A ≫ etaleConstSheafPullbackInv φ A = 𝟙 _`. -/
private lemma etaleConstSheafPullbackHom_comp_inv {X : Scheme.{u}} (φ : X ≅ X) (A : Ab.{u + 1}) :
    etaleConstSheafPullbackHom φ A ≫ etaleConstSheafPullbackInv φ A = 𝟙 (etaleConstObj X A) := by
  let hT₀ := isTerminal_etaleTerminal X
  let cAdj₀ := constantSheafAdj X.smallEtaleTopology Ab.{u + 1} hT₀
  let constA := etaleConstObj X A
  apply (cAdj₀.homEquiv A constA).injective
  simp only [Adjunction.homEquiv_unit]
  have hcounit : ((etaleSheafEquiv φ).counitIso.hom.app constA).hom.app (op (etaleTerminal X)) =
      constA.obj.map ((etaleMapInvCompIso φ.symm).inv.app (etaleTerminal X)).op := by
    ext x; rfl
  have h1' : cAdj₀.unit.app A ≫ (etaleConstSheafPullbackHom φ A).hom.app (op (etaleTerminal X)) =
      cAdj₀.unit.app A ≫ constA.obj.map (hT₀.from ((etaleMap φ.hom).obj (etaleTerminal X))).op :=
    (cAdj₀.homEquiv A ((etaleSheafEquiv φ).functor.obj constA)).right_inv _
  have h2' : cAdj₀.unit.app A ≫ (etaleConstSheafPullbackHom φ.symm A).hom.app (op (etaleTerminal X)) =
      cAdj₀.unit.app A ≫ constA.obj.map (hT₀.from ((etaleMap φ.inv).obj (etaleTerminal X))).op :=
    (cAdj₀.homEquiv A ((etaleSheafEquiv φ.symm).functor.obj constA)).right_inv _
  change cAdj₀.unit.app A ≫ (etaleConstSheafPullbackHom φ A).hom.app (op (etaleTerminal X)) ≫
      (etaleConstSheafPullbackHom φ.symm A).hom.app (op ((etaleMap φ.hom).obj (etaleTerminal X))) ≫
      ((etaleSheafEquiv φ).counitIso.hom.app constA).hom.app (op (etaleTerminal X)) =
    cAdj₀.unit.app A ≫ 𝟙 _
  rw [Category.comp_id, ← Category.assoc, h1', Category.assoc]
  have hnat := (etaleConstSheafPullbackHom φ.symm A).hom.naturality
    (hT₀.from ((etaleMap φ.hom).obj (etaleTerminal X))).op
  change constA.obj.map (hT₀.from ((etaleMap φ.hom).obj (etaleTerminal X))).op ≫
      (etaleConstSheafPullbackHom φ.symm A).hom.app (op ((etaleMap φ.hom).obj (etaleTerminal X))) =
    (etaleConstSheafPullbackHom φ.symm A).hom.app (op (etaleTerminal X)) ≫
      constA.obj.map ((etaleMap φ.inv).map
        (hT₀.from ((etaleMap φ.hom).obj (etaleTerminal X)))).op at hnat
  rw [← Category.assoc (constA.obj.map _), hnat]
  simp only [← Category.assoc]
  erw [h2']
  simp only [Category.assoc]
  have hcomp_op :
      (hT₀.from ((etaleMap φ.inv).obj (etaleTerminal X))).op ≫
        ((etaleMap φ.inv).map (hT₀.from ((etaleMap φ.hom).obj (etaleTerminal X)))).op ≫
        ((etaleMapInvCompIso φ.symm).inv.app (etaleTerminal X)).op =
      (𝟙 (etaleTerminal X)).op := by
    rw [← op_comp, ← op_comp]
    exact congrArg Quiver.Hom.op (hT₀.hom_ext _ _)
  erw [hcounit, ← Functor.map_comp, ← Functor.map_comp, hcomp_op, op_id, constA.obj.map_id,
    Category.comp_id]

/-- Canonical natural isomorphism `φ⁻¹ ≅ (etaleSheafEquiv φ).functor` for an automorphism `φ : X ≅ X`. -/
private def etaleInverseImageIsoSheafEquiv {X : Scheme.{u}} (φ : X ≅ X) :
    etaleAbelianInverseImage.{u, 0} φ.hom ≅ (etaleSheafEquiv φ).functor :=
  let adj₁ := etaleAbelianInverseImageDirectImageAdj.{u, 0} φ.hom
  let eSite := smallEtaleBaseChangeIsoEtaleMap φ
  let eG : etaleAbelianDirectImage.{u, 0} φ.hom ≅ (etaleSheafEquiv φ).inverse :=
    Functor.sheafPushforwardContinuousIso eSite Ab.{u + 1} X.smallEtaleTopology X.smallEtaleTopology
  adj₁.leftAdjointUniq ((etaleSheafEquiv φ).toAdjunction.ofNatIsoRight eG.symm)

set_option backward.isDefEq.respectTransparency false in
/-- `etaleInverseImageIsoSheafEquiv φ` intertwines `etaleConstSheafPullbackInv φ A` with
`etaleAbelianInverseImageConstantIso φ.hom`. -/
private lemma etaleInverseImageIsoSheafEquiv_comp_inv {X : Scheme.{u}} (φ : X ≅ X) (A : Ab.{u + 1}) :
    (etaleInverseImageIsoSheafEquiv φ).hom.app (etaleConstObj X A) ≫ etaleConstSheafPullbackInv φ A =
      ((etaleAbelianInverseImageConstantIso.{u, 0} φ.hom).app A).hom := by
  let L₁ := etaleAbelianInverseImage.{u, 0} φ.hom
  let G₁ := etaleAbelianDirectImage.{u, 0} φ.hom
  let adj₁ : L₁ ⊣ G₁ := etaleAbelianInverseImageDirectImageAdj.{u, 0} φ.hom
  let L₂ := (etaleSheafEquiv φ).functor
  let G₂ := (etaleSheafEquiv φ).inverse
  let adj₂ : L₂ ⊣ G₂ := (etaleSheafEquiv φ).toAdjunction
  let eSite : Stacks.EtaleCohomology.smallEtaleBaseChange φ.hom ≅ etaleMap φ.inv :=
    smallEtaleBaseChangeIsoEtaleMap φ
  let eG : G₁ ≅ G₂ :=
    Functor.sheafPushforwardContinuousIso eSite Ab.{u + 1} X.smallEtaleTopology X.smallEtaleTopology
  let adj₂' : L₂ ⊣ G₁ := adj₂.ofNatIsoRight eG.symm
  let τ : L₁ ≅ L₂ := adj₁.leftAdjointUniq adj₂'
  change τ.hom.app (etaleConstObj X A) ≫ etaleConstSheafPullbackInv φ A = _
  have _ : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) :=
    (HasRingHomProperty.isMultiplicative RingHom.Etale.stableUnderComposition
      RingHom.Etale.containsIdentities :
        MorphismProperty.IsMultiplicative (@Etale : MorphismProperty Scheme.{u})).toContainsIdentities
  let T₁ : X.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X) (by infer_instance)
  let hT₁ : IsTerminal T₁ := MorphismProperty.Over.mkIdTerminal _ _
  let hGT₁ : IsTerminal ((Stacks.EtaleCohomology.smallEtaleBaseChange φ.hom).obj T₁) :=
    hT₁.isTerminalObj (Stacks.EtaleCohomology.smallEtaleBaseChange φ.hom)
  let cAdj₁ := constantSheafAdj X.smallEtaleTopology Ab.{u + 1} hT₁
  let hT₀ := isTerminal_etaleTerminal X
  let cAdj₀ := constantSheafAdj X.smallEtaleTopology Ab.{u + 1} hT₀
  let constA := etaleConstObj X A
  apply ((cAdj₁.comp adj₁).homEquiv A constA).injective
  have hrhs : (cAdj₁.comp adj₁).homEquiv A constA
      (((etaleAbelianInverseImageConstantIso.{u, 0} φ.hom).app A).hom) =
      (constantSheafAdj X.smallEtaleTopology Ab.{u + 1} hGT₁).unit.app A := by
    rw [Adjunction.homEquiv_unit]
    exact Adjunction.unit_leftAdjointUniq_hom_app (cAdj₁.comp adj₁)
      (constantSheafAdj X.smallEtaleTopology Ab.{u + 1} hGT₁) A
  rw [hrhs, Adjunction.homEquiv_unit]
  have hstep1 : adj₁.unit.app constA ≫ G₁.map (τ.hom.app constA ≫ etaleConstSheafPullbackInv φ A) =
      etaleConstSheafPullbackHom φ.symm A ≫ eG.inv.app constA := by
    rw [Functor.map_comp, ← Category.assoc,
      Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂' constA]
    change (adj₂.unit.app constA ≫ eG.inv.app (L₂.obj constA)) ≫
        G₁.map (etaleConstSheafPullbackInv φ A) = _
    rw [Category.assoc, ← eG.inv.naturality (etaleConstSheafPullbackInv φ A), ← Category.assoc]
    congr 1
    let f : constA ⟶ G₂.obj constA := etaleConstSheafPullbackHom φ.symm A
    change adj₂.unit.app constA ≫ G₂.map (L₂.map f ≫ adj₂.counit.app constA) = f
    have hnatf : adj₂.unit.app constA ≫ G₂.map (L₂.map f) = f ≫ adj₂.unit.app (G₂.obj constA) :=
      (adj₂.unit.naturality f).symm
    rw [Functor.map_comp, ← Category.assoc, hnatf, Category.assoc,
      adj₂.right_triangle_components, Category.comp_id]
  have hcomp_lhs : (cAdj₁.comp adj₁).unit.app A ≫
      ((G₁ ⋙ (sheafSections X.smallEtaleTopology Ab.{u + 1}).obj (op T₁)).map
        (τ.hom.app constA ≫ etaleConstSheafPullbackInv φ A)) =
      cAdj₁.unit.app A ≫ (etaleConstSheafPullbackHom φ.symm A ≫ eG.inv.app constA).hom.app (op T₁) := by
    change (cAdj₁.unit.app A ≫ (adj₁.unit.app constA).hom.app (op T₁)) ≫
        (G₁.map (τ.hom.app constA ≫ etaleConstSheafPullbackInv φ A)).hom.app (op T₁) = _
    rw [Category.assoc]
    congr 1
    exact congrArg (fun f : constA ⟶ G₁.obj constA => f.hom.app (op T₁)) hstep1
  rw [hcomp_lhs]
  have heG : (eG.inv.app constA).hom.app (op T₁) = constA.obj.map (eSite.hom.app T₁).op := by
    ext x; rfl
  let u₀ : A ⟶ constA.obj.obj (op (etaleTerminal X)) := cAdj₀.unit.app A
  let u₁ : A ⟶ constA.obj.obj (op T₁) := cAdj₁.unit.app A
  let p₁ : constA.obj.obj (op T₁) ⟶ constA.obj.obj (op ((etaleMap φ.inv).obj T₁)) :=
    (etaleConstSheafPullbackHom φ.symm A).hom.app (op T₁)
  let p₀ : constA.obj.obj (op (etaleTerminal X)) ⟶
      constA.obj.obj (op ((etaleMap φ.inv).obj (etaleTerminal X))) :=
    (etaleConstSheafPullbackHom φ.symm A).hom.app (op (etaleTerminal X))
  have hu01 : u₀ ≫ constA.obj.map (hT₀.from T₁).op = u₁ :=
    constantSheafAdj_unit_comp_map X.smallEtaleTopology Ab.{u + 1} hT₀ hT₁ (hT₀.from T₁) A
  have hnat : constA.obj.map (hT₀.from T₁).op ≫ p₁ =
      p₀ ≫ constA.obj.map ((etaleMap φ.inv).map (hT₀.from T₁)).op :=
    (etaleConstSheafPullbackHom φ.symm A).hom.naturality (hT₀.from T₁).op
  have h2 : u₀ ≫ p₀ =
      u₀ ≫ constA.obj.map (hT₀.from ((etaleMap φ.inv).obj (etaleTerminal X))).op :=
    (cAdj₀.homEquiv A ((etaleSheafEquiv φ.symm).functor.obj constA)).right_inv _
  calc cAdj₁.unit.app A ≫ (etaleConstSheafPullbackHom φ.symm A ≫ eG.inv.app constA).hom.app (op T₁)
      = u₁ ≫ p₁ ≫ constA.obj.map (eSite.hom.app T₁).op := by
          change cAdj₁.unit.app A ≫ (etaleConstSheafPullbackHom φ.symm A).hom.app (op T₁) ≫
              (eG.inv.app constA).hom.app (op T₁) = _
          rw [heG]
    _ = (u₀ ≫ constA.obj.map (hT₀.from T₁).op) ≫ p₁ ≫ constA.obj.map (eSite.hom.app T₁).op := by
          rw [hu01]
    _ = u₀ ≫ (constA.obj.map (hT₀.from T₁).op ≫ p₁) ≫ constA.obj.map (eSite.hom.app T₁).op := by
          rw [Category.assoc, ← Category.assoc (constA.obj.map (hT₀.from T₁).op)]
    _ = u₀ ≫ (p₀ ≫ constA.obj.map ((etaleMap φ.inv).map (hT₀.from T₁)).op) ≫
          constA.obj.map (eSite.hom.app T₁).op := by
          rw [hnat]
    _ = (u₀ ≫ p₀) ≫ constA.obj.map ((etaleMap φ.inv).map (hT₀.from T₁)).op ≫
          constA.obj.map (eSite.hom.app T₁).op := by
          rw [Category.assoc p₀, ← Category.assoc u₀]
    _ = (u₀ ≫ constA.obj.map (hT₀.from ((etaleMap φ.inv).obj (etaleTerminal X))).op) ≫
          constA.obj.map ((etaleMap φ.inv).map (hT₀.from T₁)).op ≫
          constA.obj.map (eSite.hom.app T₁).op := by
          rw [h2]
    _ = u₀ ≫ constA.obj.map ((eSite.hom.app T₁ ≫ (etaleMap φ.inv).map (hT₀.from T₁)) ≫
          hT₀.from ((etaleMap φ.inv).obj (etaleTerminal X))).op := by
          rw [Category.assoc u₀, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
    _ = (constantSheafAdj X.smallEtaleTopology Ab.{u + 1} hGT₁).unit.app A :=
          constantSheafAdj_unit_comp_map X.smallEtaleTopology Ab.{u + 1} hT₀ hGT₁ _ A

set_option backward.isDefEq.respectTransparency false in
/-- `etaleInverseImageIsoSheafEquiv φ` intertwines `etaleConstSheafPullbackHom φ A` with
`(etaleAbelianInverseImageConstantIso φ.hom).inv`. -/
private lemma etaleInverseImageIsoSheafEquiv_inv_comp {X : Scheme.{u}} (φ : X ≅ X) (A : Ab.{u + 1}) :
    ((etaleAbelianInverseImageConstantIso.{u, 0} φ.hom).app A).inv ≫
        (etaleInverseImageIsoSheafEquiv φ).hom.app (etaleConstObj X A) =
      etaleConstSheafPullbackHom φ A := by
  let L₁ := etaleAbelianInverseImage.{u, 0} φ.hom
  let L₂ := (etaleSheafEquiv φ).functor
  let τ : L₁ ≅ L₂ := etaleInverseImageIsoSheafEquiv φ
  let constA := etaleConstObj X A
  let isoA : L₁.obj constA ≅ constA := (etaleAbelianInverseImageConstantIso.{u, 0} φ.hom).app A
  have hinv : τ.hom.app constA ≫ etaleConstSheafPullbackInv φ A = isoA.hom :=
    etaleInverseImageIsoSheafEquiv_comp_inv φ A
  have hvu : etaleConstSheafPullbackInv φ A ≫ (isoA.inv ≫ τ.hom.app constA) = 𝟙 (L₂.obj constA) := by
    calc etaleConstSheafPullbackInv φ A ≫ (isoA.inv ≫ τ.hom.app constA)
        = (τ.inv.app constA ≫ τ.hom.app constA) ≫
            etaleConstSheafPullbackInv φ A ≫ (isoA.inv ≫ τ.hom.app constA) := by
            rw [Iso.inv_hom_id_app, Category.id_comp]
      _ = τ.inv.app constA ≫ (τ.hom.app constA ≫ etaleConstSheafPullbackInv φ A) ≫
            (isoA.inv ≫ τ.hom.app constA) := by
            simp only [Category.assoc]
      _ = τ.inv.app constA ≫ (isoA.hom ≫ isoA.inv) ≫ τ.hom.app constA := by
            rw [hinv]; simp only [Category.assoc]
      _ = τ.inv.app constA ≫ τ.hom.app constA := by
            rw [Iso.hom_inv_id, Category.id_comp]
      _ = 𝟙 (L₂.obj constA) := Iso.inv_hom_id_app τ constA
  calc isoA.inv ≫ τ.hom.app constA
      = 𝟙 constA ≫ (isoA.inv ≫ τ.hom.app constA) := (Category.id_comp _).symm
    _ = (etaleConstSheafPullbackHom φ A ≫ etaleConstSheafPullbackInv φ A) ≫
          (isoA.inv ≫ τ.hom.app constA) := by
          rw [etaleConstSheafPullbackHom_comp_inv φ A]
    _ = etaleConstSheafPullbackHom φ A ≫
          (etaleConstSheafPullbackInv φ A ≫ (isoA.inv ≫ τ.hom.app constA)) :=
          Category.assoc _ _ _
    _ = etaleConstSheafPullbackHom φ A ≫ 𝟙 (L₂.obj constA) := by rw [hvu]
    _ = etaleConstSheafPullbackHom φ A := Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- `etaleH1AutOfIso X R φ` agrees pointwise with `etaleConstantCohomologyPullback φ.hom R 1`. -/
theorem etaleH1AutOfIso_eq_etaleConstantCohomologyPullback {X : Scheme.{u}} (R : Type) [CommRing R]
    (φ : X ≅ X) (x : etaleH1 X R) :
    etaleH1AutOfIso X R φ x = etaleConstantCohomologyPullback φ.hom R 1 x := by
  let L₁ := etaleAbelianInverseImage.{u, 0} φ.hom
  let L₂ := (etaleSheafEquiv φ).functor
  let τ : L₁ ≅ L₂ := etaleInverseImageIsoSheafEquiv φ
  let A_Z : Ab.{u + 1} := AddCommGrpCat.of (ULift.{u + 1, 0} ℤ)
  let A_R : Ab.{u + 1} := AddCommGrpCat.of (ULift.{u + 1, 0} R)
  let constZ := etaleConstObj X A_Z
  let F := etaleConstObj X A_R
  let x' : Abelian.Ext.{u + 1} constZ F 1 := x
  have _ : EnoughInjectives (Sheaf X.smallEtaleTopology Ab.{u + 1}) :=
    CategoryTheory.IsGrothendieckAbelian.enoughInjectives
  have hkey := Stacks.ExtFunctorial.mk₀_comp_mapExactFunctor τ.hom constZ 1 x'
  change ((Abelian.Ext.mk₀.{u + 1} (etaleConstSheafPullbackHom φ A_Z)).comp
      (x'.mapExactFunctor L₂) (zero_add 1)).comp
      (Abelian.Ext.mk₀.{u + 1} (etaleConstSheafPullbackInv φ A_R)) (add_zero 1) =
    ((Abelian.Ext.mk₀.{u + 1} ((etaleAbelianInverseImageConstantIso.{u, 0} φ.hom).app A_Z).inv).comp
      (x'.mapExactFunctor L₁) (zero_add 1)).comp
      (Abelian.Ext.mk₀.{u + 1} ((etaleAbelianInverseImageConstantIso.{u, 0} φ.hom).app A_R).hom) (add_zero 1)
  rw [← etaleInverseImageIsoSheafEquiv_inv_comp φ A_Z,
    ← Abelian.Ext.mk₀_comp_mk₀_assoc,
    hkey,
    ← Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀, etaleInverseImageIsoSheafEquiv_comp_inv φ A_R]

set_option backward.isDefEq.respectTransparency false in
/-- On `Iso.refl X`, `etaleH1AutOfIso X R (Iso.refl X) = LinearMap.id`. -/
lemma etaleH1AutOfIso_refl {X : Scheme.{u}} (R : Type) [CommRing R] :
    etaleH1AutOfIso X R (Iso.refl X) = LinearMap.id := by
  let L₂ := (etaleSheafEquiv (Iso.refl X)).functor
  let eIdSite : etaleMap (𝟙 X) ≅ 𝟭 X.Etale :=
    NatIso.ofComponents
      (fun U => MorphismProperty.Over.isoMk (Iso.refl U.left) (by change 𝟙 U.left ≫ U.hom = U.hom ≫ 𝟙 X; simp))
      (fun _ => MorphismProperty.Over.Hom.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp; rfl))
  let τ : L₂ ≅ 𝟭 (Sheaf X.smallEtaleTopology Ab.{u + 1}) :=
    Functor.sheafPushforwardContinuousId' (eF'' := eIdSite) Ab.{u + 1} X.smallEtaleTopology
  have hhom : ∀ A : Ab.{u + 1}, etaleConstSheafPullbackHom (Iso.refl X) A ≫ τ.hom.app (etaleConstObj X A) =
      𝟙 (etaleConstObj X A) := by
    intro A
    let hT₀ := isTerminal_etaleTerminal X
    let cAdj₀ := constantSheafAdj X.smallEtaleTopology Ab.{u + 1} hT₀
    let constA := etaleConstObj X A
    apply (cAdj₀.homEquiv A constA).injective
    simp only [Adjunction.homEquiv_unit]
    let q : etaleTerminal X ⟶ (etaleMap (Iso.refl X).hom).obj (etaleTerminal X) :=
      eIdSite.inv.app (etaleTerminal X)
    have hτ : (τ.hom.app constA).hom.app (op (etaleTerminal X)) = constA.obj.map q.op := by
      ext x; rfl
    let u₀ : A ⟶ constA.obj.obj (op (etaleTerminal X)) := cAdj₀.unit.app A
    let p₀ : constA.obj.obj (op (etaleTerminal X)) ⟶
        constA.obj.obj (op ((etaleMap (Iso.refl X).hom).obj (etaleTerminal X))) :=
      (etaleConstSheafPullbackHom (Iso.refl X) A).hom.app (op (etaleTerminal X))
    have h1 : u₀ ≫ p₀ =
        u₀ ≫ constA.obj.map (hT₀.from ((etaleMap (Iso.refl X).hom).obj (etaleTerminal X))).op :=
      (cAdj₀.homEquiv A ((etaleSheafEquiv (Iso.refl X)).functor.obj constA)).right_inv _
    have hm : constA.obj.map (hT₀.from ((etaleMap (Iso.refl X).hom).obj (etaleTerminal X))).op ≫
        constA.obj.map q.op = 𝟙 (constA.obj.obj (op (etaleTerminal X))) := by
      have hmor : q ≫ hT₀.from ((etaleMap (Iso.refl X).hom).obj (etaleTerminal X)) =
          𝟙 (etaleTerminal X) := hT₀.hom_ext _ _
      rw [← Functor.map_comp, ← op_comp, hmor, op_id, constA.obj.map_id]
    change cAdj₀.unit.app A ≫ (etaleConstSheafPullbackHom (Iso.refl X) A).hom.app (op (etaleTerminal X)) ≫
        (τ.hom.app constA).hom.app (op (etaleTerminal X)) = cAdj₀.unit.app A ≫ 𝟙 _
    calc cAdj₀.unit.app A ≫ (etaleConstSheafPullbackHom (Iso.refl X) A).hom.app (op (etaleTerminal X)) ≫
          (τ.hom.app constA).hom.app (op (etaleTerminal X))
        = (u₀ ≫ p₀) ≫ constA.obj.map q.op := by
            rw [hτ]
            exact (Category.assoc u₀ p₀ (constA.obj.map q.op)).symm
      _ = (u₀ ≫ constA.obj.map (hT₀.from ((etaleMap (Iso.refl X).hom).obj (etaleTerminal X))).op) ≫
            constA.obj.map q.op := by rw [h1]
      _ = u₀ ≫ (constA.obj.map (hT₀.from ((etaleMap (Iso.refl X).hom).obj (etaleTerminal X))).op ≫
            constA.obj.map q.op) := Category.assoc _ _ _
      _ = u₀ ≫ 𝟙 (constA.obj.obj (op (etaleTerminal X))) := by rw [hm]
      _ = cAdj₀.unit.app A ≫ 𝟙 _ := rfl
  have hinv : ∀ A : Ab.{u + 1}, τ.inv.app (etaleConstObj X A) ≫ etaleConstSheafPullbackInv (Iso.refl X) A =
      𝟙 (etaleConstObj X A) := by
    intro A
    have h1 : etaleConstSheafPullbackHom (Iso.refl X) A = τ.inv.app (etaleConstObj X A) := by
      rw [← Category.comp_id (etaleConstSheafPullbackHom (Iso.refl X) A), ← Iso.hom_inv_id_app τ,
        ← Category.assoc, hhom A, Category.id_comp]
    rw [← h1, etaleConstSheafPullbackHom_comp_inv]
  have _ : EnoughInjectives (Sheaf X.smallEtaleTopology Ab.{u + 1}) :=
    CategoryTheory.IsGrothendieckAbelian.enoughInjectives
  ext x
  let A_Z : Ab.{u + 1} := AddCommGrpCat.of (ULift.{u + 1, 0} ℤ)
  let A_R : Ab.{u + 1} := AddCommGrpCat.of (ULift.{u + 1, 0} R)
  let constZ := etaleConstObj X A_Z
  let F := etaleConstObj X A_R
  let x' : Abelian.Ext.{u + 1} constZ F 1 := x
  have hkey := Stacks.ExtFunctorial.mk₀_comp_mapExactFunctor τ.hom constZ 1 x'
  rw [Stacks.ExtFunctorial.mapExactFunctor_id constZ 1 x'] at hkey
  change ((Abelian.Ext.mk₀.{u + 1} (etaleConstSheafPullbackHom (Iso.refl X) A_Z)).comp
      (x'.mapExactFunctor L₂) (zero_add 1)).comp
      (Abelian.Ext.mk₀.{u + 1} (etaleConstSheafPullbackInv (Iso.refl X) A_R)) (add_zero 1) = x'
  have h1 : etaleConstSheafPullbackInv (Iso.refl X) A_R = τ.hom.app F := by
    let t : L₂.obj F ⟶ F := τ.hom.app F
    let tinv : F ⟶ L₂.obj F := τ.inv.app F
    have ht : t ≫ tinv = 𝟙 (L₂.obj F) := Iso.hom_inv_id_app τ F
    have hinv' : tinv ≫ etaleConstSheafPullbackInv (Iso.refl X) A_R = 𝟙 F := hinv A_R
    calc etaleConstSheafPullbackInv (Iso.refl X) A_R
        = 𝟙 (L₂.obj F) ≫ etaleConstSheafPullbackInv (Iso.refl X) A_R := (Category.id_comp _).symm
      _ = (t ≫ tinv) ≫ etaleConstSheafPullbackInv (Iso.refl X) A_R := by rw [ht]
      _ = t ≫ (tinv ≫ etaleConstSheafPullbackInv (Iso.refl X) A_R) := Category.assoc _ _ _
      _ = t ≫ 𝟙 F := by rw [hinv']
      _ = t := Category.comp_id t
  rw [h1, Abelian.Ext.comp_assoc_of_third_deg_zero, ← hkey,
    Abelian.Ext.mk₀_comp_mk₀_assoc, hhom A_Z, Abelian.Ext.mk₀_id_comp]

/-- Any additive equivalence between `ZMod m`-modules is automatically `ZMod m`-linear. -/
def addEquivToZModLinearEquiv (m : ℕ)
    {M N : Type*} [AddCommGroup M] [Module (ZMod m) M]
    [AddCommGroup N] [Module (ZMod m) N]
    (e : M ≃+ N) : M ≃ₗ[ZMod m] N where
  toAddEquiv := e
  map_smul' c x := by
    change e (c • x) = c • e x
    rcases eq_or_ne m 0 with rfl | hm0
    · exact (congrArg e (Int.cast_smul_eq_zsmul (ZMod 0) c x)).trans
        ((map_zsmul e c x).trans (Int.cast_smul_eq_zsmul (ZMod 0) c (e x)).symm)
    · have _ : NeZero m := ⟨hm0⟩
      rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

open scoped CategoryTheory.MonObj in
/-- `etaleH1 C (ZMod (ℓ ^ n))` is additively (hence `ZMod (ℓ ^ n)`-linearly) isomorphic to
`Fin (2 * genus f) → ZMod (ℓ ^ n)` for any smooth proper curve `f : C ⟶ Spec k` over an
algebraically closed field `k` with `ℓ` invertible in `k`. -/
theorem etaleH1_linearEquiv_fin_two_mul_genus {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsCurve k f] [Smooth f] [IsProper f]
    (ℓ n : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) :
    Nonempty (etaleH1 C (ZMod (ℓ ^ n)) ≃ₗ[ZMod (ℓ ^ n)] (Fin (2 * genus f) → ZMod (ℓ ^ n))) := by
  have _ : IsIntegral C := (‹IsCurve k f›).toIsVariety.toIsIntegral
  have _ : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hn : IsUnit ((ℓ ^ n : ℕ) : k) := by exact_mod_cast hℓ.pow n
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isUnit hn
  have hn0 : ℓ ^ n ≠ 0 := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero
  have hdim : topologicalKrullDim C ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (f := f)).le
  have hX := Stacks.Kummer.isUnit_natCast_globalSections C (ℓ ^ n) f hn
  have hsurj := surjective_sheafH_map_powMap_zero.{u + 1, u, 0} C (n := ℓ ^ n)
    (exists_pow_eq_globalUnit C (ℓ ^ n) f (Nat.pos_of_ne_zero hn0))
  obtain ⟨J, hGrp, hAb, E, hJ⟩ :=
    Stacks.Zeta.exists_jacobian_data_abelianVarietyDimension_eq_genus f hdim
  let _ : GrpObj J := hGrp
  have _ : IsAbelianVariety k J := hAb
  have _ : IsCommMonObj J := Stacks.Groupoids.isCommMonObj_of_isAbelianVariety J
  let e := (Stacks.Groupoids.nonempty_torsionBy_addEquiv_of_isUnit k J (ℓ ^ n) hn).some
  let Φ0 : Sheaf.H.{u + 1} (etaleConstantSheaf.{u, 0} C (ZMod (ℓ ^ n))) 1 ≃+
      (Fin (2 * Stacks.Groupoids.abelianVarietyDimension J) → ZMod (ℓ ^ n)) :=
    (sheafHRootsOfUnityConstantAddEquiv f hζ hn0 1).trans
      ((h1RootsOfUnityAddEquivPicardTorsion.{u + 1, 0, u} C (ℓ ^ n) hn0 hX hsurj).trans
        ((Stacks.AbelianGroup.torsionByNatCastPowEquiv _ ℓ n).trans
          ((AlgebraicGeometry.CurveGraph.picardDegreeZeroTorsionEquiv f hdim ℓ n).symm.trans
            ((Stacks.AbelianGroup.torsionAddEquiv E ((ℓ ^ n : ℕ) : ℤ)).symm.trans e))))
  let eFin : (Fin (2 * Stacks.Groupoids.abelianVarietyDimension J) → ZMod (ℓ ^ n)) ≃+
      (Fin (2 * genus f) → ZMod (ℓ ^ n)) :=
    { toEquiv := Equiv.piCongrLeft' (fun _ => ZMod (ℓ ^ n)) (finCongr (by rw [hJ]))
      map_add' := fun _ _ => rfl }
  let eId : etaleH1 C (ZMod (ℓ ^ n)) ≃+
      Sheaf.H.{u + 1} (etaleConstantSheaf.{u, 0} C (ZMod (ℓ ^ n))) 1 := AddEquiv.refl _
  let Φ : etaleH1 C (ZMod (ℓ ^ n)) ≃+ (Fin (2 * genus f) → ZMod (ℓ ^ n)) :=
    eId.trans (Φ0.trans eFin)
  exact ⟨addEquivToZModLinearEquiv (ℓ ^ n) Φ⟩

/-! ## Section 2: Projective Line Vanishing (`etaleH1_projectiveLine_vanishing`) -/

/-- For any scheme `X ≅ ℙ¹_k` over an algebraically closed field `k` with `(ℓ : k) ≠ 0` and
`n ≥ 1`, `etaleH1 X (ZMod (ℓ ^ n))` is free of finrank `0` and `Subsingleton`. -/
theorem etaleH1_projectiveLine_vanishing (ℓ : ℕ) [Fact ℓ.Prime]
    (k : Type u) [Field k] [IsAlgClosed k] (hkℓ : (ℓ : k) ≠ 0)
    (n : ℕ) (hn : 1 ≤ n)
    (X : Scheme.{u}) (hX : Nonempty (X ≅ (projectiveLine k).toScheme)) :
    Module.Free (ZMod (ℓ ^ n)) (etaleH1 X (ZMod (ℓ ^ n))) ∧
    Module.finrank (ZMod (ℓ ^ n)) (etaleH1 X (ZMod (ℓ ^ n))) = 0 ∧
    Subsingleton (etaleH1 X (ZMod (ℓ ^ n))) := by
  obtain ⟨e⟩ := hX
  let fX : X ⟶ Spec (.of k) := e.hom ≫ (projectiveLine k).str
  have hsm1 : SmoothOfRelativeDimension 1 fX := by
    have _ : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{u} 1) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension.{u} 1)
      e.hom (projectiveLine k).str).mpr (projectiveLine k).smoothRelDim
  have hgc : GeometricallyConnected fX := by
    have _ : MorphismProperty.RespectsIso (@GeometricallyConnected.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact (MorphismProperty.cancel_left_of_respectsIso (@GeometricallyConnected.{u})
      e.hom (projectiveLine k).str).mpr (projectiveLine k).geometricallyConnected
  have _ : IsProper (projectiveLine k).str := (projectiveLine k).proper
  have hprop : IsProper fX := IsProper.instCompScheme e.hom (projectiveLine k).str
  let CX : SmoothCurve k :=
    { toScheme := X
      str := fX
      smoothRelDim := hsm1
      proper := hprop
      geometricallyConnected := hgc }
  have _ : IsCurve k fX := smoothCurve_isCurve CX
  have _ : SmoothOfRelativeDimension 1 fX := hsm1
  have _ : Smooth fX := SmoothOfRelativeDimension.smooth 1 fX
  have _ : IsProper fX := hprop
  have hpb : IsPullback e.hom fX (projectiveLine k).str
      (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    rw [show Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) by simp]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]⟩
  have hgen : genus fX = 0 :=
    (genus_baseChange k k e.hom fX (projectiveLine k).str hpb).trans (genus_projectiveLine k)
  obtain ⟨E⟩ := etaleH1_linearEquiv_fin_two_mul_genus fX ℓ n (Ne.isUnit hkℓ)
  have hpow_gt : 1 < ℓ ^ n := one_lt_pow₀ (Fact.out : ℓ.Prime).one_lt (by omega)
  have _ : Nontrivial (ZMod (ℓ ^ n)) := ZMod.nontrivial_iff.mpr (by omega)
  have hfree : Module.Free (ZMod (ℓ ^ n)) (etaleH1 X (ZMod (ℓ ^ n))) :=
    Module.Free.of_equiv E.symm
  have hfin : Module.finrank (ZMod (ℓ ^ n)) (etaleH1 X (ZMod (ℓ ^ n))) = 0 := by
    rw [LinearEquiv.finrank_eq E, Module.finrank_fin_fun, hgen, mul_zero]
  have hsub : Subsingleton (etaleH1 X (ZMod (ℓ ^ n))) := by
    refine ⟨fun a b => E.injective ?_⟩
    funext i
    exact Fin.elim0 (finCongr (by rw [hgen, mul_zero]) i)
  exact ⟨hfree, hfin, hsub⟩

/-! ## Section 3: Main Rank and Trace Theorem (`smooth_hyperelliptic_etaleH1_rank_and_trace`) -/

/-- **Main smooth-component rank and trace theorem**:
For a smooth hyperelliptic curve `π : C → ℙ¹_k` (`y² = c·f(x)`) over an algebraically closed field
`k` of characteristic `p > 2` with `(ℓ : k) ≠ 0` and `n ≥ 1`:
- `etaleH1 C (ZMod (ℓ ^ n))` is free and finite over `ZMod (ℓ ^ n)` of finrank `deg f + deg f % 2 - 2`;
- any `p`-power-order `k`-automorphism `φ` covering `ψ` with affine restriction `ψ_A1` has trace
  `(|{α ∈ roots(f) | eval α (ψ_A1 X) = α}| + deg f % 2 - 2 : ZMod (ℓ ^ n))`. -/
theorem smooth_hyperelliptic_etaleH1_rank_and_trace (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hp : 2 < p)
    (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (hkℓ : (ℓ : k) ≠ 0)
    (n : ℕ) (hn : 1 ≤ n)
    (C : SmoothCurve k) (π : CurveCover k C (projectiveLine k))
    (c : k) (f : Polynomial k) (hmodel : IsHyperellipticAffineModel π c f) :
    Module.Free (ZMod (ℓ ^ n)) (etaleH1 C.toScheme (ZMod (ℓ ^ n))) ∧
    Module.Finite (ZMod (ℓ ^ n)) (etaleH1 C.toScheme (ZMod (ℓ ^ n))) ∧
    Module.finrank (ZMod (ℓ ^ n)) (etaleH1 C.toScheme (ZMod (ℓ ^ n))) =
      f.natDegree + f.natDegree % 2 - 2 ∧
    (∀ (φ : C.toScheme ≅ C.toScheme)
      (ψ : (projectiveLine k).toScheme ≅ (projectiveLine k).toScheme)
      (ψ_A1 : Polynomial k ≃ₐ[k] Polynomial k),
      φ.hom ≫ C.str = C.str →
      ψ.hom ≫ (projectiveLine k).str = (projectiveLine k).str →
      φ.hom ≫ π.toHom = π.toHom ≫ ψ.hom →
      ((A1Open (Spec (.of k))).ι ≫ ψ.hom =
        (A1SpecIso k).hom ≫ Spec.map (CommRingCat.ofHom ψ_A1.toRingHom) ≫
          (A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι) →
      (∃ m : ℕ, (isoPow φ (p ^ m)).hom = 𝟙 C.toScheme) →
      LinearMap.trace (ZMod (ℓ ^ n)) (etaleH1 C.toScheme (ZMod (ℓ ^ n)))
        (etaleH1AutOfIso C.toScheme (ZMod (ℓ ^ n)) φ) =
        (((Nat.card { α : k // α ∈ f.aroots k ∧ Polynomial.eval α (ψ_A1 Polynomial.X) = α } : ℤ) +
          (f.natDegree % 2 : ℤ) - 2 : ℤ) : ZMod (ℓ ^ n))) := by
  have _ : IsCurve k C.str := smoothCurve_isCurve C
  have _ : Smooth C.str := SmoothOfRelativeDimension.smooth 1 C.str
  have _ : IsProper C.str := C.proper
  have h2 : (2 : k) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hℓ : IsUnit (ℓ : k) := Ne.isUnit hkℓ
  have hpow_gt : 1 < ℓ ^ n := one_lt_pow₀ (Fact.out : ℓ.Prime).one_lt (by omega)
  have _ : Nontrivial (ZMod (ℓ ^ n)) := ZMod.nontrivial_iff.mpr (by omega)
  obtain ⟨E⟩ := etaleH1_linearEquiv_fin_two_mul_genus C.str ℓ n hℓ
  have hfree : Module.Free (ZMod (ℓ ^ n)) (etaleH1 C.toScheme (ZMod (ℓ ^ n))) :=
    Module.Free.of_equiv E.symm
  have hfinite : Module.Finite (ZMod (ℓ ^ n)) (etaleH1 C.toScheme (ZMod (ℓ ^ n))) :=
    Module.Finite.equiv E.symm
  have h2g : 2 * genus C.str = f.natDegree + f.natDegree % 2 - 2 :=
    hyperelliptic_two_mul_genus_eq h2 π c f hmodel
  have hrank : Module.finrank (ZMod (ℓ ^ n)) (etaleH1 C.toScheme (ZMod (ℓ ^ n))) =
      f.natDegree + f.natDegree % 2 - 2 := by
    rw [LinearEquiv.finrank_eq E, Module.finrank_fin_fun, h2g]
  refine ⟨hfree, hfinite, hrank, ?_⟩
  intro φ ψ ψ_A1 hφ_over hψ_over hcomm hψ_A1 hp_ord
  obtain ⟨b, hψ_X⟩ := algEquiv_poly_translation_of_pPow_order π c f hmodel φ ψ ψ_A1 hcomm hψ_A1 hp_ord
  by_cases hb : b = 0
  · -- Case `b = 0`: `φ = id`, trace = `finrank = deg f + deg f % 2 - 2`.
    have hψ_id : ψ_A1 Polynomial.X = Polynomial.X := by simpa [hb] using hψ_X
    have hφ_id : φ.hom = 𝟙 C.toScheme :=
      hyperelliptic_aut_eq_id_of_b_eq_zero hp π c f hmodel φ ψ ψ_A1 hφ_over hcomm hψ_A1 hp_ord hψ_id
    have hφ_refl : φ = Iso.refl C.toScheme := Iso.ext hφ_id
    rw [hφ_refl, etaleH1AutOfIso_refl, LinearMap.trace_id, hrank]
    -- Compute `Nat.card {α ∈ f.aroots k | eval α X = α} = f.natDegree`.
    obtain ⟨-, hf_monic, hf_sep, hf_deg1, -⟩ := hmodel
    have hcard : Nat.card { α : k // α ∈ f.aroots k ∧ Polynomial.eval α (ψ_A1 Polynomial.X) = α } =
        f.natDegree := by
      classical
      have heq_set : { α : k // α ∈ f.aroots k ∧ Polynomial.eval α (ψ_A1 Polynomial.X) = α } ≃
          (f.aroots k).toFinset :=
        { toFun := fun ⟨α, hα, _⟩ => ⟨α, Multiset.mem_toFinset.mpr hα⟩
          invFun := fun ⟨α, hα⟩ => ⟨α, Multiset.mem_toFinset.mp hα, by simp [hψ_id]⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Nat.card_congr heq_set, Nat.card_eq_fintype_card, Fintype.card_coe]
      have hnodup : (f.aroots k).Nodup := by
        have : f.aroots k = f.roots := by simp [Polynomial.aroots]
        rw [this]
        exact Polynomial.nodup_roots hf_sep
      rw [Multiset.toFinset_card_of_nodup hnodup,
        IsAlgClosed.card_aroots_eq_natDegree_of_isUnit_leadingCoeff (p := f)
          (by rw [hf_monic.leadingCoeff]; exact isUnit_one)]
    rw [hcard]
    have hge2 : 2 ≤ f.natDegree + f.natDegree % 2 := by omega
    have hcast : ((f.natDegree + f.natDegree % 2 - 2 : ℕ) : ℤ) =
        (f.natDegree : ℤ) + (f.natDegree % 2 : ℤ) - 2 := by
      omega
    rw [← Int.cast_natCast (R := ZMod (ℓ ^ n)), hcast]
  · -- Case `b ≠ 0`: RHS root count is `0`; use Weil trace formula + `V(φ) = 4 - deg f % 2`.
    have hempty : IsEmpty { α : k // α ∈ f.aroots k ∧ Polynomial.eval α (ψ_A1 Polynomial.X) = α } :=
      ⟨fun ⟨α, _, hα⟩ => by
        rw [hψ_X, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hα
        exact hb (by linear_combination hα)⟩
    rw [Nat.card_of_isEmpty, Int.ofNat_zero, zero_add]
    -- Identify trace of `etaleH1AutOfIso` with trace of `etaleConstantCohomologyPullback`.
    have htrace_eq : LinearMap.trace (ZMod (ℓ ^ n)) (etaleH1 C.toScheme (ZMod (ℓ ^ n)))
        (etaleH1AutOfIso C.toScheme (ZMod (ℓ ^ n)) φ) =
        LinearMap.trace (ZMod (ℓ ^ n))
          (Sheaf.H.{u + 1} (etaleConstantSheaf.{u, 0} C.toScheme (ZMod (ℓ ^ n))) 1)
          ((etaleConstantCohomologyPullback φ.hom (ZMod (ℓ ^ n)) 1).toZModLinearMap (ℓ ^ n)) := by
      have hlin : (etaleH1AutOfIso C.toScheme (ZMod (ℓ ^ n)) φ).toAddMonoidHom.toZModLinearMap (ℓ ^ n) =
          etaleH1AutOfIso C.toScheme (ZMod (ℓ ^ n)) φ := LinearMap.ext fun _ => rfl
      rw [← hlin]
      let eId : etaleH1 C.toScheme (ZMod (ℓ ^ n)) ≃+
          Sheaf.H.{u + 1} (etaleConstantSheaf.{u, 0} C.toScheme (ZMod (ℓ ^ n))) 1 := AddEquiv.refl _
      exact Stacks.EtaleCohomology.trace_toZModLinearMap_eq_of_addEquiv eId
        (etaleH1AutOfIso C.toScheme (ZMod (ℓ ^ n)) φ).toAddMonoidHom
        (etaleConstantCohomologyPullback φ.hom (ZMod (ℓ ^ n)) 1)
        (etaleH1AutOfIso_eq_etaleConstantCohomologyPullback (ZMod (ℓ ^ n)) φ)
    rw [htrace_eq]
    -- Apply Weil's trace formula modulo `ℓ ^ n`.
    have hweil := (sum_trace_etaleConstantCohomologyPullback_eq_fixedPointIntersection
      C.str φ.hom hφ_over ℓ hℓ n).2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      at hweil
    have hn_unit : IsUnit ((ℓ ^ n : ℕ) : k) := by exact_mod_cast hℓ.pow n
    have htr0 := trace_etaleConstantCohomologyPullback_zero C.str φ.hom hn_unit
    have htr2 := trace_etaleConstantCohomologyPullback_two C.str φ.hom hφ_over hn_unit
    -- `curveMapDegree C.str φ.hom hφ_over = 1` since `φ` is an isomorphism moving a point.
    have hmoved := exists_moved_point_of_b_ne_zero π φ ψ ψ_A1 hcomm hψ_A1 hb hψ_X
    have hnc : ¬ ∃ y : C.toScheme, ∀ x : C.toScheme, φ.hom.base x = y := by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := hmoved
      have hxy : x = y := (ConcreteCategory.bijective_of_isIso φ.hom.base).1 ((hy x).trans (hy y).symm)
      exact hx (hxy ▸ hy y)
    have hdeg1 : CurveGraph.curveMapDegree C.str φ.hom hφ_over = 1 := by
      rw [CurveGraph.curveMapDegree_of_not_constant C.str φ.hom hφ_over hnc]
      have _ : LocallyOfFiniteType φ.hom :=
        AlgebraicGeometry.locallyOfFiniteType_of_isCurve_comp k C.str C.str φ.hom hφ_over
      have _ : IsDominant φ.hom :=
        AlgebraicGeometry.isDominant_of_not_constant k C.str C.str φ.hom hnc
      have hgen : φ.hom.base (genericPoint (C.toScheme : Type u)) =
          genericPoint (C.toScheme : Type u) :=
        AlgebraicGeometry.map_genericPoint_of_not_constant k C.str C.str φ.hom hnc
      rw [← finrank_stalk_genericPoint_eq_degreeOver φ.hom hgen]
      let s := φ.hom.stalkMap (genericPoint (C.toScheme : Type u))
      let _ : Module (C.toScheme.presheaf.stalk (φ.hom.base (genericPoint (C.toScheme : Type u))))
          (C.toScheme.presheaf.stalk (genericPoint (C.toScheme : Type u))) :=
        Module.compHom _ s.hom
      have _ : IsIso s :=
        ((AlgebraicGeometry.isIso_iff_isIso_stalkMap φ.hom).mp inferInstance).2 _
      let eStalk : C.toScheme.presheaf.stalk (φ.hom.base (genericPoint (C.toScheme : Type u))) ≃ₗ[
          C.toScheme.presheaf.stalk (φ.hom.base (genericPoint (C.toScheme : Type u)))]
          C.toScheme.presheaf.stalk (genericPoint (C.toScheme : Type u)) :=
        { toFun := s.hom
          invFun := (inv s).hom
          left_inv := fun a => by
            change (s ≫ inv s) a = a
            rw [IsIso.hom_inv_id]; rfl
          right_inv := fun a => by
            change (inv s ≫ s) a = a
            rw [IsIso.inv_hom_id]; rfl
          map_add' := map_add s.hom
          map_smul' := fun r a => map_mul s.hom r a }
      rw [← LinearEquiv.finrank_eq eStalk, Module.finrank_self]
    rw [htr0, htr2, hdeg1, Nat.cast_one] at hweil
    have hV := hyperelliptic_fixedPointIntersection_of_b_ne_zero hp π c f hmodel φ ψ ψ_A1
      hφ_over hψ_over hcomm hψ_A1 hp_ord hb hψ_X
    dsimp only at hV
    rw [hV] at hweil
    simp only [zero_add, pow_zero, one_mul, pow_one, neg_one_mul, pow_two, neg_neg]
      at hweil
    -- `1 + (-Tr(H¹)) + 1 = (4 - deg f % 2 : ZMod (ℓ ^ n))` ⇒ `Tr(H¹) = (deg f % 2 - 2 : ZMod (ℓ ^ n))`.
    push_cast at hweil ⊢
    linear_combination -hweil

/-- Combined rank and trace theorem for `ℙ¹` and smooth hyperelliptic components. -/
theorem smooth_component_etaleH1_trace (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hp : 2 < p)
    (k : Type u) [Field k] [IsAlgClosed k] (hkℓ : (ℓ : k) ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) :
    (∀ (X : Scheme.{u}), Nonempty (X ≅ (projectiveLine k).toScheme) →
      Module.Free (ZMod (ℓ ^ n)) (etaleH1 X (ZMod (ℓ ^ n))) ∧
      Module.finrank (ZMod (ℓ ^ n)) (etaleH1 X (ZMod (ℓ ^ n))) = 0 ∧
      Subsingleton (etaleH1 X (ZMod (ℓ ^ n)))) ∧
    (∀ [CharP k p] (C : SmoothCurve k) (π : CurveCover k C (projectiveLine k))
      (c : k) (f : Polynomial k), IsHyperellipticAffineModel π c f →
      Module.Free (ZMod (ℓ ^ n)) (etaleH1 C.toScheme (ZMod (ℓ ^ n))) ∧
      Module.Finite (ZMod (ℓ ^ n)) (etaleH1 C.toScheme (ZMod (ℓ ^ n))) ∧
      Module.finrank (ZMod (ℓ ^ n)) (etaleH1 C.toScheme (ZMod (ℓ ^ n))) =
        f.natDegree + f.natDegree % 2 - 2 ∧
      (∀ (φ : C.toScheme ≅ C.toScheme)
        (ψ : (projectiveLine k).toScheme ≅ (projectiveLine k).toScheme)
        (ψ_A1 : Polynomial k ≃ₐ[k] Polynomial k),
        φ.hom ≫ C.str = C.str →
        ψ.hom ≫ (projectiveLine k).str = (projectiveLine k).str →
        φ.hom ≫ π.toHom = π.toHom ≫ ψ.hom →
        ((A1Open (Spec (.of k))).ι ≫ ψ.hom =
          (A1SpecIso k).hom ≫ Spec.map (CommRingCat.ofHom ψ_A1.toRingHom) ≫
            (A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι) →
        (∃ m : ℕ, (isoPow φ (p ^ m)).hom = 𝟙 C.toScheme) →
        LinearMap.trace (ZMod (ℓ ^ n)) (etaleH1 C.toScheme (ZMod (ℓ ^ n)))
          (etaleH1AutOfIso C.toScheme (ZMod (ℓ ^ n)) φ) =
          (((Nat.card { α : k // α ∈ f.aroots k ∧ Polynomial.eval α (ψ_A1 Polynomial.X) = α } : ℤ) +
            (f.natDegree % 2 : ℤ) - 2 : ℤ) : ZMod (ℓ ^ n)))) :=
  ⟨fun X hX => etaleH1_projectiveLine_vanishing ℓ k hkℓ n hn X hX,
   fun C π c f hmodel =>
     smooth_hyperelliptic_etaleH1_rank_and_trace p ℓ hp k hkℓ n hn C π c f hmodel⟩

end SimplyBranched.Conductors.DDMM
