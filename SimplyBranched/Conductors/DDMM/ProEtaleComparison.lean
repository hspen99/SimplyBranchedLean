/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ProEtaleMilnor
public import SimplyBranched.Conductors.DDMM.InverseLimitZModPow
public import StacksFrontier.AlgebraicGeometry.ProEtale.Cohomology.ComparisonWithEtale

/-!
# Pro-Étale Milnor Comparison and the `ℓ`-Adic Torsion Bridge

This file proves:
1. `milnor_cohomology_iso_lim_etaleH1`: for connected nonempty `X : Scheme.{u}` and prime
   `ℓ`, constructs a `ℤ_[ℓ]`-linear isomorphism
   `Ψ : X.EllAdicCohomology ℓ 1 ≃ₗ[ℤ_[ℓ]] (etaleH1Tower X ℓ).lim`
   intertwining `ellAdicAutOfSchemeIso X ℓ 1 h` with `etaleH1AutOfIso X (ZMod (ℓ ^ n)) h`, using
   `proEtMilnor_red_bijective` (`ProEtaleMilnor`) and pro-étale/étale comparison
   (`ComparisonWithEtale`, Stacks 099W (1)).
2. `geomBaseChangeSmoothCurve`: equips `geomBaseChange H` with a `SmoothCurve (AlgebraicClosure K)`
   structure.
3. `elladicH1_torsion_bridge_of_etaleH1_free`: combines `ellAdicSheaf_ses_proEtale`,
   `milnor_cohomology_iso_lim_etaleH1`, and `inverseLimit_zmodPow_free_algebra` to deduce finite
   dimensionality, rank, trace lifting, and trivial-action lifting on `elladicH1 H ℓ` from the
   constant-rank finite-free mod-`ℓ^n` `etaleH1` input.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched SimplyBranched.WildConductor
open scoped TensorProduct

universe u

/-! ## Section 1: Étale-to-Pro-Étale Comparison and Automorphism Equivariance -/

section EtaleProEtaleComparison

private lemma etaleConstSheafPullbackHom_unit_comp {X : Scheme.{u}} (k : X ≅ X) (A : AddCommGrpCat.{u + 1}) :
    let hT := isTerminal_etaleTerminal X
    let adj := constantSheafAdj (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1} hT
    adj.unit.app A ≫ (etaleConstSheafPullbackHom k A).hom.app (op (etaleTerminal X)) =
      adj.unit.app A ≫
        (etaleConstObj X A).obj.map (hT.from ((etaleMap k.hom).obj (etaleTerminal X))).op := by
  let hT := isTerminal_etaleTerminal X
  let adj := constantSheafAdj (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1} hT
  exact (adj.homEquiv A ((etaleSheafEquiv k).functor.obj (etaleConstObj X A))).right_inv _

set_option backward.isDefEq.respectTransparency false in
private lemma etaleConstSheafPullbackHom_hom_inv {X : Scheme.{u}} (k : X ≅ X) (A : AddCommGrpCat.{u + 1}) :
    etaleConstSheafPullbackHom k A ≫ etaleConstSheafPullbackInv k A = 𝟙 _ := by
  let J := Scheme.smallEtaleTopology X
  let constA := etaleConstObj X A
  let hT := isTerminal_etaleTerminal X
  let adj := constantSheafAdj J AddCommGrpCat.{u + 1} hT
  apply (adj.homEquiv A constA).injective
  simp only [Adjunction.homEquiv_unit]
  have hcounit : ((etaleSheafEquiv k).counitIso.hom.app constA).hom.app (op (etaleTerminal X)) =
      constA.obj.map ((etaleMapInvCompIso k.symm).inv.app (etaleTerminal X)).op := by
    ext x; rfl
  change adj.unit.app A ≫ (etaleConstSheafPullbackHom k A).hom.app (op (etaleTerminal X)) ≫
      (etaleConstSheafPullbackHom k.symm A).hom.app (op ((etaleMap k.hom).obj (etaleTerminal X))) ≫
      ((etaleSheafEquiv k).counitIso.hom.app constA).hom.app (op (etaleTerminal X)) =
    adj.unit.app A ≫ 𝟙 _
  rw [Category.comp_id, ← Category.assoc, etaleConstSheafPullbackHom_unit_comp k A, Category.assoc]
  have hnat := (etaleConstSheafPullbackHom k.symm A).hom.naturality
    (hT.from ((etaleMap k.hom).obj (etaleTerminal X))).op
  change constA.obj.map (hT.from ((etaleMap k.hom).obj (etaleTerminal X))).op ≫
      (etaleConstSheafPullbackHom k.symm A).hom.app (op ((etaleMap k.hom).obj (etaleTerminal X))) =
    (etaleConstSheafPullbackHom k.symm A).hom.app (op (etaleTerminal X)) ≫
      constA.obj.map ((etaleMap k.inv).map
        (hT.from ((etaleMap k.hom).obj (etaleTerminal X)))).op at hnat
  rw [← Category.assoc (constA.obj.map _), hnat]
  simp only [← Category.assoc]
  erw [etaleConstSheafPullbackHom_unit_comp k.symm A]
  simp only [Category.assoc]
  have hcomp_op :
      (hT.from ((etaleMap k.symm.hom).obj (etaleTerminal X))).op ≫
        ((etaleMap k.inv).map (hT.from ((etaleMap k.hom).obj (etaleTerminal X)))).op ≫
        ((etaleMapInvCompIso k.symm).inv.app (etaleTerminal X)).op =
      (𝟙 (etaleTerminal X)).op := by
    rw [← op_comp, ← op_comp]
    exact congrArg Quiver.Hom.op (hT.hom_ext _ _)
  erw [hcounit, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hcomp_op,
    op_id, CategoryTheory.Functor.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private def etaleProEtDirectImageCommIso (X : Scheme.{u}) (h : X ≅ X) :
    AlgebraicGeometry.ProEtale.epsilonDirectImage.{u, 0} X ⋙ (etaleSheafEquiv h).inverse ≅
      (proEtSheafEquiv h).inverse ⋙ AlgebraicGeometry.ProEtale.epsilonDirectImage.{u, 0} X :=
  NatIso.ofComponents
    (fun G =>
      { hom := ⟨{ app := fun _ => 𝟙 _, naturality := fun {_ _} _ => by simp only [Category.comp_id, Category.id_comp]; rfl }⟩
        inv := ⟨{ app := fun _ => 𝟙 _, naturality := fun {_ _} _ => by simp only [Category.comp_id, Category.id_comp]; rfl }⟩
        hom_inv_id := by ext1; ext1; funext U; exact Category.id_comp _
        inv_hom_id := by ext1; ext1; funext U; exact Category.id_comp _ })
    (fun _ => by
      ext1; ext1; funext U
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [Category.comp_id, Category.id_comp]
      rfl)

/-- Commutation isomorphism `(etaleSheafEquiv h).functor ⋙ ε⁻¹ ≅ ε⁻¹ ⋙ (proEtSheafEquiv h).functor`. -/
private def etaleProEtPullbackCommIso (X : Scheme.{u}) (h : X ≅ X) :
    (etaleSheafEquiv h).functor ⋙ AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X ≅
      AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X ⋙ (proEtSheafEquiv h).functor :=
  let adj₁ := (etaleSheafEquiv h).toAdjunction.comp
    (AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} X)
  let adj₂ := (AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} X).comp
    (proEtSheafEquiv h).toAdjunction
  Adjunction.leftAdjointUniq (Adjunction.ofNatIsoRight adj₁ (etaleProEtDirectImageCommIso X h)) adj₂

set_option backward.isDefEq.respectTransparency false in
private lemma etaleProEtPullbackCommIso_unit_app (X : Scheme.{u}) (h : X ≅ X)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    ((AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} X).unit.app
          ((etaleSheafEquiv h).functor.obj F)).hom.app (op (etaleTerminal X)) ≫
        ((etaleProEtPullbackCommIso X h).hom.app F).hom.app (op (proEtTerminal X)) =
      ((AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} X).unit.app F).hom.app
        (op ((etaleMap h.hom).obj (etaleTerminal X))) := by
  let adj_ε := AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} X
  let adj₁ := (etaleSheafEquiv h).toAdjunction.comp adj_ε
  let adj₂ := adj_ε.comp (proEtSheafEquiv h).toAdjunction
  let hR := etaleProEtDirectImageCommIso X h
  let σ := etaleProEtPullbackCommIso X h
  let T_et := etaleTerminal X
  let T_pe := proEtTerminal X
  have huniq := Adjunction.unit_leftAdjointUniq_hom_app (Adjunction.ofNatIsoRight adj₁ hR) adj₂ F
  let U_et : X.Etale := (etaleMap h.hom).obj T_et
  let v_et : T_et ⟶ (etaleMap h.inv).obj U_et := (etaleMapInvCompIso h.symm).inv.app T_et
  let v_pe : T_pe ⟶ (proEtMap h.inv).obj ((proEtMap h.hom).obj T_pe) :=
    X.etaleToProetale.map v_et
  have happ := congrArg (fun τ => τ.hom.app (op U_et) ≫
    ((proEtSheafEquiv h).functor.obj
      ((AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X).obj F)).obj.map v_pe.op) huniq
  have hmor_et : (etaleMap h.hom).map v_et ≫ (etaleMapInvCompIso h).hom.app U_et = 𝟙 U_et :=
    MorphismProperty.Over.Hom.ext (by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; simp)
  have hmor_pe : (proEtMap h.hom).map v_pe ≫
      (proEtMapInvCompIso h).hom.app ((proEtMap h.hom).obj T_pe) =
      𝟙 ((proEtMap h.hom).obj T_pe) :=
    MorphismProperty.Over.Hom.ext (by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; simp)
  have hunit_et : ((etaleSheafEquiv h).unitIso.hom.app F).hom.app (op U_et) =
      F.obj.map ((etaleMapInvCompIso h).hom.app U_et).op := by
    ext x; rfl
  have hunit_pe : ((proEtSheafEquiv h).unitIso.hom.app
        ((AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X).obj F)).hom.app
        (op ((proEtMap h.hom).obj T_pe)) =
      ((AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X).obj F).obj.map
        ((proEtMapInvCompIso h).hom.app ((proEtMap h.hom).obj T_pe)).op := by
    ext x; rfl
  have hlhs : ((Adjunction.ofNatIsoRight adj₁ hR).unit.app F ≫
      ((proEtSheafEquiv h).inverse ⋙ AlgebraicGeometry.ProEtale.epsilonDirectImage.{u, 0} X).map
        (σ.hom.app F)).hom.app (op U_et) ≫
      ((proEtSheafEquiv h).functor.obj
        ((AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X).obj F)).obj.map v_pe.op =
      (adj_ε.unit.app ((etaleSheafEquiv h).functor.obj F)).hom.app (op T_et) ≫
        (σ.hom.app F).hom.app (op T_pe) := by
    change (((etaleSheafEquiv h).unitIso.hom.app F).hom.app (op U_et) ≫
        (adj_ε.unit.app ((etaleSheafEquiv h).functor.obj F)).hom.app
          (op ((etaleMap h.inv).obj U_et)) ≫ 𝟙 _) ≫
        (σ.hom.app F).hom.app (op ((proEtMap h.inv).obj ((proEtMap h.hom).obj T_pe))) ≫
        ((proEtSheafEquiv h).functor.obj
          ((AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X).obj F)).obj.map v_pe.op = _
    rw [Category.comp_id, Category.assoc]
    have hnat_σ :
        (σ.hom.app F).hom.app (op ((proEtMap h.inv).obj ((proEtMap h.hom).obj T_pe))) ≫
          ((proEtSheafEquiv h).functor.obj
            ((AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X).obj F)).obj.map v_pe.op =
        ((AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X).obj
          ((etaleSheafEquiv h).functor.obj F)).obj.map v_pe.op ≫
          (σ.hom.app F).hom.app (op T_pe) :=
      ((σ.hom.app F).hom.naturality v_pe.op).symm
    have hnat_ε :
        (adj_ε.unit.app ((etaleSheafEquiv h).functor.obj F)).hom.app
          (op ((etaleMap h.inv).obj U_et)) ≫
        ((AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X).obj
          ((etaleSheafEquiv h).functor.obj F)).obj.map v_pe.op =
        F.obj.map ((etaleMap h.hom).map v_et).op ≫
          (adj_ε.unit.app ((etaleSheafEquiv h).functor.obj F)).hom.app (op T_et) :=
      ((adj_ε.unit.app ((etaleSheafEquiv h).functor.obj F)).hom.naturality v_et.op).symm
    rw [hunit_et]
    erw [Category.assoc, hnat_σ, ← Category.assoc ((adj_ε.unit.app _).hom.app _), hnat_ε]
    erw [Iso.refl_inv, NatTrans.id_app, Category.id_comp]
    rw [Category.assoc,
      ← Category.assoc (F.obj.map ((etaleMapInvCompIso h).hom.app U_et).op),
      ← F.obj.map_comp, ← op_comp, hmor_et, op_id]
    erw [F.obj.map_id, Category.id_comp]
  have hrhs : (adj₂.unit.app F).hom.app (op U_et) ≫
      ((proEtSheafEquiv h).functor.obj
        ((AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X).obj F)).obj.map v_pe.op =
      (adj_ε.unit.app F).hom.app (op U_et) := by
    let G := (AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X).obj F
    let w_pe : (proEtMap h.hom).obj ((proEtMap h.inv).obj ((proEtMap h.hom).obj T_pe)) ⟶
        (proEtMap h.hom).obj T_pe :=
      (proEtMapInvCompIso h).hom.app ((proEtMap h.hom).obj T_pe)
    have hunit_pe' : ((proEtSheafEquiv h).unitIso.hom.app G).hom.app
        (op ((proEtMap h.hom).obj T_pe)) = G.obj.map w_pe.op := hunit_pe
    have hmor_pe' : (proEtMap h.hom).map v_pe ≫ w_pe = 𝟙 ((proEtMap h.hom).obj T_pe) := hmor_pe
    change ((adj_ε.unit.app F).hom.app (op U_et) ≫
        ((proEtSheafEquiv h).unitIso.hom.app G).hom.app
          (op ((proEtMap h.hom).obj T_pe))) ≫
        G.obj.map ((proEtMap h.hom).map v_pe).op = _
    rw [Category.assoc, hunit_pe', ← G.obj.map_comp, ← op_comp, hmor_pe', op_id, G.obj.map_id]
    erw [Category.comp_id]
  exact hlhs.symm.trans (happ.trans hrhs)

set_option backward.isDefEq.respectTransparency false in
private lemma etaleProEtPullbackCommIso_constPullbackHom (X : Scheme.{u}) (h : X ≅ X)
    (A : AddCommGrpCat.{u + 1}) :
    let εinv := AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X
    let θ := AlgebraicGeometry.ProEtale.constantSheafCompEpsilonInverseImageIso.{0, u} X
    εinv.map (etaleConstSheafPullbackHom h A) ≫
        (etaleProEtPullbackCommIso X h).hom.app (etaleConstObj X A) ≫
        (proEtSheafEquiv h).functor.map (θ.hom.app A) =
      θ.hom.app A ≫ proEtConstSheafPullbackHom h A := by
  let εinv := AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X
  let adj_ε := AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} X
  let θ := AlgebraicGeometry.ProEtale.constantSheafCompEpsilonInverseImageIso.{0, u} X
  let σ := etaleProEtPullbackCommIso X h
  let hT_et := AlgebraicGeometry.ProEtale.isTerminalEtaleFinal X
  let hT_pe := AlgebraicGeometry.ProEtale.isTerminalEtaleToProetaleObjEtaleFinal X
  let adj_et := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} hT_et
  let adj_pe := constantSheafAdj (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} hT_pe
  let adj_comp := Adjunction.ofNatIsoRight (adj_et.comp adj_ε)
    (Stacks.ExtAdjunction.restrictSections _ _ _)
  have hθ_unit := Adjunction.unit_leftAdjointUniq_hom_app adj_comp adj_pe A
  have hθ_unit' : adj_et.unit.app A ≫
      (adj_ε.unit.app (etaleConstObj X A)).hom.app (op (etaleTerminal X)) ≫
      (θ.hom.app A).hom.app (op (proEtTerminal X)) = adj_pe.unit.app A := by
    have h1 : ((adj_et.unit.app A ≫
        (adj_ε.unit.app (etaleConstObj X A)).hom.app (op (etaleTerminal X))) ≫ 𝟙 _) ≫
        (θ.hom.app A).hom.app (op (proEtTerminal X)) = adj_pe.unit.app A := hθ_unit
    rw [Category.comp_id, Category.assoc] at h1
    exact h1
  apply (adj_comp.homEquiv A ((proEtSheafEquiv h).functor.obj (proEtConstObj X A))).injective
  simp only [Adjunction.homEquiv_unit]
  have hfrom_pe :
      (X.etaleToProetale.map
          ((isTerminal_etaleTerminal X).from ((etaleMap h.hom).obj (etaleTerminal X))) :
        (proEtMap h.hom).obj (proEtTerminal X) ⟶ proEtTerminal X) =
      (isTerminal_proEtTerminal X).from ((proEtMap h.hom).obj (proEtTerminal X)) :=
    (isTerminal_proEtTerminal X).hom_ext _ _
  have hmap_pe :
      (proEtConstObj X A).obj.map
          (X.etaleToProetale.map
            ((isTerminal_etaleTerminal X).from ((etaleMap h.hom).obj (etaleTerminal X)))).op =
      (proEtConstObj X A).obj.map
          ((isTerminal_proEtTerminal X).from ((proEtMap h.hom).obj (proEtTerminal X))).op :=
    congrArg (fun f : (proEtMap h.hom).obj (proEtTerminal X) ⟶ proEtTerminal X =>
      (proEtConstObj X A).obj.map f.op) hfrom_pe
  change adj_et.unit.app A ≫
      (adj_ε.unit.app (etaleConstObj X A)).hom.app (op (etaleTerminal X)) ≫
      (εinv.map (etaleConstSheafPullbackHom h A)).hom.app (op (proEtTerminal X)) ≫
      (σ.hom.app (etaleConstObj X A)).hom.app (op (proEtTerminal X)) ≫
      (θ.hom.app A).hom.app (op ((proEtMap h.hom).obj (proEtTerminal X))) =
    adj_et.unit.app A ≫
      (adj_ε.unit.app (etaleConstObj X A)).hom.app (op (etaleTerminal X)) ≫
      (θ.hom.app A).hom.app (op (proEtTerminal X)) ≫
      (proEtConstSheafPullbackHom h A).hom.app (op (proEtTerminal X))
  have hnat_ε_app : (adj_ε.unit.app (etaleConstObj X A)).hom.app (op (etaleTerminal X)) ≫
      (εinv.map (etaleConstSheafPullbackHom h A)).hom.app (op (proEtTerminal X)) =
      (etaleConstSheafPullbackHom h A).hom.app (op (etaleTerminal X)) ≫
        (adj_ε.unit.app ((etaleSheafEquiv h).functor.obj (etaleConstObj X A))).hom.app
          (op (etaleTerminal X)) :=
    (congrArg (fun τ => τ.hom.app (op (etaleTerminal X)))
      (adj_ε.unit.naturality (etaleConstSheafPullbackHom h A))).symm
  have hnat_u :
      (etaleConstObj X A).obj.map
          ((isTerminal_etaleTerminal X).from ((etaleMap h.hom).obj (etaleTerminal X))).op ≫
        (adj_ε.unit.app (etaleConstObj X A)).hom.app
          (op ((etaleMap h.hom).obj (etaleTerminal X))) =
      (adj_ε.unit.app (etaleConstObj X A)).hom.app (op (etaleTerminal X)) ≫
        (εinv.obj (etaleConstObj X A)).obj.map
          (X.etaleToProetale.map
            ((isTerminal_etaleTerminal X).from ((etaleMap h.hom).obj (etaleTerminal X)))).op :=
    (adj_ε.unit.app (etaleConstObj X A)).hom.naturality
      ((isTerminal_etaleTerminal X).from ((etaleMap h.hom).obj (etaleTerminal X))).op
  have hnat_θ :
      (εinv.obj (etaleConstObj X A)).obj.map
          (X.etaleToProetale.map
            ((isTerminal_etaleTerminal X).from ((etaleMap h.hom).obj (etaleTerminal X)))).op ≫
        (θ.hom.app A).hom.app (op ((proEtMap h.hom).obj (proEtTerminal X))) =
      (θ.hom.app A).hom.app (op (proEtTerminal X)) ≫
        (proEtConstObj X A).obj.map
          (X.etaleToProetale.map
            ((isTerminal_etaleTerminal X).from ((etaleMap h.hom).obj (etaleTerminal X)))).op :=
    (θ.hom.app A).hom.naturality
      (X.etaleToProetale.map
        ((isTerminal_etaleTerminal X).from ((etaleMap h.hom).obj (etaleTerminal X)))).op
  have het_pull_unit : adj_et.unit.app A ≫
      (etaleConstSheafPullbackHom h A).hom.app (op (etaleTerminal X)) =
      adj_et.unit.app A ≫
        (etaleConstObj X A).obj.map
          ((isTerminal_etaleTerminal X).from ((etaleMap h.hom).obj (etaleTerminal X))).op :=
    etaleConstSheafPullbackHom_unit_comp h A
  have hpe_pull_unit : adj_pe.unit.app A ≫
      (proEtConstSheafPullbackHom h A).hom.app (op (proEtTerminal X)) =
      adj_pe.unit.app A ≫
        (proEtConstObj X A).obj.map
          ((isTerminal_proEtTerminal X).from ((proEtMap h.hom).obj (proEtTerminal X))).op :=
    proEtConstSheafPullbackHom_unit_comp h A
  calc adj_et.unit.app A ≫
        (adj_ε.unit.app (etaleConstObj X A)).hom.app (op (etaleTerminal X)) ≫
        (εinv.map (etaleConstSheafPullbackHom h A)).hom.app (op (proEtTerminal X)) ≫
        (σ.hom.app (etaleConstObj X A)).hom.app (op (proEtTerminal X)) ≫
        (θ.hom.app A).hom.app (op ((proEtMap h.hom).obj (proEtTerminal X)))
      = (adj_et.unit.app A ≫ (etaleConstSheafPullbackHom h A).hom.app (op (etaleTerminal X))) ≫
          ((adj_ε.unit.app ((etaleSheafEquiv h).functor.obj (etaleConstObj X A))).hom.app
            (op (etaleTerminal X)) ≫ (σ.hom.app (etaleConstObj X A)).hom.app (op (proEtTerminal X))) ≫
          (θ.hom.app A).hom.app (op ((proEtMap h.hom).obj (proEtTerminal X))) := by
          rw [← Category.assoc ((adj_ε.unit.app _).hom.app _), hnat_ε_app]
          simp only [Category.assoc]
    _ = (adj_et.unit.app A ≫ (etaleConstObj X A).obj.map
          ((isTerminal_etaleTerminal X).from ((etaleMap h.hom).obj (etaleTerminal X))).op) ≫
          (adj_ε.unit.app (etaleConstObj X A)).hom.app (op ((etaleMap h.hom).obj (etaleTerminal X))) ≫
          (θ.hom.app A).hom.app (op ((proEtMap h.hom).obj (proEtTerminal X))) := by
          rw [het_pull_unit, etaleProEtPullbackCommIso_unit_app X h (etaleConstObj X A)]
    _ = adj_et.unit.app A ≫ (adj_ε.unit.app (etaleConstObj X A)).hom.app (op (etaleTerminal X)) ≫
          ((εinv.obj (etaleConstObj X A)).obj.map
            (X.etaleToProetale.map
              ((isTerminal_etaleTerminal X).from ((etaleMap h.hom).obj (etaleTerminal X)))).op ≫
            (θ.hom.app A).hom.app (op ((proEtMap h.hom).obj (proEtTerminal X)))) := by
          simp only [Category.assoc]
          rw [← Category.assoc ((etaleConstObj X A).obj.map _), hnat_u, Category.assoc]
    _ = (adj_et.unit.app A ≫ (adj_ε.unit.app (etaleConstObj X A)).hom.app (op (etaleTerminal X)) ≫
          (θ.hom.app A).hom.app (op (proEtTerminal X))) ≫
          (proEtConstObj X A).obj.map
            ((isTerminal_proEtTerminal X).from ((proEtMap h.hom).obj (proEtTerminal X))).op := by
          rw [hnat_θ, hmap_pe]
          simp only [Category.assoc]
    _ = adj_pe.unit.app A ≫
          (proEtConstObj X A).obj.map
            ((isTerminal_proEtTerminal X).from ((proEtMap h.hom).obj (proEtTerminal X))).op := by
          rw [hθ_unit']
    _ = adj_pe.unit.app A ≫ (proEtConstSheafPullbackHom h A).hom.app (op (proEtTerminal X)) :=
          hpe_pull_unit.symm
    _ = adj_et.unit.app A ≫
          (adj_ε.unit.app (etaleConstObj X A)).hom.app (op (etaleTerminal X)) ≫
          (θ.hom.app A).hom.app (op (proEtTerminal X)) ≫
          (proEtConstSheafPullbackHom h A).hom.app (op (proEtTerminal X)) := by
          rw [← hθ_unit']
          simp only [Category.assoc]

private lemma etaleConstSheafPullbackInv_comp_hom {X : Scheme.{u}} (h : X ≅ X) (A : AddCommGrpCat.{u + 1}) :
    etaleConstSheafPullbackInv h A ≫ etaleConstSheafPullbackHom h A = 𝟙 _ := by
  let e := etaleSheafEquiv h
  let constA := etaleConstObj X A
  let homInv : constA ⟶ e.inverse.obj constA := etaleConstSheafPullbackHom h.symm A
  apply e.fullyFaithfulInverse.map_injective
  rw [e.inverse.map_id]
  have hc : e.unitIso.inv.app constA = (etaleSheafEquiv h.symm).counitIso.hom.app constA := by
    apply Sheaf.hom_ext; apply NatTrans.ext; funext U
    change constA.obj.map ((etaleMapInvCompIso h).inv.app U.unop).op =
      constA.obj.map ((etaleMapInvCompIso h.symm.symm).inv.app U.unop).op
    have heq : (etaleMapInvCompIso h).inv.app U.unop =
        (etaleMapInvCompIso h.symm.symm).inv.app U.unop :=
      MorphismProperty.Over.Hom.ext (by simp)
    rw [heq]
  have hconj : e.unitIso.hom.app constA ≫
      e.inverse.map (etaleConstSheafPullbackInv h A ≫ etaleConstSheafPullbackHom h A) ≫
      e.unitIso.inv.app constA = 𝟙 constA := by
    calc e.unitIso.hom.app constA ≫
          e.inverse.map ((e.functor.map homInv ≫ e.counitIso.hom.app constA) ≫
            etaleConstSheafPullbackHom h A) ≫ e.unitIso.inv.app constA
        = ((e.unitIso.hom.app constA ≫ e.inverse.map (e.functor.map homInv)) ≫
            e.inverse.map (e.counitIso.hom.app constA)) ≫
            e.inverse.map (etaleConstSheafPullbackHom h A) ≫ e.unitIso.inv.app constA := by
            simp only [e.inverse.map_comp, Category.assoc]
      _ = (homInv ≫ (e.unitIso.hom.app (e.inverse.obj constA) ≫
            e.inverse.map (e.counitIso.hom.app constA))) ≫
            e.inverse.map (etaleConstSheafPullbackHom h A) ≫ e.unitIso.inv.app constA := by
            rw [← CategoryTheory.Functor.comp_map e.functor e.inverse homInv,
              ← e.unitIso.hom.naturality homInv]
            simp only [CategoryTheory.Functor.id_map, Category.assoc]
      _ = homInv ≫ e.inverse.map (etaleConstSheafPullbackHom h A) ≫
            e.unitIso.inv.app constA := by
            rw [e.unit_inverse_comp constA, Category.comp_id]
      _ = etaleConstSheafPullbackHom h.symm A ≫ etaleConstSheafPullbackInv h.symm A := by
            erw [hc]; rfl
      _ = 𝟙 constA := etaleConstSheafPullbackHom_hom_inv h.symm A
  calc e.inverse.map (etaleConstSheafPullbackInv h A ≫ etaleConstSheafPullbackHom h A)
      = (e.unitIso.inv.app constA ≫ e.unitIso.hom.app constA) ≫
          e.inverse.map (etaleConstSheafPullbackInv h A ≫ etaleConstSheafPullbackHom h A) ≫
          (e.unitIso.inv.app constA ≫ e.unitIso.hom.app constA) := by
          rw [← NatTrans.comp_app, e.unitIso.inv_hom_id, NatTrans.id_app, Category.id_comp]
          exact (Category.comp_id _).symm
    _ = e.unitIso.inv.app constA ≫ (e.unitIso.hom.app constA ≫
          e.inverse.map (etaleConstSheafPullbackInv h A ≫ etaleConstSheafPullbackHom h A) ≫
          e.unitIso.inv.app constA) ≫ e.unitIso.hom.app constA := by
          simp only [Category.assoc]
    _ = e.unitIso.inv.app constA ≫ 𝟙 constA ≫ e.unitIso.hom.app constA := by rw [hconj]
    _ = 𝟙 _ := by simp

set_option backward.isDefEq.respectTransparency false in
private lemma etaleProEtPullbackCommIso_constPullbackInv (X : Scheme.{u}) (h : X ≅ X)
    (A : AddCommGrpCat.{u + 1}) :
    let εinv := AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X
    let θ := AlgebraicGeometry.ProEtale.constantSheafCompEpsilonInverseImageIso.{0, u} X
    εinv.map (etaleConstSheafPullbackInv h A) ≫ θ.hom.app A =
      (etaleProEtPullbackCommIso X h).hom.app (etaleConstObj X A) ≫
        (proEtSheafEquiv h).functor.map (θ.hom.app A) ≫ proEtConstSheafPullbackInv h A := by
  let εinv := AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X
  let θ := AlgebraicGeometry.ProEtale.constantSheafCompEpsilonInverseImageIso.{0, u} X
  let σ := etaleProEtPullbackCommIso X h
  let θA : εinv.obj (etaleConstObj X A) ⟶ proEtConstObj X A := θ.hom.app A
  have _ : IsIso (etaleConstSheafPullbackHom h A) :=
    ⟨⟨etaleConstSheafPullbackInv h A,
      etaleConstSheafPullbackHom_hom_inv h A,
      etaleConstSheafPullbackInv_comp_hom h A⟩⟩
  have _ : Epi (εinv.map (etaleConstSheafPullbackHom h A)) := inferInstance
  rw [← cancel_epi (εinv.map (etaleConstSheafPullbackHom h A))]
  calc εinv.map (etaleConstSheafPullbackHom h A) ≫
        (εinv.map (etaleConstSheafPullbackInv h A) ≫ θA)
      = εinv.map (etaleConstSheafPullbackHom h A ≫ etaleConstSheafPullbackInv h A) ≫
          θA := by rw [← Category.assoc, ← εinv.map_comp]
    _ = θA := by rw [etaleConstSheafPullbackHom_hom_inv, εinv.map_id, Category.id_comp]
    _ = θA ≫ proEtConstSheafPullbackHom h A ≫ proEtConstSheafPullbackInv h A := by
          rw [proEtConstSheafPullbackHom_hom_inv, Category.comp_id]
    _ = (εinv.map (etaleConstSheafPullbackHom h A) ≫ σ.hom.app (etaleConstObj X A) ≫
          (proEtSheafEquiv h).functor.map θA) ≫ proEtConstSheafPullbackInv h A := by
          rw [← Category.assoc θA, ← etaleProEtPullbackCommIso_constPullbackHom X h A]
    _ = εinv.map (etaleConstSheafPullbackHom h A) ≫ σ.hom.app (etaleConstObj X A) ≫
          (proEtSheafEquiv h).functor.map θA ≫ proEtConstSheafPullbackInv h A := by
          simp only [Category.assoc]

/-- Pro-étale cohomology automorphism of `proEtConstObj X A` induced by `h : X ≅ X`. -/
private def proEtH1AutOfIso (X : Scheme.{u}) (A : AddCommGrpCat.{u + 1}) (h : X ≅ X)
    (e : Sheaf.H.{u + 1} (proEtConstObj X A) 1) : Sheaf.H.{u + 1} (proEtConstObj X A) 1 :=
  ((Abelian.Ext.mk₀.{u + 1}
      (proEtConstSheafPullbackHom h (AddCommGrpCat.of (ULift.{u + 1, 0} ℤ)))).comp
    (e.mapExactFunctor (proEtSheafEquiv h).functor) (zero_add 1)).comp
    (Abelian.Ext.mk₀.{u + 1} (proEtConstSheafPullbackInv h A)) (add_zero 1)

/-- Canonical additive equivalence `H¹_ét(X, A) ≃+ H¹_proét(X, A)` from Stacks 099W (1). -/
private def etaleToProEtH1 (X : Scheme.{u}) (A : AddCommGrpCat.{u + 1}) :
    Sheaf.H.{u + 1} (etaleConstObj X A) 1 ≃+ Sheaf.H.{u + 1} (proEtConstObj X A) 1 :=
  let compH := AlgebraicGeometry.ProEtale.epsilonInverseImageCompFunctorHIso.{u + 1, 0, u} X 1
  let θ := AlgebraicGeometry.ProEtale.constantSheafCompEpsilonInverseImageIso.{0, u} X
  let e₁ : Sheaf.H.{u + 1} (etaleConstObj X A) 1 ≃+
      Sheaf.H.{u + 1} ((AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X).obj
        (etaleConstObj X A)) 1 :=
    ((compH.app (etaleConstObj X A)).symm).addCommGroupIsoToAddEquiv
  let e₂ : Sheaf.H.{u + 1} ((AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X).obj
        (etaleConstObj X A)) 1 ≃+
      Sheaf.H.{u + 1} (proEtConstObj X A) 1 :=
    ((Sheaf.functorH.{u + 1} (Scheme.ProEt.topology X) 1).mapIso (θ.app A)).addCommGroupIsoToAddEquiv
  e₁.trans e₂

private lemma etaleToProEtH1_apply (X : Scheme.{u}) (A : AddCommGrpCat.{u + 1})
    (e : Sheaf.H.{u + 1} (etaleConstObj X A) 1) :
    etaleToProEtH1 X A e =
      ((Abelian.Ext.mk₀.{u + 1}
          ((AlgebraicGeometry.ProEtale.constantSheafCompEpsilonInverseImageIso.{0, u} X).inv.app
            (AddCommGrpCat.of (ULift.{u + 1, 0} ℤ)))).comp
        (e.mapExactFunctor (AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X))
        (zero_add 1)).comp
        (Abelian.Ext.mk₀.{u + 1}
          ((AlgebraicGeometry.ProEtale.constantSheafCompEpsilonInverseImageIso.{0, u} X).hom.app A))
        (add_zero 1) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma etaleToProEtH1_naturality (X : Scheme.{u}) {A B : AddCommGrpCat.{u + 1}} (g : A ⟶ B)
    (e : Sheaf.H.{u + 1} (etaleConstObj X A) 1) :
    etaleToProEtH1 X B (Sheaf.H.map.{u + 1} (etaleConstMap X g) 1 e) =
      Sheaf.H.map.{u + 1} (proEtConstMap X g) 1 (etaleToProEtH1 X A e) := by
  let θ := AlgebraicGeometry.ProEtale.constantSheafCompEpsilonInverseImageIso.{0, u} X
  let εinv := AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X
  rw [etaleToProEtH1_apply, etaleToProEtH1_apply]
  change (Stacks.ExtAdjunction.hComparison θ 1 (etaleConstObj X B)
      (e.comp (Abelian.Ext.mk₀.{u + 1} (etaleConstMap X g)) (add_zero 1))).comp
      (Abelian.Ext.mk₀.{u + 1} (θ.hom.app B)) (add_zero 1) =
    ((Stacks.ExtAdjunction.hComparison θ 1 (etaleConstObj X A) e).comp
      (Abelian.Ext.mk₀.{u + 1} (θ.hom.app A)) (add_zero 1)).comp
      (Abelian.Ext.mk₀.{u + 1} (proEtConstMap X g)) (add_zero 1)
  rw [Stacks.ExtAdjunction.hComparison_naturality θ 1 (etaleConstMap X g) e]
  rw [Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (add_zero 0) (by omega)]
  rw [Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (add_zero 0) (by omega)]
  rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_comp_mk₀]
  have hnat := θ.hom.naturality g
  exact congrArg (fun f => (Stacks.ExtAdjunction.hComparison θ 1 (etaleConstObj X A) e).comp
    (Abelian.Ext.mk₀.{u + 1} f) (add_zero 1)) hnat

private lemma ext_five_assoc {C : Type*} [Category* C] [Abelian C] [HasExt.{u + 1} C]
    {X₀ X₁ X₂ X₃ X₄ X₅ : C} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂)
    (c : Abelian.Ext.{u + 1} X₂ X₃ 1) (d : X₃ ⟶ X₄) (f : X₄ ⟶ X₅) :
    ((Abelian.Ext.mk₀.{u + 1} a).comp
        (((Abelian.Ext.mk₀.{u + 1} b).comp c (zero_add 1)).comp
          (Abelian.Ext.mk₀.{u + 1} d) (add_zero 1)) (zero_add 1)).comp
      (Abelian.Ext.mk₀.{u + 1} f) (add_zero 1) =
    (Abelian.Ext.mk₀.{u + 1} (a ≫ b)).comp
      (c.comp (Abelian.Ext.mk₀.{u + 1} (d ≫ f)) (add_zero 1)) (zero_add 1) := by
  rw [Abelian.Ext.comp_assoc (Abelian.Ext.mk₀.{u + 1} a) _ (Abelian.Ext.mk₀.{u + 1} f)
    (zero_add 1) (add_zero 1) rfl]
  rw [Abelian.Ext.comp_assoc (Abelian.Ext.mk₀.{u + 1} b) c (Abelian.Ext.mk₀.{u + 1} d)
    (zero_add 1) (add_zero 1) rfl]
  rw [Abelian.Ext.comp_assoc (Abelian.Ext.mk₀.{u + 1} b) _ (Abelian.Ext.mk₀.{u + 1} f)
    (zero_add 1) (add_zero 1) rfl]
  rw [Abelian.Ext.comp_assoc c (Abelian.Ext.mk₀.{u + 1} d) (Abelian.Ext.mk₀.{u + 1} f)
    (add_zero 1) (add_zero 0) rfl]
  rw [← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀.{u + 1} a) (Abelian.Ext.mk₀.{u + 1} b) _
    (zero_add 0) (zero_add 1) rfl]
  rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_comp_mk₀]

set_option backward.isDefEq.respectTransparency false in
private lemma etaleToProEtH1_equivariant (X : Scheme.{u}) (R : Type) [CommRing R] (h : X ≅ X)
    (e : etaleH1 X R) :
    etaleToProEtH1 X (AddCommGrpCat.of (ULift.{u + 1, 0} R)) (etaleH1AutOfIso X R h e) =
      proEtH1AutOfIso X (AddCommGrpCat.of (ULift.{u + 1, 0} R)) h
        (etaleToProEtH1 X (AddCommGrpCat.of (ULift.{u + 1, 0} R)) e) := by
  let A := AddCommGrpCat.of (ULift.{u + 1, 0} R)
  let Z := AddCommGrpCat.of (ULift.{u + 1, 0} ℤ)
  let εinv := AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X
  let θ := AlgebraicGeometry.ProEtale.constantSheafCompEpsilonInverseImageIso.{0, u} X
  let Φ_et := (etaleSheafEquiv h).functor
  let Φ_pe := (proEtSheafEquiv h).functor
  let σ := etaleProEtPullbackCommIso X h
  let Z_et := etaleConstObj X Z
  let A_et := etaleConstObj X A
  let Z_pe := proEtConstObj X Z
  let A_pe := proEtConstObj X A
  let θinvZ : Z_pe ⟶ εinv.obj Z_et := θ.inv.app Z
  let θhomZ : εinv.obj Z_et ⟶ Z_pe := θ.hom.app Z
  let θhomA : εinv.obj A_et ⟶ A_pe := θ.hom.app A
  let σZ : (Φ_et ⋙ εinv).obj Z_et ⟶ (εinv ⋙ Φ_pe).obj Z_et := σ.hom.app Z_et
  let σA : (Φ_et ⋙ εinv).obj A_et ⟶ (εinv ⋙ Φ_pe).obj A_et := σ.hom.app A_et
  let homZ_et : Z_et ⟶ Φ_et.obj Z_et := etaleConstSheafPullbackHom h Z
  let invA_et : Φ_et.obj A_et ⟶ A_et := etaleConstSheafPullbackInv h A
  let homZ_pe : Z_pe ⟶ Φ_pe.obj Z_pe := proEtConstSheafPullbackHom h Z
  let invA_pe : Φ_pe.obj A_pe ⟶ A_pe := proEtConstSheafPullbackInv h A
  have hsqZ : θinvZ ≫ εinv.map homZ_et ≫ σZ = homZ_pe ≫ Φ_pe.map θinvZ := by
    have hθZ : Φ_pe.map θinvZ ≫ Φ_pe.map θhomZ = 𝟙 (Φ_pe.obj Z_pe) := by
      rw [← Φ_pe.map_comp]
      have h1 : θinvZ ≫ θhomZ = 𝟙 Z_pe := Iso.inv_hom_id_app θ Z
      rw [h1, Φ_pe.map_id]
    have hθZ' : θinvZ ≫ θhomZ = 𝟙 Z_pe := Iso.inv_hom_id_app θ Z
    have hcomm : εinv.map homZ_et ≫ σZ ≫ Φ_pe.map θhomZ = θhomZ ≫ homZ_pe :=
      etaleProEtPullbackCommIso_constPullbackHom X h Z
    have _ : IsIso (Φ_pe.map θhomZ) :=
      ⟨⟨Φ_pe.map θinvZ, by
          rw [← Φ_pe.map_comp]
          have h2 : θhomZ ≫ θinvZ = 𝟙 (εinv.obj Z_et) := Iso.hom_inv_id_app θ Z
          rw [h2, Φ_pe.map_id],
        hθZ⟩⟩
    rw [← cancel_mono (Φ_pe.map θhomZ)]
    calc (θinvZ ≫ εinv.map homZ_et ≫ σZ) ≫ Φ_pe.map θhomZ
        = θinvZ ≫ (εinv.map homZ_et ≫ σZ ≫ Φ_pe.map θhomZ) := by simp only [Category.assoc]
      _ = θinvZ ≫ (θhomZ ≫ homZ_pe) := by rw [hcomm]
      _ = homZ_pe := by rw [← Category.assoc, hθZ', Category.id_comp]
      _ = homZ_pe ≫ 𝟙 (Φ_pe.obj Z_pe) := (Category.comp_id _).symm
      _ = (homZ_pe ≫ Φ_pe.map θinvZ) ≫ Φ_pe.map θhomZ := by rw [← hθZ, Category.assoc]
  have hsqA : εinv.map invA_et ≫ θhomA = σA ≫ Φ_pe.map θhomA ≫ invA_pe :=
    etaleProEtPullbackCommIso_constPullbackInv X h A
  let e' : Abelian.Ext.{u + 1} Z_et A_et 1 := e
  rw [etaleToProEtH1_apply, etaleToProEtH1_apply]
  dsimp only [proEtH1AutOfIso]
  change ((Abelian.Ext.mk₀.{u + 1} θinvZ).comp
      ((((Abelian.Ext.mk₀.{u + 1} homZ_et).comp (e'.mapExactFunctor Φ_et) (zero_add 1)).comp
        (Abelian.Ext.mk₀.{u + 1} invA_et) (add_zero 1)).mapExactFunctor εinv) (zero_add 1)).comp
      (Abelian.Ext.mk₀.{u + 1} θhomA) (add_zero 1) =
    ((Abelian.Ext.mk₀.{u + 1} homZ_pe).comp
      ((((Abelian.Ext.mk₀.{u + 1} θinvZ).comp (e'.mapExactFunctor εinv) (zero_add 1)).comp
        (Abelian.Ext.mk₀.{u + 1} θhomA) (add_zero 1)).mapExactFunctor Φ_pe)
        (zero_add 1)).comp
      (Abelian.Ext.mk₀.{u + 1} invA_pe) (add_zero 1)
  have hlhs : ((Abelian.Ext.mk₀.{u + 1} θinvZ).comp
        ((((Abelian.Ext.mk₀.{u + 1} homZ_et).comp (e'.mapExactFunctor Φ_et) (zero_add 1)).comp
          (Abelian.Ext.mk₀.{u + 1} invA_et) (add_zero 1)).mapExactFunctor εinv) (zero_add 1)).comp
        (Abelian.Ext.mk₀.{u + 1} θhomA) (add_zero 1) =
      (Abelian.Ext.mk₀.{u + 1} (θinvZ ≫ εinv.map homZ_et)).comp
        ((e'.mapExactFunctor (Φ_et ⋙ εinv)).comp
          (Abelian.Ext.mk₀.{u + 1} (εinv.map invA_et ≫ θhomA)) (add_zero 1)) (zero_add 1) := by
    simp only [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
      ← Abelian.Ext.comp_mapExactFunctor]
    exact ext_five_assoc θinvZ (εinv.map homZ_et) (e'.mapExactFunctor (Φ_et ⋙ εinv))
      (εinv.map invA_et) θhomA
  have hrhs : ((Abelian.Ext.mk₀.{u + 1} homZ_pe).comp
        ((((Abelian.Ext.mk₀.{u + 1} θinvZ).comp (e'.mapExactFunctor εinv) (zero_add 1)).comp
          (Abelian.Ext.mk₀.{u + 1} θhomA) (add_zero 1)).mapExactFunctor Φ_pe)
          (zero_add 1)).comp
        (Abelian.Ext.mk₀.{u + 1} invA_pe) (add_zero 1) =
      (Abelian.Ext.mk₀.{u + 1} (homZ_pe ≫ Φ_pe.map θinvZ)).comp
        ((e'.mapExactFunctor (εinv ⋙ Φ_pe)).comp
          (Abelian.Ext.mk₀.{u + 1} (Φ_pe.map θhomA ≫ invA_pe)) (add_zero 1))
          (zero_add 1) := by
    simp only [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
      ← Abelian.Ext.comp_mapExactFunctor]
    exact ext_five_assoc homZ_pe (Φ_pe.map θinvZ) (e'.mapExactFunctor (εinv ⋙ Φ_pe))
      (Φ_pe.map θhomA) invA_pe
  rw [hlhs, hrhs, hsqA, ← Abelian.Ext.mk₀_comp_mk₀ σA (Φ_pe.map θhomA ≫ invA_pe)]
  rw [← Abelian.Ext.comp_assoc (e'.mapExactFunctor (Φ_et ⋙ εinv)) (Abelian.Ext.mk₀.{u + 1} σA) _
    (add_zero 1) (add_zero 0) rfl]
  have hσ_nat : (e'.mapExactFunctor (Φ_et ⋙ εinv)).comp (Abelian.Ext.mk₀.{u + 1} σA) (add_zero 1) =
      (Abelian.Ext.mk₀.{u + 1} σZ).comp (e'.mapExactFunctor (εinv ⋙ Φ_pe)) (zero_add 1) :=
    Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp e' σ.hom
  rw [hσ_nat]
  rw [Abelian.Ext.comp_assoc (Abelian.Ext.mk₀.{u + 1} σZ) (e'.mapExactFunctor (εinv ⋙ Φ_pe)) _
    (zero_add 1) (add_zero 1) rfl]
  rw [← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀.{u + 1} (θinvZ ≫ εinv.map homZ_et))
    (Abelian.Ext.mk₀.{u + 1} σZ) _ (zero_add 0) (zero_add 1) rfl]
  rw [Abelian.Ext.mk₀_comp_mk₀, Category.assoc, hsqZ]

private lemma red_intertwines_aut (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
    (red : ∀ n : ℕ,
      (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ) ⟶ proEtConstSheaf X (ZMod (ℓ ^ n)))
    (hpull : ∀ (h : X ≅ X) (n : ℕ),
      (proEtSheafEquiv h).functor.map (red n) ≫
          proEtConstSheafPullbackInv h (AddCommGrpCat.of (ULift.{u + 1, 0} (ZMod (ℓ ^ n)))) =
        (ellAdicSheafPullbackIso X ℓ h).hom ≫ red n)
    (h : X ≅ X) (n : ℕ) (x : X.EllAdicCohomology ℓ 1) :
    Sheaf.H.map.{u + 1} (red n) 1 (ellAdicAutOfSchemeIso X ℓ 1 h x) =
      proEtH1AutOfIso X (AddCommGrpCat.of (ULift.{u + 1, 0} (ZMod (ℓ ^ n)))) h
        (Sheaf.H.map.{u + 1} (red n) 1 x) := by
  let Φ := (proEtSheafEquiv h).functor
  let Z := AddCommGrpCat.of (ULift.{u + 1, 0} ℤ)
  let A := AddCommGrpCat.of (ULift.{u + 1, 0} (ZMod (ℓ ^ n)))
  let Z_pe := proEtConstObj X Z
  let A_pe := proEtConstObj X A
  let F_inf := (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
    (X.ellAdicSheaf ℓ)
  let homZ : Z_pe ⟶ Φ.obj Z_pe := proEtConstSheafPullbackHom h Z
  let invA : Φ.obj A_pe ⟶ A_pe := proEtConstSheafPullbackInv h A
  let pullInf : Φ.obj F_inf ⟶ F_inf := (ellAdicSheafPullbackIso X ℓ h).hom
  let rn : F_inf ⟶ A_pe := red n
  let x' : Abelian.Ext.{u + 1} Z_pe F_inf 1 := x
  dsimp only [proEtH1AutOfIso]
  change (((Abelian.Ext.mk₀.{u + 1} homZ).comp (x'.mapExactFunctor Φ) (zero_add 1)).comp
      (Abelian.Ext.mk₀.{u + 1} pullInf) (add_zero 1)).comp
      (Abelian.Ext.mk₀.{u + 1} rn) (add_zero 1) =
    ((Abelian.Ext.mk₀.{u + 1} homZ).comp
      ((x'.comp (Abelian.Ext.mk₀.{u + 1} rn) (add_zero 1)).mapExactFunctor Φ)
        (zero_add 1)).comp
      (Abelian.Ext.mk₀.{u + 1} invA) (add_zero 1)
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀]
  rw [Abelian.Ext.comp_assoc (Abelian.Ext.mk₀.{u + 1} homZ) (x'.mapExactFunctor Φ)
    (Abelian.Ext.mk₀.{u + 1} pullInf) (zero_add 1) (add_zero 1) rfl]
  rw [Abelian.Ext.comp_assoc (Abelian.Ext.mk₀.{u + 1} homZ) _ (Abelian.Ext.mk₀.{u + 1} rn)
    (zero_add 1) (add_zero 1) rfl]
  rw [Abelian.Ext.comp_assoc (x'.mapExactFunctor Φ) (Abelian.Ext.mk₀.{u + 1} pullInf)
    (Abelian.Ext.mk₀.{u + 1} rn) (add_zero 1) (add_zero 0) rfl]
  rw [Abelian.Ext.comp_assoc (Abelian.Ext.mk₀.{u + 1} homZ) _ (Abelian.Ext.mk₀.{u + 1} invA)
    (zero_add 1) (add_zero 1) rfl]
  rw [Abelian.Ext.comp_assoc (x'.mapExactFunctor Φ) (Abelian.Ext.mk₀.{u + 1} (Φ.map rn))
    (Abelian.Ext.mk₀.{u + 1} invA) (add_zero 1) (add_zero 0) rfl]
  have hpull' : Φ.map rn ≫ invA = pullInf ≫ rn := hpull h n
  rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_comp_mk₀, hpull']

end EtaleProEtaleComparison

/-! ## Section 2: `milnor_cohomology_iso_lim_etaleH1` and Torsion Bridge -/

private def etaleToProEtH1ZModPow (X : Scheme.{u}) (ℓ n : ℕ) :
    etaleH1 X (ZMod (ℓ ^ n)) ≃+ Sheaf.H.{u + 1} (proEtConstSheaf X (ZMod (ℓ ^ n))) 1 :=
  etaleToProEtH1 X (AddCommGrpCat.of (ULift.{u + 1, 0} (ZMod (ℓ ^ n))))

private lemma etaleToProEtH1ZModPow_cast (X : Scheme.{u}) (ℓ n : ℕ)
    (x : etaleH1 X (ZMod (ℓ ^ (n + 1)))) :
    etaleToProEtH1ZModPow X ℓ n (etaleH1Cast X ℓ n x) =
      Sheaf.H.map.{u + 1} (proEtConstCast X ℓ n) 1 (etaleToProEtH1ZModPow X ℓ (n + 1) x) :=
  etaleToProEtH1_naturality X (zmodPowCastHom.{u} ℓ n) x

private lemma etaleToProEtH1ZModPow_cast_symm (X : Scheme.{u}) (ℓ n : ℕ)
    (y : Sheaf.H.{u + 1} (proEtConstSheaf X (ZMod (ℓ ^ (n + 1)))) 1) :
    etaleH1Cast X ℓ n ((etaleToProEtH1ZModPow X ℓ (n + 1)).symm y) =
      (etaleToProEtH1ZModPow X ℓ n).symm (Sheaf.H.map.{u + 1} (proEtConstCast X ℓ n) 1 y) := by
  apply (etaleToProEtH1ZModPow X ℓ n).injective
  rw [AddEquiv.apply_symm_apply, etaleToProEtH1ZModPow_cast, AddEquiv.apply_symm_apply]

private lemma etaleToProEtH1ZModPow_smul (X : Scheme.{u}) (ℓ n : ℕ) [Fact ℓ.Prime]
    (c : ℤ_[ℓ]) (x : etaleH1 X (ZMod (ℓ ^ n))) :
    etaleToProEtH1ZModPow X ℓ n ((PadicInt.toZModPow n c) • x) =
      Sheaf.H.map.{u + 1}
        (proEtConstSheafSMul X (ZMod (ℓ ^ n)) (PadicInt.toZModPow n c)) 1
        (etaleToProEtH1ZModPow X ℓ n x) :=
  etaleToProEtH1_naturality X (etaleSMulHom.{u} (ZMod (ℓ ^ n)) (PadicInt.toZModPow n c)) x

private lemma etaleToProEtH1ZModPow_equivariant (X : Scheme.{u}) (ℓ n : ℕ) (h : X ≅ X)
    (e : etaleH1 X (ZMod (ℓ ^ n))) :
    etaleToProEtH1ZModPow X ℓ n (etaleH1AutOfIso X (ZMod (ℓ ^ n)) h e) =
      proEtH1AutOfIso X (AddCommGrpCat.of (ULift.{u + 1, 0} (ZMod (ℓ ^ n)))) h
        (etaleToProEtH1ZModPow X ℓ n e) :=
  etaleToProEtH1_equivariant X (ZMod (ℓ ^ n)) h e

private lemma red_smul_apply (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
    (red : ∀ n : ℕ,
      (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ) ⟶ proEtConstSheaf X (ZMod (ℓ ^ n)))
    (hsmul : ∀ (c : ℤ_[ℓ]) (n : ℕ),
      ellAdicCohomologySheafSMul X ℓ c ≫ red n =
        red n ≫ proEtConstSheafSMul X (ZMod (ℓ ^ n)) (PadicInt.toZModPow n c))
    (c : ℤ_[ℓ]) (n : ℕ) (x : X.EllAdicCohomology ℓ 1) :
    Sheaf.H.map.{u + 1} (red n) 1 (c • x) =
      Sheaf.H.map.{u + 1} (proEtConstSheafSMul X (ZMod (ℓ ^ n)) (PadicInt.toZModPow n c)) 1
        (Sheaf.H.map.{u + 1} (red n) 1 x) := by
  let x' : Sheaf.H.{u + 1}
      ((sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ)) 1 := x
  change Sheaf.H.map.{u + 1} (red n) 1
      (Sheaf.H.map.{u + 1} (ellAdicCohomologySheafSMul X ℓ c) 1 x') =
    Sheaf.H.map.{u + 1} (proEtConstSheafSMul X (ZMod (ℓ ^ n)) (PadicInt.toZModPow n c)) 1
      (Sheaf.H.map.{u + 1} (red n) 1 x')
  rw [← Sheaf.H.map_comp_apply.{u + 1} (ellAdicCohomologySheafSMul X ℓ c) (red n) x',
    hsmul c n, Sheaf.H.map_comp_apply.{u + 1}]

private def proEtLimEquivEtaleH1TowerLim (X : Scheme.{u}) (ℓ : ℕ) :
    { y : ∀ n : ℕ, Sheaf.H.{u + 1} (proEtConstSheaf X (ZMod (ℓ ^ n))) 1 //
        ∀ n : ℕ, Sheaf.H.map.{u + 1} (proEtConstCast X ℓ n) 1 (y (n + 1)) = y n } ≃
      (etaleH1Tower X ℓ).lim where
  toFun y := ⟨fun n => (etaleToProEtH1ZModPow X ℓ n).symm (y.1 n), fun n => by
    change etaleH1Cast X ℓ n ((etaleToProEtH1ZModPow X ℓ (n + 1)).symm (y.1 (n + 1))) = _
    rw [etaleToProEtH1ZModPow_cast_symm, y.2 n]⟩
  invFun z := ⟨fun n => etaleToProEtH1ZModPow X ℓ n (z.1 n), fun n =>
    (etaleToProEtH1ZModPow_cast X ℓ n (z.1 (n + 1))).symm.trans
      (congrArg (etaleToProEtH1ZModPow X ℓ n) (z.2 n))⟩
  left_inv y := Subtype.ext (funext fun n => (etaleToProEtH1ZModPow X ℓ n).apply_symm_apply (y.1 n))
  right_inv z := Subtype.ext (funext fun n => (etaleToProEtH1ZModPow X ℓ n).symm_apply_apply (z.1 n))

/-- **Milnor Cohomology Comparison**:
For any connected nonempty scheme `X` and prime `ℓ`, given the pro-étale Milnor short exact
sequence data from `ellAdicSheaf_ses_proEtale`, constructs a `ℤ_[ℓ]`-linear isomorphism
`Ψ : X.EllAdicCohomology ℓ 1 ≃ₗ[ℤ_[ℓ]] (etaleH1Tower X ℓ).lim` compatible with every
scheme automorphism `h : X ≅ X`. -/
theorem milnor_cohomology_iso_lim_etaleH1 (X : Scheme.{u})
    [ConnectedSpace X] [Nonempty X] (ℓ : ℕ) [Fact ℓ.Prime]
    (red : ∀ n : ℕ,
      (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ) ⟶ proEtConstSheaf X (ZMod (ℓ ^ n)))
    (hcompat : ∀ n : ℕ, red (n + 1) ≫ proEtConstCast X ℓ n = red n)
    (hS : (proEtMilnorShortComplex X ℓ red hcompat).ShortExact)
    (hsmul : ∀ (c : ℤ_[ℓ]) (n : ℕ),
      ellAdicCohomologySheafSMul X ℓ c ≫ red n =
        red n ≫ proEtConstSheafSMul X (ZMod (ℓ ^ n)) (PadicInt.toZModPow n c))
    (hpull : ∀ (h : X ≅ X) (n : ℕ),
      (proEtSheafEquiv h).functor.map (red n) ≫
          proEtConstSheafPullbackInv h (AddCommGrpCat.of (ULift.{u + 1, 0} (ZMod (ℓ ^ n)))) =
        (ellAdicSheafPullbackIso X ℓ h).hom ≫ red n) :
    ∃ (Ψ : X.EllAdicCohomology ℓ 1 ≃ₗ[ℤ_[ℓ]] (etaleH1Tower X ℓ).lim),
      ∀ (h : X ≅ X) (x : X.EllAdicCohomology ℓ 1) (n : ℕ),
        (Ψ (ellAdicAutOfSchemeIso X ℓ 1 h x)).1 n =
          etaleH1AutOfIso X (ZMod (ℓ ^ n)) h ((Ψ x).1 n) := by
  let redLim : X.EllAdicCohomology ℓ 1 →
      { y : ∀ n : ℕ, Sheaf.H.{u + 1} (proEtConstSheaf X (ZMod (ℓ ^ n))) 1 //
          ∀ n : ℕ, Sheaf.H.map.{u + 1} (proEtConstCast X ℓ n) 1 (y (n + 1)) = y n } :=
    fun x => ⟨fun n => Sheaf.H.map.{u + 1} (red n) 1 x, fun n => by
      let x' : Sheaf.H.{u + 1}
          ((sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
            (X.ellAdicSheaf ℓ)) 1 := x
      change Sheaf.H.map.{u + 1} (proEtConstCast X ℓ n) 1
          (Sheaf.H.map.{u + 1} (red (n + 1)) 1 x') =
        Sheaf.H.map.{u + 1} (red n) 1 x'
      rw [← Sheaf.H.map_comp_apply.{u + 1}, hcompat n]⟩
  let Ψfun : X.EllAdicCohomology ℓ 1 → (etaleH1Tower X ℓ).lim :=
    (proEtLimEquivEtaleH1TowerLim X ℓ) ∘ redLim
  have hΨ_bij : Function.Bijective Ψfun :=
    (proEtLimEquivEtaleH1TowerLim X ℓ).bijective.comp
      (proEtMilnor_red_bijective X ℓ red hcompat hS)
  let Ψlin : X.EllAdicCohomology ℓ 1 →ₗ[ℤ_[ℓ]] (etaleH1Tower X ℓ).lim :=
    { toFun := Ψfun
      map_add' := fun x y => Subtype.ext (funext fun n => by
        let x' : Sheaf.H.{u + 1}
            ((sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
              (X.ellAdicSheaf ℓ)) 1 := x
        let y' : Sheaf.H.{u + 1}
            ((sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
              (X.ellAdicSheaf ℓ)) 1 := y
        change (etaleToProEtH1ZModPow X ℓ n).symm (Sheaf.H.map.{u + 1} (red n) 1 (x' + y')) =
          (etaleToProEtH1ZModPow X ℓ n).symm (Sheaf.H.map.{u + 1} (red n) 1 x') +
            (etaleToProEtH1ZModPow X ℓ n).symm (Sheaf.H.map.{u + 1} (red n) 1 y')
        rw [map_add, map_add])
      map_smul' := fun c x => Subtype.ext (funext fun n => by
        apply (etaleToProEtH1ZModPow X ℓ n).injective
        change (etaleToProEtH1ZModPow X ℓ n)
            ((etaleToProEtH1ZModPow X ℓ n).symm (Sheaf.H.map.{u + 1} (red n) 1 (c • x))) =
          (etaleToProEtH1ZModPow X ℓ n)
            ((PadicInt.toZModPow n c) •
              (etaleToProEtH1ZModPow X ℓ n).symm (Sheaf.H.map.{u + 1} (red n) 1 x))
        rw [AddEquiv.apply_symm_apply, etaleToProEtH1ZModPow_smul, AddEquiv.apply_symm_apply,
          red_smul_apply X ℓ red hsmul c n x]) }
  refine ⟨LinearEquiv.ofBijective Ψlin hΨ_bij, fun h x n => ?_⟩
  apply (etaleToProEtH1ZModPow X ℓ n).injective
  change (etaleToProEtH1ZModPow X ℓ n)
      ((etaleToProEtH1ZModPow X ℓ n).symm
        (Sheaf.H.map.{u + 1} (red n) 1 (ellAdicAutOfSchemeIso X ℓ 1 h x))) =
    (etaleToProEtH1ZModPow X ℓ n)
      (etaleH1AutOfIso X (ZMod (ℓ ^ n)) h
        ((etaleToProEtH1ZModPow X ℓ n).symm (Sheaf.H.map.{u + 1} (red n) 1 x)))
  rw [AddEquiv.apply_symm_apply, red_intertwines_aut X ℓ red hpull h n x,
    etaleToProEtH1ZModPow_equivariant X ℓ n h, AddEquiv.apply_symm_apply]

/-- Equip `geomBaseChange H` with a `SmoothCurve (AlgebraicClosure K)` structure via the
pullback-symmetry isomorphism `geomBaseChange H ≅ (H.baseChange (AlgebraicClosure K)).toScheme`. -/
def geomBaseChangeSmoothCurve {K : Type u} [Field K] (H : SmoothCurve K) :
    SmoothCurve (AlgebraicClosure K) := by
  let Hbar := H.baseChange (AlgebraicClosure K)
  let iso : geomBaseChange H ≅ Hbar.toScheme := (Limits.pullbackSymmetry _ _).symm
  have _ : IsProper Hbar.str := Hbar.proper
  have hprop : IsProper (iso.hom ≫ Hbar.str) := IsProper.instCompScheme iso.hom Hbar.str
  have _ : GeometricallyConnected Hbar.str := Hbar.geometricallyConnected
  have _ : UniversallyOpen Hbar.str := by
    have _ := Hbar.smoothRelDim
    infer_instance
  have hgc_iso : GeometricallyConnected iso.hom := by
    refine ⟨fun k _ f P fst snd hp => ?_⟩
    have _ : IsIso snd := by
      rw [← hp.isoPullback_hom_snd]
      infer_instance
    let e : P ≅ Spec (.of k) := asIso snd
    let homeo := Scheme.homeoOfIso e.symm
    have _ : ConnectedSpace (Spec (.of k)) := inferInstance
    refine connectedSpace_iff_univ.mpr ?_
    have himg : (homeo '' Set.univ) = Set.univ := by
      rw [Set.image_univ]; exact homeo.surjective.range_eq
    rw [← himg]
    exact homeo.isConnected_image.mpr isConnected_univ
  have hgc : GeometricallyConnected (iso.hom ≫ Hbar.str) :=
    GeometricallyConnected.comp iso.hom Hbar.str
  have hsm : SmoothOfRelativeDimension 1 (iso.hom ≫ Hbar.str) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hU, V, hV, hx, e, hstd⟩ :=
      Hbar.smoothRelDim.exists_isStandardSmoothOfRelativeDimension (iso.hom.base x)
    have he' : (TopologicalSpace.Opens.map iso.hom.base).obj V ≤
        (TopologicalSpace.Opens.map (iso.hom ≫ Hbar.str).base).obj U :=
      fun z hz => e hz
    refine ⟨U, hU, (TopologicalSpace.Opens.map iso.hom.base).obj V, hV.preimage iso.hom, hx, he',
      ?_⟩
    have happ' : (iso.hom ≫ Hbar.str).appLE U
        ((TopologicalSpace.Opens.map iso.hom.base).obj V) he' =
        Hbar.str.appLE U V e ≫ iso.hom.app V := by
      rw [Scheme.Hom.comp_appLE]
      have h1 : Hbar.str.appLE U V e =
          Hbar.str.app U ≫ Hbar.toScheme.presheaf.map (homOfLE e).op := rfl
      have h2 : iso.hom.appLE ((TopologicalSpace.Opens.map Hbar.str.base).obj U)
            ((TopologicalSpace.Opens.map iso.hom.base).obj V) he' =
          Hbar.toScheme.presheaf.map (homOfLE e).op ≫ iso.hom.app V := by
        dsimp [Scheme.Hom.appLE]
        exact (iso.hom.naturality (homOfLE e).op).symm
      rw [h1, h2, Category.assoc]
    rw [happ']
    have happ : (Hbar.str.appLE U V e ≫ iso.hom.app V).hom =
        (iso.hom.app V).hom.comp (Hbar.str.appLE U V e).hom := rfl
    rw [happ]
    have _ : IsIso (iso.hom.app V) := inferInstance
    let R₁ := Hbar.toScheme.presheaf.obj (op V)
    let R₂ := (geomBaseChange H).presheaf.obj
      (op ((TopologicalSpace.Opens.map iso.hom.base).obj V))
    let re : R₁ ≃+* R₂ := (asIso (iso.hom.app V)).commRingCatIsoToRingEquiv
    let _ : Algebra R₁ R₂ := re.toRingHom.toAlgebra
    have h0 : RingHom.IsStandardSmoothOfRelativeDimension 0 (iso.hom.app V).hom := by
      let ae : R₁ ≃ₐ[R₁] R₂ := { re with commutes' := fun _ => rfl }
      have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 R₁ R₁ :=
        Algebra.IsStandardSmoothOfRelativeDimension.id _
      exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 0 ae
    simpa using RingHom.IsStandardSmoothOfRelativeDimension.comp h0 hstd
  exact ⟨geomBaseChange H, iso.hom ≫ Hbar.str, hsm, hprop, hgc⟩

private lemma geomBaseChange_connected_nonempty {K : Type u} [Field K] (H : SmoothCurve K) :
    ConnectedSpace (geomBaseChange H) ∧ Nonempty (geomBaseChange H) := by
  let y : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have hconn : ConnectedSpace (geomBaseChange H) :=
    H.geometricallyConnected.geometrically_connectedSpace y
      (Limits.pullback.fst H.str y) (Limits.pullback.snd H.str y)
      (IsPullback.of_hasPullback H.str y)
  exact ⟨hconn, hconn.toNonempty⟩

/-- **Torsion Bridge for `elladicH1` given finite-free constant-rank mod-`ℓ^n` `etaleH1`**:
Combines `ellAdicSheaf_ses_proEtale`, `milnor_cohomology_iso_lim_etaleH1`, and
`inverseLimit_zmodPow_free_algebra` to deduce finite dimensionality, rank, trace lifting, and
trivial-action lifting on `elladicH1 H ℓ`. -/
theorem elladicH1_torsion_bridge_of_etaleH1_free (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (H : SmoothCurve K)
    (hfin : ∀ n : ℕ, 1 ≤ n → Finite (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))))
    (hfree : ∀ n : ℕ, 1 ≤ n →
      Module.Free (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))))
    (hrank : ∀ n : ℕ, 1 ≤ n →
      Module.finrank (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) =
        Module.finrank (ZMod ℓ) (etaleH1 (geomBaseChange H) (ZMod ℓ)))
    (hsurj : ∀ n : ℕ, 1 ≤ n → Function.Surjective (etaleH1Cast (geomBaseChange H) ℓ n)) :
    Module.Finite ℚ_[ℓ] (elladicH1 H ℓ) ∧
    (∀ (r : ℕ),
      (∀ n : ℕ, 1 ≤ n →
        Module.Free (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) ∧
        Module.finrank (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) = r) →
      Module.finrank ℚ_[ℓ] (elladicH1 H ℓ) = r) ∧
    (∀ (σ : Field.absoluteGaloisGroup K) (z : ℤ),
      (∀ n : ℕ, 1 ≤ n →
        LinearMap.trace (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n)))
          (etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H σ)) =
            (z : ZMod (ℓ ^ n))) →
      LinearMap.trace ℚ_[ℓ] (elladicH1 H ℓ) (elladicH1Rep H ℓ σ) = (z : ℚ_[ℓ])) ∧
    (∀ (τ : Field.absoluteGaloisGroup K),
      (∀ n : ℕ, 1 ≤ n →
        etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H τ) = LinearMap.id) →
      elladicH1Rep H ℓ τ = 1) := by
  obtain ⟨hconn, hne⟩ := geomBaseChange_connected_nonempty H
  have _ : ConnectedSpace (geomBaseChange H) := hconn
  have _ : Nonempty (geomBaseChange H) := hne
  obtain ⟨red, hcompat, hses, hsmul, hpull⟩ := ellAdicSheaf_ses_proEtale (geomBaseChange H) ℓ
  obtain ⟨Ψ, hΨ_aut⟩ :=
    milnor_cohomology_iso_lim_etaleH1 (geomBaseChange H) ℓ red hcompat hses hsmul hpull
  let r₀ := Module.finrank (ZMod ℓ) (etaleH1 (geomBaseChange H) (ZMod ℓ))
  obtain ⟨_, _, _, h4_qfin, h4_qrank, h4_maps⟩ :=
    inverseLimit_zmodPow_free_algebra ℓ (etaleH1Tower (geomBaseChange H) ℓ) r₀
      hfin hfree hrank hsurj
  let eV : elladicH1 H ℓ ≃ₗ[ℚ_[ℓ]]
      TensorProduct ℤ_[ℓ] ℚ_[ℓ] (etaleH1Tower (geomBaseChange H) ℓ).lim :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ_[ℓ] ℚ_[ℓ]) Ψ
  have heV_tmul : ∀ (a : ℚ_[ℓ]) (z : (geomBaseChange H).EllAdicCohomology ℓ 1),
      eV (a ⊗ₜ[ℤ_[ℓ]] z) = a ⊗ₜ[ℤ_[ℓ]] Ψ z := fun _ _ => rfl
  have heV_symm : ∀ (a : ℚ_[ℓ]) (y : (etaleH1Tower (geomBaseChange H) ℓ).lim),
      eV.symm (a ⊗ₜ[ℤ_[ℓ]] y) = a ⊗ₜ[ℤ_[ℓ]] Ψ.symm y := by
    intro a y
    apply eV.injective
    rw [eV.apply_symm_apply, heV_tmul, Ψ.apply_symm_apply]
  have hconj_gen :
      ∀ (g : elladicH1 H ℓ →ₗ[ℚ_[ℓ]] elladicH1 H ℓ)
        (f : (geomBaseChange H).EllAdicCohomology ℓ 1 →ₗ[ℤ_[ℓ]]
          (geomBaseChange H).EllAdicCohomology ℓ 1),
        (∀ (a : ℚ_[ℓ]) (z : (geomBaseChange H).EllAdicCohomology ℓ 1),
          g (a ⊗ₜ[ℤ_[ℓ]] z) = a ⊗ₜ[ℤ_[ℓ]] f z) →
        eV.conj g = LinearMap.baseChange ℚ_[ℓ] (Ψ.conj f) := by
    intro g f hg
    apply LinearMap.restrictScalars_injective ℤ_[ℓ]
    apply TensorProduct.ext'
    intro a y
    dsimp only [LinearMap.restrictScalars_apply]
    rw [LinearMap.baseChange_tmul]
    change eV (g (eV.symm (a ⊗ₜ[ℤ_[ℓ]] y))) = a ⊗ₜ[ℤ_[ℓ]] Ψ (f (Ψ.symm y))
    rw [heV_symm, hg, heV_tmul]
  have _ : Module.Finite ℚ_[ℓ]
      (TensorProduct ℤ_[ℓ] ℚ_[ℓ] (etaleH1Tower (geomBaseChange H) ℓ).lim) := h4_qfin
  refine ⟨Module.Finite.equiv eV.symm, ?_, ?_, ?_⟩
  · intro r hr
    have hr0 : r₀ = r := by
      have h1 := (hr 1 le_rfl).2
      rw [pow_one] at h1
      exact h1
    rw [LinearEquiv.finrank_eq eV, h4_qrank, hr0]
  · intro σ z htr
    let φ : (etaleH1Tower (geomBaseChange H) ℓ).lim →ₗ[ℤ_[ℓ]]
        (etaleH1Tower (geomBaseChange H) ℓ).lim :=
      Ψ.conj (ellAdicAutOfSchemeIso (geomBaseChange H) ℓ 1 (baseGalIso H σ))
    let φ_n : ∀ n : ℕ, (etaleH1Tower (geomBaseChange H) ℓ).M n →ₗ[ZMod (ℓ ^ n)]
        (etaleH1Tower (geomBaseChange H) ℓ).M n :=
      fun n => etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H σ)
    have hφ_compat : ∀ (n : ℕ) (x : (etaleH1Tower (geomBaseChange H) ℓ).lim),
        (φ x).1 n = φ_n n (x.1 n) := by
      intro n x
      dsimp [φ, φ_n, LinearEquiv.conj_apply]
      rw [hΨ_aut (baseGalIso H σ) (Ψ.symm x) n, Ψ.apply_symm_apply]
      rfl
    have htr_lim := (h4_maps φ φ_n hφ_compat).1 z htr
    have hconj : eV.conj (elladicH1Rep H ℓ σ) = LinearMap.baseChange ℚ_[ℓ] φ :=
      hconj_gen (elladicH1Rep H ℓ σ)
        (ellAdicAutOfSchemeIso (geomBaseChange H) ℓ 1 (baseGalIso H σ)) (fun _ _ => rfl)
    rw [← LinearMap.trace_conj' (elladicH1Rep H ℓ σ) eV, hconj]
    exact htr_lim
  · intro τ hid
    let φ : (etaleH1Tower (geomBaseChange H) ℓ).lim →ₗ[ℤ_[ℓ]]
        (etaleH1Tower (geomBaseChange H) ℓ).lim :=
      Ψ.conj (ellAdicAutOfSchemeIso (geomBaseChange H) ℓ 1 (baseGalIso H τ))
    let φ_n : ∀ n : ℕ, (etaleH1Tower (geomBaseChange H) ℓ).M n →ₗ[ZMod (ℓ ^ n)]
        (etaleH1Tower (geomBaseChange H) ℓ).M n :=
      fun n => etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H τ)
    have hφ_compat : ∀ (n : ℕ) (x : (etaleH1Tower (geomBaseChange H) ℓ).lim),
        (φ x).1 n = φ_n n (x.1 n) := by
      intro n x
      dsimp [φ, φ_n, LinearEquiv.conj_apply]
      rw [hΨ_aut (baseGalIso H τ) (Ψ.symm x) n, Ψ.apply_symm_apply]
      rfl
    have hid_lim := (h4_maps φ φ_n hφ_compat).2 hid
    have hconj : eV.conj (elladicH1Rep H ℓ τ) = 1 :=
      (hconj_gen (elladicH1Rep H ℓ τ)
        (ellAdicAutOfSchemeIso (geomBaseChange H) ℓ 1 (baseGalIso H τ))
        (fun _ _ => rfl)).trans hid_lim.2
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun hconj (eV x)
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Module.End.one_apply] at hx
    exact eV.injective hx

end SimplyBranched.Conductors.DDMM
