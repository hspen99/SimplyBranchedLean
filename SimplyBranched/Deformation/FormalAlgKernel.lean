/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgDuality
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentIffFinitePresentation
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.StalkFiniteType.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
public import StacksFrontier.Topology.Sheaves.RingedSpace.ModulePullbackStalkAdjunction

/-!
# Duality base change, reflexivity, and kernels of epimorphisms onto finite locally free modules

This module proves:
* `isIso_pullbackDualHom` / `pullbackDualIso`: `(pullback f).obj (dualMod M) ≅ dualMod ((pullback f).obj M)`
  when `M` is finite locally free of rank `r`.
* `dualTwistAtIso`: `dualMod (twistAt D hproj A m) ≅ twistAt D hproj A (-m)`.
* `toDoubleDualIso` & `pullback_toDoubleDualMod`: reflexivity `M ≅ dualMod (dualMod M)` compatible
  with pullback.
* `shortExact_pullback_of_isFiniteLocallyFree_target`,
  `pullback_kernel_iso_of_epi_of_isFiniteLocallyFree_target`, and
  `isFiniteLocallyFree_kernel_of_shortExact`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

section DualStalkAndPullback

lemma schemeMod_germ_smul {X : Scheme.{u}} (F : X.Modules) (x : X) (W : X.Opens) (hxW : x ∈ W)
    (r : X.ringCatSheaf.obj.obj (op W)) (m : F.val.obj (op W)) :
    TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) F.val.presheaf W x hxW (r • m) =
      ((X.presheaf.germ W x hxW).hom (r : Γ(X, W))) •
        TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) F.val.presheaf W x hxW m := by
  let rΓ : Γ(X, W) := r
  exact PresheafOfModules.germ_smul (R := X.sheaf.obj) (M := F.val) x W hxW rΓ m

/-- Over any commutative ring `R`, a linear map between rank-`r` free modules whose composition
with an evaluation map sends a basis to the standard dual basis in `Fin r → R` is bijective. -/
theorem linearMap_bijective_of_dual_pairing {R : Type u} [CommRing R] {r : ℕ}
    {P Q : Type u} [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]
    (eP : P ≃ₗ[R] (Fin r → R)) (eQ : Q ≃ₗ[R] (Fin r → R))
    (f : P →ₗ[R] Q) (ev : Q →ₗ[R] (Fin r → R))
    (heval : ∀ i j : Fin r, ev (f (eP.symm (Pi.single i 1))) j = if i = j then 1 else 0) :
    Function.Bijective f := by
  have hevf : (ev.comp f).comp eP.symm.toLinearMap = LinearMap.id := by
    apply (Pi.basisFun R (Fin r)).ext
    intro i
    ext j
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
      Pi.basisFun_apply]
    simpa [Pi.single_apply, eq_comm] using heval i j
  have hbi_evf : Function.Bijective (ev.comp f) := by
    have hcomp : ev.comp f = eP.toLinearMap := by
      calc ev.comp f = (ev.comp f).comp (eP.symm.toLinearMap.comp eP.toLinearMap) := by
            ext x; simp
        _ = ((ev.comp f).comp eP.symm.toLinearMap).comp eP.toLinearMap := rfl
        _ = eP.toLinearMap := by rw [hevf, LinearMap.id_comp]
    rw [hcomp]
    exact eP.bijective
  have hev_surj : Function.Surjective ev :=
    Function.Surjective.of_comp hbi_evf.2
  have hev_end_bij : Function.Bijective (ev.comp eQ.symm.toLinearMap) :=
    OrzechProperty.bijective_of_surjective_endomorphism _
      (hev_surj.comp eQ.symm.surjective)
  have hev_bi : Function.Bijective ev := by
    have : ev = (ev.comp eQ.symm.toLinearMap).comp eQ.toLinearMap := by
      ext x; simp
    rw [this]
    exact hev_end_bij.comp eQ.bijective
  exact ⟨fun a b hab => hbi_evf.1 (by simp [hab]), fun q =>
    let ⟨p, hp⟩ := hbi_evf.2 (ev q)
    ⟨p, hev_bi.1 hp⟩⟩

/-- Stalk-level linear equivalence `(stalk M x) ≃ₗ[𝒪_{X,x}] (Fin r → 𝒪_{X,x})` when `M` is
finite locally free of rank `r`. -/
theorem stalkLinearEquivFinOfRank {X : Scheme.{u}} (M : X.Modules) (r : ℕ)
    (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r) (x : X) :
    Nonempty (ToType (TopCat.Presheaf.stalk M.val.presheaf x) ≃ₗ[ToType (X.presheaf.stalk x)]
      (Fin r → ToType (X.presheaf.stalk x))) := by
  obtain ⟨U, hxU, ⟨eU⟩⟩ := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff M r).mpr hM x
  obtain ⟨σ, _, ⟨hI⟩⟩ :=
    Scheme.Modules.exists_generatingSections_of_restrict_iso_of_rank M U r eU
  obtain ⟨e⟩ := Stacks.StalkFreeBridge.nonempty_stalkLinearEquiv U M σ hxU
  have _ : Finite σ.I := (Equiv.finite_iff hI).mpr inferInstance
  exact ⟨e.trans ((Finsupp.linearEquivFunOnFinite (ToType (X.presheaf.stalk x))
    (ToType (X.presheaf.stalk x)) σ.I).trans
    (LinearEquiv.funCongrLeft (ToType (X.presheaf.stalk x))
      (ToType (X.presheaf.stalk x)) hI.symm))⟩

def dualStalkEvalCocone {X : Scheme.{u}} (E : X.Modules) {r : ℕ}
    (U : X.Opens) (x : X) (hxU : x ∈ U) (b : Fin r → Γ(E, U)) (j : Fin r) :
    Cocone ((OpenNhds.inclusion x).op ⋙ (dualMod E).val.presheaf) where
  pt := (forget₂ RingCat.{u} AddCommGrpCat.{u}).obj
    ((forget₂ CommRingCat.{u} RingCat.{u}).obj (X.presheaf.stalk x))
  ι :=
    { app := fun W =>
        let V : X.Opens := W.unop.1 ⊓ U
        have hxV : x ∈ V := ⟨W.unop.2, hxU⟩
        AddCommGrpCat.ofHom
          { toFun := fun α : (dualMod E).val.obj (op W.unop.1) =>
              (X.presheaf.germ V x hxV).hom (@unitValToΓ X V
                (((α.app (op (Over.mk (homOfLE (inf_le_left : V ≤ W.unop.1))))).hom
                  (E.presheaf.map (homOfLE (inf_le_right : V ≤ U)).op (b j)))))
            map_add' := fun _ _ => map_add (X.presheaf.germ V x hxV).hom _ _
            map_zero' := map_zero (X.presheaf.germ V x hxV).hom }
      naturality := fun {W₁ W₂} i => by
        ext α
        dsimp
        let α₁ : (dualMod E).val.obj (op W₁.unop.1) := α
        let V₁ : X.Opens := W₁.unop.1 ⊓ U
        let V₂ : X.Opens := W₂.unop.1 ⊓ U
        have hx₁ : x ∈ V₁ := ⟨W₁.unop.2, hxU⟩
        have hx₂ : x ∈ V₂ := ⟨W₂.unop.2, hxU⟩
        have hV₂₁ : V₂ ≤ V₁ := inf_le_inf_right U (leOfHom i.unop)
        let jOp : (op W₁.unop.1 : (X.Opens)ᵒᵖ) ⟶ op W₂.unop.1 := (OpenNhds.inclusion x).op.map i
        let W₂over : (Over W₂.unop.1)ᵒᵖ := op (Over.mk (homOfLE (inf_le_left : V₂ ≤ W₂.unop.1)))
        let A : Over W₁.unop.1 := (Over.map jOp.unop).obj W₂over.unop
        let B : Over W₁.unop.1 := Over.mk (homOfLE (inf_le_left : V₁ ≤ W₁.unop.1))
        let fOver : A ⟶ B := Over.homMk (homOfLE hV₂₁) (Subsingleton.elim _ _)
        let eV₁ : E.val.obj (op V₁) :=
          E.presheaf.map (homOfLE (inf_le_right : V₁ ≤ U)).op (b j)
        let eV₂ : E.val.obj (op V₂) :=
          E.presheaf.map (homOfLE (inf_le_right : V₂ ≤ U)).op (b j)
        have hαnat := congrArg (@unitValToΓ X V₂)
          (ConcreteCategory.congr_hom (α₁.naturality fOver.op) eV₁)
        have hresE : E.presheaf.map (homOfLE hV₂₁).op eV₁ = eV₂ :=
          (ConcreteCategory.congr_hom (E.presheaf.map_comp _ _).symm (b j)).trans
            (congrArg (fun φ => (E.presheaf.map φ).hom (b j))
              (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))
        have hmap := congrArg (@unitValToΓ X V₂) (dualMod_map_app jOp α₁ W₂over eV₂)
        have hleft : @unitValToΓ X V₂
            (((((dualMod E).val.map jOp) α₁).app W₂over).hom eV₂) =
            (X.presheaf.map (homOfLE hV₂₁).op).hom (@unitValToΓ X V₁
              ((α₁.app (op B)).hom eV₁)) := by
          refine hmap.trans ?_
          have hmid : @unitValToΓ X V₂ ((α₁.app (op A)).hom eV₂) =
              (X.presheaf.map (homOfLE hV₂₁).op).hom (@unitValToΓ X V₁
                ((α₁.app (op B)).hom eV₁)) := by
            rw [← hresE]
            exact hαnat
          exact hmid
        calc (X.presheaf.germ V₂ x hx₂).hom _
            = (X.presheaf.germ V₂ x hx₂).hom (X.presheaf.map (homOfLE hV₂₁).op _) :=
              congrArg (X.presheaf.germ V₂ x hx₂).hom hleft
          _ = (X.presheaf.germ V₁ x hx₁).hom _ :=
              X.presheaf.germ_res_apply (homOfLE hV₂₁) x hx₂ _ }

def dualStalkEvalCoord {X : Scheme.{u}} (E : X.Modules) {r : ℕ}
    (U : X.Opens) (x : X) (hxU : x ∈ U) (b : Fin r → Γ(E, U)) (j : Fin r) :
    TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (dualMod E).val.presheaf x ⟶
      (forget₂ RingCat.{u} AddCommGrpCat.{u}).obj
        ((forget₂ CommRingCat.{u} RingCat.{u}).obj (X.presheaf.stalk x)) :=
  colimit.desc _ (dualStalkEvalCocone E U x hxU b j)

@[simp]
lemma dualStalkEvalCoord_germ {X : Scheme.{u}} (E : X.Modules) {r : ℕ}
    (U W : X.Opens) (x : X) (hxU : x ∈ U) (hxW : x ∈ W) (b : Fin r → Γ(E, U)) (j : Fin r)
    (s : (dualMod E).val.obj (op W)) :
    (dualStalkEvalCoord E U x hxU b j).hom
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (dualMod E).val.presheaf W x hxW s) =
      (X.presheaf.germ (W ⊓ U) x ⟨hxW, hxU⟩).hom (@unitValToΓ X (W ⊓ U)
        (((s.app (op (Over.mk (homOfLE inf_le_left)))).hom
          (E.presheaf.map (homOfLE inf_le_right).op (b j))))) :=
  colimit.ι_desc_apply (dualStalkEvalCocone E U x hxU b j) (op (⟨W, hxW⟩ : OpenNhds x)) s

private theorem dualStalkEvalCoord_smul {X : Scheme.{u}} (E : X.Modules) {r : ℕ}
    (U : X.Opens) (x : X) (hxU : x ∈ U) (b : Fin r → Γ(E, U)) (j : Fin r)
    (r0 : ToType (X.presheaf.stalk x))
    (α : ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (dualMod E).val.presheaf x)) :
    (dualStalkEvalCoord E U x hxU b j).hom (r0 • α) =
      r0 * (dualStalkEvalCoord E U x hxU b j).hom α := by
  obtain ⟨W₁, hx₁, r', rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r0
  obtain ⟨W₂, hx₂, α', rfl⟩ := TopCat.Presheaf.exists_germ_eq (dualMod E).val.presheaf α
  let W := W₁ ⊓ W₂ ⊓ U
  have hxW : x ∈ W := ⟨⟨hx₁, hx₂⟩, hxU⟩
  have hW₁ : W ≤ W₁ := inf_le_left.trans inf_le_left
  have hW₂ : W ≤ W₂ := inf_le_left.trans inf_le_right
  let rW : Γ(X, W) := (X.presheaf.map (homOfLE hW₁).op).hom r'
  let rO : X.ringCatSheaf.obj.obj (op W) := rW
  let αW : (dualMod E).val.obj (op W) := (dualMod E).val.presheaf.map (homOfLE hW₂).op α'
  have hr : X.presheaf.germ W₁ x hx₁ r' = X.presheaf.germ W x hxW rW :=
    (X.presheaf.germ_res_apply (homOfLE hW₁) x hxW r').symm
  have hα : TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (dualMod E).val.presheaf W₂ x hx₂ α' =
      TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (dualMod E).val.presheaf W x hxW αW :=
    (TopCat.Presheaf.germ_res_apply (dualMod E).val.presheaf (homOfLE hW₂) x hxW α').symm
  have hsm_germ := schemeMod_germ_smul (dualMod E) x W hxW rO αW
  rw [hr, hα, ← hsm_germ, dualStalkEvalCoord_germ, dualStalkEvalCoord_germ]
  have hsm := dualMod_smul_app W rO αW
    (op (Over.mk (homOfLE (inf_le_left : W ⊓ U ≤ W))))
    (E.presheaf.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op (b j))
  rw [hsm, map_mul]
  congr 1
  exact X.presheaf.germ_res_apply (homOfLE (inf_le_left : W ⊓ U ≤ W)) x ⟨hxW, hxU⟩ rW

/-- Given sections `b : Fin r → Γ(E, U)` over an open `U ∋ x`, build the `𝒪_{X,x}`-linear map
`(dualMod E)_x →ₗ[𝒪_{X,x}] (Fin r → 𝒪_{X,x})` evaluating germs at `b_j`. -/
def dualStalkEval {X : Scheme.{u}} (E : X.Modules) {r : ℕ}
    (U : X.Opens) (x : X) (hxU : x ∈ U) (b : Fin r → Γ(E, U)) :
    ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (dualMod E).val.presheaf x) →ₗ[ToType (X.presheaf.stalk x)]
      (Fin r → ToType (X.presheaf.stalk x)) :=
  LinearMap.mk
    { toFun := fun α j => (dualStalkEvalCoord E U x hxU b j).hom α
      map_add' := fun α β => by ext j; exact map_add (dualStalkEvalCoord E U x hxU b j).hom α β }
    (fun r0 α => by
      ext j
      exact (dualStalkEvalCoord_smul E U x hxU b j r0 α).trans
        (smul_eq_mul r0 ((dualStalkEvalCoord E U x hxU b j).hom α : ToType (X.presheaf.stalk x))).symm)

lemma dualStalkEval_apply {X : Scheme.{u}} (E : X.Modules) {r : ℕ}
    (U : X.Opens) (x : X) (hxU : x ∈ U) (b : Fin r → Γ(E, U))
    (α : ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (dualMod E).val.presheaf x)) (j : Fin r) :
    dualStalkEval E U x hxU b α j = (dualStalkEvalCoord E U x hxU b j).hom α := rfl

@[simp]
theorem dualStalkEval_germ {X : Scheme.{u}} (E : X.Modules) {r : ℕ}
    (U W : X.Opens) (x : X) (hxU : x ∈ U) (hxW : x ∈ W) (hWU : W ≤ U)
    (b : Fin r → Γ(E, U)) (α : Γ(dualMod E, W)) (j : Fin r) :
    dualStalkEval E U x hxU b
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (dualMod E).val.presheaf W x hxW α) j =
      (X.presheaf.germ W x hxW).hom (@unitValToΓ X W
        (((α.app (op (Over.mk (𝟙 W)))).hom (E.presheaf.map (homOfLE hWU).op (b j))))) :=
  have hnat := congrArg (@unitValToΓ X (W ⊓ U))
    (ConcreteCategory.congr_hom
      (α.naturality (Over.homMk (homOfLE (inf_le_left : W ⊓ U ≤ W)) :
        Over.mk (homOfLE (inf_le_left : W ⊓ U ≤ W)) ⟶ Over.mk (𝟙 W)).op)
      (E.presheaf.map (homOfLE hWU).op (b j)))
  have hE : E.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op
      (E.presheaf.map (homOfLE hWU).op (b j)) =
      E.presheaf.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op (b j) :=
    (ConcreteCategory.congr_hom (E.presheaf.map_comp _ _).symm (b j)).trans
      (congrArg (fun φ => (E.presheaf.map φ).hom (b j))
        (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))
  have hnat' : @unitValToΓ X (W ⊓ U)
        ((α.app (op (Over.mk (homOfLE (inf_le_left : W ⊓ U ≤ W))))).hom
          (E.presheaf.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op (b j))) =
      (X.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op).hom (@unitValToΓ X W
        ((α.app (op (Over.mk (𝟙 W)))).hom (E.presheaf.map (homOfLE hWU).op (b j)))) :=
    (congrArg (fun z => @unitValToΓ X (W ⊓ U)
      ((α.app (op (Over.mk (homOfLE (inf_le_left : W ⊓ U ≤ W))))).hom z)) hE.symm).trans hnat
  (dualStalkEval_apply E U x hxU b _ j).trans
    ((dualStalkEvalCoord_germ E U W x hxU hxW b j α).trans
      ((congrArg (X.presheaf.germ (W ⊓ U) x ⟨hxW, hxU⟩).hom hnat').trans
        (X.presheaf.germ_res_apply (homOfLE inf_le_left) x ⟨hxW, hxU⟩ _)))

def dualBasisDualIso {X : Scheme.{u}} (M : X.Modules) (V : X.Opens) (r : ℕ)
    (eM : (Scheme.Modules.restrictFunctor V.ι).obj M ≅
      biproductMod r (SheafOfModules.unit V.toScheme.ringCatSheaf)) :
    (Scheme.Modules.restrictFunctor V.ι).obj (dualMod M) ≅
      biproductMod r (SheafOfModules.unit V.toScheme.ringCatSheaf) :=
  let unitV : V.toScheme.Modules := SheafOfModules.unit V.toScheme.ringCatSheaf
  restrictDualIso V M ≪≫ dualIsoMod eM ≪≫ dualBiproductIso r unitV ≪≫
    biproduct.mapIso (C := V.toScheme.Modules)
      (f := fun _ : Fin r => dualMod unitV) (g := fun _ : Fin r => unitV) (fun _ => dualUnitIso)

theorem dualBasisSections_pair_eq_top (V : Scheme.{u}) (r : ℕ) (i j : Fin r) :
    let unitV : V.Modules := SheafOfModules.unit V.ringCatSheaf
    let oneV : unitV.val.obj (op ⊤) := (1 : Γ(V, ⊤))
    let eDualProd : biproductMod r (dualMod unitV) ≅ biproductMod r unitV :=
      biproduct.mapIso (C := V.Modules)
        (f := fun _ : Fin r => dualMod unitV) (g := fun _ : Fin r => unitV) (fun _ => dualUnitIso)
    let u₁ : (dualMod (biproductMod r unitV)).val.obj (op ⊤) :=
      ((dualBiproductIso r unitV ≪≫ eDualProd).inv.val.app (op ⊤)).hom
        ((biproduct.ι (fun _ : Fin r => unitV) i).val.app (op ⊤) oneV)
    @unitValToΓ V ⊤ ((u₁.app (op (Over.mk (𝟙 ⊤)))).hom
        ((biproduct.ι (fun _ : Fin r => unitV) j).val.app (op ⊤) oneV)) =
      if i = j then (1 : Γ(V, ⊤)) else 0 := by
  intro unitV oneV eDualProd u₁
  have hcomp := congrArg (fun f : dualMod unitV ⟶ dualMod (biproductMod r unitV) =>
      (f.val.app (op ⊤)).hom ((dualUnitIso.inv.val.app (op ⊤)).hom oneV))
    (biproduct.ι_desc (C := V.Modules) (fun k =>
      dualMapMod (biproduct.π (fun _ : Fin r => unitV) k)) i)
  have hbmap : (eDualProd.inv.val.app (op ⊤)).hom
        ((biproduct.ι (fun _ : Fin r => unitV) i).val.app (op ⊤) oneV) =
      (biproduct.ι (fun _ : Fin r => dualMod unitV) i).val.app
        (op ⊤) ((dualUnitIso.inv.val.app (op ⊤)).hom oneV) :=
    congrArg (fun f => (f.val.app (op ⊤)).hom oneV)
      (biproduct.ι_map (C := V.Modules)
        (f := fun _ : Fin r => unitV) (g := fun _ : Fin r => dualMod unitV)
        (fun _ => dualUnitIso.inv) i)
  have hu1 : u₁ = ((dualMapMod (biproduct.π (fun _ : Fin r => unitV) i)).val.app (op ⊤)).hom
      ((dualUnitIso.inv.val.app (op ⊤)).hom oneV) := by
    change (((dualBiproductIso r unitV).inv.val.app (op ⊤)).hom
      ((eDualProd.inv.val.app (op ⊤)).hom
        ((biproduct.ι (fun _ : Fin r => unitV) i).val.app (op ⊤) oneV))) = _
    rw [hbmap]
    exact hcomp
  rw [hu1]
  change @unitValToΓ V ⊤ (((dualUnitIso.inv.val.app (op ⊤)).hom oneV |>.app (op (Over.mk (𝟙 ⊤)))).hom
      (((biproduct.ι (fun _ : Fin r => unitV) j ≫
        biproduct.π (fun _ : Fin r => unitV) i).val.app (op ⊤)).hom oneV)) = _
  by_cases hij : j = i
  · subst hij
    simp only [biproduct.ι_π, ↓reduceDIte, ↓reduceIte]
    exact congrArg (fun f : unitV ⟶ unitV => (f.val.app (op ⊤)).hom oneV)
      dualUnitIso.inv_hom_id
  · have hij' : i ≠ j := Ne.symm hij
    have hzero : biproduct.ι (fun _ : Fin r => unitV) j ≫
        biproduct.π (fun _ : Fin r => unitV) i = 0 := by
      simp only [biproduct.ι_π, hij, ↓reduceDIte]
    simp only [hij', ↓reduceIte, hzero]
    have h0 : (((0 : unitV ⟶ unitV).val.app (op ⊤)).hom oneV) = 0 := rfl
    rw [h0]
    exact congrArg (@unitValToΓ V ⊤) (map_zero _)

private lemma restrictDualIso_hom_eval_top {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (β₀ : ((Scheme.Modules.restrictFunctor V.ι).obj (dualMod M)).val.obj (op ⊤))
    (b₀ : ((Scheme.Modules.restrictFunctor V.ι).obj M).val.obj (op ⊤)) :
    (V.ι.appIso ⊤).hom (@unitValToΓ X (V.ι ''ᵁ ⊤)
      (((β₀ : (dualMod M).val.obj (op (V.ι ''ᵁ ⊤))).app
        (op (Over.mk (𝟙 (V.ι ''ᵁ ⊤))))).hom b₀)) =
      @unitValToΓ V.toScheme ⊤
        ((((restrictDualIso V M).hom.val.app (op ⊤) β₀).app (op (Over.mk (𝟙 ⊤)))).hom b₀) := rfl

private lemma dualIsoMod_inv_eval_top {V : Scheme.{u}} {F G : V.Modules} (e : F ≅ G)
    (u : (dualMod G).val.obj (op ⊤)) (b : F.val.obj (op ⊤)) :
    @unitValToΓ V ⊤ ((((dualIsoMod e).inv.val.app (op ⊤) u).app (op (Over.mk (𝟙 ⊤)))).hom b) =
      @unitValToΓ V ⊤ ((u.app (op (Over.mk (𝟙 ⊤)))).hom ((e.hom.val.app (op ⊤)).hom b)) := rfl

private lemma dualMod_eval_eqToHom {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens} (hUV : U = V)
    (β₀ : (dualMod M).val.obj (op U)) (b₀ : M.val.obj (op U)) :
    X.presheaf.map (eqToHom hUV).op
      (@unitValToΓ X V ((((dualMod M).presheaf.map (eqToHom hUV.symm).op β₀).app
        (op (Over.mk (𝟙 V)))).hom (M.presheaf.map (eqToHom hUV.symm).op b₀))) =
      @unitValToΓ X U ((β₀.app (op (Over.mk (𝟙 U)))).hom b₀) := by
  subst hUV; simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]; rfl

def dualBasisSections_pair_data {X : Scheme.{u}} (M : X.Modules) (V : X.Opens) (r : ℕ)
    (eM : (Scheme.Modules.restrictFunctor V.ι).obj M ≅
      biproductMod r (SheafOfModules.unit V.toScheme.ringCatSheaf)) :
    (Fin r → Γ(M, V)) × (Fin r → Γ(dualMod M, V)) :=
  let htop : V.ι ''ᵁ (⊤ : V.toScheme.Opens) = V :=
    (Scheme.Hom.image_top_eq_opensRange V.ι).trans V.opensRange_ι
  let unitV : V.toScheme.Modules := SheafOfModules.unit V.toScheme.ringCatSheaf
  let oneV : unitV.val.obj (op ⊤) := (1 : Γ(V.toScheme, ⊤))
  let eDualV := dualBasisDualIso M V r eM
  (fun j => M.presheaf.map (eqToHom htop.symm).op
      ((eM.inv.val.app (op ⊤)).hom
        ((biproduct.ι (fun _ : Fin r => unitV) j).val.app (op ⊤) oneV)),
   fun i => (dualMod M).presheaf.map (eqToHom htop.symm).op
      ((eDualV.inv.val.app (op ⊤)).hom
        ((biproduct.ι (fun _ : Fin r => unitV) i).val.app (op ⊤) oneV)))

theorem dualBasisSections_pair_spec {X : Scheme.{u}} (M : X.Modules) (V : X.Opens) (r : ℕ)
    (eM : (Scheme.Modules.restrictFunctor V.ι).obj M ≅
      biproductMod r (SheafOfModules.unit V.toScheme.ringCatSheaf)) :
    let p := dualBasisSections_pair_data M V r eM
    ∀ i j : Fin r, @unitValToΓ X V (((p.2 i).app (op (Over.mk (𝟙 V)))).hom (p.1 j)) =
      if i = j then 1 else 0 := by
  intro p i j
  let htop : V.ι ''ᵁ (⊤ : V.toScheme.Opens) = V :=
    (Scheme.Hom.image_top_eq_opensRange V.ι).trans V.opensRange_ι
  let unitV : V.toScheme.Modules := SheafOfModules.unit V.toScheme.ringCatSheaf
  let oneV : unitV.val.obj (op ⊤) := (1 : Γ(V.toScheme, ⊤))
  let eDualV := dualBasisDualIso M V r eM
  let b := p.1
  let β := p.2
  let b₀ : ((Scheme.Modules.restrictFunctor V.ι).obj M).val.obj (op ⊤) :=
    (eM.inv.val.app (op ⊤)).hom
      ((biproduct.ι (fun _ : Fin r => unitV) j).val.app (op ⊤) oneV)
  let β₀ : ((Scheme.Modules.restrictFunctor V.ι).obj (dualMod M)).val.obj (op ⊤) :=
    (eDualV.inv.val.app (op ⊤)).hom
      ((biproduct.ι (fun _ : Fin r => unitV) i).val.app (op ⊤) oneV)
  let b₀' : M.val.obj (op (V.ι ''ᵁ ⊤)) := b₀
  let β₀' : (dualMod M).val.obj (op (V.ι ''ᵁ ⊤)) := β₀
  let W₀ : Over (V.ι ''ᵁ ⊤) := Over.mk (𝟙 (V.ι ''ᵁ ⊤))
  have hres : X.presheaf.map (eqToHom htop).op
        (@unitValToΓ X V (((β i).app (op (Over.mk (𝟙 V)))).hom (b j))) =
      @unitValToΓ X (V.ι ''ᵁ ⊤) ((β₀'.app (op W₀)).hom b₀') :=
    dualMod_eval_eqToHom M htop β₀' b₀'
  have happ : (V.ι.appIso ⊤).hom (@unitValToΓ X (V.ι ''ᵁ ⊤) ((β₀'.app (op W₀)).hom b₀')) =
      if i = j then (1 : Γ(V.toScheme, ⊤)) else 0 := by
    let eDualProd : biproductMod r (dualMod unitV) ≅ biproductMod r unitV :=
      biproduct.mapIso (C := V.toScheme.Modules)
        (f := fun _ : Fin r => dualMod unitV) (g := fun _ : Fin r => unitV) (fun _ => dualUnitIso)
    let u₁ : (dualMod (biproductMod r unitV)).val.obj (op ⊤) :=
      ((dualBiproductIso r unitV ≪≫ eDualProd).inv.val.app (op ⊤)).hom
        ((biproduct.ι (fun _ : Fin r => unitV) i).val.app (op ⊤) oneV)
    have hdu : (restrictDualIso V M).hom.val.app (op ⊤) β₀ =
        ((dualIsoMod eM).inv.val.app (op ⊤)).hom u₁ := by
      let iso1 := dualBiproductIso r unitV ≪≫ eDualProd
      have hid : (dualBasisDualIso M V r eM).inv ≫ (restrictDualIso V M).hom =
          iso1.inv ≫ (dualIsoMod eM).inv :=
        (Category.assoc (iso1.inv ≫ (dualIsoMod eM).inv)
          (restrictDualIso V M).inv (restrictDualIso V M).hom).trans
          ((congrArg ((iso1.inv ≫ (dualIsoMod eM).inv) ≫ ·)
            (restrictDualIso V M).inv_hom_id).trans (Category.comp_id _))
      exact congrArg (fun f => (f.val.app (op ⊤)).hom
        ((biproduct.ι (fun _ : Fin r => unitV) i).val.app (op ⊤) oneV)) hid
    have heval1 := restrictDualIso_hom_eval_top M V β₀ b₀
    have heval2 : @unitValToΓ V.toScheme ⊤ ((((restrictDualIso V M).hom.val.app (op ⊤) β₀).app (op (Over.mk (𝟙 ⊤)))).hom b₀) =
        @unitValToΓ V.toScheme ⊤ ((((dualIsoMod eM).inv.val.app (op ⊤) u₁).app (op (Over.mk (𝟙 ⊤)))).hom b₀) :=
      congrArg (fun x => @unitValToΓ V.toScheme ⊤ ((x.app (op (Over.mk (𝟙 ⊤)))).hom b₀)) hdu
    have heM := dualIsoMod_inv_eval_top eM u₁ b₀
    have hb0 : (eM.hom.val.app (op ⊤)).hom b₀ =
        (biproduct.ι (fun _ : Fin r => unitV) j).val.app (op ⊤) oneV :=
      congrArg (fun f => (f.val.app (op ⊤)).hom
        ((biproduct.ι (fun _ : Fin r => unitV) j).val.app (op ⊤) oneV)) eM.inv_hom_id
    have heval3 : @unitValToΓ V.toScheme ⊤ ((u₁.app (op (Over.mk (𝟙 ⊤)))).hom ((eM.hom.val.app (op ⊤)).hom b₀)) =
        @unitValToΓ V.toScheme ⊤ ((u₁.app (op (Over.mk (𝟙 ⊤)))).hom
          ((biproduct.ι (fun _ : Fin r => unitV) j).val.app (op ⊤) oneV)) :=
      congrArg (fun x => @unitValToΓ V.toScheme ⊤ ((u₁.app (op (Over.mk (𝟙 ⊤)))).hom x)) hb0
    exact heval1.trans (heval2.trans (heM.trans (heval3.trans (dualBasisSections_pair_eq_top V.toScheme r i j))))
  have hpres : (V.ι.appIso ⊤).hom (X.presheaf.map (eqToHom htop).op
      (if i = j then (1 : Γ(X, V)) else 0)) = if i = j then (1 : Γ(V.toScheme, ⊤)) else 0 := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, map_one]
    · simp only [hij, ↓reduceIte, map_zero]
  have happ2 : (V.ι.appIso ⊤).hom (X.presheaf.map (eqToHom htop).op
      (@unitValToΓ X V (((β i).app (op (Over.mk (𝟙 V)))).hom (b j)))) =
      (V.ι.appIso ⊤).hom (X.presheaf.map (eqToHom htop).op
        (if i = j then (1 : Γ(X, V)) else 0)) :=
    (congrArg (V.ι.appIso ⊤).hom hres).trans (happ.trans hpres.symm)
  have hinj := (V.ι.appIso ⊤).commRingCatIsoToRingEquiv.injective happ2
  have hinj2 := congrArg (X.presheaf.map (eqToHom htop.symm).op) hinj
  have hcomp2 : X.presheaf.map (eqToHom htop).op ≫ X.presheaf.map (eqToHom htop.symm).op = 𝟙 _ := by
    rw [← X.presheaf.map_comp]
    have hid2 : (eqToHom htop).op ≫ (eqToHom htop.symm).op = 𝟙 (op V) := by
      rw [← op_comp]; simp
    rw [hid2, X.presheaf.map_id]
  exact (ConcreteCategory.congr_hom hcomp2 _).symm.trans
    (hinj2.trans (ConcreteCategory.congr_hom hcomp2 _))

/-- From a local trivialization `M|_V ≅ unit^{⊕ r}`, extract sections `b_j ∈ Γ(M, V)` and
dual sections `β_i ∈ Γ(dualMod M, V)` with `β_i(b_j) = δ_{ij}`. -/
def dualBasisSections_of_iso {X : Scheme.{u}} (M : X.Modules) (V : X.Opens) (r : ℕ)
    (eM : (Scheme.Modules.restrictFunctor V.ι).obj M ≅
      biproductMod r (SheafOfModules.unit V.toScheme.ringCatSheaf)) :
    { p : (Fin r → Γ(M, V)) × (Fin r → Γ(dualMod M, V)) //
      ∀ i j : Fin r, @unitValToΓ X V (((p.2 i).app (op (Over.mk (𝟙 V)))).hom (p.1 j)) =
        if i = j then 1 else 0 } :=
  ⟨dualBasisSections_pair_data M V r eM, dualBasisSections_pair_spec M V r eM⟩

/-- Evaluation of `pullbackDualHom f M` on pullback units of `α` and `b` over `f⁻¹ᵁ V` agrees
with `f.app V (α b)`. -/
theorem pullbackDualHom_pullbackUnit_eval {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (V : Y.Opens) (α : Γ(dualMod M, V)) (b : Γ(M, V)) :
    @unitValToΓ X (f ⁻¹ᵁ V) ((((pullbackDualHom f M).val.app (op (f ⁻¹ᵁ V))
      (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom (dualMod M) (op V) α)).app
        (op (Over.mk (𝟙 (f ⁻¹ᵁ V))))).hom
      (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) b)) =
      (f.app V).hom (@unitValToΓ Y V (((α.app (op (Over.mk (𝟙 V)))).hom b))) := by
  let nPB : Γ((Scheme.Modules.pullback f).obj (dualMod M), f ⁻¹ᵁ V) :=
    Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom (dualMod M) (op V) α
  let ePB : Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ V) :=
    Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) b
  let p : schemeTensor ((Scheme.Modules.pullback f).obj (dualMod M))
      ((Scheme.Modules.pullback f).obj M) ⟶ SheafOfModules.unit X.ringCatSheaf :=
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f (dualMod M) M).inv ≫
      (Scheme.Modules.pullback f).map
        (Stacks.SheafOfModules.evaluation Y.toRingedSpace.presheaf (structureRingPresheaf_isSheaf Y) M) ≫
      (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso f.toLRSHom.toShHom).hom
  let sX := Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X)
    ((Scheme.Modules.pullback f).obj (dualMod M)) ((Scheme.Modules.pullback f).obj M)
    (op (f ⁻¹ᵁ V)) nPB ePB
  have hcurry : ((((pullbackDualHom f M).val.app (op (f ⁻¹ᵁ V)) nPB).app
      (op (Over.mk (𝟙 (f ⁻¹ᵁ V))))).hom ePB) = p.val.app (op (f ⁻¹ᵁ V)) sX :=
    curryToDual_apply p (f ⁻¹ᵁ V) nPB ePB
  dsimp only [unitValToΓ]
  rw [hcurry]
  dsimp only [p, SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply]
  let sY := Stacks.SheafOfModules.tensorPt Y.toRingedSpace.presheaf (structureRingPresheaf_isSheaf Y)
    (dualMod M) M (op V) α b
  let sPB := Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom (schemeTensor (dualMod M) M)
    (op V) sY
  have hcomp : ((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f (dualMod M) M).hom.val.app
        (op (f ⁻¹ᵁ V))).hom sPB =
      ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.toRingedSpace.sheaf).unit.app
        (PresheafOfModules.tensorObj (O := X.toRingedSpace.presheaf)
          ((Scheme.Modules.pullback f).obj (dualMod M)).val
          ((Scheme.Modules.pullback f).obj M).val)).app (op (f ⁻¹ᵁ V)) (nPB ⊗ₜ ePB) :=
    (Stacks.PullbackTensorIso.comparison_val_app_pullbackUnit
      f.toLRSHom.toShHom (dualMod M) M V sY).trans
      (Stacks.RingedSpace.comparison_homEquiv_unit_tmul f.toLRSHom.toShHom (dualMod M) M
        (op V) α b)
  have hinv := congrArg
    ((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f (dualMod M) M).inv.val.app
      (op (f ⁻¹ᵁ V))).hom hcomp
  have hid : ((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f (dualMod M) M).inv.val.app
      (op (f ⁻¹ᵁ V))).hom
        (((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f (dualMod M) M).hom.val.app
          (op (f ⁻¹ᵁ V))).hom sPB) = sPB :=
    congrArg (fun φ => (φ.val.app (op (f ⁻¹ᵁ V))).hom sPB)
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f (dualMod M) M).hom_inv_id
  have hpt : sX =
      ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.toRingedSpace.sheaf).unit.app
        (PresheafOfModules.tensorObj (O := X.toRingedSpace.presheaf)
          ((Scheme.Modules.pullback f).obj (dualMod M)).val
          ((Scheme.Modules.pullback f).obj M).val)).app (op (f ⁻¹ᵁ V)) (nPB ⊗ₜ ePB) :=
    Stacks.PullbackTensorIso.toTensorSheafSection_eq_tensorSheafUnit X.toRingedSpace
      ((Scheme.Modules.pullback f).obj (dualMod M))
      ((Scheme.Modules.pullback f).obj M) (op (f ⁻¹ᵁ V)) nPB ePB
  have hinv_sX : ((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f (dualMod M) M).inv.val.app
      (op (f ⁻¹ᵁ V))).hom sX = sPB :=
    ((congrArg
      ((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f (dualMod M) M).inv.val.app
        (op (f ⁻¹ᵁ V))).hom hpt).trans hinv.symm).trans hid
  have hnatUnit := congrArg (fun φ => (φ.val.app (op V)).hom sY)
    ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction f.toLRSHom.toShHom).unit.naturality
      (Stacks.SheafOfModules.evaluation Y.toRingedSpace.presheaf (structureRingPresheaf_isSheaf Y) M))
  dsimp only [RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction] at hnatUnit
  let rDual : (dualUnitObj Y).val.obj (op V) := (α.app (op (Over.mk (𝟙 V)))).hom b
  let rY : (structureSheafRing Y.toRingedSpace).obj.obj (op V) := @unitValToΓ Y V rDual
  have hEval : (Stacks.SheafOfModules.evaluation Y.toRingedSpace.presheaf
      (structureRingPresheaf_isSheaf Y) M).val.app (op V) sY = rDual :=
    Stacks.SheafOfModules.evaluation_tensorPt Y.toRingedSpace.presheaf
      (structureRingPresheaf_isSheaf Y) M (op V) α b
  have hmap : ((Scheme.Modules.pullback f).map
      (Stacks.SheafOfModules.evaluation Y.toRingedSpace.presheaf
        (structureRingPresheaf_isSheaf Y) M)).val.app
        (op (f ⁻¹ᵁ V)) sPB =
      Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom
        (SheafOfModules.unit (structureSheafRing Y.toRingedSpace)) (op V) rY :=
    hnatUnit.symm.trans (congrArg (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom
      (SheafOfModules.unit (structureSheafRing Y.toRingedSpace)) (op V)) hEval)
  have hadj := (SheafOfModules.pullbackPushforwardAdjunction
    (RingedSpaceModuleAdjunction.structureSheafHom f.toLRSHom.toShHom)).homEquiv_unit
    (f := SheafOfModules.pullbackObjUnitToUnit
      (RingedSpaceModuleAdjunction.structureSheafHom f.toLRSHom.toShHom))
  have hadj' := (congrArg (fun g => (g.val.app (op V)).hom rY)
    ((SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (RingedSpaceModuleAdjunction.structureSheafHom f.toLRSHom.toShHom)).symm.trans hadj)).symm
  have hp1 : p.val.app (op (f ⁻¹ᵁ V)) sX =
      ((RingedSpaceModuleAdjunction.modulePullbackObjUnitIso f.toLRSHom.toShHom).hom.val.app
        (op (f ⁻¹ᵁ V))).hom
        (((Scheme.Modules.pullback f).map (Stacks.SheafOfModules.evaluation Y.toRingedSpace.presheaf
          (structureRingPresheaf_isSheaf Y) M)).val.app (op (f ⁻¹ᵁ V))
          (((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f (dualMod M) M).inv.val.app
            (op (f ⁻¹ᵁ V))).hom sX)) := rfl
  exact hp1.trans ((congrArg (fun z =>
    ((RingedSpaceModuleAdjunction.modulePullbackObjUnitIso f.toLRSHom.toShHom).hom.val.app
      (op (f ⁻¹ᵁ V))).hom
      (((Scheme.Modules.pullback f).map (Stacks.SheafOfModules.evaluation Y.toRingedSpace.presheaf
        (structureRingPresheaf_isSheaf Y) M)).val.app (op (f ⁻¹ᵁ V)) z)) hinv_sX).trans
    ((congrArg (fun z =>
      ((RingedSpaceModuleAdjunction.modulePullbackObjUnitIso f.toLRSHom.toShHom).hom.val.app
        (op (f ⁻¹ᵁ V))).hom z) hmap).trans hadj'))

/-- The stalk map of a morphism in `X.Modules` viewed as an `𝒪_{X,x}`-linear map. -/
def stalkLinearMap {X : Scheme.{u}} {F G : X.Modules} (x : X) (φ : F ⟶ G) :
    ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x) →ₗ[ToType (X.presheaf.stalk x)]
      ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) G.val.presheaf x) where
  toFun := ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    ((Scheme.Modules.toPresheaf X).map φ)).hom
  map_add' := fun a b => map_add _ a b
  map_smul' := fun r0 a => by
    obtain ⟨W₁, hx₁, r', rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r0
    obtain ⟨W₂, hx₂, a', rfl⟩ := TopCat.Presheaf.exists_germ_eq F.val.presheaf a
    let W := W₁ ⊓ W₂
    have hxW : x ∈ W := ⟨hx₁, hx₂⟩
    let rW : Γ(X, W) := (X.presheaf.map (homOfLE inf_le_left).op).hom r'
    let rO : X.ringCatSheaf.obj.obj (op W) := rW
    let aW : F.val.obj (op W) := F.val.presheaf.map (homOfLE inf_le_right).op a'
    have hr : X.presheaf.germ W₁ x hx₁ r' = X.presheaf.germ W x hxW rW :=
      (X.presheaf.germ_res_apply (homOfLE inf_le_left) x hxW r').symm
    have ha : TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) F.val.presheaf W₂ x hx₂ a' =
        TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) F.val.presheaf W x hxW aW :=
      (TopCat.Presheaf.germ_res_apply F.val.presheaf (homOfLE inf_le_right) x hxW a').symm
    have hsmF := schemeMod_germ_smul F x W hxW rO aW
    have hsmG := schemeMod_germ_smul G x W hxW rO ((φ.val.app (op W)).hom aW)
    have hst1 : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((Scheme.Modules.toPresheaf X).map φ)).hom
          (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) F.val.presheaf W x hxW (rO • aW)) =
        TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) G.val.presheaf W x hxW
          ((φ.val.app (op W)).hom (rO • aW)) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW ((Scheme.Modules.toPresheaf X).map φ)
        (rO • aW)
    have hst2 : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((Scheme.Modules.toPresheaf X).map φ)).hom
          (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) F.val.presheaf W x hxW aW) =
        TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) G.val.presheaf W x hxW
          ((φ.val.app (op W)).hom aW) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW ((Scheme.Modules.toPresheaf X).map φ) aW
    dsimp only [RingHom.id_apply]
    rw [hr, ha, ← hsmF, hst1, (φ.val.app (op W)).hom.map_smul rO aW, hsmG, ← hst2]

@[simp]
theorem stalkLinearMap_germ {X : Scheme.{u}} {F G : X.Modules} (x : X) (φ : F ⟶ G)
    (U : X.Opens) (hxU : x ∈ U) (s : Γ(F, U)) :
    stalkLinearMap x φ
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) F.val.presheaf U x hxU s) =
      TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) G.val.presheaf U x hxU
        ((φ.val.app (op U)).hom s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU ((Scheme.Modules.toPresheaf X).map φ) s

/-- Reflexive double dual morphism `M ⟶ dualMod (dualMod M)` on a scheme `X`. -/
def toDoubleDualMod {X : Scheme.{u}} (M : X.Modules) : M ⟶ dualMod (dualMod M) :=
  let secFun (U : (X.Opens)ᵒᵖ) (m : M.val.obj U) : (dualMod (dualMod M)).val.obj U :=
    let m' : Γ(M, U.unop) := m
    PresheafOfModules.Hom.mk (fun W =>
      modHomMk
        (fun α : (dualMod M).val.obj (op W.unop.left) =>
          (α.app (op (Over.mk (𝟙 W.unop.left)))).hom (M.presheaf.map W.unop.hom.op m'))
        (fun _ _ => rfl)
        (fun r α => by
          refine @unitValToΓ_eq X W.unop.left _ _ ?_
          let rΓ : Γ(X, W.unop.left) := r
          let rO : X.ringCatSheaf.obj.obj (op W.unop.left) := rΓ
          let mW : M.val.obj (op W.unop.left) := M.presheaf.map W.unop.hom.op m'
          have hsm := dualMod_smul_app W.unop.left rO α (op (Over.mk (𝟙 W.unop.left))) mW
          have h1 : (X.toRingedSpace.presheaf.map (𝟙 W.unop.left).op).hom rO = rΓ :=
            ConcreteCategory.congr_hom (X.toRingedSpace.presheaf.map_id (op W.unop.left)) rO
          exact hsm.trans ((congrArg (· * @unitValToΓ X W.unop.left
            ((α.app (op (Over.mk (𝟙 W.unop.left)))).hom mW)) h1).trans
            (@smul_eq_mul Γ(X, W.unop.left) _ rΓ _).symm)))
      (fun {W₁ W₂} hW => ModuleCat.hom_ext (LinearMap.ext fun α => by
        let α₁ : (dualMod M).val.obj (op W₁.unop.left) := α
        refine @unitValToΓ_eq X W₂.unop.left _ _ ?_
        have hresM : M.presheaf.map hW.unop.left.op (M.presheaf.map W₁.unop.hom.op m') =
            M.presheaf.map W₂.unop.hom.op m' :=
          (ConcreteCategory.congr_hom
            (M.presheaf.map_comp W₁.unop.hom.op hW.unop.left.op).symm m').trans
            (congrArg (fun φ => (M.presheaf.map φ).hom m')
              (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))
        let W₀ : Over W₁.unop.left :=
          (Over.map hW.unop.left).obj (Over.mk (𝟙 W₂.unop.left))
        have hn := congrArg (@unitValToΓ X W₂.unop.left) (ConcreteCategory.congr_hom
          (α₁.naturality (Over.homMk hW.unop.left (Subsingleton.elim _ _) :
            W₀ ⟶ Over.mk (𝟙 W₁.unop.left)).op)
          (M.presheaf.map W₁.unop.hom.op m'))
        have hmap := congrArg (@unitValToΓ X W₂.unop.left)
          (dualMod_map_app hW.unop.left.op α₁ (op (Over.mk (𝟙 W₂.unop.left)))
            (M.presheaf.map W₂.unop.hom.op m'))
        exact hmap.trans ((congrArg (fun z => @unitValToΓ X W₂.unop.left
          ((α₁.app (op W₀)).hom z)) hresM.symm).trans hn)))
  ⟨PresheafOfModules.Hom.mk (fun U =>
    modHomMk (secFun U)
      (fun m₁ m₂ => dualMod_section_ext fun W α => by
        let m₁' : Γ(M, U.unop) := m₁
        let m₂' : Γ(M, U.unop) := m₂
        let m₁W : M.val.obj (op W.unop.left) := M.presheaf.map W.unop.hom.op m₁'
        let m₂W : M.val.obj (op W.unop.left) := M.presheaf.map W.unop.hom.op m₂'
        have hadd : M.presheaf.map W.unop.hom.op (m₁' + m₂') = m₁W + m₂W :=
          map_add (M.presheaf.map W.unop.hom.op).hom m₁' m₂'
        exact congrArg (@unitValToΓ X W.unop.left)
          ((congrArg (fun z => (α.app (op (Over.mk (𝟙 W.unop.left)))).hom z) hadd).trans
            (map_add (α.app (op (Over.mk (𝟙 W.unop.left)))).hom m₁W m₂W)))
      (fun r m => dualMod_section_ext fun W α => by
        let m' : Γ(M, U.unop) := m
        let rW : Γ(X, W.unop.left) := (X.toRingedSpace.presheaf.map W.unop.hom.op).hom r
        let rD : (_root_.ORestr X.toRingedSpace.presheaf W.unop.left).obj
            (op (Over.mk (𝟙 W.unop.left))) := rW
        let mW : M.val.obj (op W.unop.left) := M.presheaf.map W.unop.hom.op m'
        let mW' : ((_root_.restrFun X.toRingedSpace.presheaf W.unop.left).obj M.val).obj
            (op (Over.mk (𝟙 W.unop.left))) := mW
        have hm : M.presheaf.map W.unop.hom.op (r • m) = rD • mW' :=
          M.val.map_smul W.unop.hom.op r m
        have hL : @unitValToΓ X W.unop.left (((secFun U (r • m)).app W).hom α) =
            rW * @unitValToΓ X W.unop.left (((secFun U m).app W).hom α) :=
          (congrArg (@unitValToΓ X W.unop.left)
            ((congrArg (fun z => (α.app (op (Over.mk (𝟙 W.unop.left)))).hom z) hm).trans
              ((α.app (op (Over.mk (𝟙 W.unop.left)))).hom.map_smul rD mW'))).trans
            (@smul_eq_mul Γ(X, W.unop.left) _ rW _)
        exact hL.trans (dualMod_smul_app U.unop r (secFun U m) W α).symm))
    (fun {U V} i => ModuleCat.hom_ext (LinearMap.ext fun m => dualMod_section_ext fun W α => by
      let m' : Γ(M, U.unop) := m
      have hL := congrArg (@unitValToΓ X W.unop.left) (dualMod_map_app i (secFun U m) W α)
      have hM : M.presheaf.map ((Over.map i.unop).obj W.unop).hom.op m' =
          M.presheaf.map W.unop.hom.op (M.presheaf.map i m') :=
        (congrArg (fun φ => (M.presheaf.map φ).hom m') (congrArg Quiver.Hom.op
          (Subsingleton.elim ((Over.map i.unop).obj W.unop).hom (W.unop.hom ≫ i.unop)))).trans
          (ConcreteCategory.congr_hom (M.presheaf.map_comp i W.unop.hom.op) m')
      exact (congrArg (@unitValToΓ X W.unop.left)
        (congrArg (fun z => (α.app (op (Over.mk (𝟙 W.unop.left)))).hom z) hM.symm)).trans hL.symm))⟩

@[simp]
theorem toDoubleDualMod_apply {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (m : Γ(M, U))
    (α : Γ(dualMod M, U)) :
    ((((toDoubleDualMod M).val.app (op U) m).app (op (Over.mk (𝟙 U)))).hom α) =
      ((α.app (op (Over.mk (𝟙 U)))).hom m) :=
  congrArg (fun z : M.val.obj (op U) => (α.app (op (Over.mk (𝟙 U)))).hom z)
    ((ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) m).trans (ConcreteCategory.id_apply m))

/-- From a local trivialization `M|_V ≅ biproductMod r unit_V`, obtain dual basis sections
`b_j ∈ Γ(M, V)`, `β_i ∈ Γ(dualMod M, V)`, and stalk linear equivalences `(Fin r → 𝒪_{X,x}) ≃ₗ M_x`
and `(Fin r → 𝒪_{X,x}) ≃ₗ (dualMod M)_x` at every `x ∈ V`. -/
def dualBasisStalkEquiv {X : Scheme.{u}} (M : X.Modules) (V : X.Opens) (r : ℕ)
    (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r)
    (eM : (Scheme.Modules.restrictFunctor V.ι).obj M ≅
      biproductMod r (SheafOfModules.unit V.toScheme.ringCatSheaf))
    (x : X) (hxV : x ∈ V) :
    { p : ((Fin r → Γ(M, V)) × (Fin r → Γ(dualMod M, V))) ×
        ((Fin r → ToType (X.presheaf.stalk x)) ≃ₗ[ToType (X.presheaf.stalk x)]
          ToType (TopCat.Presheaf.stalk M.val.presheaf x)) ×
        ((Fin r → ToType (X.presheaf.stalk x)) ≃ₗ[ToType (X.presheaf.stalk x)]
          ToType (TopCat.Presheaf.stalk (dualMod M).val.presheaf x)) //
      (∀ i j : Fin r, @unitValToΓ X V (((p.1.2 i).app (op (Over.mk (𝟙 V)))).hom (p.1.1 j)) =
        if i = j then 1 else 0) ∧
      (∀ i : Fin r, p.2.1 (Pi.single i 1) = TopCat.Presheaf.germ M.val.presheaf V x hxV (p.1.1 i)) ∧
      (∀ i : Fin r, p.2.2 (Pi.single i 1) =
        TopCat.Presheaf.germ (dualMod M).val.presheaf V x hxV (p.1.2 i)) } := by
  obtain ⟨⟨b, β⟩, hbβ⟩ := dualBasisSections_of_iso M V r eM
  dsimp only at hbβ
  let fromFinM : (Fin r → ToType (X.presheaf.stalk x)) →ₗ[ToType (X.presheaf.stalk x)]
      ToType (TopCat.Presheaf.stalk M.val.presheaf x) :=
    { toFun := fun v => ∑ i : Fin r, v i • TopCat.Presheaf.germ M.val.presheaf V x hxV (b i)
      map_add' := fun u v => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  let evM : ToType (TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[ToType (X.presheaf.stalk x)]
      (Fin r → ToType (X.presheaf.stalk x)) :=
    (dualStalkEval (dualMod M) V x hxV β).comp (stalkLinearMap x (toDoubleDualMod M))
  have hfromM_bij : Function.Bijective fromFinM := by
    obtain ⟨eMx⟩ := stalkLinearEquivFinOfRank M r hM x
    refine linearMap_bijective_of_dual_pairing (LinearEquiv.refl _ _) eMx fromFinM evM fun i j => ?_
    change dualStalkEval (dualMod M) V x hxV β (stalkLinearMap x (toDoubleDualMod M)
      (∑ k : Fin r, Pi.single (M := fun _ : Fin r => ToType (X.presheaf.stalk x)) i 1 k •
        TopCat.Presheaf.germ M.val.presheaf V x hxV (b k))) j = if i = j then 1 else 0
    have hsum : (∑ k : Fin r, Pi.single (M := fun _ : Fin r => ToType (X.presheaf.stalk x)) i 1 k •
        TopCat.Presheaf.germ M.val.presheaf V x hxV (b k)) =
        TopCat.Presheaf.germ M.val.presheaf V x hxV (b i) := by
      simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, stalkLinearMap_germ]
    refine (dualStalkEval_germ (dualMod M) V V x hxV hxV le_rfl β ((toDoubleDualMod M).val.app (op V) (b i)) j).trans ?_
    have hmap : (dualMod M).presheaf.map (homOfLE (le_rfl : V ≤ V)).op (β j) = β j :=
      ConcreteCategory.congr_hom ((dualMod M).presheaf.map_id (op V)) (β j)
    rw [hmap, toDoubleDualMod_apply, hbβ j i]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  let fromFinDualM : (Fin r → ToType (X.presheaf.stalk x)) →ₗ[ToType (X.presheaf.stalk x)]
      ToType (TopCat.Presheaf.stalk (dualMod M).val.presheaf x) :=
    { toFun := fun v => ∑ i : Fin r, v i • TopCat.Presheaf.germ (dualMod M).val.presheaf V x hxV (β i)
      map_add' := fun u v => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hfromDual_bij : Function.Bijective fromFinDualM := by
    obtain ⟨eDMx⟩ := stalkLinearEquivFinOfRank (dualMod M) r
      (isFiniteLocallyFreeOfRank_dualMod M r hM) x
    refine linearMap_bijective_of_dual_pairing (LinearEquiv.refl _ _) eDMx fromFinDualM
      (dualStalkEval M V x hxV b) fun i j => ?_
    change dualStalkEval M V x hxV b
      (∑ k : Fin r, Pi.single (M := fun _ : Fin r => ToType (X.presheaf.stalk x)) i 1 k •
        TopCat.Presheaf.germ (dualMod M).val.presheaf V x hxV (β k)) j = if i = j then 1 else 0
    have hsum : (∑ k : Fin r, Pi.single (M := fun _ : Fin r => ToType (X.presheaf.stalk x)) i 1 k •
        TopCat.Presheaf.germ (dualMod M).val.presheaf V x hxV (β k)) =
        TopCat.Presheaf.germ (dualMod M).val.presheaf V x hxV (β i) := by
      simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    refine (dualStalkEval_germ M V V x hxV hxV le_rfl b (β i) j).trans ?_
    have hmap : M.presheaf.map (homOfLE (le_rfl : V ≤ V)).op (b j) = b j :=
      ConcreteCategory.congr_hom (M.presheaf.map_id (op V)) (b j)
    rw [hmap, hbβ i j]
    by_cases hij : i = j <;> simp [hij]
  exact ⟨⟨⟨b, β⟩, LinearEquiv.ofBijective fromFinM hfromM_bij,
    LinearEquiv.ofBijective fromFinDualM hfromDual_bij⟩, hbβ,
    fun i => by simp [fromFinM], fun i => by simp [fromFinDualM]⟩

/-- `pullbackDualHom f M` is an isomorphism whenever `M` is finite locally free of rank `r`. -/
theorem isIso_pullbackDualHom {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (r : ℕ)
    (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r) :
    IsIso (pullbackDualHom f M) := by
  refine (AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap (O := X.ringCatSheaf)
    (M := ((Scheme.Modules.pullback f).obj (dualMod M) : SheafOfModules.{u} X.ringCatSheaf))
    (N := dualMod ((Scheme.Modules.pullback f).obj M)) (pullbackDualHom f M)).2 fun x => ?_
  let y : Y := f.toLRSHom.toShHom.hom.base x
  obtain ⟨V, hyV, ⟨eV⟩⟩ := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff M r).mpr hM y
  let eBip : (Scheme.Modules.restrictFunctor V.ι).obj M ≅
      biproductMod r (SheafOfModules.unit V.toScheme.ringCatSheaf) :=
    eV ≪≫ (biproductUnitIsoFree r).symm
  obtain ⟨⟨⟨b, β⟩, _, eDualY⟩, hbβ, _, heDualY⟩ :=
    dualBasisStalkEquiv M V r hM eBip y hyV
  let eBasisY : Module.Basis (Fin r) (ToType (Y.presheaf.stalk y))
      (ToType (TopCat.Presheaf.stalk (dualMod M).val.presheaf y)) :=
    Module.Basis.ofEquivFun eDualY.symm
  let _ : Algebra (ToType (Y.presheaf.stalk y)) (ToType (X.presheaf.stalk x)) :=
    (f.toLRSHom.toShHom.hom.stalkMap x).hom.toAlgebra
  obtain ⟨ePB, hePB⟩ := RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv
    f.toLRSHom.toShHom (dualMod M) x
  let eBasisX : Module.Basis (Fin r) (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk ((Scheme.Modules.pullback f).obj (dualMod M)).val.presheaf x)) :=
    (eBasisY.baseChange (ToType (X.presheaf.stalk x))).map ePB.symm
  let eP := eBasisX.equivFun
  obtain ⟨eQ⟩ := stalkLinearEquivFinOfRank (dualMod ((Scheme.Modules.pullback f).obj M)) r
    (isFiniteLocallyFreeOfRank_dualMod ((Scheme.Modules.pullback f).obj M) r
      (isFiniteLocallyFreeOfRank_pullback f M r hM)) x
  let pb_b : Fin r → Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ V) := fun j =>
    Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom M (op V) (b j)
  refine linearMap_bijective_of_dual_pairing eP eQ (stalkLinearMap x (pullbackDualHom f M))
    (dualStalkEval _ (f ⁻¹ᵁ V) x hyV pb_b) fun i j => ?_
  have heP_symm : eP.symm (Pi.single i 1) = eBasisX i :=
    eP.symm_apply_eq.mpr (by
      ext k
      simp [eP, Pi.single_apply, Module.Basis.equivFun_self, eq_comm])
  have heBX : eBasisX i =
      TopCat.Presheaf.germ ((Scheme.Modules.pullback f).obj (dualMod M)).val.presheaf (f ⁻¹ᵁ V) x hyV
        (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom (dualMod M) (op V) (β i)) := by
    have hbi : eDualY (Pi.single i 1) = TopCat.Presheaf.germ (dualMod M).val.presheaf V y hyV (β i) :=
      heDualY i
    have hmap : eBasisX i = ePB.symm ((1 : ToType (X.presheaf.stalk x)) ⊗ₜ[ToType (Y.presheaf.stalk y)]
        eBasisY i) :=
      (Module.Basis.map_apply _ ePB.symm i).trans
        (congrArg ePB.symm (Module.Basis.baseChange_apply (ToType (X.presheaf.stalk x)) eBasisY i))
    have heBY : eBasisY i = eDualY (Pi.single i 1) :=
      congrFun (Module.Basis.coe_ofEquivFun eDualY.symm) i
    have htmul : ePB.symm ((1 : ToType (X.presheaf.stalk x)) ⊗ₜ[ToType (Y.presheaf.stalk y)]
          TopCat.Presheaf.germ (dualMod M).val.presheaf V y hyV (β i)) =
        TopCat.Presheaf.germ ((Scheme.Modules.pullback f).obj (dualMod M)).val.presheaf (f ⁻¹ᵁ V) x hyV
          (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom (dualMod M) (op V) (β i)) :=
      (congrArg ePB.symm (hePB V hyV (β i)).symm).trans (ePB.symm_apply_apply _)
    exact hmap.trans ((congrArg (fun w =>
      ePB.symm ((1 : ToType (X.presheaf.stalk x)) ⊗ₜ[ToType (Y.presheaf.stalk y)] w))
        (heBY.trans hbi)).trans htmul)
  have hL1 := congrArg (fun z => dualStalkEval _ (f ⁻¹ᵁ V) x hyV pb_b
      (stalkLinearMap x (pullbackDualHom f M) z) j) (heP_symm.trans heBX)
  have hL2 := congrArg (fun z => dualStalkEval _ (f ⁻¹ᵁ V) x hyV pb_b z j)
    (stalkLinearMap_germ x (pullbackDualHom f M) (f ⁻¹ᵁ V) hyV
      (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom (dualMod M) (op V) (β i)))
  have hL3 := dualStalkEval_germ ((Scheme.Modules.pullback f).obj M) (f ⁻¹ᵁ V) (f ⁻¹ᵁ V) x hyV hyV le_rfl pb_b
    (((pullbackDualHom f M).val.app (op (f ⁻¹ᵁ V))).hom
      (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom (dualMod M) (op V) (β i))) j
  have hL4 := congrArg (fun z => (X.presheaf.germ (f ⁻¹ᵁ V) x hyV).hom (@unitValToΓ X (f ⁻¹ᵁ V)
      (((((pullbackDualHom f M).val.app (op (f ⁻¹ᵁ V))).hom
        (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom (dualMod M) (op V) (β i))).app
          (op (Over.mk (𝟙 (f ⁻¹ᵁ V))))).hom z)))
    ((ConcreteCategory.congr_hom
      (((Scheme.Modules.pullback f).obj M).presheaf.map_id (op (f ⁻¹ᵁ V))) (pb_b j)).trans
      (ConcreteCategory.id_apply (pb_b j)))
  have hL5 := congrArg (X.presheaf.germ (f ⁻¹ᵁ V) x hyV).hom
    (pullbackDualHom_pullbackUnit_eval f M V (β i) (b j))
  have hL6 := congrArg (fun w => (X.presheaf.germ (f ⁻¹ᵁ V) x hyV).hom ((f.app V).hom w)) (hbβ i j)
  refine hL1.trans (hL2.trans (hL3.trans (hL4.trans (hL5.trans (hL6.trans ?_)))))
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

/-- Pullback commutes with `dualMod` for finite locally free sheaves of rank `r`. -/
def pullbackDualIso {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (r : ℕ)
    (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r) :
    (Scheme.Modules.pullback f).obj (dualMod M) ≅
      dualMod ((Scheme.Modules.pullback f).obj M) :=
  @asIso _ _ _ _ (pullbackDualHom f M) (isIso_pullbackDualHom f M r hM)

end DualStalkAndPullback

end SimplyBranched.Deformation

