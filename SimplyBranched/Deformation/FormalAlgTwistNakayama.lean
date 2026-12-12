/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgReflexive
public import StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Reduction
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Finrank
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower

/-!
# Base change of `pushforwardStructureSheaf`, Nakayama lifting, and section equivalences

This module provides:
* `pullbackPushforwardStructureSheafIso` and the Cartesian pullback squares for `sys.defAt n`.
* `isFiniteLocallyFree_schemeTensor_rank_one`: tensoring with a rank-`1` sheaf preserves finite
  local freeness.
* `epi_of_pullback_truncProj_epi`: Nakayama surjectivity lifting from `D_n` to `D_{n+1}` (using
  `(t^{n+1})^2 = 0` on stalks).
* `sectionsEquivTop` and naturality lemmas for `Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

section BaseChangePushforward

/-- Base change for `pushforwardStructureSheaf` along a Cartesian square with affine right leg. -/
def pullbackPushforwardStructureSheafIso {X S X' S' : Scheme.{u}}
    {f : X ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S}
    (sq : IsPullback g' f' f g) [IsAffineHom f] :
    (Scheme.Modules.pullback g).obj (Stacks.Morphisms.pushforwardStructureSheaf f) ≅
      Stacks.Morphisms.pushforwardStructureSheaf f' :=
  have _ : (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X
  have _ : IsIso ((Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans sq.w).app
      (SheafOfModules.unit X.ringCatSheaf)) :=
    Stacks.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom
      sq (SheafOfModules.unit X.ringCatSheaf)
  asIso ((Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans sq.w).app
      (SheafOfModules.unit X.ringCatSheaf)) ≪≫
    (Scheme.Modules.pushforward f').mapIso
      (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso g'.toLRSHom.toShHom)

/-- For `φ : A →ₐ[k] B`, `DeformationOver.constCurveBaseChangeIso D φ` intertwines `pullback.snd`
with `CompatibleFormalSystem.constCurveProj`. -/
theorem constCurveBaseChangeIso_hom_comp_constCurveProj {k : Type u} [Field k] (D : SmoothCurve k)
    {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) :
    (DeformationOver.constCurveBaseChangeIso D φ).hom ≫
        CompatibleFormalSystem.constCurveProj D φ =
      pullback.snd (Spec.map (CommRingCat.ofHom φ.toRingHom)) (constCurve D A).str := by
  apply pullback.hom_ext
  · change ((DeformationOver.constCurveBaseChangeIso D φ).hom ≫
          CompatibleFormalSystem.constCurveProj D φ) ≫ (constCurve D A).str =
        pullback.snd (Spec.map (CommRingCat.ofHom φ.toRingHom)) (constCurve D A).str ≫
          (constCurve D A).str
    rw [Category.assoc, constCurveProj_comp_str, ← Category.assoc,
      DeformationOver.constCurveBaseChangeIso_hom_fst]
    exact pullback.condition
  · change ((DeformationOver.constCurveBaseChangeIso D φ).hom ≫
          CompatibleFormalSystem.constCurveProj D φ) ≫ constCurveToCurve D A =
        pullback.snd (Spec.map (CommRingCat.ofHom φ.toRingHom)) (constCurve D A).str ≫
          constCurveToCurve D A
    rw [Category.assoc, constCurveProj_comp_toCurve]
    dsimp only [DeformationOver.constCurveBaseChangeIso, constCurveToCurve]
    exact pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Pullback square between `(sys.defAt n).cover` and `(sys.defAt (n + 1)).cover` over
`truncProjImm D n`. -/
theorem isPullback_cover_truncProj {k : Type u} [Field k] {C D : SmoothCurve k}
    {π : CurveCover k C D} (sys : CompatibleFormalSystem π) (n : ℕ) :
    IsPullback
      ((sys.compatIso n).inv ≫
        pullback.snd (Spec.map (CommRingCat.ofHom
          (TruncPoly.proj (k := k) (Nat.le_succ n)).toRingHom)) (sys.defAt (n + 1)).C_A.str)
      (sys.defAt n).cover.toHom
      (sys.defAt (n + 1)).cover.toHom
      (truncProjImm D n) := by
  let φ := TruncPoly.proj (k := k) (Nat.le_succ n)
  let g := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hsq0 := RelativeCurveCover.isPullback_baseChangeRelCover g (sys.defAt (n + 1)).cover
  refine IsPullback.of_iso' hsq0 (sys.compatIso n).symm (Iso.refl _)
    (DeformationOver.constCurveBaseChangeIso D φ).symm (Iso.refl _) rfl ?_ (by simp) ?_
  · erw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (sys.compatIso_cover n).symm
  · erw [Iso.symm_hom, Category.comp_id, Iso.inv_comp_eq]
    exact (constCurveBaseChangeIso_hom_comp_constCurveProj D φ).symm

set_option backward.isDefEq.respectTransparency false in
/-- For any `aug : A →ₐ[k] k`, `(constCurveFibreIso D aug).inv` intertwines `pullback.snd` with
`(curveIsoConstCurveBase D).hom ≫ CompatibleFormalSystem.constCurveProj D aug`. -/
theorem constCurveFibreIso_inv_comp_snd {k : Type u} [Field k] (D : SmoothCurve k)
    {A : Type u} [CommRing A] [Algebra k A] (aug : A →ₐ[k] k) :
    (constCurveFibreIso D aug).inv ≫
      pullback.snd (reductionPoint aug) (constCurve D A).str =
      (curveIsoConstCurveBase D).hom ≫ CompatibleFormalSystem.constCurveProj D aug := by
  dsimp only [constCurveFibreIso]
  rw [pullback.lift_snd]
  apply pullback.hom_ext
  · erw [pullback.lift_fst, Category.assoc, constCurveProj_comp_str, ← Category.assoc,
      curveIsoConstCurveBase_hom_str]
    rfl
  · erw [pullback.lift_snd, Category.assoc, constCurveProj_comp_toCurve,
      curveIsoConstCurveBase_hom_toCurve]

set_option backward.isDefEq.respectTransparency false in
/-- Pullback square between `π.toHom : C ⟶ D` and `(sys.defAt n).cover.toHom` over
`truncAugImm D n`. -/
theorem isPullback_cover_truncAug {k : Type u} [Field k] {C D : SmoothCurve k}
    {π : CurveCover k C D} (sys : CompatibleFormalSystem π) (n : ℕ) :
    IsPullback
      ((sys.defAt n).redIso.inv ≫
        pullback.snd (reductionPoint (TruncPoly.aug (k := k) n)) (sys.defAt n).C_A.str)
      π.toHom
      (sys.defAt n).cover.toHom
      (truncAugImm D n) := by
  let aug := TruncPoly.aug (k := k) n
  have hsq0 := RelativeCurveCover.isPullback_baseChangeRelCover (reductionPoint aug)
    (sys.defAt n).cover
  refine IsPullback.of_iso' hsq0 (sys.defAt n).redIso.symm (Iso.refl _)
    (constCurveFibreIso D aug).symm (Iso.refl _) rfl ?_ (by simp) ?_
  · erw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (sys.defAt n).redIso_cover
  · erw [Iso.symm_hom, Category.comp_id]
    exact constCurveFibreIso_inv_comp_snd D aug

/-- Relation `truncAugImm D n ≫ truncProjImm D n = truncAugImm D (n + 1)`. -/
theorem truncAugImm_comp_truncProjImm {k : Type u} [Field k] (D : SmoothCurve k) (n : ℕ) :
    truncAugImm D n ≫ truncProjImm D n = truncAugImm D (n + 1) := by
  rw [truncAugImm, truncProjImm, truncAugImm, Category.assoc, constCurveProj_comp,
    TruncPoly.comp_aug]

/-- Relation `(curveIsoConstCurveZero D).hom = truncAugImm D 0`. -/
theorem curveIsoConstCurveZero_hom_eq {k : Type u} [Field k] (D : SmoothCurve k) :
    (curveIsoConstCurveZero D).hom = truncAugImm D 0 := rfl

end BaseChangePushforward

section TensorFiniteLocallyFreeAndNakayama

/-- `schemeTensor M L` inherits `SheafOfModules.IsFiniteLocallyFree` when `L` is finite locally
free of rank `1`. -/
theorem isFiniteLocallyFree_schemeTensor_rank_one {X : Scheme.{u}} (M L : X.Modules)
    (hM : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M)
    (hL : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (schemeTensor M L) := by
  have hM' := (Scheme.Modules.isFiniteLocallyFree_iff M).mpr hM
  have hL' := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff L 1).mpr hL
  rw [← Scheme.Modules.isFiniteLocallyFree_iff]
  intro x
  obtain ⟨U, hxU, I, hIfin, ⟨eM⟩⟩ := hM' x
  obtain ⟨V, hxV, ⟨eL⟩⟩ := hL' x
  let W := U ⊓ V
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  let rU : W.toScheme ⟶ U.toScheme := X.homOfLE inf_le_left
  let rV : W.toScheme ⟶ V.toScheme := X.homOfLE inf_le_right
  have heM_W : (Scheme.Modules.restrictFunctor W.ι).obj M ≅
      SheafOfModules.free.{u} I :=
    (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι inf_le_left).symm).app M ≪≫
      (Scheme.Modules.restrictFunctorComp rU U.ι).app M ≪≫
      (Scheme.Modules.restrictFunctor rU).mapIso eM ≪≫
      Stacks.Modules.restrictFreeIso rU I
  have heL_W : (Scheme.Modules.restrictFunctor W.ι).obj L ≅
      SheafOfModules.free.{u} (ULift.{u} (Fin 1)) :=
    (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι inf_le_right).symm).app L ≪≫
      (Scheme.Modules.restrictFunctorComp rV V.ι).app L ≪≫
      (Scheme.Modules.restrictFunctor rV).mapIso eL ≪≫
      Stacks.Modules.restrictFreeIso rV (ULift.{u} (Fin 1))
  let punitFinOne : PUnit.{u + 1} ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun k => by fin_cases k; rfl }
  have heL_unit : (Scheme.Modules.restrictFunctor W.ι).obj L ≅
      (SheafOfModules.unit W.toScheme.ringCatSheaf : W.toScheme.Modules) :=
    heL_W ≪≫
      (SheafOfModules.freeFunctor (R := W.toScheme.ringCatSheaf)).mapIso
        (Equiv.ulift.trans punitFinOne.symm).toIso ≪≫
      Limits.coproductUniqueIso (fun _ : PUnit.{u + 1} =>
        (SheafOfModules.unit W.toScheme.ringCatSheaf : W.toScheme.Modules))
  let eRightUnitor : schemeTensor (SheafOfModules.free.{u} (R := W.toScheme.ringCatSheaf) I)
      (SheafOfModules.unit W.toScheme.ringCatSheaf) ≅
      SheafOfModules.free.{u} (R := W.toScheme.ringCatSheaf) I := by
    let _ : MonoidalCategory (SheafOfModules.{u}
        (CategoryTheory.Sheaf.toRingCat.{u, u, u}
          (Opens.grothendieckTopology ↥W.toScheme) W.toScheme.sheaf)) :=
      Stacks.TensorSheafWorld.monoidalCategory.{u, u, u}
        (J := Opens.grothendieckTopology ↥W.toScheme) W.toScheme.sheaf
    exact @CategoryTheory.MonoidalCategory.rightUnitor
      (SheafOfModules.{u} (CategoryTheory.Sheaf.toRingCat.{u, u, u}
        (Opens.grothendieckTopology ↥W.toScheme) W.toScheme.sheaf))
      inferInstance _ _
  exact ⟨W, hxW, I, hIfin, ⟨restrictSchemeTensorIso W.ι M L ≪≫
    schemeTensorMapIso heM_W heL_unit ≪≫ eRightUnitor⟩⟩

/-- **Nakayama lifting of epimorphisms**: if `p : F ⟶ G` over `constCurve D (TruncPoly k (n + 1))`
becomes an epimorphism after pulling back along `truncProjImm D n`, then `p` is itself an
epimorphism. (Uses `(t^{n+1})^2 = 0` on stalks.) -/
theorem epi_of_pullback_truncProj_epi {k : Type u} [Field k] (D : SmoothCurve k) (n : ℕ)
    {F G : (constCurve D (TruncPoly k (n + 1))).toScheme.Modules} (p : F ⟶ G)
    (hp : Epi ((Scheme.Modules.pullback (truncProjImm D n)).map p)) : Epi p := by
  let X₁ := (constCurve D (TruncPoly k (n + 1))).toScheme
  refine (AlgebraicGeometry.SheafOfModules.epi_iff_surjective_stalkMap
    (O := X₁.ringCatSheaf) (M := (F : SheafOfModules.{u} X₁.ringCatSheaf))
    (N := G) p).2 fun x => ?_
  let tPow : TruncPoly k (n + 1) := (truncVar k (n + 1)) ^ (n + 1)
  have htSq : tPow * tPow = 0 := by
    rw [← pow_add, show (n + 1) + (n + 1) = (n + 1 + 1) + n by omega, pow_add,
      truncVar_pow_succ_eq_zero, zero_mul]
  let s : Γ(X₁, ⊤) := truncGlobalSection D (n + 1) tPow
  have hsSq : s * s = 0 := by
    dsimp only [s]
    rw [truncGlobalSection, ← map_mul, htSq, map_zero]
  let scG := scalarEndModule G s
  let S : ShortComplex X₁.Modules :=
    ShortComplex.mk scG (cokernel.π scG) (cokernel.condition scG)
  have hS_exact : S.Exact := ShortComplex.exact_cokernel scG
  let S' : ShortComplex (SheafOfModules.{u} X₁.ringCatSheaf) :=
    ShortComplex.mk (scG : (G : SheafOfModules.{u} _) ⟶ G)
      (cokernel.π scG : (G : SheafOfModules.{u} _) ⟶ cokernel scG) (cokernel.condition scG)
  have hS_exact' : S'.Exact := hS_exact
  have hStalk_exact : (S'.map (AlgebraicGeometry.SheafOfModules.stalkFunctor
      X₁.ringCatSheaf x)).Exact :=
    (AlgebraicGeometry.SheafOfModules.exact_iff_stalkFunctor_map_exact
      (O := X₁.ringCatSheaf) S').mp hS_exact' x
  have _ : Epi ((Scheme.Modules.pushforward (truncProjImm D n)).map
      ((Scheme.Modules.pullback (truncProjImm D n)).map p)) :=
    epi_pushforward_of_isClosedImmersion (truncProjImm D n) _
  have hcomm : p ≫ cokernel.π scG ≫ (projPushforwardPullbackIsoCokernel D n G).hom =
      (Scheme.Modules.pullbackPushforwardAdjunction (truncProjImm D n)).unit.app F ≫
        (Scheme.Modules.pushforward (truncProjImm D n)).map
          ((Scheme.Modules.pullback (truncProjImm D n)).map p) := by
    rw [cokernel_pi_comp_projPushforwardPullbackIsoCokernel D n G]
    exact (Scheme.Modules.pullbackPushforwardAdjunction (truncProjImm D n)).unit.naturality p
  have _ : Epi ((Scheme.Modules.pullbackPushforwardAdjunction (truncProjImm D n)).unit.app F) :=
    Stacks.ClosedImmersion.epi_unit_app (truncProjImm D n) F
  have hepi_comp : Epi (p ≫ cokernel.π scG ≫ (projPushforwardPullbackIsoCokernel D n G).hom) := by
    rw [hcomm]
    exact epi_comp _ _
  have hepi_pcok : Epi (p ≫ cokernel.π scG) := by
    have hEq : p ≫ cokernel.π scG =
        (p ≫ cokernel.π scG ≫ (projPushforwardPullbackIsoCokernel D n G).hom) ≫
          (projPushforwardPullbackIsoCokernel D n G).inv := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hEq]
    exact epi_comp _ _
  have hsurj_pcok_raw := (AlgebraicGeometry.SheafOfModules.epi_iff_surjective_stalkMap
    (O := X₁.ringCatSheaf) (M := (F : SheafOfModules.{u} _)) (N := cokernel scG)
    (p ≫ cokernel.π scG)).mp hepi_pcok x
  have hsurj_pcok : Function.Surjective (stalkLinearMap x (p ≫ cokernel.π scG)) := by
    intro y
    obtain ⟨z, hz⟩ := hsurj_pcok_raw y
    exact ⟨z, hz⟩
  let a : ToType (X₁.presheaf.stalk x) := (X₁.presheaf.Γgerm x).hom s
  have haSq : a * a = 0 := by
    rw [← map_mul, hsSq, map_zero]
  have hsc : ∀ m : ToType (TopCat.Presheaf.stalk G.val.presheaf x),
      stalkLinearMap x scG m = a • m := by
    intro m
    obtain ⟨W, hxW, mW, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.val.presheaf m
    rw [stalkLinearMap_germ x scG W hxW mW]
    let sW : Γ(X₁, W) := (X₁.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom s
    let sO : X₁.ringCatSheaf.obj.obj (op W) := sW
    change TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) G.val.presheaf W x hxW (sO • mW) = _
    erw [schemeMod_germ_smul G x W hxW sO mW]
    congr 1
    exact X₁.presheaf.germ_res_apply (homOfLE (le_top : W ≤ ⊤)) x hxW s
  have step : ∀ g : ToType (TopCat.Presheaf.stalk G.val.presheaf x),
      ∃ (f : ToType (TopCat.Presheaf.stalk F.val.presheaf x))
        (g' : ToType (TopCat.Presheaf.stalk G.val.presheaf x)),
        g = stalkLinearMap x p f + a • g' := by
    intro g
    obtain ⟨f, hf⟩ := hsurj_pcok (stalkLinearMap x (cokernel.π scG) g)
    have hfp : stalkLinearMap x (p ≫ cokernel.π scG) f =
        stalkLinearMap x (cokernel.π scG) (stalkLinearMap x p f) := by
      change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((Scheme.Modules.toPresheaf X₁).map (p ≫ cokernel.π scG))).hom f = _
      rw [Functor.map_comp, Functor.map_comp]
      rfl
    let gDiff : ToType (TopCat.Presheaf.stalk G.val.presheaf x) := g - stalkLinearMap x p f
    have hker : (AlgebraicGeometry.SheafOfModules.stalkMap X₁.ringCatSheaf x
        (cokernel.π scG)).hom gDiff = 0 := by
      change stalkLinearMap x (cokernel.π scG) (g - stalkLinearMap x p f) = 0
      rw [map_sub, ← hfp, hf, sub_self]
    have hmem := (ShortComplex.moduleCat_exact_iff _).mp hStalk_exact gDiff hker
    obtain ⟨g', hg'⟩ := hmem
    let g'' : ToType (TopCat.Presheaf.stalk G.val.presheaf x) := g'
    refine ⟨f, g'', ?_⟩
    have hg'' : stalkLinearMap x scG g'' = gDiff := hg'
    rw [hsc g''] at hg''
    calc g = stalkLinearMap x p f + gDiff := (add_sub_cancel _ _).symm
      _ = stalkLinearMap x p f + a • g'' := by rw [← hg'']
  suffices hsurj : Function.Surjective (stalkLinearMap x p) by
    intro g
    obtain ⟨f, hf⟩ := hsurj g
    exact ⟨f, hf⟩
  intro g
  obtain ⟨f₁, g₁, h₁⟩ := step g
  obtain ⟨f₂, g₂, h₂⟩ := step g₁
  refine ⟨f₁ + a • f₂, ?_⟩
  rw [map_add, (stalkLinearMap x p).map_smul a f₂]
  calc stalkLinearMap x p f₁ + a • stalkLinearMap x p f₂
      = stalkLinearMap x p f₁ + a • (stalkLinearMap x p f₂ + a • g₂) := by
        rw [smul_add, smul_smul, haSq, zero_smul, add_zero]
    _ = g := by rw [← h₂, ← h₁]

end TensorFiniteLocallyFreeAndNakayama

section SectionEquiv

/-- The structure sheaf `𝒪_X` viewed explicitly as an object of `X.Modules`. -/
def schemeUnit (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- Bijection between `unit ⟶ M` and `Γ(M, ⊤)` on any scheme `X`. -/
def sectionsEquivTop {X : Scheme.{u}} (M : X.Modules) :
    (schemeUnit X ⟶ M) ≃+ Γ(M, ⊤) where
  toFun f := (f.val.app (op ⊤)).hom (1 : Γ(X, ⊤))
  invFun s := M.unitHomEquiv.symm
    (PresheafOfModules.sectionsMk (fun U => M.presheaf.map U.unop.leTop.op s)
      (fun {U V} i => by
        change M.presheaf.map i (M.presheaf.map U.unop.leTop.op s) =
          M.presheaf.map V.unop.leTop.op s
        rw [← Functor.map_comp_apply]
        congr 2))
  left_inv f := by
    apply M.unitHomEquiv.injective
    ext U
    cases U with
    | op U =>
      simp only [Equiv.apply_symm_apply]
      have hnat : M.presheaf.map U.leTop.op ((f.val.app (op ⊤)).hom (1 : Γ(X, ⊤))) =
          (f.val.app (op U)).hom ((X.presheaf.map U.leTop.op).hom (1 : Γ(X, ⊤))) :=
        (congrArg (fun φ => φ.hom (1 : Γ(X, ⊤))) (f.val.naturality U.leTop.op)).symm
      exact hnat.trans (congrArg (f.val.app (op U)).hom (map_one (X.presheaf.map U.leTop.op).hom))
  right_inv s := by
    have h := congrArg (fun x : M.sections => x.val (op ⊤))
      (M.unitHomEquiv.apply_symm_apply
        (PresheafOfModules.sectionsMk (fun U => M.presheaf.map U.unop.leTop.op s)
          (fun {U V} i => by
            change M.presheaf.map i (M.presheaf.map U.unop.leTop.op s) =
              M.presheaf.map V.unop.leTop.op s
            rw [← Functor.map_comp_apply]
            congr 2)))
    exact h.trans (by
      change M.presheaf.map (𝟙 (op ⊤)) s = s
      rw [CategoryTheory.Functor.map_id]
      rfl)
  map_add' _ _ := rfl

@[simp]
theorem sectionsEquivTop_apply {X : Scheme.{u}} (M : X.Modules)
    (f : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M) :
    sectionsEquivTop M f = (f.val.app (op ⊤)).hom (1 : Γ(X, ⊤)) := rfl

/-- Naturality of `Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso` in the left factor. -/
theorem pullbackTensorIso_naturality_left {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M₁ M₂ : Y.Modules} (N : Y.Modules) (φ : M₁ ⟶ M₂) :
    (Scheme.Modules.pullback f).map
        (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).flip.obj N).map φ) ≫
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f M₂ N).hom =
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f M₁ N).hom ≫
        ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj
              ((Scheme.Modules.pullback f).obj N)).map ((Scheme.Modules.pullback f).map φ) := by
  have h : (Scheme.Modules.pullback f).map
        ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩)).map
            ((φ, 𝟙 N) : (M₁, N) ⟶ (M₂, N))) ≫
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f M₂ N).hom =
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f M₁ N).hom ≫
        (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩)).map
            (((Scheme.Modules.pullback f).map φ, (Scheme.Modules.pullback f).map (𝟙 N)) :
              ((Scheme.Modules.pullback f).obj M₁, (Scheme.Modules.pullback f).obj N) ⟶
                ((Scheme.Modules.pullback f).obj M₂, (Scheme.Modules.pullback f).obj N)) :=
    (Stacks.RingedSpace.comparisonNatTrans f.toLRSHom.toShHom).naturality
      ((φ, 𝟙 N) : (M₁, N) ⟶ (M₂, N))
  rw [(Scheme.Modules.pullback f).map_id] at h
  have hL : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).flip.obj N).map φ =
      (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩)).map
          ((φ, 𝟙 N) : (M₁, N) ⟶ (M₂, N)) :=
    (Stacks.SheafOfModules.Tensor.sheafTensor_map_app _ φ N).trans
      (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ φ (𝟙 N)).symm
  have hR : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj
          ((Scheme.Modules.pullback f).obj N)).map ((Scheme.Modules.pullback f).map φ) =
      (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩)).map
          (((Scheme.Modules.pullback f).map φ, 𝟙 ((Scheme.Modules.pullback f).obj N)) :
            ((Scheme.Modules.pullback f).obj M₁, (Scheme.Modules.pullback f).obj N) ⟶
              ((Scheme.Modules.pullback f).obj M₂, (Scheme.Modules.pullback f).obj N)) :=
    (Stacks.SheafOfModules.Tensor.sheafTensor_map_app _ ((Scheme.Modules.pullback f).map φ)
      ((Scheme.Modules.pullback f).obj N)).trans
      (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _
        ((Scheme.Modules.pullback f).map φ) (𝟙 ((Scheme.Modules.pullback f).obj N))).symm
  rw [hL, hR]
  exact h

/-- Naturality of `Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso` in the right factor. -/
theorem pullbackTensorIso_naturality_right {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) {N₁ N₂ : Y.Modules} (ψ : N₁ ⟶ N₂) :
    (Scheme.Modules.pullback f).map
        (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).obj M).map ψ) ≫
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f M N₂).hom =
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f M N₁).hom ≫
        ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj
              ((Scheme.Modules.pullback f).obj M)).map ((Scheme.Modules.pullback f).map ψ) := by
  have h : (Scheme.Modules.pullback f).map
        ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩)).map
            ((𝟙 M, ψ) : (M, N₁) ⟶ (M, N₂))) ≫
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f M N₂).hom =
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f M N₁).hom ≫
        (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩)).map
            (((Scheme.Modules.pullback f).map (𝟙 M), (Scheme.Modules.pullback f).map ψ) :
              ((Scheme.Modules.pullback f).obj M, (Scheme.Modules.pullback f).obj N₁) ⟶
                ((Scheme.Modules.pullback f).obj M, (Scheme.Modules.pullback f).obj N₂)) :=
    (Stacks.RingedSpace.comparisonNatTrans f.toLRSHom.toShHom).naturality
      ((𝟙 M, ψ) : (M, N₁) ⟶ (M, N₂))
  rw [(Scheme.Modules.pullback f).map_id] at h
  have hL : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).obj M).map ψ =
      (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩)).map
          ((𝟙 M, ψ) : (M, N₁) ⟶ (M, N₂)) :=
    (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ (𝟙 M) ψ).symm
  have hR : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj
          ((Scheme.Modules.pullback f).obj M)).map ((Scheme.Modules.pullback f).map ψ) =
      (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩)).map
          ((𝟙 ((Scheme.Modules.pullback f).obj M), (Scheme.Modules.pullback f).map ψ) :
            ((Scheme.Modules.pullback f).obj M, (Scheme.Modules.pullback f).obj N₁) ⟶
              ((Scheme.Modules.pullback f).obj M, (Scheme.Modules.pullback f).obj N₂)) :=
    (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _
      (𝟙 ((Scheme.Modules.pullback f).obj M)) ((Scheme.Modules.pullback f).map ψ)).symm
  rw [hL, hR]
  exact h

end SectionEquiv

end SimplyBranched.Deformation
