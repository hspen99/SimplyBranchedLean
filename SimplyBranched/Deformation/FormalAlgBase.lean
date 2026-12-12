/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgCohomology
public import SimplyBranched.Deformation.FormalAlgRelativeSpec
public import SimplyBranched.Deformation.FormalTrunc
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.TensorProduct.Quotient
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective
public import StacksFrontier.AlgebraicGeometry.Cohomology.DerivedSections
public import StacksFrontier.AlgebraicGeometry.Cohomology.InjectiveFlasqueModules
public import StacksFrontier.AlgebraicGeometry.Modules.StalkSupport

/-!
# Base geometry and closed-immersion cohomology for formal algebraisation

This module collects the base-change geometry of `constCurve D A = D ×_k Spec A` along
`k`-algebra homomorphisms (in particular `TruncPoly.proj` and `TruncPoly.aug`) and the
pushforward cohomology exactness / `H¹`-preservation results along closed immersions.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

section BaseGeometry

/-- Pullback projection from `(constCurve D A).toScheme` onto `D.toScheme`. -/
abbrev constCurveToCurve {k : Type u} [Field k] (D : SmoothCurve k) (A : Type u)
    [CommRing A] [Algebra k A] : (constCurve D A).toScheme ⟶ D.toScheme :=
  pullback.snd (baseSpecMap k A) D.str

/-- The canonical pullback square for `constCurve D A = D ×_k Spec A`. -/
theorem isPullback_constCurve {k : Type u} [Field k] (D : SmoothCurve k) (A : Type u)
    [CommRing A] [Algebra k A] :
    IsPullback (constCurveToCurve D A) (constCurve D A).str D.str (baseSpecMap k A) :=
  (IsPullback.of_hasPullback (baseSpecMap k A) D.str).flip

/-- `constCurveProj D φ` composed with the curve projection equals the target curve projection. -/
@[reassoc]
theorem constCurveProj_comp_toCurve {k : Type u} [Field k] (D : SmoothCurve k)
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
    (φ : A' →ₐ[k] A) :
    CompatibleFormalSystem.constCurveProj D φ ≫ constCurveToCurve D A' = constCurveToCurve D A := by
  dsimp only [CompatibleFormalSystem.constCurveProj, constCurveToCurve, constCurve,
    RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str, pullback.map]
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- `constCurveProj D φ` followed by `(constCurve D A').str` factors through `Spec.map φ`. -/
@[reassoc]
theorem constCurveProj_comp_str {k : Type u} [Field k] (D : SmoothCurve k)
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
    (φ : A' →ₐ[k] A) :
    CompatibleFormalSystem.constCurveProj D φ ≫ (constCurve D A').str =
      (constCurve D A).str ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  dsimp only [CompatibleFormalSystem.constCurveProj, constCurve, RelativeSmoothCurve.baseChange,
    RelativeSmoothCurve.str, pullback.map]
  exact pullback.lift_fst _ _ _

/-- Functorial compatibility of `constCurveProj` with composition of `k`-algebra homs. -/
theorem constCurveProj_comp {k : Type u} [Field k] (D : SmoothCurve k)
    {A'' A' A : Type u} [CommRing A''] [CommRing A'] [CommRing A]
    [Algebra k A''] [Algebra k A'] [Algebra k A]
    (φ₁ : A'' →ₐ[k] A') (φ₂ : A' →ₐ[k] A) :
    CompatibleFormalSystem.constCurveProj D φ₂ ≫ CompatibleFormalSystem.constCurveProj D φ₁ =
      CompatibleFormalSystem.constCurveProj D (φ₂.comp φ₁) := by
  apply pullback.hom_ext
  · change (CompatibleFormalSystem.constCurveProj D φ₂ ≫ CompatibleFormalSystem.constCurveProj D φ₁) ≫
        (constCurve D A'').str =
      CompatibleFormalSystem.constCurveProj D (φ₂.comp φ₁) ≫ (constCurve D A'').str
    rw [Category.assoc, constCurveProj_comp_str, ← Category.assoc, constCurveProj_comp_str,
      Category.assoc, ← Spec.map_comp, constCurveProj_comp_str]
    rfl
  · change (CompatibleFormalSystem.constCurveProj D φ₂ ≫ CompatibleFormalSystem.constCurveProj D φ₁) ≫
        constCurveToCurve D A'' =
      CompatibleFormalSystem.constCurveProj D (φ₂.comp φ₁) ≫ constCurveToCurve D A''
    rw [Category.assoc, constCurveProj_comp_toCurve, constCurveProj_comp_toCurve,
      constCurveProj_comp_toCurve]

/-- The canonical pullback square expressing `constCurve D A` as the base change of
`constCurve D A'` along `Spec.map φ`. -/
theorem isPullback_constCurveProj {k : Type u} [Field k] (D : SmoothCurve k)
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
    (φ : A' →ₐ[k] A) :
    IsPullback
      (CompatibleFormalSystem.constCurveProj D φ)
      (constCurve D A).str
      (constCurve D A').str
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
  have hfac : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ baseSpecMap k A' = baseSpecMap k A := by
    rw [baseSpecMap, baseSpecMap, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext r
    change φ (algebraMap k A' r) = algebraMap k A r
    exact AlgHom.commutes φ r
  have hs : IsPullback (constCurve D A).str
      (CompatibleFormalSystem.constCurveProj D φ ≫ constCurveToCurve D A')
      (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ baseSpecMap k A')
      D.str := by
    rw [constCurveProj_comp_toCurve, hfac]
    exact IsPullback.of_hasPullback (baseSpecMap k A) D.str
  have ht : IsPullback (constCurve D A').str (constCurveToCurve D A')
      (baseSpecMap k A') D.str :=
    IsPullback.of_hasPullback (baseSpecMap k A') D.str
  exact (IsPullback.of_bot hs (constCurveProj_comp_str D φ).symm ht).flip

/-- When `φ : A' →ₐ[k] A` is surjective, `constCurveProj D φ` is a closed immersion. -/
theorem isClosedImmersion_constCurveProj {k : Type u} [Field k] (D : SmoothCurve k)
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
    (φ : A' →ₐ[k] A) (hφ : Function.Surjective φ) :
    IsClosedImmersion (CompatibleFormalSystem.constCurveProj D φ) := by
  have hsp : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom φ.toRingHom) hφ
  exact MorphismProperty.of_isPullback (isPullback_constCurveProj D φ).flip hsp

theorem locallyOfFiniteType_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
    LocallyOfFiniteType f :=
  inferInstance

/-- `constCurve D A` is locally Noetherian whenever `A` is a Noetherian `k`-algebra. -/
theorem isLocallyNoetherian_constCurve {k : Type u} [Field k] (D : SmoothCurve k)
    (A : Type u) [CommRing A] [Algebra k A] [IsNoetherianRing A] :
    IsLocallyNoetherian (constCurve D A).toScheme :=
  @LocallyOfFiniteType.isLocallyNoetherian _ _ (constCurve D A).str
    (@locallyOfFiniteType_of_smooth _ _ (constCurve D A).str (constCurve D A).smoothRelDim.smooth)
    ((@isLocallyNoetherian_Spec (CommRingCat.of A)).mpr ‹IsNoetherianRing A›)

/-- `constCurve D (PowerSeries k)` is locally Noetherian. -/
instance isLocallyNoetherian_constCurve_powerSeries {k : Type u} [Field k] (D : SmoothCurve k) :
    IsLocallyNoetherian (constCurve D (PowerSeries k)).toScheme :=
  isLocallyNoetherian_constCurve D (PowerSeries k)

/-- `constCurve D (TruncPoly k n)` is locally Noetherian. -/
instance isLocallyNoetherian_constCurve_trunc {k : Type u} [Field k] (D : SmoothCurve k)
    (n : ℕ) : IsLocallyNoetherian (constCurve D (TruncPoly k n)).toScheme :=
  @isLocallyNoetherian_constCurve k _ D (TruncPoly k n) _ _
    (isNoetherianRing_of_surjective (Polynomial k) (TruncPoly k n)
      (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective)

/-- Canonical isomorphism `D.toScheme ≅ (constCurve D k).toScheme` over `Spec k`. -/
def curveIsoConstCurveBase {k : Type u} [Field k] (D : SmoothCurve k) :
    D.toScheme ≅ (constCurve D k).toScheme := by
  have heq : baseSpecMap k k = 𝟙 (Spec (.of k)) := by
    rw [baseSpecMap, ← Spec.map_id]; congr 1
  refine ⟨pullback.lift (f := baseSpecMap k k) (g := D.toRelativeSmoothCurve.str)
      D.str (𝟙 D.toScheme)
      (by rw [heq, Category.comp_id]; exact (Category.id_comp D.str).symm),
    pullback.snd (baseSpecMap k k) D.toRelativeSmoothCurve.str, ?_, ?_⟩
  · exact pullback.lift_snd _ _ _
  · apply pullback.hom_ext
    · change (constCurveToCurve D k ≫ pullback.lift (f := baseSpecMap k k)
          (g := D.toRelativeSmoothCurve.str) D.str (𝟙 D.toScheme) _) ≫
          pullback.fst (baseSpecMap k k) D.toRelativeSmoothCurve.str =
        𝟙 (constCurve D k).toScheme ≫ pullback.fst (baseSpecMap k k) D.toRelativeSmoothCurve.str
      erw [Category.assoc, pullback.lift_fst, Category.id_comp]
      rw [← Category.comp_id (pullback.fst (baseSpecMap k k) D.toRelativeSmoothCurve.str), ← heq]
      exact pullback.condition.symm
    · erw [Category.assoc, pullback.lift_snd, Category.comp_id]

theorem curveIsoConstCurveBase_hom_str {k : Type u} [Field k] (D : SmoothCurve k) :
    (curveIsoConstCurveBase D).hom ≫ (constCurve D k).str = D.str := by
  dsimp [curveIsoConstCurveBase, constCurve, RelativeSmoothCurve.baseChange,
    RelativeSmoothCurve.str]
  exact pullback.lift_fst _ _ _

theorem curveIsoConstCurveBase_hom_toCurve {k : Type u} [Field k] (D : SmoothCurve k) :
    (curveIsoConstCurveBase D).hom ≫ constCurveToCurve D k = 𝟙 D.toScheme := by
  dsimp [curveIsoConstCurveBase, constCurveToCurve]
  exact pullback.lift_snd _ _ _

/-- Canonical equivalence `TruncPoly k 0 ≃ₐ[k] k`. -/
def truncPolyZeroEquivBase (k : Type u) [Field k] : TruncPoly k 0 ≃ₐ[k] k :=
  AlgEquiv.ofBijective (TruncPoly.aug (k := k) 0)
    ⟨fun x y hxy => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr
      rw [Ideal.mem_span_singleton, pow_one, Polynomial.X_dvd_iff, Polynomial.coeff_sub,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, sub_eq_zero]
      exact hxy,
      TruncPoly.aug_surjective 0⟩

theorem constCurveProj_comp_eq_id {k : Type u} [Field k] (D : SmoothCurve k)
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ₁ : B →ₐ[k] A) (φ₂ : A →ₐ[k] B) (hcomp : φ₂.comp φ₁ = AlgHom.id k B) :
    CompatibleFormalSystem.constCurveProj D φ₂ ≫ CompatibleFormalSystem.constCurveProj D φ₁ =
      𝟙 (constCurve D B).toScheme := by
  rw [constCurveProj_comp]
  apply pullback.hom_ext
  · change CompatibleFormalSystem.constCurveProj D (φ₂.comp φ₁) ≫ (constCurve D B).str =
      𝟙 (constCurve D B).toScheme ≫ (constCurve D B).str
    rw [constCurveProj_comp_str, Category.id_comp]
    have hring : CommRingCat.ofHom (φ₂.comp φ₁).toRingHom = 𝟙 (CommRingCat.of B) := by
      apply CommRingCat.hom_ext; ext x
      exact congrArg (fun f : B →ₐ[k] B => f x) hcomp
    rw [hring, Spec.map_id, Category.comp_id]
  · change CompatibleFormalSystem.constCurveProj D (φ₂.comp φ₁) ≫ constCurveToCurve D B =
      𝟙 (constCurve D B).toScheme ≫ constCurveToCurve D B
    rw [constCurveProj_comp_toCurve, Category.id_comp]

/-- Canonical isomorphism `D.toScheme ≅ (constCurve D (TruncPoly k 0)).toScheme`. -/
def curveIsoConstCurveZero {k : Type u} [Field k] (D : SmoothCurve k) :
    D.toScheme ≅ (constCurve D (TruncPoly k 0)).toScheme :=
  curveIsoConstCurveBase D ≪≫
    ⟨CompatibleFormalSystem.constCurveProj D (TruncPoly.aug (k := k) 0),
     CompatibleFormalSystem.constCurveProj D (truncPolyZeroEquivBase k).symm.toAlgHom,
     constCurveProj_comp_eq_id D _ _
       (AlgHom.ext fun x => (truncPolyZeroEquivBase k).apply_symm_apply x),
     constCurveProj_comp_eq_id D _ _
       (AlgHom.ext fun x => (truncPolyZeroEquivBase k).symm_apply_apply x)⟩

/-- Factoring `W.ι ≫ g : W.toScheme ⟶ Spec (.of B)` through `hW.isoSpec`. -/
theorem affineOpen_ι_comp_toSpec {Z : Scheme.{u}} {B : Type u} [CommRing B]
    (g : Z ⟶ Spec (.of B)) {W : Z.Opens} (hW : IsAffineOpen W) :
    hW.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of B)).inv ≫ g.appLE ⊤ W le_top) =
      W.ι ≫ g := by
  refine ext_of_isAffine ?_
  calc (hW.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of B)).inv ≫ g.appLE ⊤ W le_top)).appTop
      = (Spec.map ((Scheme.ΓSpecIso (.of B)).inv ≫ g.appLE ⊤ W le_top)).appTop ≫
          hW.isoSpec.hom.appTop :=
          Scheme.Hom.comp_appTop _ _
    _ = ((Spec.map ((Scheme.ΓSpecIso (.of B)).inv ≫ g.appLE ⊤ W le_top)).appTop ≫
          (Scheme.ΓSpecIso Γ(Z, W)).hom) ≫ W.topIso.inv := by
          rw [hW.isoSpec_hom_appTop, Category.assoc]
    _ = ((Scheme.ΓSpecIso (.of B)).hom ≫
          ((Scheme.ΓSpecIso (.of B)).inv ≫ g.appLE ⊤ W le_top)) ≫ W.topIso.inv := by
          rw [Scheme.ΓSpecIso_naturality]
    _ = g.appLE ⊤ W le_top ≫ W.topIso.inv := by
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    _ = (W.ι ≫ g).appTop := by
          rw [Scheme.Hom.comp_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.ι_appTop]
          dsimp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
          exact (Category.assoc _ _ _).trans <| by
            have h1 : (Z.presheaf.map (homOfLE (by simp : W ≤ g ⁻¹ᵁ ⊤)).op ≫
                Z.presheaf.map (eqToHom W.ι_image_top).op) =
                Z.presheaf.map (homOfLE (by simp : W.ι ''ᵁ ⊤ ≤ g ⁻¹ᵁ ⊤)).op := by
              rw [← CategoryTheory.Functor.map_comp]
              congr 1
            exact congrArg (g.app ⊤ ≫ ·) h1

theorem mem_ker_constCurveProj_app_aux {k : Type u} [Field k] (D : SmoothCurve k)
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
    (φ : A' →ₐ[k] A) (hφ : Function.Surjective φ) (r : A')
    (hker : RingHom.ker φ.toRingHom = Ideal.span {r})
    (U : (constCurve D A').toScheme.affineOpens) (a : Γ((constCurve D A').toScheme, U.1))
    [Algebra A' A] [Algebra A' Γ((constCurve D A').toScheme, U.1)]
    (hAlgA : algebraMap A' A = φ.toRingHom)
    (hAlgU : algebraMap A' Γ((constCurve D A').toScheme, U.1) =
      ((Scheme.ΓSpecIso (.of A')).inv ≫ (constCurve D A').str.appLE ⊤ U.1 le_top).hom) :
    ((CompatibleFormalSystem.constCurveProj D φ).app U.1).hom a = 0 ↔
      a ∈ Ideal.span
        {(((Scheme.ΓSpecIso (.of A')).inv ≫ (constCurve D A').str.appLE ⊤ U.1 le_top).hom r)} := by
  let f := CompatibleFormalSystem.constCurveProj D φ
  have hci := isClosedImmersion_constCurveProj D φ hφ
  have haff : IsAffineHom f :=
    isAffineHom_of_isInducing _ hci.isClosedEmbedding.isInducing hci.isClosedEmbedding.isClosed_range
  have hpre : IsAffineOpen (f ⁻¹ᵁ U.1) := @IsAffineOpen.preimage _ _ U.1 U.2 f haff
  have hU_str : U.1 ≤ (constCurve D A').str ⁻¹ᵁ ⊤ := le_top
  have hpre_str : f ⁻¹ᵁ U.1 ≤ (constCurve D A).str ⁻¹ᵁ ⊤ := le_top
  let bMap := (Scheme.ΓSpecIso (.of A')).inv ≫ (constCurve D A').str.appLE ⊤ U.1 hU_str
  let bMapA := (Scheme.ΓSpecIso (.of A)).inv ≫ (constCurve D A).str.appLE ⊤ (f ⁻¹ᵁ U.1) hpre_str
  let φHom := CommRingCat.ofHom φ.toRingHom
  have sqU : IsPullback
      (f ∣_ U.1)
      ((f ⁻¹ᵁ U.1).ι ≫ (constCurve D A).str)
      (U.1.ι ≫ (constCurve D A').str)
      (Spec.map φHom) :=
    (isPullback_morphismRestrict f U.1).paste_vert (isPullback_constCurveProj D φ)
  have hres_spec : hpre.isoSpec.hom ≫ Spec.map (f.app U.1) ≫ U.2.isoSpec.inv = f ∣_ U.1 := by
    have h := specMap_comp_isoSpec_inv_resLE f U.2 hpre le_rfl
    rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.resLE_eq_morphismRestrict] at h
    exact h
  have sqSpec : IsPullback
      (Spec.map (f.app U.1))
      (Spec.map bMapA)
      (Spec.map bMap)
      (Spec.map φHom) := by
    refine sqU.of_iso hpre.isoSpec U.2.isoSpec (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ (by simp)
    · rw [← hres_spec, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · simp only [Iso.refl_hom, Category.comp_id]
      exact (affineOpen_ι_comp_toSpec (constCurve D A).str hpre).symm
    · simp only [Iso.refl_hom, Category.comp_id]
      exact (affineOpen_ι_comp_toSpec (constCurve D A').str U.2).symm
  have sqTens : IsPullback
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft :
          Γ((constCurve D A').toScheme, U.1) →ₐ[A']
            Γ((constCurve D A').toScheme, U.1) ⊗[A'] A).toRingHom))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight :
          A →ₐ[A'] Γ((constCurve D A').toScheme, U.1) ⊗[A'] A).toRingHom))
      (Spec.map bMap)
      (Spec.map φHom) := by
    have hpo := CommRingCat.isPushout_tensorProduct
      A' (Γ((constCurve D A').toScheme, U.1)) A
    have hbMap_eq : CommRingCat.ofHom (algebraMap A' Γ((constCurve D A').toScheme, U.1)) = bMap := by
      apply CommRingCat.hom_ext; exact hAlgU
    have hφ_eq : CommRingCat.ofHom (algebraMap A' A) = φHom := by
      apply CommRingCat.hom_ext; exact hAlgA
    rw [hbMap_eq, hφ_eq] at hpo
    exact isPullback_SpecMap_of_isPushout bMap φHom _ _ hpo
  let eSpec := sqTens.isoIsPullback (Spec Γ((constCurve D A').toScheme, U.1)) (Spec (.of A)) sqSpec
  have he_fst : eSpec.hom ≫ Spec.map (f.app U.1) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
        Γ((constCurve D A').toScheme, U.1) →ₐ[A'] _).toRingHom) :=
    sqTens.isoIsPullback_hom_fst _ _ sqSpec
  let eApp : Γ((constCurve D A).toScheme, f ⁻¹ᵁ U.1) ≅
      CommRingCat.of (Γ((constCurve D A').toScheme, U.1) ⊗[A'] A) :=
    (Scheme.ΓSpecIso Γ((constCurve D A).toScheme, f ⁻¹ᵁ U.1)).symm ≪≫
      ⟨eSpec.hom.appTop, eSpec.inv.appTop,
        by rw [← Scheme.Hom.comp_appTop, eSpec.inv_hom_id]; rfl,
        by rw [← Scheme.Hom.comp_appTop, eSpec.hom_inv_id]; rfl⟩ ≪≫
      Scheme.ΓSpecIso (CommRingCat.of (Γ((constCurve D A').toScheme, U.1) ⊗[A'] A))
  have he_comp : f.app U.1 ≫ eApp.hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
        Γ((constCurve D A').toScheme, U.1) →ₐ[A'] _).toRingHom := by
    dsimp only [eApp, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Category.assoc, ← Category.assoc (Spec.map (f.app U.1)).appTop,
      ← Scheme.Hom.comp_appTop, he_fst, Scheme.ΓSpecIso_naturality, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  let eRing : Γ((constCurve D A).toScheme, f ⁻¹ᵁ U.1) ≃+*
      Γ((constCurve D A').toScheme, U.1) ⊗[A'] A :=
    eApp.commRingCatIsoToRingEquiv
  let qEquiv : (A' ⧸ Ideal.span {r}) ≃ₐ[A'] A :=
    { __ := (Ideal.quotEquivOfEq hker.symm).trans
        (RingHom.quotientKerEquivOfSurjective (f := φ.toRingHom) hφ)
      commutes' := fun x => by
        change RingHom.quotientKerEquivOfSurjective (f := φ.toRingHom) hφ
            (Ideal.Quotient.mk _ x) = algebraMap A' A x
        rw [RingHom.quotientKerEquivOfSurjective_apply_mk hφ x, hAlgA] }
  let qTens : (Γ((constCurve D A').toScheme, U.1) ⧸
      (Ideal.span {r}).map (algebraMap A' (Γ((constCurve D A').toScheme, U.1)))) ≃+*
      Γ((constCurve D A').toScheme, U.1) ⊗[A'] A :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot
      (Γ((constCurve D A').toScheme, U.1)) (Ideal.span {r})).toRingEquiv.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl :
        Γ((constCurve D A').toScheme, U.1) ≃ₐ[A'] _) qEquiv).toRingEquiv
  have heRing_app (x : Γ((constCurve D A').toScheme, U.1)) :
      eRing ((f.app U.1).hom x) = x ⊗ₜ[A'] 1 :=
    congrArg (fun k : CommRingCat.of Γ((constCurve D A').toScheme, U.1) ⟶ _ => k.hom x) he_comp
  have hquot_mk (x : Γ((constCurve D A').toScheme, U.1)) :
      qTens (Ideal.Quotient.mk ((Ideal.span {r}).map (algebraMap A' _)) x) = x ⊗ₜ[A'] 1 := by
    dsimp only [qTens]
    rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv,
      Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have hmem_span : ((Ideal.span {r}).map (algebraMap A'
      (Γ((constCurve D A').toScheme, U.1)))) = Ideal.span {bMap.hom r} := by
    rw [hAlgU, Ideal.map_span, Set.image_singleton]
  constructor
  · intro ha
    have h0 : qTens (Ideal.Quotient.mk ((Ideal.span {r}).map (algebraMap A' _)) a) = 0 := by
      rw [hquot_mk, ← heRing_app a, ha, map_zero]
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hmem_span]
    exact qTens.injective (h0.trans (map_zero qTens).symm)
  · intro ha
    rw [← hmem_span, ← Ideal.Quotient.eq_zero_iff_mem] at ha
    apply eRing.injective
    rw [heRing_app, ← hquot_mk, ha, map_zero, map_zero]

/-- Affine kernel characterization for `CompatibleFormalSystem.constCurveProj D φ` when `φ` is
surjective with principal kernel `Ideal.span {r}`: on any affine open `U` of `constCurve D A'`,
the kernel ideal of the pullback comorphism is generated by the image of `r` in
`Γ(constCurve D A', U)`. -/
theorem mem_ker_constCurveProj_app_iff_mem_span {k : Type u} [Field k] (D : SmoothCurve k)
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
    (φ : A' →ₐ[k] A) (hφ : Function.Surjective φ) (r : A')
    (hker : RingHom.ker φ.toRingHom = Ideal.span {r})
    (U : (constCurve D A').toScheme.affineOpens) (a : Γ((constCurve D A').toScheme, U.1)) :
    ((CompatibleFormalSystem.constCurveProj D φ).app U.1).hom a = 0 ↔
      a ∈ Ideal.span
        {(((Scheme.ΓSpecIso (.of A')).inv ≫ (constCurve D A').str.appLE ⊤ U.1 le_top).hom r)} :=
  @mem_ker_constCurveProj_app_aux k _ D A' A _ _ _ _ φ hφ r hker U a
    φ.toRingHom.toAlgebra
    (((Scheme.ΓSpecIso (.of A')).inv ≫ (constCurve D A').str.appLE ⊤ U.1 le_top).hom.toAlgebra)
    rfl rfl

end BaseGeometry

section ClosedPushforwardCohomology

open Stacks.Cohomology Stacks.Cohomology.FlasqueAcyclic Stacks.AmpleCohomologicalCriterion

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Any sheaf of modules on a scheme has subsingleton sections over `⊥`. -/
theorem subsingleton_sections_bot {X : Scheme.{u}} (M : X.Modules) :
    Subsingleton Γ(M, ⊥) := by
  refine ⟨fun a b => ?_⟩
  let Fsh : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨M.val.presheaf, M.isSheaf⟩
  exact TopCat.Sheaf.eq_of_locally_eq' Fsh (fun _ : PEmpty.{u + 1} => ⊥) ⊥
    (fun e => PEmpty.elim e)
    (fun _ hx => absurd hx (by simp)) a b (fun e => PEmpty.elim e)

/-- The direct image along a closed immersion preserves epimorphisms of sheaves of modules. -/
theorem epi_pushforward_of_isClosedImmersion {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] {A B : Z.Modules} (p : A ⟶ B) [Epi p] :
    Epi ((Scheme.Modules.pushforward i).map p) := by
  have hsupp_zero : ∀ x : X, x ∉ SheafOfModules.supp
      (cokernel ((Scheme.Modules.pushforward i).map p)) := by
    intro x
    rw [← Scheme.Modules.surjective_stalkLinearMap_iff_notMem_supp_cokernel]
    by_cases hx : x ∈ Set.range i.base
    · obtain ⟨y, rfl⟩ := hx
      have hp_y : Function.Surjective ((Scheme.Modules.stalkFunctor Z y).map p).hom :=
        (ModuleCat.epi_iff_surjective _).mp
          (@Functor.map_epi _ _ _ _ (Scheme.Modules.stalkFunctor Z y) _ _ _ p ‹Epi p›)
      intro z
      obtain ⟨V, hxV, b, rfl⟩ := TopCat.Presheaf.exists_germ_eq
        ((Scheme.Modules.pushforward i).obj B).val.presheaf z
      have hyV : y ∈ i ⁻¹ᵁ V := hxV
      let z_y := TopCat.Presheaf.germ B.val.presheaf (i ⁻¹ᵁ V) y hyV b
      obtain ⟨a_y, ha_y⟩ := hp_y z_y
      dsimp only [z_y] at ha_y
      obtain ⟨W₀, hyW₀, a₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq A.val.presheaf a_y
      have hg_eq : TopCat.Presheaf.germ B.val.presheaf W₀ y hyW₀ ((p.val.app (.op W₀)).hom a₀) =
          TopCat.Presheaf.germ B.val.presheaf (i ⁻¹ᵁ V) y hyV b := by
        rw [← ha_y]
        exact (TopCat.Presheaf.stalkFunctor_map_germ_apply
          W₀ y hyW₀ ((Scheme.Modules.toPresheaf _).map p) a₀).symm
      obtain ⟨W, hyW, ι₁, ι₂, hW_eq⟩ :=
        TopCat.Presheaf.germ_eq B.val.presheaf y hyW₀ hyV _ _ hg_eq
      obtain ⟨U₀, hU₀_open, hU₀_eq⟩ :=
        i.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp W.isOpen
      let U : X.Opens := ⟨U₀, hU₀_open⟩ ⊓ V
      have hxU : i.base y ∈ U := ⟨by show y ∈ i.base ⁻¹' U₀; rw [hU₀_eq]; exact hyW, hxV⟩
      have hU_le_W : i ⁻¹ᵁ U ≤ W := fun q hq => by
        show q ∈ (W : Set Z)
        rw [← hU₀_eq]
        exact hq.1
      have hU_le_V : i ⁻¹ᵁ U ≤ i ⁻¹ᵁ V := i.preimage_mono inf_le_right
      let aU : Γ((Scheme.Modules.pushforward i).obj A, U) :=
        (A.val.presheaf.map (homOfLE (hU_le_W.trans ι₁.le)).op).hom a₀
      refine ⟨TopCat.Presheaf.germ ((Scheme.Modules.pushforward i).obj A).val.presheaf U
          (i.base y) hxU aU, ?_⟩
      have hsg : ((Scheme.Modules.stalkFunctor X (i.base y)).map
            ((Scheme.Modules.pushforward i).map p)).hom
          (TopCat.Presheaf.germ ((Scheme.Modules.pushforward i).obj A).val.presheaf U
            (i.base y) hxU aU) =
          TopCat.Presheaf.germ ((Scheme.Modules.pushforward i).obj B).val.presheaf U
            (i.base y) hxU ((((Scheme.Modules.pushforward i).map p).val.app (.op U)).hom aU) :=
        TopCat.Presheaf.stalkFunctor_map_germ_apply U (i.base y) hxU
          ((Scheme.Modules.toPresheaf _).map ((Scheme.Modules.pushforward i).map p)) aU
      change ((Scheme.Modules.stalkFunctor X (i.base y)).map
          ((Scheme.Modules.pushforward i).map p)).hom _ = _
      rw [hsg]
      have hnat_p : (((Scheme.Modules.pushforward i).map p).val.app (.op U)).hom aU =
          ((Scheme.Modules.pushforward i).obj B).val.presheaf.map
            (homOfLE (inf_le_right : U ≤ V)).op b := by
        change (p.val.app (.op (i ⁻¹ᵁ U))).hom
            ((A.val.presheaf.map (homOfLE (hU_le_W.trans ι₁.le)).op).hom a₀) =
          (B.val.presheaf.map (homOfLE hU_le_V).op).hom b
        have hnat : (p.val.app (.op (i ⁻¹ᵁ U))).hom
              ((A.val.presheaf.map (homOfLE (hU_le_W.trans ι₁.le)).op).hom a₀) =
            (B.val.presheaf.map (homOfLE (hU_le_W.trans ι₁.le)).op).hom
              ((p.val.app (.op W₀)).hom a₀) :=
          PresheafOfModules.naturality_apply p.val (homOfLE (hU_le_W.trans ι₁.le)).op a₀
        rw [hnat]
        have hres1 : B.val.presheaf.map (homOfLE (hU_le_W.trans ι₁.le)).op =
            B.val.presheaf.map ι₁.op ≫ B.val.presheaf.map (homOfLE hU_le_W).op := by
          rw [← Functor.map_comp]; rfl
        have hres2 : B.val.presheaf.map (homOfLE hU_le_V).op =
            B.val.presheaf.map ι₂.op ≫ B.val.presheaf.map (homOfLE hU_le_W).op := by
          rw [← Functor.map_comp]; rfl
        change (B.val.presheaf.map (homOfLE (hU_le_W.trans ι₁.le)).op).hom
            ((p.val.app (.op W₀)).hom a₀) =
          (B.val.presheaf.map (homOfLE hU_le_V).op).hom b
        rw [hres1, hres2]
        change (B.val.presheaf.map (homOfLE hU_le_W).op).hom
            ((B.val.presheaf.map ι₁.op).hom ((p.val.app (.op W₀)).hom a₀)) =
          (B.val.presheaf.map (homOfLE hU_le_W).op).hom ((B.val.presheaf.map ι₂.op).hom b)
        exact congrArg (fun z => (B.val.presheaf.map (homOfLE hU_le_W).op).hom z) hW_eq
      change TopCat.Presheaf.germ ((Scheme.Modules.pushforward i).obj B).val.presheaf U
          (i.base y) hxU (((((Scheme.Modules.pushforward i).map p).val.app (.op U))).hom aU) = _
      rw [hnat_p]
      exact TopCat.Presheaf.germ_res_apply
        ((Scheme.Modules.pushforward i).obj B).val.presheaf (homOfLE inf_le_right) (i.base y)
        hxU b
    · intro z
      let U : X.Opens := ⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
      have hxU : x ∈ U := hx
      obtain ⟨V, hxV, b, rfl⟩ := TopCat.Presheaf.exists_germ_eq
        ((Scheme.Modules.pushforward i).obj B).val.presheaf z
      let UV := U ⊓ V
      have hpre_bot : i ⁻¹ᵁ UV = ⊥ := by
        ext q; simp [UV, U]
      have hz0 : TopCat.Presheaf.germ ((Scheme.Modules.pushforward i).obj B).val.presheaf
          V x hxV b = 0 := by
        have hres : ((Scheme.Modules.pushforward i).obj B).val.presheaf.map
            (homOfLE inf_le_right).op b = 0 :=
          @Subsingleton.elim _ (hpre_bot ▸ subsingleton_sections_bot B) _ _
        rw [← TopCat.Presheaf.germ_res_apply
          ((Scheme.Modules.pushforward i).obj B).val.presheaf (homOfLE inf_le_right) x
          ⟨hxU, hxV⟩ b, hres, map_zero]
      exact ⟨0, by rw [map_zero, hz0]; rfl⟩
  let Q := cokernel ((Scheme.Modules.pushforward i).map p)
  have hQ_sub : ∀ U : X.Opens, Subsingleton Γ(Q, U) := by
    intro U
    refine ⟨fun s₁ s₂ => ?_⟩
    let Qsh : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨Q.val.presheaf, Q.isSheaf⟩
    have hloc : ∀ x : U, ∃ (W : X.Opens) (_ : x.1 ∈ W) (iW : W ⟶ U),
        Q.val.presheaf.map iW.op s₁ = Q.val.presheaf.map iW.op s₂ := by
      intro x
      have hsub : Subsingleton (ToType (TopCat.Presheaf.stalk Q.val.presheaf x.1)) := by
        show Subsingleton (ToType ((Scheme.Modules.stalkFunctor X x.1).obj Q))
        rw [← ModuleCat.isZero_iff_subsingleton]
        exact (Scheme.Modules.notMem_supp_iff_isZero_stalk Q x.1).mp (hsupp_zero x.1)
      have hgeq : TopCat.Presheaf.germ Q.val.presheaf U x.1 x.2 s₁ =
          TopCat.Presheaf.germ Q.val.presheaf U x.1 x.2 s₂ := @Subsingleton.elim _ hsub _ _
      obtain ⟨W, hxW, iW, ι₂, heq⟩ := TopCat.Presheaf.germ_eq Q.val.presheaf x.1 x.2 x.2 s₁ s₂ hgeq
      rw [Subsingleton.elim ι₂ iW] at heq
      exact ⟨W, hxW, iW, heq⟩
    choose W hxW iW hWeq using hloc
    exact TopCat.Sheaf.eq_of_locally_eq' Qsh W U iW
      (fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩) s₁ s₂ (fun x => hWeq x)
  have hpi : cokernel.π ((Scheme.Modules.pushforward i).map p) = 0 := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
      ModuleCat.hom_ext (LinearMap.ext fun s => ?_))
    exact @Subsingleton.elim _ (hQ_sub U.unop) _ _
  exact Abelian.epi_of_cokernel_π_eq_zero _ hpi

/-- Pushforward along a continuous map preserves flasqueness of sheaves of modules. -/
theorem pushforward_isFlasque_of_injective {Z X : Scheme.{u}} (i : Z ⟶ X)
    (I : Z.Modules) [hI : Injective I] :
    TopCat.Presheaf.IsFlasque (X := TopCat.of X)
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj
        ((Scheme.Modules.pushforward i).obj I)).obj where
  epi {V W} f := by
    have hle : W.unop ≤ V.unop := leOfHom f.unop
    have hpre : i ⁻¹ᵁ W.unop ≤ i ⁻¹ᵁ V.unop := i.preimage_mono hle
    have hInj : @Injective (SheafOfModules.{u} Z.ringCatSheaf) _ I :=
      ⟨fun {Y W'} a g hg =>
        @Injective.factors Z.Modules _ I hI Y W' a g
          (@Mono.mk Z.Modules _ Y W' g
            (fun {T} u v huv =>
              @Mono.right_cancellation (SheafOfModules.{u} Z.ringCatSheaf) _ _ _ _ hg T u v huv))⟩
    rw [Subsingleton.elim f (homOfLE hle).op]
    exact ConcreteCategory.epi_of_surjective _
      (@Stacks.Cohomology.InjectiveRestriction.injective_restriction_surjective
        Z _ Z.ringCatSheaf I hInj _ _ hpre)

/-- Vanishing of `H¹` is preserved under direct image along a closed immersion: if
`H¹(Z, G) = 0` then `H¹(X, i_* G) = 0`. -/
theorem isZero_H1_pushforward_of_isClosedImmersion {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (G : Z.Modules)
    (hG : IsZero (((SheafOfModules.evaluation Z.ringCatSheaf (op ⊤)).rightDerived 1).obj G)) :
    IsZero (((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).rightDerived 1).obj
      ((Scheme.Modules.pushforward i).obj G)) := by
  obtain ⟨pres⟩ := EnoughInjectives.presentation G
  let I : Z.Modules := pres.J
  let Q : Z.Modules := cokernel pres.f
  let S : ShortComplex Z.Modules :=
    ShortComplex.mk pres.f (cokernel.π pres.f) (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel pres.f
      mono_f := pres.mono
      epi_g := inferInstance }
  have hsurj : Function.Surjective
      ((SheafOfModules.evaluation Z.ringCatSheaf (op ⊤)).map S.g).hom :=
    surjective_evaluation_map_g Z ⊤ hS hG
  let F := Scheme.Modules.pushforward i
  let f_sh : (F.obj G : SheafOfModules.{u} X.ringCatSheaf) ⟶ F.obj I := F.map S.f
  let g_sh : (F.obj I : SheafOfModules.{u} X.ringCatSheaf) ⟶ F.obj Q := F.map S.g
  have hepi' : Epi g_sh := epi_pushforward_of_isClosedImmersion i S.g
  have hcomp_sh : f_sh ≫ g_sh = 0 := by
    dsimp only [f_sh, g_sh]
    rw [← F.map_comp, S.zero, F.map_zero]
  let S_sh : ShortComplex (SheafOfModules.{u} X.ringCatSheaf) :=
    ShortComplex.mk f_sh g_sh hcomp_sh
  have hfork_X := KernelFork.mapIsLimit _ hS.exact.fIsKernel F
  have hfork_sh : IsLimit (KernelFork.ofι S_sh.f S_sh.zero) :=
    KernelFork.IsLimit.ofι _ _
      (fun {W} u hu => hfork_X.lift (KernelFork.ofι u hu))
      (fun {W} u hu => hfork_X.fac _ .zero)
      (fun {W} u hu m hm => hfork_X.uniq (KernelFork.ofι (C := X.Modules) u hu) m fun j => by
        cases j with
        | zero => exact hm
        | one =>
          let W' : X.Modules := W
          let m' : W' ⟶ F.obj S.X₁ := m
          have h1 : ((KernelFork.ofι S.f S.zero).map F).π.app .one =
              (0 : F.obj S.X₁ ⟶ F.obj S.X₃) := by
            change F.map ((KernelFork.ofι S.f S.zero).π.app .one) = 0
            rw [KernelFork.app_one, F.map_zero]
          have h2 := KernelFork.app_one (KernelFork.ofι (C := X.Modules) u hu)
          exact (congrArg (fun φ : F.obj S.X₁ ⟶ F.obj S.X₃ => m' ≫ φ) h1).trans
            (Limits.comp_zero.trans h2.symm))
  have hS_sh : S_sh.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel S_sh hfork_sh
      mono_f := @Mono.mk (SheafOfModules.{u} X.ringCatSheaf) SheafOfModules.instCategory
        _ _ S_sh.f fun {W} u v huv => hfork_sh.hom_ext fun j => by
          cases j with
          | zero => exact huv
          | one =>
            dsimp only [KernelFork.ofι, Fork.ofι_π_app]
            rw [S_sh.zero, comp_zero, comp_zero]
      epi_g := @Epi.mk (SheafOfModules.{u} X.ringCatSheaf) SheafOfModules.instCategory
        _ _ S_sh.g (fun {W} u v huv => @Epi.left_cancellation X.Modules _ _ _ _ hepi' W u v huv) }
  have hsurj_X : Function.Surjective
      ((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).map S_sh.g).hom := by
    intro q
    let qZ : Γ(Q, ⊤) := (Q.val.presheaf.map (eqToHom i.preimage_top.symm).op).hom q
    obtain ⟨jZ, hjZ⟩ := hsurj qZ
    refine ⟨(I.val.presheaf.map (eqToHom i.preimage_top).op).hom jZ, ?_⟩
    have hnat := congrArg (fun φ => φ.hom jZ)
      (S.g.val.naturality (eqToHom i.preimage_top).op)
    have h_goal : (S.g.val.app (.op (i ⁻¹ᵁ ⊤))).hom
          ((I.val.presheaf.map (eqToHom i.preimage_top).op).hom jZ) =
        (Q.val.presheaf.map (eqToHom i.preimage_top).op).hom
          ((S.g.val.app (.op ⊤)).hom jZ) := hnat
    have hidQ : (Q.val.presheaf.map (eqToHom i.preimage_top.symm).op ≫
        Q.val.presheaf.map (eqToHom i.preimage_top).op) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
    change (S.g.val.app (.op (i ⁻¹ᵁ ⊤))).hom
      ((I.val.presheaf.map (eqToHom i.preimage_top).op).hom jZ) = q
    rw [h_goal, show (S.g.val.app (.op ⊤)).hom jZ = qZ from hjZ]
    exact congrArg (fun φ : Q.val.presheaf.obj (.op (i ⁻¹ᵁ ⊤)) ⟶
        Q.val.presheaf.obj (.op (i ⁻¹ᵁ ⊤)) => φ.hom q) hidQ
  have hepi_eval : Epi ((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).map S_sh.g) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj_X
  let Δ := sectionsDeltaFunctor X ⊤
  let φIso := Functor.rightDerivedZeroIsoSelf (SheafOfModules.evaluation X.ringCatSheaf (op ⊤))
  have hepi0 : Epi ((Δ.functor 0).map S_sh.g) := by
    rw [sectionsDeltaFunctor_functor]
    have hnat : ((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).rightDerived 0).map S_sh.g ≫
          (φIso.app S_sh.X₃).hom =
        (φIso.app S_sh.X₂).hom ≫ (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).map S_sh.g :=
      φIso.hom.naturality S_sh.g
    have hepi_comp : Epi (((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).rightDerived 0).map
        S_sh.g ≫ (φIso.app S_sh.X₃).hom) := by
      rw [hnat]
      exact epi_comp' inferInstance hepi_eval
    have h_iso := IsIso.hom_inv_id (φIso.app S_sh.X₃).hom
    rw [← Category.comp_id (((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).rightDerived 0).map S_sh.g),
      ← h_iso, ← Category.assoc]
    exact epi_comp' hepi_comp inferInstance
  have hδ0 : Δ.δ hS_sh 0 = 0 := (Δ.exact_δ₁ hS_sh 0).epi_f_iff.1 hepi0
  have hfl : TopCat.Presheaf.IsFlasque (X := TopCat.of X)
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj (F.obj I)).obj :=
    @pushforward_isFlasque_of_injective _ _ i I pres.injective
  let Eplus := (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).mapHomotopyCategoryPlus ⋙
    DerivedCategory.Plus.Qh
  have : Eplus.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso (SheafOfModules.{u} X.ringCatSheaf)) :=
    (HomotopyCategory.Plus.localizerMorphism_derives Eplus).hasPointwiseRightDerivedFunctor
  have : Eplus.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso (SheafOfModules.{u} X.ringCatSheaf)) :=
    Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor Eplus _
  have hacyc : (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).rightAcyclic (F.obj I) :=
    rightAcyclic_evaluation_of_isFlasque X.ringCatSheaf (F.obj I) ⊤ hfl
  have hzI : IsZero ((Δ.functor 1).obj S_sh.X₂) := by
    rw [sectionsDeltaFunctor_functor]
    exact (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat
      (F := SheafOfModules.evaluation X.ringCatSheaf (op ⊤)) (F.obj I)).mp hacyc 1 zero_lt_one
  have hmono1 : Mono ((Δ.functor 1).map S_sh.f) :=
    (Δ.exact_δ₂ hS_sh 0).mono_g hδ0
  have hf0 : (Δ.functor 1).map S_sh.f = 0 := hzI.eq_of_tgt _ _
  have hz1 : IsZero ((Δ.functor 1).obj S_sh.X₁) := (IsZero.iff_id_eq_zero _).mpr <|
    hmono1.right_cancellation (𝟙 _) 0 (by rw [Category.id_comp, zero_comp, hf0])
  rw [sectionsDeltaFunctor_functor] at hz1
  exact hz1

/-- Variant of `isZero_H1_pushforward_of_isClosedImmersion` stated in terms of `Hgroup`. -/
theorem isZero_Hgroup_pushforward_of_isClosedImmersion {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (G : Z.Modules)
    (hG : IsZero (Hgroup Z.ringCatSheaf ⊤ 1 G)) :
    IsZero (((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).rightDerived 1).obj
      ((Scheme.Modules.pushforward i).obj G)) :=
  isZero_H1_pushforward_of_isClosedImmersion i G
    ((Stacks.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
      Z.ringCatSheaf ⊤ 1 G).mpr hG)

end ClosedPushforwardCohomology

end SimplyBranched.Deformation
