/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgPowerSeriesBase

/-!
# Biproduct Hom base-change, inverse-limit presentation lifting, and dual pullback functoriality

This module extends `baseTwistHomEquiv` to finite direct sums and implements inverse-limit lifting
of compatible morphism sequences from `TruncPoly k n` to `PowerSeries k`:

* `baseBiprodHomEquiv`, `iota_baseBiprodHomEquiv_tmul`, and `baseBiprodHomEquiv_naturality`.
* `finiteDimensional_biprodTwistHom`: finite-dimensionality over `k` of `Hom_D(F₂, G)` when `G` is
  finite locally free.
* `liftCompatBiprodHom`, `eq_of_forall_pullback_powerSeriesToTruncImm_eq`,
  `liftCompatPresentationHom`, and `eq_of_forall_pullback_presentation_eq`.
* `pullbackComp_inv_app_pullbackUnit` and `pullbackDualHom_comp`: functoriality of `pullbackDualHom`
  with respect to scheme composition `f ≫ g`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

section BiprodHomAndPresentationLifting

variable {k : Type u} [Field k] (D : SmoothCurve k)

/-- Canonical `A`-linear isomorphism `(A ⊗[k] (Fin r → M)) ≃ₗ[A] (Fin r → A ⊗[k] M)`. -/
def tensorPiEquiv (k A : Type u) [Field k] [CommRing A] [Algebra k A] (r : ℕ) (M : Type u)
    [AddCommGroup M] [Module k M] :
    (A ⊗[k] (Fin r → M)) ≃ₗ[A] (Fin r → A ⊗[k] M) where
  toFun x i := (LinearMap.proj (R := k) i).baseChange A x
  invFun g := ∑ i : Fin r, (LinearMap.single (R := k) (φ := fun _ : Fin r => M) i).baseChange A (g i)
  left_inv x := by
    induction x using TensorProduct.inductionOn with
    | tmul a fs =>
      simp_rw [LinearMap.baseChange_tmul, LinearMap.proj_apply, LinearMap.single_apply,
        ← TensorProduct.tmul_sum, Finset.univ_sum_single]
    | add x y hx hy =>
      dsimp only at hx hy ⊢
      simp_rw [map_add]
      rw [Finset.sum_add_distrib, hx, hy]
  right_inv g := by
    ext j
    change (LinearMap.proj (R := k) j).baseChange A
        (∑ i : Fin r, (LinearMap.single (R := k) (φ := fun _ : Fin r => M) i).baseChange A (g i)) =
      g j
    rw [map_sum]
    refine (Finset.sum_eq_single j (fun i _ hij => ?_)
      (fun h => False.elim (h (Finset.mem_univ j)))).trans ?_
    · induction g i using TensorProduct.inductionOn with
      | tmul a f =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.proj_apply,
          LinearMap.single_apply, Pi.single_eq_of_ne hij.symm, TensorProduct.tmul_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    · induction g j using TensorProduct.inductionOn with
      | tmul a f =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.proj_apply,
          LinearMap.single_apply, Pi.single_eq_same]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_add' x y := funext fun i => ((LinearMap.proj (R := k) i).baseChange A).map_add x y
  map_smul' a x := funext fun i => ((LinearMap.proj (R := k) i).baseChange A).map_smul a x

@[simp]
theorem tensorPiEquiv_tmul (k A : Type u) [Field k] [CommRing A] [Algebra k A] (r : ℕ) (M : Type u)
    [AddCommGroup M] [Module k M] (a : A) (fs : Fin r → M) (i : Fin r) :
    tensorPiEquiv k A r M (a ⊗ₜ[k] fs) i = a ⊗ₜ[k] fs i :=
  rfl

/-- `R`-linear equivalence `(biproductMod r L ⟶ G) ≃ₗ[R] (Fin r → (L ⟶ G))`. -/
def biprodHomDomEquiv {X : Scheme.{u}} {R : Type u} [CommRing R] (h : X ⟶ Spec (.of R))
    (r : ℕ) (L G : X.Modules) :
    let _ := baseHomModule h (biproductMod r L) G
    let _ := baseHomModule h L G
    (biproductMod r L ⟶ G) ≃ₗ[R] (Fin r → (L ⟶ G)) :=
  let _ := baseHomModule h (biproductMod r L) G
  let _ := baseHomModule h L G
  { toFun := fun f i => biproduct.ι (fun _ => L) i ≫ f
    invFun := fun fs => biproduct.desc fs
    left_inv := fun f => biproduct.hom_ext' _ _ fun i => by simp
    right_inv := fun fs => funext fun i => by simp
    map_add' := fun f g => funext fun i =>
      Preadditive.comp_add _ _ _ (biproduct.ι _ i) f g
    map_smul' := fun c f => funext fun i => by
      change biproduct.ι (fun _ => L) i ≫ (f ≫ scalarEndModule G _) =
        (biproduct.ι (fun _ => L) i ≫ f) ≫ scalarEndModule G _
      exact (Category.assoc _ _ _).symm }

/-- `R`-linear equivalence `(Fin r → (L ⟶ G)) ≃ₗ[R] (biproductMod r L ⟶ G)`. -/
def biprodHomCodEquiv {X : Scheme.{u}} {R : Type u} [CommRing R] (h : X ⟶ Spec (.of R))
    (r : ℕ) (L G : X.Modules) :
    let _ := baseHomModule h (biproductMod r L) G
    let _ := baseHomModule h L G
    (Fin r → (L ⟶ G)) ≃ₗ[R] (biproductMod r L ⟶ G) :=
  let _ := baseHomModule h (biproductMod r L) G
  let _ := baseHomModule h L G
  { toFun := fun gs => biproduct.desc gs
    invFun := fun g i => biproduct.ι (fun _ => L) i ≫ g
    left_inv := fun gs => funext fun i => by simp
    right_inv := fun g => biproduct.hom_ext' _ _ fun i => by simp
    map_add' := fun _ _ => biproduct.hom_ext' _ _ fun i => by simp
    map_smul' := fun a gs => biproduct.hom_ext' _ _ fun i => by
      change biproduct.ι _ i ≫ biproduct.desc (a • gs) =
        biproduct.ι _ i ≫ (biproduct.desc gs ≫ scalarEndModule _ _)
      rw [biproduct.ι_desc, ← Category.assoc, biproduct.ι_desc]
      rfl }

/-- Extension of `baseTwistHomEquiv` to finite direct sums `biproductMod r (twistBase D hproj (-m))`. -/
def baseBiprodHomEquiv (hproj : Stacks.HProjective.IsHProjective D.str) (r : ℕ) (m : ℤ)
    (G : D.toScheme.Modules) [G.IsQuasicoherent]
    (A : Type u) [CommRing A] [Algebra k A] :
    let _ := baseHomModule D.str (biproductMod r (twistBase D hproj (-m))) G
    let _ := baseHomModule (constCurve D A).str (biproductMod r (twistAt D hproj A (-m)))
      ((Scheme.Modules.pullback (constCurveToCurve D A)).obj G)
    (A ⊗[k] (biproductMod r (twistBase D hproj (-m)) ⟶ G)) ≃ₗ[A]
      (biproductMod r (twistAt D hproj A (-m)) ⟶
        (Scheme.Modules.pullback (constCurveToCurve D A)).obj G) :=
  let _ := baseHomModule D.str (biproductMod r (twistBase D hproj (-m))) G
  let _ := baseHomModule D.str (twistBase D hproj (-m)) G
  let _ := baseHomModule (constCurve D A).str (biproductMod r (twistAt D hproj A (-m)))
    ((Scheme.Modules.pullback (constCurveToCurve D A)).obj G)
  let _ := baseHomModule (constCurve D A).str (twistAt D hproj A (-m))
    ((Scheme.Modules.pullback (constCurveToCurve D A)).obj G)
  ((biprodHomDomEquiv D.str r (twistBase D hproj (-m)) G).baseChange k A _ _).trans
    ((tensorPiEquiv k A r _).trans
      ((LinearEquiv.piCongrRight fun _ => baseTwistHomEquiv D hproj m G A).trans
        (biprodHomCodEquiv (constCurve D A).str r (twistAt D hproj A (-m))
          ((Scheme.Modules.pullback (constCurveToCurve D A)).obj G))))

/-- Compatibility of `baseBiprodHomEquiv` with `biproduct.ι` on pure tensors, reducing directly
to `baseTwistHomEquiv`. -/
theorem iota_baseBiprodHomEquiv_tmul_eq_baseTwist (hproj : Stacks.HProjective.IsHProjective D.str)
    (r : ℕ) (m : ℤ) (G : D.toScheme.Modules) [G.IsQuasicoherent]
    (A : Type u) [CommRing A] [Algebra k A] (a : A)
    (f : biproductMod r (twistBase D hproj (-m)) ⟶ G) (i : Fin r) :
    let _ := baseHomModule D.str (biproductMod r (twistBase D hproj (-m))) G
    let _ := baseHomModule D.str (twistBase D hproj (-m)) G
    biproduct.ι (fun _ => twistAt D hproj A (-m)) i ≫
        baseBiprodHomEquiv D hproj r m G A (a ⊗ₜ[k] f) =
      baseTwistHomEquiv D hproj m G A
        (a ⊗ₜ[k] (biproduct.ι (fun _ => twistBase D hproj (-m)) i ≫ f)) := by
  let _ := baseHomModule D.str (biproductMod r (twistBase D hproj (-m))) G
  let _ := baseHomModule D.str (twistBase D hproj (-m)) G
  let _ := baseHomModule (constCurve D A).str (biproductMod r (twistAt D hproj A (-m)))
    ((Scheme.Modules.pullback (constCurveToCurve D A)).obj G)
  let _ := baseHomModule (constCurve D A).str (twistAt D hproj A (-m))
    ((Scheme.Modules.pullback (constCurveToCurve D A)).obj G)
  dsimp only [baseBiprodHomEquiv, LinearEquiv.trans_apply]
  rw [LinearEquiv.baseChange_tmul]
  dsimp only [biprodHomCodEquiv, biprodHomDomEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [biproduct.ι_desc, LinearEquiv.piCongrRight_apply, tensorPiEquiv_tmul]

/-- Compatibility of `baseBiprodHomEquiv` with `biproduct.ι` on pure tensors. -/
theorem iota_baseBiprodHomEquiv_tmul (hproj : Stacks.HProjective.IsHProjective D.str) (r : ℕ)
    (m : ℤ) (G : D.toScheme.Modules) [G.IsQuasicoherent]
    (A : Type u) [CommRing A] [Algebra k A] (a : A)
    (f : biproductMod r (twistBase D hproj (-m)) ⟶ G) (i : Fin r) :
    let _ := baseHomModule D.str (biproductMod r (twistBase D hproj (-m))) G
    let _ := baseHomModule (constCurve D A).str (biproductMod r (twistAt D hproj A (-m)))
      ((Scheme.Modules.pullback (constCurveToCurve D A)).obj G)
    let _ : Module A ((Scheme.Modules.pullback (constCurveToCurve D A)).obj
        (twistBase D hproj (-m)) ⟶
        (Scheme.Modules.pullback (constCurveToCurve D A)).obj G) :=
      baseHomModule (constCurve D A).str _ _
    biproduct.ι (fun _ => twistAt D hproj A (-m)) i ≫
        baseBiprodHomEquiv D hproj r m G A (a ⊗ₜ[k] f) =
      a • ((Scheme.Modules.pullback (constCurveToCurve D A)).map
        (biproduct.ι (fun _ => twistBase D hproj (-m)) i ≫ f)) := by
  intro _ _ _
  let _ := baseHomModule D.str (twistBase D hproj (-m)) G
  let fi : twistBase D hproj (-m) ⟶ G :=
    biproduct.ι (fun _ => twistBase D hproj (-m)) i ≫ f
  exact (iota_baseBiprodHomEquiv_tmul_eq_baseTwist D hproj r m G A a f i).trans
    (baseTwistHomEquiv_tmul D hproj m G A a fi)

set_option backward.isDefEq.respectTransparency false in
/-- Pure-tensor case of `baseBiprodHomEquiv_naturality`. -/
theorem baseBiprodHomEquiv_naturality_tmul (hproj : Stacks.HProjective.IsHProjective D.str)
    (r : ℕ) (m : ℤ) (G : D.toScheme.Modules) [G.IsQuasicoherent]
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] (φ : A' →ₐ[k] A)
    (a' : A') (f : biproductMod r (twistBase D hproj (-m)) ⟶ G) :
    let _ : Module k (biproductMod r (twistBase D hproj (-m)) ⟶ G) :=
      baseHomModule D.str (biproductMod r (twistBase D hproj (-m))) G
    let q := CompatibleFormalSystem.constCurveProj D φ
    (twistAtBiprodPullbackIso D hproj φ r (-m)).inv ≫
        (Scheme.Modules.pullback q).map (baseBiprodHomEquiv D hproj r m G A' (a' ⊗ₜ[k] f)) ≫
        ((Scheme.Modules.pullbackComp q (constCurveToCurve D A')).app G ≪≫
          (Scheme.Modules.pullbackCongr (constCurveProj_comp_toCurve D φ)).app G).hom =
      baseBiprodHomEquiv D hproj r m G A
        (LinearMap.rTensor _ φ.toLinearMap (a' ⊗ₜ[k] f)) := by
  let _ : Module k (biproductMod r (twistBase D hproj (-m)) ⟶ G) :=
    baseHomModule D.str (biproductMod r (twistBase D hproj (-m))) G
  let _ : Module k (twistBase D hproj (-m) ⟶ G) :=
    baseHomModule D.str (twistBase D hproj (-m)) G
  let q := CompatibleFormalSystem.constCurveProj D φ
  have _ : (Scheme.Modules.pullback q).Additive := pullback_additive q
  apply biproduct.hom_ext'
  intro i
  let fi : twistBase D hproj (-m) ⟶ G :=
    biproduct.ι (fun _ => twistBase D hproj (-m)) i ≫ f
  have h1 : biproduct.ι (fun _ => twistAt D hproj A' (-m)) i ≫
      baseBiprodHomEquiv D hproj r m G A' (a' ⊗ₜ[k] f) =
      baseTwistHomEquiv D hproj m G A' (a' ⊗ₜ[k] fi) :=
    iota_baseBiprodHomEquiv_tmul_eq_baseTwist D hproj r m G A' a' f i
  have h2 : biproduct.ι (fun _ => twistAt D hproj A (-m)) i ≫
      (twistAtBiprodPullbackIso D hproj φ r (-m)).inv =
      (twistAtPullbackIso D hproj φ (-m)).inv ≫
        (Scheme.Modules.pullback q).map (biproduct.ι (fun _ => twistAt D hproj A' (-m)) i) := by
    dsimp only [twistAtBiprodPullbackIso, pullbackBiprodIso]
    rw [Iso.trans_inv, biproduct.mapIso_inv, Functor.mapBiproduct_inv, biproduct.ι_map_assoc,
      biproduct.ι_desc]
  have hR : biproduct.ι (fun _ => twistAt D hproj A (-m)) i ≫
      baseBiprodHomEquiv D hproj r m G A (φ a' ⊗ₜ[k] f) =
      baseTwistHomEquiv D hproj m G A (φ a' ⊗ₜ[k] fi) :=
    iota_baseBiprodHomEquiv_tmul_eq_baseTwist D hproj r m G A (φ a') f i
  dsimp only [q]
  rw [← Category.assoc, ← Category.assoc, h2, Category.assoc, Category.assoc,
    ← Functor.map_comp_assoc, h1, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hR]
  have hnat := baseTwistHomEquiv_naturality_tmul D hproj m G φ a' fi
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply] at hnat
  exact hnat

/-- Pullback map on morphisms `biproductMod r (twistAt A' (-m)) ⟶ p_{A'}^* G` along
`constCurveProj D φ`. -/
def biprodPullbackMap (hproj : Stacks.HProjective.IsHProjective D.str) (r : ℕ) (m : ℤ)
    (G : D.toScheme.Modules) {A' A : Type u} [CommRing A'] [CommRing A]
    [Algebra k A'] [Algebra k A] (φ : A' →ₐ[k] A)
    (fA' : biproductMod r (twistAt D hproj A' (-m)) ⟶
      (Scheme.Modules.pullback (constCurveToCurve D A')).obj G) :
    biproductMod r (twistAt D hproj A (-m)) ⟶
      (Scheme.Modules.pullback (constCurveToCurve D A)).obj G :=
  (twistAtBiprodPullbackIso D hproj φ r (-m)).inv ≫
    (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D φ)).map fA' ≫
    ((Scheme.Modules.pullbackComp (CompatibleFormalSystem.constCurveProj D φ)
        (constCurveToCurve D A')).app G ≪≫
      (Scheme.Modules.pullbackCongr (constCurveProj_comp_toCurve D φ)).app G).hom

/-- Pullback map on presentation morphisms
`biproductMod r₂ (twistAt A' (-m₂)) ⟶ biproductMod r₁ (twistAt A' (-m₁))` along
`constCurveProj D φ`. -/
def presentationPullbackMap (hproj : Stacks.HProjective.IsHProjective D.str)
    (r₂ : ℕ) (m₂ : ℤ) (r₁ : ℕ) (m₁ : ℤ)
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
    (φ : A' →ₐ[k] A)
    (dA' : biproductMod r₂ (twistAt D hproj A' (-m₂)) ⟶
      biproductMod r₁ (twistAt D hproj A' (-m₁))) :
    biproductMod r₂ (twistAt D hproj A (-m₂)) ⟶
      biproductMod r₁ (twistAt D hproj A (-m₁)) :=
  (twistAtBiprodPullbackIso D hproj φ r₂ (-m₂)).inv ≫
    (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D φ)).map dA' ≫
    (twistAtBiprodPullbackIso D hproj φ r₁ (-m₁)).hom

/-- Specialized `pullbackBiprodIso` for `constCurveToCurve D A` and `twistBase D hproj (-m)`. -/
def pullbackBiprodTwistIso (hproj : Stacks.HProjective.IsHProjective D.str)
    (r : ℕ) (m : ℤ) (A : Type u) [CommRing A] [Algebra k A] :
    (Scheme.Modules.pullback (constCurveToCurve D A)).obj
        (biproductMod r (twistBase D hproj (-m))) ≅
      biproductMod r (twistAt D hproj A (-m)) :=
  pullbackBiprodIso (constCurveToCurve D A) r (twistBase D hproj (-m))

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `baseBiprodHomEquiv` along `φ : A' →ₐ[k] A` via `constCurveProj D φ`. -/
theorem baseBiprodHomEquiv_naturality (hproj : Stacks.HProjective.IsHProjective D.str)
    (r : ℕ) (m : ℤ) (G : D.toScheme.Modules) [G.IsQuasicoherent]
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] (φ : A' →ₐ[k] A) :
    let _ : Module k (biproductMod r (twistBase D hproj (-m)) ⟶ G) :=
      baseHomModule D.str (biproductMod r (twistBase D hproj (-m))) G
    let _ : Module A' (biproductMod r (twistAt D hproj A' (-m)) ⟶
        (Scheme.Modules.pullback (constCurveToCurve D A')).obj G) :=
      baseHomModule (constCurve D A').str (biproductMod r (twistAt D hproj A' (-m)))
        ((Scheme.Modules.pullback (constCurveToCurve D A')).obj G)
    let _ : Module A (biproductMod r (twistAt D hproj A (-m)) ⟶
        (Scheme.Modules.pullback (constCurveToCurve D A)).obj G) :=
      baseHomModule (constCurve D A).str (biproductMod r (twistAt D hproj A (-m)))
        ((Scheme.Modules.pullback (constCurveToCurve D A)).obj G)
    ∀ (v : A' ⊗[k] (biproductMod r (twistBase D hproj (-m)) ⟶ G)),
      biprodPullbackMap D hproj r m G φ (baseBiprodHomEquiv D hproj r m G A' v) =
        baseBiprodHomEquiv D hproj r m G A (LinearMap.rTensor _ φ.toLinearMap v) := by
  intro _ _ _ v
  dsimp only [biprodPullbackMap]
  let q := CompatibleFormalSystem.constCurveProj D φ
  have _ : (Scheme.Modules.pullback q).Additive := pullback_additive q
  induction v using TensorProduct.inductionOn with
  | tmul a' f => exact baseBiprodHomEquiv_naturality_tmul D hproj r m G φ a' f
  | add x y hx hy =>
    rw [map_add, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add,
      map_add, map_add, hx, hy]

/-- Finite-dimensionality over `k` of `Hom_D(biproductMod r (twistBase (-m)), G)` when `G` is
finite locally free. -/
theorem finiteDimensional_biprodTwistHom (hproj : Stacks.HProjective.IsHProjective D.str)
    (r : ℕ) (m : ℤ) (G : D.toScheme.Modules)
    (hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G) :
    let _ := baseHomModule D.str (biproductMod r (twistBase D hproj (-m))) G
    FiniteDimensional k (biproductMod r (twistBase D hproj (-m)) ⟶ G) := by
  let _ := baseHomModule D.str (biproductMod r (twistBase D hproj (-m))) G
  let _ := baseHomModule D.str (twistBase D hproj (-m)) G
  have h1 : (biproductMod r (twistBase D hproj (-m)) ⟶ G) ≃ₗ[k]
      (Fin r → (twistBase D hproj (-m) ⟶ G)) :=
    { toFun := fun f i => biproduct.ι (fun _ => twistBase D hproj (-m)) i ≫ f
      invFun := biproduct.desc
      left_inv := fun f => biproduct.hom_ext' _ _ fun i => by simp
      right_inv := fun fs => funext fun i => by simp
      map_add' := fun f g => funext fun i =>
        Preadditive.comp_add _ _ _ (biproduct.ι _ i) f g
      map_smul' := fun _ _ => funext fun _ => (Category.assoc _ _ _).symm }
  let L_D := twistBase D hproj m
  let tensD := tensorRightFunctor L_D
  let G' := tensD.obj G
  let _ := baseGlobalModule D.str G'
  have _ : IsLocallyNoetherian D.toScheme := LocallyOfFiniteType.isLocallyNoetherian D.str
  have _ : Stacks.Ample.IsInvertibleModule D.toScheme L_D := isInvertibleModule_twistBase D hproj m
  have _ : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G' :=
    isFiniteLocallyFree_schemeTensor_rank_one G L_D hG
      (isFiniteLocallyFreeOfRank_twistBase D hproj m)
  have _ : G'.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree D.toScheme G'
  have _ : FiniteDimensional k Γ(G', ⊤) := coherent_finiteDim_globalSections D hproj G'
  have _ : tensD.IsEquivalence :=
    Stacks.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule
      D.toScheme L_D
  let eUnitD : schemeUnit D.toScheme ≅
      tensD.obj (twistBase D hproj (-m)) :=
    (twistBaseZeroIso D hproj).symm ≪≫
      eqToIso (congrArg (twistBase D hproj) (neg_add_cancel m).symm) ≪≫
      (twistBaseTensorIso D hproj (-m) m).symm
  let θD : (twistBase D hproj (-m) ⟶ G) ≃ₗ[k] Γ(G', ⊤) :=
    { toFun := fun f => sectionsEquivTop G' (eUnitD.hom ≫ tensD.map f)
      invFun := fun s => tensD.preimage (eUnitD.inv ≫ (sectionsEquivTop G').symm s)
      left_inv := fun f => by
        apply tensD.map_injective
        rw [tensD.map_preimage, (sectionsEquivTop G').symm_apply_apply,
          ← Category.assoc, eUnitD.inv_hom_id, Category.id_comp]
      right_inv := fun s => by
        dsimp only
        rw [tensD.map_preimage, ← Category.assoc, eUnitD.hom_inv_id, Category.id_comp,
          (sectionsEquivTop G').apply_symm_apply]
      map_add' := fun _ _ => by rw [tensD.map_add, Preadditive.comp_add, map_add]
      map_smul' := fun r f => by
        change sectionsEquivTop G' (eUnitD.hom ≫ tensD.map (f ≫ scalarEndModule G _)) =
          r • sectionsEquivTop G' (eUnitD.hom ≫ tensD.map f)
        rw [tensD.map_comp, tensorRight_scalarEndModule, ← Category.assoc]
        exact (sectionsEquivTopLinear D.str G').map_smul r _ }
  exact (h1.trans (LinearEquiv.piCongrRight fun _ => θD)).symm.finiteDimensional

/-- Lifting a compatible sequence `biproductMod r (twistAt (TruncPoly k n) (-m)) ⟶ p_n^* G`
to `PowerSeries k`. -/
def liftCompatBiprodHom (hproj : Stacks.HProjective.IsHProjective D.str) (r : ℕ) (m : ℤ)
    (G : D.toScheme.Modules) [G.IsQuasicoherent]
    (hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G)
    (f : ∀ n : ℕ, biproductMod r (twistAt D hproj (TruncPoly k n) (-m)) ⟶
      (Scheme.Modules.pullback (constCurveToCurve D (TruncPoly k n))).obj G)
    (hcompat : ∀ n : ℕ,
      biprodPullbackMap D hproj r m G (TruncPoly.proj (Nat.le_succ n)) (f (n + 1)) = f n) :
    { f_inf : biproductMod r (twistAt D hproj (PowerSeries k) (-m)) ⟶
        (Scheme.Modules.pullback (constCurveToCurve D (PowerSeries k))).obj G //
      ∀ n : ℕ,
        biprodPullbackMap D hproj r m G (truncToTruncPoly k n) f_inf = f n } := by
  let _ : Module k (biproductMod r (twistBase D hproj (-m)) ⟶ G) :=
    baseHomModule D.str (biproductMod r (twistBase D hproj (-m))) G
  let _ := finiteDimensional_biprodTwistHom D hproj r m G hG
  let commA (A : Type u) [CommRing A] [Algebra k A] :=
    TensorProduct.comm k (biproductMod r (twistBase D hproj (-m)) ⟶ G) A
  let eLevel (A : Type u) [CommRing A] [Algebra k A] :
      ((biproductMod r (twistBase D hproj (-m)) ⟶ G) ⊗[k] A) ≃
        (biproductMod r (twistAt D hproj A (-m)) ⟶
          (Scheme.Modules.pullback (constCurveToCurve D A)).obj G) :=
    (commA A).toEquiv.trans (baseBiprodHomEquiv D hproj r m G A).toEquiv
  let seq : CompatibleTruncSeq k (biproductMod r (twistBase D hproj (-m)) ⟶ G) :=
    { atLevel := fun n => (eLevel (TruncPoly k n)).symm (f n)
      compat := fun n => by
        apply (eLevel (TruncPoly k n)).injective
        rw [Equiv.apply_symm_apply, ← hcompat n]
        let v := (baseBiprodHomEquiv D hproj r m G (TruncPoly k (n + 1))).symm (f (n + 1))
        have hv : (eLevel (TruncPoly k (n + 1))).symm (f (n + 1)) = (commA _).symm v := rfl
        rw [hv]
        have hcomm_nat : LinearMap.lTensor (biproductMod r (twistBase D hproj (-m)) ⟶ G)
            (TruncPoly.proj (k := k) (Nat.le_succ n)).toLinearMap ((commA _).symm v) =
            (commA (TruncPoly k n)).symm
              (LinearMap.rTensor _ (TruncPoly.proj (k := k) (Nat.le_succ n)).toLinearMap v) := by
          induction v using TensorProduct.inductionOn with
          | tmul _ _ => rfl
          | add x y hx hy => simp only [map_add, hx, hy]
        rw [hcomm_nat]
        have hnat := baseBiprodHomEquiv_naturality D hproj r m G
          (TruncPoly.proj (k := k) (Nat.le_succ n)) v
        have hv' : baseBiprodHomEquiv D hproj r m G (TruncPoly k (n + 1)) v = f (n + 1) :=
          (baseBiprodHomEquiv D hproj r m G (TruncPoly k (n + 1))).apply_symm_apply (f (n + 1))
        rw [hv'] at hnat
        have hgoal_rhs : eLevel (TruncPoly k n)
            ((commA (TruncPoly k n)).symm
              (LinearMap.rTensor _ (TruncPoly.proj (k := k) (Nat.le_succ n)).toLinearMap v)) =
            baseBiprodHomEquiv D hproj r m G (TruncPoly k n)
              (LinearMap.rTensor _ (TruncPoly.proj (k := k) (Nat.le_succ n)).toLinearMap v) := by
          dsimp only [eLevel]
          rw [Equiv.trans_apply, LinearEquiv.coe_toEquiv, LinearEquiv.coe_toEquiv,
            LinearEquiv.apply_symm_apply]
        exact hgoal_rhs.trans hnat.symm }
  refine ⟨eLevel (PowerSeries k) seq.lift, fun n => ?_⟩
  let v := (commA (PowerSeries k)) seq.lift
  have hv_lift : seq.lift = (commA (PowerSeries k)).symm v :=
    ((commA (PowerSeries k)).symm_apply_apply _).symm
  have hcomm_nat : LinearMap.lTensor (biproductMod r (twistBase D hproj (-m)) ⟶ G)
      (truncToTruncPoly k n).toLinearMap ((commA (PowerSeries k)).symm v) =
      (commA (TruncPoly k n)).symm
        (LinearMap.rTensor _ (truncToTruncPoly k n).toLinearMap v) := by
    induction v using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hl := seq.lTensor_lift k n
  rw [hv_lift, hcomm_nat] at hl
  have hnat := baseBiprodHomEquiv_naturality D hproj r m G (truncToTruncPoly k n) v
  dsimp only [seq] at hl
  have hl' := congrArg (eLevel (TruncPoly k n)) hl
  rw [Equiv.apply_symm_apply] at hl'
  dsimp only [eLevel] at hl'
  rw [Equiv.trans_apply, LinearEquiv.coe_toEquiv, LinearEquiv.coe_toEquiv,
    LinearEquiv.apply_symm_apply] at hl'
  have he_inf : eLevel (PowerSeries k) seq.lift =
      baseBiprodHomEquiv D hproj r m G (PowerSeries k) v := rfl
  rw [he_inf]
  exact hnat.trans hl'

/-- Uniqueness of morphisms `biproductMod r (twistAt (PowerSeries k) (-m)) ⟶ p_∞^* G`
determined by their pullbacks along `powerSeriesToTruncImm D n` for all `n`. -/
theorem eq_of_forall_pullback_powerSeriesToTruncImm_eq
    (hproj : Stacks.HProjective.IsHProjective D.str) (r : ℕ) (m : ℤ)
    (G : D.toScheme.Modules) [G.IsQuasicoherent]
    (hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G)
    {g₁ g₂ : biproductMod r (twistAt D hproj (PowerSeries k) (-m)) ⟶
      (Scheme.Modules.pullback (constCurveToCurve D (PowerSeries k))).obj G}
    (h : ∀ n : ℕ,
      biprodPullbackMap D hproj r m G (truncToTruncPoly k n) g₁ =
      biprodPullbackMap D hproj r m G (truncToTruncPoly k n) g₂) :
    g₁ = g₂ := by
  let _ : Module k (biproductMod r (twistBase D hproj (-m)) ⟶ G) :=
    baseHomModule D.str (biproductMod r (twistBase D hproj (-m))) G
  let _ := finiteDimensional_biprodTwistHom D hproj r m G hG
  let commA (A : Type u) [CommRing A] [Algebra k A] :=
    TensorProduct.comm k (biproductMod r (twistBase D hproj (-m)) ⟶ G) A
  let v₁ := (baseBiprodHomEquiv D hproj r m G (PowerSeries k)).symm g₁
  let v₂ := (baseBiprodHomEquiv D hproj r m G (PowerSeries k)).symm g₂
  have hlt : ∀ n : ℕ,
      LinearMap.lTensor (biproductMod r (twistBase D hproj (-m)) ⟶ G)
        (truncToTruncPoly k n).toLinearMap ((commA _).symm v₁) =
      LinearMap.lTensor (biproductMod r (twistBase D hproj (-m)) ⟶ G)
        (truncToTruncPoly k n).toLinearMap ((commA _).symm v₂) := by
    intro n
    have hcomm (w : PowerSeries k ⊗[k] (biproductMod r (twistBase D hproj (-m)) ⟶ G)) :
        LinearMap.lTensor (biproductMod r (twistBase D hproj (-m)) ⟶ G)
          (truncToTruncPoly k n).toLinearMap ((commA _).symm w) =
          (commA (TruncPoly k n)).symm
            (LinearMap.rTensor _ (truncToTruncPoly k n).toLinearMap w) := by
      induction w using TensorProduct.inductionOn with
      | tmul _ _ => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [hcomm v₁, hcomm v₂]
    congr 1
    apply (baseBiprodHomEquiv D hproj r m G (TruncPoly k n)).injective
    have hn₁ := baseBiprodHomEquiv_naturality D hproj r m G (truncToTruncPoly k n) v₁
    have hn₂ := baseBiprodHomEquiv_naturality D hproj r m G (truncToTruncPoly k n) v₂
    rw [(baseBiprodHomEquiv D hproj r m G (PowerSeries k)).apply_symm_apply] at hn₁ hn₂
    exact hn₁.symm.trans ((h n).trans hn₂)
  have heq := eq_of_forall_lTensor_truncToTruncPoly_eq k hlt
  have hv : v₁ = v₂ := (commA _).symm.injective heq
  calc g₁ = baseBiprodHomEquiv D hproj r m G (PowerSeries k) v₁ :=
        ((baseBiprodHomEquiv D hproj r m G (PowerSeries k)).apply_symm_apply g₁).symm
    _ = baseBiprodHomEquiv D hproj r m G (PowerSeries k) v₂ := by rw [hv]
    _ = g₂ := (baseBiprodHomEquiv D hproj r m G (PowerSeries k)).apply_symm_apply g₂

set_option backward.isDefEq.respectTransparency false in
/-- Opaque-scheme compatibility of `pullbackBiprodIso` with `pullbackComp ≪≫ pullbackCongr`. -/
theorem pullbackBiprodIso_comp_congr_natural {Z Y X : Scheme.{u}} (q : Z ⟶ Y) (p' : Y ⟶ X)
    (p : Z ⟶ X) (hp : q ≫ p' = p) (r : ℕ) (L : X.Modules)
    {L' : Y.Modules} {L₀ : Z.Modules}
    (hL' : L' = (Scheme.Modules.pullback p').obj L)
    (hL₀ : L₀ = (Scheme.Modules.pullback p).obj L)
    (pb' : (Scheme.Modules.pullback p').obj (biproductMod r L) ≅ biproductMod r L')
    (pb : (Scheme.Modules.pullback p).obj (biproductMod r L) ≅ biproductMod r L₀)
    (hpb' : HEq pb' (pullbackBiprodIso p' r L))
    (hpb : HEq pb (pullbackBiprodIso p r L))
    (isoBip : (Scheme.Modules.pullback q).obj (biproductMod r L') ≅ biproductMod r L₀)
    (hBip : HEq isoBip (pullbackBiprodIso q r ((Scheme.Modules.pullback p').obj L) ≪≫
      biproduct.mapIso (fun _ => (Scheme.Modules.pullbackComp q p').app L ≪≫
        (Scheme.Modules.pullbackCongr hp).app L))) :
    isoBip.inv ≫
        (Scheme.Modules.pullback q).map pb'.inv ≫
        ((Scheme.Modules.pullbackComp q p').app (biproductMod r L) ≪≫
          (Scheme.Modules.pullbackCongr hp).app (biproductMod r L)).hom =
      pb.inv := by
  subst hL' hL₀
  cases hpb'
  cases hpb
  cases hBip
  have _ : (Scheme.Modules.pullback q).Additive := pullback_additive q
  apply biproduct.hom_ext'
  intro i
  have hiA : biproduct.ι (fun _ => (Scheme.Modules.pullback p).obj L) i ≫
      (pullbackBiprodIso p r L).inv =
      (Scheme.Modules.pullback p).map (biproduct.ι (fun _ => L) i) := by
    dsimp [pullbackBiprodIso]
    rw [Functor.mapBiproduct_inv, biproduct.ι_desc]
  have hiA' : biproduct.ι (fun _ => (Scheme.Modules.pullback p').obj L) i ≫
      (pullbackBiprodIso p' r L).inv =
      (Scheme.Modules.pullback p').map (biproduct.ι (fun _ => L) i) := by
    dsimp [pullbackBiprodIso]
    rw [Functor.mapBiproduct_inv, biproduct.ι_desc]
  have htw : biproduct.ι (fun _ => (Scheme.Modules.pullback p).obj L) i ≫
      (pullbackBiprodIso q r ((Scheme.Modules.pullback p').obj L) ≪≫
        biproduct.mapIso (fun _ => (Scheme.Modules.pullbackComp q p').app L ≪≫
          (Scheme.Modules.pullbackCongr hp).app L)).inv =
      ((Scheme.Modules.pullbackComp q p').app L ≪≫
        (Scheme.Modules.pullbackCongr hp).app L).inv ≫
        (Scheme.Modules.pullback q).map
          (biproduct.ι (fun _ => (Scheme.Modules.pullback p').obj L) i) := by
    dsimp only [pullbackBiprodIso]
    rw [Iso.trans_inv, biproduct.mapIso_inv, Functor.mapBiproduct_inv, biproduct.ι_map_assoc,
      biproduct.ι_desc]
  rw [← Category.assoc, ← Category.assoc, htw, Category.assoc, Category.assoc,
    ← Functor.map_comp_assoc, hiA', hiA]
  exact pullbackComp_congr_natural q p' p hp (biproduct.ι (fun _ => L) i)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `pullbackBiprodTwistIso` along `constCurveProj D φ`. -/
theorem pullbackBiprodTwistIso_naturality (hproj : Stacks.HProjective.IsHProjective D.str)
    (r : ℕ) (m : ℤ) {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
    (φ : A' →ₐ[k] A) :
    let q := CompatibleFormalSystem.constCurveProj D φ
    let L := twistBase D hproj (-m)
    let G := biproductMod r L
    (twistAtBiprodPullbackIso D hproj φ r (-m)).inv ≫
        (Scheme.Modules.pullback q).map (pullbackBiprodTwistIso D hproj r m A').inv ≫
        ((Scheme.Modules.pullbackComp q (constCurveToCurve D A')).app G ≪≫
          (Scheme.Modules.pullbackCongr (constCurveProj_comp_toCurve D φ)).app G).hom =
      (pullbackBiprodTwistIso D hproj r m A).inv :=
  pullbackBiprodIso_comp_congr_natural (CompatibleFormalSystem.constCurveProj D φ)
    (constCurveToCurve D A') (constCurveToCurve D A) (constCurveProj_comp_toCurve D φ) r
    (twistBase D hproj (-m)) rfl rfl (pullbackBiprodTwistIso D hproj r m A')
    (pullbackBiprodTwistIso D hproj r m A) HEq.rfl HEq.rfl
    (twistAtBiprodPullbackIso D hproj φ r (-m)) HEq.rfl

/-- Reassociate a four-fold composition into `(f ≫ g ≫ h) ≫ l` without unfolding morphisms. -/
theorem comp_four_reassoc {𝒞 : Type*} [Category 𝒞] {W X Y Z T : 𝒞}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (l : Z ⟶ T) :
    f ≫ g ≫ h ≫ l = (f ≫ g ≫ h) ≫ l :=
  (by rw [Category.assoc, Category.assoc] : (f ≫ g ≫ h) ≫ l = f ≫ g ≫ h ≫ l).symm

/-- Solve an isomorphism commuting square `e₃.inv ≫ e₁.inv ≫ e₄.hom = e₂.inv` for
`e₁.inv ≫ e₄.hom`. -/
theorem iso_square_inv_to_left {𝒞 : Type*} [Category 𝒞] {W X Y Z : 𝒞}
    (e₁ : W ≅ X) (e₂ : Y ≅ Z) (e₃ : X ≅ Z) (e₄ : W ≅ Y)
    (h : e₃.inv ≫ e₁.inv ≫ e₄.hom = e₂.inv) :
    e₁.inv ≫ e₄.hom = e₃.hom ≫ e₂.inv := by
  rw [← h, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Convert `e₃.inv ≫ e₁.inv ≫ e₄.hom = e₂.inv` into `e₁.hom ≫ e₃.hom = e₄.hom ≫ e₂.hom`. -/
theorem iso_square_inv_to_hom {𝒞 : Type*} [Category 𝒞] {W X Y Z : 𝒞}
    (e₁ : W ≅ X) (e₂ : Y ≅ Z) (e₃ : X ≅ Z) (e₄ : W ≅ Y)
    (h : e₃.inv ≫ e₁.inv ≫ e₄.hom = e₂.inv) :
    e₁.hom ≫ e₃.hom = e₄.hom ≫ e₂.hom := by
  have h1 := iso_square_inv_to_left e₁ e₂ e₃ e₄ h
  calc e₁.hom ≫ e₃.hom
      = e₁.hom ≫ (e₃.hom ≫ e₂.inv) ≫ e₂.hom := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = e₁.hom ≫ (e₁.inv ≫ e₄.hom) ≫ e₂.hom := by rw [← h1]
    _ = e₄.hom ≫ e₂.hom := by rw [← Category.assoc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Push `pullback q` past `(d' ≫ pb'.inv)` via an opaque-object naturality square `hnat`. -/
theorem pullback_comp_iso_inv_of_square {Z Y X : Scheme.{u}} (q : Z ⟶ Y) (p' : Y ⟶ X)
    (p : Z ⟶ X) (hp : q ≫ p' = p) (G : X.Modules)
    {F₂' F₁' : Y.Modules} {F₂ F₁ : Z.Modules}
    (iso₂ : (Scheme.Modules.pullback q).obj F₂' ≅ F₂)
    (iso₁ : (Scheme.Modules.pullback q).obj F₁' ≅ F₁)
    (pb' : (Scheme.Modules.pullback p').obj G ≅ F₁')
    (pb : (Scheme.Modules.pullback p).obj G ≅ F₁)
    (hnat : iso₁.inv ≫ (Scheme.Modules.pullback q).map pb'.inv ≫
        ((Scheme.Modules.pullbackComp q p').app G ≪≫
          (Scheme.Modules.pullbackCongr hp).app G).hom = pb.inv)
    (d' : F₂' ⟶ F₁') :
    iso₂.inv ≫ (Scheme.Modules.pullback q).map (d' ≫ pb'.inv) ≫
        ((Scheme.Modules.pullbackComp q p').app G ≪≫
          (Scheme.Modules.pullbackCongr hp).app G).hom =
      (iso₂.inv ≫ (Scheme.Modules.pullback q).map d' ≫ iso₁.hom) ≫ pb.inv := by
  let isoG := (Scheme.Modules.pullbackComp q p').app G ≪≫ (Scheme.Modules.pullbackCongr hp).app G
  have hnat_inv := iso_square_inv_to_left ((Scheme.Modules.pullback q).mapIso pb') pb iso₁ isoG hnat
  rw [Functor.mapIso_inv] at hnat_inv
  change iso₂.inv ≫ (Scheme.Modules.pullback q).map (d' ≫ pb'.inv) ≫ isoG.hom = _
  rw [Functor.map_comp, Category.assoc, hnat_inv, comp_four_reassoc]

set_option backward.isDefEq.respectTransparency false in
/-- Push `pullback q` past `(f' ≫ pb'.hom)` via an opaque-object naturality square `hnat`. -/
theorem pullback_comp_iso_hom_of_square {Z Y X : Scheme.{u}} (q : Z ⟶ Y) (p' : Y ⟶ X)
    (p : Z ⟶ X) (hp : q ≫ p' = p) (G : X.Modules)
    {F₂' F₁' : Y.Modules} {F₂ F₁ : Z.Modules}
    (iso₂ : (Scheme.Modules.pullback q).obj F₂' ≅ F₂)
    (iso₁ : (Scheme.Modules.pullback q).obj F₁' ≅ F₁)
    (pb' : (Scheme.Modules.pullback p').obj G ≅ F₁')
    (pb : (Scheme.Modules.pullback p).obj G ≅ F₁)
    (hnat : iso₁.inv ≫ (Scheme.Modules.pullback q).map pb'.inv ≫
        ((Scheme.Modules.pullbackComp q p').app G ≪≫
          (Scheme.Modules.pullbackCongr hp).app G).hom = pb.inv)
    (f' : F₂' ⟶ (Scheme.Modules.pullback p').obj G) :
    iso₂.inv ≫ (Scheme.Modules.pullback q).map (f' ≫ pb'.hom) ≫ iso₁.hom =
      (iso₂.inv ≫ (Scheme.Modules.pullback q).map f' ≫
        ((Scheme.Modules.pullbackComp q p').app G ≪≫
          (Scheme.Modules.pullbackCongr hp).app G).hom) ≫ pb.hom := by
  let isoG := (Scheme.Modules.pullbackComp q p').app G ≪≫ (Scheme.Modules.pullbackCongr hp).app G
  have hnat_hom := iso_square_inv_to_hom ((Scheme.Modules.pullback q).mapIso pb') pb iso₁ isoG hnat
  rw [Functor.mapIso_hom] at hnat_hom
  change _ = (iso₂.inv ≫ (Scheme.Modules.pullback q).map f' ≫ isoG.hom) ≫ pb.hom
  rw [Functor.map_comp, Category.assoc, hnat_hom, comp_four_reassoc]

/-- Naturality wrapper commuting `biprodPullbackMap` past `pullbackBiprodTwistIso.inv` into
`presentationPullbackMap`. -/
theorem biprodPullbackMap_comp_pullbackBiprodTwistIso_inv
    (hproj : Stacks.HProjective.IsHProjective D.str)
    (r₂ : ℕ) (m₂ : ℤ) (r₁ : ℕ) (m₁ : ℤ)
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
    (φ : A' →ₐ[k] A)
    (d' : biproductMod r₂ (twistAt D hproj A' (-m₂)) ⟶
      biproductMod r₁ (twistAt D hproj A' (-m₁))) :
    biprodPullbackMap D hproj r₂ m₂ (biproductMod r₁ (twistBase D hproj (-m₁))) φ
        (d' ≫ (pullbackBiprodTwistIso D hproj r₁ m₁ A').inv) =
      presentationPullbackMap D hproj r₂ m₂ r₁ m₁ φ d' ≫
        (pullbackBiprodTwistIso D hproj r₁ m₁ A).inv :=
  pullback_comp_iso_inv_of_square (CompatibleFormalSystem.constCurveProj D φ)
    (constCurveToCurve D A') (constCurveToCurve D A) (constCurveProj_comp_toCurve D φ)
    (biproductMod r₁ (twistBase D hproj (-m₁)))
    (twistAtBiprodPullbackIso D hproj φ r₂ (-m₂))
    (twistAtBiprodPullbackIso D hproj φ r₁ (-m₁))
    (pullbackBiprodTwistIso D hproj r₁ m₁ A')
    (pullbackBiprodTwistIso D hproj r₁ m₁ A)
    (pullbackBiprodTwistIso_naturality D hproj r₁ m₁ φ) d'

/-- Naturality wrapper commuting `presentationPullbackMap` past `pullbackBiprodTwistIso.hom`
into `biprodPullbackMap`. -/
theorem presentationPullbackMap_comp_pullbackBiprodTwistIso_hom
    (hproj : Stacks.HProjective.IsHProjective D.str)
    (r₂ : ℕ) (m₂ : ℤ) (r₁ : ℕ) (m₁ : ℤ)
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
    (φ : A' →ₐ[k] A)
    (f' : biproductMod r₂ (twistAt D hproj A' (-m₂)) ⟶
      (Scheme.Modules.pullback (constCurveToCurve D A')).obj
        (biproductMod r₁ (twistBase D hproj (-m₁)))) :
    presentationPullbackMap D hproj r₂ m₂ r₁ m₁ φ
        (f' ≫ (pullbackBiprodTwistIso D hproj r₁ m₁ A').hom) =
      biprodPullbackMap D hproj r₂ m₂ (biproductMod r₁ (twistBase D hproj (-m₁))) φ f' ≫
        (pullbackBiprodTwistIso D hproj r₁ m₁ A).hom :=
  pullback_comp_iso_hom_of_square (CompatibleFormalSystem.constCurveProj D φ)
    (constCurveToCurve D A') (constCurveToCurve D A) (constCurveProj_comp_toCurve D φ)
    (biproductMod r₁ (twistBase D hproj (-m₁)))
    (twistAtBiprodPullbackIso D hproj φ r₂ (-m₂))
    (twistAtBiprodPullbackIso D hproj φ r₁ (-m₁))
    (pullbackBiprodTwistIso D hproj r₁ m₁ A')
    (pullbackBiprodTwistIso D hproj r₁ m₁ A)
    (pullbackBiprodTwistIso_naturality D hproj r₁ m₁ φ) f'

/-- Specialized lifting of compatible morphisms
`biproductMod r₂ (twistAt (-m₂)) ⟶ biproductMod r₁ (twistAt (-m₁))` across `TruncPoly k n` to
`PowerSeries k`. -/
def liftCompatPresentationHom (hproj : Stacks.HProjective.IsHProjective D.str)
    (r₂ : ℕ) (m₂ : ℤ) (r₁ : ℕ) (m₁ : ℤ)
    (d : ∀ n : ℕ, biproductMod r₂ (twistAt D hproj (TruncPoly k n) (-m₂)) ⟶
      biproductMod r₁ (twistAt D hproj (TruncPoly k n) (-m₁)))
    (hcompat : ∀ n : ℕ,
      presentationPullbackMap D hproj r₂ m₂ r₁ m₁ (TruncPoly.proj (Nat.le_succ n)) (d (n + 1)) =
        d n) :
    { d_inf : biproductMod r₂ (twistAt D hproj (PowerSeries k) (-m₂)) ⟶
        biproductMod r₁ (twistAt D hproj (PowerSeries k) (-m₁)) //
      ∀ n : ℕ,
        presentationPullbackMap D hproj r₂ m₂ r₁ m₁ (truncToTruncPoly k n) d_inf = d n } := by
  let L₁ := twistBase D hproj (-m₁)
  let G := biproductMod r₁ L₁
  have hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G :=
    isFiniteLocallyFree_of_rank G r₁
      (isFiniteLocallyFreeOfRank_biproduct_rank_one r₁ L₁
        (isFiniteLocallyFreeOfRank_twistBase D hproj (-m₁)))
  have _ : IsLocallyNoetherian D.toScheme := LocallyOfFiniteType.isLocallyNoetherian D.str
  have _ : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G := hG
  have _ : G.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree D.toScheme G
  have _ : G.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent G).1
  let f : ∀ n : ℕ, biproductMod r₂ (twistAt D hproj (TruncPoly k n) (-m₂)) ⟶
      (Scheme.Modules.pullback (constCurveToCurve D (TruncPoly k n))).obj G :=
    fun n => d n ≫ (pullbackBiprodTwistIso D hproj r₁ m₁ (TruncPoly k n)).inv
  have hf_compat : ∀ n : ℕ,
      biprodPullbackMap D hproj r₂ m₂ G (TruncPoly.proj (Nat.le_succ n)) (f (n + 1)) = f n := by
    intro n
    dsimp only [f, G, L₁]
    rw [biprodPullbackMap_comp_pullbackBiprodTwistIso_inv, hcompat n]
  obtain ⟨f_inf, hf_inf⟩ := liftCompatBiprodHom D hproj r₂ m₂ G hG f hf_compat
  refine ⟨f_inf ≫ (pullbackBiprodTwistIso D hproj r₁ m₁ (PowerSeries k)).hom, fun n => ?_⟩
  rw [presentationPullbackMap_comp_pullbackBiprodTwistIso_hom, hf_inf n]
  dsimp only [f]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Uniqueness for morphisms `biproductMod r₂ (twistAt (PowerSeries k) (-m₂)) ⟶ biproductMod r₁ (twistAt (PowerSeries k) (-m₁))`
determined by pullbacks along `powerSeriesToTruncImm D n` for all `n`. -/
theorem eq_of_forall_pullback_presentation_eq (hproj : Stacks.HProjective.IsHProjective D.str)
    (r₂ : ℕ) (m₂ : ℤ) (r₁ : ℕ) (m₁ : ℤ)
    {g₁ g₂ : biproductMod r₂ (twistAt D hproj (PowerSeries k) (-m₂)) ⟶
      biproductMod r₁ (twistAt D hproj (PowerSeries k) (-m₁))}
    (h : ∀ n : ℕ,
      presentationPullbackMap D hproj r₂ m₂ r₁ m₁ (truncToTruncPoly k n) g₁ =
      presentationPullbackMap D hproj r₂ m₂ r₁ m₁ (truncToTruncPoly k n) g₂) :
    g₁ = g₂ := by
  let L₁ := twistBase D hproj (-m₁)
  let G := biproductMod r₁ L₁
  have hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G :=
    isFiniteLocallyFree_of_rank G r₁
      (isFiniteLocallyFreeOfRank_biproduct_rank_one r₁ L₁
        (isFiniteLocallyFreeOfRank_twistBase D hproj (-m₁)))
  have _ : IsLocallyNoetherian D.toScheme := LocallyOfFiniteType.isLocallyNoetherian D.str
  have _ : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G := hG
  have _ : G.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree D.toScheme G
  have _ : G.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent G).1
  let pbInf := pullbackBiprodTwistIso D hproj r₁ m₁ (PowerSeries k)
  have heq : g₁ ≫ pbInf.inv = g₂ ≫ pbInf.inv := by
    refine eq_of_forall_pullback_powerSeriesToTruncImm_eq D hproj r₂ m₂ G hG fun n => ?_
    dsimp only [G, L₁, pbInf]
    rw [biprodPullbackMap_comp_pullbackBiprodTwistIso_inv,
      biprodPullbackMap_comp_pullbackBiprodTwistIso_inv, h n]
  exact (cancel_mono pbInf.inv).mp heq

end BiprodHomAndPresentationLifting

section PullbackDualComp

/-- `pullbackComp.inv` maps `pullbackUnit (f ≫ g)` to the iterated `pullbackUnit f (pullbackUnit g)`. -/
theorem pullbackComp_inv_app_pullbackUnit {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (N : Z.Modules) (V : Z.Opens) (s : Γ(N, V)) :
    ((Scheme.Modules.pullbackComp f g).inv.app N).val.app (op ((f ≫ g) ⁻¹ᵁ V))
      (Stacks.RingedSpace.pullbackUnit (f ≫ g).toLRSHom.toShHom N (op V) s) =
      Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom ((Scheme.Modules.pullback g).obj N)
        (op (g ⁻¹ᵁ V)) (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom N (op V) s) := by
  let adj₁ := (Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f)
  let adj₂ := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  have hunit := CategoryTheory.unit_conjugateEquiv adj₁ adj₂
    (Scheme.Modules.pullbackComp f g).inv N
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv f g] at hunit
  have happ := congrArg (fun φ : N ⟶ (Scheme.Modules.pushforward (f ≫ g)).obj
      ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj N)) =>
      (φ.val.app (op V)).hom s) hunit
  exact happ.symm

set_option backward.isDefEq.respectTransparency false in
/-- Functoriality of `pullbackDualHom` with respect to composition `f ≫ g` for finite locally free
modules of fixed rank. -/
theorem pullbackDualHom_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
    (r : ℕ) (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r) :
    (Scheme.Modules.pullbackComp f g).inv.app (dualMod M) ≫
        (Scheme.Modules.pullback f).map (pullbackDualHom g M) ≫
        pullbackDualHom f ((Scheme.Modules.pullback g).obj M) =
      pullbackDualHom (f ≫ g) M ≫ dualMapMod ((Scheme.Modules.pullbackComp f g).hom.app M) := by
  apply hom_ext_stalk
  intro x
  let z : Z := (f ≫ g).toLRSHom.toShHom.hom.base x
  obtain ⟨V, hzV, ⟨eV⟩⟩ := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff M r).mpr hM z
  let eBip := eV ≪≫ (biproductUnitIsoFree r).symm
  obtain ⟨⟨⟨b, β⟩, eMz, eDualz⟩, hbβ, _, hβb⟩ := dualBasisStalkEquiv M V r hM eBip z hzV
  let _ : Algebra (ToType (Z.presheaf.stalk z)) (ToType (X.presheaf.stalk x)) :=
    ((f ≫ g).toLRSHom.toShHom.hom.stalkMap x).hom.toAlgebra
  obtain ⟨ePB_Dual, hePB_Dual⟩ := RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv
    (f ≫ g).toLRSHom.toShHom (dualMod M) x
  let eBasisX := (Module.Basis.ofEquivFun eDualz.symm).baseChange (ToType (X.presheaf.stalk x))
    |>.map ePB_Dual.symm
  let pb_b_comp : Fin r → Γ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M),
      (f ≫ g) ⁻¹ᵁ V) :=
    fun j => Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom ((Scheme.Modules.pullback g).obj M)
      (op (g ⁻¹ᵁ V)) (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom M (op V) (b j))
  let ev := dualStalkEval ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M))
    ((f ≫ g) ⁻¹ᵁ V) x hzV pb_b_comp
  let _ : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback g).obj M) r := isFiniteLocallyFreeOfRank_pullback g M r hM
  let _ : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)) r :=
    isFiniteLocallyFreeOfRank_pullback f _ r inferInstance
  let _ : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (dualMod ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M))) r :=
    isFiniteLocallyFreeOfRank_dualMod _ r inferInstance
  obtain ⟨eDualX⟩ := stalkLinearEquivFinOfRank
    (dualMod ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M))) r inferInstance x
  let pb_β_comp : Fin r → Γ(dualMod ((Scheme.Modules.pullback f).obj
      ((Scheme.Modules.pullback g).obj M)), (f ≫ g) ⁻¹ᵁ V) :=
    fun i => (pullbackDualIso f ((Scheme.Modules.pullback g).obj M) r inferInstance).hom.val.app
      (op ((f ≫ g) ⁻¹ᵁ V))
      (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom
        (dualMod ((Scheme.Modules.pullback g).obj M)) (op (g ⁻¹ᵁ V))
        ((pullbackDualIso g M r hM).hom.val.app (op (g ⁻¹ᵁ V))
          (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom (dualMod M) (op V) (β i))))
  have hid_b : ∀ j : Fin r,
      ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)).presheaf.map
        (homOfLE (le_rfl : (f ≫ g) ⁻¹ᵁ V ≤ (f ≫ g) ⁻¹ᵁ V)).op (pb_b_comp j) = pb_b_comp j :=
    fun j => ConcreteCategory.congr_hom
      (((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)).presheaf.map_id _)
      (pb_b_comp j)
  have heval_fg : ∀ i j : Fin r,
      unitValToΓ ((((pullbackDualHom f ((Scheme.Modules.pullback g).obj M)).val.app
        (op ((f ≫ g) ⁻¹ᵁ V)) (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom
          (dualMod ((Scheme.Modules.pullback g).obj M)) (op (g ⁻¹ᵁ V))
          ((pullbackDualHom g M).val.app (op (g ⁻¹ᵁ V))
            (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom (dualMod M) (op V) (β i))))).app
        (op (Over.mk (𝟙 ((f ≫ g) ⁻¹ᵁ V))))).hom
        (Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom
          ((Scheme.Modules.pullback g).obj M) (op (g ⁻¹ᵁ V))
          (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom M (op V) (b j)))) =
      (f.app (g ⁻¹ᵁ V)).hom ((g.app V).hom (if i = j then (1 : Γ(Z, V)) else 0)) := fun i j =>
    (pullbackDualHom_pullbackUnit_eval f ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ V) _ _).trans
      ((congrArg (f.app (g ⁻¹ᵁ V)).hom (pullbackDualHom_pullbackUnit_eval g M V (β i) (b j))).trans
        (congrArg (fun t => (f.app (g ⁻¹ᵁ V)).hom ((g.app V).hom t)) (hbβ i j)))
  have hev_surj : Function.Surjective ev := by
    refine fun v => ⟨∑ i : Fin r, v i • TopCat.Presheaf.germ (dualMod ((Scheme.Modules.pullback f).obj
        ((Scheme.Modules.pullback g).obj M))).val.presheaf ((f ≫ g) ⁻¹ᵁ V) x hzV
          (pb_β_comp i), ?_⟩
    ext j
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [ev]
    simp_rw [dualStalkEval_germ _ ((f ≫ g) ⁻¹ᵁ V) ((f ≫ g) ⁻¹ᵁ V) x hzV hzV le_rfl pb_b_comp _ j,
      hid_b j]
    dsimp only [pb_β_comp, pb_b_comp, pullbackDualIso, asIso_hom]
    simp_rw [heval_fg]
    have hsum : (∑ i : Fin r, v i * (X.presheaf.germ ((f ≫ g) ⁻¹ᵁ V) x hzV).hom
        ((f.app (g ⁻¹ᵁ V)).hom ((g.app V).hom (if i = j then (1 : Γ(Z, V)) else 0)))) = v j := by
      simp [apply_ite]
    exact hsum
  have hev_inj : Function.Injective ev := by
    have hbij : Function.Bijective (ev.comp eDualX.symm.toLinearMap) :=
      OrzechProperty.bijective_of_surjective_endomorphism _ (hev_surj.comp eDualX.symm.surjective)
    intro a c hac
    apply eDualX.injective
    apply hbij.1
    change ev (eDualX.symm (eDualX a)) = ev (eDualX.symm (eDualX c))
    rw [eDualX.symm_apply_apply, eDualX.symm_apply_apply, hac]
  apply eBasisX.ext
  intro i
  apply hev_inj
  have hi_germ : eBasisX i = TopCat.Presheaf.germ ((Scheme.Modules.pullback (f ≫ g)).obj (dualMod M)).val.presheaf
      ((f ≫ g) ⁻¹ᵁ V) x hzV
      (Stacks.RingedSpace.pullbackUnit (f ≫ g).toLRSHom.toShHom (dualMod M) (op V) (β i)) := by
    have heBY : (Module.Basis.ofEquivFun eDualz.symm) i = eDualz (Pi.single i 1) :=
      congrFun (Module.Basis.coe_ofEquivFun eDualz.symm) i
    have h_eq : ePB_Dual (TopCat.Presheaf.germ ((Scheme.Modules.pullback (f ≫ g)).obj (dualMod M)).val.presheaf
          ((f ≫ g) ⁻¹ᵁ V) x hzV
          (Stacks.RingedSpace.pullbackUnit (f ≫ g).toLRSHom.toShHom (dualMod M) (op V) (β i))) =
        (1 : ToType (X.presheaf.stalk x)) ⊗ₜ[ToType (Z.presheaf.stalk z)]
          TopCat.Presheaf.germ (dualMod M).val.presheaf V z hzV (β i) :=
      hePB_Dual V hzV (β i)
    have h_lhs : eBasisX i =
        ePB_Dual.symm ((1 : ToType (X.presheaf.stalk x)) ⊗ₜ[ToType (Z.presheaf.stalk z)]
          TopCat.Presheaf.germ (dualMod M).val.presheaf V z hzV (β i)) := by
      dsimp only [eBasisX]
      erw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
      rw [heBY, hβb i]
    exact h_lhs.trans ((congrArg ePB_Dual.symm h_eq).symm.trans (ePB_Dual.symm_apply_apply _))
  rw [hi_germ]
  ext j
  have hLHS_sec : (((Scheme.Modules.pullbackComp f g).inv.app (dualMod M) ≫
        (Scheme.Modules.pullback f).map (pullbackDualHom g M) ≫
        pullbackDualHom f ((Scheme.Modules.pullback g).obj M)).val.app (op ((f ≫ g) ⁻¹ᵁ V))).hom
      (Stacks.RingedSpace.pullbackUnit (f ≫ g).toLRSHom.toShHom (dualMod M) (op V) (β i)) =
      pb_β_comp i := by
    have h1 : ((((Scheme.Modules.pullbackComp f g).inv.app (dualMod M) ≫
          (Scheme.Modules.pullback f).map (pullbackDualHom g M) ≫
          pullbackDualHom f ((Scheme.Modules.pullback g).obj M)).val.app (op ((f ≫ g) ⁻¹ᵁ V))).hom
        (Stacks.RingedSpace.pullbackUnit (f ≫ g).toLRSHom.toShHom (dualMod M) (op V) (β i))) =
        ((pullbackDualHom f ((Scheme.Modules.pullback g).obj M)).val.app (op ((f ≫ g) ⁻¹ᵁ V))).hom
          ((((Scheme.Modules.pullback f).map (pullbackDualHom g M)).val.app (op ((f ≫ g) ⁻¹ᵁ V))).hom
            ((((Scheme.Modules.pullbackComp f g).inv.app (dualMod M)).val.app (op ((f ≫ g) ⁻¹ᵁ V))).hom
              (Stacks.RingedSpace.pullbackUnit (f ≫ g).toLRSHom.toShHom (dualMod M) (op V) (β i)))) :=
      rfl
    dsimp only [pb_β_comp, pullbackDualIso, asIso_hom]
    have h2 : (((Scheme.Modules.pullback f).map (pullbackDualHom g M)).val.app
          (op ((f ≫ g) ⁻¹ᵁ V))).hom
          ((((Scheme.Modules.pullbackComp f g).inv.app (dualMod M)).val.app
            (op ((f ≫ g) ⁻¹ᵁ V))).hom
            (Stacks.RingedSpace.pullbackUnit (f ≫ g).toLRSHom.toShHom (dualMod M) (op V) (β i))) =
        Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom
          (dualMod ((Scheme.Modules.pullback g).obj M)) (op (g ⁻¹ᵁ V))
          (((pullbackDualHom g M).val.app (op (g ⁻¹ᵁ V))).hom
            (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom (dualMod M) (op V) (β i))) := by
      have hpu := congrArg (fun x => (((Scheme.Modules.pullback f).map (pullbackDualHom g M)).val.app
            (op (f ⁻¹ᵁ (g ⁻¹ᵁ V)))).hom x)
        (pullbackComp_inv_app_pullbackUnit f g (dualMod M) V (β i))
      exact hpu.trans (Scheme.Modules.unit_app_val_app_naturality f (pullbackDualHom g M)
        (g ⁻¹ᵁ V) (Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom (dualMod M) (op V) (β i)))
    exact h1.trans (congrArg
      (((pullbackDualHom f ((Scheme.Modules.pullback g).obj M)).val.app (op ((f ≫ g) ⁻¹ᵁ V))).hom)
      h2)
  have hLHS : ev (stalkLinearMap x ((Scheme.Modules.pullbackComp f g).inv.app (dualMod M) ≫
      (Scheme.Modules.pullback f).map (pullbackDualHom g M) ≫
      pullbackDualHom f ((Scheme.Modules.pullback g).obj M))
      (TopCat.Presheaf.germ ((Scheme.Modules.pullback (f ≫ g)).obj (dualMod M)).val.presheaf ((f ≫ g) ⁻¹ᵁ V) x hzV
        (Stacks.RingedSpace.pullbackUnit (f ≫ g).toLRSHom.toShHom (dualMod M) (op V) (β i)))) j =
      (X.presheaf.germ ((f ≫ g) ⁻¹ᵁ V) x hzV).hom
        (((f ≫ g).app V).hom (if i = j then (1 : Γ(Z, V)) else 0)) := by
    dsimp only [ev]
    rw [stalkLinearMap_germ, hLHS_sec,
      dualStalkEval_germ _ ((f ≫ g) ⁻¹ᵁ V) ((f ≫ g) ⁻¹ᵁ V) x hzV hzV le_rfl pb_b_comp _ j,
      hid_b j]
    dsimp only [pb_β_comp, pb_b_comp, pullbackDualIso, asIso_hom]
    rw [heval_fg i j]
    change (X.presheaf.germ ((f ≫ g) ⁻¹ᵁ V) x hzV).hom
      ((g.app V ≫ f.app (g ⁻¹ᵁ V)).hom _) = _
    rw [← Scheme.Hom.comp_app]; rfl
  have hhom_unit : ((Scheme.Modules.pullbackComp f g).hom.app M).val.app (op ((f ≫ g) ⁻¹ᵁ V))
      (pb_b_comp j) =
      Stacks.RingedSpace.pullbackUnit (f ≫ g).toLRSHom.toShHom M (op V) (b j) := by
    dsimp only [pb_b_comp]
    rw [← pullbackComp_inv_app_pullbackUnit f g M V (b j)]
    have hid := congrArg (fun φ : (Scheme.Modules.pullback (f ≫ g)).obj M ⟶
        (Scheme.Modules.pullback (f ≫ g)).obj M =>
        (φ.val.app (op ((f ≫ g) ⁻¹ᵁ V))).hom
          (Stacks.RingedSpace.pullbackUnit (f ≫ g).toLRSHom.toShHom M (op V) (b j)))
      ((Scheme.Modules.pullbackComp f g).inv_hom_id_app M)
    exact hid
  have hRHS : ev (stalkLinearMap x (pullbackDualHom (f ≫ g) M ≫
      dualMapMod ((Scheme.Modules.pullbackComp f g).hom.app M))
      (TopCat.Presheaf.germ ((Scheme.Modules.pullback (f ≫ g)).obj (dualMod M)).val.presheaf ((f ≫ g) ⁻¹ᵁ V) x hzV
        (Stacks.RingedSpace.pullbackUnit (f ≫ g).toLRSHom.toShHom (dualMod M) (op V) (β i)))) j =
      (X.presheaf.germ ((f ≫ g) ⁻¹ᵁ V) x hzV).hom
        (((f ≫ g).app V).hom (if i = j then (1 : Γ(Z, V)) else 0)) := by
    rw [stalkLinearMap_germ]
    change dualStalkEval ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M))
        ((f ≫ g) ⁻¹ᵁ V) x hzV pb_b_comp
        (TopCat.Presheaf.germ (dualMod ((Scheme.Modules.pullback f).obj
          ((Scheme.Modules.pullback g).obj M))).val.presheaf ((f ≫ g) ⁻¹ᵁ V) x hzV _) j = _
    rw [dualStalkEval_germ _ ((f ≫ g) ⁻¹ᵁ V) ((f ≫ g) ⁻¹ᵁ V) x hzV hzV le_rfl pb_b_comp _ j,
      hid_b j]
    change (X.presheaf.germ ((f ≫ g) ⁻¹ᵁ V) x hzV).hom (@unitValToΓ X ((f ≫ g) ⁻¹ᵁ V)
      ((((((pullbackDualHom (f ≫ g) M).val.app (op ((f ≫ g) ⁻¹ᵁ V)) _).app
        (op (Over.mk (𝟙 ((f ≫ g) ⁻¹ᵁ V))))).hom
          (((Scheme.Modules.pullbackComp f g).hom.app M).val.app
            (op ((f ≫ g) ⁻¹ᵁ V)) (pb_b_comp j)))))) = _
    rw [hhom_unit, pullbackDualHom_pullbackUnit_eval, hbβ i j]
  exact hLHS.trans hRHS.symm

end PullbackDualComp

end SimplyBranched.Deformation
