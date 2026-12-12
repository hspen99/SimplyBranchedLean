/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.NoetherianSpace
public import StacksFrontier.AlgebraicGeometry.GrassmannianScheme.ChartMatrix
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Grassmannian
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OverBase
public import StacksFrontier.AlgebraicGeometry.Recovery27.GrassmannianScheme

/-! ## Grassmannian chart covers, integrality, and duality -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry Stacks.ProjectiveSpaceModuli
open scoped TensorProduct

universe u

namespace SimplyBranched

section GrassmannianChartsAndDuality

open Grassmannian

/-- The affine chart domain `Spec ℤ[ChartIndex ι]` of `G(k, n)`. -/
abbrev grassmannianChartDomain (k n : ℕ) (ι : Fin (n - k) ↪ Fin n) : Scheme.{u} :=
  Spec (.of (MvPolynomial (ChartIndex.{u} ι) (ULift.{u} ℤ)))

/-- The open cover of `Grassmannian.scheme.{u} k n` by its standard coordinate charts. -/
def grassmannianChartCover (k n : ℕ) : (Grassmannian.scheme.{u} k n).OpenCover where
  I₀ := Fin (n - k) ↪ Fin n
  X ι := grassmannianChartDomain k n ι
  f ι := Grassmannian.chart k n ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun ι => Grassmannian.isOpenImmersion_chart k n ι⟩
    obtain ⟨ι, y, hy⟩ := exists_mem_range_chart k n x
    exact ⟨ι, y, hy⟩

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a chart `chart k n ι` along `schemeOver.toIntegral k n S` yields the affine
space `𝔸(ChartIndex ι; S)` over `S`. -/
def grassmannianChartOverIso (k n : ℕ) (S : Scheme.{u}) (ι : Fin (n - k) ↪ Fin n) :
    pullback (Grassmannian.chart k n ι) (schemeOver.toIntegral k n S) ≅
      𝔸(ChartIndex.{u} ι; S) where
  hom := pullback.lift
    (pullback.snd _ _ ≫ (schemeOver.over k n S).hom)
    (pullback.fst _ _)
    (by exact terminal.hom_ext _ _)
  inv := pullback.lift
    (AffineSpace.toSpecMvPoly (ChartIndex.{u} ι) S)
    (pullback.lift
      (𝔸(ChartIndex.{u} ι; S) ↘ S)
      (AffineSpace.toSpecMvPoly (ChartIndex.{u} ι) S ≫ Grassmannian.chart k n ι)
      (by exact terminal.hom_ext _ _))
    (by
      change _ = (pullback.lift (𝔸(ChartIndex.{u} ι; S) ↘ S) _ _) ≫
        pullback.snd (terminal.from S) (terminal.from (Grassmannian.scheme.{u} k n))
      rw [pullback.lift_snd])
  hom_inv_id := by
    dsimp only [AffineSpace]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      change pullback.lift _ _ _ ≫ pullback.snd _ _ = 𝟙 _ ≫ pullback.fst _ _
      rw [pullback.lift_snd, Category.id_comp]
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, pullback.lift_fst]
        change pullback.lift _ _ _ ≫ pullback.fst _ _ = 𝟙 _ ≫ pullback.snd _ _ ≫ pullback.fst _ _
        rw [pullback.lift_fst, Category.id_comp]
        rfl
      · rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, pullback.lift_snd]
        change (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ Grassmannian.chart k n ι =
          𝟙 _ ≫ pullback.snd _ _ ≫ pullback.snd _ _
        rw [pullback.lift_snd, Category.id_comp]
        exact pullback.condition
  inv_hom_id := by
    dsimp only [AffineSpace]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_snd]
      change pullback.lift _ _ _ ≫ pullback.fst _ _ = 𝟙 _ ≫ pullback.fst _ _
      rw [pullback.lift_fst, Category.id_comp]
      rfl
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- The chart isomorphism `grassmannianChartOverIso` commutes with the projections to `S`. -/
@[reassoc (attr := simp)]
theorem grassmannianChartOverIso_hom_over (k n : ℕ) (S : Scheme.{u}) (ι : Fin (n - k) ↪ Fin n) :
    (grassmannianChartOverIso k n S ι).hom ≫ 𝔸(ChartIndex.{u} ι; S) ↘ S =
      pullback.snd _ _ ≫ (schemeOver.over k n S).hom :=
  pullback.lift_fst _ _ _

/-- The standard chart immersion `𝔸(ChartIndex ι; S) ⟶ G(k, n)_S` over `S`. -/
def grassmannianChartOver (k n : ℕ) (S : Scheme.{u}) (ι : Fin (n - k) ↪ Fin n) :
    𝔸(ChartIndex.{u} ι; S) ⟶ Grassmannian.schemeOver k n S :=
  (grassmannianChartOverIso k n S ι).inv ≫ pullback.snd _ _

instance isOpenImmersion_grassmannianChartOver (k n : ℕ) (S : Scheme.{u})
    (ι : Fin (n - k) ↪ Fin n) :
    IsOpenImmersion (grassmannianChartOver k n S ι) := by
  dsimp [grassmannianChartOver]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The base-changed standard Grassmannian chart `grassmannianChartOver` is a morphism over `S`. -/
@[reassoc (attr := simp)]
theorem grassmannianChartOver_over (k n : ℕ) (S : Scheme.{u}) (ι : Fin (n - k) ↪ Fin n) :
    grassmannianChartOver k n S ι ≫ (schemeOver.over k n S).hom = 𝔸(ChartIndex.{u} ι; S) ↘ S := by
  dsimp only [grassmannianChartOver, grassmannianChartOverIso, AffineSpace]
  rw [Category.assoc, pullback.lift_snd_assoc]
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of `grassmannianChartOver` with the projection to the integral Grassmannian. -/
@[reassoc (attr := simp)]
theorem grassmannianChartOver_toIntegral (k n : ℕ) (S : Scheme.{u}) (ι : Fin (n - k) ↪ Fin n) :
    grassmannianChartOver k n S ι ≫ schemeOver.toIntegral k n S =
      AffineSpace.toSpecMvPoly (ChartIndex.{u} ι) S ≫ Grassmannian.chart k n ι := by
  dsimp only [grassmannianChartOver, grassmannianChartOverIso, AffineSpace]
  rw [Category.assoc, pullback.lift_snd_assoc]
  exact pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The open cover of `Grassmannian.schemeOver k n S` by its standard affine-space charts over `S`. -/
def grassmannianChartOverCover (k n : ℕ) (S : Scheme.{u}) :
    (Grassmannian.schemeOver k n S).OpenCover where
  I₀ := Fin (n - k) ↪ Fin n
  X ι := 𝔸(ChartIndex.{u} ι; S)
  f ι := grassmannianChartOver k n S ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun ι => isOpenImmersion_grassmannianChartOver k n S ι⟩
    obtain ⟨ι, y, hy⟩ := exists_mem_range_chart k n (schemeOver.toIntegral k n S x)
    obtain ⟨z, -, hzx⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
    refine ⟨ι, (grassmannianChartOverIso k n S ι).hom z, ?_⟩
    have heq : (grassmannianChartOverIso k n S ι).hom ≫ grassmannianChartOver k n S ι =
        pullback.snd _ _ := by
      dsimp [grassmannianChartOver]
      rw [Iso.hom_inv_id_assoc]
    change ((grassmannianChartOverIso k n S ι).hom ≫ grassmannianChartOver k n S ι) z = x
    rw [heq]
    exact hzx

/-- Over `Spec (.of R)`, a coordinate chart `𝔸(ChartIndex ι; Spec R)` is isomorphic to
`Spec R[ChartIndex ι]`. -/
def grassmannianChartAffineIso (R : Type u) [CommRing R] (k n : ℕ) (ι : Fin (n - k) ↪ Fin n) :
    𝔸(ChartIndex.{u} ι; Spec (.of R)) ≅ Spec (.of (MvPolynomial (ChartIndex.{u} ι) R)) :=
  AffineSpace.SpecIso (ChartIndex.{u} ι) (.of R)

/-- The affine coordinate chart immersion `Spec k[ChartIndex ι] ⟶ G(m, n)_k` over `Spec k`. -/
def grassmannianChartAffine (k : Type u) [CommRing k] (m n : ℕ) (ι : Fin (n - m) ↪ Fin n) :
    Spec (.of (MvPolynomial (ChartIndex.{u} ι) k)) ⟶
      Grassmannian.schemeOver m n (Spec (.of k)) :=
  (grassmannianChartAffineIso k m n ι).inv ≫ grassmannianChartOver m n (Spec (.of k)) ι

instance isOpenImmersion_grassmannianChartAffine (k : Type u) [CommRing k] (m n : ℕ)
    (ι : Fin (n - m) ↪ Fin n) :
    IsOpenImmersion (grassmannianChartAffine k m n ι) := by
  dsimp [grassmannianChartAffine]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The affine polynomial chart `grassmannianChartAffine` lies over `Spec k`. -/
@[reassoc (attr := simp)]
theorem grassmannianChartAffine_over (k : Type u) [CommRing k] (m n : ℕ)
    (ι : Fin (n - m) ↪ Fin n) :
    grassmannianChartAffine k m n ι ≫ (schemeOver.over m n (Spec (.of k))).hom =
      Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
  dsimp [grassmannianChartAffine, grassmannianChartAffineIso]
  rw [Category.assoc, grassmannianChartOver_over]
  exact AffineSpace.SpecIso_inv_over (.of k)

/-- The finite affine open cover of `G(m, n)_k` by its `Spec k[ChartIndex ι]` charts. -/
def grassmannianChartAffineCover (k : Type u) [CommRing k] (m n : ℕ) :
    (Grassmannian.schemeOver m n (Spec (.of k))).OpenCover where
  I₀ := Fin (n - m) ↪ Fin n
  X ι := Spec (.of (MvPolynomial (ChartIndex.{u} ι) k))
  f ι := grassmannianChartAffine k m n ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun ι => isOpenImmersion_grassmannianChartAffine k m n ι⟩
    obtain ⟨ι, y, hy⟩ := (grassmannianChartOverCover m n (Spec (.of k))).exists_eq x
    refine ⟨ι, (grassmannianChartAffineIso k m n ι).hom y, ?_⟩
    have heq : (grassmannianChartAffineIso k m n ι).hom ≫ grassmannianChartAffine k m n ι =
        grassmannianChartOver m n (Spec (.of k)) ι := by
      dsimp [grassmannianChartAffine]
      rw [Iso.hom_inv_id_assoc]
    change ((grassmannianChartAffineIso k m n ι).hom ≫ grassmannianChartAffine k m n ι) y = x
    rw [heq]
    exact hy

/-- `Grassmannian.schemeOver m n (Spec k)` is Noetherian when `k` is a field. -/
instance isNoetherian_grassmannianOver (k : Type u) [Field k] (m n : ℕ) :
    IsNoetherian (Grassmannian.schemeOver m n (Spec (.of k))) := by
  have _ : Finite (grassmannianChartAffineCover k m n).I₀ := by
    dsimp only [grassmannianChartAffineCover]; infer_instance
  have _ : ∀ ι, IsAffine ((grassmannianChartAffineCover k m n).X ι) := fun _ => by
    dsimp only [grassmannianChartAffineCover]; infer_instance
  refine (isNoetherian_iff_of_finite_affine_openCover
    (𝒰 := grassmannianChartAffineCover k m n)).mpr fun ι => ?_
  change IsNoetherianRing Γ(Spec (.of (MvPolynomial (ChartIndex.{u} ι) k)), ⊤)
  let _ : IsNoetherianRing (MvPolynomial (ChartIndex.{u} ι) k) :=
    MvPolynomial.isNoetherianRing
  exact isNoetherianRing_of_ringEquiv (MvPolynomial (ChartIndex.{u} ι) k)
    (Scheme.ΓSpecIso (.of (MvPolynomial (ChartIndex.{u} ι) k))).symm.commRingCatIsoToRingEquiv

/-- `Grassmannian.schemeOver m n (Spec k)` is locally Noetherian when `k` is a field. -/
instance isLocallyNoetherian_grassmannianOver (k : Type u) [Field k] (m n : ℕ) :
    IsLocallyNoetherian (Grassmannian.schemeOver m n (Spec (.of k))) :=
  inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- `Grassmannian.schemeOver m n (Spec k)` is an integral scheme over any field `k`. -/
instance isIntegral_grassmannianOver (k : Type u) [Field k] (m n : ℕ) :
    IsIntegral (Grassmannian.schemeOver m n (Spec (.of k))) := by
  classical
  let G := Grassmannian.schemeOver m n (Spec (.of k))
  let 𝒰 := grassmannianChartAffineCover k m n
  have hred : IsReduced G := by
    have hred_stalk : ∀ x : G, _root_.IsReduced (G.presheaf.stalk x) := fun x => by
      obtain ⟨ι, y, hy⟩ := 𝒰.exists_eq x
      let f := 𝒰.f ι
      let _ : IsDomain (MvPolynomial (ChartIndex.{u} ι) k) := inferInstance
      have _ : IsIntegral (𝒰.X ι) := by
        dsimp only [𝒰, grassmannianChartAffineCover]; infer_instance
      let _ : _root_.IsReduced ((𝒰.X ι).presheaf.stalk y) :=
        isReduced_stalk_of_isReduced (𝒰.X ι) y
      let _ : IsIso (f.stalkMap y) := inferInstance
      have hst : (G.presheaf.stalk (f y)) ≃+* ((𝒰.X ι).presheaf.stalk y) :=
        (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv
      have hred_fy : _root_.IsReduced (G.presheaf.stalk (f y)) :=
        isReduced_of_injective hst.toRingHom hst.injective
      dsimp only [f] at hred_fy
      rw [← hy]
      exact hred_fy
    exact @isReduced_of_isReduced_stalk G hred_stalk
  -- Show any two charts meet at a `Spec (.of k)`-point.
  have hinter : ∀ ι₁ ι₂ : Fin (n - m) ↪ Fin n,
      ((Set.range (𝒰.f ι₁)) ∩ (Set.range (𝒰.f ι₂))).Nonempty := by
    intro ι₁ ι₂
    let r := n - m
    let S₁ : Finset (Fin n) := Finset.univ.image ι₁
    let S₂ : Finset (Fin n) := Finset.univ.image ι₂
    let A := {i : Fin r // ι₁ i ∉ Set.range ι₂}
    let B := {j : Fin r // ι₂ j ∉ Set.range ι₁}
    have hcard_eq : Fintype.card A = Fintype.card B := by
      have hA : Fintype.card A = S₁.card - (S₁ ∩ S₂).card := by
        have hsub : Finset.univ.filter (fun i : Fin r => ι₁ i ∉ Set.range ι₂) =
            (Finset.univ.filter (fun i : Fin r => ι₁ i ∈ S₁ \ S₂)) := by
          ext i; simp [S₁, S₂, Set.mem_range]
        rw [Fintype.card_subtype]
        have hinj : Function.Injective ι₁ := ι₁.injective
        have himg : (Finset.univ.filter (fun i : Fin r => ι₁ i ∉ Set.range ι₂)).image ι₁ =
            S₁ \ S₂ := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff, S₁, S₂, Set.mem_range]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨⟨i, rfl⟩, fun ⟨j, hj⟩ => hi ⟨j, hj⟩⟩
          · rintro ⟨⟨i, rfl⟩, hnot⟩
            exact ⟨i, fun ⟨j, hj⟩ => hnot ⟨j, hj⟩, rfl⟩
        rw [← Finset.card_image_of_injective _ hinj, himg, Finset.card_sdiff]
        simp [Finset.inter_comm]
      have hB : Fintype.card B = S₂.card - (S₁ ∩ S₂).card := by
        rw [Fintype.card_subtype]
        have hinj : Function.Injective ι₂ := ι₂.injective
        have himg : (Finset.univ.filter (fun j : Fin r => ι₂ j ∉ Set.range ι₁)).image ι₂ =
            S₂ \ S₁ := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff, S₁, S₂, Set.mem_range]
          constructor
          · rintro ⟨j, hj, rfl⟩
            exact ⟨⟨j, rfl⟩, fun ⟨i, hi⟩ => hj ⟨i, hi⟩⟩
          · rintro ⟨⟨j, rfl⟩, hnot⟩
            exact ⟨j, fun ⟨i, hi⟩ => hnot ⟨i, hi⟩, rfl⟩
        rw [← Finset.card_image_of_injective _ hinj, himg, Finset.card_sdiff]
      have hS12 : S₁.card = r := by
        simpa [S₁] using Finset.card_image_of_injective Finset.univ ι₁.injective
      have hS21 : S₂.card = r := by
        simpa [S₂] using Finset.card_image_of_injective Finset.univ ι₂.injective
      rw [hA, hB, hS12, hS21]
    let σ : A ≃ B := Fintype.equivFinOfCardEq hcard_eq |>.trans (Fintype.equivFinOfCardEq rfl).symm
    let matchJ : Fin r → Fin r := fun i =>
      if h : ι₁ i ∈ Set.range ι₂ then (Equiv.ofInjective ι₂ ι₂.injective).symm ⟨ι₁ i, h⟩
      else (σ ⟨i, h⟩).1
    have hmatch_inj : Function.Injective matchJ := by
      intro i₁ i₂ heq
      dsimp [matchJ] at heq
      by_cases h1 : ι₁ i₁ ∈ Set.range ι₂ <;> by_cases h2 : ι₁ i₂ ∈ Set.range ι₂
      · simp only [dite_eq_left h1, dite_eq_left h2] at heq
        have := congrArg ι₂ heq
        rw [Equiv.apply_ofInjective_symm ι₂.injective,
          Equiv.apply_ofInjective_symm ι₂.injective] at this
        exact ι₁.injective this
      · simp only [dite_eq_left h1, dite_eq_right h2] at heq
        have hmem : ι₂ (σ ⟨i₂, h2⟩).1 ∈ Set.range ι₁ := by
          have := congrArg ι₂ heq
          rw [Equiv.apply_ofInjective_symm ι₂.injective] at this
          exact ⟨i₁, this⟩
        exact absurd hmem (σ ⟨i₂, h2⟩).2
      · simp only [dite_eq_right h1, dite_eq_left h2] at heq
        have hmem : ι₂ (σ ⟨i₁, h1⟩).1 ∈ Set.range ι₁ := by
          have := congrArg ι₂ heq
          rw [Equiv.apply_ofInjective_symm ι₂.injective] at this
          exact ⟨i₂, this.symm⟩
        exact absurd hmem (σ ⟨i₁, h1⟩).2
      · simp only [dite_eq_right h1, dite_eq_right h2] at heq
        have := σ.injective (Subtype.ext heq)
        exact congrArg Subtype.val this
    let eMatch : Fin r ≃ Fin r :=
      Equiv.ofBijective matchJ ((Fintype.bijective_iff_injective_and_card matchJ).mpr
        ⟨hmatch_inj, rfl⟩)
    let M₀ : Matrix (Fin r) (Fin n) (ULift.{u} ℤ) :=
      Matrix.of fun i c => if c = ι₁ i ∨ c = ι₂ (eMatch i) then 1 else 0
    have hM1 : M₀.submatrix id ι₁ = 1 := by
      ext i i'
      simp only [M₀, Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.one_apply]
      by_cases hii : i = i'
      · subst hii; simp
      · have hne1 : ι₁ i' ≠ ι₁ i := fun h => hii (ι₁.injective h).symm
        have hne2 : ι₁ i' ≠ ι₂ (eMatch i) := by
          change ι₁ i' ≠ ι₂ (matchJ i)
          dsimp [matchJ]
          split_ifs with h
          · rw [Equiv.apply_ofInjective_symm ι₂.injective]
            exact hne1
          · exact fun eq => (σ ⟨i, h⟩).2 ⟨i', eq⟩
        simp [hne1, hne2]
        rw [ite_eq_right hii]
        rfl
    have hM2_eq : M₀.submatrix id ι₂ = Matrix.of fun i j => if eMatch i = j then 1 else 0 := by
      ext i j
      simp only [M₀, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
      by_cases hij : eMatch i = j
      · subst hij; simp
      · have hne2 : ι₂ j ≠ ι₂ (eMatch i) := fun h => hij (ι₂.injective h).symm
        have hne1 : ι₂ j ≠ ι₁ i := by
          change matchJ i ≠ j at hij
          dsimp [matchJ] at hij
          split_ifs at hij with h
          · intro eq
            apply hij
            apply ι₂.injective
            rw [Equiv.apply_ofInjective_symm ι₂.injective]
            exact eq.symm
          · intro eq
            exact h ⟨j, eq⟩
        simp [hne1, hne2, hij]
    let M₂_inv : Matrix (Fin r) (Fin r) (ULift.{u} ℤ) :=
      Matrix.of fun j i => if eMatch i = j then 1 else 0
    have hM2_mul : (M₀.submatrix id ι₂) * M₂_inv = 1 := by
      ext i i'
      rw [hM2_eq, Matrix.mul_apply, Matrix.one_apply]
      simp [M₂_inv, eMatch.injective.eq_iff, @eq_comm _ i i']
    have hM2_det_unit : IsUnit (M₀.submatrix id ι₂).det := by
      have hdet := congrArg Matrix.det hM2_mul
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
    let φ : ULift.{u} ℤ →+* Γ(Spec (.of k), ⊤) :=
      (Int.castRingHom Γ(Spec (.of k), ⊤)).comp ULift.ringEquiv.toRingHom
    let v₀ : ChartIndex.{u} ι₁ → Γ(Spec (.of k), ⊤) := fun a =>
      φ (M₀ a.down.2 a.down.1.1)
    let p₁ : Spec (.of k) ⟶ grassmannianChartDomain m n ι₁ :=
      (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι₁)).symm v₀
    have hchart1 : chartMatrix ι₁ (AffineSpace.toSpecMvPolyIntEquiv _ p₁) = M₀.map φ := by
      ext i j
      by_cases hj : j ∈ Set.range ι₁
      · obtain ⟨i', rfl⟩ := hj
        rw [chartMatrix_apply_self]
        have h1 : (M₀.map φ).submatrix id ι₁ i i' = (if i = i' then 1 else 0) := by
          have := congrArg (fun M : Matrix (Fin r) (Fin r) (ULift.{u} ℤ) => (M.map φ) i i') hM1
          simpa [Matrix.map_apply, Matrix.one_apply] using this
        simpa [Matrix.submatrix_apply, id_eq] using h1.symm
      · rw [chartMatrix_apply_of_notMem ι₁ _ i hj]
        dsimp only [p₁]
        rw [Equiv.apply_symm_apply]
        rfl
    have hdet_k : IsUnit
        ((chartMatrix ι₁ (AffineSpace.toSpecMvPolyIntEquiv _ p₁)).submatrix id ι₂).det := by
      rw [hchart1]
      have hmap : ((M₀.map φ).submatrix id ι₂) = (M₀.submatrix id ι₂).map φ := rfl
      rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hM2_det_unit.map φ
    obtain ⟨p₂, hp₂⟩ := exists_comp_chart_eq_of_isUnit_det p₁ hdet_k
    let z₁ : Spec (.of k) ⟶ 𝔸(ChartIndex.{u} ι₁; Spec (.of k)) :=
      pullback.lift (𝟙 (Spec (.of k))) p₁ (by rw [Category.id_comp, terminal.comp_from])
    let z₂ : Spec (.of k) ⟶ 𝔸(ChartIndex.{u} ι₂; Spec (.of k)) :=
      pullback.lift (𝟙 (Spec (.of k))) p₂ (by rw [Category.id_comp, terminal.comp_from])
    have hsame : z₁ ≫ grassmannianChartOver m n (Spec (.of k)) ι₁ =
        z₂ ≫ grassmannianChartOver m n (Spec (.of k)) ι₂ := by
      dsimp only [AffineSpace] at z₁ z₂ ⊢
      apply pullback.hom_ext
      · change z₁ ≫ grassmannianChartOver m n (Spec (.of k)) ι₁ ≫
            (schemeOver.over m n (Spec (.of k))).hom =
          z₂ ≫ grassmannianChartOver m n (Spec (.of k)) ι₂ ≫
            (schemeOver.over m n (Spec (.of k))).hom
        rw [grassmannianChartOver_over, grassmannianChartOver_over]
        change z₁ ≫ pullback.fst _ _ = z₂ ≫ pullback.fst _ _
        rw [pullback.lift_fst, pullback.lift_fst]
      · change z₁ ≫ (grassmannianChartOver m n (Spec (.of k)) ι₁ ≫ schemeOver.toIntegral m n _) =
          z₂ ≫ (grassmannianChartOver m n (Spec (.of k)) ι₂ ≫ schemeOver.toIntegral m n _)
        rw [grassmannianChartOver_toIntegral, grassmannianChartOver_toIntegral,
          ← Category.assoc, ← Category.assoc]
        have hz1 : z₁ ≫ AffineSpace.toSpecMvPoly (ChartIndex.{u} ι₁) (Spec (.of k)) = p₁ :=
          pullback.lift_snd _ _ _
        have hz2 : z₂ ≫ AffineSpace.toSpecMvPoly (ChartIndex.{u} ι₂) (Spec (.of k)) = p₂ :=
          pullback.lift_snd _ _ _
        rw [hz1, hz2, hp₂]
    let x₁ := z₁ ≫ (grassmannianChartAffineIso k m n ι₁).hom
    let x₂ := z₂ ≫ (grassmannianChartAffineIso k m n ι₂).hom
    refine ⟨(z₁ ≫ grassmannianChartOver m n (Spec (.of k)) ι₁) default, ?_, ?_⟩
    · refine ⟨x₁ default, ?_⟩
      change (x₁ ≫ 𝒰.f ι₁) default = _
      have hcomp1 : x₁ ≫ 𝒰.f ι₁ = z₁ ≫ grassmannianChartOver m n (Spec (.of k)) ι₁ := by
        dsimp [𝒰, grassmannianChartAffineCover, grassmannianChartAffine, x₁]
        rw [Category.assoc, Iso.hom_inv_id_assoc]
      rw [hcomp1]
    · refine ⟨x₂ default, ?_⟩
      change (x₂ ≫ 𝒰.f ι₂) default = _
      have hcomp2 : x₂ ≫ 𝒰.f ι₂ = z₂ ≫ grassmannianChartOver m n (Spec (.of k)) ι₂ := by
        dsimp [𝒰, grassmannianChartAffineCover, grassmannianChartAffine, x₂]
        rw [Category.assoc, Iso.hom_inv_id_assoc]
      rw [hcomp2, hsame]
  have hirr_chart : ∀ ι : Fin (n - m) ↪ Fin n, IsIrreducible (Set.range (𝒰.f ι)) := by
    intro ι
    let _ : IsDomain (MvPolynomial (ChartIndex.{u} ι) k) := inferInstance
    have _ : IsIntegral (𝒰.X ι) := by
      dsimp only [𝒰, grassmannianChartAffineCover]; infer_instance
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (𝒰.X ι)).image _ (𝒰.f ι).continuous.continuousOn
  have hne_emb : Nonempty (Fin (n - m) ↪ Fin n) :=
    ⟨⟨Fin.castLE (Nat.sub_le n m), fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩⟩
  have hne : Nonempty G := by
    obtain ⟨ι₀⟩ := hne_emb
    let _ : IsDomain (MvPolynomial (ChartIndex.{u} ι₀) k) := inferInstance
    have _ : IsIntegral (𝒰.X ι₀) := by
      dsimp only [𝒰, grassmannianChartAffineCover]; infer_instance
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (𝒰.X ι₀))
    exact ⟨(𝒰.f ι₀) x₀⟩
  have hpre : PreirreducibleSpace G := by
    refine PreirreducibleSpace.of_forall_nonempty_inter ?_
    intro U V hU hV hUne hVne
    obtain ⟨u, hu⟩ := hUne
    obtain ⟨v, hv⟩ := hVne
    obtain ⟨ι₁, u', rfl⟩ := 𝒰.exists_eq u
    obtain ⟨ι₂, v', rfl⟩ := 𝒰.exists_eq v
    obtain ⟨w, hw1, hw2⟩ := hinter ι₁ ι₂
    have hpre1 : IsPreirreducible (Set.range (𝒰.f ι₁)) := (hirr_chart ι₁).isPreirreducible
    have hpre2 : IsPreirreducible (Set.range (𝒰.f ι₂)) := (hirr_chart ι₂).isPreirreducible
    have hO1 : IsOpen (Set.range (𝒰.f ι₁)) := (𝒰.f ι₁).isOpenEmbedding.isOpen_range
    have hO2 : IsOpen (Set.range (𝒰.f ι₂)) := (𝒰.f ι₂).isOpenEmbedding.isOpen_range
    obtain ⟨x, hx1, hxU, hx2⟩ := hpre1 U (Set.range (𝒰.f ι₂)) hU hO2
      ⟨(𝒰.f ι₁) u', Set.mem_range_self _, hu⟩
      ⟨w, hw1, hw2⟩
    obtain ⟨y, hy2, hyU, hyV⟩ := hpre2 U V hU hV
      ⟨x, hx2, hxU⟩
      ⟨(𝒰.f ι₂) v', Set.mem_range_self _, hv⟩
    exact ⟨y, hyU, hyV⟩
  have _ : IrreducibleSpace G := { toPreirreducibleSpace := hpre, toNonempty := hne }
  exact isIntegral_of_irreducibleSpace_of_isReduced G

/-! ### Grassmannian duality `G(k, n) ≅ G(n - k, n)` -/

/-- Canonical bijection between `{j : Fin n // j ∉ Set.range ι}` and `Fin (n - (n - k))`. -/
def dualComplEquiv {k n : ℕ} (ι : Fin (n - k) ↪ Fin n) :
    Fin (n - (n - k)) ≃ {j : Fin n // j ∉ Set.range ι} := by
  classical
  have hcard : Fintype.card {j : Fin n // j ∉ Set.range ι} = n - (n - k) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective ι.injective,
      Fintype.card_fin]
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- The complementary coordinate embedding `Fin (n - (n - k)) ↪ Fin n` of `ι`. -/
def dualEmb {k n : ℕ} (ι : Fin (n - k) ↪ Fin n) : Fin (n - (n - k)) ↪ Fin n where
  toFun r := (dualComplEquiv ι r).1
  inj' _ _ h := (dualComplEquiv ι).injective (Subtype.ext h)

@[simp]
theorem range_dualEmb {k n : ℕ} (ι : Fin (n - k) ↪ Fin n) :
    Set.range (dualEmb ι) = (Set.range ι)ᶜ := by
  ext j
  simp only [Set.mem_range, dualEmb, Set.mem_compl_iff]
  constructor
  · rintro ⟨r, rfl⟩
    exact (dualComplEquiv ι r).2
  · intro hj
    refine ⟨(dualComplEquiv ι).symm ⟨j, hj⟩, ?_⟩
    exact congrArg Subtype.val ((dualComplEquiv ι).apply_symm_apply ⟨j, hj⟩)

/-- The negated-transpose chart coordinates on `dualEmb ι` associated to coordinates `v` on `ι`. -/
def dualCoords {k n : ℕ} {R : Type*} [Ring R] (ι : Fin (n - k) ↪ Fin n)
    (v : ChartIndex.{u} ι → R) : ChartIndex.{u} (dualEmb ι) → R := by
  classical
  intro a
  have hj_mem : a.down.1.1 ∈ Set.range ι := by
    by_contra hnot
    exact a.down.1.2 ((Set.ext_iff.mp (range_dualEmb ι) a.down.1.1).mpr hnot)
  let i : Fin (n - k) := (Equiv.ofInjective ι ι.injective).symm ⟨a.down.1.1, hj_mem⟩
  exact -v (ULift.up (dualComplEquiv ι a.down.2, i))

/-- Functoriality of `dualCoords` under ring homomorphisms. -/
theorem dualCoords_map {k n : ℕ} {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (ι : Fin (n - k) ↪ Fin n) (v : ChartIndex.{u} ι → R) :
    dualCoords ι (fun b => φ (v b)) = fun a => φ (dualCoords ι v a) := by
  funext a
  simp [dualCoords]

/-- Orthogonality of a Grassmannian chart matrix and its dual-coordinate chart matrix. -/
theorem chartMatrix_mul_dual_transpose_eq_zero {k n : ℕ} {R : Type*} [CommRing R]
    (ι : Fin (n - k) ↪ Fin n) (v : ChartIndex.{u} ι → R) :
    chartMatrix ι v * (chartMatrix (dualEmb ι) (dualCoords ι v)).transpose = 0 := by
  classical
  ext i r
  rw [Matrix.mul_apply, Matrix.zero_apply]
  let eSplit : (Fin (n - k) ⊕ Fin (n - (n - k))) ≃ Fin n :=
    { toFun := Sum.elim ι (dualEmb ι)
      invFun := fun j =>
        if h : j ∈ Set.range ι then Sum.inl ((Equiv.ofInjective ι ι.injective).symm ⟨j, h⟩)
        else Sum.inr ((dualComplEquiv ι).symm ⟨j, h⟩)
      left_inv := by
        rintro (i' | r')
        · simp
        · have hnot : dualEmb ι r' ∉ Set.range ι := (dualComplEquiv ι r').2
          dsimp only
          split_ifs with h
          · simp only [Sum.elim_inr] at h
            exact absurd h hnot
          · exact congrArg Sum.inr ((Equiv.symm_apply_eq (dualComplEquiv ι)).mpr
              (Subtype.ext (by simp only [Sum.elim_inr]; rfl)))
      right_inv := by
        intro j
        by_cases h : j ∈ Set.range ι
        · simp only [dite_eq_left h, Sum.elim_inl]
          exact Equiv.apply_ofInjective_symm ι.injective ⟨j, h⟩
        · simp only [dite_eq_right h, Sum.elim_inr]
          exact congrArg Subtype.val ((dualComplEquiv ι).apply_symm_apply ⟨j, h⟩) }
  rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
  have hL : (∑ i' : Fin (n - k), chartMatrix ι v i (eSplit (Sum.inl i')) *
      (chartMatrix (dualEmb ι) (dualCoords ι v)).transpose (eSplit (Sum.inl i')) r) =
      -v (ULift.up (dualComplEquiv ι r, i)) := by
    simp only [eSplit, Equiv.coe_fn_mk, Sum.elim_inl, Matrix.transpose_apply]
    rw [Finset.sum_eq_single i]
    · rw [chartMatrix_apply_self, ite_eq_left rfl, one_mul]
      have hnot : ι i ∉ Set.range (dualEmb ι) := by
        rw [range_dualEmb, Set.mem_compl_iff, not_not]
        exact Set.mem_range_self i
      rw [chartMatrix_apply_of_notMem (dualEmb ι) _ r hnot]
      dsimp [dualCoords]
      simp
    · intro i' _ hi'
      rw [chartMatrix_apply_self, ite_eq_right (Ne.symm hi'), zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hR : (∑ r' : Fin (n - (n - k)), chartMatrix ι v i (eSplit (Sum.inr r')) *
      (chartMatrix (dualEmb ι) (dualCoords ι v)).transpose (eSplit (Sum.inr r')) r) =
      v (ULift.up (dualComplEquiv ι r, i)) := by
    simp only [eSplit, Equiv.coe_fn_mk, Sum.elim_inr, Matrix.transpose_apply]
    rw [Finset.sum_eq_single r]
    · rw [chartMatrix_apply_self (dualEmb ι), ite_eq_left rfl, mul_one]
      have hnot : dualEmb ι r ∉ Set.range ι := (dualComplEquiv ι r).2
      rw [chartMatrix_apply_of_notMem ι _ i hnot]
      rfl
    · intro r' _ hr'
      rw [chartMatrix_apply_self (dualEmb ι), ite_eq_right hr'.symm, mul_zero]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  rw [hL, hR, neg_add_cancel]

/-- Any matrix orthogonal to `chartMatrix ι v` factors uniquely through `chartMatrix (dualEmb ι) (dualCoords ι v)`. -/
theorem matrix_eq_submatrix_mul_chartMatrix_dual {k n : ℕ} {R : Type*} [CommRing R]
    (ι : Fin (n - k) ↪ Fin n) (v : ChartIndex.{u} ι → R)
    (M : Matrix (Fin (n - (n - k))) (Fin n) R)
    (hperp : chartMatrix ι v * M.transpose = 0) :
    M = (M.submatrix id (dualEmb ι)) * chartMatrix (dualEmb ι) (dualCoords ι v) := by
  classical
  ext r j
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ Set.range (dualEmb ι)
  · obtain ⟨r', rfl⟩ := hj
    rw [Finset.sum_eq_single r']
    · rw [chartMatrix_apply_self, ite_eq_left rfl, mul_one, Matrix.submatrix_apply, id_eq]
    · intro s _ hs
      rw [chartMatrix_apply_self, ite_eq_right hs, mul_zero]
    · intro hr'; exact (hr' (Finset.mem_univ r')).elim
  · have hj_in : j ∈ Set.range ι := by
      rw [range_dualEmb] at hj
      simpa using hj
    obtain ⟨i, rfl⟩ := hj_in
    have hdot := congrArg (fun N : Matrix (Fin (n - k)) (Fin (n - (n - k))) R => N i r) hperp
    rw [Matrix.mul_apply, Matrix.zero_apply] at hdot
    let eSplit : (Fin (n - k) ⊕ Fin (n - (n - k))) ≃ Fin n :=
      { toFun := Sum.elim ι (dualEmb ι)
        invFun := fun c =>
          if h : c ∈ Set.range ι then Sum.inl ((Equiv.ofInjective ι ι.injective).symm ⟨c, h⟩)
          else Sum.inr ((dualComplEquiv ι).symm ⟨c, h⟩)
        left_inv := by
          rintro (i' | r')
          · simp
          · have hnot : dualEmb ι r' ∉ Set.range ι := (dualComplEquiv ι r').2
            dsimp only
            split_ifs with h
            · simp only [Sum.elim_inr] at h
              exact absurd h hnot
            · exact congrArg Sum.inr ((Equiv.symm_apply_eq (dualComplEquiv ι)).mpr
                (Subtype.ext (by simp only [Sum.elim_inr]; rfl)))
        right_inv := by
          intro c
          by_cases h : c ∈ Set.range ι
          · simp only [dite_eq_left h, Sum.elim_inl]
            exact Equiv.apply_ofInjective_symm ι.injective ⟨c, h⟩
          · simp only [dite_eq_right h, Sum.elim_inr]
            exact congrArg Subtype.val ((dualComplEquiv ι).apply_symm_apply ⟨c, h⟩) }
    rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type] at hdot
    have hL : (∑ i' : Fin (n - k), chartMatrix ι v i (eSplit (Sum.inl i')) *
        M.transpose (eSplit (Sum.inl i')) r) = M r (ι i) := by
      simp only [eSplit, Equiv.coe_fn_mk, Sum.elim_inl, Matrix.transpose_apply]
      rw [Finset.sum_eq_single i]
      · rw [chartMatrix_apply_self, ite_eq_left rfl, one_mul]
      · intro i' _ hi'
        rw [chartMatrix_apply_self, ite_eq_right (Ne.symm hi'), zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hR : (∑ s : Fin (n - (n - k)), chartMatrix ι v i (eSplit (Sum.inr s)) *
        M.transpose (eSplit (Sum.inr s)) r) =
        -∑ s : Fin (n - (n - k)), (M.submatrix id (dualEmb ι)) r s *
          chartMatrix (dualEmb ι) (dualCoords ι v) s (ι i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [eSplit, Equiv.coe_fn_mk, Sum.elim_inr, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq]
      have hs_not : dualEmb ι s ∉ Set.range ι := (dualComplEquiv ι s).2
      rw [chartMatrix_apply_of_notMem ι _ i hs_not,
        chartMatrix_apply_of_notMem (dualEmb ι) _ s hj]
      dsimp [dualCoords]
      have hsymm : (Equiv.ofInjective ι ι.injective).symm
          ⟨ι i, (by rw [range_dualEmb, Set.mem_compl_iff, not_not] at hj; exact hj)⟩ = i :=
        Equiv.ofInjective_symm_apply ι.injective i
      have hsub : (⟨dualEmb ι s, hs_not⟩ : {j // j ∉ Set.range ι}) = dualComplEquiv ι s :=
        Subtype.ext rfl
      rw [hsymm, hsub]
      ring
    rw [hL, hR] at hdot
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hdot)

/-- The chart-level duality morphism `Spec ℤ[ChartIndex ι] ⟶ Spec ℤ[ChartIndex (dualEmb ι)]`. -/
def chartDualHom {k n : ℕ} (ι : Fin (n - k) ↪ Fin n) :
    grassmannianChartDomain k n ι ⟶ grassmannianChartDomain (n - k) n (dualEmb ι) :=
  (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} (dualEmb ι))).symm
    (dualCoords ι (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι)
      (𝟙 (grassmannianChartDomain k n ι))))

set_option backward.isDefEq.respectTransparency false in
/-- Action of `chartDualHom ι` on affine chart coordinates is `dualCoords ι`. -/
theorem toSpecMvPolyIntEquiv_comp_chartDualHom {T : Scheme.{u}} {k n : ℕ}
    (ι : Fin (n - k) ↪ Fin n) (f : T ⟶ grassmannianChartDomain k n ι) :
    AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} (dualEmb ι)) (f ≫ chartDualHom ι) =
      dualCoords ι (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι) f) := by
  dsimp only [grassmannianChartDomain] at f ⊢
  have h1 : ∀ b : ChartIndex.{u} ι,
      f.appTop (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι)
        (𝟙 (Spec (.of (MvPolynomial (ChartIndex.{u} ι) (ULift.{u} ℤ))))) b) =
        AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι) f b := by
    intro b
    rw [← AffineSpace.toSpecMvPolyIntEquiv_comp, Category.comp_id]
  funext a
  rw [AffineSpace.toSpecMvPolyIntEquiv_comp]
  dsimp only [chartDualHom, grassmannianChartDomain]
  rw [Equiv.apply_symm_apply]
  have hmap := congrFun (dualCoords_map f.appTop.hom ι
    (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι)
      (𝟙 (Spec (.of (MvPolynomial (ChartIndex.{u} ι) (ULift.{u} ℤ))))))) a
  rw [← hmap, funext h1]

set_option backward.isDefEq.respectTransparency false in
/-- Gluing compatibility of `chartDualHom` on chart overlaps `ι₁`, `ι₂`. -/
theorem chartDualHom_compat {T : Scheme.{u}} {k n : ℕ} {ι₁ ι₂ : Fin (n - k) ↪ Fin n}
    (g : T ⟶ grassmannianChartDomain k n ι₁) (h : T ⟶ grassmannianChartDomain k n ι₂)
    (hgh : g ≫ Grassmannian.chart k n ι₁ = h ≫ Grassmannian.chart k n ι₂) :
    (g ≫ chartDualHom ι₁) ≫ Grassmannian.chart (n - k) n (dualEmb ι₁) =
      (h ≫ chartDualHom ι₂) ≫ Grassmannian.chart (n - k) n (dualEmb ι₂) := by
  dsimp only [grassmannianChartDomain] at *
  obtain ⟨E, hE, hME⟩ := exists_isUnit_det_chartMatrix_eq_mul g h hgh
  obtain ⟨E_inv, hE_inv⟩ := ((Matrix.isUnit_iff_isUnit_det E).mpr hE).exists_left_inv
  let v₁ := AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι₁) g
  let v₂ := AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι₂) h
  let M₁ := chartMatrix ι₁ v₁
  let M₂ := chartMatrix ι₂ v₂
  let D₁ := chartMatrix (dualEmb ι₁) (dualCoords ι₁ v₁)
  let D₂ := chartMatrix (dualEmb ι₂) (dualCoords ι₂ v₂)
  change M₁ = E * M₂ at hME
  have h11 : M₁ * D₁.transpose = 0 := chartMatrix_mul_dual_transpose_eq_zero ι₁ v₁
  have h22 : M₂ * D₂.transpose = 0 := chartMatrix_mul_dual_transpose_eq_zero ι₂ v₂
  have h12 : M₁ * D₂.transpose = 0 := by
    rw [hME, Matrix.mul_assoc, h22, Matrix.mul_zero]
  have h21 : M₂ * D₁.transpose = 0 := by
    have hM2E : M₂ = E_inv * M₁ := by
      rw [hME, ← Matrix.mul_assoc, hE_inv, Matrix.one_mul]
    rw [hM2E, Matrix.mul_assoc, h11, Matrix.mul_zero]
  let B₁ := D₂.submatrix id (dualEmb ι₁)
  let B₂ := D₁.submatrix id (dualEmb ι₂)
  have hD2_eq : D₂ = B₁ * D₁ := matrix_eq_submatrix_mul_chartMatrix_dual ι₁ v₁ D₂ h12
  have hD1_eq : D₁ = B₂ * D₂ := matrix_eq_submatrix_mul_chartMatrix_dual ι₂ v₂ D₁ h21
  have hB12 : B₁ * B₂ = 1 := by
    have hsub := congrArg (fun M : Matrix (Fin (n - (n - k))) (Fin n) Γ(T, ⊤) =>
      M.submatrix id (dualEmb ι₂)) (hD2_eq.trans (congrArg (B₁ * ·) hD1_eq))
    have hD2_id : D₂.submatrix id (dualEmb ι₂) = 1 := by
      ext a b; simp [D₂, chartMatrix_apply_self, Matrix.one_apply]
    have hmul_sub : ((B₁ * B₂) * D₂).submatrix id (dualEmb ι₂) =
        (B₁ * B₂) * (D₂.submatrix id (dualEmb ι₂)) := rfl
    rw [← Matrix.mul_assoc, hmul_sub, hD2_id, Matrix.mul_one] at hsub
    exact hsub.symm
  have hB21 : B₂ * B₁ = 1 := by
    have hsub := congrArg (fun M : Matrix (Fin (n - (n - k))) (Fin n) Γ(T, ⊤) =>
      M.submatrix id (dualEmb ι₁)) (hD1_eq.trans (congrArg (B₂ * ·) hD2_eq))
    have hD1_id : D₁.submatrix id (dualEmb ι₁) = 1 := by
      ext a b; simp [D₁, chartMatrix_apply_self, Matrix.one_apply]
    have hmul_sub : ((B₂ * B₁) * D₁).submatrix id (dualEmb ι₁) =
        (B₂ * B₁) * (D₁.submatrix id (dualEmb ι₁)) := rfl
    rw [← Matrix.mul_assoc, hmul_sub, hD1_id, Matrix.mul_one] at hsub
    exact hsub.symm
  have hB1_det : IsUnit B₁.det := by
    have hdet := congrArg Matrix.det hB12
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  have hdet' : IsUnit
      ((chartMatrix (dualEmb ι₂) (AffineSpace.toSpecMvPolyIntEquiv _ (h ≫ chartDualHom ι₂))).submatrix
        id (dualEmb ι₁)).det := by
    rw [toSpecMvPolyIntEquiv_comp_chartDualHom]
    exact hB1_det
  obtain ⟨g', hg'⟩ := exists_comp_chart_eq_of_isUnit_det (h ≫ chartDualHom ι₂) hdet'
  obtain ⟨E', -, hME'⟩ := exists_isUnit_det_chartMatrix_eq_mul g' (h ≫ chartDualHom ι₂) hg'
  rw [toSpecMvPolyIntEquiv_comp_chartDualHom] at hME'
  have hE'_eq : E' = B₂ := by
    have hsub := congrArg (fun M : Matrix (Fin (n - (n - k))) (Fin n) Γ(T, ⊤) =>
      M.submatrix id (dualEmb ι₁)) hME'
    have hMg_id : (chartMatrix (dualEmb ι₁)
        (AffineSpace.toSpecMvPolyIntEquiv _ g')).submatrix id (dualEmb ι₁) = 1 := by
      ext a b; simp [chartMatrix_apply_self, Matrix.one_apply]
    have hmul_sub : (E' * D₂).submatrix id (dualEmb ι₁) = E' * (D₂.submatrix id (dualEmb ι₁)) :=
      rfl
    rw [hMg_id, hmul_sub] at hsub
    have := congrArg (· * B₂) hsub
    rw [Matrix.one_mul, Matrix.mul_assoc] at this
    change B₂ = E' * (B₁ * B₂) at this
    rw [hB12, Matrix.mul_one] at this
    exact this.symm
  have hcoords_eq : AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} (dualEmb ι₁)) g' =
      AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} (dualEmb ι₁)) (g ≫ chartDualHom ι₁) := by
    funext ⟨⟨j, hj⟩, r⟩
    rw [toSpecMvPolyIntEquiv_comp_chartDualHom]
    have hmat := congrArg (fun M : Matrix (Fin (n - (n - k))) (Fin n) Γ(T, ⊤) => M r j)
      (hME'.trans (by rw [hE'_eq, ← hD1_eq]))
    change (chartMatrix (dualEmb ι₁) (AffineSpace.toSpecMvPolyIntEquiv _ g')) r j = D₁ r j at hmat
    dsimp only [D₁, v₁] at hmat
    rw [chartMatrix_apply_of_notMem _ _ r hj, chartMatrix_apply_of_notMem _ _ r hj] at hmat
    exact hmat
  have hg'_eq : g' = g ≫ chartDualHom ι₁ :=
    (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} (dualEmb ι₁))).injective hcoords_eq
  rw [← hg'_eq]
  exact hg'

/-- The Grassmannian duality morphism `G(k, n) ⟶ G(n - k, n)` over `Spec ℤ`. -/
def grassmannianDualHom (k n : ℕ) :
    Grassmannian.scheme.{u} k n ⟶ Grassmannian.scheme.{u} (n - k) n :=
  (grassmannianChartCover k n).glueMorphisms
    (fun ι => chartDualHom ι ≫ Grassmannian.chart (n - k) n (dualEmb ι))
    fun i j => by
      dsimp only [grassmannianChartCover] at i j ⊢
      rw [← Category.assoc, ← Category.assoc]
      exact chartDualHom_compat (pullback.fst _ _) (pullback.snd _ _) pullback.condition

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of `grassmannianDualHom k n ≫ grassmannianDualHom (n - k) n` with `eqToHom`. -/
theorem grassmannianDualHom_comp_eq {k n : ℕ} (hk : k ≤ n) :
    grassmannianDualHom k n ≫ grassmannianDualHom (n - k) n ≫
      eqToHom (congrArg (fun a => Grassmannian.scheme.{u} a n) (Nat.sub_sub_self hk)) =
      𝟙 (Grassmannian.scheme.{u} k n) := by
  refine (grassmannianChartCover k n).hom_ext _ _ fun ι => ?_
  dsimp only [grassmannianChartCover] at ι
  rw [Category.comp_id]
  change Grassmannian.chart k n ι ≫ grassmannianDualHom k n ≫ grassmannianDualHom (n - k) n ≫
      eqToHom (congrArg (fun a => Grassmannian.scheme.{u} a n) (Nat.sub_sub_self hk)) =
    Grassmannian.chart k n ι
  have h1 : Grassmannian.chart k n ι ≫ grassmannianDualHom k n =
      chartDualHom ι ≫ Grassmannian.chart (n - k) n (dualEmb ι) :=
    (grassmannianChartCover k n).ι_glueMorphisms _ _ ι
  have h2 : Grassmannian.chart (n - k) n (dualEmb ι) ≫ grassmannianDualHom (n - k) n =
      chartDualHom (dualEmb ι) ≫ Grassmannian.chart (n - (n - k)) n (dualEmb (dualEmb ι)) :=
    (grassmannianChartCover (n - k) n).ι_glueMorphisms _ _ (dualEmb ι)
  rw [← Category.assoc, h1, Category.assoc,
    ← Category.assoc (Grassmannian.chart (n - k) n (dualEmb ι)), h2, Category.assoc,
    ← Category.assoc]
  -- Reduce `eqToHom` by generalizing `b := n - (n - k)` along `hb : b = k`.
  have aux : ∀ {b : ℕ} (hb : b = k) (κ : Fin (n - b) ↪ Fin n)
      (f : grassmannianChartDomain k n ι ⟶ grassmannianChartDomain b n κ),
      Set.range κ = Set.range ι →
      (chartMatrix ι (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι) (𝟙 _)) *
          (chartMatrix (dualEmb ι) (dualCoords ι
            (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι) (𝟙 _)))).transpose = 0 →
        chartMatrix (dualEmb ι) (dualCoords ι
            (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι) (𝟙 _))) *
          (chartMatrix κ (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} κ) f)).transpose = 0) →
      f ≫ Grassmannian.chart b n κ ≫
        eqToHom (congrArg (fun a => Grassmannian.scheme.{u} a n) hb) =
        Grassmannian.chart k n ι := by
    intro b hb κ f hrange hperp
    subst b
    dsimp only [grassmannianChartDomain] at *
    simp only [eqToHom_refl, Category.comp_id]
    let T := grassmannianChartDomain k n ι
    let v1 := AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι) (𝟙 T)
    let v2 := AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} κ) f
    let M1 := chartMatrix ι v1
    let M2 := chartMatrix κ v2
    let D := chartMatrix (dualEmb ι) (dualCoords ι v1)
    have hD1 : D * M1.transpose = 0 := by
      have h := congrArg Matrix.transpose (chartMatrix_mul_dual_transpose_eq_zero ι v1)
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
      exact h
    have hD2 : D * M2.transpose = 0 := hperp (chartMatrix_mul_dual_transpose_eq_zero ι v1)
    have hM2_cols : ∀ (P : Matrix (Fin (n - k)) (Fin n) Γ(T, ⊤)),
        D * P.transpose = 0 →
        ∀ j : Fin n, ∀ a : Fin (n - k),
          P a j = ∑ i' : Fin (n - k), P.submatrix id ι a i' * M1 i' j := by
      intro P hDP j a
      by_cases hj : j ∈ Set.range ι
      · obtain ⟨i', rfl⟩ := hj
        rw [Finset.sum_eq_single i']
        · simp [M1, chartMatrix_apply_self]
        · intro b _ hb; simp [M1, chartMatrix_apply_self, hb]
        · intro hi; exact (hi (Finset.mem_univ i')).elim
      · let r0 : Fin (n - (n - k)) := (dualComplEquiv ι).symm ⟨j, hj⟩
        have hj_eq : dualEmb ι r0 = j :=
          congrArg Subtype.val ((dualComplEquiv ι).apply_symm_apply ⟨j, hj⟩)
        have hdot := congrArg (fun N : Matrix (Fin (n - (n - k))) (Fin (n - k)) Γ(T, ⊤) => N r0 a)
          hDP
        rw [Matrix.mul_apply, Matrix.zero_apply] at hdot
        let eSplit : (Fin (n - k) ⊕ Fin (n - (n - k))) ≃ Fin n :=
          { toFun := Sum.elim ι (dualEmb ι)
            invFun := fun c =>
              if hc : c ∈ Set.range ι then
                Sum.inl ((Equiv.ofInjective ι ι.injective).symm ⟨c, hc⟩)
              else Sum.inr ((dualComplEquiv ι).symm ⟨c, hc⟩)
            left_inv := by
              rintro (i' | r')
              · simp
              · have hc : dualEmb ι r' ∉ Set.range ι := (dualComplEquiv ι r').2
                simp [hc]
                exact (Equiv.symm_apply_eq (dualComplEquiv ι)).mpr (Subtype.ext rfl)
            right_inv := by
              intro c
              by_cases hc : c ∈ Set.range ι
              · simp only [dite_eq_left hc, Sum.elim_inl]
                exact Equiv.apply_ofInjective_symm ι.injective ⟨c, hc⟩
              · simp only [dite_eq_right hc, Sum.elim_inr]
                exact congrArg Subtype.val ((dualComplEquiv ι).apply_symm_apply ⟨c, hc⟩) }
        rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type] at hdot
        have hR : (∑ s : Fin (n - (n - k)), D r0 (eSplit (Sum.inr s)) *
            P.transpose (eSplit (Sum.inr s)) a) = P a j := by
          simp only [eSplit, Equiv.coe_fn_mk, Sum.elim_inr, Matrix.transpose_apply]
          rw [Finset.sum_eq_single r0]
          · dsimp only [D]; rw [chartMatrix_apply_self, ite_eq_left rfl, one_mul, hj_eq]
          · intro s _ hs; dsimp only [D]; rw [chartMatrix_apply_self, ite_eq_right hs.symm, zero_mul]
          · intro hr; exact (hr (Finset.mem_univ r0)).elim
        have hL : (∑ i' : Fin (n - k), D r0 (eSplit (Sum.inl i')) *
            P.transpose (eSplit (Sum.inl i')) a) =
            -∑ i' : Fin (n - k), P.submatrix id ι a i' * M1 i' j := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i' _ => ?_
          simp only [eSplit, Equiv.coe_fn_mk, Sum.elim_inl, Matrix.transpose_apply,
            Matrix.submatrix_apply, id_eq]
          have hnot : ι i' ∉ Set.range (dualEmb ι) := by
            rw [range_dualEmb, Set.mem_compl_iff, not_not]; exact Set.mem_range_self i'
          dsimp only [D, M1]
          rw [chartMatrix_apply_of_notMem (dualEmb ι) _ r0 hnot,
            chartMatrix_apply_of_notMem ι _ i' hj]
          dsimp [dualCoords]
          have hj_dual : dualComplEquiv ι r0 = ⟨j, hj⟩ :=
            (dualComplEquiv ι).apply_symm_apply ⟨j, hj⟩
          have hsymm : (Equiv.ofInjective ι ι.injective).symm
              ⟨ι i', (by rw [range_dualEmb, Set.mem_compl_iff, not_not] at hnot; exact hnot)⟩ =
              i' := Equiv.ofInjective_symm_apply ι.injective i'
          rw [hj_dual, hsymm]
          change (-v1 (ULift.up (⟨j, hj⟩, i'))) * P a (ι i') =
            -(P a (ι i') * v1 (ULift.up (⟨j, hj⟩, i')))
          ring
        rw [hL, hR] at hdot
        exact eq_of_sub_eq_zero (by simpa [add_comm, sub_eq_add_neg] using hdot)
    -- Symmetrically, since `Set.range κ = Set.range ι`, let `σ : Fin (n - k) ≃ Fin (n - k)` satisfy `κ i = ι (σ i)`.
    have hκ_mem : ∀ i' : Fin (n - k), κ i' ∈ Set.range ι := fun i' =>
      hrange ▸ Set.mem_range_self i'
    have hι_mem : ∀ i' : Fin (n - k), ι i' ∈ Set.range κ := fun i' =>
      hrange.symm ▸ Set.mem_range_self i'
    let P1 : Matrix (Fin (n - k)) (Fin (n - k)) Γ(T, ⊤) := M1.submatrix id κ
    let P2 : Matrix (Fin (n - k)) (Fin (n - k)) Γ(T, ⊤) := M2.submatrix id ι
    have hM2_eq : M2 = P2 * M1 := by
      ext a j
      simpa [P2, Matrix.mul_apply] using hM2_cols M2 hD2 j a
    -- Also `M1.submatrix id κ` vs `M2.submatrix id κ = 1`:
    have hM2_id : M2.submatrix id κ = 1 := by
      ext a b; simp [M2, chartMatrix_apply_self, Matrix.one_apply]
    have hM1_id : M1.submatrix id ι = 1 := by
      ext a b; simp [M1, chartMatrix_apply_self, Matrix.one_apply]
    have hP21 : P2 * P1 = 1 := by
      have h := congrArg (fun M : Matrix (Fin (n - k)) (Fin n) Γ(T, ⊤) => M.submatrix id κ) hM2_eq
      have hmul : (P2 * M1).submatrix id κ = P2 * (M1.submatrix id κ) := rfl
      rw [hM2_id, hmul] at h
      exact h.symm
    have hP12 : P1 * P2 = 1 := by
      -- Multiply `M1.submatrix id ι = 1`: note every column `ι b` equals `κ b'` for some `b'`.
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      obtain ⟨b', hb'⟩ := hι_mem b
      have heq1 : ∀ c : Fin (n - k), M1 a (κ c) * M2 c (ι b) = M1 a (κ c) * M2 c (κ b') := by
        intro c; rw [hb']
      have hsum : (∑ c : Fin (n - k), P1 a c * P2 c b) = M1 a (κ b') := by
        calc
          (∑ c : Fin (n - k), P1 a c * P2 c b)
              = ∑ c : Fin (n - k), M1 a (κ c) * M2 c (ι b) := by
                simp [P1, P2, Matrix.submatrix_apply]
          _ = ∑ c : Fin (n - k), M1 a (κ c) * M2 c (κ b') := Finset.sum_congr rfl fun c _ => heq1 c
          _ = M1 a (κ b') := by
                rw [Finset.sum_eq_single b']
                · simp [M2, chartMatrix_apply_self]
                · intro c _ hc; simp [M2, chartMatrix_apply_self, hc]
                · intro hmem; exact (hmem (Finset.mem_univ b')).elim
      rw [hsum, hb']
      simp [M1, chartMatrix_apply_self, @eq_comm _ a b]
    have hP1_unit : IsUnit P1.det := by
      have hdet := congrArg Matrix.det hP12
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
    have hdet_κ : IsUnit ((chartMatrix ι (AffineSpace.toSpecMvPolyIntEquiv _ (𝟙 T))).submatrix
        id κ).det := hP1_unit
    obtain ⟨g', hg'⟩ := exists_comp_chart_eq_of_isUnit_det (𝟙 T) hdet_κ
    obtain ⟨E', -, hME'⟩ := exists_isUnit_det_chartMatrix_eq_mul g' (𝟙 T) hg'
    have hE'_eq : E' = P2 := by
      have hsub := congrArg (fun M : Matrix (Fin (n - k)) (Fin n) Γ(T, ⊤) =>
        M.submatrix id ι) hME'
      have hMg_id : (chartMatrix κ
          (AffineSpace.toSpecMvPolyIntEquiv _ g')).submatrix id ι =
          (chartMatrix κ (AffineSpace.toSpecMvPolyIntEquiv _ g')).submatrix id ι := rfl
      -- Wait: `hME'` gives `chartMatrix κ (g') = E' * M1`. Restrict to `κ`: `1 = E' * P1`!
      have hsub_κ := congrArg (fun M : Matrix (Fin (n - k)) (Fin n) Γ(T, ⊤) =>
        M.submatrix id κ) hME'
      have hMg_id_κ : (chartMatrix κ (AffineSpace.toSpecMvPolyIntEquiv _ g')).submatrix id κ = 1 := by
        ext a b; simp [chartMatrix_apply_self, Matrix.one_apply]
      have hmul_κ : (E' * M1).submatrix id κ = E' * P1 := rfl
      rw [hMg_id_κ, hmul_κ] at hsub_κ
      have := congrArg (· * P2) hsub_κ
      rw [Matrix.one_mul, Matrix.mul_assoc, hP12, Matrix.mul_one] at this
      exact this.symm
    have hcoords : AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} κ) g' =
        AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} κ) f := by
      funext ⟨⟨j, hj⟩, r⟩
      have hmat := congrArg (fun M : Matrix (Fin (n - k)) (Fin n) Γ(T, ⊤) => M r j)
        (hME'.trans (by rw [hE'_eq, ← hM2_eq]))
      change chartMatrix κ (AffineSpace.toSpecMvPolyIntEquiv _ g') r j = chartMatrix κ v2 r j at hmat
      rw [chartMatrix_apply_of_notMem _ _ r hj, chartMatrix_apply_of_notMem _ _ r hj] at hmat
      exact hmat
    have hg'_eq : g' = f := (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} κ)).injective hcoords
    rw [← hg'_eq, hg', Category.id_comp]
  apply aux (Nat.sub_sub_self hk) (dualEmb (dualEmb ι))
    (chartDualHom ι ≫ chartDualHom (dualEmb ι))
  · rw [range_dualEmb, range_dualEmb, compl_compl]
  · intro _
    dsimp only [grassmannianChartDomain] at *
    rw [toSpecMvPolyIntEquiv_comp_chartDualHom (dualEmb ι) (chartDualHom ι)]
    have hcomp : chartMatrix (dualEmb ι)
        (dualCoords ι (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι)
          (𝟙 (grassmannianChartDomain k n ι)))) =
        (chartMatrix (dualEmb ι) (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} (dualEmb ι))
          (chartDualHom ι))) := by
      congr 1
      have := toSpecMvPolyIntEquiv_comp_chartDualHom ι (𝟙 (grassmannianChartDomain k n ι))
      rw [Category.id_comp] at this
      exact this.symm
    rw [hcomp]
    exact chartMatrix_mul_dual_transpose_eq_zero (dualEmb ι)
      (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} (dualEmb ι)) (chartDualHom ι))

/-- **Grassmannian duality `G(k, n) ≅ G(n - k, n)` over `Spec ℤ`.** -/
def grassmannianDualIso (k n : ℕ) (hk : k ≤ n) :
    Grassmannian.scheme.{u} k n ≅ Grassmannian.scheme.{u} (n - k) n where
  hom := grassmannianDualHom k n
  inv := grassmannianDualHom (n - k) n ≫
    eqToHom (congrArg (fun a => Grassmannian.scheme.{u} a n) (Nat.sub_sub_self hk))
  hom_inv_id := grassmannianDualHom_comp_eq hk
  inv_hom_id := by
    let f := grassmannianDualHom k n
    let g := grassmannianDualHom (n - k) n ≫
      eqToHom (congrArg (fun a => Grassmannian.scheme.{u} a n) (Nat.sub_sub_self hk))
    have hfg : f ≫ g = 𝟙 _ := grassmannianDualHom_comp_eq hk
    let h' := eqToHom (congrArg (fun a => Grassmannian.scheme.{u} a n) (Nat.sub_sub_self hk).symm) ≫
      grassmannianDualHom (n - (n - k)) n ≫
      eqToHom (congrArg (fun a => Grassmannian.scheme.{u} a n)
        (Nat.sub_sub_self (Nat.sub_le n k)))
    have hgh' : g ≫ h' = 𝟙 (Grassmannian.scheme.{u} (n - k) n) := by
      dsimp [g, h']
      rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact grassmannianDualHom_comp_eq (Nat.sub_le n k)
    have hf_eq : f = h' := by
      calc
        f = f ≫ 𝟙 _ := (Category.comp_id f).symm
        _ = f ≫ (g ≫ h') := by rw [hgh']
        _ = (f ≫ g) ≫ h' := (Category.assoc f g h').symm
        _ = 𝟙 _ ≫ h' := by rw [hfg]
        _ = h' := Category.id_comp h'
    change g ≫ f = 𝟙 _
    rw [hf_eq]
    exact hgh'

/-- **Orthogonality characterization of `grassmannianDualIso`**: on every standard affine chart `ι`,
`(grassmannianDualIso k n hk).hom` sends a point `p : T ⟶ chart_ι` to `p ≫ chartDualHom ι` in the
complementary chart `dualEmb ι`, whose chart matrix is orthogonal to the chart matrix of `p`
(`chartMatrix ι v * (chartMatrix (dualEmb ι) w)ᵀ = 0`), realizing subspace-to-annihilator duality. -/
theorem grassmannianDualIso_chart_orthogonal {k n : ℕ} (hk : k ≤ n)
    (ι : Fin (n - k) ↪ Fin n) {T : Scheme.{u}} (p : T ⟶ grassmannianChartDomain k n ι) :
    p ≫ Grassmannian.chart k n ι ≫ (grassmannianDualIso k n hk).hom =
      (p ≫ chartDualHom ι) ≫ Grassmannian.chart (n - k) n (dualEmb ι) ∧
    chartMatrix ι (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι) p) *
      (chartMatrix (dualEmb ι)
        (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} (dualEmb ι))
          (p ≫ chartDualHom ι))).transpose = 0 := by
  refine ⟨?_, ?_⟩
  · have hchart : Grassmannian.chart k n ι ≫ grassmannianDualHom k n =
        chartDualHom ι ≫ Grassmannian.chart (n - k) n (dualEmb ι) :=
      (grassmannianChartCover k n).ι_glueMorphisms _ _ ι
    change p ≫ Grassmannian.chart k n ι ≫ grassmannianDualHom k n = _
    rw [hchart, Category.assoc]
  · rw [toSpecMvPolyIntEquiv_comp_chartDualHom ι p]
    exact chartMatrix_mul_dual_transpose_eq_zero ι _

set_option backward.isDefEq.respectTransparency false in
/-- **Grassmannian duality over any base scheme `S`**: `G(k, n)_S ≅ G(n - k, n)_S`. -/
def grassmannianDualIsoOver (k n : ℕ) (hk : k ≤ n) (S : Scheme.{u}) :
    Grassmannian.schemeOver k n S ≅ Grassmannian.schemeOver (n - k) n S where
  hom := pullback.map (terminal.from S) (terminal.from (Grassmannian.scheme.{u} k n))
    (terminal.from S) (terminal.from (Grassmannian.scheme.{u} (n - k) n))
    (𝟙 S) (grassmannianDualIso k n hk).hom (𝟙 (⊤_ Scheme)) (by simp)
    (by exact terminal.hom_ext _ _)
  inv := pullback.map (terminal.from S) (terminal.from (Grassmannian.scheme.{u} (n - k) n))
    (terminal.from S) (terminal.from (Grassmannian.scheme.{u} k n))
    (𝟙 S) (grassmannianDualIso k n hk).inv (𝟙 (⊤_ Scheme)) (by simp)
    (by exact terminal.hom_ext _ _)
  hom_inv_id := by
    dsimp only [Grassmannian.schemeOver]
    apply pullback.hom_ext
    · simp [Category.assoc]
    · simp [Category.assoc]
  inv_hom_id := by
    dsimp only [Grassmannian.schemeOver]
    apply pullback.hom_ext
    · simp [Category.assoc]
    · simp [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- `(grassmannianDualIsoOver k n hk S).hom` commutes with the structure morphisms to `S`. -/
@[reassoc (attr := simp)]
theorem grassmannianDualIsoOver_hom_over (k n : ℕ) (hk : k ≤ n) (S : Scheme.{u}) :
    (grassmannianDualIsoOver k n hk S).hom ≫ (schemeOver.over (n - k) n S).hom =
      (schemeOver.over k n S).hom := by
  change pullback.map (terminal.from S) (terminal.from (Grassmannian.scheme.{u} k n))
      (terminal.from S) (terminal.from (Grassmannian.scheme.{u} (n - k) n))
      (𝟙 S) (grassmannianDualIso k n hk).hom (𝟙 (⊤_ Scheme)) (by simp)
      (by exact terminal.hom_ext _ _) ≫
      pullback.fst (terminal.from S) (terminal.from (Grassmannian.scheme.{u} (n - k) n)) =
    pullback.fst (terminal.from S) (terminal.from (Grassmannian.scheme.{u} k n))
  simp

set_option backward.isDefEq.respectTransparency false in
/-- `(grassmannianDualIsoOver k n hk S).inv` commutes with the structure morphisms to `S`. -/
@[reassoc (attr := simp)]
theorem grassmannianDualIsoOver_inv_over (k n : ℕ) (hk : k ≤ n) (S : Scheme.{u}) :
    (grassmannianDualIsoOver k n hk S).inv ≫ (schemeOver.over k n S).hom =
      (schemeOver.over (n - k) n S).hom := by
  change pullback.map (terminal.from S) (terminal.from (Grassmannian.scheme.{u} (n - k) n))
      (terminal.from S) (terminal.from (Grassmannian.scheme.{u} k n))
      (𝟙 S) (grassmannianDualIso k n hk).inv (𝟙 (⊤_ Scheme)) (by simp)
      (by exact terminal.hom_ext _ _) ≫
      pullback.fst (terminal.from S) (terminal.from (Grassmannian.scheme.{u} k n)) =
    pullback.fst (terminal.from S) (terminal.from (Grassmannian.scheme.{u} (n - k) n))
  simp

end GrassmannianChartsAndDuality

end SimplyBranched
