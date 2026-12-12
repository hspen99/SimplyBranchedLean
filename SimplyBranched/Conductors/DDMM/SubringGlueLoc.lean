/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SubringGlue
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Localization Base Change for `SubringGlueData`

Given a `SubringGlueData R F` inside an ambient field `F` and a field `L` with
`IsLocalization.Away ϖ L` and `[IsScalarTower R L F]`:
1. `isLocalization_away_uniformizer`: `IsLocalization.Away ϖ F` for any DVR uniformizer `ϖ`.
2. `subalgebraBaseChangeLoc A := Algebra.adjoin L (A : Set F)` and `subalgebraTensorLocEquiv : A ⊗[R] L ≃+* A_L`.
3. `SubringGlueData.baseChangeLoc : SubringGlueData L F`.
4. `SubringGlueData.pullbackLocIso : pullback D.str (Spec L → Spec R) ≅ (D.baseChangeLoc hlocL).glued`
   over `Spec L`!
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Classical
open scoped TensorProduct

universe u

section BaseChangeLoc

/-- Any uniformizer `ϖ` of a DVR `R` yields `IsLocalization.Away ϖ F` for its fraction field `F`. -/
lemma isLocalization_away_uniformizer {R F : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    (ϖ : R) (hϖ : Irreducible ϖ) : IsLocalization.Away ϖ F := by
  refine (isLocalization_iff (Submonoid.powers ϖ) F).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.mpr (by
      rw [map_pow]
      exact pow_ne_zero n (fun h0 => hϖ.ne_zero
        (IsFractionRing.injective R F (h0.trans (map_zero _).symm))))
  · intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.ne_zero hb) hϖ
    refine ⟨(a * (u⁻¹ : Rˣ), ⟨ϖ ^ n, n, rfl⟩), ?_⟩
    have hbu : algebraMap R F b = algebraMap R F (u : R) * algebraMap R F (ϖ ^ n) := by
      rw [hu, map_mul]
    have hbu_ne : algebraMap R F b ≠ 0 :=
      fun h0 => nonZeroDivisors.ne_zero hb
        (IsFractionRing.injective R F (h0.trans (map_zero _).symm))
    have hinv : algebraMap R F (u⁻¹ : Rˣ) * algebraMap R F (u : R) = 1 := by
      rw [← map_mul, u.inv_mul, map_one]
    rw [map_mul, div_mul_eq_mul_div, div_eq_iff hbu_ne, hbu]
    calc algebraMap R F a * algebraMap R F (ϖ ^ n)
        = algebraMap R F a * (algebraMap R F (u⁻¹ : Rˣ) * algebraMap R F (u : R)) *
            algebraMap R F (ϖ ^ n) := by
            rw [hinv, mul_one]
      _ = algebraMap R F a * algebraMap R F (u⁻¹ : Rˣ) *
            (algebraMap R F (u : R) * algebraMap R F (ϖ ^ n)) := by
            ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    change (1 : R) * x = (1 : R) * y
    rw [one_mul, one_mul]
    exact IsFractionRing.injective R F hxy

/-- Extend an `R`-subalgebra `A ≤ F` to the `L`-subalgebra `A_L := Algebra.adjoin L (A : Set F)`
inside an ambient ring `F` with `[IsScalarTower R L F]`. -/
def subalgebraBaseChangeLoc {R L F : Type u} [CommRing R] [CommRing L] [CommRing F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    (A : Subalgebra R F) : Subalgebra L F :=
  Algebra.adjoin L (A : Set F)

lemma le_subalgebraBaseChangeLoc {R L F : Type u} [CommRing R] [CommRing L] [CommRing F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    (A : Subalgebra R F) : (A : Set F) ⊆ (subalgebraBaseChangeLoc (L := L) A : Set F) :=
  Algebra.subset_adjoin

/-- Inclusion ring hom `A →+* subalgebraBaseChangeLoc A`. -/
def subalgebraBaseChangeLocIncl {R L F : Type u} [CommRing R] [CommRing L] [CommRing F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    (A : Subalgebra R F) : A →+* subalgebraBaseChangeLoc (L := L) A where
  toFun x := ⟨x.1, le_subalgebraBaseChangeLoc A x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Inclusion ring hom `S →+* T` whenever `S : Subalgebra R F` and `T : Subalgebra L F` satisfy
`∀ x, x ∈ S → x ∈ T` (kept abstract in `S` and `T` so `rfl` never unfolds `⊔`). -/
def subalgebraInclOfSubset {R L F : Type u} [CommRing R] [CommRing L] [CommRing F]
    [Algebra R F] [Algebra L F]
    (S : Subalgebra R F) (T : Subalgebra L F) (h : ∀ x : F, x ∈ S → x ∈ T) :
    S →+* T where
  toFun x := ⟨x.1, h x.1 x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma mem_subalgebraBaseChangeLoc_sup {R L F : Type u} [CommRing R] [CommRing L] [CommRing F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    (A B : Subalgebra R F) {x : F} (hx : x ∈ (A ⊔ B : Subalgebra R F)) :
    x ∈ (subalgebraBaseChangeLoc (L := L) A ⊔ subalgebraBaseChangeLoc (L := L) B : Subalgebra L F) :=
  (sup_le
    (fun _ hy => (le_sup_left : subalgebraBaseChangeLoc (L := L) A ≤ _)
      (le_subalgebraBaseChangeLoc _ hy))
    (fun _ hy => (le_sup_right : subalgebraBaseChangeLoc (L := L) B ≤ _)
      (le_subalgebraBaseChangeLoc _ hy)) :
    (A ⊔ B : Subalgebra R F) ≤
      (subalgebraBaseChangeLoc (L := L) A ⊔ subalgebraBaseChangeLoc (L := L) B :
        Subalgebra L F).restrictScalars R) hx

/-- Inclusion ring hom `(A ⊔ B) →+* (A_L ⊔ B_L)`. -/
def subalgebraBaseChangeLocSupIncl {R L F : Type u} [CommRing R] [CommRing L] [CommRing F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    (A B : Subalgebra R F) :
    (A ⊔ B : Subalgebra R F) →+*
      (subalgebraBaseChangeLoc (L := L) A ⊔ subalgebraBaseChangeLoc (L := L) B : Subalgebra L F) :=
  subalgebraInclOfSubset (A ⊔ B : Subalgebra R F)
    (subalgebraBaseChangeLoc (L := L) A ⊔ subalgebraBaseChangeLoc (L := L) B : Subalgebra L F)
    (fun _ hx => mem_subalgebraBaseChangeLoc_sup A B hx)

lemma isLocalization_away_subalgebraBaseChangeLoc {R L F : Type u} [CommRing R] [Field L] [Field F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (A : Subalgebra R F) :
    let _ : Algebra A (subalgebraBaseChangeLoc (L := L) A) :=
      (subalgebraBaseChangeLocIncl A).toAlgebra
    IsLocalization.Away (algebraMap R A ϖ) (subalgebraBaseChangeLoc (L := L) A) := by
  have _ : IsLocalization.Away ϖ L := hlocL
  let _ : Algebra A (subalgebraBaseChangeLoc (L := L) A) :=
    (subalgebraBaseChangeLocIncl A).toAlgebra
  have hϖ_unitL : IsUnit (algebraMap R L ϖ) := IsLocalization.Away.algebraMap_isUnit ϖ
  refine (isLocalization_iff (Submonoid.powers (algebraMap R A ϖ))
    (subalgebraBaseChangeLoc (L := L) A)).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    have h1 : algebraMap A (subalgebraBaseChangeLoc (L := L) A) (algebraMap R A ϖ ^ n) =
        algebraMap L (subalgebraBaseChangeLoc (L := L) A) (algebraMap R L ϖ ^ n) :=
      Subtype.ext (by
        change ((algebraMap R A ϖ ^ n : A) : F) = algebraMap L F (algebraMap R L ϖ ^ n)
        rw [Subalgebra.coe_pow, Subalgebra.coe_algebraMap, map_pow,
          ← IsScalarTower.algebraMap_apply R L F])
    rw [h1]
    exact (hϖ_unitL.pow n).map (algebraMap L (subalgebraBaseChangeLoc (L := L) A))
  · intro z
    suffices hs : ∀ x : F, x ∈ subalgebraBaseChangeLoc (L := L) A →
        ∃ n : ℕ, (algebraMap R F ϖ) ^ n * x ∈ A by
      obtain ⟨n, hn⟩ := hs z.1 z.2
      refine ⟨(⟨_, hn⟩, ⟨algebraMap R A ϖ ^ n, n, rfl⟩), Subtype.ext ?_⟩
      change z.1 * ((algebraMap R A ϖ ^ n : A) : F) = (algebraMap R F ϖ) ^ n * z.1
      rw [Subalgebra.coe_pow, Subalgebra.coe_algebraMap, mul_comm]
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro a ha; exact ⟨0, by rw [pow_zero, one_mul]; exact ha⟩
    · intro c
      obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hc⟩ := hlocL.toIsLocalizationMap.surj c
      refine ⟨n, ?_⟩
      have hc' : (algebraMap R F ϖ) ^ n * algebraMap L F c = algebraMap R F r := by
        have h1 := congrArg (algebraMap L F) hc
        simp only [map_mul, map_pow, ← IsScalarTower.algebraMap_apply R L F] at h1
        rw [mul_comm]; exact h1
      rw [hc']; exact A.algebraMap_mem r
    · rintro x₁ x₂ _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
      refine ⟨n₁ + n₂, ?_⟩
      have heq : (algebraMap R F ϖ) ^ (n₁ + n₂) * (x₁ + x₂) =
          (algebraMap R F ϖ) ^ n₂ * ((algebraMap R F ϖ) ^ n₁ * x₁) +
          (algebraMap R F ϖ) ^ n₁ * ((algebraMap R F ϖ) ^ n₂ * x₂) := by
        rw [pow_add]; ring
      rw [heq]
      exact add_mem (mul_mem (pow_mem (A.algebraMap_mem ϖ) n₂) h₁)
        (mul_mem (pow_mem (A.algebraMap_mem ϖ) n₁) h₂)
    · rintro x₁ x₂ _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
      refine ⟨n₁ + n₂, ?_⟩
      have heq : (algebraMap R F ϖ) ^ (n₁ + n₂) * (x₁ * x₂) =
          ((algebraMap R F ϖ) ^ n₁ * x₁) * ((algebraMap R F ϖ) ^ n₂ * x₂) := by
        rw [pow_add]; ring
      rw [heq]
      exact mul_mem h₁ h₂
  · intro x y hxy
    refine ⟨1, ?_⟩
    change (1 : A) * x = (1 : A) * y
    rw [one_mul, one_mul]
    have hval : (x : F) = (y : F) :=
      congrArg (Subtype.val : subalgebraBaseChangeLoc (L := L) A → F) hxy
    exact Subtype.ext hval

/-- Canonical ring isomorphism `A ⊗[R] L ≃+* subalgebraBaseChangeLoc A` when `IsLocalization.Away ϖ L`. -/
def subalgebraTensorLocEquiv {R L F : Type u} [CommRing R] [Field L] [Field F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (A : Subalgebra R F) :
    (A ⊗[R] L) ≃+* subalgebraBaseChangeLoc (L := L) A := by
  have _ : IsLocalization.Away ϖ L := hlocL
  let _ : Algebra A (subalgebraBaseChangeLoc (L := L) A) :=
    (subalgebraBaseChangeLocIncl A).toAlgebra
  have _ : IsLocalization.Away (algebraMap R A ϖ) (subalgebraBaseChangeLoc (L := L) A) :=
    isLocalization_away_subalgebraBaseChangeLoc hlocL A
  let fwd : (A ⊗[R] L) →ₐ[R] subalgebraBaseChangeLoc (L := L) A :=
    Algebra.TensorProduct.lift
      { toRingHom := subalgebraBaseChangeLocIncl A
        commutes' := fun _ => Subtype.ext rfl }
      { toRingHom := algebraMap L (subalgebraBaseChangeLoc (L := L) A)
        commutes' := fun r => Subtype.ext (IsScalarTower.algebraMap_apply R L F r).symm }
      (fun _ _ => Commute.all _ _)
  have hunit : IsUnit (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := L)
      (algebraMap R A ϖ)) := by
    have h1 : Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := L)
        (algebraMap R A ϖ) =
        Algebra.TensorProduct.includeRight (R := R) (A := A) (B := L) (algebraMap R L ϖ) := by
      change (algebraMap R A ϖ) ⊗ₜ[R] (1 : L) = (1 : A) ⊗ₜ[R] (algebraMap R L ϖ)
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
    rw [h1]
    exact (IsLocalization.Away.algebraMap_isUnit (S := L) ϖ).map
      (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := L)).toRingHom
  let bwd : subalgebraBaseChangeLoc (L := L) A →+* (A ⊗[R] L) :=
    IsLocalization.Away.lift (algebraMap R A ϖ) hunit
  refine RingEquiv.ofRingHom fwd.toRingHom bwd ?_ ?_
  · refine IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R A ϖ)) ?_
    apply RingHom.ext; intro a
    change fwd (bwd (algebraMap A (subalgebraBaseChangeLoc (L := L) A) a)) =
      algebraMap A (subalgebraBaseChangeLoc (L := L) A) a
    rw [IsLocalization.Away.lift_eq (algebraMap R A ϖ) hunit a]
    change fwd (a ⊗ₜ[R] (1 : L)) = subalgebraBaseChangeLocIncl A a
    dsimp only [fwd]
    rw [Algebra.TensorProduct.lift_tmul]
    change subalgebraBaseChangeLocIncl A a * algebraMap L (subalgebraBaseChangeLoc (L := L) A) 1 = _
    rw [map_one, mul_one]
  · apply RingHom.ext; intro z
    change bwd (fwd z) = z
    induction z using TensorProduct.inductionOn with
    | tmul a c =>
      rw [show a ⊗ₜ[R] c = (a ⊗ₜ[R] (1 : L)) * ((1 : A) ⊗ₜ[R] c) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], map_mul, map_mul]
      have ha : bwd (fwd (a ⊗ₜ[R] (1 : L))) = a ⊗ₜ[R] (1 : L) := by
        have hfwd : fwd (a ⊗ₜ[R] (1 : L)) =
            algebraMap A (subalgebraBaseChangeLoc (L := L) A) a := by
          dsimp only [fwd]
          rw [Algebra.TensorProduct.lift_tmul]
          change subalgebraBaseChangeLocIncl A a *
            algebraMap L (subalgebraBaseChangeLoc (L := L) A) 1 = _
          rw [map_one, mul_one]; rfl
        rw [hfwd]; exact IsLocalization.Away.lift_eq (algebraMap R A ϖ) hunit a
      have hc : bwd (fwd ((1 : A) ⊗ₜ[R] c)) = (1 : A) ⊗ₜ[R] c := by
        have hring : (bwd.comp (fwd.toRingHom.comp
            (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := L)).toRingHom)) =
            (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := L)).toRingHom := by
          refine IsLocalization.ringHom_ext (Submonoid.powers ϖ) ?_
          apply RingHom.ext; intro r
          change bwd (fwd ((1 : A) ⊗ₜ[R] algebraMap R L r)) = (1 : A) ⊗ₜ[R] algebraMap R L r
          have h1 : (1 : A) ⊗ₜ[R] algebraMap R L r = algebraMap R A r ⊗ₜ[R] (1 : L) := by
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              TensorProduct.smul_tmul]
          rw [h1]
          have hfwd : fwd (algebraMap R A r ⊗ₜ[R] (1 : L)) =
              algebraMap A (subalgebraBaseChangeLoc (L := L) A) (algebraMap R A r) := by
            dsimp only [fwd]
            rw [Algebra.TensorProduct.lift_tmul]
            change subalgebraBaseChangeLocIncl A (algebraMap R A r) *
              algebraMap L (subalgebraBaseChangeLoc (L := L) A) 1 = _
            rw [map_one, mul_one]; rfl
          rw [hfwd]
          exact IsLocalization.Away.lift_eq (algebraMap R A ϖ) hunit (algebraMap R A r)
        exact DFunLike.congr_fun hring c
      rw [ha, hc]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

lemma subalgebraTensorLocEquiv_tmul {R L F : Type u} [CommRing R] [Field L] [Field F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (A : Subalgebra R F) (a : A) (c : L) :
    subalgebraTensorLocEquiv hlocL A (a ⊗ₜ[R] c) =
      subalgebraBaseChangeLocIncl A a * algebraMap L (subalgebraBaseChangeLoc (L := L) A) c := by
  dsimp only [subalgebraTensorLocEquiv]
  rw [RingEquiv.ofRingHom_apply]
  rfl

/-- Abstract `Spec.map` composition identity (2 vs 2) to keep kernel `isDefEq` fast. -/
lemma spec_map_comp2_eq_comp2 {A B C E : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    (f₁ : A →+* B) (g₁ : B →+* E) (f₂ : A →+* C) (g₂ : C →+* E)
    (heq : ∀ x, g₁ (f₁ x) = g₂ (f₂ x)) :
    Spec.map (CommRingCat.ofHom g₁) ≫ Spec.map (CommRingCat.ofHom f₁) =
      Spec.map (CommRingCat.ofHom g₂) ≫ Spec.map (CommRingCat.ofHom f₂) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map ?_
  apply CommRingCat.hom_ext
  exact RingHom.ext heq

/-- Abstract `Spec.map` composition identity (3 vs 3) to keep kernel `isDefEq` fast. -/
lemma spec_map_comp3_eq_comp3 {A B₁ C₁ B₂ C₂ E : Type u}
    [CommRing A] [CommRing B₁] [CommRing C₁] [CommRing B₂] [CommRing C₂] [CommRing E]
    (f₁ : A →+* B₁) (g₁ : B₁ →+* C₁) (h₁ : C₁ →+* E)
    (f₂ : A →+* B₂) (g₂ : B₂ →+* C₂) (h₂ : C₂ →+* E)
    (heq : ∀ x, h₁ (g₁ (f₁ x)) = h₂ (g₂ (f₂ x))) :
    (Spec.map (CommRingCat.ofHom h₁) ≫ Spec.map (CommRingCat.ofHom g₁)) ≫
        Spec.map (CommRingCat.ofHom f₁) =
      Spec.map (CommRingCat.ofHom h₂) ≫ Spec.map (CommRingCat.ofHom g₂) ≫
        Spec.map (CommRingCat.ofHom f₂) := by
  rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map ?_
  apply CommRingCat.hom_ext
  exact RingHom.ext heq

/-- Abstract `Spec.map` composition identity (2 vs 3) to keep kernel `isDefEq` fast. -/
lemma spec_map_comp2_eq_comp3 {A B₁ B₂ C₂ E : Type u}
    [CommRing A] [CommRing B₁] [CommRing B₂] [CommRing C₂] [CommRing E]
    (f₁ : A →+* B₁) (g₁ : B₁ →+* E)
    (f₂ : A →+* B₂) (g₂ : B₂ →+* C₂) (h₂ : C₂ →+* E)
    (heq : ∀ x, g₁ (f₁ x) = h₂ (g₂ (f₂ x))) :
    Spec.map (CommRingCat.ofHom g₁) ≫ Spec.map (CommRingCat.ofHom f₁) =
      (Spec.map (CommRingCat.ofHom h₂) ≫ Spec.map (CommRingCat.ofHom g₂)) ≫
        Spec.map (CommRingCat.ofHom f₂) := by
  rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map ?_
  apply CommRingCat.hom_ext
  exact RingHom.ext heq

/-- Localization compatibility for `SubringGlueData.baseChangeLoc` (stated over `CommRing` to keep
kernel definitional equality checks light). -/
lemma SubringGlueData.baseChangeLoc_isLoc {R L F : Type u} [CommRing R] [CommRing L] [CommRing F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    (D : SubringGlueData R F) (i j : D.J) :
    let _ : Algebra (subalgebraBaseChangeLoc (L := L) (D.A i))
        (subalgebraBaseChangeLoc (L := L) (D.A i) ⊔ subalgebraBaseChangeLoc (L := L) (D.A j) :
          Subalgebra L F) :=
      (Subalgebra.inclusion le_sup_left).toAlgebra
    IsLocalization.Away
      (⟨(D.loc i j : F), le_subalgebraBaseChangeLoc (D.A i) (D.loc i j).2⟩ :
        subalgebraBaseChangeLoc (L := L) (D.A i))
      (subalgebraBaseChangeLoc (L := L) (D.A i) ⊔ subalgebraBaseChangeLoc (L := L) (D.A j) :
        Subalgebra L F) := by
  let Ai := D.A i
  let Aj := D.A j
  let AiL := subalgebraBaseChangeLoc (L := L) Ai
  let AjL := subalgebraBaseChangeLoc (L := L) Aj
  let _ : Algebra Ai (Ai ⊔ Aj : Subalgebra R F) := (Subalgebra.inclusion le_sup_left).toAlgebra
  let _ : Algebra AiL (AiL ⊔ AjL : Subalgebra L F) := (Subalgebra.inclusion le_sup_left).toAlgebra
  have hloc_ij : IsLocalization.Away (D.loc i j) (Ai ⊔ Aj : Subalgebra R F) := D.isLoc i j
  let dL : AiL := ⟨(D.loc i j : F), le_subalgebraBaseChangeLoc Ai (D.loc i j).2⟩
  have hsup_le : (Ai ⊔ Aj : Subalgebra R F) ≤ (AiL ⊔ AjL : Subalgebra L F).restrictScalars R :=
    sup_le
      (fun _ hx => (le_sup_left : AiL ≤ AiL ⊔ AjL) (le_subalgebraBaseChangeLoc Ai hx))
      (fun _ hx => (le_sup_right : AjL ≤ AiL ⊔ AjL) (le_subalgebraBaseChangeLoc Aj hx))
  have hu : IsUnit (algebraMap AiL (AiL ⊔ AjL : Subalgebra L F) dL) := by
    obtain ⟨v, hv⟩ := hloc_ij.toIsLocalizationMap.map_units ⟨D.loc i j, 1, pow_one _⟩
    have hmul : (dL : F) * (v.inv : F) = 1 := by
      have h1 : (v.val : F) * (v.inv : F) = 1 :=
        congrArg (fun x : (Ai ⊔ Aj : Subalgebra R F) => (x : F)) v.val_inv
      have hv1 : (v.val : F) = (dL : F) := congrArg Subtype.val hv
      rwa [hv1] at h1
    let uL : (AiL ⊔ AjL : Subalgebra L F)ˣ :=
      { val := algebraMap AiL (AiL ⊔ AjL : Subalgebra L F) dL
        inv := ⟨(v.inv : F), hsup_le v.inv.2⟩
        val_inv := Subtype.ext hmul
        inv_val := Subtype.ext (by rw [mul_comm]; exact hmul) }
    exact ⟨uL, rfl⟩
  let S : Subalgebra L F :=
    { carrier := {x : F | ∃ n : ℕ, (dL : F) ^ n * x ∈ AiL}
      mul_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have heq : (dL : F) ^ (n + m) * (a * b) = ((dL : F) ^ n * a) * ((dL : F) ^ m * b) := by
          rw [pow_add]; ring
        rw [heq]; exact mul_mem hn hm
      one_mem' := ⟨0, by rw [pow_zero, one_mul]; exact one_mem AiL⟩
      add_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have heq : (dL : F) ^ (n + m) * (a + b) =
            (dL : F) ^ m * ((dL : F) ^ n * a) + (dL : F) ^ n * ((dL : F) ^ m * b) := by
          rw [pow_add]; ring
        rw [heq]
        exact add_mem (mul_mem (pow_mem dL.2 m) hn) (mul_mem (pow_mem dL.2 n) hm)
      zero_mem' := ⟨0, by rw [mul_zero]; exact zero_mem AiL⟩
      algebraMap_mem' := fun c => ⟨0, by rw [pow_zero, one_mul]; exact AiL.algebraMap_mem c⟩ }
  have hS : (AiL ⊔ AjL : Subalgebra L F) ≤ S := by
    refine sup_le (fun _ hx => ⟨0, by rw [pow_zero, one_mul]; exact hx⟩) ?_
    refine Algebra.adjoin_le fun y hy => ?_
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ :=
      hloc_ij.toIsLocalizationMap.surj ⟨y, (le_sup_right : Aj ≤ Ai ⊔ Aj) hy⟩
    have ha' : y * ((D.loc i j : Ai) : F) ^ n = (a : F) := by
      have h1 : y * ((algebraMap Ai (Ai ⊔ Aj : Subalgebra R F) (D.loc i j ^ n) :
          (Ai ⊔ Aj : Subalgebra R F)) : F) =
          ((algebraMap Ai (Ai ⊔ Aj : Subalgebra R F) a : (Ai ⊔ Aj : Subalgebra R F)) : F) :=
        congrArg Subtype.val ha
      change y * (((D.loc i j : Ai) ^ n : Ai) : F) = (a : F) at h1
      rwa [Subalgebra.coe_pow] at h1
    refine ⟨n, ?_⟩
    have heq : (dL : F) ^ n * y = (a : F) := by rw [mul_comm]; exact ha'
    rw [heq]; exact le_subalgebraBaseChangeLoc Ai a.2
  refine (isLocalization_iff (Submonoid.powers dL) (AiL ⊔ AjL : Subalgebra L F)).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact hu.pow n
  · intro z
    obtain ⟨n, hn⟩ := hS z.2
    refine ⟨(⟨_, hn⟩, ⟨dL ^ n, n, rfl⟩), Subtype.ext ?_⟩
    change z.1 * ((dL ^ n : AiL) : F) = (dL : F) ^ n * z.1
    rw [Subalgebra.coe_pow, mul_comm]
  · intro x y hxy
    refine ⟨1, ?_⟩
    change (1 : AiL) * x = (1 : AiL) * y
    rw [one_mul, one_mul]
    have hval : (x : F) = (y : F) :=
      congrArg (Subtype.val : (AiL ⊔ AjL : Subalgebra L F) → F) hxy
    exact Subtype.ext hval

/-- Base change of a `SubringGlueData R F` along a principal localization `R → L`. -/
abbrev SubringGlueData.baseChangeLoc {R L F : Type u} [CommRing R] [CommRing L] [CommRing F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (_hlocL : IsLocalization.Away ϖ L) (D : SubringGlueData R F) :
    SubringGlueData L F where
  J := D.J
  A i := subalgebraBaseChangeLoc (L := L) (D.A i)
  loc i j := ⟨(D.loc i j : F), le_subalgebraBaseChangeLoc (D.A i) (D.loc i j).2⟩
  isLoc i j := D.baseChangeLoc_isLoc i j

/-- Chart lift `Spec (A_L i) ⟶ pullback D.str (Spec L → Spec R)`. -/
def SubringGlueData.pullbackLocChartLift {R L F : Type u} [CommRing R] [CommRing L] [CommRing F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (D : SubringGlueData R F) (i : D.J) :
    Spec (.of ((D.baseChangeLoc hlocL).A i)) ⟶
      pullback D.str (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
  pullback.lift
    (Spec.map (CommRingCat.ofHom (subalgebraBaseChangeLocIncl (L := L) (D.A i))) ≫ D.ι i)
    (Spec.map (CommRingCat.ofHom (algebraMap L ((D.baseChangeLoc hlocL).A i))))
    (by
      rw [Category.assoc, D.ι_str, ← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
      exact RingHom.ext fun r => Subtype.ext (IsScalarTower.algebraMap_apply R L F r))

/-- Gluing compatibility for `pullbackLocIsoInv` (stated over `CommRing` to keep kernel fast). -/
lemma SubringGlueData.pullbackLocIsoInv_compat {R L F : Type u}
    [CommRing R] [CommRing L] [CommRing F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (D : SubringGlueData R F) (i j : D.J) :
    (D.baseChangeLoc hlocL).toSchemeGlueData.f i j ≫ D.pullbackLocChartLift hlocL i =
      ((D.baseChangeLoc hlocL).toSchemeGlueData.t i j ≫
        (D.baseChangeLoc hlocL).toSchemeGlueData.f j i) ≫ D.pullbackLocChartLift hlocL j := by
  let DL := D.baseChangeLoc hlocL
  apply pullback.hom_ext
  · have hf : ∀ k : D.J, D.pullbackLocChartLift hlocL k ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (subalgebraBaseChangeLocIncl (L := L) (D.A k))) ≫ D.ι k :=
      fun k => pullback.lift_fst _ _ _
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hf i))).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hf j))).symm)
    let incM : DL.toSchemeGlueData.V (i, j) ⟶ D.toSchemeGlueData.V (i, j) :=
      Spec.map (CommRingCat.ofHom (subalgebraBaseChangeLocSupIncl (L := L) (D.A i) (D.A j)))
    let inclI : DL.toSchemeGlueData.U i ⟶ D.toSchemeGlueData.U i :=
      Spec.map (CommRingCat.ofHom (subalgebraBaseChangeLocIncl (L := L) (D.A i)))
    let inclJ : DL.toSchemeGlueData.U j ⟶ D.toSchemeGlueData.U j :=
      Spec.map (CommRingCat.ofHom (subalgebraBaseChangeLocIncl (L := L) (D.A j)))
    have hL : DL.toSchemeGlueData.f i j ≫ inclI = incM ≫ D.toSchemeGlueData.f i j := by
      dsimp only [incM, inclI, SubringGlueData.toSchemeGlueData]
      exact spec_map_comp2_eq_comp2 _ _ _ _ (fun _ => Subtype.ext rfl)
    have hR : (DL.toSchemeGlueData.t i j ≫ DL.toSchemeGlueData.f j i) ≫ inclJ =
        incM ≫ D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i := by
      dsimp only [incM, inclJ, SubringGlueData.toSchemeGlueData]
      exact spec_map_comp3_eq_comp3 _ _ _ _ _ _ (fun _ => Subtype.ext rfl)
    change DL.toSchemeGlueData.f i j ≫ inclI ≫ D.toSchemeGlueData.ι i =
      (DL.toSchemeGlueData.t i j ≫ DL.toSchemeGlueData.f j i) ≫ inclJ ≫ D.toSchemeGlueData.ι j
    exact
      (Category.assoc (DL.toSchemeGlueData.f i j) inclI (D.toSchemeGlueData.ι i)).symm.trans <|
      (congrArg (· ≫ D.toSchemeGlueData.ι i) hL).trans <|
      (Category.assoc incM (D.toSchemeGlueData.f i j) (D.toSchemeGlueData.ι i)).trans <|
      (congrArg (incM ≫ ·) (D.toSchemeGlueData.glue_condition i j).symm).trans <|
      (((Category.assoc incM (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i)
          (D.toSchemeGlueData.ι j)).trans
        (congrArg (incM ≫ ·) (Category.assoc (D.toSchemeGlueData.t i j)
          (D.toSchemeGlueData.f j i) (D.toSchemeGlueData.ι j)))).symm).trans <|
      (congrArg (· ≫ D.toSchemeGlueData.ι j) hR.symm).trans <|
      Category.assoc (DL.toSchemeGlueData.t i j ≫ DL.toSchemeGlueData.f j i) inclJ
        (D.toSchemeGlueData.ι j)
  · have hs : ∀ k : D.J, D.pullbackLocChartLift hlocL k ≫ pullback.snd _ _ =
        Spec.map (CommRingCat.ofHom (algebraMap L (DL.A k))) :=
      fun k => pullback.lift_snd _ _ _
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hs i))).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hs j))).symm)
    dsimp only [SubringGlueData.toSchemeGlueData]
    exact spec_map_comp2_eq_comp3 _ _ _ _ _ (fun _ => Subtype.ext rfl)

/-- Inverse morphism `(D.baseChangeLoc hlocL).glued ⟶ pullback D.str (Spec L → Spec R)`. -/
def SubringGlueData.pullbackLocIsoInv {R L F : Type u} [CommRing R] [CommRing L] [CommRing F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (D : SubringGlueData R F) :
    (D.baseChangeLoc hlocL).glued ⟶
      pullback D.str (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
  Multicoequalizer.desc (D.baseChangeLoc hlocL).toSchemeGlueData.diagram _
    (fun i => D.pullbackLocChartLift hlocL i)
    (fun (p : D.J × D.J) => D.pullbackLocIsoInv_compat hlocL p.1 p.2)

lemma SubringGlueData.ι_pullbackLocIsoInv {R L F : Type u} [CommRing R] [CommRing L] [CommRing F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (D : SubringGlueData R F) (i : D.J) :
    (D.baseChangeLoc hlocL).ι i ≫ D.pullbackLocIsoInv hlocL = D.pullbackLocChartLift hlocL i := by
  dsimp only [pullbackLocIsoInv]
  exact Multicoequalizer.π_desc (D.baseChangeLoc hlocL).toSchemeGlueData.diagram _ _ _ i

/-- Chart isomorphism `pullback (pullback.fst D.str gL) (D.ι i) ≅ Spec (A_L i)`. -/
def SubringGlueData.pullbackLocChartIso {R L F : Type u} [CommRing R] [Field L] [Field F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (D : SubringGlueData R F) (i : D.J) :
    pullback (pullback.fst D.str (Spec.map (CommRingCat.ofHom (algebraMap R L)))) (D.ι i) ≅
      Spec (.of ((D.baseChangeLoc hlocL).A i)) :=
  (pullbackSymmetry (pullback.fst D.str (Spec.map (CommRingCat.ofHom (algebraMap R L)))) (D.ι i)) ≪≫
  (pullbackRightPullbackFstIso D.str (Spec.map (CommRingCat.ofHom (algebraMap R L))) (D.ι i)) ≪≫
  (pullback.congrHom (D.ι_str i) rfl) ≪≫
  pullbackSpecIso R (D.A i) L ≪≫
  Scheme.Spec.mapIso (subalgebraTensorLocEquiv hlocL (D.A i)).symm.toCommRingCatIso.op

lemma SubringGlueData.pullbackLocChartIso_inv {R L F : Type u} [CommRing R] [Field L] [Field F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (D : SubringGlueData R F) (i : D.J) :
    (D.pullbackLocChartIso hlocL i).inv ≫
      pullback.fst (pullback.fst D.str (Spec.map (CommRingCat.ofHom (algebraMap R L)))) (D.ι i) =
      D.pullbackLocChartLift hlocL i := by
  apply pullback.hom_ext
  · dsimp only [pullbackLocChartIso, pullbackLocChartLift]
    simp only [Iso.trans_inv, Category.assoc, pullbackSymmetry_inv_comp_fst_assoc,
      pullbackRightPullbackFstIso_inv_snd_fst, pullback.congrHom_inv, pullback.lift_fst_assoc,
      Category.id_comp, pullbackSpecIso_inv_fst_assoc, pullback.lift_fst]
    change Spec.map (CommRingCat.ofHom (subalgebraTensorLocEquiv hlocL (D.A i)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := D.A i) (B := L))) ≫ D.ι i = _
    rw [← Category.assoc, ← Spec.map_comp]
    refine congrArg (· ≫ D.ι i) (congrArg Spec.map ?_)
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a => by
      change subalgebraTensorLocEquiv hlocL (D.A i) (a ⊗ₜ[R] (1 : L)) =
        subalgebraBaseChangeLocIncl (D.A i) a
      rw [subalgebraTensorLocEquiv_tmul, map_one, mul_one]
  · dsimp only [pullbackLocChartIso, pullbackLocChartLift]
    simp only [Iso.trans_inv, Category.assoc, pullbackSymmetry_inv_comp_fst_assoc,
      pullbackRightPullbackFstIso_inv_snd_snd, pullback.congrHom_inv, pullback.lift_snd,
      Category.comp_id, pullbackSpecIso_inv_snd]
    change Spec.map (CommRingCat.ofHom (subalgebraTensorLocEquiv hlocL (D.A i)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R) (A := D.A i) (B := L)).toRingHom) = _
    rw [← Spec.map_comp]
    refine congrArg Spec.map ?_
    apply CommRingCat.hom_ext
    exact RingHom.ext fun c => by
      change subalgebraTensorLocEquiv hlocL (D.A i) ((1 : D.A i) ⊗ₜ[R] c) =
        algebraMap L ((D.baseChangeLoc hlocL).A i) c
      rw [subalgebraTensorLocEquiv_tmul, map_one, one_mul]

/-- Gluing compatibility for `pullbackLocIsoHom`. -/
lemma SubringGlueData.pullbackLocIsoHom_compat {R L F : Type u} [CommRing R] [Field L] [Field F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (D : SubringGlueData R F) (i j : D.J) :
    let gL : Spec (.of L) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R L))
    let fi := pullback.fst (pullback.fst D.str gL) (D.ι i)
    let fj := pullback.fst (pullback.fst D.str gL) (D.ι j)
    pullback.fst fi fj ≫ (D.pullbackLocChartIso hlocL i).hom ≫ (D.baseChangeLoc hlocL).ι i =
      pullback.snd fi fj ≫ (D.pullbackLocChartIso hlocL j).hom ≫ (D.baseChangeLoc hlocL).ι j := by
  let DL := D.baseChangeLoc hlocL
  let gL : Spec (.of L) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R L))
  let fi : pullback (pullback.fst D.str gL) (D.ι i) ⟶ pullback D.str gL :=
    pullback.fst (pullback.fst D.str gL) (D.ι i)
  let fj : pullback (pullback.fst D.str gL) (D.ι j) ⟶ pullback D.str gL :=
    pullback.fst (pullback.fst D.str gL) (D.ι j)
  let inv := D.pullbackLocIsoInv hlocL
  let fij := DL.toSchemeGlueData.f i j
  let tij := DL.toSchemeGlueData.t i j
  let fji := DL.toSchemeGlueData.f j i
  let cI := D.pullbackLocChartIso hlocL i
  let cJ := D.pullbackLocChartIso hlocL j
  have hL_compat : (fij ≫ cI.inv) ≫ fi = (fij ≫ DL.ι i) ≫ inv :=
    (Category.assoc fij cI.inv fi).trans <|
    (congrArg (fij ≫ ·) (D.pullbackLocChartIso_inv hlocL i)).trans <|
    (congrArg (fij ≫ ·) (D.ι_pullbackLocIsoInv hlocL i).symm).trans <|
    (Category.assoc fij (DL.ι i) inv).symm
  have hR_compat : (tij ≫ fji ≫ cJ.inv) ≫ fj = (fij ≫ DL.ι i) ≫ inv :=
    (Category.assoc tij (fji ≫ cJ.inv) fj).trans <|
    (congrArg (tij ≫ ·) ((Category.assoc fji cJ.inv fj).trans <|
      (congrArg (fji ≫ ·) (D.pullbackLocChartIso_inv hlocL j)).trans <|
      (congrArg (fji ≫ ·) (D.ι_pullbackLocIsoInv hlocL j).symm).trans <|
      (Category.assoc fji (DL.ι j) inv).symm)).trans <|
    (Category.assoc tij (fji ≫ DL.ι j) inv).symm.trans <|
    congrArg (· ≫ inv) (DL.toSchemeGlueData.glue_condition i j)
  let f_ij : DL.toSchemeGlueData.V (i, j) ⟶ pullback fi fj :=
    pullback.lift (fij ≫ cI.inv) (tij ≫ fji ≫ cJ.inv) (hL_compat.trans hR_compat.symm)
  have _ : IsOpenImmersion (D.ι i) := D.toSchemeGlueData.ι_isOpenImmersion i
  have _ : IsOpenImmersion (D.ι j) := D.toSchemeGlueData.ι_isOpenImmersion j
  have _ : IsOpenImmersion fi := inferInstance
  have _ : IsOpenImmersion fj := inferInstance
  have _ : IsOpenImmersion fij := DL.toSchemeGlueData.f_open i j
  have _ : IsIso f_ij := by
    have _ : IsOpenImmersion f_ij := by
      have _ : IsOpenImmersion (f_ij ≫ pullback.fst fi fj) := by
        rw [pullback.lift_fst]
        have _ : IsIso cI.inv := inferInstance
        exact @IsOpenImmersion.comp _ _ _ fij cI.inv (DL.toSchemeGlueData.f_open i j)
          (IsOpenImmersion.of_isIso cI.inv)
      exact IsOpenImmersion.of_comp _ (pullback.fst fi fj)
    refine isIso_of_isOpenImmersion_of_opensRange_eq_top f_ij (top_le_iff.mp fun x _ => ?_)
    let y : PrimeSpectrum (DL.A i) := (pullback.fst fi fj ≫ cI.hom).base x
    let y₀ : PrimeSpectrum (D.A i) :=
      (Spec.map (CommRingCat.ofHom (subalgebraBaseChangeLocIncl (L := L) (D.A i)))).base y
    have hlift_fst : ∀ k : D.J, D.pullbackLocChartLift hlocL k ≫ pullback.fst D.str gL =
        Spec.map (CommRingCat.ofHom (subalgebraBaseChangeLocIncl (L := L) (D.A k))) ≫ D.ι k :=
      fun k => pullback.lift_fst _ _ _
    have hy₀_in : (D.ι i).base y₀ ∈ (D.ι j).opensRange := by
      have hcomp_i : (pullback.fst fi fj ≫ cI.hom) ≫
          (Spec.map (CommRingCat.ofHom (subalgebraBaseChangeLocIncl (L := L) (D.A i))) ≫ D.ι i) =
          pullback.fst fi fj ≫ fi ≫ pullback.fst D.str gL :=
        (congrArg ((pullback.fst fi fj ≫ cI.hom) ≫ ·) (hlift_fst i).symm).trans <|
        (congrArg ((pullback.fst fi fj ≫ cI.hom) ≫ · ≫ pullback.fst D.str gL)
          (D.pullbackLocChartIso_inv hlocL i).symm).trans <|
        (Category.assoc (pullback.fst fi fj) cI.hom _).trans <|
        congrArg (pullback.fst fi fj ≫ ·)
          ((Category.assoc cI.hom (cI.inv ≫ fi) (pullback.fst D.str gL)).symm.trans <|
            congrArg (· ≫ pullback.fst D.str gL) (Iso.hom_inv_id_assoc cI fi))
      have heq1 : (D.ι i).base y₀ = (pullback.fst fi fj ≫ fi ≫ pullback.fst D.str gL).base x :=
        (Scheme.Hom.comp_apply (pullback.fst fi fj ≫ cI.hom)
          (Spec.map (CommRingCat.ofHom (subalgebraBaseChangeLocIncl (L := L) (D.A i))) ≫ D.ι i)
          x).symm.trans (congrArg (fun φ => φ.base x) hcomp_i)
      rw [heq1, ← Category.assoc, pullback.condition, Category.assoc]
      let z : PrimeSpectrum (DL.A j) := (pullback.snd fi fj ≫ cJ.hom).base x
      let z₀ : PrimeSpectrum (D.A j) :=
        (Spec.map (CommRingCat.ofHom (subalgebraBaseChangeLocIncl (L := L) (D.A j)))).base z
      have hcomp_j : (pullback.snd fi fj ≫ cJ.hom) ≫
          (Spec.map (CommRingCat.ofHom (subalgebraBaseChangeLocIncl (L := L) (D.A j))) ≫ D.ι j) =
          pullback.snd fi fj ≫ fj ≫ pullback.fst D.str gL :=
        (congrArg ((pullback.snd fi fj ≫ cJ.hom) ≫ ·) (hlift_fst j).symm).trans <|
        (congrArg ((pullback.snd fi fj ≫ cJ.hom) ≫ · ≫ pullback.fst D.str gL)
          (D.pullbackLocChartIso_inv hlocL j).symm).trans <|
        (Category.assoc (pullback.snd fi fj) cJ.hom _).trans <|
        congrArg (pullback.snd fi fj ≫ ·)
          ((Category.assoc cJ.hom (cJ.inv ≫ fj) (pullback.fst D.str gL)).symm.trans <|
            congrArg (· ≫ pullback.fst D.str gL) (Iso.hom_inv_id_assoc cJ fj))
      refine ⟨z₀, ?_⟩
      exact (Scheme.Hom.comp_apply (pullback.snd fi fj ≫ cJ.hom)
        (Spec.map (CommRingCat.ofHom (subalgebraBaseChangeLocIncl (L := L) (D.A j))) ≫ D.ι j)
        x).symm.trans (congrArg (fun φ => φ.base x) hcomp_j)
    have hy₀_loc : D.loc i j ∉ y₀.asIdeal := by
      obtain ⟨z₀, hz₀⟩ := hy₀_in
      have hpb : IsPullback (D.toSchemeGlueData.f i j)
          (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) (D.ι i) (D.ι j) :=
        ⟨⟨(D.toSchemeGlueData.glue_condition i j).symm.trans (Category.assoc _ _ _).symm⟩,
          ⟨D.toSchemeGlueData.vPullbackConeIsLimit i j⟩⟩
      obtain ⟨w, hw1, _⟩ := Scheme.exists_preimage_of_isPullback hpb y₀ z₀ hz₀.symm
      let _ : Algebra (D.A i) (D.A i ⊔ D.A j : Subalgebra R F) :=
        (Subalgebra.inclusion le_sup_left).toAlgebra
      have _ := D.isLoc i j
      have hrange := PrimeSpectrum.localization_away_comap_range
        (D.A i ⊔ D.A j : Subalgebra R F) (D.loc i j)
      change y₀ ∈ (PrimeSpectrum.basicOpen (D.loc i j) : Set (PrimeSpectrum (D.A i)))
      rw [← hrange]; exact ⟨w, hw1⟩
    have hy_loc : DL.loc i j ∉ y.asIdeal := hy₀_loc
    let _ : Algebra (DL.A i) (DL.A i ⊔ DL.A j : Subalgebra L F) :=
      (Subalgebra.inclusion le_sup_left).toAlgebra
    have _ := DL.isLoc i j
    have hy_range : y ∈ Set.range fij.base := by
      change y ∈ Set.range
        (PrimeSpectrum.comap (algebraMap (DL.A i) (DL.A i ⊔ DL.A j : Subalgebra L F)))
      rw [PrimeSpectrum.localization_away_comap_range _ (DL.loc i j)]
      exact hy_loc
    obtain ⟨w, hw⟩ := hy_range
    refine ⟨w, ?_⟩
    apply (pullback.fst fi fj ≫ cI.hom).isOpenEmbedding.injective
    have hcomp : f_ij ≫ pullback.fst fi fj ≫ cI.hom = fij :=
      (Category.assoc f_ij (pullback.fst fi fj) cI.hom).symm.trans <|
      (congrArg (· ≫ cI.hom) (pullback.lift_fst _ _ _)).trans <|
      (Category.assoc fij cI.inv cI.hom).trans <|
      (congrArg (fij ≫ ·) cI.inv_hom_id).trans <|
      Category.comp_id fij
    have hval : (pullback.fst fi fj ≫ cI.hom).base (f_ij.base w) = fij.base w :=
      (Scheme.Hom.comp_apply f_ij (pullback.fst fi fj ≫ cI.hom) w).symm.trans
        (congrArg (fun φ : DL.toSchemeGlueData.V (i, j) ⟶ Spec (.of (DL.A i)) => φ.base w) hcomp)
    exact hval.trans hw
  rw [← cancel_epi f_ij]
  have hLHS : f_ij ≫ pullback.fst fi fj ≫ cI.hom ≫ DL.ι i = fij ≫ DL.ι i :=
    (Category.assoc f_ij (pullback.fst fi fj) (cI.hom ≫ DL.ι i)).symm.trans <|
    (congrArg (· ≫ cI.hom ≫ DL.ι i) (pullback.lift_fst _ _ _)).trans <|
    (Category.assoc fij cI.inv (cI.hom ≫ DL.ι i)).trans <|
    congrArg (fij ≫ ·) (Iso.inv_hom_id_assoc cI (DL.ι i))
  have hRHS : f_ij ≫ pullback.snd fi fj ≫ cJ.hom ≫ DL.ι j = fij ≫ DL.ι i :=
    (Category.assoc f_ij (pullback.snd fi fj) (cJ.hom ≫ DL.ι j)).symm.trans <|
    (congrArg (· ≫ cJ.hom ≫ DL.ι j) (pullback.lift_snd _ _ _)).trans <|
    (Category.assoc tij (fji ≫ cJ.inv) (cJ.hom ≫ DL.ι j)).trans <|
    (congrArg (tij ≫ ·) ((Category.assoc fji cJ.inv (cJ.hom ≫ DL.ι j)).trans <|
      congrArg (fji ≫ ·) (Iso.inv_hom_id_assoc cJ (DL.ι j)))).trans <|
    DL.toSchemeGlueData.glue_condition i j
  exact hLHS.trans hRHS.symm

/-- Forward morphism `pullback D.str (Spec L → Spec R) ⟶ (D.baseChangeLoc hlocL).glued`. -/
def SubringGlueData.pullbackLocIsoHom {R L F : Type u} [CommRing R] [Field L] [Field F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (D : SubringGlueData R F) :
    pullback D.str (Spec.map (CommRingCat.ofHom (algebraMap R L))) ⟶
      (D.baseChangeLoc hlocL).glued :=
  let gL : Spec (.of L) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R L))
  let 𝒰 : (pullback D.str gL).OpenCover :=
    D.toSchemeGlueData.openCover.pullback₁ (pullback.fst D.str gL)
  Scheme.Cover.glueMorphisms 𝒰
    (fun (i : D.J) => (D.pullbackLocChartIso hlocL i).hom ≫ (D.baseChangeLoc hlocL).ι i)
    (fun (i : D.J) (j : D.J) => D.pullbackLocIsoHom_compat hlocL i j)

lemma SubringGlueData.ι_pullbackLocIsoHom {R L F : Type u} [CommRing R] [Field L] [Field F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (D : SubringGlueData R F) (i : D.J) :
    pullback.fst (pullback.fst D.str (Spec.map (CommRingCat.ofHom (algebraMap R L)))) (D.ι i) ≫
      D.pullbackLocIsoHom hlocL =
      (D.pullbackLocChartIso hlocL i).hom ≫ (D.baseChangeLoc hlocL).ι i := by
  dsimp only [pullbackLocIsoHom]
  exact Scheme.Cover.ι_glueMorphisms
    (D.toSchemeGlueData.openCover.pullback₁
      (pullback.fst D.str (Spec.map (CommRingCat.ofHom (algebraMap R L))))) _ _ i

/-- Canonical isomorphism `pullback D.str (Spec L → Spec R) ≅ (D.baseChangeLoc hlocL).glued`
over `Spec L`. -/
def SubringGlueData.pullbackLocIso {R L F : Type u} [CommRing R] [Field L] [Field F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (D : SubringGlueData R F) :
    pullback D.str (Spec.map (CommRingCat.ofHom (algebraMap R L))) ≅
      (D.baseChangeLoc hlocL).glued where
  hom := D.pullbackLocIsoHom hlocL
  inv := D.pullbackLocIsoInv hlocL
  hom_inv_id := by
    let DL := D.baseChangeLoc hlocL
    let gL : Spec (.of L) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R L))
    let 𝒰 : (pullback D.str gL).OpenCover :=
      D.toSchemeGlueData.openCover.pullback₁ (pullback.fst D.str gL)
    refine Scheme.Cover.hom_ext 𝒰 _ _ fun (i : D.J) => ?_
    let fi : pullback (pullback.fst D.str gL) (D.ι i) ⟶ pullback D.str gL :=
      pullback.fst (pullback.fst D.str gL) (D.ι i)
    change fi ≫ D.pullbackLocIsoHom hlocL ≫ D.pullbackLocIsoInv hlocL = fi ≫ 𝟙 _
    have h1 : fi ≫ D.pullbackLocIsoHom hlocL =
        (D.pullbackLocChartIso hlocL i).hom ≫ DL.ι i :=
      D.ι_pullbackLocIsoHom hlocL i
    have h2 : DL.ι i ≫ D.pullbackLocIsoInv hlocL = D.pullbackLocChartLift hlocL i :=
      D.ι_pullbackLocIsoInv hlocL i
    have h3 : (D.pullbackLocChartIso hlocL i).inv ≫ fi = D.pullbackLocChartLift hlocL i :=
      D.pullbackLocChartIso_inv hlocL i
    exact
      (Category.assoc fi (D.pullbackLocIsoHom hlocL) (D.pullbackLocIsoInv hlocL)).symm.trans <|
      (congrArg (· ≫ D.pullbackLocIsoInv hlocL) h1).trans <|
      (Category.assoc (D.pullbackLocChartIso hlocL i).hom (DL.ι i)
        (D.pullbackLocIsoInv hlocL)).trans <|
      (congrArg ((D.pullbackLocChartIso hlocL i).hom ≫ ·) (h2.trans h3.symm)).trans <|
      (Iso.hom_inv_id_assoc (D.pullbackLocChartIso hlocL i) fi).trans (Category.comp_id fi).symm
  inv_hom_id := by
    let DL := D.baseChangeLoc hlocL
    let gL : Spec (.of L) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R L))
    refine DL.glued_hom_ext fun i => ?_
    let fi : pullback (pullback.fst D.str gL) (D.ι i) ⟶ pullback D.str gL :=
      pullback.fst (pullback.fst D.str gL) (D.ι i)
    have h1 : DL.ι i ≫ D.pullbackLocIsoInv hlocL = D.pullbackLocChartLift hlocL i :=
      D.ι_pullbackLocIsoInv hlocL i
    have h2 : (D.pullbackLocChartIso hlocL i).inv ≫ fi = D.pullbackLocChartLift hlocL i :=
      D.pullbackLocChartIso_inv hlocL i
    have h3 : fi ≫ D.pullbackLocIsoHom hlocL =
        (D.pullbackLocChartIso hlocL i).hom ≫ DL.ι i :=
      D.ι_pullbackLocIsoHom hlocL i
    exact
      (Category.assoc (DL.ι i) (D.pullbackLocIsoInv hlocL)
        (D.pullbackLocIsoHom hlocL)).symm.trans <|
      (congrArg (· ≫ D.pullbackLocIsoHom hlocL) (h1.trans h2.symm)).trans <|
      (Category.assoc (D.pullbackLocChartIso hlocL i).inv fi
        (D.pullbackLocIsoHom hlocL)).trans <|
      (congrArg ((D.pullbackLocChartIso hlocL i).inv ≫ ·) h3).trans <|
      (Iso.inv_hom_id_assoc (D.pullbackLocChartIso hlocL i) (DL.ι i)).trans
        (Category.comp_id (DL.ι i)).symm

lemma SubringGlueData.ι_pullbackLocIso_inv {R L F : Type u} [CommRing R] [Field L] [Field F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (D : SubringGlueData R F) (i : D.J) :
    (D.baseChangeLoc hlocL).ι i ≫ (D.pullbackLocIso hlocL).inv =
      pullback.lift
        (Spec.map (CommRingCat.ofHom (subalgebraBaseChangeLocIncl (L := L) (D.A i))) ≫ D.ι i)
        (Spec.map (CommRingCat.ofHom (algebraMap L ((D.baseChangeLoc hlocL).A i))))
        (by
          rw [Category.assoc, D.ι_str, ← Spec.map_comp, ← Spec.map_comp]
          refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
          exact RingHom.ext fun r => Subtype.ext (IsScalarTower.algebraMap_apply R L F r)) :=
  D.ι_pullbackLocIsoInv hlocL i

lemma SubringGlueData.pullbackLocIso_over {R L F : Type u} [CommRing R] [Field L] [Field F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (D : SubringGlueData R F) :
    (D.pullbackLocIso hlocL).hom ≫ (D.baseChangeLoc hlocL).str =
      pullback.snd D.str (Spec.map (CommRingCat.ofHom (algebraMap R L))) := by
  rw [← Iso.eq_inv_comp]
  refine (D.baseChangeLoc hlocL).glued_hom_ext fun i => ?_
  rw [(D.baseChangeLoc hlocL).ι_str, ← Category.assoc,
    D.ι_pullbackLocIso_inv hlocL i, pullback.lift_snd]

end BaseChangeLoc

end SimplyBranched.Conductors.DDMM
