/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreRingOps

/-!
# Fiber-Product Algebra `AlgFiberProd` (`D₁ ×_E D₂`) for 1-Node and 2-Node Charts

Proves reducedness, finiteness of `AlgFiberProd ↪ D₁ × D₂`, away-localization isomorphisms at
non-nodal primes, and `RingFiberProd` stalk isomorphisms at nodal primes for both `E = k` and
`E = k × k`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open scoped Polynomial TensorProduct

universe u

/-! ## Section 2: `AlgFiberProd` (`D₁ ×_E D₂`) for 1-Node (`E = k`) and 2-Node (`E = k × k`) Charts -/

section AlgFiberProdTheory

variable {k E D₁ D₂ : Type u} [Field k] [CommRing E] [Algebra k E]
  [CommRing D₁] [Algebra k D₁] [CommRing D₂] [Algebra k D₂]

/-- The `k`-subalgebra `D₁ ×_E D₂ = { (x, y) ∈ D₁ × D₂ | π₁ x = π₂ y }`. -/
def AlgFiberProd (π₁ : D₁ →ₐ[k] E) (π₂ : D₂ →ₐ[k] E) : Subalgebra k (D₁ × D₂) where
  carrier := { p | π₁ p.1 = π₂ p.2 }
  mul_mem' {a b} ha hb := by
    change π₁ a.1 = π₂ a.2 at ha
    change π₁ b.1 = π₂ b.2 at hb
    show π₁ (a.1 * b.1) = π₂ (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  one_mem' := by show π₁ 1 = π₂ 1; rw [map_one, map_one]
  add_mem' {a b} ha hb := by
    change π₁ a.1 = π₂ a.2 at ha
    change π₁ b.1 = π₂ b.2 at hb
    show π₁ (a.1 + b.1) = π₂ (a.2 + b.2)
    rw [map_add, map_add, ha, hb]
  zero_mem' := by show π₁ 0 = π₂ 0; rw [map_zero, map_zero]
  algebraMap_mem' c := by show π₁ (algebraMap k D₁ c) = π₂ (algebraMap k D₂ c); rw [π₁.commutes, π₂.commutes]

@[simp] lemma mem_algFiberProd {π₁ : D₁ →ₐ[k] E} {π₂ : D₂ →ₐ[k] E} {p : D₁ × D₂} :
    p ∈ AlgFiberProd π₁ π₂ ↔ π₁ p.1 = π₂ p.2 := Iff.rfl

lemma algFiberProd_isReduced (π₁ : D₁ →ₐ[k] E) (π₂ : D₂ →ₐ[k] E)
    [IsReduced D₁] [IsReduced D₂] : IsReduced (AlgFiberProd π₁ π₂) := by
  have _ : IsReduced (D₁ × D₂) := ⟨fun ⟨a, b⟩ ⟨n, hn⟩ =>
    Prod.ext (IsReduced.eq_zero a ⟨n, congrArg Prod.fst hn⟩)
      (IsReduced.eq_zero b ⟨n, congrArg Prod.snd hn⟩)⟩
  exact isReduced_of_injective (AlgFiberProd π₁ π₂).val Subtype.val_injective

lemma algFiberProd_module_finite (π₁ : D₁ →ₐ[k] E) (π₂ : D₂ →ₐ[k] E)
    (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂) [Module.Finite k E] :
    let _ : Algebra (AlgFiberProd π₁ π₂) (D₁ × D₂) := (AlgFiberProd π₁ π₂).val.toAlgebra
    Module.Finite (AlgFiberProd π₁ π₂) (D₁ × D₂) := by
  intro _
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := k) (M := E)
  let lift₁ : E → D₁ := fun e => (hsurj₁ e).choose
  let lift₂ : E → D₂ := fun e => (hsurj₂ e).choose
  let G : Finset (D₁ × D₂) :=
    insert (1, 0) (insert (0, 1) (S.image (fun e => (lift₁ e, (0 : D₂))) ∪ S.image (fun e => ((0 : D₁), lift₂ e))))
  refine ⟨⟨G, (Submodule.eq_top_iff' (p := Submodule.span (AlgFiberProd π₁ π₂) (G : Set (D₁ × D₂)))).mpr fun p => ?_⟩⟩
  have h1_mem : π₁ p.1 ∈ Submodule.span k (S : Set E) := hS.symm ▸ trivial
  have h2_mem : π₂ p.2 ∈ Submodule.span k (S : Set E) := hS.symm ▸ trivial
  obtain ⟨f₁, hf₁⟩ := (Finsupp.mem_span_iff_linearCombination k (S : Set E) (π₁ p.1)).mp h1_mem
  obtain ⟨f₂, hf₂⟩ := (Finsupp.mem_span_iff_linearCombination k (S : Set E) (π₂ p.2)).mp h2_mem
  let a₁ : D₁ := f₁.sum fun e c => c • lift₁ e.1
  let a₂ : D₂ := f₂.sum fun e c => c • lift₂ e.1
  have hπ₁_a₁ : π₁ a₁ = π₁ p.1 := by
    dsimp only [a₁]; rw [map_finsuppSum]
    convert hf₁ using 1
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun e _ => ?_
    rw [map_smul, (hsurj₁ e.1).choose_spec]
  have hπ₂_a₂ : π₂ a₂ = π₂ p.2 := by
    dsimp only [a₂]; rw [map_finsuppSum]
    convert hf₂ using 1
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun e _ => ?_
    rw [map_smul, (hsurj₂ e.1).choose_spec]
  let d₁ : AlgFiberProd π₁ π₂ := ⟨(p.1 - a₁, 0), by show π₁ (p.1 - a₁) = π₂ 0; rw [map_sub, hπ₁_a₁, sub_self, map_zero]⟩
  let d₂ : AlgFiberProd π₁ π₂ := ⟨(0, p.2 - a₂), by show π₁ 0 = π₂ (p.2 - a₂); rw [map_sub, hπ₂_a₂, sub_self, map_zero]⟩
  have hp_eq : p = d₁ • ((1, 0) : D₁ × D₂) + d₂ • ((0, 1) : D₁ × D₂) +
      f₁.sum (fun e c => algebraMap k (AlgFiberProd π₁ π₂) c • (lift₁ e.1, (0 : D₂))) +
      f₂.sum (fun e c => algebraMap k (AlgFiberProd π₁ π₂) c • ((0 : D₁), lift₂ e.1)) := by
    have hsum₁ : f₁.sum (fun e c => algebraMap k (AlgFiberProd π₁ π₂) c • (lift₁ e.1, (0 : D₂))) = (a₁, 0) := by
      dsimp only [a₁]; rw [Finsupp.sum, Finsupp.sum]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; refine Finset.sum_congr rfl fun e _ => ?_; simp [Algebra.smul_def]
      · rw [Prod.snd_sum]; exact Finset.sum_eq_zero fun e _ => by simp [Algebra.smul_def]
    have hsum₂ : f₂.sum (fun e c => algebraMap k (AlgFiberProd π₁ π₂) c • ((0 : D₁), lift₂ e.1)) = (0, a₂) := by
      dsimp only [a₂]; rw [Finsupp.sum, Finsupp.sum]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; exact Finset.sum_eq_zero fun e _ => by simp [Algebra.smul_def]
      · rw [Prod.snd_sum]; refine Finset.sum_congr rfl fun e _ => ?_; simp [Algebra.smul_def]
    rw [hsum₁, hsum₂]
    refine Prod.ext ?_ ?_
    · change p.1 = (p.1 - a₁) * 1 + 0 * 0 + a₁ + 0; ring
    · change p.2 = 0 * 0 + (p.2 - a₂) * 1 + 0 + a₂; ring
  rw [hp_eq]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  · rw [Finsupp.sum]; exact sum_mem fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ e.2))))))
  · rw [Finsupp.sum]; exact sum_mem fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ e.2))))))

/-- Away from `(x, 0) ∈ AlgFiberProd` with `x ∈ ker π₁`, `AlgFiberProd[(x, 0)⁻¹] ≃+* D₁[x⁻¹]`
and `AlgFiberProd[(x, 0)⁻¹] ≃+* (D₁ × D₂)[(x, 0)⁻¹]`. -/
lemma algFiberProd_away_left_iso (π₁ : D₁ →ₐ[k] E) (π₂ : D₂ →ₐ[k] E)
    {x : D₁} (hx : π₁ x = 0) :
    let f : AlgFiberProd π₁ π₂ := ⟨(x, 0), by simp [hx]⟩
    let _ : Algebra (AlgFiberProd π₁ π₂) (D₁ × D₂) := (AlgFiberProd π₁ π₂).val.toAlgebra
    let _ : Algebra (AlgFiberProd π₁ π₂) (Localization.Away x) :=
      ((algebraMap D₁ (Localization.Away x)).comp ((RingHom.fst D₁ D₂).comp (AlgFiberProd π₁ π₂).val.toRingHom)).toAlgebra
    IsLocalization.Away f (Localization.Away x) ∧
      Function.Bijective (IsLocalization.Away.map (Localization.Away f)
        (Localization.Away ((AlgFiberProd π₁ π₂).val.toRingHom f))
        (AlgFiberProd π₁ π₂).val.toRingHom f) := by
  intro f _ _
  let g : AlgFiberProd π₁ π₂ →+* D₁ × D₂ := (AlgFiberProd π₁ π₂).val.toRingHom
  let gf : D₁ × D₂ := g f
  have hloc₁ : IsLocalization.Away f (Localization.Away x) := by
    refine IsLocalization.Away.mk f ?_ ?_ ?_
    · exact IsLocalization.Away.algebraMap_isUnit x
    · intro z
      obtain ⟨d, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers x) z
      let yx : Submonoid.powers x := ⟨x ^ n, n, rfl⟩
      have hmk : IsLocalization.mk' (Localization.Away x) d yx * algebraMap D₁ (Localization.Away x) (x ^ n) =
          algebraMap D₁ (Localization.Away x) d := IsLocalization.mk'_spec (Localization.Away x) d yx
      refine ⟨n + 1, ⟨(x * d, 0), by show π₁ (x * d) = π₂ 0; rw [map_mul, hx, zero_mul, map_zero]⟩, ?_⟩
      change IsLocalization.mk' (Localization.Away x) d yx * algebraMap D₁ (Localization.Away x) x ^ (n + 1) =
        algebraMap D₁ (Localization.Away x) (x * d)
      rw [pow_succ, ← map_pow, ← mul_assoc, hmk, map_mul, mul_comm]
    · intro a b hab
      have h1 : algebraMap D₁ (Localization.Away x) a.1.1 = algebraMap D₁ (Localization.Away x) b.1.1 := hab
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers x) (Localization.Away x)).mp h1
      refine ⟨n + 1, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change x ^ (n + 1) * a.1.1 = x ^ (n + 1) * b.1.1
        rw [pow_succ, mul_assoc, mul_assoc, mul_comm x a.1.1, mul_comm x b.1.1, ← mul_assoc, ← mul_assoc]
        exact congrArg (· * x) hn
      · change (0 : D₂) ^ (n + 1) * a.1.2 = (0 : D₂) ^ (n + 1) * b.1.2
        rw [zero_pow (Nat.succ_ne_zero n), zero_mul, zero_mul]
  let _ : Algebra (D₁ × D₂) (Localization.Away x) :=
    ((algebraMap D₁ (Localization.Away x)).comp (RingHom.fst D₁ D₂)).toAlgebra
  have hloc₂ : IsLocalization.Away gf (Localization.Away x) := by
    refine IsLocalization.Away.mk gf ?_ ?_ ?_
    · exact IsLocalization.Away.algebraMap_isUnit x
    · intro z
      obtain ⟨d, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers x) z
      let yx : Submonoid.powers x := ⟨x ^ n, n, rfl⟩
      have hmk : IsLocalization.mk' (Localization.Away x) d yx * algebraMap D₁ (Localization.Away x) (x ^ n) =
          algebraMap D₁ (Localization.Away x) d := IsLocalization.mk'_spec (Localization.Away x) d yx
      refine ⟨n, (d, 0), ?_⟩
      change IsLocalization.mk' (Localization.Away x) d yx * algebraMap D₁ (Localization.Away x) x ^ n =
        algebraMap D₁ (Localization.Away x) d
      rw [← map_pow, hmk]
    · intro a b hab
      have h1 : algebraMap D₁ (Localization.Away x) a.1 = algebraMap D₁ (Localization.Away x) b.1 := hab
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers x) (Localization.Away x)).mp h1
      refine ⟨n + 1, Prod.ext ?_ ?_⟩
      · change x ^ (n + 1) * a.1 = x ^ (n + 1) * b.1
        rw [pow_succ, mul_assoc, mul_assoc, mul_comm x a.1, mul_comm x b.1, ← mul_assoc, ← mul_assoc]
        exact congrArg (· * x) hn
      · change (0 : D₂) ^ (n + 1) * a.2 = (0 : D₂) ^ (n + 1) * b.2
        rw [zero_pow (Nat.succ_ne_zero n), zero_mul, zero_mul]
  refine ⟨hloc₁, ?_⟩
  have _ : IsLocalization.Away f (Localization.Away x) := hloc₁
  have _ : IsLocalization.Away gf (Localization.Away x) := hloc₂
  let e₁ : Localization.Away f ≃+* Localization.Away x :=
    (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) (Localization.Away x)).toRingEquiv
  let e₂ : Localization.Away gf ≃+* Localization.Away x :=
    (IsLocalization.algEquiv (Submonoid.powers gf) (Localization.Away gf) (Localization.Away x)).toRingEquiv
  have hcomp : e₂.toRingHom.comp (IsLocalization.Away.map (Localization.Away f) (Localization.Away gf) g f) =
      e₁.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    ext a
    change e₂ (IsLocalization.Away.map (Localization.Away f) (Localization.Away gf) g f
        (algebraMap (AlgFiberProd π₁ π₂) (Localization.Away f) a)) =
      e₁ (algebraMap (AlgFiberProd π₁ π₂) (Localization.Away f) a)
    have h1 : IsLocalization.Away.map (Localization.Away f) (Localization.Away gf) g f
        (algebraMap (AlgFiberProd π₁ π₂) (Localization.Away f) a) =
        algebraMap (D₁ × D₂) (Localization.Away gf) (g a) :=
      IsLocalization.map_eq _ a
    rw [h1]
    change (IsLocalization.algEquiv (Submonoid.powers gf) (Localization.Away gf) (Localization.Away x))
        (algebraMap (D₁ × D₂) (Localization.Away gf) (g a)) =
      (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) (Localization.Away x))
        (algebraMap (AlgFiberProd π₁ π₂) (Localization.Away f) a)
    rw [AlgEquiv.commutes, AlgEquiv.commutes]; rfl
  have heq : (IsLocalization.Away.map (Localization.Away f) (Localization.Away gf) g f : _ → _) = e₂.symm ∘ e₁ := by
    ext z; apply e₂.injective
    have := congrArg (fun φ : _ →+* _ => φ z) hcomp
    simpa using this
  rw [heq]; exact e₂.symm.bijective.comp e₁.bijective

/-- Symmetric right-side away localization isomorphism for `(0, y) ∈ AlgFiberProd` with `y ∈ ker π₂`. -/
lemma algFiberProd_away_right_iso (π₁ : D₁ →ₐ[k] E) (π₂ : D₂ →ₐ[k] E)
    {y : D₂} (hy : π₂ y = 0) :
    let f : AlgFiberProd π₁ π₂ := ⟨(0, y), by simp [hy]⟩
    let _ : Algebra (AlgFiberProd π₁ π₂) (D₁ × D₂) := (AlgFiberProd π₁ π₂).val.toAlgebra
    let _ : Algebra (AlgFiberProd π₁ π₂) (Localization.Away y) :=
      ((algebraMap D₂ (Localization.Away y)).comp ((RingHom.snd D₁ D₂).comp (AlgFiberProd π₁ π₂).val.toRingHom)).toAlgebra
    IsLocalization.Away f (Localization.Away y) ∧
      Function.Bijective (IsLocalization.Away.map (Localization.Away f)
        (Localization.Away ((AlgFiberProd π₁ π₂).val.toRingHom f))
        (AlgFiberProd π₁ π₂).val.toRingHom f) := by
  intro f _ _
  let g : AlgFiberProd π₁ π₂ →+* D₁ × D₂ := (AlgFiberProd π₁ π₂).val.toRingHom
  let gf : D₁ × D₂ := g f
  have hloc₁ : IsLocalization.Away f (Localization.Away y) := by
    refine IsLocalization.Away.mk f ?_ ?_ ?_
    · exact IsLocalization.Away.algebraMap_isUnit y
    · intro z
      obtain ⟨d, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers y) z
      let yy : Submonoid.powers y := ⟨y ^ n, n, rfl⟩
      have hmk : IsLocalization.mk' (Localization.Away y) d yy * algebraMap D₂ (Localization.Away y) (y ^ n) =
          algebraMap D₂ (Localization.Away y) d := IsLocalization.mk'_spec (Localization.Away y) d yy
      refine ⟨n + 1, ⟨(0, y * d), by show π₁ 0 = π₂ (y * d); rw [map_mul, hy, zero_mul, map_zero]⟩, ?_⟩
      change IsLocalization.mk' (Localization.Away y) d yy * algebraMap D₂ (Localization.Away y) y ^ (n + 1) =
        algebraMap D₂ (Localization.Away y) (y * d)
      rw [pow_succ, ← map_pow, ← mul_assoc, hmk, map_mul, mul_comm]
    · intro a b hab
      have h1 : algebraMap D₂ (Localization.Away y) a.1.2 = algebraMap D₂ (Localization.Away y) b.1.2 := hab
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers y) (Localization.Away y)).mp h1
      refine ⟨n + 1, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change (0 : D₁) ^ (n + 1) * a.1.1 = (0 : D₁) ^ (n + 1) * b.1.1
        rw [zero_pow (Nat.succ_ne_zero n), zero_mul, zero_mul]
      · change y ^ (n + 1) * a.1.2 = y ^ (n + 1) * b.1.2
        rw [pow_succ, mul_assoc, mul_assoc, mul_comm y a.1.2, mul_comm y b.1.2, ← mul_assoc, ← mul_assoc]
        exact congrArg (· * y) hn
  let _ : Algebra (D₁ × D₂) (Localization.Away y) :=
    ((algebraMap D₂ (Localization.Away y)).comp (RingHom.snd D₁ D₂)).toAlgebra
  have hloc₂ : IsLocalization.Away gf (Localization.Away y) := by
    refine IsLocalization.Away.mk gf ?_ ?_ ?_
    · exact IsLocalization.Away.algebraMap_isUnit y
    · intro z
      obtain ⟨d, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers y) z
      let yy : Submonoid.powers y := ⟨y ^ n, n, rfl⟩
      have hmk : IsLocalization.mk' (Localization.Away y) d yy * algebraMap D₂ (Localization.Away y) (y ^ n) =
          algebraMap D₂ (Localization.Away y) d := IsLocalization.mk'_spec (Localization.Away y) d yy
      refine ⟨n, (0, d), ?_⟩
      change IsLocalization.mk' (Localization.Away y) d yy * algebraMap D₂ (Localization.Away y) y ^ n =
        algebraMap D₂ (Localization.Away y) d
      rw [← map_pow, hmk]
    · intro a b hab
      have h1 : algebraMap D₂ (Localization.Away y) a.2 = algebraMap D₂ (Localization.Away y) b.2 := hab
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers y) (Localization.Away y)).mp h1
      refine ⟨n + 1, Prod.ext ?_ ?_⟩
      · change (0 : D₁) ^ (n + 1) * a.1 = (0 : D₁) ^ (n + 1) * b.1
        rw [zero_pow (Nat.succ_ne_zero n), zero_mul, zero_mul]
      · change y ^ (n + 1) * a.2 = y ^ (n + 1) * b.2
        rw [pow_succ, mul_assoc, mul_assoc, mul_comm y a.2, mul_comm y b.2, ← mul_assoc, ← mul_assoc]
        exact congrArg (· * y) hn
  refine ⟨hloc₁, ?_⟩
  have _ : IsLocalization.Away f (Localization.Away y) := hloc₁
  have _ : IsLocalization.Away gf (Localization.Away y) := hloc₂
  let e₁ : Localization.Away f ≃+* Localization.Away y :=
    (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) (Localization.Away y)).toRingEquiv
  let e₂ : Localization.Away gf ≃+* Localization.Away y :=
    (IsLocalization.algEquiv (Submonoid.powers gf) (Localization.Away gf) (Localization.Away y)).toRingEquiv
  have hcomp : e₂.toRingHom.comp (IsLocalization.Away.map (Localization.Away f) (Localization.Away gf) g f) =
      e₁.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    ext a
    change e₂ (IsLocalization.Away.map (Localization.Away f) (Localization.Away gf) g f
        (algebraMap (AlgFiberProd π₁ π₂) (Localization.Away f) a)) =
      e₁ (algebraMap (AlgFiberProd π₁ π₂) (Localization.Away f) a)
    have h1 : IsLocalization.Away.map (Localization.Away f) (Localization.Away gf) g f
        (algebraMap (AlgFiberProd π₁ π₂) (Localization.Away f) a) =
        algebraMap (D₁ × D₂) (Localization.Away gf) (g a) :=
      IsLocalization.map_eq _ a
    rw [h1]
    change (IsLocalization.algEquiv (Submonoid.powers gf) (Localization.Away gf) (Localization.Away y))
        (algebraMap (D₁ × D₂) (Localization.Away gf) (g a)) =
      (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) (Localization.Away y))
        (algebraMap (AlgFiberProd π₁ π₂) (Localization.Away f) a)
    rw [AlgEquiv.commutes, AlgEquiv.commutes]; rfl
  have heq : (IsLocalization.Away.map (Localization.Away f) (Localization.Away gf) g f : _ → _) = e₂.symm ∘ e₁ := by
    ext z; apply e₂.injective
    have := congrArg (fun φ : _ →+* _ => φ z) hcomp
    simpa using this
  rw [heq]; exact e₂.symm.bijective.comp e₁.bijective

/-- The single nodal maximal ideal of `AlgFiberProd π₁ π₂` when `E = k`. -/
def nodeIdeal1 (π₁ : D₁ →ₐ[k] k) (π₂ : D₂ →ₐ[k] k) : Ideal (AlgFiberProd π₁ π₂) :=
  RingHom.ker (π₁.toRingHom.comp ((RingHom.fst D₁ D₂).comp (AlgFiberProd π₁ π₂).val.toRingHom))

lemma nodeIdeal1_isMaximal (π₁ : D₁ →ₐ[k] k) (π₂ : D₂ →ₐ[k] k) :
    (nodeIdeal1 π₁ π₂).IsMaximal := by
  have hsurj : Function.Surjective (π₁.toRingHom.comp ((RingHom.fst D₁ D₂).comp (AlgFiberProd π₁ π₂).val.toRingHom)) :=
    fun c => ⟨algebraMap k (AlgFiberProd π₁ π₂) c, by simp⟩
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

/-- At the single node `nodeIdeal1 π₁ π₂`, the localization is `RingFiberProd` of the localizations. -/
def algFiberProd1_atNode_equiv (π₁ : D₁ →ₐ[k] k) (π₂ : D₂ →ₐ[k] k) :
    let I₁ := RingHom.ker π₁.toRingHom
    let I₂ := RingHom.ker π₂.toRingHom
    have _ : I₁.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨algebraMap k D₁ c, by simp⟩)
    have _ : I₂.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨algebraMap k D₂ c, by simp⟩)
    have _ : (nodeIdeal1 π₁ π₂).IsMaximal := nodeIdeal1_isMaximal π₁ π₂
    let p₁ : Localization.AtPrime I₁ →+* k := IsLocalization.lift (M := I₁.primeCompl)
      (g := π₁.toRingHom) (fun s => isUnit_iff_ne_zero.mpr (fun h0 => (Ideal.mem_primeCompl_iff.mp s.2) (RingHom.mem_ker.mpr h0)))
    let p₂ : Localization.AtPrime I₂ →+* k := IsLocalization.lift (M := I₂.primeCompl)
      (g := π₂.toRingHom) (fun s => isUnit_iff_ne_zero.mpr (fun h0 => (Ideal.mem_primeCompl_iff.mp s.2) (RingHom.mem_ker.mpr h0)))
    Localization.AtPrime (nodeIdeal1 π₁ π₂) ≃+* RingFiberProd p₁ p₂ := by
  intro I₁ I₂ _ _ _ p₁ p₂
  let FP := AlgFiberProd π₁ π₂
  let m := nodeIdeal1 π₁ π₂
  let m₁ : FP →+* Localization.AtPrime I₁ :=
    (algebraMap D₁ (Localization.AtPrime I₁)).comp ((RingHom.fst D₁ D₂).comp FP.val.toRingHom)
  let m₂ : FP →+* Localization.AtPrime I₂ :=
    (algebraMap D₂ (Localization.AtPrime I₂)).comp ((RingHom.snd D₁ D₂).comp FP.val.toRingHom)
  let toFP : FP →+* RingFiberProd p₁ p₂ :=
    { toFun := fun a => ⟨(m₁ a, m₂ a), by
        change p₁ (algebraMap D₁ (Localization.AtPrime I₁) a.1.1) =
          p₂ (algebraMap D₂ (Localization.AtPrime I₂) a.1.2)
        dsimp only [p₁, p₂]
        rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
        exact a.2⟩
      map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
      map_mul' := fun _ _ => Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))
      map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
      map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _)) }
  have hm_unit : ∀ s : m.primeCompl, IsUnit (toFP s.1) := fun s => by
    have hs1 : s.1.1.1 ∈ I₁.primeCompl := s.2
    have hs2 : s.1.1.2 ∈ I₂.primeCompl := fun h2 => s.2 (by
      change π₁ s.1.1.1 = 0; rw [s.1.2]; exact h2)
    obtain ⟨u₁, hu₁⟩ := IsLocalization.map_units (Localization.AtPrime I₁) ⟨s.1.1.1, hs1⟩
    obtain ⟨u₂, hu₂⟩ := IsLocalization.map_units (Localization.AtPrime I₂) ⟨s.1.1.2, hs2⟩
    have hinv_eq : p₁ (u₁⁻¹ : _ˣ).1 = p₂ (u₂⁻¹ : _ˣ).1 := by
      have hne : π₁ s.1.1.1 ≠ 0 := hs1
      have h1 : π₁ s.1.1.1 * p₁ (u₁⁻¹ : _ˣ).1 = 1 := by
        have hl : p₁ (algebraMap D₁ (Localization.AtPrime I₁) s.1.1.1) = π₁ s.1.1.1 :=
          IsLocalization.lift_eq (M := I₁.primeCompl) (g := π₁.toRingHom) _ s.1.1.1
        rw [← hl, ← map_mul,
          show algebraMap D₁ (Localization.AtPrime I₁) s.1.1.1 = u₁.1 from hu₁.symm, Units.mul_inv, map_one]
      have h2 : π₂ s.1.1.2 * p₂ (u₂⁻¹ : _ˣ).1 = 1 := by
        have hl : p₂ (algebraMap D₂ (Localization.AtPrime I₂) s.1.1.2) = π₂ s.1.1.2 :=
          IsLocalization.lift_eq (M := I₂.primeCompl) (g := π₂.toRingHom) _ s.1.1.2
        rw [← hl, ← map_mul,
          show algebraMap D₂ (Localization.AtPrime I₂) s.1.1.2 = u₂.1 from hu₂.symm, Units.mul_inv, map_one]
      rw [← s.1.2] at h2
      exact mul_left_cancel₀ hne (h1.trans h2.symm)
    refine isUnit_iff_exists_inv.mpr ⟨⟨((u₁⁻¹ : _ˣ).1, (u₂⁻¹ : _ˣ).1), hinv_eq⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change algebraMap D₁ _ s.1.1.1 * (u₁⁻¹ : _ˣ).1 = 1; rw [← hu₁, Units.mul_inv]
    · change algebraMap D₂ _ s.1.1.2 * (u₂⁻¹ : _ˣ).1 = 1; rw [← hu₂, Units.mul_inv]
  let fwd : Localization.AtPrime m →+* RingFiberProd p₁ p₂ := IsLocalization.lift hm_unit
  refine RingEquiv.ofBijective fwd ⟨?_, ?_⟩
  · -- Injective
    intro z₁ z₂ h12
    obtain ⟨a₁, s₁, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl z₁
    obtain ⟨a₂, s₂, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl z₂
    have hmul : fwd (algebraMap FP _ (s₂.1 * a₁)) = fwd (algebraMap FP _ (s₁.1 * a₂)) := by
      have hmk1 := IsLocalization.mk'_spec (Localization.AtPrime m) a₁ s₁
      have hmk2 := IsLocalization.mk'_spec (Localization.AtPrime m) a₂ s₂
      calc fwd (algebraMap FP _ (s₂.1 * a₁))
          = fwd (algebraMap FP _ s₂.1 * (IsLocalization.mk' _ a₁ s₁ * algebraMap FP _ s₁.1)) := by
              rw [hmk1, map_mul]
        _ = fwd (algebraMap FP _ s₁.1 * (IsLocalization.mk' _ a₂ s₂ * algebraMap FP _ s₂.1)) := by
              change fwd (IsLocalization.mk' (Localization.AtPrime m) a₁ s₁) =
                fwd (IsLocalization.mk' (Localization.AtPrime m) a₂ s₂) at h12
              rw [map_mul, map_mul, map_mul, map_mul, h12]; ring
        _ = fwd (algebraMap FP _ (s₁.1 * a₂)) := by rw [hmk2, map_mul (algebraMap FP _)]
    rw [IsLocalization.lift_eq, IsLocalization.lift_eq] at hmul
    have hL : algebraMap D₁ (Localization.AtPrime I₁) (s₂.1.1.1 * a₁.1.1) =
        algebraMap D₁ (Localization.AtPrime I₁) (s₁.1.1.1 * a₂.1.1) :=
      congrArg (fun q : RingFiberProd p₁ p₂ => q.1.1) hmul
    have hR : algebraMap D₂ (Localization.AtPrime I₂) (s₂.1.1.2 * a₁.1.2) =
        algebraMap D₂ (Localization.AtPrime I₂) (s₁.1.1.2 * a₂.1.2) :=
      congrArg (fun q : RingFiberProd p₁ p₂ => q.1.2) hmul
    obtain ⟨⟨u₁, hu₁⟩, hq₁⟩ := (IsLocalization.eq_iff_exists I₁.primeCompl _).mp hL
    obtain ⟨⟨u₂, hu₂⟩, hq₂⟩ := (IsLocalization.eq_iff_exists I₂.primeCompl _).mp hR
    have hu₁_ne : π₁ u₁ ≠ 0 := hu₁
    have hu₂_ne : π₂ u₂ ≠ 0 := hu₂
    let u : FP := ⟨((π₁ u₁)⁻¹ • u₁, (π₂ u₂)⁻¹ • u₂), by
      show π₁ ((π₁ u₁)⁻¹ • u₁) = π₂ ((π₂ u₂)⁻¹ • u₂)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hu₁_ne, inv_mul_cancel₀ hu₂_ne]⟩
    have hu_m : u ∈ m.primeCompl := by
      change π₁ ((π₁ u₁)⁻¹ • u₁) ≠ 0
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu₁_ne]
      exact one_ne_zero
    rw [IsLocalization.mk'_eq_iff_eq]
    refine (IsLocalization.eq_iff_exists m.primeCompl _).mpr ⟨⟨u, hu_m⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change ((π₁ u₁)⁻¹ • u₁) * (s₂.1.1.1 * a₁.1.1) = ((π₁ u₁)⁻¹ • u₁) * (s₁.1.1.1 * a₂.1.1)
      rw [smul_mul_assoc, smul_mul_assoc, hq₁]
    · change ((π₂ u₂)⁻¹ • u₂) * (s₂.1.1.2 * a₁.1.2) = ((π₂ u₂)⁻¹ • u₂) * (s₁.1.1.2 * a₂.1.2)
      rw [smul_mul_assoc, smul_mul_assoc, hq₂]
  · -- Surjective
    rintro ⟨⟨z₁, z₂⟩, h12⟩
    obtain ⟨a₁, ⟨s₁, hs₁⟩, rfl⟩ := IsLocalization.exists_mk'_eq I₁.primeCompl z₁
    obtain ⟨a₂, ⟨s₂, hs₂⟩, rfl⟩ := IsLocalization.exists_mk'_eq I₂.primeCompl z₂
    have hs₁_ne : π₁ s₁ ≠ 0 := hs₁
    have hs₂_ne : π₂ s₂ ≠ 0 := hs₂
    have h12' : (π₁ s₁)⁻¹ * π₁ a₁ = (π₂ s₂)⁻¹ * π₂ a₂ := by
      have hp₁ : p₁ (IsLocalization.mk' (Localization.AtPrime I₁) a₁ ⟨s₁, hs₁⟩) * π₁ s₁ = π₁ a₁ := by
        have hl_s : p₁ (algebraMap D₁ (Localization.AtPrime I₁) s₁) = π₁ s₁ :=
          IsLocalization.lift_eq (M := I₁.primeCompl) (g := π₁.toRingHom) _ s₁
        have hl_a : p₁ (algebraMap D₁ (Localization.AtPrime I₁) a₁) = π₁ a₁ :=
          IsLocalization.lift_eq (M := I₁.primeCompl) (g := π₁.toRingHom) _ a₁
        rw [← hl_s, ← map_mul, IsLocalization.mk'_spec, hl_a]
      have hp₂ : p₂ (IsLocalization.mk' (Localization.AtPrime I₂) a₂ ⟨s₂, hs₂⟩) * π₂ s₂ = π₂ a₂ := by
        have hl_s : p₂ (algebraMap D₂ (Localization.AtPrime I₂) s₂) = π₂ s₂ :=
          IsLocalization.lift_eq (M := I₂.primeCompl) (g := π₂.toRingHom) _ s₂
        have hl_a : p₂ (algebraMap D₂ (Localization.AtPrime I₂) a₂) = π₂ a₂ :=
          IsLocalization.lift_eq (M := I₂.primeCompl) (g := π₂.toRingHom) _ a₂
        rw [← hl_s, ← map_mul, IsLocalization.mk'_spec, hl_a]
      have h1 : p₁ (IsLocalization.mk' (Localization.AtPrime I₁) a₁ ⟨s₁, hs₁⟩) = (π₁ s₁)⁻¹ * π₁ a₁ := by
        apply mul_right_cancel₀ hs₁_ne; rw [hp₁, mul_comm, ← mul_assoc, mul_inv_cancel₀ hs₁_ne, one_mul]
      have h2 : p₂ (IsLocalization.mk' (Localization.AtPrime I₂) a₂ ⟨s₂, hs₂⟩) = (π₂ s₂)⁻¹ * π₂ a₂ := by
        apply mul_right_cancel₀ hs₂_ne; rw [hp₂, mul_comm, ← mul_assoc, mul_inv_cancel₀ hs₂_ne, one_mul]
      rw [← h1, ← h2]; exact h12
    let a : FP := ⟨((π₁ s₁)⁻¹ • a₁, (π₂ s₂)⁻¹ • a₂), by
      show π₁ ((π₁ s₁)⁻¹ • a₁) = π₂ ((π₂ s₂)⁻¹ • a₂)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, h12']⟩
    let s : FP := ⟨((π₁ s₁)⁻¹ • s₁, (π₂ s₂)⁻¹ • s₂), by
      show π₁ ((π₁ s₁)⁻¹ • s₁) = π₂ ((π₂ s₂)⁻¹ • s₂)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hs₁_ne, inv_mul_cancel₀ hs₂_ne]⟩
    have hs_m : s ∈ m.primeCompl := by
      change π₁ ((π₁ s₁)⁻¹ • s₁) ≠ 0
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hs₁_ne]
      exact one_ne_zero
    refine ⟨IsLocalization.mk' (Localization.AtPrime m) a ⟨s, hs_m⟩, ?_⟩
    have hmk := congrArg fwd (IsLocalization.mk'_spec (Localization.AtPrime m) a ⟨s, hs_m⟩)
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hmk
    apply (hm_unit ⟨s, hs_m⟩).mul_right_cancel
    rw [hmk]; symm; apply Subtype.ext; apply Prod.ext
    · change IsLocalization.mk' (Localization.AtPrime I₁) a₁ ⟨s₁, hs₁⟩ *
          algebraMap D₁ _ ((π₁ s₁)⁻¹ • s₁) = algebraMap D₁ _ ((π₁ s₁)⁻¹ • a₁)
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, ← mul_assoc,
        mul_comm _ (algebraMap D₁ _ (algebraMap k D₁ (π₁ s₁)⁻¹)), mul_assoc, IsLocalization.mk'_spec]
    · change IsLocalization.mk' (Localization.AtPrime I₂) a₂ ⟨s₂, hs₂⟩ *
          algebraMap D₂ _ ((π₂ s₂)⁻¹ • s₂) = algebraMap D₂ _ ((π₂ s₂)⁻¹ • a₂)
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, ← mul_assoc,
        mul_comm _ (algebraMap D₂ _ (algebraMap k D₂ (π₂ s₂)⁻¹)), mul_assoc, IsLocalization.mk'_spec]

/-- For any non-nodal prime `P ≠ nodeIdeal1 π₁ π₂`, either `∃ x ∈ ker π₁` with `(x, 0) ∉ P`
or `∃ y ∈ ker π₂` with `(0, y) ∉ P`. -/
lemma algFiberProd1_exists_away_of_ne (π₁ : D₁ →ₐ[k] k) (π₂ : D₂ →ₐ[k] k)
    {P : Ideal (AlgFiberProd π₁ π₂)} [hP : P.IsPrime] (hne : P ≠ nodeIdeal1 π₁ π₂) :
    (∃ x : D₁, ∃ hx : π₁ x = 0, (⟨(x, 0), by simp [hx]⟩ : AlgFiberProd π₁ π₂) ∉ P) ∨
    (∃ y : D₂, ∃ hy : π₂ y = 0, (⟨(0, y), by simp [hy]⟩ : AlgFiberProd π₁ π₂) ∉ P) := by
  by_contra hnot
  have h1 : ∀ x : D₁, ∀ hx : π₁ x = 0, (⟨(x, 0), by simp [hx]⟩ : AlgFiberProd π₁ π₂) ∈ P := fun x hx =>
    Classical.byContradiction fun hmem => hnot (Or.inl ⟨x, hx, hmem⟩)
  have h2 : ∀ y : D₂, ∀ hy : π₂ y = 0, (⟨(0, y), by simp [hy]⟩ : AlgFiberProd π₁ π₂) ∈ P := fun y hy =>
    Classical.byContradiction fun hmem => hnot (Or.inr ⟨y, hy, hmem⟩)
  have hle : nodeIdeal1 π₁ π₂ ≤ P := fun z hz => by
    have hz1 : π₁ z.1.1 = 0 := hz
    have hz2 : π₂ z.1.2 = 0 := z.2.symm.trans hz1
    have hsplit : z = ⟨(z.1.1, 0), by simp [hz1]⟩ + ⟨(0, z.1.2), by simp [hz2]⟩ := by
      apply Subtype.ext; ext <;> simp
    rw [hsplit]
    exact P.add_mem (h1 z.1.1 hz1) (h2 z.1.2 hz2)
  exact hne (((nodeIdeal1_isMaximal π₁ π₂).eq_of_le hP.ne_top hle).symm)

/-- The two nodal maximal ideals `nodeIdeal2 π₁ π₂ false` and `nodeIdeal2 π₁ π₂ true` when `E = k × k`. -/
def nodeIdeal2 (π₁ : D₁ →ₐ[k] k × k) (π₂ : D₂ →ₐ[k] k × k) (b : Bool) : Ideal (AlgFiberProd π₁ π₂) :=
  let proj : k × k →+* k := if b then RingHom.snd k k else RingHom.fst k k
  RingHom.ker (proj.comp (π₁.toRingHom.comp ((RingHom.fst D₁ D₂).comp (AlgFiberProd π₁ π₂).val.toRingHom)))

lemma nodeIdeal2_isMaximal (π₁ : D₁ →ₐ[k] k × k) (π₂ : D₂ →ₐ[k] k × k)
    (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂) (b : Bool) :
    (nodeIdeal2 π₁ π₂ b).IsMaximal := by
  have hsurj : Function.Surjective ((if b then RingHom.snd k k else RingHom.fst k k).comp
      (π₁.toRingHom.comp ((RingHom.fst D₁ D₂).comp (AlgFiberProd π₁ π₂).val.toRingHom))) := fun c => by
    obtain ⟨x₁, hx₁⟩ := hsurj₁ (c, c)
    obtain ⟨x₂, hx₂⟩ := hsurj₂ (c, c)
    refine ⟨⟨(x₁, x₂), hx₁.trans hx₂.symm⟩, ?_⟩
    cases b <;> simp [hx₁]
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

lemma nodeIdeal2_false_ne_true (π₁ : D₁ →ₐ[k] k × k) (π₂ : D₂ →ₐ[k] k × k)
    (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂) :
    nodeIdeal2 π₁ π₂ false ≠ nodeIdeal2 π₁ π₂ true := fun heq => by
  obtain ⟨x₁, hx₁⟩ := hsurj₁ (1, 0)
  obtain ⟨x₂, hx₂⟩ := hsurj₂ (1, 0)
  let e : AlgFiberProd π₁ π₂ := ⟨(x₁, x₂), hx₁.trans hx₂.symm⟩
  have hmem_t : e ∈ nodeIdeal2 π₁ π₂ true := by change (π₁ x₁).2 = 0; rw [hx₁]
  rw [← heq] at hmem_t
  have h1 : (π₁ x₁).1 = 0 := hmem_t
  rw [hx₁] at h1; exact one_ne_zero h1

/-- At each of the two nodes `nodeIdeal2 π₁ π₂ b` (`b : Bool`), localization is `RingFiberProd` of
the two localizations. -/
def algFiberProd2_atNode_equiv (π₁ : D₁ →ₐ[k] k × k) (π₂ : D₂ →ₐ[k] k × k)
    (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂) (b : Bool) :
    let proj : k × k →+* k := if b then RingHom.snd k k else RingHom.fst k k
    let φ₁ : D₁ →+* k := proj.comp π₁.toRingHom
    let φ₂ : D₂ →+* k := proj.comp π₂.toRingHom
    let I₁ := RingHom.ker φ₁
    let I₂ := RingHom.ker φ₂
    have _ : I₁.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun c =>
      ⟨algebraMap k D₁ c, by change proj (π₁ (algebraMap k D₁ c)) = c; rw [π₁.commutes]; cases b <;> rfl⟩)
    have _ : I₂.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun c =>
      ⟨algebraMap k D₂ c, by change proj (π₂ (algebraMap k D₂ c)) = c; rw [π₂.commutes]; cases b <;> rfl⟩)
    have _ : (nodeIdeal2 π₁ π₂ b).IsMaximal := nodeIdeal2_isMaximal π₁ π₂ hsurj₁ hsurj₂ b
    let p₁ : Localization.AtPrime I₁ →+* k := IsLocalization.lift (M := I₁.primeCompl)
      (g := φ₁) (fun s => isUnit_iff_ne_zero.mpr (fun h0 => (Ideal.mem_primeCompl_iff.mp s.2) (RingHom.mem_ker.mpr h0)))
    let p₂ : Localization.AtPrime I₂ →+* k := IsLocalization.lift (M := I₂.primeCompl)
      (g := φ₂) (fun s => isUnit_iff_ne_zero.mpr (fun h0 => (Ideal.mem_primeCompl_iff.mp s.2) (RingHom.mem_ker.mpr h0)))
    Localization.AtPrime (nodeIdeal2 π₁ π₂ b) ≃+* RingFiberProd p₁ p₂ := by
  intro proj φ₁ φ₂ I₁ I₂ _ _ _ p₁ p₂
  let FP := AlgFiberProd π₁ π₂
  let m := nodeIdeal2 π₁ π₂ b
  let eVal : k × k := if b then (0, 1) else (1, 0)
  let e₁ : D₁ := (hsurj₁ eVal).choose
  have he₁ : π₁ e₁ = eVal := (hsurj₁ eVal).choose_spec
  let e₂ : D₂ := (hsurj₂ eVal).choose
  have he₂ : π₂ e₂ = eVal := (hsurj₂ eVal).choose_spec
  have hproj_e : proj eVal = 1 := by cases b <;> rfl
  have hother_zero : ∀ c : k × k, c * eVal = (proj c) • eVal := fun c => by
    cases b <;> ext <;> simp [proj, eVal]
  let m₁ : FP →+* Localization.AtPrime I₁ :=
    (algebraMap D₁ (Localization.AtPrime I₁)).comp ((RingHom.fst D₁ D₂).comp FP.val.toRingHom)
  let m₂ : FP →+* Localization.AtPrime I₂ :=
    (algebraMap D₂ (Localization.AtPrime I₂)).comp ((RingHom.snd D₁ D₂).comp FP.val.toRingHom)
  let toFP : FP →+* RingFiberProd p₁ p₂ :=
    { toFun := fun a => ⟨(m₁ a, m₂ a), by
        change p₁ (algebraMap D₁ (Localization.AtPrime I₁) a.1.1) =
          p₂ (algebraMap D₂ (Localization.AtPrime I₂) a.1.2)
        dsimp only [p₁, p₂]
        rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
        exact congrArg proj a.2⟩
      map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
      map_mul' := fun _ _ => Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))
      map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
      map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _)) }
  have hm_unit : ∀ s : m.primeCompl, IsUnit (toFP s.1) := fun s => by
    have hs1 : s.1.1.1 ∈ I₁.primeCompl := s.2
    have hs2 : s.1.1.2 ∈ I₂.primeCompl := fun h2 => s.2 (by
      change φ₁ s.1.1.1 = 0; change proj (π₁ s.1.1.1) = 0; rw [s.1.2]; exact h2)
    obtain ⟨u₁, hu₁⟩ := IsLocalization.map_units (Localization.AtPrime I₁) ⟨s.1.1.1, hs1⟩
    obtain ⟨u₂, hu₂⟩ := IsLocalization.map_units (Localization.AtPrime I₂) ⟨s.1.1.2, hs2⟩
    have hinv_eq : p₁ (u₁⁻¹ : _ˣ).1 = p₂ (u₂⁻¹ : _ˣ).1 := by
      have hne : φ₁ s.1.1.1 ≠ 0 := hs1
      have h1 : φ₁ s.1.1.1 * p₁ (u₁⁻¹ : _ˣ).1 = 1 := by
        have hl : p₁ (algebraMap D₁ (Localization.AtPrime I₁) s.1.1.1) = φ₁ s.1.1.1 :=
          IsLocalization.lift_eq (M := I₁.primeCompl) (g := φ₁) _ s.1.1.1
        rw [← hl, ← map_mul,
          show algebraMap D₁ (Localization.AtPrime I₁) s.1.1.1 = u₁.1 from hu₁.symm, Units.mul_inv, map_one]
      have h2 : φ₂ s.1.1.2 * p₂ (u₂⁻¹ : _ˣ).1 = 1 := by
        have hl : p₂ (algebraMap D₂ (Localization.AtPrime I₂) s.1.1.2) = φ₂ s.1.1.2 :=
          IsLocalization.lift_eq (M := I₂.primeCompl) (g := φ₂) _ s.1.1.2
        rw [← hl, ← map_mul,
          show algebraMap D₂ (Localization.AtPrime I₂) s.1.1.2 = u₂.1 from hu₂.symm, Units.mul_inv, map_one]
      have hφeq : φ₁ s.1.1.1 = φ₂ s.1.1.2 := congrArg proj s.1.2
      rw [← hφeq] at h2
      exact mul_left_cancel₀ hne (h1.trans h2.symm)
    refine isUnit_iff_exists_inv.mpr ⟨⟨((u₁⁻¹ : _ˣ).1, (u₂⁻¹ : _ˣ).1), hinv_eq⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change algebraMap D₁ _ s.1.1.1 * (u₁⁻¹ : _ˣ).1 = 1; rw [← hu₁, Units.mul_inv]
    · change algebraMap D₂ _ s.1.1.2 * (u₂⁻¹ : _ˣ).1 = 1; rw [← hu₂, Units.mul_inv]
  let fwd : Localization.AtPrime m →+* RingFiberProd p₁ p₂ := IsLocalization.lift hm_unit
  refine RingEquiv.ofBijective fwd ⟨?_, ?_⟩
  · -- Injective
    intro z₁ z₂ h12
    obtain ⟨a₁, s₁, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl z₁
    obtain ⟨a₂, s₂, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl z₂
    have hmul : fwd (algebraMap FP _ (s₂.1 * a₁)) = fwd (algebraMap FP _ (s₁.1 * a₂)) := by
      have hmk1 := IsLocalization.mk'_spec (Localization.AtPrime m) a₁ s₁
      have hmk2 := IsLocalization.mk'_spec (Localization.AtPrime m) a₂ s₂
      calc fwd (algebraMap FP _ (s₂.1 * a₁))
          = fwd (algebraMap FP _ s₂.1 * (IsLocalization.mk' _ a₁ s₁ * algebraMap FP _ s₁.1)) := by
              rw [hmk1, map_mul]
        _ = fwd (algebraMap FP _ s₁.1 * (IsLocalization.mk' _ a₂ s₂ * algebraMap FP _ s₂.1)) := by
              change fwd (IsLocalization.mk' (Localization.AtPrime m) a₁ s₁) =
                fwd (IsLocalization.mk' (Localization.AtPrime m) a₂ s₂) at h12
              rw [map_mul, map_mul, map_mul, map_mul, h12]; ring
        _ = fwd (algebraMap FP _ (s₁.1 * a₂)) := by rw [hmk2, map_mul (algebraMap FP _)]
    rw [IsLocalization.lift_eq, IsLocalization.lift_eq] at hmul
    have hL : algebraMap D₁ (Localization.AtPrime I₁) (s₂.1.1.1 * a₁.1.1) =
        algebraMap D₁ (Localization.AtPrime I₁) (s₁.1.1.1 * a₂.1.1) :=
      congrArg (fun q : RingFiberProd p₁ p₂ => q.1.1) hmul
    have hR : algebraMap D₂ (Localization.AtPrime I₂) (s₂.1.1.2 * a₁.1.2) =
        algebraMap D₂ (Localization.AtPrime I₂) (s₁.1.1.2 * a₂.1.2) :=
      congrArg (fun q : RingFiberProd p₁ p₂ => q.1.2) hmul
    obtain ⟨⟨u₁, hu₁⟩, hq₁⟩ := (IsLocalization.eq_iff_exists I₁.primeCompl _).mp hL
    obtain ⟨⟨u₂, hu₂⟩, hq₂⟩ := (IsLocalization.eq_iff_exists I₂.primeCompl _).mp hR
    have hu₁_ne : φ₁ u₁ ≠ 0 := hu₁
    have hu₂_ne : φ₂ u₂ ≠ 0 := hu₂
    let u : FP := ⟨((φ₁ u₁)⁻¹ • (u₁ * e₁), (φ₂ u₂)⁻¹ • (u₂ * e₂)), by
      show π₁ ((φ₁ u₁)⁻¹ • (u₁ * e₁)) = π₂ ((φ₂ u₂)⁻¹ • (u₂ * e₂))
      rw [map_smul, map_smul, map_mul, map_mul, he₁, he₂, hother_zero, hother_zero,
        smul_smul, smul_smul]
      change ((φ₁ u₁)⁻¹ * φ₁ u₁) • eVal = ((φ₂ u₂)⁻¹ * φ₂ u₂) • eVal
      rw [inv_mul_cancel₀ hu₁_ne, inv_mul_cancel₀ hu₂_ne]⟩
    have hu_m : u ∈ m.primeCompl := by
      change proj (π₁ ((φ₁ u₁)⁻¹ • (u₁ * e₁))) ≠ 0
      rw [map_smul, map_mul, he₁, hother_zero, smul_smul]
      change proj (((φ₁ u₁)⁻¹ * φ₁ u₁) • eVal) ≠ 0
      rw [inv_mul_cancel₀ hu₁_ne, one_smul, hproj_e]
      exact one_ne_zero
    rw [IsLocalization.mk'_eq_iff_eq]
    refine (IsLocalization.eq_iff_exists m.primeCompl _).mpr ⟨⟨u, hu_m⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change ((φ₁ u₁)⁻¹ • (u₁ * e₁)) * (s₂.1.1.1 * a₁.1.1) = ((φ₁ u₁)⁻¹ • (u₁ * e₁)) * (s₁.1.1.1 * a₂.1.1)
      rw [smul_mul_assoc, smul_mul_assoc]; congr 1
      calc (u₁ * e₁) * (s₂.1.1.1 * a₁.1.1) = e₁ * (u₁ * (s₂.1.1.1 * a₁.1.1)) := by ring
        _ = e₁ * (u₁ * (s₁.1.1.1 * a₂.1.1)) := by rw [hq₁]
        _ = (u₁ * e₁) * (s₁.1.1.1 * a₂.1.1) := by ring
    · change ((φ₂ u₂)⁻¹ • (u₂ * e₂)) * (s₂.1.1.2 * a₁.1.2) = ((φ₂ u₂)⁻¹ • (u₂ * e₂)) * (s₁.1.1.2 * a₂.1.2)
      rw [smul_mul_assoc, smul_mul_assoc]; congr 1
      calc (u₂ * e₂) * (s₂.1.1.2 * a₁.1.2) = e₂ * (u₂ * (s₂.1.1.2 * a₁.1.2)) := by ring
        _ = e₂ * (u₂ * (s₁.1.1.2 * a₂.1.2)) := by rw [hq₂]
        _ = (u₂ * e₂) * (s₁.1.1.2 * a₂.1.2) := by ring
  · -- Surjective
    rintro ⟨⟨z₁, z₂⟩, h12⟩
    obtain ⟨a₁, ⟨s₁, hs₁⟩, rfl⟩ := IsLocalization.exists_mk'_eq I₁.primeCompl z₁
    obtain ⟨a₂, ⟨s₂, hs₂⟩, rfl⟩ := IsLocalization.exists_mk'_eq I₂.primeCompl z₂
    have hs₁_ne : φ₁ s₁ ≠ 0 := hs₁
    have hs₂_ne : φ₂ s₂ ≠ 0 := hs₂
    have h12' : (φ₁ s₁)⁻¹ * φ₁ a₁ = (φ₂ s₂)⁻¹ * φ₂ a₂ := by
      have hp₁ : p₁ (IsLocalization.mk' (Localization.AtPrime I₁) a₁ ⟨s₁, hs₁⟩) * φ₁ s₁ = φ₁ a₁ := by
        have hl_s : p₁ (algebraMap D₁ (Localization.AtPrime I₁) s₁) = φ₁ s₁ :=
          IsLocalization.lift_eq (M := I₁.primeCompl) (g := φ₁) _ s₁
        have hl_a : p₁ (algebraMap D₁ (Localization.AtPrime I₁) a₁) = φ₁ a₁ :=
          IsLocalization.lift_eq (M := I₁.primeCompl) (g := φ₁) _ a₁
        rw [← hl_s, ← map_mul, IsLocalization.mk'_spec, hl_a]
      have hp₂ : p₂ (IsLocalization.mk' (Localization.AtPrime I₂) a₂ ⟨s₂, hs₂⟩) * φ₂ s₂ = φ₂ a₂ := by
        have hl_s : p₂ (algebraMap D₂ (Localization.AtPrime I₂) s₂) = φ₂ s₂ :=
          IsLocalization.lift_eq (M := I₂.primeCompl) (g := φ₂) _ s₂
        have hl_a : p₂ (algebraMap D₂ (Localization.AtPrime I₂) a₂) = φ₂ a₂ :=
          IsLocalization.lift_eq (M := I₂.primeCompl) (g := φ₂) _ a₂
        rw [← hl_s, ← map_mul, IsLocalization.mk'_spec, hl_a]
      have h1 : p₁ (IsLocalization.mk' (Localization.AtPrime I₁) a₁ ⟨s₁, hs₁⟩) = (φ₁ s₁)⁻¹ * φ₁ a₁ := by
        apply mul_right_cancel₀ hs₁_ne; rw [hp₁, mul_comm, ← mul_assoc, mul_inv_cancel₀ hs₁_ne, one_mul]
      have h2 : p₂ (IsLocalization.mk' (Localization.AtPrime I₂) a₂ ⟨s₂, hs₂⟩) = (φ₂ s₂)⁻¹ * φ₂ a₂ := by
        apply mul_right_cancel₀ hs₂_ne; rw [hp₂, mul_comm, ← mul_assoc, mul_inv_cancel₀ hs₂_ne, one_mul]
      rw [← h1, ← h2]; exact h12
    let a : FP := ⟨((φ₁ s₁)⁻¹ • (a₁ * e₁), (φ₂ s₂)⁻¹ • (a₂ * e₂)), by
      show π₁ ((φ₁ s₁)⁻¹ • (a₁ * e₁)) = π₂ ((φ₂ s₂)⁻¹ • (a₂ * e₂))
      rw [map_smul, map_smul, map_mul, map_mul, he₁, he₂, hother_zero, hother_zero,
        smul_smul, smul_smul]
      change ((φ₁ s₁)⁻¹ * φ₁ a₁) • eVal = ((φ₂ s₂)⁻¹ * φ₂ a₂) • eVal
      rw [h12']⟩
    let s : FP := ⟨((φ₁ s₁)⁻¹ • (s₁ * e₁), (φ₂ s₂)⁻¹ • (s₂ * e₂)), by
      show π₁ ((φ₁ s₁)⁻¹ • (s₁ * e₁)) = π₂ ((φ₂ s₂)⁻¹ • (s₂ * e₂))
      rw [map_smul, map_smul, map_mul, map_mul, he₁, he₂, hother_zero, hother_zero,
        smul_smul, smul_smul]
      change ((φ₁ s₁)⁻¹ * φ₁ s₁) • eVal = ((φ₂ s₂)⁻¹ * φ₂ s₂) • eVal
      rw [inv_mul_cancel₀ hs₁_ne, inv_mul_cancel₀ hs₂_ne]⟩
    have hs_m : s ∈ m.primeCompl := by
      change proj (π₁ ((φ₁ s₁)⁻¹ • (s₁ * e₁))) ≠ 0
      rw [map_smul, map_mul, he₁, hother_zero, smul_smul]
      change proj (((φ₁ s₁)⁻¹ * φ₁ s₁) • eVal) ≠ 0
      rw [inv_mul_cancel₀ hs₁_ne, one_smul, hproj_e]
      exact one_ne_zero
    refine ⟨IsLocalization.mk' (Localization.AtPrime m) a ⟨s, hs_m⟩, ?_⟩
    have hmk := congrArg fwd (IsLocalization.mk'_spec (Localization.AtPrime m) a ⟨s, hs_m⟩)
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hmk
    apply (hm_unit ⟨s, hs_m⟩).mul_right_cancel
    rw [hmk]; symm; apply Subtype.ext; apply Prod.ext
    · change IsLocalization.mk' (Localization.AtPrime I₁) a₁ ⟨s₁, hs₁⟩ *
          algebraMap D₁ _ ((φ₁ s₁)⁻¹ • (s₁ * e₁)) = algebraMap D₁ _ ((φ₁ s₁)⁻¹ • (a₁ * e₁))
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_mul, map_mul]
      have hspec := IsLocalization.mk'_spec (Localization.AtPrime I₁) a₁ ⟨s₁, hs₁⟩
      calc IsLocalization.mk' (Localization.AtPrime I₁) a₁ ⟨s₁, hs₁⟩ *
            (algebraMap D₁ _ (algebraMap k D₁ (φ₁ s₁)⁻¹) * (algebraMap D₁ _ s₁ * algebraMap D₁ _ e₁))
          = algebraMap D₁ _ (algebraMap k D₁ (φ₁ s₁)⁻¹) *
            ((IsLocalization.mk' (Localization.AtPrime I₁) a₁ ⟨s₁, hs₁⟩ * algebraMap D₁ _ s₁) * algebraMap D₁ _ e₁) := by ring
        _ = _ := by rw [hspec]
    · change IsLocalization.mk' (Localization.AtPrime I₂) a₂ ⟨s₂, hs₂⟩ *
          algebraMap D₂ _ ((φ₂ s₂)⁻¹ • (s₂ * e₂)) = algebraMap D₂ _ ((φ₂ s₂)⁻¹ • (a₂ * e₂))
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_mul, map_mul]
      have hspec := IsLocalization.mk'_spec (Localization.AtPrime I₂) a₂ ⟨s₂, hs₂⟩
      calc IsLocalization.mk' (Localization.AtPrime I₂) a₂ ⟨s₂, hs₂⟩ *
            (algebraMap D₂ _ (algebraMap k D₂ (φ₂ s₂)⁻¹) * (algebraMap D₂ _ s₂ * algebraMap D₂ _ e₂))
          = algebraMap D₂ _ (algebraMap k D₂ (φ₂ s₂)⁻¹) *
            ((IsLocalization.mk' (Localization.AtPrime I₂) a₂ ⟨s₂, hs₂⟩ * algebraMap D₂ _ s₂) * algebraMap D₂ _ e₂) := by ring
        _ = _ := by rw [hspec]

/-- For any prime `P ≠ nodeIdeal2 false, nodeIdeal2 true`, either `∃ x ∈ ker π₁` with `(x, 0) ∉ P`
or `∃ y ∈ ker π₂` with `(0, y) ∉ P`. -/
lemma algFiberProd2_exists_away_of_ne (π₁ : D₁ →ₐ[k] k × k) (π₂ : D₂ →ₐ[k] k × k)
    (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂)
    {P : Ideal (AlgFiberProd π₁ π₂)} [hP : P.IsPrime]
    (hneF : P ≠ nodeIdeal2 π₁ π₂ false) (hneT : P ≠ nodeIdeal2 π₁ π₂ true) :
    (∃ x : D₁, ∃ hx : π₁ x = 0, (⟨(x, 0), by simp [hx]⟩ : AlgFiberProd π₁ π₂) ∉ P) ∨
    (∃ y : D₂, ∃ hy : π₂ y = 0, (⟨(0, y), by simp [hy]⟩ : AlgFiberProd π₁ π₂) ∉ P) := by
  by_contra hnot
  have h1 : ∀ x : D₁, ∀ hx : π₁ x = 0, (⟨(x, 0), by simp [hx]⟩ : AlgFiberProd π₁ π₂) ∈ P := fun x hx =>
    Classical.byContradiction fun hmem => hnot (Or.inl ⟨x, hx, hmem⟩)
  have h2 : ∀ y : D₂, ∀ hy : π₂ y = 0, (⟨(0, y), by simp [hy]⟩ : AlgFiberProd π₁ π₂) ∈ P := fun y hy =>
    Classical.byContradiction fun hmem => hnot (Or.inr ⟨y, hy, hmem⟩)
  have hmul_le : nodeIdeal2 π₁ π₂ false * nodeIdeal2 π₁ π₂ true ≤ P := by
    rw [Ideal.mul_le]
    intro a ha b hb
    have hab1 : π₁ (a * b).1.1 = 0 := by
      have ha1 : (π₁ a.1.1).1 = 0 := ha
      have hb2 : (π₁ b.1.1).2 = 0 := hb
      ext <;> simp [ha1, hb2]
    have hab2 : π₂ (a * b).1.2 = 0 := (a * b).2.symm.trans hab1
    have hsplit : a * b =
        ⟨((a * b).1.1, 0), by show π₁ (a * b).1.1 = π₂ 0; rw [hab1, map_zero]⟩ +
        ⟨(0, (a * b).1.2), by show π₁ 0 = π₂ (a * b).1.2; rw [hab2, map_zero]⟩ := by
      apply Subtype.ext; ext <;> simp
    rw [hsplit]
    exact P.add_mem (h1 _ hab1) (h2 _ hab2)
  rcases hP.mul_le.mp hmul_le with hF | hT
  · exact hneF (((nodeIdeal2_isMaximal π₁ π₂ hsurj₁ hsurj₂ false).eq_of_le hP.ne_top hF).symm)
  · exact hneT (((nodeIdeal2_isMaximal π₁ π₂ hsurj₁ hsurj₂ true).eq_of_le hP.ne_top hT).symm)

end AlgFiberProdTheory

end SimplyBranched.Conductors.DDMM
