/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreNormGeneric

/-!
# Child-Annulus Chart Evaluation Helpers for `SpecialFibreNormGlue`

Exports:
1. Abstract zero-heartbeat `HEq` / `AlgHom` / `QuadExt` helpers
   (`id_decidable_falseTrueCases_{isTrue,isFalse}_heq`, `eq_rec_heq`,
   `algHom_heq_apply_of_idx`, `algHom_snd_val_comp_equiv_apply`, `subalg_heq_of_val`,
   `quadExt_loc_mk_heq`, `algHom_finite_of_idx_heq`, `quadExt_mk_zero_mul_mk'`,
   `eval_one_eq_pow_one_mul_inv'`, `eval_eq_pow_mul_of_eq'`,
   `algHom_mul_algMap_tmul_one_quadExt_inv`).
2. Zero-heartbeat `HEq` extraction lemmas for `compChartToQuad v (some none)`
   (`compChartToQuad_some_none_inf_heq`, `compChartToQuad_some_none_anChild_heq`,
   `compChartToQuad_some_none_anChild_even_heq`, `compChartToQuad_some_none_anChild_odd_heq`).
3. Child-annulus evaluation lemmas (`compChartToQuad_anChild_{even,odd}_eq`,
   `isLoc_ringPunct_of_anChild_eq`, `vCoord_mul_xCoord_quadExt`,
   `compChartToQuad_anChild_y_{even,odd}`, `compChartToFuncField_anChild_y_eq`)
   supporting `compChartToX₀_generic_eq_anChild` in `SpecialFibreNormGlue`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial TensorProduct IntermediateField

universe u

section SpecialFibreNormGlueAbstract

/-- Zero-heartbeat `HEq` extraction from `id (Decidable.falseTrueCases ...)` on the `isTrue` branch. -/
lemma id_decidable_falseTrueCases_isTrue_heq {P : Prop} {α β : Sort _}
    {d : Decidable P}
    (f_false : ∀ (h' : ¬ P), d = Decidable.isFalse h' → β)
    (f_true : ∀ (h' : P), d = Decidable.isTrue h' → β)
    (g : α) (h : P)
    (hf : ∀ (h' : P) (hd : d = Decidable.isTrue h'), HEq (f_true h' hd) g) :
    HEq (id (@Decidable.falseTrueCases P (fun a => d = a → β) f_false f_true d rfl)) g := by
  cases d with
  | isFalse h' => exact absurd h h'
  | isTrue h' => exact hf h' rfl

/-- Zero-heartbeat `HEq` extraction from `id (Decidable.falseTrueCases ...)` on the `isFalse` branch. -/
lemma id_decidable_falseTrueCases_isFalse_heq {P : Prop} {α β : Sort _}
    {d : Decidable P}
    (f_false : ∀ (h' : ¬ P), d = Decidable.isFalse h' → β)
    (f_true : ∀ (h' : P), d = Decidable.isTrue h' → β)
    (g : α) (h : ¬ P)
    (hf : ∀ (h' : ¬ P) (hd : d = Decidable.isFalse h'), HEq (f_false h' hd) g) :
    HEq (id (@Decidable.falseTrueCases P (fun a => d = a → β) f_false f_true d rfl)) g := by
  cases d with
  | isFalse h' => exact hf h' rfl
  | isTrue h' => exact absurd h' h

lemma eq_rec_heq {α : Sort*} {a b : α} {motive : (x : α) → a = x → Sort*}
    (h : a = b) (x : motive a rfl) : HEq (@Eq.rec α a motive x b h) x := by
  cases h; exact HEq.rfl

/-- Zero-heartbeat evaluation of `f (x₁ ⊗ₜ 1) = ⟨p₁, p₂⟩` from `hf : HEq f g` where `S₁ = S₂`
are `Subalgebra O E` (so `S₂` matches `coverRingAn`/`coverRingInf` syntactically with zero
`TensorProduct.instCommRing` unfolding). -/
lemma subalg_quadExt_heq_apply {k O E : Type u}
    [Field k] [CommRing O] [Algebra O k] [CommRing E] [Algebra O E]
    {S₁ S₂ : Subalgebra O E} (hS : S₁ = S₂)
    {d₁ d₂ : k[X]} (hd : d₁ = d₂) (q : k[X])
    {f : let _ : Algebra k (S₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
         let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ q)) :=
           ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
         (S₁ ⊗[O] k) →ₐ[k] QuadExt (Localization.Away d₁) (algebraMap k[X] _ q)}
    {g : let _ : Algebra k (S₂ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
         let _ : Algebra k (QuadExt (Localization.Away d₂) (algebraMap k[X] _ q)) :=
           ((algebraMap (Localization.Away d₂) _).comp (algebraMap k _)).toAlgebra
         (S₂ ⊗[O] k) →ₐ[k] QuadExt (Localization.Away d₂) (algebraMap k[X] _ q)}
    (hf : HEq f g)
    (x₁ : S₁) (x₂ : S₂) (hx : (x₁ : E) = (x₂ : E))
    (p₁ p₂ : k[X])
    (hg : g (x₂ ⊗ₜ[O] (1 : k)) = ⟨algebraMap k[X] _ p₁, algebraMap k[X] _ p₂⟩) :
    f (x₁ ⊗ₜ[O] (1 : k)) = ⟨algebraMap k[X] _ p₁, algebraMap k[X] _ p₂⟩ := by
  subst hS; subst hd
  have hx' : x₁ = x₂ := Subtype.ext hx
  subst hx'; cases hf; exact hg

/-- Zero-heartbeat evaluation of `f (x₁ ⊗ₜ 1) = y₁` from `hf : HEq f g`, inferring `f` and `g`
directly from `hf` so `isDefEq` never compares two concrete `AlgHom` terms. -/
lemma algHom_heq_apply_of_idx {ι δ : Type*} {k O E : Type u}
    [CommRing k] [CommRing O] [Algebra O k] [CommRing E] [Algebra O E]
    {S : ι → Subalgebra O E}
    {B : δ → Type u} [∀ d, CommRing (B d)] [∀ d, Algebra k (B d)]
    {i₁ i₂ : ι} {d₁ d₂ : δ}
    (hi : i₁ = i₂) (hd : d₁ = d₂)
    {f : let _ : Algebra k (S i₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         (S i₁ ⊗[O] k) →ₐ[k] B d₁}
    {g : let _ : Algebra k (S i₂ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         (S i₂ ⊗[O] k) →ₐ[k] B d₂}
    (hf : HEq f g)
    (x₁ : S i₁) (x₂ : S i₂) (hx : HEq x₁ x₂)
    (y₁ : B d₁) (y₂ : B d₂) (hy : HEq y₁ y₂)
    (hg : g (x₂ ⊗ₜ[O] (1 : k)) = y₂) :
    f (x₁ ⊗ₜ[O] (1 : k)) = y₁ := by
  subst hi; subst hd; cases hf; cases hx; cases hy
  exact hg

/-- Syntactic evaluation of `((AlgHom.snd.comp Subalgebra.val).comp e.toAlgHom) a = (e a).1.2`,
avoiding unfolding `e` or `AlgFiberProd` during `isDefEq`. -/
lemma algHom_snd_val_comp_equiv_apply {k A B₁ B₂ C : Type u}
    [Field k] [CommRing A] [CommRing B₁] [CommRing B₂] [CommRing C]
    [Algebra k A] [Algebra k B₁] [Algebra k B₂] [Algebra k C]
    (π₁ : B₁ →ₐ[k] C) (π₂ : B₂ →ₐ[k] C)
    (e : A ≃ₐ[k] AlgFiberProd π₁ π₂) (a : A) :
    (((AlgHom.snd k B₁ B₂).comp (Subalgebra.val (AlgFiberProd π₁ π₂))).comp e.toAlgHom) a =
      (e a).1.2 := rfl

lemma algHom_snd_val_comp_equiv_apply_of_eq {k A B₁ B₂ C : Type u}
    [Field k] [CommRing A] [CommRing B₁] [CommRing B₂] [CommRing C]
    [Algebra k A] [Algebra k B₁] [Algebra k B₂] [Algebra k C]
    {π₁ : B₁ →ₐ[k] C} {π₂ : B₂ →ₐ[k] C}
    {e : A ≃ₐ[k] AlgFiberProd π₁ π₂} {a₁ a₂ : A} {y₁ y₂ : B₂}
    (h : (e a₂).1.2 = y₂) (ha : a₁ = a₂) (hy : y₁ = y₂) :
    (((AlgHom.snd k B₁ B₂).comp (Subalgebra.val (AlgFiberProd π₁ π₂))).comp e.toAlgHom) a₁ = y₁ := by
  subst ha; subst hy; exact h

lemma subalg_heq_of_val {ι : Type*} {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {S : ι → Subalgebra R A} {i₁ i₂ : ι} (hi : i₁ = i₂)
    {x₁ : S i₁} {x₂ : S i₂} (hval : (x₁ : A) = (x₂ : A)) : HEq x₁ x₂ := by
  subst hi; exact heq_of_eq (Subtype.ext hval)

lemma quadExt_loc_mk_heq {k : Type u} [CommRing k]
    {d₁ d₂ : k[X]} (hd : d₁ = d₂) (q p₁ p₂ : k[X]) :
    HEq
      (⟨algebraMap k[X] (Localization.Away d₁) p₁, algebraMap k[X] (Localization.Away d₁) p₂⟩ :
        QuadExt (Localization.Away d₁) (algebraMap k[X] _ q))
      (⟨algebraMap k[X] (Localization.Away d₂) p₁, algebraMap k[X] (Localization.Away d₂) p₂⟩ :
        QuadExt (Localization.Away d₂) (algebraMap k[X] _ q)) := by
  subst hd; exact HEq.rfl

/-- Zero-heartbeat transport of `RingHom.Finite` along `hfg : HEq f g`, inferring `f` and `g`
directly from `hfg`. -/
lemma algHom_finite_of_idx_heq {ι δ : Type*} {k O E : Type u}
    [CommRing k] [CommRing O] [Algebra O k] [CommRing E] [Algebra O E]
    {S : ι → Subalgebra O E}
    {B : δ → Type u} [∀ d, CommRing (B d)] [∀ d, Algebra k (B d)]
    {i₁ i₂ : ι} {d₁ d₂ : δ}
    (hi : i₁ = i₂) (hd : d₁ = d₂)
    {f : let _ : Algebra k (S i₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         (S i₁ ⊗[O] k) →ₐ[k] B d₁}
    {g : let _ : Algebra k (S i₂ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         (S i₂ ⊗[O] k) →ₐ[k] B d₂}
    (hfg : HEq f g)
    (hg : let _ : Algebra k (S i₂ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra; g.toRingHom.Finite) :
    let _ : Algebra k (S i₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    f.toRingHom.Finite := by
  subst hi; subst hd; cases hfg; exact hg

lemma quadExt_mk_zero_mul_mk' {A : Type u} [CommRing A] {h : A} (a c d : A) :
    (⟨a, 0⟩ : QuadExt A h) * ⟨c, d⟩ = ⟨a * c, a * d⟩ :=
  QuadExt.ext
    (by rw [quadExt_mul_fst, mul_zero, zero_mul, add_zero])
    (by rw [quadExt_mul_snd, zero_mul, add_zero])

lemma eval_one_eq_pow_one_mul_inv' {O k A B F : Type u}
    [CommRing O] [CommRing k] [Algebra O k] [CommRing A] [Algebra O A]
    [Field B] [Algebra k B] [Field F] [Algebra F B]
    (φ : let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         (A ⊗[O] k) →ₐ[k] B)
    {q : A} {x : F} (hx : x ≠ 0) {e0 : B}
    (hq : φ (q ⊗ₜ[O] (1 : k)) = algebraMap F B x⁻¹)
    (he0 : e0 = algebraMap F B x) :
    φ ((1 : A) ⊗ₜ[O] (1 : k)) = (φ (q ⊗ₜ[O] (1 : k))) ^ 1 * e0 := by
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  rw [tmul_one_map_one_algHom φ rfl, hq, he0, pow_one, ← map_mul, inv_mul_cancel₀ hx, map_one]

lemma eval_eq_pow_mul_of_eq' {B : Type u} [Monoid B] {a b c d : B} {n : ℕ}
    (h1 : a = b) (h2 : c = b ^ n * d) : c = a ^ n * d := by
  rw [h1]; exact h2

lemma algHom_mul_algMap_tmul_one_quadExt_inv {O k A R : Type u}
    [CommRing O] [Field k] [Algebra O k] [CommRing A] [Algebra O A]
    [CommRing R] [Algebra k R] {h : R}
    (φ : let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         let _ : Algebra k (QuadExt R h) := ((algebraMap R _).comp (algebraMap k R)).toAlgebra
         (A ⊗[O] k) →ₐ[k] QuadExt R h)
    (a : O) (g : A) (c : k) (hc : c ≠ 0) (u : R)
    (ha : algebraMap O k a = c⁻¹)
    (hg : φ (g ⊗ₜ[O] (1 : k)) = ⟨0, algebraMap k R c * u⟩) :
    φ ((algebraMap O A a * g) ⊗ₜ[O] (1 : k)) = ⟨0, u⟩ := by
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k (QuadExt R h) := ((algebraMap R _).comp (algebraMap k R)).toAlgebra
  have htm : (algebraMap O A a * g) ⊗ₜ[O] (1 : k) =
      ((algebraMap O A a) ⊗ₜ[O] (1 : k)) * (g ⊗ₜ[O] (1 : k)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [htm, map_mul, algHom_tensor_algebraMap_tmul_one φ a, ha, hg]
  change (⟨algebraMap k R c⁻¹, 0⟩ : QuadExt R h) * ⟨0, algebraMap k R c * u⟩ = ⟨0, u⟩
  rw [quadExt_mk_zero_mul_mk', mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

end SpecialFibreNormGlueAbstract

section SpecialFibreNormGlueHelpers

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])

/-- Zero-heartbeat `HEq` identification of `compChartToQuad v (some none)` at the root cluster (`∞`). -/
lemma compChartToQuad_some_none_inf_heq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hR : (vertexCluster f v).1 = polyRootSetIn L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    let A := Localization.Away (denomInfBar ϖ hϖ f hR2)
    let _ : Algebra (residueAlgCl L) A := ((algebraMap (residueAlgCl L)[X] A).comp Polynomial.C).toAlgebra
    let h₁ : A := algebraMap (residueAlgCl L)[X] A (hyperellipticInfPoly (compPoly ϖ hϖ f (rootProper f hR2)))
    let h₂ : A := algebraMap (residueAlgCl L)[X] A (hyperellipticInfPoly (compPoly ϖ hϖ f (vertexCluster f v)))
    let _ : Algebra (residueAlgCl L) (QuadExt A h₁) :=
      ((algebraMap A (QuadExt A h₁)).comp (algebraMap (residueAlgCl L) A)).toAlgebra
    let _ : Algebra (residueAlgCl L) (QuadExt A h₂) :=
      ((algebraMap A (QuadExt A h₂)).comp (algebraMap (residueAlgCl L) A)).toAlgebra
    HEq
      (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none))
      ((quadExtMapEquiv (AlgEquiv.refl (R := residueAlgCl L) (A₁ := A))
          (hA := h₁) (hB := h₂)
          (congrArg (fun u => algebraMap (residueAlgCl L)[X] A (hyperellipticInfPoly (compPoly ϖ hϖ f u)))
            (Subtype.ext hR : vertexCluster f v = rootProper f hR2).symm)).toAlgHom.comp
        (coverChartInfEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2).toAlgHom) := by
  intro _ _ A _ h₁ h₂ _ _
  dsimp only [compChartToQuad, compChartToChartIdx, compChartDenom, compChartPoly]
  exact id_decidable_falseTrueCases_isTrue_heq _ _ _ hR (fun _ _ => eq_rec_heq _ _)

/-- Zero-heartbeat `HEq` identification of `compChartToQuad v (some none)` at a non-root cluster. -/
lemma compChartToQuad_some_none_anChild_heq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hne : (vertexCluster f v).1 ≠ polyRootSetIn L f) :
    HEq
      (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none))
      (compChartToQuad_anChild (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits
        ⟨vertexCluster f v, hne⟩) := by
  dsimp only [compChartToQuad, compChartToChartIdx, compChartDenom, compChartPoly]
  exact id_decidable_falseTrueCases_isFalse_heq _ _ _ hne (fun _ _ => eq_rec_heq _ _)

/-- Zero-heartbeat `HEq` identification of `compChartToQuad v (some none)` at an even non-root cluster,
reducing directly to `p2.comp (coverChartAnEvenEquiv ...).toAlgHom`. -/
lemma compChartToQuad_some_none_anChild_even_heq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hne : (vertexCluster f v).1 ≠ polyRootSetIn L f)
    (hev : Even (vertexCluster f v).1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨vertexCluster f v, hne⟩
    let _ : Algebra (residueAlgCl L)
        (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    let A := Localization.Away (denomAnVBar ϖ hϖ f t)
    let _ : Algebra (residueAlgCl L) A := ((algebraMap (residueAlgCl L)[X] A).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L)
        (QuadExt A (algebraMap (residueAlgCl L)[X] A (hyperellipticInfPoly (compPoly ϖ hϖ f t.1)))) :=
      ((algebraMap A _).comp (algebraMap (residueAlgCl L) A)).toAlgebra
    HEq
      (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none))
      (((AlgHom.snd (residueAlgCl L) _ _).comp
          (Subalgebra.val (AlgFiberProd (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev)
            (evAnEvenChild ϖ hϖ f t hev)))).comp
        (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev).toAlgHom) := by
  intro _ t _ A _ _
  refine (compChartToQuad_some_none_anChild_heq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits
    hR2 v hne).trans (heq_of_eq ?_)
  dsimp only [compChartToQuad_anChild]
  exact dite_eq_left hev

/-- Zero-heartbeat `HEq` identification of `compChartToQuad v (some none)` at an odd non-root cluster,
reducing directly to `p2.comp (coverChartAnOddEquiv ...).toAlgHom`. -/
lemma compChartToQuad_some_none_anChild_odd_heq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hne : (vertexCluster f v).1 ≠ polyRootSetIn L f)
    (hev : ¬ Even (vertexCluster f v).1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨vertexCluster f v, hne⟩
    let _ : Algebra (residueAlgCl L)
        (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    let A := Localization.Away (denomAnVBar ϖ hϖ f t)
    let _ : Algebra (residueAlgCl L) A := ((algebraMap (residueAlgCl L)[X] A).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L)
        (QuadExt A (algebraMap (residueAlgCl L)[X] A (hyperellipticInfPoly (compPoly ϖ hϖ f t.1)))) :=
      ((algebraMap A _).comp (algebraMap (residueAlgCl L) A)).toAlgebra
    let hodd := Nat.not_even_iff_odd.mp hev
    HEq
      (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none))
      (((AlgHom.snd (residueAlgCl L) _ _).comp
          (Subalgebra.val (AlgFiberProd (evAnOddParent ϖ hϖ f t hodd) (evAnOddChild ϖ hϖ f t hodd)))).comp
        (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd).toAlgHom) := by
  intro _ t _ A _ _ hodd
  refine (compChartToQuad_some_none_anChild_heq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits
    hR2 v hne).trans (heq_of_eq ?_)
  dsimp only [compChartToQuad_anChild]
  exact dite_eq_right hev

/-- Evaluation of `compChartToQuad` on a child annulus chart (`α = some none`, non-root cluster)
in the even-cardinality case, avoiding `whnf` unfolding of `coverChartAnEvenEquiv`. -/
lemma compChartToQuad_anChild_even_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hne : (vertexCluster f v).1 ≠ polyRootSetIn L f)
    (hev : Even (vertexCluster f v).1.card)
    (x : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v (some none)))
    (xAn : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits ⟨vertexCluster f v, hne⟩)
    (hx_val : x.1 = xAn.1)
    (p₁ p₂ : (residueAlgCl L)[X])
    (hAn : let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits
        ⟨vertexCluster f v, hne⟩ hev (xAn ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.2 =
        ⟨algebraMap (residueAlgCl L)[X] _ p₁, algebraMap (residueAlgCl L)[X] _ p₂⟩) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
      (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨algebraMap (residueAlgCl L)[X] _ p₁, algebraMap (residueAlgCl L)[X] _ p₂⟩ := by
  intro _
  let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨vertexCluster f v, hne⟩
  have hi : compChartToChartIdx f hR2 v (some none) = Sum.inr (Sum.inr t) := by
    dsimp only [compChartToChartIdx]; rw [dite_eq_right hne]
  have hS : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v (some none)) =
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t := by
    rw [hi]; rfl
  have hd : compChartDenom ϖ hϖ f hR2 v (some none) = denomAnVBar ϖ hϖ f t := by
    dsimp only [compChartDenom]; rw [dite_eq_right hne]
  exact subalg_quadExt_heq_apply hS hd (hyperellipticInfPoly (compPoly ϖ hϖ f t.1))
    (compChartToQuad_some_none_anChild_even_heq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits
      hR2 v hne hev)
    x xAn hx_val p₁ p₂ hAn

/-- Evaluation of `compChartToQuad` on a child annulus chart (`α = some none`, non-root cluster)
in the odd-cardinality case, avoiding `whnf` unfolding of `coverChartAnOddEquiv`. -/
lemma compChartToQuad_anChild_odd_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hne : (vertexCluster f v).1 ≠ polyRootSetIn L f)
    (hev : ¬ Even (vertexCluster f v).1.card)
    (x : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v (some none)))
    (xAn : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits ⟨vertexCluster f v, hne⟩)
    (hx_val : x.1 = xAn.1)
    (p₁ p₂ : (residueAlgCl L)[X])
    (hAn : let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits
        ⟨vertexCluster f v, hne⟩ (Nat.not_even_iff_odd.mp hev)
        (xAn ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.2 =
        ⟨algebraMap (residueAlgCl L)[X] _ p₁, algebraMap (residueAlgCl L)[X] _ p₂⟩) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
      (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨algebraMap (residueAlgCl L)[X] _ p₁, algebraMap (residueAlgCl L)[X] _ p₂⟩ := by
  intro _
  let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨vertexCluster f v, hne⟩
  have hi : compChartToChartIdx f hR2 v (some none) = Sum.inr (Sum.inr t) := by
    dsimp only [compChartToChartIdx]; rw [dite_eq_right hne]
  have hS : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v (some none)) =
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t := by
    rw [hi]; rfl
  have hd : compChartDenom ϖ hϖ f hR2 v (some none) = denomAnVBar ϖ hϖ f t := by
    dsimp only [compChartDenom]; rw [dite_eq_right hne]
  exact subalg_quadExt_heq_apply hS hd (hyperellipticInfPoly (compPoly ϖ hϖ f t.1))
    (compChartToQuad_some_none_anChild_odd_heq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits
      hR2 v hne hev)
    x xAn hx_val p₁ p₂ hAn

omit [FiniteDimensional K L] in
lemma isLoc_ringPunct_of_anChild_eq (hR2 : 2 ≤ (polyRootSetIn L f).card)
    {j : ChartIdx L f} {t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }}
    (hj : j = Sum.inr (Sum.inr t))
    (hAiP : chartRing ϖ hϖ f hR2 j ≤ ringPunct ϖ hϖ f t.1)
    (h_i : chartRing ϖ hϖ f hR2 j) (hhi : h_i.1 = vCoord ϖ hϖ f t) :
    let _ : Algebra (chartRing ϖ hϖ f hR2 j) (ringPunct ϖ hϖ f t.1) :=
      (Subalgebra.inclusion hAiP).toAlgebra
    IsLocalization.Away h_i (ringPunct ϖ hϖ f t.1) := by
  subst hj
  have h_eq : h_i = (⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ : ringAn ϖ hϖ f t) :=
    Subtype.ext hhi
  subst h_eq
  exact ringPunct_self_isLoc_ringAn ϖ hϖ f t

omit [FiniteDimensional K L] in
lemma vCoord_mul_xCoord_quadExt (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (1 : CoverAmbientField L c f) =
      (⟨vCoord ϖ hϖ f t, 0⟩ : CoverAmbientField L c f) ^ 1 * ⟨xCoord ϖ hϖ f t.1, 0⟩ := by
  rw [pow_one, quadExt_mk_zero_mul_mk', mul_zero]
  apply QuadExt.ext
  · change 1 = vCoord ϖ hϖ f t * xCoord ϖ hϖ f t.1
    dsimp only [vCoord, xCoord]
    have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    have hne1 : ratX L - ratC (finsetCenter t.1.1) ≠ 0 := ratX_sub_ratC_ne_zero _
    have hne2 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1) ≠ 0 :=
      (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
    rw [div_mul_div_comm, mul_comm (ratC _), div_self (mul_ne_zero hne1 hne2)]
  · rfl

omit [FiniteDimensional K L] in
private lemma compFuncField_inl_mul_mk' (s : NonUberEvenCluster L f)
    (a u w : RatFunc (residueAlgCl L))
    (z : CompFuncField ϖ hϖ f (Sum.inl s)) (hz : z = ⟨u, w⟩) :
    (algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f (Sum.inl s)) a) * z =
      ⟨a * u, a * w⟩ := by
  subst hz; exact quadExt_mk_zero_mul_mk' a u w

lemma compChartToQuad_anChild_y_even (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hne : (vertexCluster f v).1 ≠ polyRootSetIn L f)
    (hev : Even (vertexCluster f v).1.card)
    (aInv : normRingOfIntegers L)
    (haInv_bar : resBar L aInv = (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d ⟨vertexCluster f v, hne⟩)⁻¹)
    (genAn : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits ⟨vertexCluster f v, hne⟩)
    (hgen_ev : genAn.1 = ⟨0, (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S ⟨vertexCluster f v, hne⟩).choose *
        (uCoord ϖ hϖ f ⟨vertexCluster f v, hne⟩) ^ ((vertexCluster f v).1.card / 2))⁻¹⟩)
    (y_cov : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v (some none)))
    (hy_val : y_cov.1 = ((algebraMap (normRingOfIntegers L) _ aInv * genAn :
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits ⟨vertexCluster f v, hne⟩) :
      CoverAmbientField L c f)) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
      (y_cov ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨algebraMap (residueAlgCl L)[X] _ 0,
       algebraMap (residueAlgCl L)[X] _ (anChildUnitPoly ϖ hϖ f ⟨vertexCluster f v, hne⟩)⟩ := by
  intro _
  let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨vertexCluster f v, hne⟩
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hγ_ne := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.1
  have hu_ne : uCoord ϖ hϖ f t ≠ 0 :=
    div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  have hg_ne : (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose *
      (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hγ_ne) (pow_ne_zero _ hu_ne))
  have ha_bar_ne := anScaleBar_ne_zero (p := p) ϖ hϖ f hp hc S heven_d t
  let y_target : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t :=
    algebraMap (normRingOfIntegers L) _ aInv * genAn
  let _ : Algebra (residueAlgCl L)
      (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L)
      (QuadExt AV (algebraMap (residueAlgCl L)[X] AV (hyperellipticInfPoly (compPoly ϖ hϖ f t.1)))) :=
    ((algebraMap AV _).comp (algebraMap (residueAlgCl L) AV)).toAlgebra
  refine compChartToQuad_anChild_even_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits
    hR2 v hne hev y_cov y_target hy_val 0 (anChildUnitPoly ϖ hϖ f t) ?_
  let p2 : AlgFiberProd (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev)
      (evAnEvenChild ϖ hϖ f t hev) →ₐ[residueAlgCl L] _ :=
    (AlgHom.snd (residueAlgCl L) _ _).comp (Subalgebra.val _)
  let φ_an := p2.comp (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev).toAlgHom
  have hgen_val : φ_an (genAn ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨0, algebraMap (residueAlgCl L) AV (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t) *
        algebraMap (residueAlgCl L)[X] AV (anChildUnitPoly ϖ hϖ f t)⟩ := by
    change (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev
      (genAn ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.2 = _
    refine (coverChartAnEvenEquiv_tmul_one_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev
      genAn 0 1 (congrArg QuadExt.fst hgen_ev)
      ((congrArg (· / _) (congrArg QuadExt.snd hgen_ev)).trans (div_self hg_ne))).trans ?_
    exact (quadExt_mk_mul_one
      (congrArg (fun z => z.1.2) (tmul_one_map_zero_algEquiv (chartBaseAnEquiv ϖ hϖ f t)
        (rfl : (0 : ringAn ϖ hϖ f t) = 0)))
      (congrArg (fun z => z.1.2) (tmul_one_map_one_algEquiv (chartBaseAnEquiv ϖ hϖ f t)
        (rfl : (1 : ringAn ϖ hϖ f t) = 1)))).trans
      (QuadExt.ext rfl (map_mul (algebraMap (residueAlgCl L)[X] AV) _ _))
  exact (algHom_mul_algMap_tmul_one_quadExt_inv φ_an aInv genAn
    (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t) ha_bar_ne
    (algebraMap (residueAlgCl L)[X] AV (anChildUnitPoly ϖ hϖ f t)) haInv_bar hgen_val).trans
    (QuadExt.ext ((algebraMap (residueAlgCl L)[X] AV).map_zero).symm rfl)

lemma compChartToQuad_anChild_y_odd (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hne : (vertexCluster f v).1 ≠ polyRootSetIn L f)
    (hev : ¬ Even (vertexCluster f v).1.card)
    (aInv : normRingOfIntegers L)
    (haInv_bar : resBar L aInv = (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d ⟨vertexCluster f v, hne⟩)⁻¹)
    (genAn : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits ⟨vertexCluster f v, hne⟩)
    (hgen_od : genAn.1 = ⟨0, (ratC ((ϖ : L) ^ ((clusterDepth ϖ hϖ f (vertexCluster f v) -
        clusterDepth ϖ hϖ f (parentProper f ⟨vertexCluster f v, hne⟩)) / 2).toNat) /
          uCoord ϖ hϖ f ⟨vertexCluster f v, hne⟩) *
        (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S ⟨vertexCluster f v, hne⟩).choose *
          (uCoord ϖ hϖ f ⟨vertexCluster f v, hne⟩) ^ ((vertexCluster f v).1.card / 2))⁻¹⟩)
    (y_cov : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v (some none)))
    (hy_val : y_cov.1 = ((algebraMap (normRingOfIntegers L) _ aInv * genAn :
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits ⟨vertexCluster f v, hne⟩) :
      CoverAmbientField L c f)) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
      (y_cov ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨algebraMap (residueAlgCl L)[X] _ 0,
       algebraMap (residueAlgCl L)[X] _ (anChildUnitPoly ϖ hϖ f ⟨vertexCluster f v, hne⟩)⟩ := by
  intro _
  let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨vertexCluster f v, hne⟩
  have hodd := Nat.not_even_iff_odd.mp hev
  have ha_bar_ne := anScaleBar_ne_zero (p := p) ϖ hϖ f hp hc S heven_d t
  let y_target : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t :=
    algebraMap (normRingOfIntegers L) _ aInv * genAn
  let _ : Algebra (residueAlgCl L)
      (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L)
      (QuadExt AV (algebraMap (residueAlgCl L)[X] AV (hyperellipticInfPoly (compPoly ϖ hϖ f t.1)))) :=
    ((algebraMap AV _).comp (algebraMap (residueAlgCl L) AV)).toAlgebra
  refine compChartToQuad_anChild_odd_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits
    hR2 v hne hev y_cov y_target hy_val 0 (anChildUnitPoly ϖ hϖ f t) ?_
  let p2 : AlgFiberProd (evAnOddParent ϖ hϖ f t hodd) (evAnOddChild ϖ hϖ f t hodd) →ₐ[residueAlgCl L] _ :=
    (AlgHom.snd (residueAlgCl L) _ _).comp (Subalgebra.val _)
  let φ_an := p2.comp (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd).toAlgHom
  have hz_mem : (⟨0, (ratC ((ϖ : L) ^ ((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)) / 2).toNat) /
      uCoord ϖ hϖ f t) * (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose *
      (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹⟩ : CoverAmbientField L c f) ∈
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t := hgen_od ▸ genAn.2
  have hgen_eq : genAn = ⟨_, hz_mem⟩ := Subtype.ext hgen_od
  have hgen_val : φ_an (genAn ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨0, algebraMap (residueAlgCl L) AV (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t) *
        algebraMap (residueAlgCl L)[X] AV (anChildUnitPoly ϖ hϖ f t)⟩ := by
    change (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd
      (genAn ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.2 = _
    rw [hgen_eq]
    exact congrArg Prod.snd (coverChartAnOddEquiv_z (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits
      t hodd hz_mem)
  exact (algHom_mul_algMap_tmul_one_quadExt_inv φ_an aInv genAn
    (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t) ha_bar_ne
    (algebraMap (residueAlgCl L)[X] AV (anChildUnitPoly ϖ hϖ f t)) haInv_bar hgen_val).trans
    (QuadExt.ext ((algebraMap (residueAlgCl L)[X] AV).map_zero).symm rfl)

lemma compChartToFuncField_anChild_y_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hne : (vertexCluster f v).1 ≠ polyRootSetIn L f)
    (y_cov : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v (some none)))
    (hto_y : let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
        (y_cov ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
        ⟨algebraMap (residueAlgCl L)[X] _ 0,
         algebraMap (residueAlgCl L)[X] _ (anChildUnitPoly ϖ hϖ f ⟨vertexCluster f v, hne⟩)⟩) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    compChartToFuncField ϖ hϖ f hR2 v (some none)
      (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
        (y_cov ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))) =
      (algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v) ((ratX (residueAlgCl L))⁻¹)) ^
        (((vertexCluster f v).1.card + 1) / 2) *
      compChartToFuncField ϖ hϖ f hR2 v none
        (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none
          ((⟨⟨0, (ratC (S.β (vertexCluster f v)))⁻¹⟩, ⟨zero_mem _, by
            rw [div_self (inv_ne_zero ((map_ne_zero _).mpr (S.β_ne (vertexCluster f v))))]; exact one_mem _⟩⟩ :
            coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v)) ⊗ₜ[normRingOfIntegers L]
            (1 : residueAlgCl L))) := by
  intro _
  let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨vertexCluster f v, hne⟩
  let n_y := (t.1.1.card + 1) / 2
  rw [compChartToFuncField_sm_y]
  refine compChartToFuncField_ringHom_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    v (some none) y_cov hto_y ((eval_toFunc_of_quad_inf ϖ hϖ f hR2 v 0 (anChildUnitPoly ϖ hϖ f t)).trans ?_)
  rw [← (algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v)).map_pow]
  have hdeg_sum := halfDegCeil_compPoly_add_sum_half_card ϖ hϖ f t.1
  have haev := aeval_inv_childUnitPoly ϖ hϖ f t.1
  clear hto_y y_cov
  cases v with
  | inl s0 =>
    have hfst : Polynomial.aeval ((ratX (residueAlgCl L))⁻¹) (0 : (residueAlgCl L)[X]) = 0 := map_zero _
    have hsnd : Polynomial.aeval ((ratX (residueAlgCl L))⁻¹) (anChildUnitPoly ϖ hϖ f t) /
        (ratX (residueAlgCl L)) ^ halfDegCeil (compPoly ϖ hϖ f ⟨s0.1, s0.2.1, s0.2.2.1⟩) =
        ((ratX (residueAlgCl L))⁻¹) ^ n_y *
          Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f (vertexCluster f (Sum.inl s0))) := by
      dsimp only [anChildUnitPoly, t, vertexCluster] at haev hdeg_sum ⊢
      rw [haev, div_eq_mul_inv, ← inv_pow]
      have hpow_eq : ((ratX (residueAlgCl L))⁻¹) ^ (∑ w ∈ properChildren f ⟨s0.1, s0.2.1, s0.2.2.1⟩, w.card / 2) *
          ((ratX (residueAlgCl L))⁻¹) ^ halfDegCeil (compPoly ϖ hϖ f ⟨s0.1, s0.2.1, s0.2.2.1⟩) =
          ((ratX (residueAlgCl L))⁻¹) ^ n_y := by
        rw [← pow_add, add_comm, hdeg_sum]; rfl
      rw [mul_right_comm, hpow_eq]
    exact (QuadExt.ext (hfst.trans (mul_zero _).symm) hsnd).trans
      (compFuncField_inl_mul_mk' ϖ hϖ f s0 (((ratX (residueAlgCl L))⁻¹) ^ n_y) 0 _ _ rfl).symm
  | inr sb =>
    rcases sb with ⟨s0, b⟩
    have hhalf0 : halfDegCeil (compPoly ϖ hϖ f t.1) = 0 := by
      dsimp only [t, vertexCluster]
      rw [compPoly_eq_one_of_isUberEven ϖ hϖ f s0]; simp [halfDegCeil]
    rw [hhalf0, zero_add] at hdeg_sum
    have heq : Polynomial.aeval ((ratX (residueAlgCl L))⁻¹) (anChildUnitPoly ϖ hϖ f t) =
        ((ratX (residueAlgCl L))⁻¹) ^ n_y *
          Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f (vertexCluster f (Sum.inr (s0, b)))) := by
      dsimp only [anChildUnitPoly, t, vertexCluster] at haev hdeg_sum ⊢
      rw [haev, hdeg_sum]; rfl
    cases b
    · exact (congrArg₂ (· + ·) (map_zero (Polynomial.aeval ((ratX (residueAlgCl L))⁻¹))) heq).trans (zero_add _)
    · exact ((congrArg₂ (· - ·) (map_zero (Polynomial.aeval ((ratX (residueAlgCl L))⁻¹))) heq).trans
        (zero_sub _)).trans (mul_neg _ _).symm

end SpecialFibreNormGlueHelpers

end SimplyBranched.Conductors.DDMM
