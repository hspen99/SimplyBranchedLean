/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreNormGenericHelpers

/-!
# Generic-Point Agreement Helpers for the Normalization `∐ C_v ⟶ X₀`

Proves generic-point agreement of the chart morphisms `compChartToX₀ v α : Spec (compChartRing v α) ⟶ X₀`
across the affine open cover `compChartOpenCover v`:
1. `generic_eq_of_punct_loc`: punctured-localization bridge over `ringPunct (vertexCluster v)`.
2. `compChartToX₀_generic_eq_inf` and `compChartToX₀_generic_eq_anParent`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial TensorProduct IntermediateField

universe u

section SpecialFibreNormGenericAbstract

/-! ## Section 0: Abstract Algebraic & Dependent-Equality Helpers -/

private lemma id_decidable_falseTrueCases_isTrue_heq {P : Prop} {α β : Sort _}
    {d : Decidable P}
    (f_false : ∀ (h' : ¬P), d = Decidable.isFalse h' → β)
    (f_true : ∀ (h' : P), d = Decidable.isTrue h' → β)
    (g : α) (h : P)
    (hf : ∀ (h' : P) (hd : d = Decidable.isTrue h'), HEq (f_true h' hd) g) :
    HEq (id (@Decidable.falseTrueCases P (fun a => d = a → β) f_false f_true d rfl)) g := by
  cases d with
  | isFalse h' => exact absurd h h'
  | isTrue h' => exact hf h' rfl

private lemma eq_rec_heq {α : Sort*} {a b : α} {motive : (x : α) → a = x → Sort*}
    (h : a = b) (x : motive a rfl) : HEq (@Eq.rec α a motive x b h) x := by
  cases h; exact HEq.rfl

private lemma algHom_heq_apply_of_idx {ι δ : Type*} {k O : Type u}
    [CommRing k] [CommRing O] [Algebra O k]
    {A : ι → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra O (A i)]
    {B : δ → Type u} [∀ d, CommRing (B d)] [∀ d, Algebra k (B d)]
    {i₁ i₂ : ι} {d₁ d₂ : δ}
    (hi : i₁ = i₂) (hd : d₁ = d₂)
    (f : let _ : Algebra k (A i₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         (A i₁ ⊗[O] k) →ₐ[k] B d₁)
    (g : let _ : Algebra k (A i₂ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         (A i₂ ⊗[O] k) →ₐ[k] B d₂)
    (hf : HEq f g)
    (x₁ : A i₁) (x₂ : A i₂) (hx : HEq x₁ x₂)
    (y₁ : B d₁) (y₂ : B d₂) (hy : HEq y₁ y₂)
    (hg : g (x₂ ⊗ₜ[O] (1 : k)) = y₂) :
    f (x₁ ⊗ₜ[O] (1 : k)) = y₁ := by
  subst hi; subst hd; cases hf; cases hx; cases hy
  exact hg

private lemma subalg_heq_of_val {ι : Type*} {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {S : ι → Subalgebra R A} {i₁ i₂ : ι} (hi : i₁ = i₂)
    {x₁ : S i₁} {x₂ : S i₂} (hval : (x₁ : A) = (x₂ : A)) : HEq x₁ x₂ := by
  subst hi; exact heq_of_eq (Subtype.ext hval)

private lemma quadExt_loc_mk_heq {k : Type u} [CommRing k]
    {d₁ d₂ : k[X]} (hd : d₁ = d₂) (q p₁ p₂ : k[X]) :
    HEq
      (⟨algebraMap k[X] (Localization.Away d₁) p₁, algebraMap k[X] (Localization.Away d₁) p₂⟩ :
        QuadExt (Localization.Away d₁) (algebraMap k[X] _ q))
      (⟨algebraMap k[X] (Localization.Away d₂) p₁, algebraMap k[X] (Localization.Away d₂) p₂⟩ :
        QuadExt (Localization.Away d₂) (algebraMap k[X] _ q)) := by
  subst hd; exact HEq.rfl

private lemma quadExt_mk_zero_mul_mk {A : Type u} [CommRing A] {h : A} (a c d : A) :
    (⟨a, 0⟩ : QuadExt A h) * ⟨c, d⟩ = ⟨a * c, a * d⟩ :=
  QuadExt.ext
    (by rw [quadExt_mul_fst, mul_zero, zero_mul, add_zero])
    (by rw [quadExt_mul_snd, zero_mul, add_zero])

private lemma quadExt_mk_zero_pow_one_mul_inv {F : Type u} [Field F] {h : F} {a : F} (ha : a ≠ 0) :
    (1 : QuadExt F h) = (⟨a⁻¹, 0⟩ : QuadExt F h) ^ 1 * ⟨a, 0⟩ := by
  rw [pow_one, quadExt_mk_zero_mul_mk, inv_mul_cancel₀ ha, mul_zero]; rfl

private lemma quadExt_mk_zero_pow_mul_snd {F : Type u} [Field F] {h : F} (a b : F) (m : ℕ) :
    (⟨0, a ^ m / b⟩ : QuadExt F h) = (⟨a, 0⟩ : QuadExt F h) ^ m * ⟨0, b⁻¹⟩ := by
  rw [quadExt_mk_zero_pow, quadExt_mk_zero_mul_mk, mul_zero, div_eq_mul_inv]

private lemma quadExt_subalg_add_algMap {O F : Type u} [CommRing O] [Field F] [Algebra O F] {h : F}
    {A : Subalgebra O (QuadExt F h)}
    (q : A) (r : O) {u x c : F}
    (hq : (q : QuadExt F h) = ⟨u, 0⟩)
    (hr : ((algebraMap O A r : A) : QuadExt F h) = ⟨c, 0⟩)
    (hux : u + c = x) :
    ((q + algebraMap O A r : A) : QuadExt F h) = (q : QuadExt F h) ^ 0 * ⟨x, 0⟩ := by
  rw [pow_zero, one_mul, Subalgebra.coe_add, hq, hr]
  exact QuadExt.ext hux (add_zero 0)

private lemma quadExt_subalg_cancel_y {O F : Type u} [CommRing O] [Field F] [Algebra O F] {h : F}
    {A : Subalgebra O (QuadExt F h)}
    (r : O) (q y : A) (k : ℕ) {γ β u : F} (hγ : γ ≠ 0) (hu : u ≠ 0)
    (hr : ((algebraMap O A r : A) : QuadExt F h) = ⟨γ / β, 0⟩)
    (hq : (q : QuadExt F h) = ⟨u, 0⟩)
    (hy : (y : QuadExt F h) = ⟨0, (γ * u ^ k)⁻¹⟩) :
    ((algebraMap O A r * q ^ k * y : A) : QuadExt F h) = (q : QuadExt F h) ^ 0 * ⟨0, β⁻¹⟩ := by
  rw [pow_zero, one_mul, subalg_coe_mul_pow_mul, hr, hq, hy, quadExt_mk_zero_pow,
    quadExt_mk_zero_mul_mk, mul_zero, quadExt_mk_zero_mul_mk, mul_zero]
  refine QuadExt.ext rfl ?_
  rw [div_eq_mul_inv, mul_inv]
  have h1 : γ * β⁻¹ * u ^ k * (γ⁻¹ * (u ^ k)⁻¹) = (γ * γ⁻¹) * (u ^ k * (u ^ k)⁻¹) * β⁻¹ := by ring
  rw [h1, mul_inv_cancel₀ hγ, mul_inv_cancel₀ (pow_ne_zero k hu), one_mul, one_mul]

private lemma eval_one_eq_pow_one_mul_inv {O k A B F : Type u}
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

private lemma eval_algMap_mul_pow_mul {O k A B : Type u}
    [CommRing O] [CommRing k] [Algebra O k] [CommRing A] [Algebra O A]
    [CommRing B] [Algebra k B]
    (φ : let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         (A ⊗[O] k) →ₐ[k] B)
    (r : O) (q y : A) (k_exp : ℕ) {u : B}
    (hr : algebraMap O k r = 1)
    (hq : φ (q ⊗ₜ[O] (1 : k)) = u) :
    φ ((algebraMap O A r * q ^ k_exp * y) ⊗ₜ[O] (1 : k)) =
      u ^ k_exp * φ (y ⊗ₜ[O] (1 : k)) := by
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  rw [tmul_one_map_mul_pow_mul_algHom φ (algebraMap O A r) q y k_exp,
    algHom_tensor_algebraMap_tmul_one φ r, hr, map_one, one_mul, hq]

private lemma eval_add_algMap_eq_pow_zero_mul {O k A B F : Type u}
    [CommRing O] [CommRing k] [Algebra O k] [CommRing A] [Algebra O A]
    [Field B] [Algebra k B] [Field F] [Algebra F B]
    (φ : let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         (A ⊗[O] k) →ₐ[k] B)
    {q : A} (r : O) {x c : F} {e0 : B}
    (hq : φ (q ⊗ₜ[O] (1 : k)) = algebraMap F B (x - c))
    (hc : algebraMap k B (algebraMap O k r) = algebraMap F B c)
    (he0 : e0 = algebraMap F B x) :
    φ ((q + algebraMap O A r) ⊗ₜ[O] (1 : k)) = (φ (q ⊗ₜ[O] (1 : k))) ^ 0 * e0 := by
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  rw [tmul_one_map_add_algHom φ q (algebraMap O A r), algHom_tensor_algebraMap_tmul_one φ r,
    hq, hc, he0, pow_zero, one_mul, ← map_add, sub_add_cancel]

private lemma eval_eq_pow_mul_of_eq {B : Type u} [Monoid B] {y q a e0 : B} {m : ℕ}
    (hq : q = a) (hy : y = a ^ m * e0) : y = q ^ m * e0 := by
  rw [hq]; exact hy

private lemma eval_eq_pow_zero_mul_of_eq {B : Type u} [Monoid B] {y q e0 : B}
    (hy : y = e0) : y = q ^ 0 * e0 := by
  rw [pow_zero, one_mul]; exact hy

end SpecialFibreNormGenericAbstract

section SpecialFibreNormGeneric

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])

/-! ## Section 1: Punctured-Localization Bridge -/

private lemma exists_sup_hom_of_punct_loc (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f) (s : ProperCluster L f)
    (hAiP : chartRing ϖ hϖ f hR2 i ≤ ringPunct ϖ hϖ f s)
    (h_i : chartRing ϖ hϖ f hR2 i) (hhi_ne : (h_i : RatFunc L) ≠ 0)
    (hloc_i : let _ : Algebra (chartRing ϖ hϖ f hR2 i) (ringPunct ϖ hϖ f s) :=
        (Subalgebra.inclusion hAiP).toAlgebra
      IsLocalization.Away h_i (ringPunct ϖ hϖ f s))
    {F : Type u} [Field F]
    (ψ_i : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i →+* F)
    (hq_ne : ψ_i (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i h_i) ≠ 0) :
    ∃ ψ_sup : ((coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊔
        coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s)) :
        Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f))) →+* F,
      ψ_sup.comp (Subalgebra.inclusion le_sup_left).toRingHom = ψ_i := by
  let Ai := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  let A0 := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s))
  let q_i : Ai := chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i h_i
  let Bi : Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f) :=
    (integralClosure (chartRing ϖ hϖ f hR2 i) (CoverAmbientField L c f)).restrictScalars (normRingOfIntegers L)
  let BP : Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f) :=
    (integralClosure (ringPunct ϖ hϖ f s) (CoverAmbientField L c f)).restrictScalars (normRingOfIntegers L)
  have hBi_eq : Ai = Bi :=
    coverRing_eq_integralClosure (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  have hB0_eq : A0 = (integralClosure (ringSm ϖ hϖ f s) (CoverAmbientField L c f)).restrictScalars (normRingOfIntegers L) :=
    coverRing_eq_integralClosure (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s))
  let hField : Field (CoverAmbientField L c f) :=
    quadExtRatFuncField ((map_ne_zero _).mpr hc) (hf_mon.map _) hf_sep.map
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
          have := polyRootSetIn_card L hf_sep hf_splits; omega)
  have hBiP : Bi ≤ BP := by
    let _ := hField; exact integralClosure_restrictScalars_mono hAiP
  have hB0P : A0 ≤ BP := by
    let _ := hField; rw [hB0_eq]; exact integralClosure_restrictScalars_mono (ringSm_le_ringPunct ϖ hϖ f s)
  let _ : Algebra Bi BP := (Subalgebra.inclusion hBiP).toAlgebra
  let q_Bi : Bi := ⟨algebraMap (RatFunc L) (CoverAmbientField L c f) (h_i : RatFunc L),
    isIntegral_algebraMap (R := chartRing ϖ hϖ f hR2 i) (A := CoverAmbientField L c f) (x := h_i)⟩
  have _ : IsLocalization.Away q_Bi BP := by
    let _ := hField
    exact integralClosure_away_isLoc (R := normRingOfIntegers L)
      (F := RatFunc L) (K := CoverAmbientField L c f) hAiP h_i hhi_ne hloc_i
  let eBi : Bi ≃+* Ai := RingEquiv.subsemiringCongr (congrArg Subalgebra.toSubsemiring hBi_eq.symm)
  let ψ_Bi : Bi →+* F := ψ_i.comp eBi.toRingHom
  have hqBi_eq : eBi q_Bi = q_i := Subtype.ext rfl
  have hqBi_unit : IsUnit (ψ_Bi q_Bi) := isUnit_iff_ne_zero.mpr (by change ψ_i (eBi q_Bi) ≠ 0; rw [hqBi_eq]; exact hq_ne)
  let ψ_P : BP →+* F := IsLocalization.Away.lift q_Bi (g := ψ_Bi) hqBi_unit
  have hsupP : (Ai ⊔ A0 : Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f)) ≤ BP :=
    sup_le (hBi_eq ▸ hBiP) hB0P
  refine ⟨ψ_P.comp (Subalgebra.inclusion hsupP).toRingHom, ?_⟩
  ext x; change ψ_P (algebraMap Bi BP (eBi.symm x)) = ψ_i x
  rw [IsLocalization.Away.lift_eq]; change ψ_i (eBi (eBi.symm x)) = ψ_i x; rw [eBi.apply_symm_apply]

lemma generic_eq_of_punct_loc (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v)
    (hAiP : chartRing ϖ hϖ f hR2 (compChartToChartIdx f hR2 v α) ≤ ringPunct ϖ hϖ f (vertexCluster f v))
    (h_i : chartRing ϖ hϖ f hR2 (compChartToChartIdx f hR2 v α))
    (hhi_ne : (h_i : RatFunc L) ≠ 0)
    (hloc_i : let _ : Algebra (chartRing ϖ hϖ f hR2 (compChartToChartIdx f hR2 v α)) (ringPunct ϖ hϖ f (vertexCluster f v)) :=
        (Subalgebra.inclusion hAiP).toAlgebra
      IsLocalization.Away h_i (ringPunct ϖ hϖ f (vertexCluster f v)))
    (hdata : let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
     let i := compChartToChartIdx f hR2 v α
     let q_i := chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i h_i
     let ev_i : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i →
         CompFuncField ϖ hϖ f v := fun x =>
       compChartToFuncField ϖ hϖ f hR2 v α
         (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α
           (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)))
     let ev_0 : coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v) →
         CompFuncField ϖ hϖ f v := fun x =>
       compChartToFuncField ϖ hϖ f hR2 v none
         (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none
           (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)))
     ev_i q_i ≠ 0 ∧
     (∃ (n : ℕ) (y : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i),
       (y : CoverAmbientField L c f) = (q_i : CoverAmbientField L c f) ^ n * ⟨xCoord ϖ hϖ f (vertexCluster f v), 0⟩ ∧
       ev_i y = (ev_i q_i) ^ n * ev_0 ⟨⟨xCoord ϖ hϖ f (vertexCluster f v), 0⟩,
         ⟨Algebra.subset_adjoin (Set.mem_insert _ _), by simp⟩⟩) ∧
     (∃ (n : ℕ) (y : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i),
       (y : CoverAmbientField L c f) = (q_i : CoverAmbientField L c f) ^ n * ⟨0, (ratC (S.β (vertexCluster f v)))⁻¹⟩ ∧
       ev_i y = (ev_i q_i) ^ n * ev_0 ⟨⟨0, (ratC (S.β (vertexCluster f v)))⁻¹⟩, ⟨zero_mem _, by
         rw [div_self (inv_ne_zero ((map_ne_zero _).mpr (S.β_ne (vertexCluster f v))))]; exact one_mem _⟩⟩)) :
    Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v α).toRingHom) ≫
        compChartToX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α =
      Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v none).toRingHom) ≫
        compChartToX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  let i := compChartToChartIdx f hR2 v α
  let i₀ : ChartIdx L f := Sum.inr (Sum.inl (vertexCluster f v))
  let s := vertexCluster f v
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (compChartToChartIdx f hR2 v α) ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (compChartToChartIdx f hR2 v none) ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  let ψ_i : DH.A i →+* CompFuncField ϖ hϖ f v :=
    (compChartToFuncField ϖ hϖ f hR2 v α).toRingHom.comp
      ((compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom (R := normRingOfIntegers L) (B := residueAlgCl L)))
  let ψ_0 : DH.A i₀ →+* CompFuncField ϖ hϖ f v :=
    (compChartToFuncField ϖ hϖ f hR2 v none).toRingHom.comp
      ((compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom (R := normRingOfIntegers L) (B := residueAlgCl L)))
  obtain ⟨hq_ne, ⟨nx, yx, hyx_eq, hyx_ψ⟩, ⟨ny, yy, hyy_eq, hyy_ψ⟩⟩ := hdata
  obtain ⟨ψ_sup, hleft⟩ := exists_sup_hom_of_punct_loc (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep
    hf_even hf_splits hR2 i s hAiP h_i hhi_ne hloc_i ψ_i hq_ne
  have hright : ψ_sup.comp (Subalgebra.inclusion le_sup_right).toRingHom = ψ_0 := by
    refine coverRingSm_hom_ext ϖ hϖ c f S hf_mon hf_sep hf_splits s ?_ ?_ ?_
    · intro r
      exact (subalg_sup_apply_right_algebraMap ψ_sup ψ_i hleft r).trans
        ((algHom_tensor_algebraMap_tmul_one
          ((compChartToFuncField ϖ hϖ f hR2 v α).comp
            (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α)) r).trans
          (algHom_tensor_algebraMap_tmul_one
            ((compChartToFuncField ϖ hϖ f hR2 v none).comp
              (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none)) r).symm)
    · exact subalg_sup_apply_right_of_mul_pow ψ_sup ψ_i hleft hq_ne hyx_eq hyx_ψ
    · exact subalg_sup_apply_right_of_mul_pow ψ_sup ψ_i hleft hq_ne hyy_eq hyy_ψ
  apply pullback.hom_ext
  · exact subringGlueBaseChart_spec_comp_fst_eq (k := residueAlgCl L) DH i i₀
      (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α).toRingHom
      (compChartToFuncField ϖ hϖ f hR2 v α).toRingHom
      (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none).toRingHom
      (compChartToFuncField ϖ hϖ f hR2 v none).toRingHom
      ψ_sup hleft hright
  · rw [Category.assoc, Category.assoc, compChartToX₀_over, compChartToX₀_over,
      ← Category.assoc, ← Category.assoc, compChartToFuncField_open_eq]

/-! ## Section 2: Generic-Point Agreement on `∞` and Parent `t^{an}` -/

omit [FiniteDimensional K L] in
private lemma isLoc_ringPunct_of_inf_eq (hR2 : 2 ≤ (polyRootSetIn L f).card)
    {j : ChartIdx L f} {s' : ProperCluster L f}
    (hj : j = Sum.inl ⟨()⟩) (hs : s' = rootProper f hR2)
    (hAiP : chartRing ϖ hϖ f hR2 j ≤ ringPunct ϖ hϖ f s')
    (h_i : chartRing ϖ hϖ f hR2 j) (hhi : h_i.1 = zInfCoord ϖ hϖ f hR2) :
    let _ : Algebra (chartRing ϖ hϖ f hR2 j) (ringPunct ϖ hϖ f s') :=
      (Subalgebra.inclusion hAiP).toAlgebra
    IsLocalization.Away h_i (ringPunct ϖ hϖ f s') := by
  subst hj; subst hs
  have h_eq : h_i = (⟨zInfCoord ϖ hϖ f hR2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : ringInf ϖ hϖ f hR2) :=
    Subtype.ext hhi
  subst h_eq
  exact ringPunct_isLoc_ringInf ϖ hϖ f hR2

omit [FiniteDimensional K L] in
private lemma isLoc_ringPunct_of_parentProper_eq (hR2 : 2 ≤ (polyRootSetIn L f).card)
    {s' : ProperCluster L f} {t0 : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }}
    (hpar : parentProper f t0 = s')
    (hAiP : chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t0)) ≤ ringPunct ϖ hϖ f s') :
    let _ : Algebra (chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t0))) (ringPunct ϖ hϖ f s') :=
      (Subalgebra.inclusion hAiP).toAlgebra
    IsLocalization.Away
      (⟨uCoord ϖ hϖ f t0, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ :
        chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t0)))
      (ringPunct ϖ hϖ f s') := by
  subst hpar; exact ringPunct_parent_isLoc_ringAn ϖ hϖ f t0

omit [FiniteDimensional K L] in
private lemma compFuncField_inl_mul_mk (s : NonUberEvenCluster L f)
    (a u w : RatFunc (residueAlgCl L))
    (z : CompFuncField ϖ hϖ f (Sum.inl s)) (hz : z = ⟨u, w⟩) :
    (algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f (Sum.inl s)) a) * z =
      ⟨a * u, a * w⟩ := by
  subst hz; exact quadExt_mk_zero_mul_mk a u w

private lemma compChartToQuad_inf_heq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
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

private lemma compChartToQuad_inf_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hR : (vertexCluster f v).1 = polyRootSetIn L f)
    (x : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v (some none)))
    (xInf : coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2)
    (hx_val : x.1 = xInf.1)
    (p₁ p₂ : (residueAlgCl L)[X])
    (hinf : let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      coverChartInfEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2
        (xInf ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
        ⟨algebraMap (residueAlgCl L)[X] _ p₁, algebraMap (residueAlgCl L)[X] _ p₂⟩) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
      (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨algebraMap (residueAlgCl L)[X] _ p₁, algebraMap (residueAlgCl L)[X] _ p₂⟩ := by
  intro _
  have hi : compChartToChartIdx f hR2 v (some none) = Sum.inl ⟨()⟩ := by
    dsimp only [compChartToChartIdx]; rw [dite_eq_left hR]
  have hd : compChartDenom ϖ hϖ f hR2 v (some none) = denomInfBar ϖ hϖ f hR2 := by
    dsimp only [compChartDenom]; rw [dite_eq_left hR]
  let B : (residueAlgCl L)[X] → Type u := fun d =>
    QuadExt (Localization.Away d)
      (algebraMap (residueAlgCl L)[X] (Localization.Away d) (compChartPoly ϖ hϖ f v (some none)))
  let _ : ∀ d, Algebra (residueAlgCl L) (B d) := fun d =>
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    ((algebraMap (Localization.Away d) (B d)).comp (algebraMap (residueAlgCl L) (Localization.Away d))).toAlgebra
  let A_loc := Localization.Away (denomInfBar ϖ hϖ f hR2)
  let _ : Algebra (residueAlgCl L) A_loc :=
    ((algebraMap (residueAlgCl L)[X] A_loc).comp Polynomial.C).toAlgebra
  let h₁ : A_loc := algebraMap (residueAlgCl L)[X] A_loc (hyperellipticInfPoly (compPoly ϖ hϖ f (rootProper f hR2)))
  let h₂ : A_loc := algebraMap (residueAlgCl L)[X] A_loc (hyperellipticInfPoly (compPoly ϖ hϖ f (vertexCluster f v)))
  let _ : Algebra (residueAlgCl L) (QuadExt A_loc h₁) :=
    ((algebraMap A_loc (QuadExt A_loc h₁)).comp (algebraMap (residueAlgCl L) A_loc)).toAlgebra
  let _ : Algebra (residueAlgCl L) (QuadExt A_loc h₂) :=
    ((algebraMap A_loc (QuadExt A_loc h₂)).comp (algebraMap (residueAlgCl L) A_loc)).toAlgebra
  let _ : Algebra (residueAlgCl L)
      (coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let eMap := quadExtMapEquiv (AlgEquiv.refl (R := residueAlgCl L) (A₁ := A_loc))
    (hA := h₁) (hB := h₂)
    (congrArg (fun u => algebraMap (residueAlgCl L)[X] A_loc (hyperellipticInfPoly (compPoly ϖ hϖ f u)))
      (Subtype.ext hR : vertexCluster f v = rootProper f hR2).symm)
  let g_inf : (coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2
      ⊗[normRingOfIntegers L] residueAlgCl L) →ₐ[residueAlgCl L] QuadExt A_loc h₂ :=
    eMap.toAlgHom.comp (coverChartInfEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2).toAlgHom
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (Sum.inl ⟨()⟩) ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  exact algHom_heq_apply_of_idx
    (A := fun j => coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 j)
    (B := B)
    hi hd
    (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none))
    g_inf
    (compChartToQuad_inf_heq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v hR)
    x xInf
    (subalg_heq_of_val (S := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2) hi hx_val)
    ⟨algebraMap (residueAlgCl L)[X] _ p₁, algebraMap (residueAlgCl L)[X] _ p₂⟩
    ⟨algebraMap (residueAlgCl L)[X] _ p₁, algebraMap (residueAlgCl L)[X] _ p₂⟩
    (quadExt_loc_mk_heq hd (compChartPoly ϖ hϖ f v (some none)) p₁ p₂)
    ((congrArg eMap hinf).trans (QuadExt.ext rfl rfl))

private lemma compChartToQuad_anParent_even (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (t : ProperChildOf f (vertexCluster f v))
    (hev : Even t.1.1.1.card)
    (x : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t.1) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some (some t))
      (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨(coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t.1 hev
        (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1.fst,
       (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t.1 hev
        (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1.snd⟩ := by
  intro _
  change compChartToQuad_anParent (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v t
    (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) = _
  dsimp only [compChartToQuad_anParent]
  exact dite_algHom_apply_left
    (k := residueAlgCl L)
    (A := coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t.1 ⊗[normRingOfIntegers L] residueAlgCl L)
    (B := QuadExt (Localization.Away (denomAnUxBar ϖ hϖ f t.1))
      (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t.1))
        (compPoly ϖ hϖ f (vertexCluster f v))))
    _ _ hev (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))

private lemma compChartToQuad_anParent_odd (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (t : ProperChildOf f (vertexCluster f v))
    (hev : ¬ Even t.1.1.1.card)
    (x : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t.1) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some (some t))
      (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨(coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t.1 (Nat.not_even_iff_odd.mp hev)
        (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1.fst,
       (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t.1 (Nat.not_even_iff_odd.mp hev)
        (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1.snd⟩ := by
  intro _
  change compChartToQuad_anParent (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v t
    (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) = _
  dsimp only [compChartToQuad_anParent]
  exact dite_algHom_apply_right
    (k := residueAlgCl L)
    (A := coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t.1 ⊗[normRingOfIntegers L] residueAlgCl L)
    (B := QuadExt (Localization.Away (denomAnUxBar ϖ hϖ f t.1))
      (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t.1))
        (compPoly ϖ hϖ f (vertexCluster f v))))
    _ _ hev (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))

private lemma y_an_mem_coverRingAn (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (⟨0, (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose *
      (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹⟩ : CoverAmbientField L c f) ∈
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hu_ne : uCoord ϖ hϖ f t ≠ 0 :=
    div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  have hg_ne : (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose *
      (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero ((map_ne_zero _).mpr (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.1)
      (pow_ne_zero _ hu_ne))
  dsimp only [coverRingAn]
  by_cases hev : Even t.1.1.card
  · rw [dite_eq_left hev]
    exact ⟨zero_mem _, by rw [div_self hg_ne]; exact one_mem _⟩
  · rw [dite_eq_right hev]
    exact ⟨zero_mem _, by rw [div_self hg_ne]; exact Submodule.subset_span (Set.mem_insert _ _)⟩

private lemma compChartToQuad_anParent_u (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (t : ProperChildOf f (vertexCluster f v)) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let h_i : ringAn ϖ hϖ f t.1 := ⟨uCoord ϖ hϖ f t.1, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    let q_i : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t.1 :=
      chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (Sum.inr (Sum.inr t.1)) h_i
    compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some (some t))
      (q_i ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨algebraMap (residueAlgCl L)[X] _ (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f (vertexCluster f v) t.1.1.1)),
       algebraMap (residueAlgCl L)[X] _ 0⟩ := by
  intro _ h_i q_i
  have hpar : parentProper f t.1 = vertexCluster f v := parentProper_of_mem_properChildren f t
  have hu_bar : (chartBaseAnEquiv ϖ hϖ f t.1 (h_i ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1 =
      algebraMap (residueAlgCl L)[X] _ (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f (vertexCluster f v) t.1.1.1)) :=
    (congrArg Prod.fst (chartBaseAnEquiv_u ϖ hϖ f t.1)).trans
      (congrArg (fun u => algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t.1))
        (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f u t.1.1.1))) hpar)
  by_cases hev : Even t.1.1.1.card
  · have hbase := coverChartAnEvenEquiv_tmul_one_fst (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t.1 hev
      q_i h_i 0 rfl (zero_div _)
    have hbase_fst := congrArg QuadExt.fst hbase
    have hbase_snd := congrArg QuadExt.snd hbase
    have h0 : (chartBaseAnEquiv ϖ hϖ f t.1 ((0 : ringAn ϖ hϖ f t.1) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1 = 0 :=
      congrArg (fun z => z.1.1) (tmul_one_map_zero_algEquiv (chartBaseAnEquiv ϖ hϖ f t.1) rfl)
    refine (compChartToQuad_anParent_even (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v t hev q_i).trans
      (QuadExt.ext (hbase_fst.trans hu_bar) ?_)
    exact (hbase_snd.trans ((congrArg (_ * ·) h0).trans (mul_zero _))).trans
      ((algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t.1))).map_zero).symm
  · have h1 := congrArg Prod.fst (coverChartAnOddEquiv_base (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits
      t.1 (Nat.not_even_iff_odd.mp hev) h_i q_i.2)
    have h1_fst := congrArg QuadExt.fst h1
    have h1_snd := congrArg QuadExt.snd h1
    exact (compChartToQuad_anParent_odd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v t hev q_i).trans
      (QuadExt.ext (h1_fst.trans hu_bar)
        (h1_snd.trans ((algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t.1))).map_zero).symm))

private lemma compChartToQuad_anParent_y (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (t : ProperChildOf f (vertexCluster f v)) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let y_an : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t.1 :=
      ⟨⟨0, (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t.1).choose *
        (uCoord ϖ hϖ f t.1) ^ (t.1.1.1.card / 2))⁻¹⟩,
        y_an_mem_coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t.1⟩
    compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some (some t))
      (y_an ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨algebraMap (residueAlgCl L)[X] _ 0, algebraMap (residueAlgCl L)[X] _ (anParentUnitPoly ϖ hϖ f t.1)⟩ := by
  intro _ y_an
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hu_ne : uCoord ϖ hϖ f t.1 ≠ 0 :=
    div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  have hg_ne : (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t.1).choose *
      (uCoord ϖ hϖ f t.1) ^ (t.1.1.1.card / 2))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero ((map_ne_zero _).mpr (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t.1).choose_spec.1)
      (pow_ne_zero _ hu_ne))
  by_cases hev : Even t.1.1.1.card
  · have hbase := coverChartAnEvenEquiv_tmul_one_fst (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t.1 hev
      y_an 0 1 rfl (div_self hg_ne)
    have hbase_fst := congrArg QuadExt.fst hbase
    have hbase_snd := congrArg QuadExt.snd hbase
    have h0 : (chartBaseAnEquiv ϖ hϖ f t.1 ((0 : ringAn ϖ hϖ f t.1) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1 = 0 :=
      congrArg (fun z => z.1.1) (tmul_one_map_zero_algEquiv (chartBaseAnEquiv ϖ hϖ f t.1) rfl)
    have h1 : (chartBaseAnEquiv ϖ hϖ f t.1 ((1 : ringAn ϖ hϖ f t.1) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1 = 1 :=
      congrArg (fun z => z.1.1) (tmul_one_map_one_algEquiv (chartBaseAnEquiv ϖ hϖ f t.1) rfl)
    refine (compChartToQuad_anParent_even (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v t hev y_an).trans
      (QuadExt.ext ?_ ?_)
    · exact (hbase_fst.trans h0).trans
        ((algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t.1))).map_zero).symm
    · exact hbase_snd.trans ((congrArg (_ * ·) h1).trans (mul_one _))
  · have hy_o := congrArg Prod.fst (coverChartAnOddEquiv_y (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits
      t.1 (Nat.not_even_iff_odd.mp hev) (y_an_mem_coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t.1))
    have hy_fst := congrArg QuadExt.fst hy_o
    have hy_snd := congrArg QuadExt.snd hy_o
    exact (compChartToQuad_anParent_odd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v t hev y_an).trans
      (QuadExt.ext
        (hy_fst.trans ((algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t.1))).map_zero).symm)
        hy_snd)

private lemma compChartToFuncField_inf_y_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hR : (vertexCluster f v).1 = polyRootSetIn L f)
    (hhi_ne : zInfCoord ϖ hϖ f hR2 ≠ 0)
    (yInf_cov : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v (some none)))
    (hy_val : yInf_cov.1 = ⟨0, (zInfCoord ϖ hϖ f hR2) ^ (f.natDegree / 2) / ratC (S.β (rootProper f hR2))⟩) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    compChartToFuncField ϖ hϖ f hR2 v (some none)
      (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
        (yInf_cov ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))) =
      (algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v) ((ratX (residueAlgCl L))⁻¹)) ^ (f.natDegree / 2) *
      compChartToFuncField ϖ hϖ f hR2 v none
        (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none
          ((⟨⟨0, (ratC (S.β (vertexCluster f v)))⁻¹⟩, ⟨zero_mem _, by
            rw [div_self (inv_ne_zero ((map_ne_zero _).mpr (S.β_ne (vertexCluster f v))))]; exact one_mem _⟩⟩ :
            coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v)) ⊗ₜ[normRingOfIntegers L]
            (1 : residueAlgCl L))) := by
  intro _
  let R0 := rootProper f hR2
  let m := f.natDegree / 2
  have hs_eq : vertexCluster f v = R0 := Subtype.ext hR
  have hm_eq : m = (R0.1.card + 1) / 2 := by
    have hc := polyRootSetIn_card L hf_sep hf_splits; obtain ⟨k, hk⟩ := hf_even; dsimp only [m, R0, rootProper]; omega
  have hyInf_mem : (⟨0, (zInfCoord ϖ hϖ f hR2) ^ m / ratC (S.β R0)⟩ : CoverAmbientField L c f) ∈
      coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2 :=
    ⟨zero_mem _, by rw [div_self (div_ne_zero (pow_ne_zero m hhi_ne) ((map_ne_zero _).mpr (S.β_ne R0)))]; exact one_mem _⟩
  let yInf : coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2 :=
    ⟨⟨0, (zInfCoord ϖ hϖ f hR2) ^ m / ratC (S.β R0)⟩, hyInf_mem⟩
  have hto_y : compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
      (yInf_cov ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨algebraMap (residueAlgCl L)[X] _ 0, algebraMap (residueAlgCl L)[X] _ (infUnitPoly ϖ hϖ f hR2)⟩ :=
    compChartToQuad_inf_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v hR yInf_cov yInf hy_val
      0 (infUnitPoly ϖ hϖ f hR2)
      ((coverChartInfEquiv_tmul_one (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2 yInf).trans
        ((quadExt_mk_mul_one
          (tmul_one_map_zero_algEquiv (chartBaseInfEquiv ϖ hϖ f hR2)
            (show (⟨yInf.1.fst, yInf.2.1⟩ : ringInf ϖ hϖ f hR2) = 0 from rfl))
          (tmul_one_map_one_algEquiv (chartBaseInfEquiv ϖ hϖ f hR2)
            (show (⟨yInf.1.snd / ((zInfCoord ϖ hϖ f hR2) ^ (f.natDegree / 2) / ratC (S.β (rootProper f hR2))),
              yInf.2.2⟩ : ringInf ϖ hϖ f hR2) = 1 from
              Subtype.ext (div_self (div_ne_zero (pow_ne_zero m hhi_ne) ((map_ne_zero _).mpr (S.β_ne R0))))))).trans
          (QuadExt.ext ((algebraMap (residueAlgCl L)[X] _).map_zero).symm rfl)))
  rw [compChartToFuncField_sm_y]
  refine compChartToFuncField_ringHom_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    v (some none) yInf_cov hto_y ((eval_toFunc_of_quad_inf ϖ hϖ f hR2 v 0 (infUnitPoly ϖ hϖ f hR2)).trans ?_)
  rw [← (algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v)).map_pow]
  have hdeg_sum := halfDegCeil_compPoly_add_sum_half_card ϖ hϖ f R0
  have haev := aeval_inv_childUnitPoly ϖ hϖ f R0
  clear hto_y yInf hyInf_mem yInf_cov hy_val
  cases v with
  | inl s =>
    have hs' : (⟨s.1, s.2.1, s.2.2.1⟩ : ProperCluster L f) = R0 := hs_eq
    have hfst : Polynomial.aeval ((ratX (residueAlgCl L))⁻¹) (0 : (residueAlgCl L)[X]) = 0 := map_zero _
    have hsnd : Polynomial.aeval ((ratX (residueAlgCl L))⁻¹) (infUnitPoly ϖ hϖ f hR2) /
        (ratX (residueAlgCl L)) ^ halfDegCeil (compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩) =
        ((ratX (residueAlgCl L))⁻¹) ^ m *
          Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f (vertexCluster f (Sum.inl s))) := by
      dsimp only [infUnitPoly, vertexCluster]
      rw [hs', haev, div_eq_mul_inv, ← inv_pow]
      have hpow_eq : ((ratX (residueAlgCl L))⁻¹) ^ (∑ w ∈ properChildren f R0, w.card / 2) *
          ((ratX (residueAlgCl L))⁻¹) ^ halfDegCeil (compPoly ϖ hϖ f R0) =
          ((ratX (residueAlgCl L))⁻¹) ^ m := by
        rw [← pow_add, add_comm, hdeg_sum, ← hm_eq]
      rw [mul_right_comm, hpow_eq]
    exact (QuadExt.ext (hfst.trans (mul_zero _).symm) hsnd).trans
      (compFuncField_inl_mul_mk ϖ hϖ f s (((ratX (residueAlgCl L))⁻¹) ^ m) 0 _ _ rfl).symm
  | inr sb =>
    rcases sb with ⟨s, b⟩
    have hs' : (⟨s.1, s.2.1, s.2.2.1⟩ : ProperCluster L f) = R0 := hs_eq
    have hhalf0 : halfDegCeil (compPoly ϖ hϖ f R0) = 0 := by
      rw [← hs', compPoly_eq_one_of_isUberEven ϖ hϖ f s]; simp [halfDegCeil]
    rw [hhalf0, zero_add] at hdeg_sum
    have heq : Polynomial.aeval ((ratX (residueAlgCl L))⁻¹) (infUnitPoly ϖ hϖ f hR2) =
        ((ratX (residueAlgCl L))⁻¹) ^ m *
          Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f (vertexCluster f (Sum.inr (s, b)))) := by
      dsimp only [infUnitPoly, vertexCluster]; rw [hs', haev, hdeg_sum, ← hm_eq]
    cases b
    · exact (congrArg₂ (· + ·) (map_zero (Polynomial.aeval ((ratX (residueAlgCl L))⁻¹))) heq).trans (zero_add _)
    · exact ((congrArg₂ (· - ·) (map_zero (Polynomial.aeval ((ratX (residueAlgCl L))⁻¹))) heq).trans
        (zero_sub _)).trans (mul_neg _ _).symm

lemma compChartToX₀_generic_eq_inf (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (hR : (vertexCluster f v).1 = polyRootSetIn L f) :
    Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v (some none)).toRingHom) ≫
        compChartToX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none) =
      Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v none).toRingHom) ≫
        compChartToX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none := by
  let R0 := rootProper f hR2
  have hs_eq : vertexCluster f v = R0 := Subtype.ext hR
  have hi_eq : compChartToChartIdx f hR2 v (some none) = Sum.inl ⟨()⟩ := by
    dsimp only [compChartToChartIdx]; rw [dite_eq_left hR]
  have hAiP : chartRing ϖ hϖ f hR2 (compChartToChartIdx f hR2 v (some none)) ≤ ringPunct ϖ hϖ f (vertexCluster f v) := by
    rw [hi_eq, hs_eq]; exact ringInf_le_ringPunct ϖ hϖ f hR2
  have hz_mem : zInfCoord ϖ hϖ f hR2 ∈ chartRing ϖ hϖ f hR2 (compChartToChartIdx f hR2 v (some none)) := by
    rw [hi_eq]; exact Algebra.subset_adjoin (Set.mem_insert _ _)
  let h_i : chartRing ϖ hϖ f hR2 (compChartToChartIdx f hR2 v (some none)) := ⟨zInfCoord ϖ hϖ f hR2, hz_mem⟩
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hxR0_ne : xCoord ϖ hϖ f R0 ≠ 0 :=
    div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  have hhi_ne : h_i.1 ≠ 0 := inv_ne_zero hxR0_ne
  have hloc_i := isLoc_ringPunct_of_inf_eq ϖ hϖ f hR2 hi_eq hs_eq hAiP h_i rfl
  refine generic_eq_of_punct_loc ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
    hAiP h_i hhi_ne hloc_i ?_
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (compChartToChartIdx f hR2 v (some none)) ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  let φ_inf := (compChartToFuncField ϖ hϖ f hR2 v (some none)).comp
    (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none))
  let q_i := chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
    (compChartToChartIdx f hR2 v (some none)) h_i
  let zInf : coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2 :=
    ⟨⟨zInfCoord ϖ hϖ f hR2, 0⟩, ⟨Algebra.subset_adjoin (Set.mem_insert _ _), by simp⟩⟩
  have hto_z : compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some none)
      (q_i ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨algebraMap (residueAlgCl L)[X] _ Polynomial.X, algebraMap (residueAlgCl L)[X] _ 0⟩ :=
    compChartToQuad_inf_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v hR q_i zInf rfl
      Polynomial.X 0
      ((coverChartInfEquiv_tmul_one (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2 zInf).trans
        ((quadExt_mk_mul_zero (chartBaseInfEquiv_zInf ϖ hϖ f hR2)
          (tmul_one_map_zero_algEquiv (chartBaseInfEquiv ϖ hϖ f hR2)
            (show (⟨zInf.1.snd / ((zInfCoord ϖ hϖ f hR2) ^ (f.natDegree / 2) / ratC (S.β (rootProper f hR2))),
              zInf.2.2⟩ : ringInf ϖ hϖ f hR2) = 0 from Subtype.ext (zero_div _)))).trans
          (QuadExt.ext rfl ((algebraMap (residueAlgCl L)[X] _).map_zero).symm)))
  have hψ_qi : φ_inf (q_i ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v) ((ratX (residueAlgCl L))⁻¹) := by
    refine compChartToFuncField_ringHom_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
      v (some none) q_i hto_z ((eval_toFunc_of_quad_inf ϖ hϖ f hR2 v Polynomial.X 0).trans ?_)
    cases v with
    | inl _ =>
      exact QuadExt.ext (Polynomial.aeval_X _)
        ((congrArg (· / _) (map_zero (Polynomial.aeval ((ratX (residueAlgCl L))⁻¹)))).trans (zero_div _))
    | inr sb =>
      rcases sb with ⟨_, b⟩
      cases b
      · exact (congrArg₂ (· + ·) (Polynomial.aeval_X ((ratX (residueAlgCl L))⁻¹))
          (map_zero (Polynomial.aeval ((ratX (residueAlgCl L))⁻¹)))).trans (add_zero _)
      · exact (congrArg₂ (· - ·) (Polynomial.aeval_X ((ratX (residueAlgCl L))⁻¹))
          (map_zero (Polynomial.aeval ((ratX (residueAlgCl L))⁻¹)))).trans (sub_zero _)
  let m := f.natDegree / 2
  have hyInf_mem : (⟨0, (zInfCoord ϖ hϖ f hR2) ^ m / ratC (S.β R0)⟩ : CoverAmbientField L c f) ∈
      coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2 :=
    ⟨zero_mem _, by rw [div_self (div_ne_zero (pow_ne_zero m hhi_ne) ((map_ne_zero _).mpr (S.β_ne R0)))]; exact one_mem _⟩
  let yInf_cov : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v (some none)) :=
    ⟨⟨0, (zInfCoord ϖ hϖ f hR2) ^ m / ratC (S.β R0)⟩, by rw [hi_eq]; exact hyInf_mem⟩
  refine ⟨?_, ⟨1, 1, ?_, ?_⟩, ⟨m, yInf_cov, ?_, ?_⟩⟩
  · exact fun h0 => (map_ne_zero (algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v))).mpr
      (inv_ne_zero (ratX_ne_zero _)) (hψ_qi.symm.trans h0)
  · exact (quadExt_mk_zero_pow_one_mul_inv hxR0_ne).trans
      (congrArg (fun u => (q_i : CoverAmbientField L c f) ^ 1 * ⟨xCoord ϖ hϖ f u, 0⟩) hs_eq.symm)
  · exact eval_one_eq_pow_one_mul_inv φ_inf (ratX_ne_zero _) hψ_qi
      (compChartToFuncField_sm_x (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v)
  · exact (quadExt_mk_zero_pow_mul_snd (zInfCoord ϖ hϖ f hR2) (ratC (S.β R0)) m).trans
      (congrArg (fun u => (q_i : CoverAmbientField L c f) ^ m * ⟨0, (ratC (S.β u))⁻¹⟩) hs_eq.symm)
  · exact eval_eq_pow_mul_of_eq hψ_qi
      (compChartToFuncField_inf_y_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits
        hR2 v hR hhi_ne yInf_cov rfl)

private lemma compChartToFuncField_anParent_y_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (t : ProperChildOf f (vertexCluster f v))
    (rγ : normRingOfIntegers L) (hrγ_bar : resBar L rγ = 1)
    (hψ_u : let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      let h_i : chartRing ϖ hϖ f hR2 (compChartToChartIdx f hR2 v (some (some t))) :=
        ⟨uCoord ϖ hϖ f t.1, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
      let q_i := chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (compChartToChartIdx f hR2 v (some (some t))) h_i
      compChartToFuncField ϖ hϖ f hR2 v (some (some t))
        (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some (some t))
          (q_i ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))) =
      algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v)
        (ratX (residueAlgCl L) - ratC (childCenterBar ϖ hϖ f (vertexCluster f v) t.1.1.1))) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let A_t := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v (some (some t)))
    let h_i : chartRing ϖ hϖ f hR2 (compChartToChartIdx f hR2 v (some (some t))) :=
      ⟨uCoord ϖ hϖ f t.1, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    let q_i : A_t := chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v (some (some t))) h_i
    let y_an : A_t := ⟨⟨0, (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t.1).choose *
      (uCoord ϖ hϖ f t.1) ^ (t.1.1.1.card / 2))⁻¹⟩,
      y_an_mem_coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t.1⟩
    compChartToFuncField ϖ hϖ f hR2 v (some (some t))
      (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some (some t))
        ((algebraMap (normRingOfIntegers L) A_t rγ * q_i ^ (t.1.1.1.card / 2) * y_an) ⊗ₜ[normRingOfIntegers L]
          (1 : residueAlgCl L))) =
    compChartToFuncField ϖ hϖ f hR2 v none
      (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none
        ((⟨⟨0, (ratC (S.β (vertexCluster f v)))⁻¹⟩, ⟨zero_mem _, by
          rw [div_self (inv_ne_zero ((map_ne_zero _).mpr (S.β_ne (vertexCluster f v))))]; exact one_mem _⟩⟩ :
          coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v)) ⊗ₜ[normRingOfIntegers L]
          (1 : residueAlgCl L))) := by
  intro _ A_t h_i q_i y_an
  let s := vertexCluster f v
  let α := childCenterBar ϖ hϖ f s t.1.1.1
  let k := t.1.1.1.card / 2
  have hpar : parentProper f t.1 = s := parentProper_of_mem_properChildren f t
  have hψ_y := compChartToFuncField_ringHom_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    v (some (some t)) y_an
    (compChartToQuad_anParent_y (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v t)
    (eval_toFunc_of_quad_a1 ϖ hϖ f hR2 v (some (some t)) (Or.inr ⟨t, rfl⟩) 0 (anParentUnitPoly ϖ hϖ f t.1))
  have hL : compChartToFuncField ϖ hϖ f hR2 v (some (some t))
        (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some (some t))
          ((algebraMap (normRingOfIntegers L) A_t rγ * q_i ^ k * y_an) ⊗ₜ[normRingOfIntegers L]
            (1 : residueAlgCl L))) =
      (algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v) (ratX (residueAlgCl L) - ratC α)) ^ k *
      compChartToFuncField ϖ hϖ f hR2 v (some (some t))
        (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some (some t))
          (y_an ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))) := by
    let _ : Algebra (residueAlgCl L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
          (compChartToChartIdx f hR2 v (some (some t))) ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    let φ_t := (compChartToFuncField ϖ hϖ f hR2 v (some (some t))).comp
      (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some (some t)))
    exact eval_algMap_mul_pow_mul φ_t rγ q_i y_an k hrγ_bar hψ_u
  have hsm_fac : smUnitPoly ϖ hϖ f s = (Polynomial.X - Polynomial.C α) ^ k * anParentUnitPoly ϖ hϖ f t.1 := by
    dsimp only [smUnitPoly, anParentUnitPoly, α, k]; rw [hpar]
    exact (Finset.mul_prod_erase (properChildren f s)
      (fun w => (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f s w)) ^ (w.card / 2)) t.2).symm
  have hsm_eval : Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f s) =
      (ratX (residueAlgCl L) - ratC α) ^ k *
        Polynomial.aeval (ratX (residueAlgCl L)) (anParentUnitPoly ϖ hϖ f t.1) := by
    rw [hsm_fac, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
  refine (hL.trans (congrArg (_ * ·) hψ_y)).trans ((?_ : _ = _).trans
    (compChartToFuncField_sm_y (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v).symm)
  refine (congrArg (· * _)
    ((algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v)).map_pow (ratX (residueAlgCl L) - ratC α) k).symm).trans ?_
  clear hL hψ_y y_an q_i h_i A_t hψ_u hrγ_bar rγ hsm_fac hpar S hp hc heven_d hf_mon hf_sep hf_even hf_splits
  cases v with
  | inl s' =>
    exact (compFuncField_inl_mul_mk ϖ hϖ f s' ((ratX (residueAlgCl L) - ratC α) ^ k) _ _ _ rfl).trans
      (QuadExt.ext
        ((congrArg (_ * ·) (map_zero (Polynomial.aeval (ratX (residueAlgCl L))))).trans (mul_zero _))
        hsm_eval.symm)
  | inr sb =>
    rcases sb with ⟨_, b⟩
    cases b
    · exact (congrArg ((ratX (residueAlgCl L) - ratC α) ^ k * ·)
        ((congrArg (· + _) (map_zero (Polynomial.aeval (ratX (residueAlgCl L))))).trans (zero_add _))).trans hsm_eval.symm
    · exact ((congrArg ((ratX (residueAlgCl L) - ratC α) ^ k * ·)
        ((congrArg (· - _) (map_zero (Polynomial.aeval (ratX (residueAlgCl L))))).trans (zero_sub _))).trans
        (mul_neg _ _)).trans (congrArg Neg.neg hsm_eval.symm)

lemma compChartToX₀_generic_eq_anParent (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (t : ProperChildOf f (vertexCluster f v)) :
    Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v (some (some t))).toRingHom) ≫
        compChartToX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some (some t)) =
      Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v none).toRingHom) ≫
        compChartToX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none := by
  let s := vertexCluster f v
  have hpar : parentProper f t.1 = s := parentProper_of_mem_properChildren f t
  have hAiP : chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t.1)) ≤ ringPunct ϖ hϖ f s := by
    rw [← hpar]; exact ringAn_le_ringPunct_parent ϖ hϖ f t.1
  let h_i : chartRing ϖ hϖ f hR2 (compChartToChartIdx f hR2 v (some (some t))) :=
    ⟨uCoord ϖ hϖ f t.1, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hhi_ne : h_i.1 ≠ 0 :=
    div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  have hloc_i := isLoc_ringPunct_of_parentProper_eq ϖ hϖ f hR2 hpar hAiP
  refine generic_eq_of_punct_loc ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some (some t))
    hAiP h_i hhi_ne hloc_i ?_
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (compChartToChartIdx f hR2 v (some (some t))) ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  let A_t := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
    (compChartToChartIdx f hR2 v (some (some t)))
  let φ_t := (compChartToFuncField ϖ hϖ f hR2 v (some (some t))).comp
    (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v (some (some t)))
  let α := childCenterBar ϖ hϖ f s t.1.1.1
  let q_i : A_t := chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
    (compChartToChartIdx f hR2 v (some (some t))) h_i
  have hψ_u : φ_t (q_i ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v) (ratX (residueAlgCl L) - ratC α) := by
    refine compChartToFuncField_ringHom_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
      v (some (some t)) q_i
      (compChartToQuad_anParent_u (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v t)
      ((eval_toFunc_of_quad_a1 ϖ hϖ f hR2 v (some (some t)) (Or.inr ⟨t, rfl⟩)
        (Polynomial.X - Polynomial.C α) 0).trans ?_)
    cases v with
    | inl _ =>
      exact QuadExt.ext (by rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; rfl) (map_zero _)
    | inr sb =>
      rcases sb with ⟨_, b⟩
      have hsub : Polynomial.aeval (ratX (residueAlgCl L)) (Polynomial.X - Polynomial.C α) =
          ratX (residueAlgCl L) - ratC α := by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
      cases b
      · exact (congrArg₂ (· + ·) hsub (map_zero (Polynomial.aeval (ratX (residueAlgCl L))))).trans (add_zero _)
      · exact (congrArg₂ (· - ·) hsub (map_zero (Polynomial.aeval (ratX (residueAlgCl L))))).trans (sub_zero _)
  have hch_t : IsChildCluster (polyRootSetIn L f) s.1 t.1.1.1 := by
    rw [← hpar]; exact isChildCluster_clusterParent t.1.1.2.1 t.1.2
  have hrt_s : finsetCenter t.1.1.1 ∈ s.1 :=
    (Finset.ssubset_iff_subset_ne.mp hch_t.2.2.1).1 (finsetCenter_mem t.1.1.2.1.2.1)
  let rOff : normRingOfIntegers L :=
    ⟨rootOffset ϖ hϖ f s (finsetCenter t.1.1.1), mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s hrt_s)⟩
  have hrOff_bar : resBar L rOff = α := (childCenterBar_eq_rootOffsetBar ϖ hϖ f s hch_t (finsetCenter_mem t.1.1.2.1.2.1)).symm
  let γ := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t.1).choose
  have hγ_ne := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t.1).choose_spec.1
  have hγ_lt : ‖γ / S.β s - 1‖ < 1 := by rw [← hpar]; exact (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t.1).choose_spec.2.2
  let rγ : normRingOfIntegers L :=
    ⟨γ / S.β s, mem_normRingOfIntegers_iff.mpr (norm_eq_one_of_norm_sub_lt_one norm_one hγ_lt).le⟩
  have hrγ_bar : resBar L rγ = 1 := by rw [← (resBar L).map_one, resBar_eq_iff]; exact hγ_lt
  let k := t.1.1.1.card / 2
  let g_t : RatFunc L := (ratC γ * (uCoord ϖ hϖ f t.1) ^ k)⁻¹
  let y_an : A_t := ⟨⟨0, g_t⟩, y_an_mem_coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t.1⟩
  let y_target : A_t := algebraMap (normRingOfIntegers L) A_t rγ * q_i ^ k * y_an
  refine ⟨?_, ⟨0, q_i + algebraMap (normRingOfIntegers L) A_t rOff, ?_, ?_⟩, ⟨0, y_target, ?_, ?_⟩⟩
  · exact fun h0 => (map_ne_zero (algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v))).mpr
      (ratX_sub_ratC_ne_zero_field α) (hψ_u.symm.trans h0)
  · exact quadExt_subalg_add_algMap
      (u := uCoord ϖ hϖ f t.1) (c := ratC (rootOffset ϖ hϖ f s (finsetCenter t.1.1.1))) (x := xCoord ϖ hϖ f s)
      q_i rOff rfl
      ((IsScalarTower.algebraMap_apply (normRingOfIntegers L) (RatFunc L) (CoverAmbientField L c f) rOff).trans
        (QuadExt.ext rfl rfl))
      (by
        have h2 : uCoord ϖ hϖ f t.1 = xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s (finsetCenter t.1.1.1)) := by
          rw [xCoord_sub_rootOffset]; dsimp only [uCoord]; rw [hpar]
        rw [h2, sub_add_cancel])
  · exact eval_add_algMap_eq_pow_zero_mul φ_t rOff hψ_u
      ((congrArg (algebraMap (residueAlgCl L) (CompFuncField ϖ hϖ f v)) hrOff_bar).trans
        (algebraMap_ratFunc_compFuncField_ratC ϖ hϖ f v α).symm)
      (compChartToFuncField_sm_x (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v)
  · exact quadExt_subalg_cancel_y rγ q_i y_an k ((map_ne_zero ratC).mpr hγ_ne) hhi_ne
      ((IsScalarTower.algebraMap_apply (normRingOfIntegers L) (RatFunc L) (CoverAmbientField L c f) rγ).trans
        (QuadExt.ext (map_div₀ ratC γ (S.β s)) rfl))
      rfl rfl
  · exact eval_eq_pow_zero_mul_of_eq
      (compChartToFuncField_anParent_y_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits
        hR2 v t rγ hrγ_bar hψ_u)

end SpecialFibreNormGeneric

end SimplyBranched.Conductors.DDMM
