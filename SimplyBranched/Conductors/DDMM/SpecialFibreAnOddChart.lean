/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreAnOddHelpers

/-!
# Odd Annulus Cover Isomorphism (`coverRingAn S t ⊗[𝒪_L] k̄`)

Establishes `evAnOddParent`, `evAnOddChild`, `coverChartAnOddFwd`, and `coverChartAnOddEquiv`:
`coverRingAn S t ⊗[𝒪_L] k̄ ≃ₐ[k̄] AlgFiberProd (evAnOddParent t) (evAnOddChild t)` (1 node!),
together with its evaluations on base elements (`coverChartAnOddEquiv_base`) and the two odd
cover generators (`coverChartAnOddEquiv_y`, `coverChartAnOddEquiv_z`).

All generic `QuadExt` / fiber-product algebra lives in `SpecialFibreAnOddHelpers.lean` and is
publicly re-exported via `public import`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory
open scoped Polynomial TensorProduct IntermediateField

universe u

section SpecialFibreAnOddChart

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])

/-! ## Section 1: Odd Annulus Evaluations & Base Projections -/

omit [FiniteDimensional K L] in
lemma anOddParent_eval_compPoly_eq_zero
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
    evalLocAt (childCenterBar ϖ hϖ f (parentProper f t) t.1.1) (coverAnEven_hU ϖ hϖ f t)
      (algebraMap (residueAlgCl L)[X] AU (compPoly ϖ hϖ f (parentProper f t))) = 0 := by
  intro AU
  rw [evalLocAt_algebraMap]
  have hfac := congrArg (Polynomial.eval (childCenterBar ϖ hϖ f (parentProper f t) t.1.1))
    (anOddParent_factorization ϖ hϖ f t hodd)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul, Polynomial.eval_pow] at hfac
  exact (mul_eq_zero.mp hfac.symm).resolve_right
    (pow_ne_zero 2 (anParentUnitPoly_eval_center_ne_zero ϖ hϖ f t))

omit [FiniteDimensional K L] in
lemma anOddChild_eval_infPoly_eq_zero
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
    evalLocAt 0 (coverAnEven_hV ϖ hϖ f t)
      (algebraMap (residueAlgCl L)[X] AV (hyperellipticInfPoly (compPoly ϖ hϖ f t.1))) = 0 := by
  intro AV
  rw [evalLocAt_algebraMap]
  have hfac := congrArg (Polynomial.eval 0) (anOddChild_factorization ϖ hϖ f t hodd)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, zero_mul, Polynomial.eval_C,
    Polynomial.eval_pow, anChildUnitPoly_eval_zero, one_pow, mul_one] at hfac
  exact (mul_eq_zero.mp hfac.symm).resolve_left (anNodeConstBar_ne_zero ϖ hϖ f t)

/-- Parent-side 1-node evaluation `QuadExt AU (compPoly s) →ₐ[k̄] k̄` for odd `|t|` (`⟨x, y⟩ ↦ x(α)`). -/
def evAnOddParent (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    let s := parentProper f t
    let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
    let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L) (QuadExt AU (algebraMap (residueAlgCl L)[X] AU (compPoly ϖ hϖ f s))) :=
      ((algebraMap AU _).comp (algebraMap (residueAlgCl L) AU)).toAlgebra
    QuadExt AU (algebraMap (residueAlgCl L)[X] AU (compPoly ϖ hϖ f s)) →ₐ[residueAlgCl L] residueAlgCl L :=
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  quadExtEvalZero (evalLocAt (childCenterBar ϖ hϖ f (parentProper f t) t.1.1) (coverAnEven_hU ϖ hϖ f t))
    (anOddParent_eval_compPoly_eq_zero ϖ hϖ f t hodd)

/-- Child-side 1-node evaluation `QuadExt AV (hyperellipticInfPoly (compPoly t)) →ₐ[k̄] k̄` for odd `|t|`. -/
def evAnOddChild (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
    let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L) (QuadExt AV (algebraMap (residueAlgCl L)[X] AV
        (hyperellipticInfPoly (compPoly ϖ hϖ f t.1)))) :=
      ((algebraMap AV _).comp (algebraMap (residueAlgCl L) AV)).toAlgebra
    QuadExt AV (algebraMap (residueAlgCl L)[X] AV (hyperellipticInfPoly (compPoly ϖ hϖ f t.1))) →ₐ[residueAlgCl L]
      residueAlgCl L :=
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  quadExtEvalZero (evalLocAt 0 (coverAnEven_hV ϖ hϖ f t))
    (anOddChild_eval_infPoly_eq_zero ϖ hϖ f t hodd)

omit [FiniteDimensional K L] in
lemma evAnOddParent_surjective (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    Function.Surjective (evAnOddParent ϖ hϖ f t hodd) := by
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  dsimp only [evAnOddParent]
  exact quadExtEvalZero_surjective _ _

omit [FiniteDimensional K L] in
lemma evAnOddChild_surjective (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    Function.Surjective (evAnOddChild ϖ hϖ f t hodd) := by
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  dsimp only [evAnOddChild]
  exact quadExtEvalZero_surjective _ _

def anBaseFU (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    ringAn ϖ hϖ f t →+* Localization.Away (denomAnUxBar ϖ hϖ f t) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  fiberProdBaseFst (chartBaseAnEquiv ϖ hϖ f t)

def anBaseFV (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    ringAn ϖ hϖ f t →+* Localization.Away (denomAnVBar ϖ hϖ f t) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  fiberProdBaseSnd (chartBaseAnEquiv ϖ hϖ f t)

omit [FiniteDimensional K L] in
lemma anBaseF_int (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (r : normRingOfIntegers L) :
    let _ : Algebra (residueAlgCl L) (Localization.Away (denomAnUxBar ϖ hϖ f t)) :=
      ((algebraMap (residueAlgCl L)[X] _).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L) (Localization.Away (denomAnVBar ϖ hϖ f t)) :=
      ((algebraMap (residueAlgCl L)[X] _).comp Polynomial.C).toAlgebra
    anBaseFU ϖ hϖ f t (algebraMap (normRingOfIntegers L) _ r) = algebraMap (residueAlgCl L) _ (resBar L r) ∧
    anBaseFV ϖ hϖ f t (algebraMap (normRingOfIntegers L) _ r) = algebraMap (residueAlgCl L) _ (resBar L r) := by
  intro _ _
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  exact fiberProdBase_algebraMap (chartBaseAnEquiv ϖ hϖ f t) r

omit [FiniteDimensional K L] in
lemma anBaseFU_u (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    anBaseFU ϖ hϖ f t ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ =
      algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t))
        (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f (parentProper f t) t.1.1)) :=
  congrArg Prod.fst (chartBaseAnEquiv_u ϖ hϖ f t)

omit [FiniteDimensional K L] in
lemma anBaseFV_u (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    anBaseFV ϖ hϖ f t ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = 0 :=
  congrArg Prod.snd (chartBaseAnEquiv_u ϖ hϖ f t)

omit [FiniteDimensional K L] in
lemma anBaseFU_v (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    anBaseFU ϖ hϖ f t ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ = 0 :=
  congrArg Prod.fst (chartBaseAnEquiv_v ϖ hϖ f t)

omit [FiniteDimensional K L] in
lemma anBaseFV_v (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    anBaseFV ϖ hϖ f t ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ =
      algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnVBar ϖ hϖ f t)) Polynomial.X :=
  congrArg Prod.snd (chartBaseAnEquiv_v ϖ hϖ f t)

omit [FiniteDimensional K L] in
lemma anBaseFU_denomAn (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    anBaseFU ϖ hϖ f t ⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩ =
      algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t)) (denomAnUxBar ϖ hϖ f t) :=
  congrArg Prod.fst (chartBaseAnEquiv_denomAn ϖ hϖ f t)

omit [FiniteDimensional K L] in
lemma anBaseFV_denomAn (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    anBaseFV ϖ hϖ f t ⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩ =
      algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnVBar ϖ hϖ f t)) (denomAnVBar ϖ hϖ f t) :=
  congrArg Prod.snd (chartBaseAnEquiv_denomAn ϖ hϖ f t)

/-! ## Section 2: Odd Annulus Depth Identities & `OddAnData` Construction -/

abbrev anOddHt (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) : ℕ :=
  ((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)) / 2).toNat

abbrev anOddW (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) : RatFunc L :=
  ratC ((ϖ : L) ^ anOddHt ϖ hϖ f t) / uCoord ϖ hϖ f t

omit [FiniteDimensional K L] in
lemma anOddHt_two_mul (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t) = 2 * (anOddHt ϖ hϖ f t : ℤ) := by
  have hlt : clusterDepth ϖ hϖ f (parentProper f t) < clusterDepth ϖ hϖ f t.1 :=
    clusterDepth_lt_of_ssubset ϖ hϖ f (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1
  obtain ⟨a, ha⟩ := heven_d t.1
  obtain ⟨b, hb⟩ := heven_d (parentProper f t)
  dsimp only [anOddHt]; omega

omit [FiniteDimensional K L] in
lemma anOddHt_pos (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    1 ≤ anOddHt ϖ hϖ f t := by
  have hlt : clusterDepth ϖ hϖ f (parentProper f t) < clusterDepth ϖ hϖ f t.1 :=
    clusterDepth_lt_of_ssubset ϖ hϖ f (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1
  have h2 := anOddHt_two_mul ϖ hϖ f heven_d t
  omega

omit [FiniteDimensional K L] in
lemma anOdd_uCoord_ne_zero (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    uCoord ϖ hϖ f t ≠ 0 :=
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))

omit [FiniteDimensional K L] in
lemma anOdd_u_mul_v (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    uCoord ϖ hϖ f t * vCoord ϖ hϖ f t = ratC ((ϖ : L) ^ (2 * anOddHt ϖ hϖ f t)) := by
  have h1 := uCoord_mul_vCoord ϖ hϖ f t
  rw [anOddHt_two_mul ϖ hϖ f heven_d t,
    show (2 : ℤ) * (anOddHt ϖ hϖ f t : ℤ) = ((2 * anOddHt ϖ hϖ f t : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast] at h1
  exact h1

omit [FiniteDimensional K L] in
lemma anOdd_u_mul_w (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    uCoord ϖ hϖ f t * anOddW ϖ hϖ f t = ratC ((ϖ : L) ^ anOddHt ϖ hϖ f t) :=
  mul_div_cancel₀ _ (anOdd_uCoord_ne_zero ϖ hϖ f t)

omit [FiniteDimensional K L] in
lemma anOdd_u_mul_w_sq (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    uCoord ϖ hϖ f t * (anOddW ϖ hϖ f t) ^ 2 = vCoord ϖ hϖ f t := by
  have hu_ne := anOdd_uCoord_ne_zero ϖ hϖ f t
  have huv := anOdd_u_mul_v ϖ hϖ f heven_d t
  have h1 : ratC ((ϖ : L) ^ (2 * anOddHt ϖ hϖ f t)) = (ratC ((ϖ : L) ^ anOddHt ϖ hϖ f t)) ^ 2 := by
    rw [← map_pow, ← pow_mul, mul_comm]
  dsimp only [anOddW]
  rw [div_pow, ← h1, ← huv]
  field_simp [hu_ne]

omit [FiniteDimensional K L] in
lemma anOdd_ϖh_mul_w (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    ratC ((ϖ : L) ^ anOddHt ϖ hϖ f t) * anOddW ϖ hϖ f t = vCoord ϖ hϖ f t := by
  have hu_ne := anOdd_uCoord_ne_zero ϖ hϖ f t
  have huv := anOdd_u_mul_v ϖ hϖ f heven_d t
  dsimp only [anOddW]
  rw [mul_div_assoc', ← map_mul, ← pow_add, ← two_mul, ← huv, mul_div_cancel_left₀ _ hu_ne]

omit [FiniteDimensional K L] in
lemma anOdd_resBar_ϖh (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    resBar L (ϖ ^ anOddHt ϖ hϖ f t) = 0 := by
  have hϖ0 : resBar L ϖ = 0 := (resBar_eq_zero_iff ϖ).mpr
    (mem_maximalIdeal_normRingOfIntegers_iff.mp (hϖ.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton _)))
  have hpos := anOddHt_pos ϖ hϖ f heven_d t
  rw [map_pow, hϖ0, zero_pow (by omega)]

lemma anOdd_g_sq_fRat (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    (coverAnEvenScale (p := p) ϖ hϖ c f hp S t) ^ 2 *
      fRat (algebraMap K L c) (f.map (algebraMap K L)) =
    uCoord ϖ hϖ f t * denomAn ϖ hϖ f t := by
  have hγ_ne := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.1
  have hu_ne := anOdd_uCoord_ne_zero ϖ hϖ f t
  rw [fRat_eq_annulus (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t]
  dsimp only [coverAnEvenScale]
  set k := t.1.1.card / 2
  have hk : t.1.1.card = 2 * k + 1 := by obtain ⟨m, hm⟩ := hodd; omega
  have hupow : uCoord ϖ hϖ f t ^ t.1.1.card = uCoord ϖ hϖ f t ^ (2 * k) * uCoord ϖ hϖ f t := by
    rw [hk, pow_succ]
  have hγ2_ne : ratC ((exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose ^ 2) ≠ 0 :=
    (map_ne_zero _).mpr (pow_ne_zero 2 hγ_ne)
  rw [hupow, inv_pow, mul_pow, ← map_pow, ← pow_mul, mul_comm k 2]
  field_simp [hγ2_ne, pow_ne_zero (2 * k) hu_ne]

omit [FiniteDimensional K L] in
lemma anOdd_fU_fV_unique
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (p₁ q₁ p₂ q₂ : ringAn ϖ hϖ f t)
    (heq : (p₁ : RatFunc L) * 1 + (q₁ : RatFunc L) *
        (ratC ((ϖ : L) ^ ((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)) / 2).toNat) /
          uCoord ϖ hϖ f t) =
      (p₂ : RatFunc L) * 1 + (q₂ : RatFunc L) *
        (ratC ((ϖ : L) ^ ((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)) / 2).toNat) /
          uCoord ϖ hϖ f t)) :
    anBaseFU ϖ hϖ f t p₁ = anBaseFU ϖ hϖ f t p₂ ∧ anBaseFV ϖ hϖ f t q₁ = anBaseFV ϖ hϖ f t q₂ := by
  let s := parentProper f t
  let α := childCenterBar ϖ hϖ f s t.1.1
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  have hsubU : Submonoid.powers (denomAnUxBar ϖ hϖ f t) ≤ nonZeroDivisors (residueAlgCl L)[X] := by
    rintro _ ⟨m, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m (denomAnUxBar_ne_zero ϖ hϖ f t))
  have hsubV : Submonoid.powers (denomAnVBar ϖ hϖ f t) ≤ nonZeroDivisors (residueAlgCl L)[X] := by
    rintro _ ⟨m, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m (denomAnVBar_ne_zero ϖ hϖ f t))
  have _ : IsDomain AU := IsLocalization.isDomain_of_le_nonZeroDivisors _ hsubU
  have _ : IsDomain AV := IsLocalization.isDomain_of_le_nonZeroDivisors _ hsubV
  have hϖ0 := anOdd_resBar_ϖh ϖ hϖ f heven_d t
  have hfU_ϖ : anBaseFU ϖ hϖ f t (algebraMap (normRingOfIntegers L) (ringAn ϖ hϖ f t) (ϖ ^ anOddHt ϖ hϖ f t)) = 0 := by
    rw [(anBaseF_int ϖ hϖ f t (ϖ ^ anOddHt ϖ hϖ f t)).1, hϖ0, map_zero]
  have hfV_ϖ : anBaseFV ϖ hϖ f t (algebraMap (normRingOfIntegers L) (ringAn ϖ hϖ f t) (ϖ ^ anOddHt ϖ hϖ f t)) = 0 := by
    rw [(anBaseF_int ϖ hϖ f t (ϖ ^ anOddHt ϖ hϖ f t)).2, hϖ0, map_zero]
  have huw := anOdd_u_mul_w ϖ hϖ f t
  have hvw := anOdd_ϖh_mul_w ϖ hϖ f heven_d t
  constructor
  · have hA : (p₁ - p₂) * ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ +
        (q₁ - q₂) * algebraMap (normRingOfIntegers L) (ringAn ϖ hϖ f t) (ϖ ^ anOddHt ϖ hϖ f t) = 0 := by
      apply Subtype.ext
      change (p₁.1 - p₂.1) * uCoord ϖ hϖ f t + (q₁.1 - q₂.1) * ratC ((ϖ : L) ^ anOddHt ϖ hϖ f t) = 0
      rw [← huw]; linear_combination (congrArg (· * uCoord ϖ hϖ f t) heq)
    have hne : anBaseFU ϖ hϖ f t ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ ≠ 0 := by
      rw [anBaseFU_u ϖ hϖ f t]
      exact fun hz => Polynomial.X_sub_C_ne_zero α (IsLocalization.injective AU hsubU (hz.trans (map_zero _).symm))
    exact ringHom_eq_of_mul_add_zero (anBaseFU ϖ hϖ f t) hA hfU_ϖ hne
  · have hA : (q₁ - q₂) * ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ +
        (p₁ - p₂) * algebraMap (normRingOfIntegers L) (ringAn ϖ hϖ f t) (ϖ ^ anOddHt ϖ hϖ f t) = 0 := by
      apply Subtype.ext
      change (q₁.1 - q₂.1) * vCoord ϖ hϖ f t + (p₁.1 - p₂.1) * ratC ((ϖ : L) ^ anOddHt ϖ hϖ f t) = 0
      rw [← hvw]; linear_combination (congrArg (· * ratC ((ϖ : L) ^ anOddHt ϖ hϖ f t)) heq)
    have hne : anBaseFV ϖ hϖ f t
        ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ ≠ 0 := by
      rw [anBaseFV_v ϖ hϖ f t]
      exact fun hz => Polynomial.X_ne_zero (IsLocalization.injective AV hsubV (hz.trans (map_zero _).symm))
    exact ringHom_eq_of_mul_add_zero (anBaseFV ϖ hϖ f t) hA hfV_ϖ hne

lemma anOdd_uC_val (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
    let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
    (coverAnEven_uC (p := p) ϖ hϖ c f hp hc S heven_d t).1 =
      algebraMap (residueAlgCl L) AV (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t) *
        algebraMap (residueAlgCl L)[X] AV (anChildUnitPoly ϖ hϖ f t) := by
  intro AV _
  dsimp only [coverAnEven_uC, coverAnEven_aUnit]
  exact congrArg (algebraMap (residueAlgCl L) AV (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t) * ·)
    (anChildUnitPoly_isUnit ϖ hϖ f t).unit_spec

omit [FiniteDimensional K L] in
lemma anOdd_hU_sq (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
    anBaseFU ϖ hϖ f t ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ *
      anBaseFU ϖ hϖ f t ⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩ =
      algebraMap (residueAlgCl L)[X] AU (compPoly ϖ hϖ f (parentProper f t)) *
        (anParentUnitPoly_isUnit ϖ hϖ f t).unit.1 ^ 2 := by
  intro AU
  rw [anBaseFU_u ϖ hϖ f t, anBaseFU_denomAn ϖ hϖ f t,
    (anParentUnitPoly_isUnit ϖ hϖ f t).unit_spec,
    ← (algebraMap (residueAlgCl L)[X] AU).map_mul,
    ← (algebraMap (residueAlgCl L)[X] AU).map_pow,
    ← (algebraMap (residueAlgCl L)[X] AU).map_mul]
  exact congrArg (algebraMap (residueAlgCl L)[X] AU) (anOddParent_factorization ϖ hϖ f t hodd)

lemma anOdd_hV_sq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
    anBaseFV ϖ hϖ f t ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ *
      anBaseFV ϖ hϖ f t ⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩ =
      algebraMap (residueAlgCl L)[X] AV (hyperellipticInfPoly (compPoly ϖ hϖ f t.1)) *
        (coverAnEven_uC (p := p) ϖ hϖ c f hp hc S heven_d t).1 ^ 2 := by
  intro AV
  have hpoly : Polynomial.X * denomAnVBar ϖ hϖ f t =
      hyperellipticInfPoly (compPoly ϖ hϖ f t.1) *
        (Polynomial.C (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t) * anChildUnitPoly ϖ hϖ f t) ^ 2 := by
    rw [anOddChild_factorization ϖ hϖ f t hodd, ← anScaleBar_sq (p := p) ϖ hϖ f hp hc S heven_d t,
      Polynomial.C_pow]; ring
  rw [anBaseFV_v ϖ hϖ f t, anBaseFV_denomAn ϖ hϖ f t,
    coverAnEven_uC_val (p := p) ϖ hϖ c f hp hc S heven_d t,
    ← (algebraMap (residueAlgCl L)[X] AV).map_mul,
    ← (algebraMap (residueAlgCl L)[X] AV).map_pow,
    ← (algebraMap (residueAlgCl L)[X] AV).map_mul]
  exact congrArg (algebraMap (residueAlgCl L)[X] AV) hpoly

def anOddInclA (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    ringAn ϖ hϖ f t →ₐ[normRingOfIntegers L]
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t where
  toFun a := ⟨⟨a.1, 0⟩, by
    have hnot : ¬ Even t.1.1.card := Nat.not_even_iff_odd.mpr hodd
    dsimp only [coverRingAn]; rw [dite_eq_right hnot]
    exact ⟨a.2, by rw [zero_div]; exact Submodule.zero_mem _⟩⟩
  map_one' := rfl
  map_mul' a b := Subtype.ext (QuadExt.ext
    (by change a.1 * b.1 = a.1 * b.1 + fRat (algebraMap K L c) (f.map (algebraMap K L)) * 0 * 0; ring)
    (by change (0 : RatFunc L) = a.1 * 0 + 0 * b.1; ring))
  map_zero' := rfl
  map_add' _ _ := Subtype.ext (QuadExt.ext rfl (add_zero 0).symm)
  commutes' _ := rfl

def anOddYB (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t :=
  ⟨⟨0, coverAnEvenScale (p := p) ϖ hϖ c f hp S t⟩, by
    have hnot : ¬ Even t.1.1.card := Nat.not_even_iff_odd.mpr hodd
    have hg_ne := coverAnEvenScale_ne_zero (p := p) ϖ hϖ c f hp S t
    dsimp only [coverRingAn]; rw [dite_eq_right hnot]
    refine ⟨zero_mem _, ?_⟩
    change coverAnEvenScale (p := p) ϖ hϖ c f hp S t / coverAnEvenScale (p := p) ϖ hϖ c f hp S t ∈ _
    rw [div_self hg_ne]
    exact Submodule.subset_span (Set.mem_insert _ _)⟩

def anOddZB (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t :=
  ⟨⟨0, anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t⟩, by
    have hnot : ¬ Even t.1.1.card := Nat.not_even_iff_odd.mpr hodd
    have hg_ne := coverAnEvenScale_ne_zero (p := p) ϖ hϖ c f hp S t
    dsimp only [coverRingAn]; rw [dite_eq_right hnot]
    refine ⟨zero_mem _, ?_⟩
    change (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) /
      coverAnEvenScale (p := p) ϖ hϖ c f hp S t ∈ _
    rw [mul_div_cancel_right₀ _ hg_ne]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

lemma anOdd_yB_sq (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    anOddYB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd *
      anOddYB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd =
    anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd
      (⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ *
        ⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩) := by
  have hsq := anOdd_g_sq_fRat (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hodd
  apply Subtype.ext; apply QuadExt.ext
  · change 0 * 0 + fRat (algebraMap K L c) (f.map (algebraMap K L)) *
      coverAnEvenScale (p := p) ϖ hϖ c f hp S t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t =
      uCoord ϖ hϖ f t * denomAn ϖ hϖ f t
    linear_combination hsq
  · change 0 * coverAnEvenScale (p := p) ϖ hϖ c f hp S t +
      coverAnEvenScale (p := p) ϖ hϖ c f hp S t * 0 = 0
    ring

lemma anOdd_zB_sq (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    anOddZB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd *
      anOddZB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd =
    anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd
      (⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ *
        ⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩) := by
  have hsq := anOdd_g_sq_fRat (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hodd
  have huw2 := anOdd_u_mul_w_sq ϖ hϖ f heven_d t
  apply Subtype.ext; apply QuadExt.ext
  · change 0 * 0 + fRat (algebraMap K L c) (f.map (algebraMap K L)) *
      (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) *
      (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) =
      vCoord ϖ hϖ f t * denomAn ϖ hϖ f t
    linear_combination (anOddW ϖ hϖ f t) ^ 2 * hsq + denomAn ϖ hϖ f t * huw2
  · change 0 * (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) +
      (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) * 0 = 0
    ring

lemma anOdd_yB_mul_zB (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    anOddYB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd *
      anOddZB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd =
    algebraMap (normRingOfIntegers L) _ (ϖ ^ anOddHt ϖ hϖ f t) *
      anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd
        ⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩ := by
  have hsq := anOdd_g_sq_fRat (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hodd
  have huw := anOdd_u_mul_w ϖ hϖ f t
  apply Subtype.ext; apply QuadExt.ext
  · change 0 * 0 + fRat (algebraMap K L c) (f.map (algebraMap K L)) *
      coverAnEvenScale (p := p) ϖ hϖ c f hp S t *
      (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) =
      ratC ((ϖ : L) ^ anOddHt ϖ hϖ f t) * denomAn ϖ hϖ f t +
        fRat (algebraMap K L c) (f.map (algebraMap K L)) * 0 * 0
    linear_combination anOddW ϖ hϖ f t * hsq + denomAn ϖ hϖ f t * huw
  · change 0 * (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) +
      coverAnEvenScale (p := p) ϖ hϖ c f hp S t * 0 =
      ratC ((ϖ : L) ^ anOddHt ϖ hϖ f t) * 0 + 0 * denomAn ϖ hϖ f t
    ring

lemma anOdd_v_mul_yB (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd
        ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ *
      anOddYB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd =
    algebraMap (normRingOfIntegers L) _ (ϖ ^ anOddHt ϖ hϖ f t) *
      anOddZB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd := by
  have hvw := anOdd_ϖh_mul_w ϖ hϖ f heven_d t
  apply Subtype.ext; apply QuadExt.ext
  · change vCoord ϖ hϖ f t * 0 +
      fRat (algebraMap K L c) (f.map (algebraMap K L)) * 0 * coverAnEvenScale (p := p) ϖ hϖ c f hp S t =
      ratC ((ϖ : L) ^ anOddHt ϖ hϖ f t) * 0 +
      fRat (algebraMap K L c) (f.map (algebraMap K L)) * 0 *
        (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t)
    ring
  · change vCoord ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t + 0 * 0 =
      ratC ((ϖ : L) ^ anOddHt ϖ hϖ f t) *
        (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) + 0 * 0
    linear_combination -(coverAnEvenScale (p := p) ϖ hϖ c f hp S t) * hvw

lemma anOdd_u_mul_zB (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd
        ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ *
      anOddZB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd =
    algebraMap (normRingOfIntegers L) _ (ϖ ^ anOddHt ϖ hϖ f t) *
      anOddYB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd := by
  have huw := anOdd_u_mul_w ϖ hϖ f t
  apply Subtype.ext; apply QuadExt.ext
  · change uCoord ϖ hϖ f t * 0 +
      fRat (algebraMap K L c) (f.map (algebraMap K L)) * 0 *
        (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) =
      ratC ((ϖ : L) ^ anOddHt ϖ hϖ f t) * 0 +
      fRat (algebraMap K L c) (f.map (algebraMap K L)) * 0 * coverAnEvenScale (p := p) ϖ hϖ c f hp S t
    ring
  · change uCoord ϖ hϖ f t * (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) + 0 * 0 =
      ratC ((ϖ : L) ^ anOddHt ϖ hϖ f t) * coverAnEvenScale (p := p) ϖ hϖ c f hp S t + 0 * 0
    linear_combination (coverAnEvenScale (p := p) ϖ hϖ c f hp S t) * huw

lemma anOdd_decomp_of_eq (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card)
    (x : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t)
    (a p₀ q₀ : ringAn ϖ hϖ f t) (ha : x.1.fst = a.1)
    (hpq : (p₀ : RatFunc L) * 1 + (q₀ : RatFunc L) * anOddW ϖ hϖ f t =
      x.1.snd / coverAnEvenScale (p := p) ϖ hϖ c f hp S t) :
    x = anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd a +
      anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd p₀ *
        anOddYB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd +
      anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd q₀ *
        anOddZB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd := by
  have hg_ne := coverAnEvenScale_ne_zero (p := p) ϖ hϖ c f hp S t
  apply Subtype.ext; apply QuadExt.ext
  · change x.1.fst = a.1 +
      (p₀.1 * 0 + fRat (algebraMap K L c) (f.map (algebraMap K L)) * 0 * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) +
      (q₀.1 * 0 + fRat (algebraMap K L c) (f.map (algebraMap K L)) * 0 *
        (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t))
    rw [ha]; ring
  · change x.1.snd = 0 + (p₀.1 * coverAnEvenScale (p := p) ϖ hϖ c f hp S t + 0 * 0) +
      (q₀.1 * (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) + 0 * 0)
    have h := congrArg (· * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) hpq
    rw [div_mul_cancel₀ _ hg_ne] at h
    linear_combination -h

lemma anOdd_hdecomp (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card)
    (x : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t) :
    ∃ a p₀ q₀ : ringAn ϖ hϖ f t,
      x = anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd a +
        anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd p₀ *
          anOddYB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd +
        anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd q₀ *
          anOddZB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd := by
  have hnot : ¬ Even t.1.1.card := Nat.not_even_iff_odd.mpr hodd
  have hmem : x.1.fst ∈ ringAn ϖ hϖ f t ∧
      x.1.snd / coverAnEvenScale (p := p) ϖ hϖ c f hp S t ∈
        Submodule.span (ringAn ϖ hϖ f t) ({(1 : RatFunc L), anOddW ϖ hϖ f t} : Set (RatFunc L)) := by
    let y : CoverAmbientField L c f := x.1
    have h : y ∈ coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t := x.2
    dsimp only [coverRingAn] at h
    rw [dite_eq_right hnot] at h
    exact h
  obtain ⟨p₀, q₀, hpq⟩ := Submodule.mem_span_pair.mp hmem.2
  exact ⟨⟨x.1.fst, hmem.1⟩, p₀, q₀,
    anOdd_decomp_of_eq (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd x ⟨x.1.fst, hmem.1⟩ p₀ q₀ rfl hpq⟩

lemma anOdd_huniq (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card)
    (a₁ p₁ q₁ a₂ p₂ q₂ : ringAn ϖ hϖ f t)
    (h : anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd a₁ +
          anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd p₁ *
            anOddYB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd +
          anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd q₁ *
            anOddZB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd =
        anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd a₂ +
          anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd p₂ *
            anOddYB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd +
          anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd q₂ *
            anOddZB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd) :
    a₁ = a₂ ∧ anBaseFU ϖ hϖ f t p₁ = anBaseFU ϖ hϖ f t p₂ ∧ anBaseFV ϖ hϖ f t q₁ = anBaseFV ϖ hϖ f t q₂ := by
  have ha : a₁ = a₂ := by
    apply Subtype.ext
    have h1 := congrArg (fun z => z.1.fst) h
    change a₁.1 +
        (p₁.1 * 0 + fRat (algebraMap K L c) (f.map (algebraMap K L)) * 0 * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) +
        (q₁.1 * 0 + fRat (algebraMap K L c) (f.map (algebraMap K L)) * 0 *
          (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t)) =
      a₂.1 +
        (p₂.1 * 0 + fRat (algebraMap K L c) (f.map (algebraMap K L)) * 0 * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) +
        (q₂.1 * 0 + fRat (algebraMap K L c) (f.map (algebraMap K L)) * 0 *
          (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t)) at h1
    linear_combination h1
  have hsnd : (p₁ : RatFunc L) * 1 + (q₁ : RatFunc L) * anOddW ϖ hϖ f t =
      (p₂ : RatFunc L) * 1 + (q₂ : RatFunc L) * anOddW ϖ hϖ f t := by
    have h2 := congrArg (fun z => z.1.snd) h
    change 0 + (p₁.1 * coverAnEvenScale (p := p) ϖ hϖ c f hp S t + 0 * 0) +
        (q₁.1 * (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) + 0 * 0) =
      0 + (p₂.1 * coverAnEvenScale (p := p) ϖ hϖ c f hp S t + 0 * 0) +
        (q₂.1 * (anOddW ϖ hϖ f t * coverAnEvenScale (p := p) ϖ hϖ c f hp S t) + 0 * 0) at h2
    exact mul_right_cancel₀ (coverAnEvenScale_ne_zero (p := p) ϖ hϖ c f hp S t) (by linear_combination h2)
  exact ⟨ha, anOdd_fU_fV_unique ϖ hϖ f heven_d t p₁ q₁ p₂ q₂ hsnd⟩

def anOddData (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
    let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
    let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
    OddAnData (normRingOfIntegers L) (residueAlgCl L)
      (ringAn ϖ hϖ f t)
      (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t)
      AU AV
      (evalLocAt (childCenterBar ϖ hϖ f (parentProper f t) t.1.1) (coverAnEven_hU ϖ hϖ f t))
      (evalLocAt 0 (coverAnEven_hV ϖ hϖ f t))
      (algebraMap (residueAlgCl L)[X] AU (compPoly ϖ hϖ f (parentProper f t)))
      (algebraMap (residueAlgCl L)[X] AV (hyperellipticInfPoly (compPoly ϖ hϖ f t.1))) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  { eBase := chartBaseAnEquiv ϖ hϖ f t
    hhU := anOddParent_eval_compPoly_eq_zero ϖ hϖ f t hodd
    hhV := anOddChild_eval_infPoly_eq_zero ϖ hϖ f t hodd
    ϖh := ϖ ^ anOddHt ϖ hϖ f t
    hϖh0 := anOdd_resBar_ϖh ϖ hϖ f heven_d t
    uA := ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    vA := ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
    dA := ⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩
    xU := algebraMap (residueAlgCl L)[X] AU
      (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f (parentProper f t) t.1.1))
    xV := algebraMap (residueAlgCl L)[X] AV Polynomial.X
    hπU_xU := by
      rw [evalLocAt_algebraMap, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
    hπV_xV := by rw [evalLocAt_algebraMap, Polynomial.eval_X]
    hkerU := ker_evalLocAt_dvd (childCenterBar ϖ hϖ f (parentProper f t) t.1.1)
      (evalLocAt (childCenterBar ϖ hϖ f (parentProper f t) t.1.1) (coverAnEven_hU ϖ hϖ f t))
      (evalLocAt_algebraMap _ _)
    hkerV := fun r hr => by
      obtain ⟨r', hr'⟩ := ker_evalLocAt_dvd 0 (evalLocAt 0 (coverAnEven_hV ϖ hϖ f t))
        (evalLocAt_algebraMap 0 _) r hr
      rw [map_zero, sub_zero] at hr'
      exact ⟨r', hr'⟩
    hfU_u := anBaseFU_u ϖ hϖ f t
    hfV_u := anBaseFV_u ϖ hϖ f t
    hfU_v := anBaseFU_v ϖ hϖ f t
    hfV_v := anBaseFV_v ϖ hϖ f t
    uP := (anParentUnitPoly_isUnit ϖ hϖ f t).unit
    uC := coverAnEven_uC (p := p) ϖ hϖ c f hp hc S heven_d t
    hU_sq := anOdd_hU_sq ϖ hϖ f t hodd
    hV_sq := anOdd_hV_sq (p := p) ϖ hϖ c f hp hc S heven_d t hodd
    inclA := anOddInclA (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd
    yB := anOddYB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd
    zB := anOddZB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd
    hyB_sq := anOdd_yB_sq (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd
    hzB_sq := anOdd_zB_sq (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd
    hyzB := anOdd_yB_mul_zB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd
    hv_yB := anOdd_v_mul_yB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd
    hu_zB := anOdd_u_mul_zB (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd
    hdecomp := anOdd_hdecomp (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd
    huniq := anOdd_huniq (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd }

/-! ## Section 3: Odd Annulus Cover Isomorphism & Generator Evaluations -/

def coverChartAnOddFwd (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L)
      →ₐ[residueAlgCl L]
    AlgFiberProd (evAnOddParent ϖ hϖ f t hodd) (evAnOddChild ϖ hϖ f t hodd) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  (anOddData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd).fwd

lemma coverChartAnOddFwd_tmul_one (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card)
    (x : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t)
    (hx_fst : x.1.fst ∈ ringAn ϖ hϖ f t) (p₀ q₀ : ringAn ϖ hϖ f t)
    (hpq : (p₀ : RatFunc L) * 1 + (q₀ : RatFunc L) *
        (ratC ((ϖ : L) ^ ((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)) / 2).toNat) /
          uCoord ϖ hϖ f t) =
      x.1.snd / (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose *
        (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L) (Localization.Away (denomAnVBar ϖ hϖ f t)) :=
      ((algebraMap (residueAlgCl L)[X] _).comp Polynomial.C).toAlgebra
    (coverChartAnOddFwd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd
      (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1 =
      (⟨anBaseFU ϖ hϖ f t ⟨x.1.fst, hx_fst⟩,
        anBaseFU ϖ hϖ f t p₀ *
          algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t)) (anParentUnitPoly ϖ hϖ f t)⟩,
       ⟨anBaseFV ϖ hϖ f t ⟨x.1.fst, hx_fst⟩,
        anBaseFV ϖ hϖ f t q₀ *
          (algebraMap (residueAlgCl L) (Localization.Away (denomAnVBar ϖ hϖ f t))
            (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t) *
           algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnVBar ϖ hϖ f t)) (anChildUnitPoly ϖ hϖ f t))⟩) := by
  intro _ _
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  have hx := anOdd_decomp_of_eq (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hodd
    x ⟨x.1.fst, hx_fst⟩ p₀ q₀ rfl hpq
  have hf := (anOddData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd).fwd_tmul_one x hx
  exact hf.trans (Prod.ext
    (QuadExt.ext rfl (congrArg (anBaseFU ϖ hϖ f t p₀ * ·) (anParentUnitPoly_isUnit ϖ hϖ f t).unit_spec))
    (QuadExt.ext rfl (congrArg (anBaseFV ϖ hϖ f t q₀ * ·) (anOdd_uC_val (p := p) ϖ hϖ c f hp hc S heven_d t))))

/-- Exact special-fibre cover isomorphism on an ODD annulus `t^{an}` (`1` node). -/
def coverChartAnOddEquiv (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L)
      ≃ₐ[residueAlgCl L]
    AlgFiberProd (evAnOddParent ϖ hϖ f t hodd) (evAnOddChild ϖ hϖ f t hodd) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  (anOddData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd).equiv

lemma coverChartAnOddEquiv_base (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card)
    (a : ringAn ϖ hϖ f t)
    (ha : (⟨a.1, 0⟩ : CoverAmbientField L c f) ∈
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd
      ((⟨⟨a.1, 0⟩, ha⟩ : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t)
        ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1 =
      (⟨(chartBaseAnEquiv ϖ hϖ f t (a ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.1, 0⟩,
       ⟨(chartBaseAnEquiv ϖ hϖ f t (a ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1.2, 0⟩) := by
  intro _
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  exact (anOddData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd).equiv_tmul_one_inclA a

lemma coverChartAnOddEquiv_y (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card)
    (hy : (⟨0, (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose *
        (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹⟩ : CoverAmbientField L c f) ∈
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd
      ((⟨⟨0, (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose *
          (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹⟩, hy⟩ :
          coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t)
        ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1 =
      (⟨0, algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t)) (anParentUnitPoly ϖ hϖ f t)⟩,
       ⟨0, 0⟩) := by
  intro _
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  exact ((anOddData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd).equiv_tmul_one_yB).trans
    (Prod.ext (QuadExt.ext rfl (anParentUnitPoly_isUnit ϖ hϖ f t).unit_spec) rfl)

lemma coverChartAnOddEquiv_z (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card)
    (hz : (⟨0, (ratC ((ϖ : L) ^ ((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)) / 2).toNat) /
        uCoord ϖ hϖ f t) * (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose *
        (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹⟩ : CoverAmbientField L c f) ∈
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L) (Localization.Away (denomAnVBar ϖ hϖ f t)) :=
      ((algebraMap (residueAlgCl L)[X] _).comp Polynomial.C).toAlgebra
    (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd
      ((⟨⟨0, (ratC ((ϖ : L) ^ ((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)) / 2).toNat) /
          uCoord ϖ hϖ f t) * (ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose *
          (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹⟩, hz⟩ :
          coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t)
        ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1 =
      (⟨0, 0⟩,
       ⟨0, algebraMap (residueAlgCl L) (Localization.Away (denomAnVBar ϖ hϖ f t))
          (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t) *
          algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnVBar ϖ hϖ f t)) (anChildUnitPoly ϖ hϖ f t)⟩) := by
  intro _ _
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  exact ((anOddData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd).equiv_tmul_one_zB).trans
    (Prod.ext rfl (QuadExt.ext rfl (anOdd_uC_val (p := p) ϖ hϖ c f hp hc S heven_d t)))

end SpecialFibreAnOddChart

end SimplyBranched.Conductors.DDMM
