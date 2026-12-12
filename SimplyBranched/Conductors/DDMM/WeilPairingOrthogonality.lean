/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.CospecializationInjection
public import SimplyBranched.Conductors.DDMM.ProEtaleComparison
public import SimplyBranched.Conductors.DDMM.ZModPowLinearAlgebra
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.WeilPairingFrobenius
public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.TorsionFixingExtension

/-!
# Weil Pairing on `H¹_ét(H_{K̄}, ℤ/ℓⁿ)`, Wild-Inertia Invariance, and `p`-Power Order

For a smooth proper geometrically connected curve `H` over a finite extension `K / ℚ_[p]` and
a prime `ℓ ≠ p`:

1. **Roots of unity under wild inertia (`absWildInertia_fixes_rootOfUnity`)**:
   Every `σ ∈ absWildInertia p K` fixes every `ℓⁿ`-th root of unity `ζ ∈ AlgebraicClosure K`.
2. **Functoriality and `p`-power order (`exists_pow_p_etaleH1AutOfIso_eq_id`)**:
   - `etaleH1AutOfIso_baseGalIso_one`, `etaleH1AutOfIso_baseGalIso_mul`,
     `etaleH1AutOfIso_baseGalIso_pow`, `baseGalIsoEtaleH1Equiv`.
   - Using Stacks Tag 0CDU (`Stacks.Picard.exists_intermediateField_finrank_le_forall_smul_eq`)
     on `Pic(H_{K̄})[ℓⁿ]` and `lowerRamificationGroup_one_isPGroup`, every `τ ∈ absWildInertia p K`
     acts on `etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))` with `p`-power order:
     `∃ m, (etaleH1AutOfIso _ _ (baseGalIso H τ)) ^ (p ^ m) = LinearMap.id`.
3. **Explicit cup-product Weil pairing (`geomBaseChangeWeilPairing`)**:
   - Constructed directly from `Ext.bilinearComp` + `extRootsOfUnityAddEquiv` +
     `smoothProperCurveTrace` + `etaleModuleExtAddEquiv`, so any pair whose Yoneda cup product
     vanishes in `Ext²(ℤ/ℓⁿ, ℤ/ℓⁿ)` pairs to `0` (`geomBaseChangeWeilPairing_eq_zero_of_ext_comp_eq_zero`).
   - Left-nondegenerate (`geomBaseChangeWeilPairing_left_nondegenerate`).
   - Invariant under every `σ₀ ∈ absWildInertia p K` (`geomBaseChangeWeilPairing_wild_invariant`).
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open Stacks.EtaleCohomology Stacks.Kummer Stacks.Picard

universe u

/-! ## Section 1: Wild Inertia Fixes `ℓⁿ`-th Roots of Unity -/

section RootsOfUnityWildInertia

/-- Elementary Taylor expansion in any commutative ring: `(1 + ε) ^ k = 1 + k * ε + ε ^ 2 * c`. -/
lemma one_add_pow_taylor {R : Type*} [CommRing R] (ε : R) (k : ℕ) :
    ∃ c : R, (1 + ε) ^ k = 1 + (k : R) * ε + ε ^ 2 * c := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(k : R) + c * (1 + ε), ?_⟩
    rw [pow_succ, hc, Nat.cast_succ]
    ring

set_option backward.isDefEq.respectTransparency false in
/-- Canonical `K`-algebra equivalence `AlgebraicClosure K ≃ₐ[K] PadicAlgClExt p K`. -/
def algClToPadicAlgClExt (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    AlgebraicClosure K ≃ₐ[K] PadicAlgClExt p K where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- `algClToPadicAlgClExt` intertwines `Field.absoluteGaloisGroup K` with `PadicAlgClExt.absGalEquiv`. -/
lemma algClToPadicAlgClExt_apply_gal (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (σ : Field.absoluteGaloisGroup K) (x : AlgebraicClosure K) :
    (PadicAlgClExt.absGalEquiv p K σ) (algClToPadicAlgClExt p K x) =
      algClToPadicAlgClExt p K (absGalHom σ x) := rfl

/-- **Wild inertia fixes all `ℓⁿ`-th roots of unity** when `p ≠ ℓ` are prime. -/
theorem absWildInertia_fixes_rootOfUnity (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (n : ℕ) {ζ : AlgebraicClosure K} (hζ : ζ ^ (ℓ ^ n) = 1)
    (σ : Field.absoluteGaloisGroup K) (hσ : σ ∈ absWildInertia p K) :
    absGalHom σ ζ = ζ := by
  have hCompK : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  let eCl := algClToPadicAlgClExt p K
  let ζ' : PadicAlgClExt p K := eCl ζ
  have hζ'_pow : ζ' ^ (ℓ ^ n) = 1 := by
    change eCl ζ ^ (ℓ ^ n) = 1
    rw [← map_pow, hζ, map_one]
  let E : IntermediateField K (PadicAlgClExt p K) := IntermediateField.adjoin K {ζ'}
  have _ : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ')
  have _ : Normal K (PadicAlgClExt p K) :=
    { toIsAlgebraic := inferInstance
      splits' := fun x => IsAlgClosed.splits _ }
  let M : IntermediateField K (PadicAlgClExt p K) :=
    IntermediateField.normalClosure K E (PadicAlgClExt p K)
  have hM_fin : FiniteDimensional K M := normalClosure.is_finiteDimensional K E (PadicAlgClExt p K)
  have _ : Normal K M := normalClosure.normal K E (PadicAlgClExt p K)
  have hζ'_M : ζ' ∈ M :=
    (IntermediateField.le_normalClosure E) (IntermediateField.subset_adjoin K {ζ'} rfl)
  let z : M := ⟨ζ', hζ'_M⟩
  have hz_pow : z ^ (ℓ ^ n) = 1 := Subtype.ext hζ'_pow
  have hℓn_pos : 0 < ℓ ^ n := pow_pos (Fact.out : ℓ.Prime).pos n
  have hz_norm : ‖z‖ ≤ 1 := by
    have h1 : ‖z‖ ^ (ℓ ^ n) = 1 := by rw [← norm_pow, hz_pow, norm_one]
    by_contra hgt
    have : 1 < ‖z‖ ^ (ℓ ^ n) := one_lt_pow₀ (lt_of_not_ge hgt) hℓn_pos.ne'
    linarith
  let x : normRingOfIntegers M := ⟨z, mem_normRingOfIntegers_iff.mpr hz_norm⟩
  have hx_pow : x ^ (ℓ ^ n) = 1 := Subtype.ext hz_pow
  let xinv : normRingOfIntegers M := x ^ (ℓ ^ n - 1)
  have hx_mul_inv : x * xinv = 1 := by
    dsimp only [xinv]
    rw [← pow_succ', Nat.sub_add_cancel hℓn_pos, hx_pow]
  let τ : M ≃ₐ[K] M := PadicAlgClExt.absGalRestrictHom p K M σ
  have hτ_wild : τ ∈ wildInertiaSubgroup p K M := hσ M
  let φ : normRingOfIntegers M ≃+* normRingOfIntegers M :=
    @galRingEquiv K M _ _ hCompK _ _ _ (@Algebra.IsAlgebraic.of_finite K M _ _ _ _ hM_fin) τ
  have hdiff_mem : φ x - x ∈ IsLocalRing.maximalIdeal (normRingOfIntegers M) := by
    have h2 : φ x - x ∈ IsLocalRing.maximalIdeal (normRingOfIntegers M) ^ 2 := hτ_wild x
    exact Ideal.pow_le_self (by norm_num) h2
  let y : normRingOfIntegers M := φ x * xinv
  have hy_pow : y ^ (ℓ ^ n) = 1 := by
    dsimp only [y]
    rw [mul_pow, ← map_pow, hx_pow, map_one, one_mul]
    dsimp only [xinv]
    rw [← pow_mul, mul_comm, pow_mul, hx_pow, one_pow]
  let ε : normRingOfIntegers M := y - 1
  have hε_mem : ε ∈ IsLocalRing.maximalIdeal (normRingOfIntegers M) := by
    have hEq : ε = (φ x - x) * xinv := by
      dsimp only [ε, y]
      rw [sub_mul, hx_mul_inv]
    rw [hEq]
    exact Ideal.mul_mem_right xinv _ hdiff_mem
  have hε_eq_zero : ε = 0 := by
    by_contra hε0
    obtain ⟨c, hc⟩ := one_add_pow_taylor ε (ℓ ^ n)
    have h1ε : (1 + ε) ^ (ℓ ^ n) = 1 := by
      have : 1 + ε = y := by dsimp only [ε]; ring
      rw [this, hy_pow]
    rw [h1ε] at hc
    have hmul0 : (((ℓ ^ n : ℕ) : normRingOfIntegers M) + ε * c) * ε = 0 := by
      have : (((ℓ ^ n : ℕ) : normRingOfIntegers M) + ε * c) * ε =
          (1 + ((ℓ ^ n : ℕ) : normRingOfIntegers M) * ε + ε ^ 2 * c) - 1 := by ring
      rw [this, ← hc, sub_self]
    have hsum0 : ((ℓ ^ n : ℕ) : normRingOfIntegers M) + ε * c = 0 :=
      (mul_eq_zero.mp hmul0).resolve_right hε0
    have hcast_mem : ((ℓ ^ n : ℕ) : normRingOfIntegers M) ∈
        IsLocalRing.maximalIdeal (normRingOfIntegers M) := by
      have hneg : ((ℓ ^ n : ℕ) : normRingOfIntegers M) = -(ε * c) :=
        eq_neg_of_add_eq_zero_left hsum0
      rw [hneg]
      exact neg_mem (Ideal.mul_mem_right c _ hε_mem)
    have hres0 : ((ℓ ^ n : ℕ) : IsLocalRing.ResidueField (normRingOfIntegers M)) = 0 := by
      rw [← map_natCast (IsLocalRing.residue (normRingOfIntegers M))]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr hcast_mem
    have hCharK : CharP (IsLocalRing.ResidueField (normRingOfIntegers K)) p :=
      (localFieldData_of_padicExt p K).2.2.2.2
    have hCharM : CharP (IsLocalRing.ResidueField (normRingOfIntegers M)) p :=
      @normRingOfIntegers_charP_residueField K M _ _ _ _ _ p hCharK
    have hp_dvd : p ∣ ℓ ^ n := (@CharP.cast_eq_zero_iff _ _ p hCharM (ℓ ^ n)).mp hres0
    have hp_dvd_ℓ : p ∣ ℓ := (Fact.out : p.Prime).dvd_of_dvd_pow hp_dvd
    exact hpℓ (((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).mp hp_dvd_ℓ))
  have hy1 : y = 1 := sub_eq_zero.mp hε_eq_zero
  have hφx : φ x = x := by
    calc φ x = φ x * 1 := (mul_one _).symm
      _ = φ x * (xinv * x) := by rw [mul_comm xinv x, hx_mul_inv]
      _ = y * x := by rw [← mul_assoc]
      _ = x := by rw [hy1, one_mul]
  have hτz : τ z = z := congrArg Subtype.val hφx
  have _ : IsScalarTower K M (PadicAlgClExt p K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hcomm := AlgEquiv.restrictNormal_commutes (PadicAlgClExt.absGalEquiv p K σ) M z
  have hσζ' : (PadicAlgClExt.absGalEquiv p K σ) ζ' = ζ' := by
    change (PadicAlgClExt.absGalEquiv p K σ) (algebraMap M (PadicAlgClExt p K) z) =
      algebraMap M (PadicAlgClExt p K) z
    rw [← hcomm]
    exact congrArg (algebraMap M (PadicAlgClExt p K)) hτz
  exact eCl.injective ((algClToPadicAlgClExt_apply_gal p K σ ζ).symm.trans hσζ')

end RootsOfUnityWildInertia

/-! ## Section 2: Functoriality and `p`-Power Order of `baseGalIso H σ` on `etaleH1` -/

section BaseGalActionOrder

/-- Pullback functoriality of `etaleH1AutOfIso` on composite scheme isomorphisms. -/
theorem etaleH1AutOfIso_comp {X : Scheme.{u}} (Λ : Type) [CommRing Λ] (h₁ h₂ : X ≅ X) :
    etaleH1AutOfIso X Λ (h₁ ≪≫ h₂) =
      (etaleH1AutOfIso X Λ h₁).comp (etaleH1AutOfIso X Λ h₂) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, ← etaleConstantPullback_iso_eq_etaleH1AutOfIso,
    ← etaleConstantPullback_iso_eq_etaleH1AutOfIso,
    ← etaleConstantPullback_iso_eq_etaleH1AutOfIso]
  exact (etaleConstantPullback_comp h₂.hom h₁.hom (h₁.hom ≫ h₂.hom) rfl Λ x).symm

/-- `baseGalIso H 1` acts as `LinearMap.id` on `etaleH1 (geomBaseChange H) Λ`. -/
theorem etaleH1AutOfIso_baseGalIso_one {K : Type u} [Field K] (H : SmoothCurve K)
    (Λ : Type) [CommRing Λ] :
    etaleH1AutOfIso (geomBaseChange H) Λ (baseGalIso H 1) = LinearMap.id := by
  rw [baseGalIso_one]
  exact LinearMap.ext fun x =>
    (etaleConstantPullback_iso_eq_etaleH1AutOfIso Λ (Iso.refl _) x).symm.trans
      (etaleConstantPullbackAddHom_id Λ 1 x)

/-- `baseGalIso H (σ * τ)` acts as the composition of `baseGalIso H σ` and `baseGalIso H τ`. -/
theorem etaleH1AutOfIso_baseGalIso_mul {K : Type u} [Field K] (H : SmoothCurve K)
    (Λ : Type) [CommRing Λ] (σ τ : Field.absoluteGaloisGroup K) :
    etaleH1AutOfIso (geomBaseChange H) Λ (baseGalIso H (σ * τ)) =
      (etaleH1AutOfIso (geomBaseChange H) Λ (baseGalIso H σ)).comp
        (etaleH1AutOfIso (geomBaseChange H) Λ (baseGalIso H τ)) := by
  rw [baseGalIso_mul]
  exact etaleH1AutOfIso_comp Λ (baseGalIso H σ) (baseGalIso H τ)

/-- Power functoriality of `etaleH1AutOfIso (geomBaseChange H) Λ (baseGalIso H σ)`. -/
theorem etaleH1AutOfIso_baseGalIso_pow {K : Type u} [Field K] (H : SmoothCurve K)
    (Λ : Type) [CommRing Λ] (σ : Field.absoluteGaloisGroup K) (k : ℕ) :
    (etaleH1AutOfIso (geomBaseChange H) Λ (baseGalIso H σ)) ^ k =
      etaleH1AutOfIso (geomBaseChange H) Λ (baseGalIso H (σ ^ k)) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, etaleH1AutOfIso_baseGalIso_one]
    rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', ih, Module.End.mul_eq_comp, ← etaleH1AutOfIso_baseGalIso_mul]

/-- The `Λ`-linear automorphism of `etaleH1 (geomBaseChange H) Λ` induced by `σ : Gal(K̄/K)`. -/
def baseGalIsoEtaleH1Equiv {K : Type u} [Field K] (H : SmoothCurve K) (Λ : Type) [CommRing Λ]
    (σ : Field.absoluteGaloisGroup K) :
    etaleH1 (geomBaseChange H) Λ ≃ₗ[Λ] etaleH1 (geomBaseChange H) Λ :=
  LinearEquiv.ofLinearMap
    (etaleH1AutOfIso (geomBaseChange H) Λ (baseGalIso H σ))
    (etaleH1AutOfIso (geomBaseChange H) Λ (baseGalIso H σ⁻¹))
    (by
      rw [← etaleH1AutOfIso_baseGalIso_mul, mul_inv_cancel, etaleH1AutOfIso_baseGalIso_one])
    (by
      rw [← etaleH1AutOfIso_baseGalIso_mul, inv_mul_cancel, etaleH1AutOfIso_baseGalIso_one])

@[simp]
lemma baseGalIsoEtaleH1Equiv_toLinearMap {K : Type u} [Field K] (H : SmoothCurve K)
    (Λ : Type) [CommRing Λ] (σ : Field.absoluteGaloisGroup K) :
    (baseGalIsoEtaleH1Equiv H Λ σ).toLinearMap =
      etaleH1AutOfIso (geomBaseChange H) Λ (baseGalIso H σ) := rfl

@[simp]
lemma baseGalIsoEtaleH1Equiv_symm_toLinearMap {K : Type u} [Field K] (H : SmoothCurve K)
    (Λ : Type) [CommRing Λ] (σ : Field.absoluteGaloisGroup K) :
    (baseGalIsoEtaleH1Equiv H Λ σ).symm.toLinearMap =
      etaleH1AutOfIso (geomBaseChange H) Λ (baseGalIso H σ⁻¹) := rfl

/-- `(geomBaseChangeSmoothCurve H).str` agrees with the canonical pullback second projection. -/
lemma geomBaseChangeSmoothCurve_str_eq {K : Type u} [Field K] (H : SmoothCurve K) :
    (geomBaseChangeSmoothCurve H).str =
      Limits.pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) := by
  change (Limits.pullbackSymmetry _ _).inv ≫
    Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) H.str = _
  exact Limits.pullbackSymmetry_inv_comp_fst _ _

/-- `(baseGalIso H σ).hom` lies over `Spec(σ)` on `(geomBaseChangeSmoothCurve H).str`. -/
lemma baseGalIso_comp_str {K : Type u} [Field K] (H : SmoothCurve K)
    (σ : Field.absoluteGaloisGroup K) :
    (baseGalIso H σ).hom ≫ (geomBaseChangeSmoothCurve H).str =
      (geomBaseChangeSmoothCurve H).str ≫ Spec.map (CommRingCat.ofHom (absGalHom σ)) :=
  (congrArg (_ ≫ ·) (geomBaseChangeSmoothCurve_str_eq H)).trans
    ((Limits.pullback.lift_snd _ _ _).trans
      (congrArg (· ≫ Spec.map (CommRingCat.ofHom (absGalHom σ)))
        (geomBaseChangeSmoothCurve_str_eq H).symm))

/-- `(baseGalIso H σ).hom` coincides with `Stacks.Picard.galoisTwist` on `Over.mk H.str`. -/
lemma baseGalIso_hom_eq_galoisTwist {K : Type u} [Field K] (H : SmoothCurve K)
    (σ : Field.absoluteGaloisGroup K) :
    (baseGalIso H σ).hom =
      Stacks.Picard.galoisTwist K (AlgebraicClosure K) (Over.mk H.str) σ := by
  apply Limits.pullback.hom_ext
  · exact ((Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)).trans
      (Stacks.Picard.galoisTwist_comp_fst K (AlgebraicClosure K) (Over.mk H.str) σ).symm
  · exact (Limits.pullback.lift_snd _ _ _).trans
      (Stacks.Picard.galoisTwist_comp_snd K (AlgebraicClosure K) (Over.mk H.str) σ).symm

/-- **Finite normal splitting field for wild inertia on `H¹_ét(H_{K̄}, ℤ/ℓⁿ)`**:
there exists a finite normal subextension `M / K` inside `PadicAlgClExt p K` such that every
`τ ∈ absWildInertia p K` restricting trivially to `M` acts as the identity on
`etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))`. -/
theorem exists_finite_normal_wildInertia_trivial_etaleH1 (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (H : SmoothCurve K) (n : ℕ) :
    ∃ (M : IntermediateField K (PadicAlgClExt p K)) (_ : FiniteDimensional K M) (_ : Normal K M),
      ∀ τ ∈ absWildInertia p K,
        PadicAlgClExt.absGalRestrictHom p K M τ = 1 →
        etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H τ) = LinearMap.id := by
  let k := AlgebraicClosure K
  let C : SmoothCurve k := geomBaseChangeSmoothCurve H
  let f : geomBaseChange H ⟶ Spec (.of k) := C.str
  have _ : IsCurve k f := smoothCurve_isCurve C
  have _ : SmoothOfRelativeDimension 1 f := C.smoothRelDim
  have _ : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have _ : IsProper f := C.proper
  have _ : IsIntegral (geomBaseChange H) := smoothCurve_isIntegral C
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have _ : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have _ : Normal K k :=
    { toIsAlgebraic := inferInstance
      splits' := fun x => IsAlgClosed.splits _ }
  have _ : IsGalois K k := ⟨⟩
  have hℓ_unit : IsUnit (ℓ : k) :=
    Ne.isUnit (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  let N := ℓ ^ n
  have hN0 : N ≠ 0 := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero
  have hNk : IsUnit (N : k) := by
    change IsUnit ((ℓ ^ n : ℕ) : k)
    rw [Nat.cast_pow]
    exact hℓ_unit.pow n
  have _ : NeZero (N : k) := ⟨hNk.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k N
  -- Step 1: Find a finite subextension `E / K` whose fixing subgroup fixes all of `Pic(H_{K̄})[ℓⁿ]`.
  let Xo : Over (Spec (.of K)) := Over.mk H.str
  have _ : IsProper Xo.hom := H.proper
  have _ : CompactSpace Xo.left := QuasiCompact.compactSpace_of_compactSpace Xo.hom
  have _ : QuasiSeparatedSpace Xo.left := quasiSeparatedSpace_of_quasiSeparated Xo.hom
  let T := Submodule.torsionBy ℤ (Stacks.Picard.ofScheme (geomBaseChange H)) ((ℓ : ℤ) ^ n)
  have _ : Finite T := by
    have hfin := Stacks.Picard.finite_torsionBy_ofScheme_of_isCurve f hNk
    simpa only [T, N, Nat.cast_pow] using hfin
  let _ : DistribMulAction (k ≃ₐ[K] k) (Stacks.Picard.ofScheme (geomBaseChange H)) :=
    Stacks.Picard.galoisPicardAction K k Xo
  let _ : MulAction (k ≃ₐ[K] k) T :=
    { smul := fun σ t =>
        ⟨σ • t.1, by
          rw [Submodule.mem_torsionBy_iff]
          have ht : ((ℓ : ℤ) ^ n) • t.1 = 0 := (Submodule.mem_torsionBy_iff _ _).mp t.2
          change ((ℓ : ℤ) ^ n) • Stacks.Picard.schemePullbackClassHom
            (Stacks.Picard.galoisTwist K k Xo σ) t.1 = 0
          exact (map_zsmul (Stacks.Picard.schemePullbackClassHom
            (Stacks.Picard.galoisTwist K k Xo σ)) ((ℓ : ℤ) ^ n) t.1).symm.trans
            ((congrArg _ ht).trans (map_zero _))⟩
      one_smul := fun t => Subtype.ext (one_smul (k ≃ₐ[K] k) t.1)
      mul_smul := fun σ₁ σ₂ t => Subtype.ext (mul_smul σ₁ σ₂ t.1) }
  have hopen_stab : ∀ t : T, IsOpen (MulAction.stabilizer (k ≃ₐ[K] k) t : Set (k ≃ₐ[K] k)) := by
    intro t
    have heq : (MulAction.stabilizer (k ≃ₐ[K] k) t : Set (k ≃ₐ[K] k)) =
        (MulAction.stabilizer (k ≃ₐ[K] k) t.1 : Set (k ≃ₐ[K] k)) := by
      ext σ
      change σ • t = t ↔ σ • t.1 = t.1
      exact Subtype.ext_iff
    rw [heq]
    exact Stacks.Picard.isOpen_stabilizer_galoisPicardAction Xo t.1
  have _ : FiniteDimensional K (⊥ : IntermediateField K k) :=
    (IntermediateField.botEquiv K k).symm.toLinearEquiv.finiteDimensional
  obtain ⟨E, _, hE_fin, _, hE_fix⟩ :=
    Stacks.Picard.exists_intermediateField_finrank_le_forall_smul_eq hopen_stab
      (⊥ : IntermediateField K k)
  have _ : FiniteDimensional K E := hE_fin
  -- Step 2: Take the normal closure `M` of `E` and transport to `PadicAlgClExt p K`.
  let M : IntermediateField K k := IntermediateField.normalClosure K E k
  have hM_fin : FiniteDimensional K M := normalClosure.is_finiteDimensional K E k
  have _ : Normal K M := normalClosure.normal K E k
  let eCl := algClToPadicAlgClExt p K
  let M' : IntermediateField K (PadicAlgClExt p K) := M.map eCl.toAlgHom
  let eMM' : M ≃ₐ[K] M' := IntermediateField.equivMap M eCl.toAlgHom
  have hM'_fin : FiniteDimensional K M' :=
    @LinearEquiv.finiteDimensional K M _ _ _ M' _ _ eMM'.toLinearEquiv hM_fin
  have hM'_norm : Normal K M' := Normal.of_algEquiv eMM'
  refine ⟨M', hM'_fin, hM'_norm, fun τ hτ hres_one => ?_⟩
  let _ : FiniteDimensional K M' := hM'_fin
  let _ : Normal K M' := hM'_norm
  let τp : k ≃ₐ[K] k := τ
  have hτ_fix_E : τp ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hxM : x ∈ M := IntermediateField.le_normalClosure E hx
    have hxM' : eCl x ∈ M' := ⟨x, hxM, rfl⟩
    have hcomm := AlgEquiv.restrictNormal_commutes (PadicAlgClExt.absGalEquiv p K τ)
      M' ⟨eCl x, hxM'⟩
    have h1 : (PadicAlgClExt.absGalEquiv p K τ).restrictNormal M' = 1 := hres_one
    rw [h1, AlgEquiv.one_apply] at hcomm
    exact eCl.injective
      ((algClToPadicAlgClExt_apply_gal p K τ x).symm.trans hcomm.symm)
  -- Step 3: `τ` fixes `Pic(H_{K̄})[ℓⁿ]` AND fixes `ζ`, hence acts as `id` on `etaleH1`.
  let g := baseGalIso H τ
  have hg_pic : ∀ t : T,
      Stacks.Picard.schemePullbackClassHom g.hom t.1 = t.1 := fun t => by
    have h1 := congrArg Subtype.val (hE_fix τp hτ_fix_E t)
    change Stacks.Picard.schemePullbackClass (Stacks.Picard.galoisTwist K k Xo τ) t.1 =
      t.1 at h1
    rwa [← baseGalIso_hom_eq_galoisTwist H τ] at h1
  have hζ_fix : absGalHom τ ζ = ζ ^ 1 := by
    rw [pow_one]
    exact absWildInertia_fixes_rootOfUnity p ℓ hpℓ n hζ.pow_eq_one τ hτ
  have hX : IsUnit ((N : ℕ) : Γ(geomBaseChange H, ⊤)) := Stacks.Kummer.isUnit_globalSections f hNk
  have hsurj := Stacks.Kummer.surjective_sheafH_map_powMap_zero.{u + 1, u, u + 1}
    (geomBaseChange H) (n := N)
    (Stacks.Kummer.exists_pow_eq_globalUnit.{u} (geomBaseChange H) N f (Nat.pos_of_ne_zero hN0))
  let κ := (extRootsOfUnityAddEquiv f hζ hN0 1).trans
    (Stacks.Kummer.h1RootsOfUnityAddEquivPicardTorsion.{u + 1, u + 1, u}
      (geomBaseChange H) N hN0 hX hsurj)
  apply LinearMap.ext
  intro a
  rw [LinearMap.id_apply, ← etaleConstantPullback_iso_eq_etaleH1AutOfIso]
  let eX := etaleModuleExtAddEquiv (geomBaseChange H) (ZMod N) 1
  obtain ⟨x, rfl⟩ := eX.surjective a
  change etaleConstantPullbackAddHom g.hom (ZMod N) 1 (eX x) = eX x
  rw [← etaleModuleExtAddEquiv_constantExtRestriction]
  congr 1
  apply κ.injective
  apply Subtype.ext
  have hnat := Stacks.Kummer.h1RootsOfUnityAddEquivPicardTorsion_naturality.{u + 1, u + 1, u}
    g.hom N hN0 hX hX hsurj hsurj (extRootsOfUnityAddEquiv f hζ hN0 1 x)
  have htw :
      Stacks.EtaleCohomology.rootsOfUnityPullbackMap.{u, u + 1, u + 1} g.hom N 1
          (extRootsOfUnityAddEquiv f hζ hN0 1 x) =
        extRootsOfUnityAddEquiv f hζ hN0 1 (constantExtRestriction (ZMod N) g.hom 1 x) := by
    have h := rootsOfUnityPullbackMap_extForgetSheafH hζ hN0 f f g.hom (absGalHom τ) 1
      (baseGalIso_comp_str H τ) hζ_fix x
    rwa [Nat.cast_one, one_zsmul] at h
  change ((κ (constantExtRestriction (ZMod N) g.hom 1 x) :
      AddSubgroup.torsionBy (Stacks.Picard.ofScheme (geomBaseChange H)) (N : ℤ)) :
      Stacks.Picard.ofScheme (geomBaseChange H)) =
    ((κ x : AddSubgroup.torsionBy (Stacks.Picard.ofScheme (geomBaseChange H)) (N : ℤ)) :
      Stacks.Picard.ofScheme (geomBaseChange H))
  have hκ_eq : ((κ (constantExtRestriction (ZMod N) g.hom 1 x) :
        AddSubgroup.torsionBy (Stacks.Picard.ofScheme (geomBaseChange H)) (N : ℤ)) :
        Stacks.Picard.ofScheme (geomBaseChange H)) =
      Stacks.Picard.schemePullbackClassHom g.hom
        ((κ x : AddSubgroup.torsionBy (Stacks.Picard.ofScheme (geomBaseChange H)) (N : ℤ)) :
          Stacks.Picard.ofScheme (geomBaseChange H)) := by
    change (Stacks.Kummer.h1RootsOfUnityAddEquivPicardTorsion.{u + 1, u + 1, u}
        (geomBaseChange H) N hN0 hX hsurj
        (extRootsOfUnityAddEquiv f hζ hN0 1 (constantExtRestriction (ZMod N) g.hom 1 x)) :
        Stacks.Picard.ofScheme (geomBaseChange H)) = _
    rw [← htw]
    exact hnat
  rw [hκ_eq]
  let t : T := ⟨(κ x).1, by
    rw [Submodule.mem_torsionBy_iff]
    have h2 : (N : ℤ) • (κ x).1 = 0 := (κ x).2
    simpa only [N, Nat.cast_pow] using h2⟩
  exact hg_pic t

/-- **Wild inertia acts with `p`-power order on `H¹_ét(H_{K̄}, ℤ/ℓⁿ)`**:
every `τ ∈ absWildInertia p K` satisfies
`∃ m : ℕ, (etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H τ)) ^ (p ^ m) = id`. -/
theorem exists_pow_p_etaleH1AutOfIso_eq_id (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (H : SmoothCurve K) (n : ℕ)
    (τ : Field.absoluteGaloisGroup K) (hτ : τ ∈ absWildInertia p K) :
    ∃ m : ℕ,
      (etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H τ)) ^ (p ^ m) =
        LinearMap.id := by
  obtain ⟨M', hM'_fin, hM'_norm, htriv⟩ :=
    exists_finite_normal_wildInertia_trivial_etaleH1 p ℓ hpℓ H n
  have _ : FiniteDimensional K M' := hM'_fin
  have _ : Normal K M' := hM'_norm
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have _ : IsGalois K M' := ⟨⟩
  have hτ_wild : PadicAlgClExt.absGalRestrictHom p K M' τ ∈ wildInertiaSubgroup p K M' := hτ M'
  obtain ⟨m, hm⟩ := lowerRamificationGroup_one_isPGroup p K M' ⟨_, hτ_wild⟩
  refine ⟨m, ?_⟩
  rw [etaleH1AutOfIso_baseGalIso_pow]
  exact htriv (τ ^ (p ^ m)) (Subgroup.pow_mem _ hτ _)
    (by rw [map_pow]; exact congrArg Subtype.val hm)

end BaseGalActionOrder

/-! ## Section 3: Cup-Product Weil Pairing on `etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))` -/

section GeomBaseChangeWeilPairing

/-- Chosen primitive `ℓⁿ`-th root of unity in `AlgebraicClosure K` (for `K / ℚ_[p]`). -/
def chosenRootOfUnity (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (n : ℕ) :
    AlgebraicClosure K :=
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have _ : CharZero (AlgebraicClosure K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have _ : NeZero ((ℓ ^ n : ℕ) : AlgebraicClosure K) :=
    ⟨Nat.cast_ne_zero.mpr (pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero)⟩
  (HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) (ℓ ^ n)).choose

lemma isPrimitiveRoot_chosenRootOfUnity (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (n : ℕ) :
    IsPrimitiveRoot (chosenRootOfUnity p ℓ (K := K) n) (ℓ ^ n) := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have _ : CharZero (AlgebraicClosure K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have _ : NeZero ((ℓ ^ n : ℕ) : AlgebraicClosure K) :=
    ⟨Nat.cast_ne_zero.mpr (pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero)⟩
  exact (HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) (ℓ ^ n)).choose_spec

/-- Abstract helper turning a bi-additive cup-product + trace pairing via an additive inverse map
`inv : M → E` into a `ZMod m`-bilinear pairing on `M`, without unfolding concrete cohomology types
or unifying `AddCommGroup` instances on `etaleH1` vs `Sheaf.H`. -/
def bilinearZModOfInv {m : ℕ} [NeZero m]
    {M E A : Type*} [AddCommGroup M] [Module (ZMod m) M]
    [AddCommGroup E] [AddCommGroup A]
    (inv : M → E) (hinv_add : ∀ x y, inv (x + y) = inv x + inv y)
    (cup : E →+ E →+ A) (T : A →+ ZMod m) :
    M →ₗ[ZMod m] M →ₗ[ZMod m] ZMod m :=
  let invHom : M →+ E := AddMonoidHom.mk' inv hinv_add
  let pairAdd : M →+ (M →ₗ[ZMod m] ZMod m) :=
    { toFun := fun a =>
        { toFun := fun b => T (cup (invHom b) (invHom a))
          map_add' := fun b₁ b₂ => by
            rw [map_add, map_add, AddMonoidHom.add_apply, map_add]
          map_smul' := fun c b => by
            have hc : c = (c.val : ZMod m) := (ZMod.natCast_zmod_val c).symm
            rw [hc, RingHom.id_apply, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
              map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, map_nsmul] }
      map_zero' := by
        apply LinearMap.ext; intro b
        change T (cup (invHom b) (invHom 0)) = 0
        rw [map_zero, map_zero, map_zero]
      map_add' := fun a₁ a₂ => by
        apply LinearMap.ext; intro b
        change T (cup (invHom b) (invHom (a₁ + a₂))) =
          T (cup (invHom b) (invHom a₁)) + T (cup (invHom b) (invHom a₂))
        rw [map_add, map_add, map_add] }
  { toFun := pairAdd
    map_add' := pairAdd.map_add
    map_smul' := fun c a => by
      have hc : c = (c.val : ZMod m) := (ZMod.natCast_zmod_val c).symm
      rw [hc, RingHom.id_apply, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
      exact map_nsmul pairAdd c.val a }

lemma bilinearZModOfInv_apply {m : ℕ} [NeZero m]
    {M E A : Type*} [AddCommGroup M] [Module (ZMod m) M]
    [AddCommGroup E] [AddCommGroup A]
    (inv : M → E) (hinv_add : ∀ x y, inv (x + y) = inv x + inv y)
    (cup : E →+ E →+ A) (T : A →+ ZMod m) (a b : M) :
    bilinearZModOfInv inv hinv_add cup T a b = T (cup (inv b) (inv a)) := rfl

lemma ext_bilinearComp_apply {C : Type*} [Category C] [Abelian C] [HasExt C]
    (X Y Z : C) (a b c : ℕ) (h : a + b = c)
    (α : Abelian.Ext X Y a) (β : Abelian.Ext Y Z b) :
    Abelian.Ext.bilinearComp X Y Z a b c h α β = α.comp β h := rfl

/-- **The cup-product Weil pairing** on `etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))`, built
explicitly from `Abelian.Ext.bilinearComp`, `extRootsOfUnityAddEquiv`, `smoothProperCurveTrace`,
and `etaleModuleExtAddEquiv`. -/
def geomBaseChangeWeilPairing (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (H : SmoothCurve K) (n : ℕ) :
    etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n)) →ₗ[ZMod (ℓ ^ n)]
      etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n)) →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n) :=
  let k := AlgebraicClosure K
  let C : SmoothCurve k := geomBaseChangeSmoothCurve H
  let f : geomBaseChange H ⟶ Spec (.of k) := C.str
  have _ : IsCurve k f := smoothCurve_isCurve C
  have _ : SmoothOfRelativeDimension 1 f := C.smoothRelDim
  have _ : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have _ : IsProper f := C.proper
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have _ : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  let N := ℓ ^ n
  have hN0 : N ≠ 0 := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero
  have _ : NeZero N := ⟨hN0⟩
  have hNk : IsUnit (N : k) := Ne.isUnit (Nat.cast_ne_zero.mpr hN0)
  let hζ := isPrimitiveRoot_chosenRootOfUnity p ℓ (K := K) n
  let T := (Stacks.Kummer.smoothProperCurveTrace f hNk).toAddMonoidHom.comp
    (extRootsOfUnityAddEquiv f hζ hN0 2).toAddMonoidHom
  let eX := etaleModuleExtAddEquiv (geomBaseChange H) (ZMod N) 1
  let cup := Abelian.Ext.bilinearComp
    (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod N)
      (geomBaseChange H).smallEtaleTopology)
    (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod N)
      (geomBaseChange H).smallEtaleTopology)
    (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod N)
      (geomBaseChange H).smallEtaleTopology) 1 1 2 rfl
  bilinearZModOfInv (fun x : etaleH1 (geomBaseChange H) (ZMod N) => eX.symm x)
    (fun x y => eX.symm.map_add x y) cup T

/-- Explicit evaluation formula for `geomBaseChangeWeilPairing` without unfolding `etaleH1`. -/
lemma geomBaseChangeWeilPairing_apply (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (H : SmoothCurve K) (n : ℕ)
    (a b : etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) :
    geomBaseChangeWeilPairing p ℓ H n a b =
      let k := AlgebraicClosure K
      let C : SmoothCurve k := geomBaseChangeSmoothCurve H
      let f : geomBaseChange H ⟶ Spec (.of k) := C.str
      have _ : IsCurve k f := smoothCurve_isCurve C
      have _ : SmoothOfRelativeDimension 1 f := C.smoothRelDim
      have _ : Smooth f := SmoothOfRelativeDimension.smooth 1 f
      have _ : IsProper f := C.proper
      have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
      have _ : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
      let N := ℓ ^ n
      have hN0 : N ≠ 0 := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero
      have hNk : IsUnit (N : k) := Ne.isUnit (Nat.cast_ne_zero.mpr hN0)
      let hζ := isPrimitiveRoot_chosenRootOfUnity p ℓ (K := K) n
      let eX := etaleModuleExtAddEquiv (geomBaseChange H) (ZMod N) 1
      Stacks.Kummer.smoothProperCurveTrace f hNk
        (extRootsOfUnityAddEquiv f hζ hN0 2 ((eX.symm b).comp (eX.symm a) rfl)) := by
  let k := AlgebraicClosure K
  let C : SmoothCurve k := geomBaseChangeSmoothCurve H
  let f : geomBaseChange H ⟶ Spec (.of k) := C.str
  have _ : IsCurve k f := smoothCurve_isCurve C
  have _ : SmoothOfRelativeDimension 1 f := C.smoothRelDim
  have _ : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have _ : IsProper f := C.proper
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have _ : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  let N := ℓ ^ n
  have hN0 : N ≠ 0 := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero
  have _ : NeZero N := ⟨hN0⟩
  have hNk : IsUnit (N : k) := Ne.isUnit (Nat.cast_ne_zero.mpr hN0)
  let hζ := isPrimitiveRoot_chosenRootOfUnity p ℓ (K := K) n
  let T := (Stacks.Kummer.smoothProperCurveTrace f hNk).toAddMonoidHom.comp
    (extRootsOfUnityAddEquiv f hζ hN0 2).toAddMonoidHom
  let eX := etaleModuleExtAddEquiv (geomBaseChange H) (ZMod N) 1
  let cup := Abelian.Ext.bilinearComp
    (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod N)
      (geomBaseChange H).smallEtaleTopology)
    (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod N)
      (geomBaseChange H).smallEtaleTopology)
    (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod N)
      (geomBaseChange H).smallEtaleTopology) 1 1 2 rfl
  have h1 : geomBaseChangeWeilPairing p ℓ H n a b = T (cup (eX.symm b) (eX.symm a)) :=
    bilinearZModOfInv_apply (fun x : etaleH1 (geomBaseChange H) (ZMod N) => eX.symm x)
      (fun x y => eX.symm.map_add x y) cup T a b
  have h2 : T (cup (eX.symm b) (eX.symm a)) =
      Stacks.Kummer.smoothProperCurveTrace f hNk
        (extRootsOfUnityAddEquiv f hζ hN0 2 ((eX.symm b).comp (eX.symm a) rfl)) :=
    congrArg (fun z => Stacks.Kummer.smoothProperCurveTrace f hNk
      (extRootsOfUnityAddEquiv f hζ hN0 2 z))
      (ext_bilinearComp_apply _ _ _ 1 1 2 rfl (eX.symm b) (eX.symm a))
  exact h1.trans h2

/-- If the Yoneda cup product of `eX.symm b` and `eX.symm a` vanishes in `Ext²`, then their
Weil pairing vanishes. -/
theorem geomBaseChangeWeilPairing_eq_zero_of_ext_comp_eq_zero (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (H : SmoothCurve K) (n : ℕ)
    (a b : etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n)))
    (hcup : ((etaleModuleExtAddEquiv (geomBaseChange H) (ZMod (ℓ ^ n)) 1).symm b).comp
        ((etaleModuleExtAddEquiv (geomBaseChange H) (ZMod (ℓ ^ n)) 1).symm a) rfl = 0) :
    geomBaseChangeWeilPairing p ℓ H n a b = 0 := by
  refine (geomBaseChangeWeilPairing_apply p ℓ H n a b).trans ?_
  dsimp only
  exact (congrArg _ (congrArg _ hcup)).trans (by rw [map_zero, map_zero])

/-- **Left nondegeneracy of the Weil pairing** on `etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))`. -/
theorem geomBaseChangeWeilPairing_left_nondegenerate (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (H : SmoothCurve K) (n : ℕ)
    (a : etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n)))
    (ha : ∀ b, geomBaseChangeWeilPairing p ℓ H n a b = 0) :
    a = 0 := by
  let k := AlgebraicClosure K
  let C : SmoothCurve k := geomBaseChangeSmoothCurve H
  let f : geomBaseChange H ⟶ Spec (.of k) := C.str
  have _ : IsCurve k f := smoothCurve_isCurve C
  have _ : SmoothOfRelativeDimension 1 f := C.smoothRelDim
  have _ : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have _ : IsProper f := C.proper
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have _ : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have hℓ : IsUnit (ℓ : k) := Ne.isUnit (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  let N := ℓ ^ n
  let eX := etaleModuleExtAddEquiv (geomBaseChange H) (ZMod N) 1
  by_contra ha0
  have hx0 : eX.symm a ≠ 0 := fun h => ha0 (eX.symm.injective (h.trans (map_zero _).symm))
  obtain ⟨y, hy⟩ := Stacks.EtaleCohomology.LevelChange.exists_comp_ne_zero_of_ne_zero
    f hℓ n (eX.symm a) hx0
  have hpair0 := (geomBaseChangeWeilPairing_apply p ℓ H n a (eX y)).symm.trans (ha (eX y))
  dsimp only at hpair0
  have h0 : (eX.symm (eX y)).comp (eX.symm a) (rfl : 1 + 1 = 2) = 0 :=
    (extRootsOfUnityAddEquiv _ _ _ 2).injective
      (((Stacks.Kummer.smoothProperCurveTrace _ _).injective
        (hpair0.trans (map_zero _).symm)).trans (map_zero _).symm)
  have hcomp0 : y.comp (eX.symm a) (rfl : 1 + 1 = 2) = 0 :=
    (congrArg (fun z => z.comp (eX.symm a) (rfl : 1 + 1 = 2)) (eX.symm_apply_apply y)).symm.trans h0
  exact hy hcomp0

/-- **Wild-inertia invariance of the Weil pairing**: for `σ₀ ∈ absWildInertia p K`,
`e(σ₀^* a, σ₀^* b) = e(a, b)`. -/
theorem geomBaseChangeWeilPairing_wild_invariant (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (H : SmoothCurve K) (n : ℕ)
    (σ₀ : Field.absoluteGaloisGroup K) (hσ₀ : σ₀ ∈ absWildInertia p K)
    (a b : etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) :
    geomBaseChangeWeilPairing p ℓ H n
        (etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H σ₀) a)
        (etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H σ₀) b) =
      geomBaseChangeWeilPairing p ℓ H n a b := by
  let k := AlgebraicClosure K
  let C : SmoothCurve k := geomBaseChangeSmoothCurve H
  let f : geomBaseChange H ⟶ Spec (.of k) := C.str
  have _ : IsCurve k f := smoothCurve_isCurve C
  have _ : SmoothOfRelativeDimension 1 f := C.smoothRelDim
  have _ : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have _ : IsProper f := C.proper
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have _ : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  let N := ℓ ^ n
  have hN0 : N ≠ 0 := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero
  have hNk : IsUnit (N : k) := Ne.isUnit (Nat.cast_ne_zero.mpr hN0)
  let ζ := chosenRootOfUnity p ℓ (K := K) n
  let hζ := isPrimitiveRoot_chosenRootOfUnity p ℓ (K := K) n
  let eX := etaleModuleExtAddEquiv (geomBaseChange H) (ZMod N) 1
  let g := (baseGalIso H σ₀).hom
  have _ : IsIso g := inferInstanceAs (IsIso (baseGalIso H σ₀).hom)
  have heX_aut : ∀ c : etaleH1 (geomBaseChange H) (ZMod N),
      eX.symm (etaleH1AutOfIso (geomBaseChange H) (ZMod N) (baseGalIso H σ₀) c) =
        constantExtRestriction (ZMod N) g 1 (eX.symm c) := fun c => by
    apply eX.injective
    refine (eX.apply_symm_apply _).trans ?_
    refine (etaleConstantPullback_iso_eq_etaleH1AutOfIso (ZMod N) (baseGalIso H σ₀) c).symm.trans ?_
    refine (congrArg (etaleConstantPullback g (ZMod N)) (eX.apply_symm_apply c).symm).trans ?_
    exact (etaleModuleExtAddEquiv_constantExtRestriction g (ZMod N) 1 (eX.symm c)).symm
  have hζ_fix : absGalHom σ₀ ζ = ζ ^ 1 := by
    rw [pow_one]
    exact absWildInertia_fixes_rootOfUnity p ℓ hpℓ n hζ.pow_eq_one σ₀ hσ₀
  have htw : ∀ z,
      Stacks.EtaleCohomology.rootsOfUnityPullbackMap.{u, u + 1, u + 1} g N 2
          (extRootsOfUnityAddEquiv f hζ hN0 2 z) =
        extRootsOfUnityAddEquiv f hζ hN0 2 (constantExtRestriction (ZMod N) g 2 z) := fun z => by
    have h := rootsOfUnityPullbackMap_extForgetSheafH hζ hN0 f f g (absGalHom σ₀) 1
      (baseGalIso_comp_str H σ₀) hζ_fix z
    rwa [Nat.cast_one, one_zsmul] at h
  have hdeg : ∀ L : Stacks.Picard.ofScheme (geomBaseChange H),
      Stacks.Picard.picardDegree f (IsCurve.topologicalKrullDim_eq_one (f := f)).le
          (Stacks.Picard.schemePullbackClassHom g L) =
        1 * Stacks.Picard.picardDegree f (IsCurve.topologicalKrullDim_eq_one (f := f)).le L := by
    intro L
    rw [one_mul]
    exact Stacks.Picard.picardDegree_schemePullbackClassHom_of_twist f _ g
      (σ₀ : k ≃ₐ[K] k).toRingEquiv (baseGalIso_comp_str H σ₀) L
  refine (geomBaseChangeWeilPairing_apply p ℓ H n _ _).trans ?_
  refine Eq.trans ?_ (geomBaseChangeWeilPairing_apply p ℓ H n a b).symm
  dsimp only
  have hcomp :
      (eX.symm (etaleH1AutOfIso (geomBaseChange H) (ZMod N) (baseGalIso H σ₀) b)).comp
        (eX.symm (etaleH1AutOfIso (geomBaseChange H) (ZMod N) (baseGalIso H σ₀) a))
        (rfl : 1 + 1 = 2) =
      constantExtRestriction (ZMod N) g 2 ((eX.symm b).comp (eX.symm a) (rfl : 1 + 1 = 2)) :=
    ((congrArg (fun z => z.comp
        (eX.symm (etaleH1AutOfIso (geomBaseChange H) (ZMod N) (baseGalIso H σ₀) a))
        (rfl : 1 + 1 = 2)) (heX_aut b)).trans
      (congrArg (fun z => (constantExtRestriction (ZMod N) g 1 (eX.symm b)).comp z
        (rfl : 1 + 1 = 2)) (heX_aut a))).trans
      (constantExtRestriction_comp (ZMod N) g (eX.symm b) (eX.symm a) (rfl : 1 + 1 = 2)).symm
  have hstep1 :
      Stacks.Kummer.smoothProperCurveTrace f hNk
        (extRootsOfUnityAddEquiv f hζ hN0 2
          ((eX.symm (etaleH1AutOfIso (geomBaseChange H) (ZMod N) (baseGalIso H σ₀) b)).comp
            (eX.symm (etaleH1AutOfIso (geomBaseChange H) (ZMod N) (baseGalIso H σ₀) a)) rfl)) =
      Stacks.Kummer.smoothProperCurveTrace f hNk
        (Stacks.EtaleCohomology.rootsOfUnityPullbackMap.{u, u + 1, u + 1} g N 2
          (extRootsOfUnityAddEquiv f hζ hN0 2 ((eX.symm b).comp (eX.symm a) rfl))) :=
    congrArg (Stacks.Kummer.smoothProperCurveTrace f hNk)
      ((congrArg (extRootsOfUnityAddEquiv f hζ hN0 2) hcomp).trans
        (htw ((eX.symm b).comp (eX.symm a) rfl)).symm)
  have htr := Stacks.Kummer.smoothProperCurveTrace_rootsOfUnityPullbackMap f f hNk hNk g 1 hdeg
    (extRootsOfUnityAddEquiv f hζ hN0 2 ((eX.symm b).comp (eX.symm a) rfl))
  rw [one_zsmul] at htr
  exact hstep1.trans htr

end GeomBaseChangeWeilPairing

end SimplyBranched.Conductors.DDMM
