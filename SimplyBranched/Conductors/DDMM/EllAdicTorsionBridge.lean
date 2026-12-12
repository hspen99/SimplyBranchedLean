/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ProEtaleComparison
public import SimplyBranched.Conductors.DDMM.ComponentTrace

/-!
# Unconditional `ℓ`-Adic Torsion Bridge (`elladicH1_torsion_bridge`)

Discharges the four mod-`ℓ^n` étale cohomology hypotheses of
`elladicH1_torsion_bridge_of_etaleH1_free` for any `SmoothCurve K` over a finite extension
`K / ℚ_[p]` (`p ≠ ℓ`):

1. Finiteness, freeness, and constant finrank `2 * g` of `etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))`
   follow directly from `etaleH1_linearEquiv_fin_two_mul_genus` on `geomBaseChangeSmoothCurve H`.
2. Surjectivity of `etaleH1Cast (geomBaseChange H) ℓ n : H¹(H_K̄, ℤ/ℓ^{n+1}) →+ H¹(H_K̄, ℤ/ℓ^n)`
   follows from the short exact sequence `0 → (ℤ/ℓ) → (ℤ/ℓ^{n+1}) → (ℤ/ℓ^n) → 0` of constant
   abelian étale sheaves, the vanishing `H³(H_K̄, ℤ/ℓ) = 0`, and the trace isomorphisms
   `H²(H_K̄, ℤ/m) ≃+ ℤ/m` (`m = ℓ, ℓ^n, ℓ^{n+1}`), which force `H²(H_K̄, ℤ/ℓ) → H²(H_K̄, ℤ/ℓ^{n+1})`
   to be injective by cardinality counting.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open Stacks.EtaleCohomology Stacks.Kummer

universe u

section Surjectivity

/-- Additive inclusion `ZMod ℓ →+ ZMod (ℓ ^ (n + 1))` given by multiplication by `ℓ ^ n`. -/
def zmodPowInclAddHom (ℓ n : ℕ) : ZMod ℓ →+ ZMod (ℓ ^ (n + 1)) :=
  ZMod.lift ℓ ⟨zmultiplesHom (ZMod (ℓ ^ (n + 1))) ((ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1))), by
    change (ℓ : ℤ) • ((ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1))) = 0
    rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]⟩

/-- Inclusion `ULift (ZMod ℓ) ⟶ ULift (ZMod (ℓ ^ (n + 1)))` given by multiplication by `ℓ ^ n`. -/
def zmodPowInclHom (ℓ n : ℕ) [Fact ℓ.Prime] :
    AddCommGrpCat.of (ULift.{u + 1, 0} (ZMod ℓ)) ⟶
      AddCommGrpCat.of (ULift.{u + 1, 0} (ZMod (ℓ ^ (n + 1)))) :=
  AddCommGrpCat.ofHom
    { toFun := fun x => ⟨zmodPowInclAddHom ℓ n x.down⟩
      map_zero' := ULift.ext (map_zero (zmodPowInclAddHom ℓ n))
      map_add' := fun a b => ULift.ext (map_add (zmodPowInclAddHom ℓ n) a.down b.down) }

lemma zmodPowInclHom_apply_natCast (ℓ n m : ℕ) [Fact ℓ.Prime] :
    (zmodPowInclHom.{u} ℓ n (ULift.up (m : ZMod ℓ))).down =
      ((ℓ ^ n * m : ℕ) : ZMod (ℓ ^ (n + 1))) := by
  rw [show (m : ZMod ℓ) = ((m : ℤ) : ZMod ℓ) from (Int.cast_natCast m).symm]
  change zmodPowInclAddHom ℓ n ((m : ℤ) : ZMod ℓ) = _
  dsimp only [zmodPowInclAddHom]
  rw [ZMod.lift_coe]
  change (m : ℤ) • ((ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1))) = _
  rw [natCast_zsmul, nsmul_eq_mul, Nat.cast_mul, mul_comm]

lemma zmodPowInclHom_comp_castHom (ℓ n : ℕ) [Fact ℓ.Prime] :
    zmodPowInclHom.{u} ℓ n ≫ zmodPowCastHom.{u} ℓ n = 0 := by
  have _ : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  apply ULift.ext
  have hx : x = ULift.up ((x.down.val : ℕ) : ZMod ℓ) := ULift.ext (ZMod.natCast_zmod_val _).symm
  rw [hx]
  change ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))
    (zmodPowInclHom.{u} ℓ n (ULift.up ((x.down.val : ℕ) : ZMod ℓ))).down = 0
  rw [zmodPowInclHom_apply_natCast, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

/-- The short complex `0 → ULift (ZMod ℓ) → ULift (ZMod (ℓ ^ (n + 1))) → ULift (ZMod (ℓ ^ n)) → 0`
in `AddCommGrpCat.{u + 1}`. -/
def zmodPowShortComplexAb (ℓ n : ℕ) [Fact ℓ.Prime] :
    ShortComplex AddCommGrpCat.{u + 1} :=
  ShortComplex.mk (zmodPowInclHom.{u} ℓ n) (zmodPowCastHom.{u} ℓ n)
    (zmodPowInclHom_comp_castHom ℓ n)

lemma zmodPowShortComplexAb_shortExact (ℓ n : ℕ) [Fact ℓ.Prime] :
    (zmodPowShortComplexAb.{u} ℓ n).ShortExact := by
  have hp : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have _ : NeZero ℓ := ⟨hp.ne'⟩
  have _ : NeZero (ℓ ^ n) := ⟨(pow_pos hp n).ne'⟩
  have _ : NeZero (ℓ ^ (n + 1)) := ⟨(pow_pos hp (n + 1)).ne'⟩
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ab_exact_iff]
    intro y hy
    have hy' : ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) y.down = 0 :=
      congrArg ULift.down hy
    have hdvd : ℓ ^ n ∣ y.down.val :=
      (ZMod.natCast_eq_zero_iff _ _).mp ((ZMod.natCast_val y.down).trans hy')
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨ULift.up (m : ZMod ℓ), ULift.ext ?_⟩
    change (zmodPowInclHom.{u} ℓ n (ULift.up (m : ZMod ℓ))).down = y.down
    rw [zmodPowInclHom_apply_natCast, ← hm, ZMod.natCast_zmod_val]
  · rw [AddCommGrpCat.mono_iff_injective]
    intro (x : ULift.{u + 1} (ZMod ℓ)) (y : ULift.{u + 1} (ZMod ℓ)) hxy
    change zmodPowInclHom.{u} ℓ n x = zmodPowInclHom.{u} ℓ n y at hxy
    have hdiff : zmodPowInclHom.{u} ℓ n (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hsub : x - y = ULift.up (((x - y).down.val : ℕ) : ZMod ℓ) :=
      ULift.ext (ZMod.natCast_zmod_val _).symm
    have h0 : ((ℓ ^ n * (x - y).down.val : ℕ) : ZMod (ℓ ^ (n + 1))) = 0 := by
      rw [← zmodPowInclHom_apply_natCast, ← hsub]
      exact congrArg ULift.down hdiff
    have hdvd1 : ℓ ^ (n + 1) ∣ ℓ ^ n * (x - y).down.val := (ZMod.natCast_eq_zero_iff _ _).mp h0
    rw [pow_succ] at hdvd1
    have hdvd2 : ℓ ∣ (x - y).down.val := (Nat.mul_dvd_mul_iff_left (pow_pos hp n)).mp hdvd1
    have hxy0 : x - y = 0 := by
      rw [hsub]
      exact ULift.ext ((ZMod.natCast_eq_zero_iff _ _).mpr hdvd2)
    exact sub_eq_zero.mp hxy0
  · rw [AddCommGrpCat.epi_iff_surjective]
    intro y
    obtain ⟨x, hx⟩ :=
      ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))) y.down
    exact ⟨ULift.up x, ULift.ext hx⟩

/-- For a smooth proper curve `f : C ⟶ Spec k` over an algebraically closed field `k` with
`ℓ` invertible in `k`, the reduction map `etaleH1Cast C ℓ n : H¹(C, ℤ/ℓ^{n+1}) →+ H¹(C, ℤ/ℓ^n)`
is surjective for every `n : ℕ`. -/
lemma etaleH1Cast_surjective {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsCurve k f] [Smooth f] [IsProper f]
    (ℓ n : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) :
    Function.Surjective (etaleH1Cast C ℓ n) := by
  let F := constantSheaf C.smallEtaleTopology AddCommGrpCat.{u + 1}
  have _ : PreservesFiniteLimits F :=
    comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)
  have _ : PreservesFiniteColimits F :=
    comp_preservesFiniteColimits (Functor.const _) (presheafToSheaf _ _)
  let S : ShortComplex (Sheaf C.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    (zmodPowShortComplexAb.{u} ℓ n).map F
  have hS : S.ShortExact := (zmodPowShortComplexAb_shortExact.{u} ℓ n).map_of_exact F
  have hcard2 : ∀ m : ℕ, IsUnit (m : k) →
      Nat.card (Sheaf.H.{u + 1} (etaleConstantSheaf.{u, 0} C (ZMod m)) 2) = m := by
    intro m hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    have _ : NeZero m := ⟨hm0⟩
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isUnit hm
    let e : Sheaf.H.{u + 1} (etaleConstantSheaf.{u, 0} C (ZMod m)) 2 ≃+ ZMod m :=
      (sheafHRootsOfUnityConstantAddEquiv f hζ hm0 2).trans
        (Stacks.Kummer.smoothProperCurveTrace f hm)
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  have hH3 : Subsingleton (Sheaf.H.{u + 1} S.X₁ 3) := by
    have hℓ0 : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isUnit hℓ
    have _ : Subsingleton (Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} C ℓ) 3) :=
      Stacks.Kummer.subsingleton_sheafH_rootsOfUnitySheaf_of_isCurve f hℓ 3 le_rfl
    exact (sheafHRootsOfUnityConstantAddEquiv f hζ hℓ0 3).injective.subsingleton
  have hℓ_n : IsUnit ((ℓ ^ n : ℕ) : k) := by exact_mod_cast hℓ.pow n
  have hℓ_n1 : IsUnit ((ℓ ^ (n + 1) : ℕ) : k) := by exact_mod_cast hℓ.pow (n + 1)
  have hc1 : Nat.card (Sheaf.H.{u + 1} S.X₁ 2) = ℓ := hcard2 ℓ hℓ
  have hc2 : Nat.card (Sheaf.H.{u + 1} S.X₂ 2) = ℓ ^ (n + 1) := hcard2 (ℓ ^ (n + 1)) hℓ_n1
  have hc3 : Nat.card (Sheaf.H.{u + 1} S.X₃ 2) = ℓ ^ n := hcard2 (ℓ ^ n) hℓ_n
  have hp : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have _ : Finite (Sheaf.H.{u + 1} S.X₁ 2) := Nat.finite_of_card_ne_zero (by rw [hc1]; exact hp.ne')
  have _ : Finite (Sheaf.H.{u + 1} S.X₂ 2) :=
    Nat.finite_of_card_ne_zero (by rw [hc2]; exact (pow_pos hp _).ne')
  have _ : Finite (Sheaf.H.{u + 1} S.X₃ 2) :=
    Nat.finite_of_card_ne_zero (by rw [hc3]; exact (pow_pos hp _).ne')
  let f2 : Sheaf.H.{u + 1} S.X₁ 2 →+ Sheaf.H.{u + 1} S.X₂ 2 := Sheaf.H.map.{u + 1} S.f 2
  let g2 : Sheaf.H.{u + 1} S.X₂ 2 →+ Sheaf.H.{u + 1} S.X₃ 2 := Sheaf.H.map.{u + 1} S.g 2
  have hg2_surj : Function.Surjective g2 := by
    intro y
    obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS y (show 2 + 1 = 3 from rfl)
      (@Subsingleton.elim _ hH3 _ _)
    exact ⟨x, (Sheaf.H.map_apply.{u + 1} S.g x).trans hx⟩
  have hker_eq : g2.ker = f2.range := by
    ext x
    constructor
    · intro hx
      have hx' : x.comp (Abelian.Ext.mk₀.{u + 1} S.g) (add_zero 2) = 0 :=
        (Sheaf.H.map_apply.{u + 1} S.g x).symm.trans hx
      obtain ⟨w, hw⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS x hx'
      exact ⟨w, (Sheaf.H.map_apply.{u + 1} S.f w).trans hw⟩
    · rintro ⟨w, rfl⟩
      change Sheaf.H.map.{u + 1} S.g 2 (Sheaf.H.map.{u + 1} S.f 2 w) = 0
      rw [← Sheaf.H.map_comp_apply, S.zero, Sheaf.H.map_apply, Abelian.Ext.mk₀_zero,
        Abelian.Ext.comp_zero]
  have hcard_g2 : Nat.card (Sheaf.H.{u + 1} S.X₂ 2) =
      Nat.card g2.ker * Nat.card (Sheaf.H.{u + 1} S.X₃ 2) := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g2.ker, mul_comm,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g2 hg2_surj).toEquiv]
  have hcard_f2_range : Nat.card f2.range = ℓ := by
    rw [← hker_eq]
    rw [hc2, hc3, pow_succ'] at hcard_g2
    exact mul_right_cancel₀ (pow_pos hp n).ne' hcard_g2.symm
  have hcard_f2_ker : Nat.card f2.ker = 1 := by
    have h1 : Nat.card (Sheaf.H.{u + 1} S.X₁ 2) = Nat.card f2.ker * Nat.card f2.range := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f2.ker, mul_comm,
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f2).toEquiv]
    rw [hc1, hcard_f2_range] at h1
    exact mul_right_cancel₀ hp.ne' (h1.symm.trans (one_mul ℓ).symm)
  have hf2_inj : Function.Injective f2 := by
    have hsub : Subsingleton f2.ker := Finite.card_le_one_iff_subsingleton.mp hcard_f2_ker.le
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨a, ha⟩ ⟨0, map_zero f2⟩)
  intro y
  let y' : Sheaf.H.{u + 1} S.X₃ 1 := y
  have hδ : y'.comp hS.extClass (show 1 + 1 = 2 from rfl) = 0 := by
    apply hf2_inj
    rw [map_zero]
    dsimp only [f2]
    rw [Sheaf.H.map_apply, Abelian.Ext.comp_assoc_of_third_deg_zero, hS.extClass_comp,
      Abelian.Ext.comp_zero]
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS y' (show 1 + 1 = 2 from rfl) hδ
  refine ⟨x, ?_⟩
  change Sheaf.H.map.{u + 1} S.g 1 x = y'
  exact (Sheaf.H.map_apply.{u + 1} S.g x).trans hx

end Surjectivity

/-! ## Unconditional `ℓ`-Adic Torsion Bridge -/

/-- **Unconditional `ℓ`-Adic Torsion Bridge**:
for any smooth proper geometrically connected curve `H` over a finite extension `K / ℚ_[p]` and
any prime `ℓ`, `elladicH1 H ℓ` is finite dimensional over `ℚ_[ℓ]`, its dimension matches the
common mod-`ℓ^n` `etaleH1` finrank, traces of `baseGalIso H σ` lift from mod-`ℓ^n` to `ℚ_[ℓ]`,
and trivial action mod-`ℓ^n` for all `n ≥ 1` implies trivial action on `elladicH1 H ℓ`. -/
theorem elladicH1_torsion_bridge (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (H : SmoothCurve K) :
    Module.Finite ℚ_[ℓ] (elladicH1 H ℓ) ∧
    (∀ (r : ℕ),
      (∀ (n : ℕ), 1 ≤ n →
        Module.Free (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) ∧
        Module.finrank (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) = r) →
      Module.finrank ℚ_[ℓ] (elladicH1 H ℓ) = r) ∧
    (∀ (σ : Field.absoluteGaloisGroup K) (t : ℤ),
      (∀ (n : ℕ), 1 ≤ n →
        LinearMap.trace (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n)))
          (etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H σ)) = (t : ZMod (ℓ ^ n))) →
      LinearMap.trace ℚ_[ℓ] (elladicH1 H ℓ) (elladicH1Rep H ℓ σ) = (t : ℚ_[ℓ])) ∧
    (∀ (σ : Field.absoluteGaloisGroup K),
      (∀ (n : ℕ), 1 ≤ n →
        etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H σ) = LinearMap.id) →
      elladicH1Rep H ℓ σ = 1) := by
  let k := AlgebraicClosure K
  let C : SmoothCurve k := geomBaseChangeSmoothCurve H
  have _ : IsCurve k C.str := smoothCurve_isCurve C
  have _ : Smooth C.str := SmoothOfRelativeDimension.smooth 1 C.str
  have _ : IsProper C.str := C.proper
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have _ : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have hℓ_unit : IsUnit (ℓ : k) :=
    Ne.isUnit (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  have heq_n : ∀ n : ℕ,
      Nonempty (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n)) ≃ₗ[ZMod (ℓ ^ n)]
        (Fin (2 * genus C.str) → ZMod (ℓ ^ n))) := fun n =>
    etaleH1_linearEquiv_fin_two_mul_genus C.str ℓ n hℓ_unit
  have hfin : ∀ n : ℕ, 1 ≤ n → Finite (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) := by
    intro n _
    obtain ⟨E⟩ := heq_n n
    have _ : NeZero (ℓ ^ n) := ⟨(pow_pos (Fact.out : ℓ.Prime).pos n).ne'⟩
    exact Finite.of_equiv _ E.toEquiv.symm
  have hfree : ∀ n : ℕ, 1 ≤ n →
      Module.Free (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) := by
    intro n _
    obtain ⟨E⟩ := heq_n n
    exact Module.Free.of_equiv E.symm
  have hrank_eq : ∀ n : ℕ, 1 ≤ n →
      Module.finrank (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) =
        2 * genus C.str := by
    intro n hn
    obtain ⟨E⟩ := heq_n n
    have hpow_gt : 1 < ℓ ^ n := one_lt_pow₀ (Fact.out : ℓ.Prime).one_lt (by omega)
    have _ : Nontrivial (ZMod (ℓ ^ n)) := ZMod.nontrivial_iff.mpr (by omega)
    rw [LinearEquiv.finrank_eq E, Module.finrank_fin_fun]
  have hrank : ∀ n : ℕ, 1 ≤ n →
      Module.finrank (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) =
        Module.finrank (ZMod ℓ) (etaleH1 (geomBaseChange H) (ZMod ℓ)) := by
    intro n hn
    have h1 : Module.finrank (ZMod ℓ) (etaleH1 (geomBaseChange H) (ZMod ℓ)) =
        2 * genus C.str := by
      have hgen : ∀ m : ℕ, m = ℓ ^ 1 →
          Module.finrank (ZMod m) (etaleH1 (geomBaseChange H) (ZMod m)) = 2 * genus C.str := by
        rintro _ rfl
        exact hrank_eq 1 le_rfl
      exact hgen ℓ (pow_one ℓ).symm
    rw [hrank_eq n hn, h1]
  have hsurj : ∀ n : ℕ, 1 ≤ n → Function.Surjective (etaleH1Cast (geomBaseChange H) ℓ n) :=
    fun n _ => etaleH1Cast_surjective C.str ℓ n hℓ_unit
  exact elladicH1_torsion_bridge_of_etaleH1_free p ℓ H hfin hfree hrank hsurj

end SimplyBranched.Conductors.DDMM
