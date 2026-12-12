/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.EtaleCohomologyDefs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Inverse Limit Algebra for Free `ℤ/ℓⁿ`-Module Towers

Proves `inverseLimit_zmodPow_free_algebra` (the pure commutative-algebra core of the
pro-étale to étale `H¹` bridge): for any `S : ZModPowTower ℓ` whose levels `S.M n` (`n ≥ 1`)
are finite free `ZMod (ℓ ^ n)`-modules of constant rank `r` with surjective transition maps
`S.π n`, the inverse limit `S.lim` is finite free over `ℤ_[ℓ]` of rank `r`, its base change
`ℚ_[ℓ] ⊗[ℤ_[ℓ]] S.lim` has `ℚ_[ℓ]`-dimension `r`, and traces / identity of compatible
endomorphisms pass to `ℚ_[ℓ] ⊗[ℤ_[ℓ]] S.lim`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open scoped TensorProduct

universe v

section Helpers

private lemma subsingleton_of_zmod_one {M : Type*} [AddCommGroup M] [Module (ZMod 1) M] :
    Subsingleton M := by
  refine ⟨fun x y => ?_⟩
  have h10 : (1 : ZMod 1) = 0 := Subsingleton.elim 1 0
  have hx : x = 0 := by
    calc x = (1 : ZMod 1) • x := (one_smul _ x).symm
      _ = (0 : ZMod 1) • x := by rw [h10]
      _ = 0 := zero_smul _ x
  have hy : y = 0 := by
    calc y = (1 : ZMod 1) • y := (one_smul _ y).symm
      _ = (0 : ZMod 1) • y := by rw [h10]
      _ = 0 := zero_smul _ y
  exact hx.trans hy.symm

private lemma subsingleton_zmod_pow_zero (ℓ : ℕ) : Subsingleton (ZMod (ℓ ^ 0)) := by
  rw [pow_zero]
  infer_instance

private lemma natCard_free_zmodPow {ℓ n r : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n)
    {M : Type*} [AddCommGroup M] [Module (ZMod (ℓ ^ n)) M]
    [Finite M] [Module.Free (ZMod (ℓ ^ n)) M] (hr : Module.finrank (ZMod (ℓ ^ n)) M = r) :
    Nat.card M = (ℓ ^ n) ^ r := by
  have hp : 1 < ℓ := (Fact.out : Nat.Prime ℓ).one_lt
  have hpow : 1 < ℓ ^ n := one_lt_pow₀ hp (by omega)
  have _ : Nontrivial (ZMod (ℓ ^ n)) := ZMod.nontrivial_iff.mpr (by omega)
  have _ : NeZero (ℓ ^ n) := ⟨by omega⟩
  let b := Module.finBasisOfFinrankEq (ZMod (ℓ ^ n)) M hr
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

private lemma zmodPow_smul_range_card {ℓ n : ℕ} [Fact ℓ.Prime] :
    Nat.card (Set.range fun x : ZMod (ℓ ^ (n + 1)) => (ℓ ^ n : ZMod (ℓ ^ (n + 1))) * x) = ℓ := by
  have hp : 0 < ℓ := (Fact.out : Nat.Prime ℓ).pos
  have hpos : 0 < ℓ ^ (n + 1) := pow_pos hp (n + 1)
  have _ : NeZero (ℓ ^ (n + 1)) := ⟨hpos.ne'⟩
  have _ : NeZero ℓ := ⟨hp.ne'⟩
  let g : ZMod ℓ → Set.range (fun x : ZMod (ℓ ^ (n + 1)) =>
      (ℓ ^ n : ZMod (ℓ ^ (n + 1))) * x) :=
    fun a => ⟨(ℓ ^ n : ZMod (ℓ ^ (n + 1))) * (a.val : ZMod (ℓ ^ (n + 1))), ⟨a.val, rfl⟩⟩
  have hg_bij : Function.Bijective g := by
    constructor
    · intro a b hab
      have hval := congrArg Subtype.val hab
      dsimp only [g] at hval
      rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul] at hval
      have hdvd : ℓ ^ (n + 1) ∣ ℓ ^ n * a.val - ℓ ^ n * b.val ∨
          ℓ ^ (n + 1) ∣ ℓ ^ n * b.val - ℓ ^ n * a.val := by
        have hmod : (ℓ ^ n * a.val : ℕ) ≡ (ℓ ^ n * b.val : ℕ) [MOD ℓ ^ (n + 1)] :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mp hval
        rcases le_total a.val b.val with hle | hle
        · right
          have h1 : ℓ ^ n * a.val ≤ ℓ ^ n * b.val := Nat.mul_le_mul_left _ hle
          exact (Nat.modEq_iff_dvd' h1).mp hmod
        · left
          have h1 : ℓ ^ n * b.val ≤ ℓ ^ n * a.val := Nat.mul_le_mul_left _ hle
          exact (Nat.modEq_iff_dvd' h1).mp hmod.symm
      have ha_lt : a.val < ℓ := a.val_lt
      have hb_lt : b.val < ℓ := b.val_lt
      have heq_val : a.val = b.val := by
        rcases hdvd with h | h
        · rw [← Nat.mul_sub_left_distrib, pow_succ] at h
          have h' : ℓ ∣ a.val - b.val := (Nat.mul_dvd_mul_iff_left (pow_pos hp n)).mp h
          rcases eq_or_ne (a.val - b.val) 0 with h0 | hne
          · have hmod' : (ℓ ^ n * b.val : ℕ) ≡ (ℓ ^ n * a.val : ℕ) [MOD ℓ ^ (n + 1)] :=
              ((ZMod.natCast_eq_natCast_iff _ _ _).mp hval).symm
            have hle : a.val ≤ b.val := by omega
            have h1 : ℓ ^ n * a.val ≤ ℓ ^ n * b.val := Nat.mul_le_mul_left _ hle
            have h2 := (Nat.modEq_iff_dvd' h1).mp hmod'.symm
            rw [← Nat.mul_sub_left_distrib, pow_succ] at h2
            have h3 : ℓ ∣ b.val - a.val := (Nat.mul_dvd_mul_iff_left (pow_pos hp n)).mp h2
            have hlt : b.val - a.val < ℓ := by omega
            have h0' : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt h3 hlt
            omega
          · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h') (by omega)
        · rw [← Nat.mul_sub_left_distrib, pow_succ] at h
          have h' : ℓ ∣ b.val - a.val := (Nat.mul_dvd_mul_iff_left (pow_pos hp n)).mp h
          rcases eq_or_ne (b.val - a.val) 0 with h0 | hne
          · have hmod' : (ℓ ^ n * a.val : ℕ) ≡ (ℓ ^ n * b.val : ℕ) [MOD ℓ ^ (n + 1)] :=
              (ZMod.natCast_eq_natCast_iff _ _ _).mp hval
            have hle : b.val ≤ a.val := by omega
            have h1 : ℓ ^ n * b.val ≤ ℓ ^ n * a.val := Nat.mul_le_mul_left _ hle
            have h2 := (Nat.modEq_iff_dvd' h1).mp hmod'.symm
            rw [← Nat.mul_sub_left_distrib, pow_succ] at h2
            have h3 : ℓ ∣ a.val - b.val := (Nat.mul_dvd_mul_iff_left (pow_pos hp n)).mp h2
            have hlt : a.val - b.val < ℓ := by omega
            have h0' : a.val - b.val = 0 := Nat.eq_zero_of_dvd_of_lt h3 hlt
            omega
          · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h') (by omega)
      exact ZMod.val_injective ℓ heq_val
    · rintro ⟨_, ⟨x, rfl⟩⟩
      refine ⟨(x.val : ZMod ℓ), Subtype.ext ?_⟩
      dsimp only [g]
      have hx : ((x.val : ZMod ℓ).val : ℕ) = x.val % ℓ := ZMod.val_natCast ℓ x.val
      have hdiv : x.val = ℓ * (x.val / ℓ) + x.val % ℓ := (Nat.div_add_mod x.val ℓ).symm
      rw [hx]
      conv_rhs => rw [← ZMod.natCast_zmod_val x, hdiv]
      rw [Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc, ← pow_succ]
      have h0 : ((ℓ : ZMod (ℓ ^ (n + 1))) ^ (n + 1)) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [h0, zero_mul, zero_add]
  rw [← Nat.card_congr (Equiv.ofBijective g hg_bij), Nat.card_zmod]

private lemma ker_pi_eq_pow_smul (ℓ : ℕ) [Fact ℓ.Prime] (S : ZModPowTower.{v} ℓ) (r : ℕ)
    (hfin : ∀ n : ℕ, 1 ≤ n → Finite (S.M n))
    (hfree : ∀ n : ℕ, 1 ≤ n → Module.Free (ZMod (ℓ ^ n)) (S.M n))
    (hrank : ∀ n : ℕ, 1 ≤ n → Module.finrank (ZMod (ℓ ^ n)) (S.M n) = r)
    (hsurj : ∀ n : ℕ, 1 ≤ n → Function.Surjective (S.π n))
    (n : ℕ) (hn : 1 ≤ n) (y : S.M (n + 1)) :
    S.π n y = 0 ↔ ∃ w : S.M (n + 1), ((ℓ : ZMod (ℓ ^ (n + 1))) ^ n) • w = y := by
  have hp : 1 < ℓ := (Fact.out : Nat.Prime ℓ).one_lt
  have _ : Finite (S.M n) := hfin n hn
  have _ : Finite (S.M (n + 1)) := hfin (n + 1) (by omega)
  have _ : Module.Free (ZMod (ℓ ^ n)) (S.M n) := hfree n hn
  have _ : Module.Free (ZMod (ℓ ^ (n + 1))) (S.M (n + 1)) := hfree (n + 1) (by omega)
  have hcast0 : ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))
      ((ℓ : ZMod (ℓ ^ (n + 1))) ^ n) = 0 := by
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  let mulL : S.M (n + 1) →+ S.M (n + 1) :=
    { toFun := fun w => ((ℓ : ZMod (ℓ ^ (n + 1))) ^ n) • w
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  have hle : mulL.range ≤ (S.π n).ker := by
    rintro _ ⟨w, rfl⟩
    change S.π n (((ℓ : ZMod (ℓ ^ (n + 1))) ^ n) • w) = 0
    rw [S.π_smul, hcast0, zero_smul]
  have hcard_n : Nat.card (S.M n) = (ℓ ^ n) ^ r := natCard_free_zmodPow hn (hrank n hn)
  have hcard_succ : Nat.card (S.M (n + 1)) = (ℓ ^ (n + 1)) ^ r :=
    natCard_free_zmodPow (by omega) (hrank (n + 1) (by omega))
  have hcard_ker : Nat.card (S.π n).ker = ℓ ^ r := by
    have hq := Nat.card_congr
      (QuotientAddGroup.quotientKerEquivOfSurjective (S.π n) (hsurj n hn)).toEquiv
    have hmul : Nat.card (S.M (n + 1)) = Nat.card (S.M n) * Nat.card (S.π n).ker := by
      have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (S.π n).ker
      rw [hq] at h1
      exact h1
    rw [hcard_succ, hcard_n] at hmul
    have hpow_eq : (ℓ ^ (n + 1)) ^ r = (ℓ ^ n) ^ r * ℓ ^ r := by
      rw [pow_succ, mul_pow]
    rw [hpow_eq] at hmul
    exact (Nat.mul_right_inj (pow_pos (pow_pos (by omega) n) r).ne').mp hmul.symm
  have hcard_range : Nat.card mulL.range = ℓ ^ r := by
    have _ : Nontrivial (ZMod (ℓ ^ (n + 1))) :=
      ZMod.nontrivial_iff.mpr (one_lt_pow₀ hp (by omega)).ne'
    let b := Module.finBasisOfFinrankEq (ZMod (ℓ ^ (n + 1))) (S.M (n + 1)) (hrank (n + 1) (by omega))
    let T := Set.range fun x : ZMod (ℓ ^ (n + 1)) => (ℓ ^ n : ZMod (ℓ ^ (n + 1))) * x
    let e : mulL.range ≃ (Fin r → T) :=
      { toFun := fun z i =>
          ⟨b.equivFun z.1 i, by
            obtain ⟨w, hw⟩ := z.2
            refine ⟨b.equivFun w i, ?_⟩
            rw [← hw]
            change ((ℓ : ZMod (ℓ ^ (n + 1))) ^ n) * b.equivFun w i =
              b.equivFun (((ℓ : ZMod (ℓ ^ (n + 1))) ^ n) • w) i
            rw [map_smul, Pi.smul_apply, smul_eq_mul]⟩
        invFun := fun f =>
          ⟨b.equivFun.symm (fun i => (f i).1), by
            have hmem : ∀ i : Fin r, ∃ a : ZMod (ℓ ^ (n + 1)),
                (ℓ ^ n : ZMod (ℓ ^ (n + 1))) * a = (f i).1 := fun i => (f i).2
            refine ⟨b.equivFun.symm (fun i => (hmem i).choose), ?_⟩
            dsimp only [mulL, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            apply b.equivFun.injective
            funext i
            rw [map_smul, b.equivFun.apply_symm_apply, b.equivFun.apply_symm_apply,
              Pi.smul_apply, smul_eq_mul]
            exact (hmem i).choose_spec⟩
        left_inv := fun z => Subtype.ext (by
          change b.equivFun.symm (b.equivFun z.1) = z.1
          exact b.equivFun.symm_apply_apply z.1)
        right_inv := fun f => funext fun i => Subtype.ext (by
          change b.equivFun (b.equivFun.symm (fun j => (f j).1)) i = (f i).1
          rw [b.equivFun.apply_symm_apply]) }
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, zmodPow_smul_range_card]
  have heq : mulL.range = (S.π n).ker := by
    have hsub : (mulL.range : Set (S.M (n + 1))) ⊆ ((S.π n).ker : Set (S.M (n + 1))) := hle
    have hset : (mulL.range : Set (S.M (n + 1))) = ((S.π n).ker : Set (S.M (n + 1))) :=
      Set.eq_of_subset_of_ncard_le hsub (by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        change Nat.card (S.π n).ker ≤ Nat.card mulL.range
        exact (hcard_ker.trans hcard_range.symm).le)
    exact SetLike.coe_injective hset
  constructor
  · intro hy
    have hmem : y ∈ mulL.range := heq.symm ▸ hy
    exact hmem
  · rintro ⟨w, rfl⟩
    exact hle ⟨w, rfl⟩

/-- Construct a `p`-adic integer from a compatible sequence `c : ∀ n, ZMod (ℓ ^ n)`. -/
private lemma padicIntOfCompat_dvd {ℓ : ℕ} [Fact ℓ.Prime]
    (c : ∀ n : ℕ, ZMod (ℓ ^ n))
    (hc : ∀ n : ℕ, ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (c (n + 1)) = c n)
    (i : ℕ) :
    (ℓ : ℤ) ^ i ∣ ((c (i + 1)).val : ℤ) - ((c i).val : ℤ) := by
  have hpos : 0 < ℓ ^ i := pow_pos (Fact.out : Nat.Prime ℓ).pos i
  have _ : NeZero (ℓ ^ i) := ⟨hpos.ne'⟩
  have hcast : (((c (i + 1)).val : ℤ) : ZMod (ℓ ^ i)) = (((c i).val : ℤ) : ZMod (ℓ ^ i)) := by
    have h1 := hc i
    have h2 : (c (i + 1) : ZMod (ℓ ^ (i + 1))) = ((c (i + 1)).val : ZMod (ℓ ^ (i + 1))) :=
      (ZMod.natCast_zmod_val _).symm
    rw [h2, map_natCast] at h1
    rw [Int.cast_natCast, Int.cast_natCast, h1, ZMod.natCast_zmod_val]
  rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hcast, sub_self]

private def padicIntOfCompat {ℓ : ℕ} [Fact ℓ.Prime]
    (c : ∀ n : ℕ, ZMod (ℓ ^ n))
    (hc : ∀ n : ℕ, ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (c (n + 1)) = c n) :
    ℤ_[ℓ] :=
  PadicInt.ofIntSeq (fun n => ((c n).val : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n => ((c n).val : ℤ)) ℓ
      (padicIntOfCompat_dvd c hc))

private lemma toZModPow_padicIntOfCompat {ℓ : ℕ} [Fact ℓ.Prime]
    (c : ∀ n : ℕ, ZMod (ℓ ^ n))
    (hc : ∀ n : ℕ, ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (c (n + 1)) = c n)
    (n : ℕ) :
    PadicInt.toZModPow n (padicIntOfCompat c hc) = c n := by
  have _ : NeZero (ℓ ^ n) := ⟨(pow_pos (Fact.out : Nat.Prime ℓ).pos n).ne'⟩
  dsimp only [padicIntOfCompat]
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ (padicIntOfCompat_dvd c hc),
    Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma zmodPowTower_compat_equiv (ℓ : ℕ) [Fact ℓ.Prime]
    (S : ZModPowTower.{v} ℓ) (r : ℕ)
    (hfin : ∀ n : ℕ, 1 ≤ n → Finite (S.M n))
    (hfree : ∀ n : ℕ, 1 ≤ n → Module.Free (ZMod (ℓ ^ n)) (S.M n))
    (hrank : ∀ n : ℕ, 1 ≤ n → Module.finrank (ZMod (ℓ ^ n)) (S.M n) = r)
    (hsurj : ∀ n : ℕ, 1 ≤ n → Function.Surjective (S.π n)) :
    ∃ (Ψ : (Fin r → ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] S.lim)
      (eΦ : ∀ n : ℕ, 1 ≤ n → (Fin r → ZMod (ℓ ^ n)) ≃ₗ[ZMod (ℓ ^ n)] S.M n),
      ∀ (n : ℕ) (hn : 1 ≤ n) (c : Fin r → ℤ_[ℓ]),
        (Ψ c).1 n = eΦ n hn (fun i => PadicInt.toZModPow n (c i)) := by
  have hp : 1 < ℓ := (Fact.out : Nat.Prime ℓ).one_lt
  have hsub0 : Subsingleton (S.M 0) := by
    have : Module (ZMod 1) (S.M 0) := by
      have h0 : ℓ ^ 0 = 1 := pow_zero ℓ
      exact h0 ▸ S.module 0
    exact @subsingleton_of_zmod_one (S.M 0) (S.addCommGroup 0) this
  have _ : Finite (S.M 1) := hfin 1 le_rfl
  have _ : Module.Free (ZMod (ℓ ^ 1)) (S.M 1) := hfree 1 le_rfl
  have _ : Nontrivial (ZMod (ℓ ^ 1)) := ZMod.nontrivial_iff.mpr (by rw [pow_one]; omega)
  let b1 : Module.Basis (Fin r) (ZMod (ℓ ^ 1)) (S.M 1) :=
    Module.finBasisOfFinrankEq (ZMod (ℓ ^ 1)) (S.M 1) (hrank 1 le_rfl)
  -- Lift each basis vector `b1 i` inductively along `hsurj` to an element `e i : S.lim`.
  let liftSeq : Fin r → ∀ n : ℕ, S.M n := fun i n =>
    Nat.rec (0 : S.M 0) (fun m prev =>
      match m with
      | 0 => b1 i
      | k + 1 => (hsurj (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) prev).choose) n
  have hlift_compat : ∀ (i : Fin r) (n : ℕ), S.π n (liftSeq i (n + 1)) = liftSeq i n := by
    intro i n
    cases n with
    | zero => exact @Subsingleton.elim _ hsub0 _ _
    | succ k =>
      exact (hsurj (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (liftSeq i (k + 1))).choose_spec
  let e : Fin r → S.lim := fun i => ⟨liftSeq i, hlift_compat i⟩
  -- For each `n`, define the `ZMod (ℓ ^ n)`-linear map `Φ n : (Fin r → ZMod (ℓ ^ n)) →ₗ S.M n`.
  let Φ : ∀ n : ℕ, (Fin r → ZMod (ℓ ^ n)) →ₗ[ZMod (ℓ ^ n)] S.M n := fun n =>
    { toFun := fun c => ∑ i : Fin r, c i • (e i).1 n
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, mul_smul] }
  have hΦ_compat : ∀ (n : ℕ) (c : Fin r → ZMod (ℓ ^ (n + 1))),
      S.π n (Φ (n + 1) c) =
        Φ n (fun i => ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (c i)) := by
    intro n c
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [S.π_smul, (e i).2 n]
  -- Prove `Φ n` is surjective for all `n ≥ 1` by induction on `n`.
  have hΦ_surj : ∀ n : ℕ, 1 ≤ n → Function.Surjective (Φ n) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        intro y
        refine ⟨b1.equivFun y, ?_⟩
        dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, e, liftSeq]
        exact b1.sum_repr y
      | succ k =>
        have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        have hih := ih hk
        intro y
        obtain ⟨c, hc⟩ := hih (S.π (k + 1) y)
        let c' : Fin r → ZMod (ℓ ^ (k + 2)) := fun i => ((c i).val : ZMod (ℓ ^ (k + 2)))
        have hc'_cast : ∀ i, ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (k + 1)))
            (ZMod (ℓ ^ (k + 1))) (c' i) = c i := by
          intro i
          have _ : NeZero (ℓ ^ (k + 1)) := ⟨(pow_pos (Fact.out : Nat.Prime ℓ).pos _).ne'⟩
          dsimp only [c']
          rw [map_natCast, ZMod.natCast_zmod_val]
        have hker1 : S.π (k + 1) (y - Φ (k + 2) c') = 0 := by
          rw [map_sub, hΦ_compat, show (fun i => ZMod.castHom _ _ (c' i)) = c from funext hc'_cast,
            hc, sub_self]
        obtain ⟨w, hw⟩ := (ker_pi_eq_pow_smul ℓ S r hfin hfree hrank hsurj (k + 1) hk _).mp hker1
        obtain ⟨d, hd⟩ := hih (S.π (k + 1) w)
        let d' : Fin r → ZMod (ℓ ^ (k + 2)) := fun i => ((d i).val : ZMod (ℓ ^ (k + 2)))
        have hd'_cast : ∀ i, ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (k + 1)))
            (ZMod (ℓ ^ (k + 1))) (d' i) = d i := by
          intro i
          have _ : NeZero (ℓ ^ (k + 1)) := ⟨(pow_pos (Fact.out : Nat.Prime ℓ).pos _).ne'⟩
          dsimp only [d']
          rw [map_natCast, ZMod.natCast_zmod_val]
        have hker2 : S.π (k + 1) (w - Φ (k + 2) d') = 0 := by
          rw [map_sub, hΦ_compat, show (fun i => ZMod.castHom _ _ (d' i)) = d from funext hd'_cast,
            hd, sub_self]
        obtain ⟨u, hu⟩ := (ker_pi_eq_pow_smul ℓ S r hfin hfree hrank hsurj (k + 1) hk _).mp hker2
        have hsq0 : ((ℓ : ZMod (ℓ ^ (k + 2))) ^ (k + 1)) * ((ℓ : ZMod (ℓ ^ (k + 2))) ^ (k + 1)) = 0 := by
          rw [← pow_add, ← Nat.cast_pow]
          have hdvd : ℓ ^ (k + 2) ∣ ℓ ^ ((k + 1) + (k + 1)) := pow_dvd_pow ℓ (by omega)
          exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        have hw_eq : w = Φ (k + 2) d' + ((ℓ : ZMod (ℓ ^ (k + 2))) ^ (k + 1)) • u :=
          eq_add_of_sub_eq' hu.symm
        refine ⟨c' + ((ℓ : ZMod (ℓ ^ (k + 2))) ^ (k + 1)) • d', ?_⟩
        rw [map_add, map_smul]
        have hy_eq : y = Φ (k + 2) c' + ((ℓ : ZMod (ℓ ^ (k + 2))) ^ (k + 1)) • w :=
          eq_add_of_sub_eq' hw.symm
        rw [hy_eq, hw_eq, smul_add, smul_smul, hsq0, zero_smul, add_zero]
  -- Since `Φ n` is a surjection between finite types of equal cardinality `(ℓ ^ n) ^ r`, it is bijective.
  have hΦ_bij : ∀ n : ℕ, 1 ≤ n → Function.Bijective (Φ n) := by
    intro n hn
    have _ : Finite (S.M n) := hfin n hn
    have _ : Module.Free (ZMod (ℓ ^ n)) (S.M n) := hfree n hn
    have _ : NeZero (ℓ ^ n) := ⟨(pow_pos (Fact.out : Nat.Prime ℓ).pos n).ne'⟩
    have hcard_dom : Nat.card (Fin r → ZMod (ℓ ^ n)) = (ℓ ^ n) ^ r := by
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    have hcard_cod : Nat.card (S.M n) = (ℓ ^ n) ^ r := natCard_free_zmodPow hn (hrank n hn)
    let _ : Fintype (S.M n) := Fintype.ofFinite (S.M n)
    have hcard_eq : Fintype.card (Fin r → ZMod (ℓ ^ n)) = Fintype.card (S.M n) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_dom, hcard_cod]
    exact (Fintype.bijective_iff_surjective_and_card (Φ n)).mpr ⟨hΦ_surj n hn, hcard_eq⟩
  let eΦ : ∀ n : ℕ, 1 ≤ n → (Fin r → ZMod (ℓ ^ n)) ≃ₗ[ZMod (ℓ ^ n)] S.M n :=
    fun n hn => LinearEquiv.ofBijective (Φ n) (hΦ_bij n hn)
  -- Assemble the `ℤ_[ℓ]`-linear equivalence `Ψ : (Fin r → ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] S.lim`.
  let Ψhom : (Fin r → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] S.lim :=
    { toFun := fun c =>
        ⟨fun n => Φ n (fun i => PadicInt.toZModPow n (c i)), fun n => by
          rw [hΦ_compat]
          congr 1
          funext i
          exact congrArg (fun f : ℤ_[ℓ] →+* ZMod (ℓ ^ n) => f (c i))
            (PadicInt.zmod_cast_comp_toZModPow n (n + 1) (Nat.le_succ n))⟩
      map_add' := fun c d => Subtype.ext (funext fun n => by
        change Φ n (fun i => PadicInt.toZModPow n (c i + d i)) =
          Φ n (fun i => PadicInt.toZModPow n (c i)) + Φ n (fun i => PadicInt.toZModPow n (d i))
        rw [← map_add]; congr 1; funext i; exact map_add _ _ _)
      map_smul' := fun a c => Subtype.ext (funext fun n => by
        change Φ n (fun i => PadicInt.toZModPow n (a * c i)) =
          (PadicInt.toZModPow n a) • Φ n (fun i => PadicInt.toZModPow n (c i))
        rw [← map_smul]; congr 1; funext i; exact map_mul _ _ _) }
  have hΨ_bij : Function.Bijective Ψhom := by
    constructor
    · intro c d hcd
      funext i
      apply PadicInt.ext_of_toZModPow.mp
      intro n
      cases n with
      | zero => exact @Subsingleton.elim _ (subsingleton_zmod_pow_zero ℓ) _ _
      | succ k =>
        have h1 : Φ (k + 1) (fun j => PadicInt.toZModPow (k + 1) (c j)) =
            Φ (k + 1) (fun j => PadicInt.toZModPow (k + 1) (d j)) :=
          congrArg (fun x : S.lim => x.1 (k + 1)) hcd
        exact congrFun ((hΦ_bij (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).1 h1) i
    · intro x
      let coord : ∀ n : ℕ, Fin r → ZMod (ℓ ^ n) := fun n =>
        match n with
        | 0 => fun _ => 0
        | k + 1 => (eΦ (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).symm (x.1 (k + 1))
      have hcoord_compat : ∀ (i : Fin r) (n : ℕ),
          ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (coord (n + 1) i) =
            coord n i := by
        intro i n
        cases n with
        | zero => exact @Subsingleton.elim _ (subsingleton_zmod_pow_zero ℓ) _ _
        | succ k =>
          have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
          have h1 : Φ (k + 1) (fun j =>
                ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (k + 1))) (ZMod (ℓ ^ (k + 1)))
                  (coord (k + 2) j)) =
              Φ (k + 1) (coord (k + 1)) := by
            rw [← hΦ_compat]
            have hL : Φ (k + 2) (coord (k + 2)) = x.1 (k + 2) :=
              (eΦ (k + 2) (by omega)).apply_symm_apply (x.1 (k + 2))
            have hR : Φ (k + 1) (coord (k + 1)) = x.1 (k + 1) :=
              (eΦ (k + 1) hk).apply_symm_apply (x.1 (k + 1))
            rw [hL, hR, x.2 (k + 1)]
          exact congrFun ((hΦ_bij (k + 1) hk).1 h1) i
      refine ⟨fun i => padicIntOfCompat (fun n => coord n i) (hcoord_compat i), ?_⟩
      apply Subtype.ext
      funext n
      cases n with
      | zero => exact @Subsingleton.elim _ hsub0 _ _
      | succ k =>
        change Φ (k + 1) (fun i =>
            PadicInt.toZModPow (k + 1) (padicIntOfCompat (fun m => coord m i) (hcoord_compat i))) =
          x.1 (k + 1)
        simp only [toZModPow_padicIntOfCompat]
        exact (eΦ (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).apply_symm_apply (x.1 (k + 1))
  let Ψ : (Fin r → ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] S.lim := LinearEquiv.ofBijective Ψhom hΨ_bij
  exact ⟨Ψ, eΦ, fun _ _ _ => rfl⟩

private lemma zmodPowTower_trace_eq (ℓ : ℕ) [Fact ℓ.Prime]
    (S : ZModPowTower.{v} ℓ) (r : ℕ)
    (Ψ : (Fin r → ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] S.lim)
    (eΦ : ∀ n : ℕ, 1 ≤ n → (Fin r → ZMod (ℓ ^ n)) ≃ₗ[ZMod (ℓ ^ n)] S.M n)
    (hΨΦ : ∀ (n : ℕ) (hn : 1 ≤ n) (c : Fin r → ℤ_[ℓ]),
      (Ψ c).1 n = eΦ n hn (fun i => PadicInt.toZModPow n (c i)))
    (φ : S.lim →ₗ[ℤ_[ℓ]] S.lim)
    (φ_n : ∀ n : ℕ, S.M n →ₗ[ZMod (ℓ ^ n)] S.M n)
    (hcompat : ∀ (n : ℕ) (x : S.lim), (φ x).1 n = φ_n n (x.1 n))
    (z : ℤ)
    (htr : ∀ n : ℕ, 1 ≤ n →
      LinearMap.trace (ZMod (ℓ ^ n)) (S.M n) (φ_n n) = (z : ZMod (ℓ ^ n))) :
    LinearMap.trace ℚ_[ℓ] (TensorProduct ℤ_[ℓ] ℚ_[ℓ] S.lim)
      (LinearMap.baseChange ℚ_[ℓ] φ) = (z : ℚ_[ℓ]) := by
  have _ : Module.Free ℤ_[ℓ] S.lim := Module.Free.of_equiv Ψ
  have _ : Module.Finite ℤ_[ℓ] S.lim := Module.Finite.equiv Ψ
  let bLim : Module.Basis (Fin r) ℤ_[ℓ] S.lim := (Pi.basisFun ℤ_[ℓ] (Fin r)).map Ψ
  have htr_Zp : LinearMap.trace ℤ_[ℓ] S.lim φ = (z : ℤ_[ℓ]) := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    cases n with
    | zero => exact @Subsingleton.elim _ (subsingleton_zmod_pow_zero ℓ) _ _
    | succ k =>
      have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      let bn : Module.Basis (Fin r) (ZMod (ℓ ^ (k + 1))) (S.M (k + 1)) :=
        (Pi.basisFun (ZMod (ℓ ^ (k + 1))) (Fin r)).map (eΦ (k + 1) hk)
      have hbLim_eq : ∀ j : Fin r, (bLim j).1 (k + 1) = bn j := by
        intro j
        dsimp only [bLim, bn]
        rw [Module.Basis.map_apply, Module.Basis.map_apply, Pi.basisFun_apply, Pi.basisFun_apply,
          hΨΦ (k + 1) hk]
        congr 1
        funext t
        by_cases ht : t = j
        · subst ht
          rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
        · rw [Pi.single_eq_of_ne ht, Pi.single_eq_of_ne ht, map_zero]
      have hmat : ∀ i j : Fin r,
          PadicInt.toZModPow (k + 1) (LinearMap.toMatrix bLim bLim φ i j) =
            LinearMap.toMatrix bn bn (φ_n (k + 1)) i j := by
        intro i j
        let c : Fin r → ℤ_[ℓ] := Ψ.symm (φ (bLim j))
        have hL : LinearMap.toMatrix bLim bLim φ i j = c i := by
          rw [LinearMap.toMatrix_apply]
          change ((Pi.basisFun ℤ_[ℓ] (Fin r)).map Ψ).repr (φ (bLim j)) i = Ψ.symm (φ (bLim j)) i
          rw [Module.Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr]
        have hstep : φ_n (k + 1) (bn j) =
            eΦ (k + 1) hk (fun t => PadicInt.toZModPow (k + 1) (c t)) := by
          rw [← hbLim_eq j, ← hcompat (k + 1) (bLim j), ← hΨΦ (k + 1) hk c]
          dsimp only [c]
          rw [Ψ.apply_symm_apply]
        have hR : LinearMap.toMatrix bn bn (φ_n (k + 1)) i j =
            PadicInt.toZModPow (k + 1) (c i) := by
          rw [LinearMap.toMatrix_apply, hstep]
          change ((Pi.basisFun (ZMod (ℓ ^ (k + 1))) (Fin r)).map (eΦ (k + 1) hk)).repr
              (eΦ (k + 1) hk (fun t => PadicInt.toZModPow (k + 1) (c t))) i =
            PadicInt.toZModPow (k + 1) (c i)
          rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
            Pi.basisFun_repr]
        rw [hL, hR]
      have htr_k : Matrix.trace (LinearMap.toMatrix bn bn (φ_n (k + 1))) =
          (z : ZMod (ℓ ^ (k + 1))) := by
        rw [← LinearMap.trace_eq_matrix_trace (ZMod (ℓ ^ (k + 1))) bn (φ_n (k + 1))]
        exact htr (k + 1) hk
      rw [LinearMap.trace_eq_matrix_trace ℤ_[ℓ] bLim φ, Matrix.trace, map_sum, map_intCast,
        ← htr_k, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.diag_apply]
      exact hmat i i
  rw [LinearMap.trace_baseChange, htr_Zp, map_intCast]

end Helpers

/-! ## Main Theorem: Inverse Limit Algebra for Free `ZMod (ℓ ^ n)` Towers -/

/-- Pure commutative-algebra bridge for a `ZModPowTower ℓ` of finite free `ZMod (ℓ ^ n)`-modules
of constant rank `r` with surjective transition maps. -/
theorem inverseLimit_zmodPow_free_algebra (ℓ : ℕ) [Fact ℓ.Prime]
    (S : ZModPowTower.{v} ℓ) (r : ℕ)
    (hfin : ∀ n : ℕ, 1 ≤ n → Finite (S.M n))
    (hfree : ∀ n : ℕ, 1 ≤ n → Module.Free (ZMod (ℓ ^ n)) (S.M n))
    (hrank : ∀ n : ℕ, 1 ≤ n → Module.finrank (ZMod (ℓ ^ n)) (S.M n) = r)
    (hsurj : ∀ n : ℕ, 1 ≤ n → Function.Surjective (S.π n)) :
    Module.Free ℤ_[ℓ] S.lim ∧
    Module.Finite ℤ_[ℓ] S.lim ∧
    Module.finrank ℤ_[ℓ] S.lim = r ∧
    Module.Finite ℚ_[ℓ] (TensorProduct ℤ_[ℓ] ℚ_[ℓ] S.lim) ∧
    Module.finrank ℚ_[ℓ] (TensorProduct ℤ_[ℓ] ℚ_[ℓ] S.lim) = r ∧
    (∀ (φ : S.lim →ₗ[ℤ_[ℓ]] S.lim)
       (φ_n : ∀ n : ℕ, S.M n →ₗ[ZMod (ℓ ^ n)] S.M n),
      (∀ (n : ℕ) (x : S.lim), (φ x).1 n = φ_n n (x.1 n)) →
      (∀ (z : ℤ),
        (∀ n : ℕ, 1 ≤ n →
          LinearMap.trace (ZMod (ℓ ^ n)) (S.M n) (φ_n n) = (z : ZMod (ℓ ^ n))) →
        LinearMap.trace ℚ_[ℓ] (TensorProduct ℤ_[ℓ] ℚ_[ℓ] S.lim)
          (LinearMap.baseChange ℚ_[ℓ] φ) = (z : ℚ_[ℓ])) ∧
      ((∀ n : ℕ, 1 ≤ n → φ_n n = LinearMap.id) →
        φ = LinearMap.id ∧ LinearMap.baseChange ℚ_[ℓ] φ = 1)) := by
  obtain ⟨Ψ, eΦ, hΨΦ⟩ := zmodPowTower_compat_equiv ℓ S r hfin hfree hrank hsurj
  have hFreeLim : Module.Free ℤ_[ℓ] S.lim := Module.Free.of_equiv Ψ
  have hFinLim : Module.Finite ℤ_[ℓ] S.lim := Module.Finite.equiv Ψ
  have hRankLim : Module.finrank ℤ_[ℓ] S.lim = r := by
    rw [← Ψ.finrank_eq, Module.finrank_fin_fun]
  let bLim : Module.Basis (Fin r) ℤ_[ℓ] S.lim := (Pi.basisFun ℤ_[ℓ] (Fin r)).map Ψ
  let bQLim : Module.Basis (Fin r) ℚ_[ℓ] (TensorProduct ℤ_[ℓ] ℚ_[ℓ] S.lim) :=
    bLim.baseChange ℚ_[ℓ]
  have hQFin : Module.Finite ℚ_[ℓ] (TensorProduct ℤ_[ℓ] ℚ_[ℓ] S.lim) :=
    Module.Finite.of_basis bQLim
  have hQRank : Module.finrank ℚ_[ℓ] (TensorProduct ℤ_[ℓ] ℚ_[ℓ] S.lim) = r := by
    rw [Module.finrank_eq_card_basis bQLim, Fintype.card_fin]
  have hsub0 : Subsingleton (S.M 0) := by
    have : Module (ZMod 1) (S.M 0) := by
      have h0 : ℓ ^ 0 = 1 := pow_zero ℓ
      exact h0 ▸ S.module 0
    exact @subsingleton_of_zmod_one (S.M 0) (S.addCommGroup 0) this
  refine ⟨hFreeLim, hFinLim, hRankLim, hQFin, hQRank, fun φ φ_n hcompat => ?_⟩
  refine ⟨fun z htr => zmodPowTower_trace_eq ℓ S r Ψ eΦ hΨΦ φ φ_n hcompat z htr, fun hid => ?_⟩
  have hφ : φ = LinearMap.id := by
    apply LinearMap.ext; intro x
    apply Subtype.ext; funext n
    cases n with
    | zero => exact @Subsingleton.elim _ hsub0 _ _
    | succ k =>
      rw [hcompat (k + 1) x, hid (k + 1) (Nat.succ_le_succ (Nat.zero_le k))]
      rfl
  refine ⟨hφ, ?_⟩
  rw [hφ]
  exact LinearMap.baseChange_id

end SimplyBranched.Conductors.DDMM
