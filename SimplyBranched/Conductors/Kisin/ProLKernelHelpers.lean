/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.InverseLimitZModPow
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Pro-`ℓ` Endomorphism Kernel and `ZModPowTower` Reduction Helpers

Auxiliary algebraic lemmas for `WildModLReduction.lean`:
* `pow_ell_pow_eq_id_of_sub_mem_smul` and `eq_one_of_pow_p_and_pow_ell`: any endomorphism of a
  `ZMod (ℓ ^ n)`-module congruent to `id` mod `ℓ` has `ℓ`-power order, so its intersection with
  any `p`-power-order element (`p ≠ ℓ`) is trivial.
* `towerProjDown`, `exists_lim_eval_eq`, `ker_towerProjDown_eq_smul`,
  `card_quot_smul_ell_padicInt`, `ker_towerLimEval1_eq_smul`: exactness of mod-`ℓ` reduction
  in a constant-rank free `ZModPowTower ℓ`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.Kisin

open SimplyBranched.Conductors.DDMM

universe v

/-! ## Section 1: Pure Group-Theoretic and `ZMod (ℓ ^ n)` Endomorphism Lemmas -/

section EndomorphismOrder

/-- Finite sums of elements divisible by a scalar `c` are divisible by `c`. -/
private lemma exists_smul_finset_sum {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (s : Finset ι) (c : R) (f : ι → M) (h : ∀ i ∈ s, ∃ y : M, f i = c • y) :
    ∃ y : M, ∑ i ∈ s, f i = c • y := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨y₁, hy₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨y₂, hy₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact ⟨y₁ + y₂, by rw [Finset.sum_insert ha, hy₁, hy₂, smul_add]⟩

/-- If a `ZMod (ℓ ^ n)`-linear endomorphism `ψ` satisfies `ψ(M) ⊆ ℓ ^ a • M`, then
`ψ ^ j(M) ⊆ ℓ ^ (j * a) • M` for all `j ≥ 1`. -/
private lemma pow_mem_smul_of_mem_smul {ℓ n a : ℕ} {M : Type*} [AddCommGroup M]
    [Module (ZMod (ℓ ^ n)) M] (ψ : M →ₗ[ZMod (ℓ ^ n)] M)
    (hψ : ∀ x : M, ∃ y : M, ψ x = ((ℓ ^ a : ℕ) : ZMod (ℓ ^ n)) • y) :
    ∀ (j : ℕ), 1 ≤ j → ∀ x : M, ∃ y : M, (ψ ^ j) x = ((ℓ ^ (j * a) : ℕ) : ZMod (ℓ ^ n)) • y := by
  intro j hj
  induction j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro x
      simpa only [zero_add, pow_one, one_mul] using hψ x
    | succ m =>
      intro x
      obtain ⟨y, hy⟩ := ih (Nat.succ_le_succ (Nat.zero_le m)) x
      obtain ⟨z, hz⟩ := hψ y
      refine ⟨z, ?_⟩
      rw [pow_succ', Module.End.mul_apply, hy, map_smul, hz, smul_smul, ← Nat.cast_mul, ← pow_add]
      congr 2
      ring

/-- Any `ZMod (ℓ ^ n)`-linear endomorphism `φ` congruent to `id` modulo `ℓ` satisfies
`φ ^ (ℓ ^ k) ≡ id (mod ℓ ^ (k + 1))`. -/
private lemma pow_ell_pow_sub_mem_smul {ℓ n : ℕ} {M : Type*} [AddCommGroup M]
    [Module (ZMod (ℓ ^ n)) M] (φ : M →ₗ[ZMod (ℓ ^ n)] M)
    (hφ : ∀ x : M, ∃ y : M, φ x - x = (ℓ : ZMod (ℓ ^ n)) • y) :
    ∀ (k : ℕ) (x : M), ∃ y : M,
      (φ ^ (ℓ ^ k)) x - x = ((ℓ ^ (k + 1) : ℕ) : ZMod (ℓ ^ n)) • y := by
  intro k
  induction k with
  | zero =>
    intro x
    simpa only [pow_zero, zero_add, pow_one] using hφ x
  | succ k ih =>
    intro x
    let φ' : M →ₗ[ZMod (ℓ ^ n)] M := φ ^ (ℓ ^ k)
    let ψ : M →ₗ[ZMod (ℓ ^ n)] M := φ' - 1
    have hψ : ∀ z : M, ∃ y : M, ψ z = ((ℓ ^ (k + 1) : ℕ) : ZMod (ℓ ^ n)) • y := fun z => ih z
    have hcomm : Commute ψ (1 : Module.End (ZMod (ℓ ^ n)) M) := Commute.one_right ψ
    have hpow : φ ^ (ℓ ^ (k + 1)) = (ψ + 1) ^ ℓ := by
      rw [pow_succ, pow_mul]
      change φ' ^ ℓ = (φ' - 1 + 1) ^ ℓ
      rw [sub_add_cancel]
    have hexp : φ ^ (ℓ ^ (k + 1)) - 1 =
        ∑ j ∈ Finset.Ico 1 (ℓ + 1), (ℓ.choose j : ℕ) • (ψ ^ j) := by
      rw [hpow, hcomm.add_pow, Finset.sum_range_eq_add_Ico _ (by omega : 0 < ℓ + 1)]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [nsmul_eq_mul]
      exact (Nat.cast_commute (ℓ.choose j) (ψ ^ j)).symm
    have hterm : ∀ j ∈ Finset.Ico 1 (ℓ + 1),
        ∃ y : M, ((ℓ.choose j : ℕ) • (ψ ^ j)) x = ((ℓ ^ (k + 2) : ℕ) : ZMod (ℓ ^ n)) • y := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      obtain ⟨y, hy⟩ := pow_mem_smul_of_mem_smul ψ hψ j hj1 x
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
      · refine ⟨y, ?_⟩
        rw [LinearMap.smul_apply, Nat.choose_one_right, hy, ← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n)),
          smul_smul, ← Nat.cast_mul, one_mul, ← pow_succ']
      · have hle : k + 2 ≤ j * (k + 1) := by nlinarith
        let rem := j * (k + 1) - (k + 2)
        have hsplit : j * (k + 1) = (k + 2) + rem := (Nat.add_sub_cancel' hle).symm
        refine ⟨((ℓ.choose j * ℓ ^ rem : ℕ) : ZMod (ℓ ^ n)) • y, ?_⟩
        rw [LinearMap.smul_apply, hy, ← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n)), smul_smul,
          smul_smul, ← Nat.cast_mul, ← Nat.cast_mul, hsplit, pow_add]
        congr 2
        ring
    obtain ⟨y, hy⟩ := exists_smul_finset_sum (Finset.Ico 1 (ℓ + 1))
      ((ℓ ^ (k + 2) : ℕ) : ZMod (ℓ ^ n)) (fun j => ((ℓ.choose j : ℕ) • (ψ ^ j)) x) hterm
    refine ⟨y, ?_⟩
    change (φ ^ (ℓ ^ (k + 1)) - 1) x = _
    rw [hexp, LinearMap.sum_apply, hy]

/-- Any `ZMod (ℓ ^ n)`-linear endomorphism `φ` (`n ≥ 1`) congruent to `id` modulo `ℓ` satisfies
`φ ^ (ℓ ^ (n - 1)) = id`. -/
lemma pow_ell_pow_eq_id_of_sub_mem_smul {ℓ n : ℕ} (hn : 1 ≤ n) {M : Type*} [AddCommGroup M]
    [Module (ZMod (ℓ ^ n)) M] (φ : M →ₗ[ZMod (ℓ ^ n)] M)
    (hφ : ∀ x : M, ∃ y : M, φ x - x = (ℓ : ZMod (ℓ ^ n)) • y) :
    φ ^ (ℓ ^ (n - 1)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy⟩ := pow_ell_pow_sub_mem_smul φ hφ (n - 1) x
  rw [Nat.sub_add_cancel hn, ZMod.natCast_self, zero_smul] at hy
  exact sub_eq_zero.mp hy

/-- In any monoid, an element killed by both a `p`-power and an `ℓ`-power (`p ≠ ℓ` primes) is `1`. -/
lemma eq_one_of_pow_p_and_pow_ell {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    {G : Type*} [Monoid G] (g : G) (m k : ℕ) (hp : g ^ (p ^ m) = 1) (hℓ : g ^ (ℓ ^ k) = 1) :
    g = 1 := by
  have hp_pos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  rcases Nat.eq_or_lt_of_le hp_pos with hpm | hpm
  · rw [← hpm, pow_one] at hp
    exact hp
  · have _ : NeZero (p ^ m) := ⟨by omega⟩
    have hcop : Nat.Coprime (ℓ ^ k) (p ^ m) :=
      ((Nat.coprime_primes (Fact.out : ℓ.Prime) (Fact.out : p.Prime)).mpr hpℓ.symm).pow k m
    let u : (ZMod (p ^ m))ˣ := ZMod.unitOfCoprime (ℓ ^ k) hcop
    let b : ℕ := ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)).val
    have hbu : ((b * ℓ ^ k : ℕ) : ZMod (p ^ m)) = 1 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime (ℓ ^ k) hcop]
      change ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * ((u : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hmod : (b * ℓ ^ k) % (p ^ m) = 1 := by
      have h1 : (((b * ℓ ^ k : ℕ) : ZMod (p ^ m))).val = (1 : ZMod (p ^ m)).val :=
        congrArg ZMod.val hbu
      rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hpm] at h1
      exact h1
    let a : ℕ := (b * ℓ ^ k) / (p ^ m)
    have hbez : p ^ m * a + 1 = b * ℓ ^ k := by
      simpa only [hmod] using Nat.div_add_mod (b * ℓ ^ k) (p ^ m)
    calc g = g ^ 1 := (pow_one g).symm
      _ = (g ^ (p ^ m)) ^ a * g ^ 1 := by rw [hp, one_pow, one_mul]
      _ = g ^ (p ^ m * a + 1) := by rw [← pow_mul, ← pow_add]
      _ = g ^ (b * ℓ ^ k) := by rw [hbez]
      _ = (g ^ (ℓ ^ k)) ^ b := by rw [mul_comm, pow_mul]
      _ = 1 := by rw [hℓ, one_pow]

end EndomorphismOrder

/-! ## Section 2: Reduction Modulo `ℓ` in a Free `ZModPowTower` -/

section TowerReduction

/-- Iterated transition map `S.M (k + 1) →+ S.M 1` in a `ZModPowTower ℓ`. -/
def towerProjDown {ℓ : ℕ} (S : ZModPowTower.{v} ℓ) : ∀ k : ℕ, S.M (k + 1) →+ S.M 1
  | 0 => AddMonoidHom.id (S.M 1)
  | k + 1 => (towerProjDown S k).comp (S.π (k + 1))

lemma towerProjDown_surjective {ℓ : ℕ} (S : ZModPowTower.{v} ℓ)
    (hsurj : ∀ n : ℕ, 1 ≤ n → Function.Surjective (S.π n)) (k : ℕ) :
    Function.Surjective (towerProjDown S k) := by
  induction k with
  | zero => exact Function.surjective_id
  | succ k ih => exact ih.comp (hsurj (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))

lemma towerProjDown_lim {ℓ : ℕ} (S : ZModPowTower.{v} ℓ) (k : ℕ) (x : S.lim) :
    towerProjDown S k (x.1 (k + 1)) = x.1 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change towerProjDown S k (S.π (k + 1) (x.1 (k + 2))) = x.1 1
    rw [x.2 (k + 1), ih]

/-- Downward prefix of a compatible sequence from any element `v₀ : S.M n₀`. -/
private lemma exists_prefix_tower {ℓ : ℕ} (S : ZModPowTower.{v} ℓ) :
    ∀ (n₀ : ℕ) (v₀ : S.M n₀),
      ∃ f : ∀ k : ℕ, k ≤ n₀ → S.M k,
        f n₀ le_rfl = v₀ ∧
        ∀ (k : ℕ) (hk : k + 1 ≤ n₀), S.π k (f (k + 1) hk) = f k (Nat.le_of_succ_le hk) := by
  intro n₀
  induction n₀ with
  | zero =>
    intro v₀
    refine ⟨fun k hk => (Nat.eq_zero_of_le_zero hk).symm ▸ v₀, rfl, fun k hk => by omega⟩
  | succ m ih =>
    intro v₀
    obtain ⟨f_prev, hf_top, hf_compat⟩ := ih (S.π m v₀)
    refine ⟨fun k hk => if h : k ≤ m then f_prev k h else (show k = m + 1 by omega) ▸ v₀, ?_, ?_⟩
    · simp only [Nat.not_succ_le_self, ↓reduceDIte]
    · intro k hk
      by_cases hkm : k + 1 ≤ m
      · have hk' : k ≤ m := Nat.le_of_succ_le hkm
        simp only [hkm, hk', ↓reduceDIte]
        exact hf_compat k hkm
      · have hkeq : k = m := by omega
        subst hkeq
        simp only [Nat.not_succ_le_self, le_rfl, ↓reduceDIte]
        exact hf_top.symm

/-- Every element at level `n₀ ≥ 1` of a surjective `ZModPowTower` lifts to `S.lim`. -/
lemma exists_lim_eval_eq {ℓ : ℕ} (S : ZModPowTower.{v} ℓ)
    (hsurj : ∀ n : ℕ, 1 ≤ n → Function.Surjective (S.π n))
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀) (v₀ : S.M n₀) :
    ∃ x : S.lim, x.1 n₀ = v₀ := by
  obtain ⟨f, hf_top, hf_compat⟩ := exists_prefix_tower S n₀ v₀
  let up : ∀ d : ℕ, S.M (n₀ + d) := Nat.rec v₀ fun d prev =>
    Classical.choose (hsurj (n₀ + d) (by omega) prev)
  have hup_zero : up 0 = v₀ := rfl
  have hup_succ : ∀ d : ℕ, S.π (n₀ + d) (up (d + 1)) = up d := fun d =>
    Classical.choose_spec (hsurj (n₀ + d) (by omega) (up d))
  let seq : ∀ k : ℕ, S.M k := fun k =>
    if h : k ≤ n₀ then f k h
    else (Nat.add_sub_cancel' (by omega : n₀ ≤ k)) ▸ up (k - n₀)
  have hup_cast : ∀ (d m : ℕ) (hd : n₀ + d = m) (hd1 : n₀ + (d + 1) = m + 1),
      S.π m (hd1 ▸ up (d + 1)) = hd ▸ up d := by
    rintro d _ rfl hd1
    exact hup_succ d
  have hup_eq : ∀ (d₁ d₂ m : ℕ) (hd : d₁ = d₂) (h1 : n₀ + d₁ = m) (h2 : n₀ + d₂ = m),
      (h1 ▸ up d₁ : S.M m) = h2 ▸ up d₂ := by
    rintro d _ _ rfl rfl _
    rfl
  refine ⟨⟨seq, fun k => ?_⟩, ?_⟩
  · by_cases hk1 : k + 1 ≤ n₀
    · have hk : k ≤ n₀ := Nat.le_of_succ_le hk1
      simp only [seq, hk1, hk, ↓reduceDIte]
      exact hf_compat k hk1
    · by_cases hk : k ≤ n₀
      · have hkeq : k = n₀ := by omega
        subst k
        simp only [seq, Nat.not_succ_le_self, le_rfl, ↓reduceDIte, hf_top]
        rw [hup_eq (n₀ + 1 - n₀) 1 (n₀ + 1) (by omega) _ rfl]
        exact (hup_succ 0).trans hup_zero
      · simp only [seq, hk1, hk, ↓reduceDIte]
        have hle : n₀ ≤ k := by omega
        rw [hup_eq (k + 1 - n₀) (k - n₀ + 1) (k + 1) (by omega) _
          (congrArg (· + 1) (Nat.add_sub_cancel' hle))]
        exact hup_cast (k - n₀) k (Nat.add_sub_cancel' hle) _
  · simp only [seq, le_rfl, ↓reduceDIte, hf_top]

/-- For a free `ZMod (ℓ ^ n)`-module of rank `r`, the quotient by `ℓ • M` has cardinality `ℓ ^ r`. -/
lemma card_quot_smul_ell_zmodPow {ℓ n r : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n)
    {M : Type*} [AddCommGroup M] [Module (ZMod (ℓ ^ n)) M]
    [Module.Free (ZMod (ℓ ^ n)) M] [Module.Finite (ZMod (ℓ ^ n)) M]
    (hr : Module.finrank (ZMod (ℓ ^ n)) M = r) :
    let N : AddSubgroup M :=
      { carrier := { x | ∃ y : M, x = (ℓ : ZMod (ℓ ^ n)) • y }
        add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, (smul_add _ _ _).symm⟩
        zero_mem' := ⟨0, (smul_zero _).symm⟩
        neg_mem' := by rintro _ ⟨y, rfl⟩; exact ⟨-y, (smul_neg _ _).symm⟩ }
    Nat.card (M ⧸ N) = ℓ ^ r := by
  intro N
  have hp : 1 < ℓ := (Fact.out : ℓ.Prime).one_lt
  have hpow : 1 < ℓ ^ n := one_lt_pow₀ hp (by omega)
  have _ : Nontrivial (ZMod (ℓ ^ n)) := ZMod.nontrivial_iff.mpr (by omega)
  have _ : NeZero (ℓ ^ n) := ⟨by omega⟩
  have _ : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hdvd : ℓ ∣ ℓ ^ n := dvd_pow_self ℓ (by omega)
  let b := Module.finBasisOfFinrankEq (ZMod (ℓ ^ n)) M hr
  let q : M →+ (Fin r → ZMod ℓ) :=
    { toFun := fun x i => ZMod.castHom hdvd (ZMod ℓ) (b.repr x i)
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp [map_add] }
  have hq_surj : Function.Surjective q := by
    intro f
    choose g hg using fun i => ZMod.ringHom_surjective (ZMod.castHom hdvd (ZMod ℓ)) (f i)
    refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm g), ?_⟩
    ext i
    change ZMod.castHom hdvd (ZMod ℓ) ((b.repr (b.repr.symm (Finsupp.equivFunOnFinite.symm g))) i) = f i
    rw [b.repr.apply_symm_apply]
    exact hg i
  have hq_ker : q.ker = N := by
    ext x
    constructor
    · intro hx
      have hcoord : ∀ i : Fin r, ∃ c : ZMod (ℓ ^ n), b.repr x i = (ℓ : ZMod (ℓ ^ n)) * c := by
        intro i
        have hi : ZMod.castHom hdvd (ZMod ℓ) (b.repr x i) = 0 := congrFun hx i
        have hval : ((b.repr x i).val : ZMod ℓ) = 0 := by
          simpa only [map_natCast] using
            (congrArg (ZMod.castHom hdvd (ZMod ℓ)) (ZMod.natCast_zmod_val (b.repr x i))).trans hi
        obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hval
        refine ⟨(m : ZMod (ℓ ^ n)), ?_⟩
        rw [← Nat.cast_mul, ← hm, ZMod.natCast_zmod_val]
      choose c hc using hcoord
      refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm c), ?_⟩
      apply b.repr.injective
      apply Finsupp.ext
      intro i
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, b.repr.apply_symm_apply]
      simpa using hc i
    · rintro ⟨y, rfl⟩
      ext i
      change ZMod.castHom hdvd (ZMod ℓ) (b.repr ((ℓ : ZMod (ℓ ^ n)) • y) i) = 0
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, map_natCast,
        ZMod.natCast_self, zero_mul]
  rw [← hq_ker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective q hq_surj).toEquiv,
    Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- In a constant-rank free `ZModPowTower ℓ` with surjective transitions, the kernel of
`towerProjDown S k : S.M (k + 1) →+ S.M 1` is precisely `ℓ • S.M (k + 1)`. -/
lemma ker_towerProjDown_eq_smul {ℓ r : ℕ} [Fact ℓ.Prime] (S : ZModPowTower.{v} ℓ)
    (hfin : ∀ n : ℕ, 1 ≤ n → Finite (S.M n))
    (hfree : ∀ n : ℕ, 1 ≤ n → Module.Free (ZMod (ℓ ^ n)) (S.M n))
    (hrank : ∀ n : ℕ, 1 ≤ n → Module.finrank (ZMod (ℓ ^ n)) (S.M n) = r)
    (hsurj : ∀ n : ℕ, 1 ≤ n → Function.Surjective (S.π n)) (k : ℕ) (x : S.M (k + 1)) :
    towerProjDown S k x = 0 ↔ ∃ y : S.M (k + 1), x = (ℓ : ZMod (ℓ ^ (k + 1))) • y := by
  have _ : Finite (S.M (k + 1)) := hfin (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have _ : Finite (S.M 1) := hfin 1 le_rfl
  have _ : Module.Finite (ZMod (ℓ ^ (k + 1))) (S.M (k + 1)) := Module.Finite.of_finite
  have _ : Module.Finite (ZMod (ℓ ^ 1)) (S.M 1) := Module.Finite.of_finite
  have _ : Module.Free (ZMod (ℓ ^ (k + 1))) (S.M (k + 1)) :=
    hfree (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have _ : Module.Free (ZMod (ℓ ^ 1)) (S.M 1) := hfree 1 le_rfl
  have _ : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have _ : NeZero (ℓ ^ 1) := ⟨by rw [pow_one]; exact (Fact.out : ℓ.Prime).ne_zero⟩
  let N : AddSubgroup (S.M (k + 1)) :=
    { carrier := { z | ∃ y : S.M (k + 1), z = (ℓ : ZMod (ℓ ^ (k + 1))) • y }
      add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, (smul_add _ _ _).symm⟩
      zero_mem' := ⟨0, (smul_zero _).symm⟩
      neg_mem' := by rintro _ ⟨y, rfl⟩; exact ⟨-y, (smul_neg _ _).symm⟩ }
  have hle : N ≤ (towerProjDown S k).ker := by
    rintro _ ⟨y, rfl⟩
    change towerProjDown S k ((ℓ : ZMod (ℓ ^ (k + 1))) • y) = 0
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ 1))]
    have h0 : ((ℓ : ℕ) : ZMod (ℓ ^ 1)) = 0 := by rw [pow_one]; exact ZMod.natCast_self ℓ
    rw [h0, zero_smul]
  have hcardN : Nat.card (S.M (k + 1) ⧸ N) = ℓ ^ r :=
    card_quot_smul_ell_zmodPow (Nat.succ_le_succ (Nat.zero_le k))
      (hrank (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))
  have hcard1 : Nat.card (S.M 1) = ℓ ^ r := by
    have hp : 1 < ℓ ^ 1 := by rw [pow_one]; exact (Fact.out : ℓ.Prime).one_lt
    have _ : Nontrivial (ZMod (ℓ ^ 1)) := ZMod.nontrivial_iff.mpr (by omega)
    let b1 := Module.finBasisOfFinrankEq (ZMod (ℓ ^ 1)) (S.M 1) (hrank 1 le_rfl)
    rw [Nat.card_congr b1.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, pow_one, Nat.card_fin]
  have hcardK : Nat.card (S.M (k + 1) ⧸ (towerProjDown S k).ker) = ℓ ^ r := by
    rw [Nat.card_congr
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (towerProjDown_surjective S hsurj k)).toEquiv,
      hcard1]
  have hmulN := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N
  have hmulK := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (towerProjDown S k).ker
  rw [hcardN] at hmulN
  rw [hcardK] at hmulK
  have hpos : 0 < ℓ ^ r := pow_pos (Fact.out : ℓ.Prime).pos r
  have hcard_eq : Nat.card N = Nat.card (towerProjDown S k).ker :=
    mul_left_cancel₀ hpos.ne' (hmulN.symm.trans hmulK)
  have hNeq : N = (towerProjDown S k).ker := by
    apply SetLike.ext'
    exact Set.eq_of_subset_of_ncard_le hle
      (by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact hcard_eq.ge)
      (Set.toFinite _)
  have hiff : x ∈ (towerProjDown S k).ker ↔ x ∈ N := by rw [hNeq]
  exact hiff

/-- Evaluation at level `1` on the inverse limit `S.lim →+ S.M 1`. -/
def towerLimEval1 {ℓ : ℕ} (S : ZModPowTower.{v} ℓ) : S.lim →+ S.M 1 where
  toFun x := x.1 1
  map_zero' := rfl
  map_add' _ _ := rfl

lemma towerLimEval1_surjective {ℓ : ℕ} (S : ZModPowTower.{v} ℓ)
    (hsurj : ∀ n : ℕ, 1 ≤ n → Function.Surjective (S.π n)) :
    Function.Surjective (towerLimEval1 S) :=
  fun v₁ => exists_lim_eval_eq S hsurj 1 le_rfl v₁

/-- For a finite free `ℤ_[ℓ]`-module `B` of rank `r`, the quotient `B ⧸ (ℓ • B)` has cardinality `ℓ ^ r`. -/
lemma card_quot_smul_ell_padicInt {ℓ r : ℕ} [Fact ℓ.Prime]
    {B : Type*} [AddCommGroup B] [Module ℤ_[ℓ] B]
    [Module.Free ℤ_[ℓ] B] [Module.Finite ℤ_[ℓ] B] (hr : Module.finrank ℤ_[ℓ] B = r) :
    let L : AddSubgroup B :=
      { carrier := { x | ∃ y : B, x = (ℓ : ℤ_[ℓ]) • y }
        add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, (smul_add _ _ _).symm⟩
        zero_mem' := ⟨0, (smul_zero _).symm⟩
        neg_mem' := by rintro _ ⟨y, rfl⟩; exact ⟨-y, (smul_neg _ _).symm⟩ }
    Nat.card (B ⧸ L) = ℓ ^ r := by
  intro L
  have _ : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  let b := Module.finBasisOfFinrankEq ℤ_[ℓ] B hr
  let q : B →+ (Fin r → ZMod (ℓ ^ 1)) :=
    { toFun := fun x i => PadicInt.toZModPow 1 (b.repr x i)
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
  have hq_surj : Function.Surjective q := by
    intro f
    choose g hg using fun i => ZMod.ringHom_surjective (PadicInt.toZModPow 1) (f i)
    refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm g), ?_⟩
    ext i
    change PadicInt.toZModPow 1 ((b.repr (b.repr.symm (Finsupp.equivFunOnFinite.symm g))) i) = f i
    rw [b.repr.apply_symm_apply]
    exact hg i
  have hq_ker : q.ker = L := by
    ext x
    constructor
    · intro hx
      have hcoord : ∀ i : Fin r, ∃ c : ℤ_[ℓ], b.repr x i = (ℓ : ℤ_[ℓ]) * c := by
        intro i
        have hi : b.repr x i ∈ RingHom.ker (PadicInt.toZModPow 1 : ℤ_[ℓ] →+* ZMod (ℓ ^ 1)) :=
          congrFun hx i
        rw [PadicInt.ker_toZModPow 1, pow_one, Ideal.mem_span_singleton] at hi
        exact hi
      choose c hc using hcoord
      refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm c), ?_⟩
      apply b.repr.injective
      apply Finsupp.ext
      intro i
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, b.repr.apply_symm_apply]
      simpa using hc i
    · rintro ⟨y, rfl⟩
      ext i
      change PadicInt.toZModPow 1 (b.repr ((ℓ : ℤ_[ℓ]) • y) i) = 0
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, map_natCast]
      have h0 : ((ℓ : ℕ) : ZMod (ℓ ^ 1)) = 0 := by rw [pow_one]; exact ZMod.natCast_self ℓ
      rw [h0, zero_mul]
  rw [← hq_ker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective q hq_surj).toEquiv,
    Nat.card_fun, Nat.card_zmod, pow_one, Nat.card_fin]

/-- In a constant-rank free `ZModPowTower ℓ` with surjective transitions, the kernel of
`towerLimEval1 S : S.lim →+ S.M 1` is precisely `(ℓ : ℤ_[ℓ]) • S.lim`. -/
lemma ker_towerLimEval1_eq_smul {ℓ r : ℕ} [Fact ℓ.Prime] (S : ZModPowTower.{v} ℓ)
    (hfin : ∀ n : ℕ, 1 ≤ n → Finite (S.M n))
    (hfree : ∀ n : ℕ, 1 ≤ n → Module.Free (ZMod (ℓ ^ n)) (S.M n))
    (hrank : ∀ n : ℕ, 1 ≤ n → Module.finrank (ZMod (ℓ ^ n)) (S.M n) = r)
    (hsurj : ∀ n : ℕ, 1 ≤ n → Function.Surjective (S.π n)) (x : S.lim) :
    towerLimEval1 S x = 0 ↔ ∃ y : S.lim, x = (ℓ : ℤ_[ℓ]) • y := by
  obtain ⟨hFreeLim, hFinLim, hRankLim, _, _, _⟩ :=
    inverseLimit_zmodPow_free_algebra ℓ S r hfin hfree hrank hsurj
  have _ : Module.Free ℤ_[ℓ] S.lim := hFreeLim
  have _ : Module.Finite ℤ_[ℓ] S.lim := hFinLim
  have _ : Finite (S.M 1) := hfin 1 le_rfl
  have _ : Module.Finite (ZMod (ℓ ^ 1)) (S.M 1) := Module.Finite.of_finite
  have _ : Module.Free (ZMod (ℓ ^ 1)) (S.M 1) := hfree 1 le_rfl
  have _ : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have _ : NeZero (ℓ ^ 1) := ⟨by rw [pow_one]; exact (Fact.out : ℓ.Prime).ne_zero⟩
  let L : AddSubgroup S.lim :=
    { carrier := { z | ∃ y : S.lim, z = (ℓ : ℤ_[ℓ]) • y }
      add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, (smul_add _ _ _).symm⟩
      zero_mem' := ⟨0, (smul_zero _).symm⟩
      neg_mem' := by rintro _ ⟨y, rfl⟩; exact ⟨-y, (smul_neg _ _).symm⟩ }
  have hle : L ≤ (towerLimEval1 S).ker := by
    rintro _ ⟨y, rfl⟩
    change ((ℓ : ℤ_[ℓ]) • y).1 1 = 0
    rw [Nat.cast_smul_eq_nsmul]
    change ℓ • y.1 1 = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ 1))]
    have h0 : ((ℓ : ℕ) : ZMod (ℓ ^ 1)) = 0 := by rw [pow_one]; exact ZMod.natCast_self ℓ
    rw [h0, zero_smul]
  let f : (S.lim ⧸ L) →+ S.M 1 := QuotientAddGroup.lift L (towerLimEval1 S) fun z hz => hle hz
  have hf_surj : Function.Surjective f := fun v => by
    obtain ⟨z, rfl⟩ := towerLimEval1_surjective S hsurj v
    exact ⟨QuotientAddGroup.mk z, rfl⟩
  have hcardL : Nat.card (S.lim ⧸ L) = ℓ ^ r := card_quot_smul_ell_padicInt hRankLim
  have hcard1 : Nat.card (S.M 1) = ℓ ^ r := by
    have hp : 1 < ℓ ^ 1 := by rw [pow_one]; exact (Fact.out : ℓ.Prime).one_lt
    have _ : Nontrivial (ZMod (ℓ ^ 1)) := ZMod.nontrivial_iff.mpr (by omega)
    let b1 := Module.finBasisOfFinrankEq (ZMod (ℓ ^ 1)) (S.M 1) (hrank 1 le_rfl)
    rw [Nat.card_congr b1.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, pow_one, Nat.card_fin]
  have _ : Finite (S.lim ⧸ L) :=
    Nat.finite_of_card_ne_zero (by rw [hcardL]; exact (pow_pos (Fact.out : ℓ.Prime).pos r).ne')
  have hf_inj : Function.Injective f := by
    let _ : Fintype (S.lim ⧸ L) := Fintype.ofFinite _
    let _ : Fintype (S.M 1) := Fintype.ofFinite _
    have hfc : Fintype.card (S.lim ⧸ L) = Fintype.card (S.M 1) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact hcardL.trans hcard1.symm
    exact ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hfc⟩).1
  constructor
  · intro hx
    have h0 : f (QuotientAddGroup.mk x) = f 0 := by
      change towerLimEval1 S x = 0
      exact hx
    exact (QuotientAddGroup.eq_zero_iff x).mp (hf_inj h0)
  · rintro ⟨y, rfl⟩
    exact hle ⟨y, rfl⟩

end TowerReduction

end SimplyBranched.Conductors.Kisin
