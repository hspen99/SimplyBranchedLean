/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterChartRedLoc
public import SimplyBranched.Conductors.DDMM.QuadExtField
public import SimplyBranched.Conductors.DDMM.ClusterFieldExt
public import SimplyBranched.Conductors.DDMM.SubringGlue

/-!
# Explicit Chart Rings of the Normal Cover `ℋ`

Defines the explicit `𝒪_L`-subalgebras `coverRingInf`, `coverRingSm`, `coverRingAn` (both even
and odd `|t|`), and `coverRing S i` inside `CoverAmbientField L c f`, proving:
1. `Module.Finite (chartRing i) (coverRing S i)` (2 generators for `∞, s^{sm}`, even `t^{an}`;
   3 generators for odd `t^{an}`).
2. `IsReduced (coverRing S i ⧸ Ideal.span {algebraMap 𝒪_L _ ϖ})` for ALL charts `i : ChartIdx L f`!
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Polynomial Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u

section Helpers

lemma mul_sq_div_cancel {F : Type*} [Field F] {g : F} (hg : g ≠ 0) (f x y : F) :
    f * x * y = (g ^ 2 * f) * (x / g) * (y / g) := by
  rw [mul_assoc (g ^ 2 * f), div_mul_div_comm, ← sq, ← mul_div_assoc, mul_assoc (g ^ 2),
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hg), ← mul_assoc]

lemma mul_sq_div_sq_cancel {F : Type*} [Field F] {g : F} (hg : g ≠ 0) (f x : F) :
    f * x * x = (g ^ 2 * f) * (x / g) ^ 2 := by
  rw [div_pow, ← mul_div_assoc, mul_assoc (g ^ 2), mul_div_cancel_left₀ _ (pow_ne_zero 2 hg),
    sq, ← mul_assoc]

lemma annulus_odd_mul_id {S : Type*} [CommRing S] (u w p₁ q₁ p₂ q₂ : S) :
    u * ((p₁ * 1 + q₁ * w) * (p₂ * 1 + q₂ * w)) =
    p₁ * p₂ * u + (p₁ * q₂ + q₁ * p₂) * (u * w) + q₁ * q₂ * (u * w ^ 2) := by
  ring

lemma annulus_odd_sq_id {S : Type*} [CommRing S] (u w p₁ q₁ : S) :
    u * (p₁ + q₁ * w) ^ 2 =
    u * p₁ ^ 2 + 2 * (u * w) * p₁ * q₁ + (u * w ^ 2) * q₁ ^ 2 := by
  ring

lemma annulus_odd_div_id {S : Type*} [CommRing S] {ϖ ϖh u w pw pv qw qu : S}
    (huw : u * w = ϖ * ϖh) :
    (ϖ * pw + (ϖ * ϖh * w) * pv) + (ϖ * qw + u * qu) * w =
    ϖ * ((pw + ϖh * qu) + (qw + ϖh * pv) * w) := by
  calc (ϖ * pw + (ϖ * ϖh * w) * pv) + (ϖ * qw + u * qu) * w
      = ϖ * pw + qu * (u * w) + ϖ * (qw + ϖh * pv) * w := by ring
    _ = ϖ * ((pw + ϖh * qu) + (qw + ϖh * pv) * w) := by rw [huw]; ring

private lemma module_finite_of_subalgebra_eq {R F : Type u} [CommRing R] [CommRing F] [Algebra R F]
    {A : Type u} [CommRing A] {B₁ B₂ : Subalgebra R F} (hB : B₁ = B₂)
    (f₁ : A →+* B₁) (f₂ : A →+* B₂) (hf : ∀ a, (f₁ a).1 = (f₂ a).1)
    (hfin : let _ : Algebra A B₁ := f₁.toAlgebra; Module.Finite A B₁) :
    let _ : Algebra A B₂ := f₂.toAlgebra; Module.Finite A B₂ := by
  subst hB; have hfeq : f₁ = f₂ := RingHom.ext fun a => Subtype.ext (hf a); subst hfeq; exact hfin

private lemma isReduced_quot_of_subalgebra_eq {R F : Type u} [CommRing R] [CommRing F] [Algebra R F]
    {B₁ B₂ : Subalgebra R F} (hB : B₁ = B₂) (r : R)
    (hred : IsReduced (B₁ ⧸ Ideal.span ({algebraMap R B₁ r} : Set B₁))) :
    IsReduced (B₂ ⧸ Ideal.span ({algebraMap R B₂ r} : Set B₂)) := by subst hB; exact hred

private lemma isReduced_quot_span_singleton_of_sq_dvd {B : Type*} [CommRing B] (r : B)
    (h : ∀ x : B, r ∣ x ^ 2 → r ∣ x) :
    IsReduced (B ⧸ Ideal.span ({r} : Set B)) := by
  rw [isReduced_iff_pow_one_lt 2 Nat.one_lt_two]; intro q hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← (Ideal.Quotient.mk _).map_pow] at hq
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq ⊢; exact h x hq

private lemma quadCover_sq_dvd_of_family {R A B k : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Field k] [Algebra R A] [Algebra R B] (r : R) (h2 : (2 : k) ≠ 0) (hA : A)
    (e : QuadExt A hA ≃+* B)
    (hr : e.symm (algebraMap R B r) = ⟨algebraMap R A r, 0⟩)
    {ι : Type*} (ev : ι → (A →+* RatFunc k))
    (hker : ∀ a : A, (∀ j, ev j a = 0) ↔ algebraMap R A r ∣ a)
    (hh_ne : ∀ j, ev j hA ≠ 0)
    (x : B) (hx : algebraMap R B r ∣ x ^ 2) : algebraMap R B r ∣ x := by
  have h2_rat : (2 : RatFunc k) ≠ 0 := by
    rw [← map_ofNat (ratC (L := k)) 2]; exact (_root_.map_ne_zero _).mpr h2
  obtain ⟨w, hw⟩ := hx
  have hex_sq : e.symm x ^ 2 = ⟨algebraMap R A r, 0⟩ * e.symm w := by
    have h1 := congrArg e.symm hw
    rw [e.symm.map_pow, e.symm.map_mul, hr] at h1; exact h1
  have hzero : ∀ j, quadExtMap (ev j) hA (e.symm x) = 0 := fun j => by
    have hred : IsReduced (QuadExt (RatFunc k) (ev j hA)) :=
      quadExt_isReduced_of_domain h2_rat (hh_ne j)
    refine (isReduced_iff_pow_one_lt 2 Nat.one_lt_two).mp hred _ ?_
    rw [← (quadExtMap (ev j) hA).map_pow, hex_sq, (quadExtMap (ev j) hA).map_mul]
    have hrj : ev j (algebraMap R A r) = 0 := (hker (algebraMap R A r)).mpr dvd_rfl j
    have h0 : quadExtMap (ev j) hA ⟨algebraMap R A r, 0⟩ = 0 := QuadExt.ext hrj (ev j).map_zero
    rw [h0, zero_mul]
  obtain ⟨a', ha'⟩ := (hker (e.symm x).fst).mp (fun j => congrArg QuadExt.fst (hzero j))
  obtain ⟨b', hb'⟩ := (hker (e.symm x).snd).mp (fun j => congrArg QuadExt.snd (hzero j))
  refine ⟨e ⟨a', b'⟩, ?_⟩
  apply e.symm.injective
  rw [e.symm.map_mul, RingEquiv.symm_apply_apply, hr]
  exact QuadExt.ext (by simpa using ha') (by simpa using hb')

private lemma module_finite_of_three_gens {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (y z : B) (hgen : ∀ x : B, ∃ a p q : A, x = f a + f p * y + f q * z) :
    let _ : Algebra A B := f.toAlgebra
    Module.Finite A B := by
  intro _
  refine Module.Finite.of_fg_top ⟨{1, y, z}, eq_top_iff.mpr fun x _ => ?_⟩
  obtain ⟨a, p, q, rfl⟩ := hgen x
  rw [show f a = a • (1 : B) by rw [Algebra.smul_def, mul_one]; rfl,
    show f p * y = p • y from rfl, show f q * z = q • z from rfl]
  exact add_mem (add_mem
    (Submodule.smul_mem _ a (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))))
    (Submodule.smul_mem _ p (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))
    (Submodule.smul_mem _ q (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))

private lemma subalgebra_quadExt_sq_eq_algebraMap_mul_fst {R F : Type u} [CommRing R] [Field F]
    [Algebra R F] {h : F} {B : Subalgebra R (QuadExt F h)} {r : R} {x y : B}
    (hy : x ^ 2 = algebraMap R B r * y) :
    x.1.fst * x.1.fst + h * x.1.snd * x.1.snd = algebraMap R F r * y.1.fst := by
  have h1 := congrArg (fun z : B => z.1.fst) hy
  rw [sq] at h1
  change x.1.fst * x.1.fst + h * x.1.snd * x.1.snd = algebraMap R F r * y.1.fst + h * 0 * y.1.snd at h1
  rw [mul_zero, zero_mul, add_zero] at h1; exact h1

private lemma subalgebra_quadExt_eq_algebraMap_mul {R F : Type u} [CommRing R] [Field F]
    [Algebra R F] {h : F} {B : Subalgebra R (QuadExt F h)} {r : R} {x z : B}
    (hfst : x.1.fst = algebraMap R F r * z.1.fst) (hsnd : x.1.snd = algebraMap R F r * z.1.snd) :
    x = algebraMap R B r * z := by
  apply Subtype.ext; apply QuadExt.ext
  · change x.1.fst = algebraMap R F r * z.1.fst + h * 0 * z.1.snd; rw [mul_zero, zero_mul, add_zero]; exact hfst
  · change x.1.snd = algebraMap R F r * z.1.snd + 0 * z.1.fst; rw [zero_mul, add_zero]; exact hsnd

private lemma oddAnnulus_hmul_mem {R F : Type u} [CommRing R] [Field F] [Algebra R F]
    (A : Subalgebra R F) {u w : F} (hu : u ∈ A) (huw : u * w ∈ A) (huw2 : u * w ^ 2 ∈ A)
    {m₁ m₂ : F} (hm₁ : m₁ ∈ Submodule.span A ({(1 : F), w} : Set F))
    (hm₂ : m₂ ∈ Submodule.span A ({(1 : F), w} : Set F)) :
    u * (m₁ * m₂) ∈ A := by
  obtain ⟨p₁, q₁, rfl⟩ := Submodule.mem_span_pair.mp hm₁
  obtain ⟨p₂, q₂, rfl⟩ := Submodule.mem_span_pair.mp hm₂
  change u * ((p₁.1 * 1 + q₁.1 * w) * (p₂.1 * 1 + q₂.1 * w)) ∈ A
  rw [annulus_odd_mul_id]
  exact add_mem (add_mem (mul_mem (mul_mem p₁.2 p₂.2) hu)
    (mul_mem (add_mem (mul_mem p₁.2 q₂.2) (mul_mem q₁.2 p₂.2)) huw))
    (mul_mem (mul_mem q₁.2 q₂.2) huw2)

private lemma oddAnnulus_sq_dvd {R F k : Type u} [CommRing R] [Field F] [Field k]
    [Algebra R F] (A : Subalgebra R F) (ϖ : R) (h_t : ℕ) (hht : 1 ≤ h_t)
    (u v W g f₀ : F) (hu_ne : u ≠ 0) (hg_ne : g ≠ 0)
    (hu_mem : u ∈ A) (hv_mem : v ∈ A) (hW_mem : W ∈ A)
    (huv : u * v = algebraMap R F (ϖ ^ (2 * h_t))) (hsq_u : g ^ 2 * f₀ = u * W)
    (evU evV : A →+* RatFunc k) (wU wV : Polynomial k)
    (hwU : wU.eval 0 ≠ 0) (hwV : wV.eval 0 ≠ 0)
    (hevU_ϖ : evU (algebraMap R A ϖ) = 0) (hevU_u : evU ⟨u, hu_mem⟩ = ratX k)
    (hevU_v : evU ⟨v, hv_mem⟩ = 0) (hevU_W : evU ⟨W, hW_mem⟩ = algebraMap (Polynomial k) (RatFunc k) wU)
    (hevV_ϖ : evV (algebraMap R A ϖ) = 0) (hevV_u : evV ⟨u, hu_mem⟩ = 0)
    (hevV_v : evV ⟨v, hv_mem⟩ = ratX k) (hevV_W : evV ⟨W, hW_mem⟩ = algebraMap (Polynomial k) (RatFunc k) wV)
    (hker_both : ∀ a : A, evU a = 0 ∧ evV a = 0 → algebraMap R A ϖ ∣ a)
    (hker_U : ∀ p : A, evU p = 0 → ∃ pw pv : A, p = algebraMap R A ϖ * pw + ⟨v, hv_mem⟩ * pv)
    (hker_V : ∀ q : A, evV q = 0 → ∃ qw qu : A, q = algebraMap R A ϖ * qw + ⟨u, hu_mem⟩ * qu)
    (B : Subalgebra R (QuadExt F f₀))
    (hB_mem : ∀ z : QuadExt F f₀, z ∈ B ↔
      z.fst ∈ A ∧ z.snd / g ∈ Submodule.span A ({(1 : F), algebraMap R F (ϖ ^ h_t) / u} : Set F)) :
    ∀ x : B, algebraMap R B ϖ ∣ x ^ 2 → algebraMap R B ϖ ∣ x := by
  let w : F := algebraMap R F (ϖ ^ h_t) / u
  let M : Submodule A F := Submodule.span A ({(1 : F), w} : Set F)
  rintro x ⟨y, hy⟩
  have hx2 : x.1.fst ∈ A ∧ x.1.snd / g ∈ M := (hB_mem x.1).mp x.2
  have hy2 : y.1.fst ∈ A ∧ y.1.snd / g ∈ M := (hB_mem y.1).mp y.2
  let a : A := ⟨x.1.fst, hx2.1⟩
  obtain ⟨p₁, q₁, hpq⟩ := Submodule.mem_span_pair.mp hx2.2
  have hsnd_div : x.1.snd / g = p₁.1 + q₁.1 * w := by
    have h1 : x.1.snd / g = p₁.1 * 1 + q₁.1 * w := hpq.symm; rwa [mul_one] at h1
  have huw : u * w = algebraMap R F (ϖ ^ h_t) := mul_div_cancel₀ _ hu_ne
  have huw2 : u * w ^ 2 = v := by
    dsimp only [w]
    have h' : algebraMap R F (ϖ ^ (2 * h_t)) = (algebraMap R F (ϖ ^ h_t)) ^ 2 := by rw [← map_pow, ← pow_mul, mul_comm]
    rw [div_pow, ← h', ← huv, ← mul_div_assoc, sq, mul_div_mul_left _ _ hu_ne, mul_div_cancel_left₀ _ hu_ne]
  have hfst_eq : a ^ 2 + ⟨W, hW_mem⟩ *
      (⟨u, hu_mem⟩ * p₁ ^ 2 + 2 * algebraMap R A (ϖ ^ h_t) * p₁ * q₁ + ⟨v, hv_mem⟩ * q₁ ^ 2) =
      algebraMap R A ϖ * ⟨y.1.fst, hy2.1⟩ := by
    apply Subtype.ext
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
    have h2A : ((2 : A) : F) = 2 := by rw [← one_add_one_eq_two, Subalgebra.coe_add, Subalgebra.coe_one, one_add_one_eq_two]
    have h3 : f₀ * x.1.snd * x.1.snd = W * (u * (x.1.snd / g) ^ 2) := by rw [mul_sq_div_sq_cancel hg_ne, hsq_u, mul_comm u, mul_assoc]
    have h4 : u * (x.1.snd / g) ^ 2 = u * p₁.1 ^ 2 + 2 * algebraMap R F (ϖ ^ h_t) * p₁.1 * q₁.1 + v * q₁.1 ^ 2 := by
      rw [hsnd_div, annulus_odd_sq_id, huw, huw2]
    rw [h2A, ← h4, ← h3, sq]; exact subalgebra_quadExt_sq_eq_algebraMap_mul_fst hy
  have hU_eq : (evU a) ^ 2 + ratX k * algebraMap (Polynomial k) (RatFunc k) wU * (evU p₁) ^ 2 = 0 := by
    have h1 := congrArg evU hfst_eq
    simp only [evU.map_add, evU.map_mul, evU.map_pow, (algebraMap R A).map_pow,
      hevU_ϖ, hevU_u, hevU_v, hevU_W, zero_pow (by omega : h_t ≠ 0), mul_zero, zero_mul, add_zero] at h1
    rw [mul_comm (ratX k), mul_assoc]; exact h1
  have hV_eq : (evV a) ^ 2 + ratX k * algebraMap (Polynomial k) (RatFunc k) wV * (evV q₁) ^ 2 = 0 := by
    have h1 := congrArg evV hfst_eq
    simp only [evV.map_add, evV.map_mul, evV.map_pow, (algebraMap R A).map_pow,
      hevV_ϖ, hevV_u, hevV_v, hevV_W, zero_pow (by omega : h_t ≠ 0), mul_zero, zero_mul, zero_add] at h1
    rw [mul_comm (ratX k), mul_assoc]; exact h1
  obtain ⟨haU, hpU⟩ := ratFunc_sq_add_X_mul_eq_zero hwU hU_eq
  obtain ⟨haV, hqV⟩ := ratFunc_sq_add_X_mul_eq_zero hwV hV_eq
  obtain ⟨a', ha'⟩ := hker_both a ⟨haU, haV⟩
  obtain ⟨p_w, p_v, hp_decomp⟩ := hker_U p₁ hpU
  obtain ⟨q_w, q_u, hq_decomp⟩ := hker_V q₁ hqV
  let c1 : A := p_w + algebraMap R A (ϖ ^ (h_t - 1)) * q_u
  let c2 : A := q_w + algebraMap R A (ϖ ^ (h_t - 1)) * p_v
  let m' : F := c1.1 + c2.1 * w
  have hm'_mem : m' ∈ M := add_mem
    (by have hm := M.smul_mem c1 (Submodule.subset_span (Set.mem_insert (1 : F) {w})); change c1.1 * 1 ∈ M at hm; rwa [mul_one] at hm)
    (M.smul_mem c2 (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  refine ⟨⟨⟨a'.1, m' * g⟩, (hB_mem _).mpr ⟨a'.2, by rw [mul_div_cancel_right₀ _ hg_ne]; exact hm'_mem⟩⟩,
    subalgebra_quadExt_eq_algebraMap_mul (congrArg Subtype.val ha') ?_⟩
  have hsnd : x.1.snd = (p₁.1 + q₁.1 * w) * g := by rw [← hsnd_div, div_mul_cancel₀ _ hg_ne]
  rw [hsnd, ← mul_assoc]; congr 1
  have hp1 : p₁.1 = algebraMap R F ϖ * p_w.1 + v * p_v.1 := congrArg Subtype.val hp_decomp
  have hq1 : q₁.1 = algebraMap R F ϖ * q_w.1 + u * q_u.1 := congrArg Subtype.val hq_decomp
  have hϖ_split : algebraMap R F (ϖ ^ h_t) = algebraMap R F ϖ * algebraMap R F (ϖ ^ (h_t - 1)) := by
    rw [← map_mul, ← pow_succ', show h_t - 1 + 1 = h_t by omega]
  have hv_w : v = algebraMap R F ϖ * algebraMap R F (ϖ ^ (h_t - 1)) * w := by
    dsimp only [w]
    have h1 : algebraMap R F (ϖ ^ (2 * h_t)) = algebraMap R F ϖ * algebraMap R F (ϖ ^ (h_t - 1)) * algebraMap R F (ϖ ^ h_t) := by
      rw [← hϖ_split, ← map_mul, ← pow_add, show h_t + h_t = 2 * h_t by omega]
    rw [← mul_div_assoc, ← h1, ← huv, mul_div_cancel_left₀ _ hu_ne]
  rw [hp1, hq1, hv_w]; dsimp only [m', c1, c2]
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
  exact annulus_odd_div_id (huw.trans hϖ_split)

/-- For any finite extension `L/K` over `ℚ_[p]` with `p > 2`, `‖(2 : L)‖ = 1`. -/
lemma norm_two_eq_one {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] :
    ‖(2 : L)‖ = 1 := by
  let _ : NormedAlgebra ℚ_[p] L := NormedAlgebra.restrictScalars ℚ_[p] K L
  have _ : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FiniteDimensional ℚ_[p] L := Module.Finite.trans K L
  have _ : CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p :=
    (localFieldData_of_padicExt p L).2.2.2.2
  exact norm_two_eq_one_of_residue_charP (p := p) hp

end Helpers

section QuadCoverSubalgebra

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)} (c : K) (f : K[X])

/-- Ambient function-field carrier `KH := QuadExt (RatFunc L) (fRat c_L f_L)`. -/
abbrev CoverAmbientField (L : IntermediateField K (NormedAlgCl K)) (c : K) (f : K[X]) : Type u :=
  QuadExt (RatFunc L) (fRat (algebraMap K L c) (f.map (algebraMap K L)))

/-- Explicit `𝒪_L`-subalgebra of `CoverAmbientField L c f` with carrier `{x | x.fst ∈ A ∧ x.snd / g ∈ A}`,
canonically isomorphic to `QuadExt A ⟨g^2 * fRat, hsq⟩`. -/
def quadCoverSubalgebra (A : Subalgebra (normRingOfIntegers L) (RatFunc L))
    (g : RatFunc L) (hg_ne : g ≠ 0)
    (hsq : g ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈ A) :
    Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f) where
  carrier := { x | x.fst ∈ A ∧ x.snd / g ∈ A }
  mul_mem' := fun {x y} hx hy => by
    refine ⟨?_, ?_⟩
    · change x.fst * y.fst + fRat (algebraMap K L c) (f.map (algebraMap K L)) * x.snd * y.snd ∈ A
      rw [mul_sq_div_cancel hg_ne]
      exact add_mem (mul_mem hx.1 hy.1) (mul_mem (mul_mem hsq hx.2) hy.2)
    · change (x.fst * y.snd + x.snd * y.fst) / g ∈ A
      rw [add_div, mul_div_assoc, mul_div_right_comm]
      exact add_mem (mul_mem hx.1 hy.2) (mul_mem hx.2 hy.1)
  one_mem' := ⟨one_mem A, by change (0 : RatFunc L) / g ∈ A; rw [zero_div]; exact zero_mem A⟩
  add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, by rw [quadExt_add_snd, add_div]; exact add_mem hx.2 hy.2⟩
  zero_mem' := ⟨zero_mem A, by change (0 : RatFunc L) / g ∈ A; rw [zero_div]; exact zero_mem A⟩
  algebraMap_mem' r := ⟨A.algebraMap_mem r, by change (0 : RatFunc L) / g ∈ A; rw [zero_div]; exact zero_mem A⟩

/-- Ring isomorphism `QuadExt A ⟨g^2 * fRat, hsq⟩ ≃+* quadCoverSubalgebra c f A g hg_ne hsq`. -/
def quadCoverEquivQuadExt (A : Subalgebra (normRingOfIntegers L) (RatFunc L))
    (g : RatFunc L) (hg_ne : g ≠ 0)
    (hsq : g ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈ A) :
    QuadExt A ⟨g ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)), hsq⟩ ≃+*
      quadCoverSubalgebra (L := L) c f A g hg_ne hsq where
  toFun x := ⟨⟨x.fst.1, x.snd.1 * g⟩, x.fst.2, by rw [mul_div_cancel_right₀ _ hg_ne]; exact x.snd.2⟩
  invFun y := ⟨⟨y.1.fst, y.2.1⟩, ⟨y.1.snd / g, y.2.2⟩⟩
  left_inv x := QuadExt.ext (Subtype.ext rfl) (Subtype.ext (mul_div_cancel_right₀ _ hg_ne))
  right_inv y := Subtype.ext (QuadExt.ext rfl (div_mul_cancel₀ _ hg_ne))
  map_mul' x y := Subtype.ext (QuadExt.ext
    (by change x.fst.1 * y.fst.1 + (g ^ 2 * fRat _ _) * x.snd.1 * y.snd.1 =
          x.fst.1 * y.fst.1 + fRat _ _ * (x.snd.1 * g) * (y.snd.1 * g); ring)
    (by change (x.fst.1 * y.snd.1 + x.snd.1 * y.fst.1) * g =
          x.fst.1 * (y.snd.1 * g) + (x.snd.1 * g) * y.fst.1; ring))
  map_add' x y := Subtype.ext (QuadExt.ext rfl (by change (x.snd.1 + y.snd.1) * g = x.snd.1 * g + y.snd.1 * g; ring))

/-- `quadCoverSubalgebra` is finite (free of rank 2) over `A`. -/
lemma quadCoverSubalgebra_finite (A : Subalgebra (normRingOfIntegers L) (RatFunc L))
    (g : RatFunc L) (hg_ne : g ≠ 0)
    (hsq : g ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈ A) :
    let incl : A →+* quadCoverSubalgebra (L := L) c f A g hg_ne hsq :=
      { toFun := fun a => ⟨⟨a.1, 0⟩, a.2, by rw [zero_div]; exact zero_mem A⟩
        map_one' := rfl, map_mul' := fun _ _ => by apply Subtype.ext; apply QuadExt.ext <;> simp
        map_zero' := rfl, map_add' := fun _ _ => by apply Subtype.ext; apply QuadExt.ext <;> simp }
    let _ : Algebra A (quadCoverSubalgebra (L := L) c f A g hg_ne hsq) := incl.toAlgebra
    Module.Finite A (quadCoverSubalgebra (L := L) c f A g hg_ne hsq) := by
  intro incl _
  let B := quadCoverSubalgebra (L := L) c f A g hg_ne hsq
  let y_g : B := ⟨⟨0, g⟩, zero_mem A, by rw [div_self hg_ne]; exact one_mem A⟩
  let S_fin : Finset B := {1, y_g}
  refine Module.Finite.of_fg_top ⟨S_fin, eq_top_iff.mpr fun x _ => ?_⟩
  have hmem := add_mem
    (Submodule.smul_mem (Submodule.span A (S_fin : Set B)) (⟨x.1.fst, x.2.1⟩ : A)
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))))
    (Submodule.smul_mem (Submodule.span A (S_fin : Set B)) (⟨x.1.snd / g, x.2.2⟩ : A)
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
  convert hmem using 1
  apply Subtype.ext; apply QuadExt.ext
  · change x.1.fst = (x.1.fst * 1 + fRat (algebraMap K L c) (f.map (algebraMap K L)) * 0 * 0) +
      (x.1.snd / g * 0 + fRat (algebraMap K L c) (f.map (algebraMap K L)) * 0 * g)
    simp only [mul_one, mul_zero, zero_mul, add_zero]
  · change x.1.snd = (x.1.fst * 0 + 0 * 1) + (x.1.snd / g * g + 0 * 0)
    simp only [mul_zero, zero_mul, add_zero, zero_add, div_mul_cancel₀ _ hg_ne]

/-- Reducedness criterion mod `ϖ` for `quadCoverSubalgebra`: if a family of homs `ev_j : A →+* RatFunc k_L`
has common kernel `(ϖ)` and maps `g^2 * fRat` to nonzero elements (with `2 ≠ 0` in `k_L`), then
`B / ϖ B` is reduced. -/
lemma quadCoverSubalgebra_reduced_mod_varpi (ϖ : normRingOfIntegers L) (hp2 : (2 : resFieldL L) ≠ 0)
    (A : Subalgebra (normRingOfIntegers L) (RatFunc L))
    (g : RatFunc L) (hg_ne : g ≠ 0)
    (hsq : g ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈ A)
    {ι : Type*} (ev : ι → (A →+* RatFunc (resFieldL L)))
    (hker : ∀ a : A, (∀ j, ev j a = 0) ↔ algebraMap (normRingOfIntegers L) A ϖ ∣ a)
    (hh_ne : ∀ j, ev j ⟨g ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)), hsq⟩ ≠ 0) :
    IsReduced (quadCoverSubalgebra (L := L) c f A g hg_ne hsq ⧸
      Ideal.span ({algebraMap (normRingOfIntegers L) (quadCoverSubalgebra (L := L) c f A g hg_ne hsq) ϖ} : Set _)) := by
  refine isReduced_quot_span_singleton_of_sq_dvd _
    (quadCover_sq_dvd_of_family ϖ hp2 ⟨_, hsq⟩ (quadCoverEquivQuadExt (L := L) c f A g hg_ne hsq) ?_ ev hker hh_ne)
  exact QuadExt.ext (Subtype.ext rfl) (Subtype.ext (zero_div g))

/-- Dite-free odd-annulus `𝒪_L`-subalgebra of `CoverAmbientField L c f` (matching `coverRingAn` for odd `|t|`). -/
private def oddCoverSubalgebra (A : Subalgebra (normRingOfIntegers L) (RatFunc L))
    (ϖ : normRingOfIntegers L) (h_t : ℕ) (u v W g : RatFunc L) (hu_ne : u ≠ 0) (hg_ne : g ≠ 0)
    (hu_mem : u ∈ A) (hv_mem : v ∈ A) (hW_mem : W ∈ A)
    (huv : u * v = algebraMap (normRingOfIntegers L) (RatFunc L) (ϖ ^ (2 * h_t)))
    (hsq_u : g ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) = u * W) :
    Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f) where
  carrier := { x | x.fst ∈ A ∧ x.snd / g ∈ Submodule.span A
    ({(1 : RatFunc L), algebraMap (normRingOfIntegers L) (RatFunc L) (ϖ ^ h_t) / u} : Set (RatFunc L)) }
  mul_mem' := fun {x y} hx hy => by
    let w : RatFunc L := algebraMap (normRingOfIntegers L) (RatFunc L) (ϖ ^ h_t) / u
    let M : Submodule A (RatFunc L) := Submodule.span A ({(1 : RatFunc L), w} : Set (RatFunc L))
    have huw : u * w ∈ A := by dsimp only [w]; rw [mul_div_cancel₀ _ hu_ne]; exact A.algebraMap_mem _
    have huw2 : u * w ^ 2 ∈ A := by
      dsimp only [w]
      have h' : algebraMap (normRingOfIntegers L) (RatFunc L) (ϖ ^ (2 * h_t)) = (algebraMap (normRingOfIntegers L) (RatFunc L) (ϖ ^ h_t)) ^ 2 := by
        rw [← map_pow, ← pow_mul, mul_comm]
      rw [div_pow, ← h', ← huv, ← mul_div_assoc, sq, mul_div_mul_left _ _ hu_ne, mul_div_cancel_left₀ _ hu_ne]; exact hv_mem
    refine ⟨?_, ?_⟩
    · change x.fst * y.fst + fRat (algebraMap K L c) (f.map (algebraMap K L)) * x.snd * y.snd ∈ A
      rw [mul_sq_div_cancel hg_ne, hsq_u, mul_comm u W, mul_assoc W, mul_assoc W, mul_assoc u]
      exact add_mem (mul_mem hx.1 hy.1) (mul_mem hW_mem (oddAnnulus_hmul_mem A hu_mem huw huw2 hx.2 hy.2))
    · change (x.fst * y.snd + x.snd * y.fst) / g ∈ M
      rw [add_div, mul_div_assoc, mul_div_right_comm, mul_comm (x.snd / g) y.fst]
      exact add_mem (M.smul_mem ⟨x.fst, hx.1⟩ hy.2) (M.smul_mem ⟨y.fst, hy.1⟩ hx.2)
  one_mem' := ⟨one_mem A, by change (0 : RatFunc L) / g ∈ _; rw [zero_div]; exact zero_mem _⟩
  add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, by rw [quadExt_add_snd, add_div]; exact add_mem hx.2 hy.2⟩
  zero_mem' := ⟨zero_mem A, by change (0 : RatFunc L) / g ∈ _; rw [zero_div]; exact zero_mem _⟩
  algebraMap_mem' r := ⟨A.algebraMap_mem r, by change (0 : RatFunc L) / g ∈ _; rw [zero_div]; exact zero_mem _⟩

private lemma oddCoverSubalgebra_reduced_mod_varpi (ϖ : normRingOfIntegers L)
    (A : Subalgebra (normRingOfIntegers L) (RatFunc L)) (h_t : ℕ) (hht : 1 ≤ h_t)
    (u v W g : RatFunc L) (hu_ne : u ≠ 0) (hg_ne : g ≠ 0)
    (hu_mem : u ∈ A) (hv_mem : v ∈ A) (hW_mem : W ∈ A)
    (huv : u * v = algebraMap (normRingOfIntegers L) (RatFunc L) (ϖ ^ (2 * h_t)))
    (hsq_u : g ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) = u * W)
    (evU evV : A →+* RatFunc (resFieldL L)) (wU wV : Polynomial (resFieldL L))
    (hwU : wU.eval 0 ≠ 0) (hwV : wV.eval 0 ≠ 0)
    (hevU_ϖ : evU (algebraMap (normRingOfIntegers L) A ϖ) = 0) (hevU_u : evU ⟨u, hu_mem⟩ = ratX (resFieldL L))
    (hevU_v : evU ⟨v, hv_mem⟩ = 0) (hevU_W : evU ⟨W, hW_mem⟩ = algebraMap (Polynomial (resFieldL L)) (RatFunc (resFieldL L)) wU)
    (hevV_ϖ : evV (algebraMap (normRingOfIntegers L) A ϖ) = 0) (hevV_u : evV ⟨u, hu_mem⟩ = 0)
    (hevV_v : evV ⟨v, hv_mem⟩ = ratX (resFieldL L)) (hevV_W : evV ⟨W, hW_mem⟩ = algebraMap (Polynomial (resFieldL L)) (RatFunc (resFieldL L)) wV)
    (hker_both : ∀ a : A, evU a = 0 ∧ evV a = 0 → algebraMap (normRingOfIntegers L) A ϖ ∣ a)
    (hker_U : ∀ p : A, evU p = 0 → ∃ pw pv : A, p = algebraMap (normRingOfIntegers L) A ϖ * pw + ⟨v, hv_mem⟩ * pv)
    (hker_V : ∀ q : A, evV q = 0 → ∃ qw qu : A, q = algebraMap (normRingOfIntegers L) A ϖ * qw + ⟨u, hu_mem⟩ * qu) :
    IsReduced (oddCoverSubalgebra (L := L) c f A ϖ h_t u v W g hu_ne hg_ne hu_mem hv_mem hW_mem huv hsq_u ⧸
      Ideal.span ({(algebraMap (normRingOfIntegers L)
        (oddCoverSubalgebra (L := L) c f A ϖ h_t u v W g hu_ne hg_ne hu_mem hv_mem hW_mem huv hsq_u) ϖ)} : Set _)) :=
  isReduced_quot_span_singleton_of_sq_dvd _
    (oddAnnulus_sq_dvd A ϖ h_t hht u v W g _ hu_ne hg_ne hu_mem hv_mem hW_mem huv hsq_u
      evU evV wU wV hwU hwV hevU_ϖ hevU_u hevU_v hevU_W hevV_ϖ hevV_u hevV_v hevV_W
      hker_both hker_U hker_V _ (fun _ => Iff.rfl))

/-- Factorization of `fRat c_L f_L` into linear factors over a splitting field `L`. -/
lemma fRat_eq_prod_roots (hf_mon : f.Monic) (hf_sep : f.Separable)
    (hf_splits : (f.map (algebraMap K L)).Splits) :
    fRat (algebraMap K L c) (f.map (algebraMap K L)) =
      ratC (algebraMap K L c) * ∏ r ∈ polyRootSetIn L f, (ratX L - ratC r) := by
  dsimp only [fRat]; congr 1
  have hfL_mon : (f.map (algebraMap K L)).Monic := hf_mon.map (algebraMap K L)
  have hnodup : (f.map (algebraMap K L)).roots.Nodup := Polynomial.nodup_roots hf_sep.map
  have hfac : f.map (algebraMap K L) = ∏ r ∈ polyRootSetIn L f, (Polynomial.X - Polynomial.C r) := by
    rw [Finset.prod_eq_multiset_prod, polyRootSetIn, Polynomial.aroots_def,
      Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    exact hf_splits.eq_prod_roots_of_monic hfL_mon
  conv_lhs => rw [hfac]
  rw [map_prod]
  exact Finset.prod_congr rfl fun r _ => by rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; rfl

end QuadCoverSubalgebra

section AnnulusEvalHelpers

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)}
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])

private lemma evAnU_uCoord (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    evAnU ϖ hϖ f t ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = ratX (resFieldL L) := by
  have hloc : evAnU ϖ hϖ f t ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ =
      algebraMap (Polynomial (resFieldL L)) (RatFunc (resFieldL L))
        (evAnPreU ϖ hϖ f t ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩) :=
    locReduceRatFunc_algebraMap (ringAnPre_le_ringAn ϖ hϖ f t) _ (ringAn_isLoc_ringAnPre ϖ hϖ f t)
      (evAnPreU ϖ hϖ f t) _ ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  rw [hloc]; dsimp only [evAnPreU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [ringAnPreNF_eq_of ϖ hϖ f t (a := Polynomial.X) (b := 0) (by simp)]
  dsimp only; rw [Polynomial.map_X, RatFunc.algebraMap_X]

private lemma evAnV_vCoord (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    evAnV ϖ hϖ f t ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ = ratX (resFieldL L) := by
  have hloc : evAnV ϖ hϖ f t ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ =
      algebraMap (Polynomial (resFieldL L)) (RatFunc (resFieldL L))
        (evAnPreV ϖ hϖ f t ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩) :=
    locReduceRatFunc_algebraMap (ringAnPre_le_ringAn ϖ hϖ f t) _ (ringAn_isLoc_ringAnPre ϖ hϖ f t)
      (evAnPreV ϖ hϖ f t) _ ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  rw [hloc]; dsimp only [evAnPreV, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [ringAnPreNF_eq_of ϖ hϖ f t (a := 0) (b := 1) (by simp)]
  dsimp only; simp only [Polynomial.coeff_zero, Polynomial.C_0, zero_add, mul_one, Polynomial.map_X, RatFunc.algebraMap_X]

private lemma evAnU_denomAn (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    evAnU ϖ hϖ f t ⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩ =
      algebraMap (Polynomial (resFieldL L)) (RatFunc (resFieldL L))
        (evAnPreU ϖ hϖ f t ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩) :=
  locReduceRatFunc_algebraMap (ringAnPre_le_ringAn ϖ hϖ f t) _ (ringAn_isLoc_ringAnPre ϖ hϖ f t)
    (evAnPreU ϖ hϖ f t) _ ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩

private lemma evAnV_denomAn (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    evAnV ϖ hϖ f t ⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩ =
      algebraMap (Polynomial (resFieldL L)) (RatFunc (resFieldL L))
        (evAnPreV ϖ hϖ f t ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩) :=
  locReduceRatFunc_algebraMap (ringAnPre_le_ringAn ϖ hϖ f t) _ (ringAn_isLoc_ringAnPre ϖ hϖ f t)
    (evAnPreV ϖ hϖ f t) _ ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩

end AnnulusEvalHelpers

section ExplicitCoverRings

variable {p : ℕ} [Fact p.Prime]
  {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ)
  (c : K) (f : K[X])

/-- Auxiliary `1 + 𝔪_L` square root `γ_t` for an annulus chart `t`, satisfying
`γ_t^2 = c * ϖ^{d_s |s|} * ∏_{r ∈ R \ s} (r_t - r)` and `‖γ_t / S.β s - 1‖ < 1`. -/
lemma exists_annulus_gamma (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let s := parentProper f t
    ∃ γ : L, γ ≠ 0 ∧
      γ ^ 2 = algebraMap K L c *
        (∏ r ∈ (polyRootSetIn L f) \ s.1, (finsetCenter t.1.1 - r)) *
        (ϖ : L) ^ (clusterDepth ϖ hϖ f s * (s.1.card : ℤ)) ∧
      ‖γ / S.β s - 1‖ < 1 := by
  intro s
  have hrt_s : finsetCenter t.1.1 ∈ s.1 :=
    (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1).1 (finsetCenter_mem t.1.2.1.2.1)
  have hratio_lt : ‖(∏ r ∈ (polyRootSetIn L f) \ s.1, ((finsetCenter t.1.1 - r) / (finsetCenter s.1 - r))) - 1‖ < 1 := by
    refine norm_prod_one_add_lt_one _ _ fun r hr => ?_
    have hsr_ne : finsetCenter s.1 - r ≠ 0 := sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ finsetCenter_mem s.2.1.2.1)
    rw [show (finsetCenter t.1.1 - r) / (finsetCenter s.1 - r) - 1 = (finsetCenter t.1.1 - finsetCenter s.1) / (finsetCenter s.1 - r) by
      rw [div_sub_one hsr_ne]; ring, norm_div]
    have h1 := norm_sub_le_clusterDiam f s hrt_s (finsetCenter_mem s.2.1.2.1)
    have h2 := clusterDiam_lt_norm_sub_ext f s (finsetCenter_mem s.2.1.2.1) (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2
    exact (div_lt_one (lt_of_lt_of_le (clusterDiam_pos f s) h2.le)).mpr (lt_of_le_of_lt h1 h2)
  let _ : NormedAlgebra ℚ_[p] L := NormedAlgebra.restrictScalars ℚ_[p] K L
  have _ : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FiniteDimensional ℚ_[p] L := Module.Finite.trans K L
  have hlocL := localFieldData_of_padicExt p L; have _ : CompleteSpace L := hlocL.2.1
  have _ : CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p := hlocL.2.2.2.2
  obtain ⟨u, hu_sq, hu_lt⟩ := exists_sq_one_add_maxIdeal (p := p) hp hratio_lt
  refine ⟨S.β s * u, mul_ne_zero (S.β_ne s) (fun h0 => by rw [h0, zero_sub, norm_neg, norm_one] at hu_lt; exact lt_irrefl _ hu_lt), ?_, ?_⟩
  · rw [mul_pow, S.β_sq s, hu_sq, Finset.prod_div_distrib]
    have hne : (∏ r ∈ (polyRootSetIn L f) \ s.1, (finsetCenter s.1 - r)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr => sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ finsetCenter_mem s.2.1.2.1)
    rw [mul_right_comm _ ((ϖ : L) ^ _), mul_assoc (algebraMap K L c), mul_div_cancel₀ _ hne]
  · rw [mul_div_cancel_left₀ _ (S.β_ne s)]; exact hu_lt

lemma coverRingInf_sq_eq (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    ((zInfCoord ϖ hϖ f hR2) ^ (f.natDegree / 2) / ratC (S.β (rootProper f hR2))) ^ 2 *
      fRat (algebraMap K L c) (f.map (algebraMap K L)) = denomInf ϖ hϖ f hR2 := by
  let R0 := rootProper f hR2; have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hcard : (polyRootSetIn L f).card = 2 * (f.natDegree / 2) := by
    have hc := polyRootSetIn_card L hf_sep hf_splits; obtain ⟨k, hk⟩ := hf_even; omega
  dsimp only [denomInf]
  change ((zInfCoord ϖ hϖ f hR2) ^ (f.natDegree / 2) / ratC (S.β R0)) ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) = _
  rw [fRat_eq_prod_roots c f hf_mon hf_sep hf_splits, Finset.prod_congr rfl (fun r _ => one_sub_rootOffset_mul_zInf ϖ hϖ f hR2 r),
    Finset.prod_div_distrib, Finset.prod_const, div_pow, ← pow_mul,
    show f.natDegree / 2 * 2 = 2 * (f.natDegree / 2) by ring, ← hcard, ← map_pow, S.β_sq R0]
  have hsdiff : (polyRootSetIn L f) \ R0.1 = ∅ := Finset.sdiff_self _
  rw [hsdiff, Finset.prod_empty, mul_one, map_mul, zpow_mul, zpow_natCast, map_pow]; dsimp only [zInfCoord, xCoord]; rw [inv_div, div_pow]
  have hne1 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f R0) ≠ 0 := (_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
  have hne2 : ratX L - ratC (finsetCenter R0.1) ≠ 0 := ratX_sub_ratC_ne_zero _
  have hc_ne : ratC (algebraMap K L c) ≠ 0 := by
    intro h0; apply S.β_ne R0; have h1 := S.β_sq R0; rw [hsdiff, Finset.prod_empty, mul_one] at h1
    have hc0 : algebraMap K L c = 0 := RatFunc.C_injective (h0.trans (map_zero _).symm)
    rw [hc0, zero_mul] at h1; exact sq_eq_zero_iff.mp h1
  have hden1 : ratC (algebraMap K L c) * (ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f R0)) ^ (polyRootSetIn L f).card ≠ 0 :=
    mul_ne_zero hc_ne (pow_ne_zero _ hne1)
  have hden2 : (ratX L - ratC (finsetCenter R0.1)) ^ (polyRootSetIn L f).card ≠ 0 := pow_ne_zero _ hne2
  dsimp only [R0] at hden1 hden2 ⊢
  rw [show (rootProper f hR2).1.card = (polyRootSetIn L f).card from rfl, div_div, div_mul_eq_mul_div,
    div_eq_div_iff (mul_ne_zero hden2 hden1) hden2]; ring

/-- Explicit `coverRingInf` (`∞`-chart): `quadCoverSubalgebra` over `ringInf` with `g = z_∞^m / β_R`. -/
def coverRingInf (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f) :=
  let R0 := rootProper f hR2; let m := f.natDegree / 2; let g : RatFunc L := (zInfCoord ϖ hϖ f hR2) ^ m / ratC (S.β R0)
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hz_ne : zInfCoord ϖ hϖ f hR2 ≠ 0 := inv_ne_zero (div_ne_zero (ratX_sub_ratC_ne_zero _) ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)))
  have hg_ne : g ≠ 0 := div_ne_zero (pow_ne_zero m hz_ne) ((_root_.map_ne_zero _).mpr (S.β_ne R0))
  quadCoverSubalgebra c f (ringInf ϖ hϖ f hR2) g hg_ne
    ((coverRingInf_sq_eq (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2).symm ▸
      ringInfPre_le_ringInf ϖ hϖ f hR2 (denomInf_mem_ringInfPre ϖ hϖ f hR2))

lemma coverRingSm_sq_eq (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (s : ProperCluster L f) :
    ((ratC (S.β s))⁻¹) ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) =
      (∏ r ∈ singChildRoots f s, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))) *
        denomSm ϖ hϖ f s := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hunion1 : singChildRoots f s ∪ properChildRoots f s = s.1 := by
    ext r; simp only [Finset.mem_union, singChildRoots, Finset.mem_sdiff]
    by_cases hrp : r ∈ properChildRoots f s
    · obtain ⟨t, ht, hrt⟩ := Finset.mem_biUnion.mp hrp
      have hrs := (Finset.ssubset_iff_subset_ne.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.2.2.1).1 hrt
      simp [hrp, hrs]
    · simp [hrp]
  have hdisj1 : Disjoint (singChildRoots f s) (properChildRoots f s) := Finset.sdiff_disjoint
  have hunion2 : s.1 ∪ ((polyRootSetIn L f) \ s.1) = polyRootSetIn L f := Finset.union_sdiff_of_subset s.2.1.1
  have hdisj2 : Disjoint s.1 ((polyRootSetIn L f) \ s.1) := Finset.disjoint_sdiff
  dsimp only [denomSm]; rw [fRat_eq_prod_roots c f hf_mon hf_sep hf_splits]
  have hprod_split : (∏ r ∈ polyRootSetIn L f, (ratX L - ratC r)) = (∏ r ∈ singChildRoots f s, (ratX L - ratC r)) *
      (∏ r ∈ properChildRoots f s, (ratX L - ratC r)) * (∏ r ∈ (polyRootSetIn L f) \ s.1, (ratX L - ratC r)) := by
    rw [← Finset.prod_union hdisj1, hunion1, ← Finset.prod_union hdisj2, hunion2]
  rw [hprod_split, inv_pow, ← map_pow, S.β_sq s, Finset.prod_congr rfl (fun r _ => xCoord_sub_rootOffset ϖ hϖ f s r),
    Finset.prod_congr rfl (fun r _ => xCoord_sub_rootOffset ϖ hϖ f s r),
    Finset.prod_congr rfl (fun r hr => one_add_ext_mul_xCoord ϖ hϖ f s (Finset.mem_sdiff.mp hr).2)]
  simp only [Finset.prod_div_distrib, Finset.prod_const, map_mul, map_prod, zpow_mul, zpow_natCast, map_pow]
  have hcard : s.1.card = (singChildRoots f s).card + (properChildRoots f s).card := by rw [← hunion1, Finset.card_union_of_disjoint hdisj1]
  rw [hcard, pow_add]
  have hne_c : ratC (algebraMap K L c) ≠ 0 := by
    intro h0; apply S.β_ne s; have h1 := S.β_sq s
    have hc0 : algebraMap K L c = 0 := RatFunc.C_injective (h0.trans (map_zero _).symm)
    rw [hc0, zero_mul, zero_mul] at h1; exact sq_eq_zero_iff.mp h1
  have hne_w : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ≠ 0 := (_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
  have hne_ext : (∏ r ∈ (polyRootSetIn L f) \ s.1, ratC (finsetCenter s.1 - r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr => (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ finsetCenter_mem s.2.1.2.1))
  have hdenL : ratC (algebraMap K L c) * (∏ r ∈ (polyRootSetIn L f) \ s.1, ratC (finsetCenter s.1 - r)) *
      (ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ^ (singChildRoots f s).card * ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ^ (properChildRoots f s).card) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hne_c hne_ext) (mul_ne_zero (pow_ne_zero _ hne_w) (pow_ne_zero _ hne_w))
  have hdenR : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ^ (singChildRoots f s).card *
      (ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ^ (properChildRoots f s).card * ∏ r ∈ (polyRootSetIn L f) \ s.1, ratC (finsetCenter s.1 - r)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hne_w) (mul_ne_zero (pow_ne_zero _ hne_w) hne_ext)
  rw [inv_mul_eq_div, div_mul_div_comm, div_mul_div_comm, div_eq_div_iff hdenL hdenR]; ring

/-- Explicit `coverRingSm` (`s^{sm}`-chart): `quadCoverSubalgebra` over `ringSm s` with `g = (β_s)⁻¹`. -/
def coverRingSm (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (s : ProperCluster L f) :
    Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f) :=
  let g : RatFunc L := (ratC (S.β s))⁻¹
  have hg_ne : g ≠ 0 := inv_ne_zero ((_root_.map_ne_zero _).mpr (S.β_ne s))
  quadCoverSubalgebra c f (ringSm ϖ hϖ f s) g hg_ne
    ((coverRingSm_sq_eq (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s).symm ▸
      mul_mem (ringSmPre_le_ringSm ϖ hϖ f s (singPolySm_mem_ringSmPre ϖ hϖ f s))
        (ringSmPre_le_ringSm ϖ hϖ f s (denomSm_mem_ringSmPre ϖ hϖ f s)))

/-- Annulus identity: `fRat c_L f_L = γ_t^2 * u_t^{|t|} * denomAn t`. -/
lemma fRat_eq_annulus (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let γ := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose
    fRat (algebraMap K L c) (f.map (algebraMap K L)) =
      ratC (γ ^ 2) * (uCoord ϖ hϖ f t) ^ t.1.1.card * denomAn ϖ hϖ f t := by
  intro γ; let s := parentProper f t; have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hγ_sq := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.2.1
  have hst : t.1.1 ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1).1
  have hrt_s : finsetCenter t.1.1 ∈ s.1 := hst (finsetCenter_mem t.1.2.1.2.1)
  have hunion1 : t.1.1 ∪ (s.1 \ t.1.1) = s.1 := Finset.union_sdiff_of_subset hst
  have hunion2 : s.1 ∪ ((polyRootSetIn L f) \ s.1) = polyRootSetIn L f := Finset.union_sdiff_of_subset s.2.1.1
  rw [fRat_eq_prod_roots c f hf_mon hf_sep hf_splits]
  have hprod_split : (∏ r ∈ polyRootSetIn L f, (ratX L - ratC r)) = (∏ r ∈ t.1.1, (ratX L - ratC r)) *
      (∏ r ∈ s.1 \ t.1.1, (ratX L - ratC r)) * (∏ r ∈ (polyRootSetIn L f) \ s.1, (ratX L - ratC r)) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, hunion1, ← Finset.prod_union Finset.disjoint_sdiff, hunion2]
  rw [hprod_split, hγ_sq]; dsimp only [denomAn]
  have hfac1 : ∀ r ∈ t.1.1, 1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t =
      (ratX L - ratC r) / (ratX L - ratC (finsetCenter t.1.1)) := fun r _ => by
    dsimp only [rootOffset, vCoord]
    have h1 : ratX L - ratC (finsetCenter t.1.1) ≠ 0 := ratX_sub_ratC_ne_zero _
    have h2 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1) ≠ 0 := (_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
    rw [map_div₀, map_sub]; field_simp [h1, h2]; ring
  have hfac2 : ∀ r ∈ s.1 \ t.1.1, uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s) =
      (ratX L - ratC r) / ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) := fun r _ => by
    dsimp only [uCoord]; rw [map_div₀, map_sub, ← sub_div]; ring
  have hfac3 : ∀ r ∈ (polyRootSetIn L f) \ s.1,
      1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t =
      (ratX L - ratC r) / ratC (finsetCenter t.1.1 - r) := fun r hr => by
    have hsr : finsetCenter t.1.1 - r ≠ 0 := sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ hrt_s)
    dsimp only [uCoord, s]
    have h1 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) ≠ 0 := (_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
    have h2 : ratC (finsetCenter t.1.1) - ratC r ≠ 0 := by rw [← map_sub]; exact (_root_.map_ne_zero _).mpr hsr
    rw [map_div₀, map_sub]; field_simp [h1, h2]; ring
  rw [Finset.prod_congr rfl hfac1, Finset.prod_congr rfl hfac2, Finset.prod_congr rfl hfac3]
  simp only [Finset.prod_div_distrib, Finset.prod_const, map_mul, map_prod, zpow_mul, zpow_natCast, map_pow]
  have hcard : s.1.card = t.1.1.card + (s.1 \ t.1.1).card :=
    (congrArg Finset.card hunion1.symm).trans (Finset.card_union_of_disjoint Finset.disjoint_sdiff)
  rw [hcard, pow_add]; dsimp only [uCoord]; rw [div_pow]
  have hne1 : ratX L - ratC (finsetCenter t.1.1) ≠ 0 := ratX_sub_ratC_ne_zero _
  have hne2 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ≠ 0 := (_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
  have hne3 : (∏ r ∈ (polyRootSetIn L f) \ s.1, ratC (finsetCenter t.1.1 - r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr => (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ hrt_s))
  have hden : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ^ t.1.1.card * ((ratX L - ratC (finsetCenter t.1.1)) ^ t.1.1.card *
      ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ^ (s.1 \ t.1.1).card * ∏ r ∈ (polyRootSetIn L f) \ s.1, ratC (finsetCenter t.1.1 - r)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hne2) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hne1) (pow_ne_zero _ hne2)) hne3)
  rw [← mul_div_assoc, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, eq_div_iff hden]; ring

lemma coverRingAn_even_sq_eq (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    let γ := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose
    ((ratC γ * (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹) ^ 2 *
      fRat (algebraMap K L c) (f.map (algebraMap K L)) = denomAn ϖ hϖ f t := by
  intro γ
  have hγ_ne := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.1
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hu_ne : uCoord ϖ hϖ f t ≠ 0 :=
    div_ne_zero (ratX_sub_ratC_ne_zero _) ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  have h2k : t.1.1.card / 2 * 2 = t.1.1.card := by obtain ⟨m, hm⟩ := hev; omega
  rw [fRat_eq_annulus (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t]
  dsimp only [γ]
  rw [inv_pow, mul_pow, ← map_pow, ← pow_mul, h2k, ← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero ((_root_.map_ne_zero _).mpr (pow_ne_zero 2 hγ_ne)) (pow_ne_zero _ hu_ne)),
    one_mul]

lemma coverRingAn_odd_sq_eq (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : ¬ Even t.1.1.card) :
    let γ := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose
    ((ratC γ * (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹) ^ 2 *
      fRat (algebraMap K L c) (f.map (algebraMap K L)) = uCoord ϖ hϖ f t * denomAn ϖ hϖ f t := by
  intro γ
  have hγ_ne := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.1
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hu_ne : uCoord ϖ hϖ f t ≠ 0 :=
    div_ne_zero (ratX_sub_ratC_ne_zero _) ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  have h2k1 : t.1.1.card = 2 * (t.1.1.card / 2) + 1 := by
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev; omega
  have hden : ratC ((exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose ^ 2) *
      (uCoord ϖ hϖ f t) ^ (2 * (t.1.1.card / 2)) ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr (pow_ne_zero 2 hγ_ne)) (pow_ne_zero _ hu_ne)
  dsimp only [γ]
  rw [inv_pow, mul_pow, ← map_pow, ← pow_mul, show t.1.1.card / 2 * 2 = 2 * (t.1.1.card / 2) by ring,
    fRat_eq_annulus (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t]
  have hpow : (uCoord ϖ hϖ f t) ^ t.1.1.card =
      (uCoord ϖ hϖ f t) ^ (2 * (t.1.1.card / 2)) * uCoord ϖ hϖ f t :=
    (congrArg ((uCoord ϖ hϖ f t) ^ ·) h2k1).trans (pow_succ _ _)
  rw [hpow, inv_mul_eq_div, div_eq_iff hden]; ring

/-- Explicit `coverRingAn` (`t^{an}`-chart):
- if `Even |t|`: `quadCoverSubalgebra` with `g_t = (γ_t u_t^{|t|/2})⁻¹` (`y_t^2 = denomAn t`),
- if `Odd |t|`: `{x | x.fst ∈ ringAn t ∧ x.snd / g_t ∈ A + A · (ϖ^{h_t}/u_t)}` (`y_t^2 = u_t denomAn t`,
  `z_t^2 = v_t denomAn t`, `y_t z_t = ϖ^{h_t} denomAn t`). -/
def coverRingAn (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f) :=
  let s := parentProper f t
  let A := ringAn ϖ hϖ f t
  let γ := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose
  have hγ_ne : γ ≠ 0 := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.1
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hu_ne : uCoord ϖ hϖ f t ≠ 0 :=
    div_ne_zero (ratX_sub_ratC_ne_zero _) ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  let k := t.1.1.card / 2
  let g : RatFunc L := (ratC γ * (uCoord ϖ hϖ f t) ^ k)⁻¹
  have hg_ne : g ≠ 0 := inv_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr hγ_ne) (pow_ne_zero k hu_ne))
  if hev : Even t.1.1.card then
    have hsq : g ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈ A :=
      (coverRingAn_even_sq_eq (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hev).symm ▸
        ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)
    quadCoverSubalgebra c f A g hg_ne hsq
  else
    let h_t : ℕ := ((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f s) / 2).toNat
    have hlt_d : clusterDepth ϖ hϖ f s < clusterDepth ϖ hϖ f t.1 :=
      clusterDepth_lt_of_ssubset ϖ hϖ f (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1
    have h2ht : clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f s = ((2 * h_t : ℕ) : ℤ) := by
      obtain ⟨a, ha⟩ := heven_d t.1; obtain ⟨b, hb⟩ := heven_d s
      rw [Nat.cast_mul, Nat.cast_ofNat]; dsimp only [h_t]; omega
    have huv : uCoord ϖ hϖ f t * vCoord ϖ hϖ f t = ratC ((ϖ : L) ^ (2 * h_t)) := by
      have h1 := uCoord_mul_vCoord ϖ hϖ f t; rw [h2ht, zpow_natCast] at h1; exact h1
    let w : RatFunc L := ratC ((ϖ : L) ^ h_t) / uCoord ϖ hϖ f t
    let M : Submodule A (RatFunc L) := Submodule.span A ({(1 : RatFunc L), w} : Set (RatFunc L))
    have hsq_u : g ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) = uCoord ϖ hϖ f t * denomAn ϖ hϖ f t :=
      coverRingAn_odd_sq_eq (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hev
    have huw : uCoord ϖ hϖ f t * w ∈ A := by
      dsimp only [w]; rw [mul_div_cancel₀ _ hu_ne, map_pow]; exact pow_mem (A.algebraMap_mem ϖ) h_t
    have huw2 : uCoord ϖ hϖ f t * w ^ 2 ∈ A := by
      dsimp only [w]
      have h1 : ratC ((ϖ : L) ^ (2 * h_t)) = (ratC ((ϖ : L) ^ h_t)) ^ 2 := by rw [← map_pow, ← pow_mul, mul_comm]
      rw [div_pow, ← h1, ← huv, ← mul_div_assoc, sq, mul_div_mul_left _ _ hu_ne, mul_div_cancel_left₀ _ hu_ne]
      exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    { carrier := { x | x.fst ∈ A ∧ x.snd / g ∈ M }
      mul_mem' := fun {x y} hx hy => by
        refine ⟨?_, ?_⟩
        · change x.fst * y.fst + fRat (algebraMap K L c) (f.map (algebraMap K L)) * x.snd * y.snd ∈ A
          rw [mul_sq_div_cancel hg_ne, hsq_u, mul_comm (uCoord ϖ hϖ f t), mul_assoc (denomAn ϖ hϖ f t),
            mul_assoc (denomAn ϖ hϖ f t), mul_assoc (uCoord ϖ hϖ f t)]
          exact add_mem (mul_mem hx.1 hy.1)
            (mul_mem (ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t))
              (oddAnnulus_hmul_mem A (Algebra.subset_adjoin (Set.mem_insert _ _)) huw huw2 hx.2 hy.2))
        · change (x.fst * y.snd + x.snd * y.fst) / g ∈ M
          rw [add_div, mul_div_assoc, mul_div_right_comm, mul_comm (x.snd / g) y.fst]
          exact add_mem (M.smul_mem ⟨x.fst, hx.1⟩ hy.2) (M.smul_mem ⟨y.fst, hy.1⟩ hx.2)
      one_mem' := ⟨one_mem A, by change (0 : RatFunc L) / g ∈ M; rw [zero_div]; exact zero_mem M⟩
      add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, by rw [quadExt_add_snd, add_div]; exact add_mem hx.2 hy.2⟩
      zero_mem' := ⟨zero_mem A, by change (0 : RatFunc L) / g ∈ M; rw [zero_div]; exact zero_mem M⟩
      algebraMap_mem' r := ⟨A.algebraMap_mem r, by change (0 : RatFunc L) / g ∈ M; rw [zero_div]; exact zero_mem M⟩ }

/-- Unified cover chart ring `coverRing S i ≤ CoverAmbientField L c f` for `i : ChartIdx L f`. -/
def coverRing (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    ChartIdx L f → Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f)
  | Sum.inl _ => coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2
  | Sum.inr (Sum.inl s) => coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s
  | Sum.inr (Sum.inr t) => coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t

/-- Inclusion `chartRing i →+* coverRing S i` sending `a ↦ ⟨a, 0⟩`. -/
def chartRingToCoverRing (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f) :
    chartRing ϖ hϖ f hR2 i →+*
      coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i where
  toFun a := ⟨⟨a.1, 0⟩, by
    rcases i with _ | s | t
    · exact ⟨a.2, by rw [zero_div]; exact zero_mem _⟩
    · exact ⟨a.2, by rw [zero_div]; exact zero_mem _⟩
    · dsimp only [coverRing, coverRingAn]
      split_ifs <;> exact ⟨a.2, by rw [zero_div]; exact zero_mem _⟩⟩
  map_one' := rfl
  map_mul' _ _ := by apply Subtype.ext; apply QuadExt.ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by apply Subtype.ext; apply QuadExt.ext <;> simp

/-- Every `coverRing S i` is finite over `chartRing i`. -/
lemma coverRing_finite (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f) :
    let _ : Algebra (chartRing ϖ hϖ f hR2 i)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i) :=
      (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).toAlgebra
    Module.Finite (chartRing ϖ hϖ f hR2 i)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i) := by
  rcases i with _ | s | t
  · intro _; let R0 := rootProper f hR2
    let g : RatFunc L := (zInfCoord ϖ hϖ f hR2) ^ (f.natDegree / 2) / ratC (S.β R0)
    have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    have hz_ne : zInfCoord ϖ hϖ f hR2 ≠ 0 := inv_ne_zero (div_ne_zero (ratX_sub_ratC_ne_zero _) ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)))
    have hg_ne : g ≠ 0 := div_ne_zero (pow_ne_zero _ hz_ne) ((_root_.map_ne_zero _).mpr (S.β_ne R0))
    have hsq : g ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈ ringInf ϖ hϖ f hR2 :=
      (coverRingInf_sq_eq (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2).symm ▸
        ringInfPre_le_ringInf ϖ hϖ f hR2 (denomInf_mem_ringInfPre ϖ hϖ f hR2)
    exact module_finite_of_subalgebra_eq rfl _ _ (fun _ => rfl) (quadCoverSubalgebra_finite c f (ringInf ϖ hϖ f hR2) g hg_ne hsq)
  · intro _; let g : RatFunc L := (ratC (S.β s))⁻¹
    have hg_ne : g ≠ 0 := inv_ne_zero ((_root_.map_ne_zero _).mpr (S.β_ne s))
    have hsq : g ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈ ringSm ϖ hϖ f s :=
      (coverRingSm_sq_eq (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s).symm ▸
        mul_mem (ringSmPre_le_ringSm ϖ hϖ f s (singPolySm_mem_ringSmPre ϖ hϖ f s))
          (ringSmPre_le_ringSm ϖ hϖ f s (denomSm_mem_ringSmPre ϖ hϖ f s))
    exact module_finite_of_subalgebra_eq rfl _ _ (fun _ => rfl) (quadCoverSubalgebra_finite c f (ringSm ϖ hϖ f s) g hg_ne hsq)
  · let A := ringAn ϖ hϖ f t; let s := parentProper f t
    let γ := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose
    have hγ_ne : γ ≠ 0 := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.1
    have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    have hu_ne : uCoord ϖ hϖ f t ≠ 0 := div_ne_zero (ratX_sub_ratC_ne_zero _) ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
    let k := t.1.1.card / 2; let g : RatFunc L := (ratC γ * (uCoord ϖ hϖ f t) ^ k)⁻¹
    have hg_ne : g ≠ 0 := inv_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr hγ_ne) (pow_ne_zero k hu_ne))
    by_cases hev : Even t.1.1.card
    · intro _
      have hsq : g ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈ A :=
        (coverRingAn_even_sq_eq (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hev).symm ▸
          ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)
      have hB : quadCoverSubalgebra (L := L) c f A g hg_ne hsq =
          coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) := by
        dsimp only [coverRing, coverRingAn]; rw [dite_eq_left hev]
      exact module_finite_of_subalgebra_eq hB _ _ (fun _ => rfl) (quadCoverSubalgebra_finite c f A g hg_ne hsq)
    · let h_t : ℕ := ((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f s) / 2).toNat
      let w : RatFunc L := ratC ((ϖ : L) ^ h_t) / uCoord ϖ hϖ f t
      let B := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
      let y_t : B := ⟨⟨0, g⟩, by dsimp only [B, coverRing, coverRingAn]; rw [dite_eq_right hev]; exact ⟨zero_mem A, by rw [div_self hg_ne]; exact Submodule.subset_span (Set.mem_insert _ _)⟩⟩
      let z_t : B := ⟨⟨0, w * g⟩, by dsimp only [B, coverRing, coverRingAn]; rw [dite_eq_right hev]; exact ⟨zero_mem A, by rw [mul_div_cancel_right₀ _ hg_ne]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩⟩
      refine module_finite_of_three_gens (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))) y_t z_t fun x => ?_
      have hmem_odd : ∀ z : CoverAmbientField L c f, z ∈ B → z.fst ∈ A ∧ z.snd / g ∈ Submodule.span A ({(1 : RatFunc L), w} : Set (RatFunc L)) :=
        fun z hz => by dsimp only [B, coverRing, coverRingAn] at hz; rwa [dite_eq_right hev] at hz
      have hx2 := hmem_odd x.1 x.2; obtain ⟨p₁, q₁, hpq⟩ := Submodule.mem_span_pair.mp hx2.2
      refine ⟨⟨x.1.fst, hx2.1⟩, p₁, q₁, ?_⟩; apply Subtype.ext; apply QuadExt.ext
      · change x.1.fst = x.1.fst + (p₁.1 * 0 + fRat (algebraMap K L c) (f.map (algebraMap K L)) * 0 * g) +
          (q₁.1 * 0 + fRat (algebraMap K L c) (f.map (algebraMap K L)) * 0 * (w * g))
        simp only [mul_zero, zero_mul, add_zero]
      · change x.1.snd = 0 + (p₁.1 * g + 0 * 0) + (q₁.1 * (w * g) + 0 * 0)
        have h1 : x.1.snd / g = p₁.1 * 1 + q₁.1 * w := hpq.symm
        have h2 := congrArg (· * g) h1; rw [div_mul_cancel₀ _ hg_ne, mul_one] at h2
        simp only [mul_zero, add_zero, zero_add]; rw [h2, add_mul, mul_assoc]

private lemma coverRingAn_odd_reduced_mod_varpi (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : ¬ Even t.1.1.card) :
    IsReduced (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⧸
      Ideal.span ({(algebraMap (normRingOfIntegers L)
        (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t) ϖ)} : Set _)) := by
  let s := parentProper f t
  let γ := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose
  have hγ_ne := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.1
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hu_ne : uCoord ϖ hϖ f t ≠ 0 :=
    div_ne_zero (ratX_sub_ratC_ne_zero _) ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  let g : RatFunc L := (ratC γ * (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹
  have hg_ne : g ≠ 0 := inv_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr hγ_ne) (pow_ne_zero _ hu_ne))
  let h_t : ℕ := ((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f s) / 2).toNat
  have hlt_d : clusterDepth ϖ hϖ f s < clusterDepth ϖ hϖ f t.1 :=
    clusterDepth_lt_of_ssubset ϖ hϖ f (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1
  have h2ht : clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f s = ((2 * h_t : ℕ) : ℤ) := by
    obtain ⟨a, ha⟩ := heven_d t.1; obtain ⟨b, hb⟩ := heven_d s
    rw [Nat.cast_mul, Nat.cast_ofNat]; dsimp only [h_t]; omega
  have huv : uCoord ϖ hϖ f t * vCoord ϖ hϖ f t = algebraMap (normRingOfIntegers L) (RatFunc L) (ϖ ^ (2 * h_t)) := by
    have h1 := uCoord_mul_vCoord ϖ hϖ f t; rw [h2ht, zpow_natCast] at h1; rw [h1, map_pow, map_pow]; rfl
  have hu_mem : uCoord ϖ hϖ f t ∈ ringAn ϖ hϖ f t := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hv_mem : vCoord ϖ hϖ f t ∈ ringAn ϖ hϖ f t := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hW_mem : denomAn ϖ hϖ f t ∈ ringAn ϖ hϖ f t := ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)
  have hsq_u := coverRingAn_odd_sq_eq (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hev
  have hB : oddCoverSubalgebra (L := L) c f (ringAn ϖ hϖ f t) ϖ h_t (uCoord ϖ hϖ f t) (vCoord ϖ hϖ f t)
      (denomAn ϖ hϖ f t) g hu_ne hg_ne hu_mem hv_mem hW_mem huv hsq_u =
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t := by
    apply Subalgebra.ext; intro z; dsimp only [coverRingAn]; rw [dite_eq_right hev]
    have hϖp : algebraMap (normRingOfIntegers L) (RatFunc L) (ϖ ^ h_t) = ratC ((ϖ : L) ^ h_t) := by rw [map_pow, map_pow]; rfl
    change z.fst ∈ ringAn ϖ hϖ f t ∧ z.snd / g ∈ Submodule.span (ringAn ϖ hϖ f t)
      ({(1 : RatFunc L), algebraMap (normRingOfIntegers L) (RatFunc L) (ϖ ^ h_t) / uCoord ϖ hϖ f t} : Set (RatFunc L)) ↔
      z.fst ∈ ringAn ϖ hϖ f t ∧ z.snd / g ∈ Submodule.span (ringAn ϖ hϖ f t)
      ({(1 : RatFunc L), ratC ((ϖ : L) ^ h_t) / uCoord ϖ hϖ f t} : Set (RatFunc L))
    rw [hϖp]
  exact isReduced_quot_of_subalgebra_eq hB ϖ
    (oddCoverSubalgebra_reduced_mod_varpi (L := L) c f ϖ (ringAn ϖ hϖ f t) h_t (by omega)
      (uCoord ϖ hϖ f t) (vCoord ϖ hϖ f t) (denomAn ϖ hϖ f t) g hu_ne hg_ne hu_mem hv_mem hW_mem huv hsq_u
      (evAnU ϖ hϖ f t) (evAnV ϖ hϖ f t)
      (evAnPreU ϖ hϖ f t ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩)
      (evAnPreV ϖ hϖ f t ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩)
      (evAnPre_denomAn_eval_zero_ne ϖ hϖ f t).1 (evAnPre_denomAn_eval_zero_ne ϖ hϖ f t).2
      ((evAnU_eq_zero_iff ϖ hϖ f t _).mpr ⟨1, 0, by simp⟩) (evAnU_uCoord ϖ hϖ f t)
      ((evAnU_eq_zero_iff ϖ hϖ f t _).mpr ⟨0, 1, by simp⟩) (evAnU_denomAn ϖ hϖ f t)
      ((evAnV_eq_zero_iff ϖ hϖ f t _).mpr ⟨1, 0, by simp⟩) ((evAnV_eq_zero_iff ϖ hϖ f t _).mpr ⟨0, 1, by simp⟩)
      (evAnV_vCoord ϖ hϖ f t) (evAnV_denomAn ϖ hϖ f t)
      (fun a => (evAn_both_zero_iff ϖ hϖ f t a).mp) (fun p => (evAnU_eq_zero_iff ϖ hϖ f t p).mp)
      (fun q => (evAnV_eq_zero_iff ϖ hϖ f t q).mp))

/-- Every `coverRing S i` has REDUCED quotient modulo `ϖ`. -/
lemma coverRing_reduced_mod_varpi (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f) :
    IsReduced (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⧸
      Ideal.span ({(algebraMap (normRingOfIntegers L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i) ϖ)} : Set _)) := by
  have hp2 : (2 : resFieldL L) ≠ 0 := by
    let _ : NormedAlgebra ℚ_[p] L := NormedAlgebra.restrictScalars ℚ_[p] K L
    have _ : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have _ : FiniteDimensional ℚ_[p] L := Module.Finite.trans K L
    have _ : CharP (resFieldL L) p := (localFieldData_of_padicExt p L).2.2.2.2
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (resFieldL L) p 2).mp (by simpa using h0)
    exact Nat.not_dvd_of_pos_of_lt (by norm_num) hp hdvd
  rcases i with _ | s | t
  · -- `∞`-chart
    let R0 := rootProper f hR2
    have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    have hz_ne : zInfCoord ϖ hϖ f hR2 ≠ 0 :=
      inv_ne_zero (div_ne_zero (ratX_sub_ratC_ne_zero _) ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)))
    have hg_ne : (zInfCoord ϖ hϖ f hR2) ^ (f.natDegree / 2) / ratC (S.β R0) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ hz_ne) ((_root_.map_ne_zero _).mpr (S.β_ne R0))
    have hsq : ((zInfCoord ϖ hϖ f hR2) ^ (f.natDegree / 2) / ratC (S.β R0)) ^ 2 *
        fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈ ringInf ϖ hϖ f hR2 :=
      (coverRingInf_sq_eq (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2).symm ▸
        ringInfPre_le_ringInf ϖ hϖ f hR2 (denomInf_mem_ringInfPre ϖ hϖ f hR2)
    refine quadCoverSubalgebra_reduced_mod_varpi c f ϖ hp2 (ringInf ϖ hϖ f hR2) _ hg_ne hsq
      (fun _ : Unit => evInf ϖ hϖ f hR2)
      (fun a => ⟨fun h => (evInf_eq_zero_iff ϖ hϖ f hR2 a).mp (h ()),
        fun h _ => (evInf_eq_zero_iff ϖ hϖ f hR2 a).mpr h⟩) (fun _ => ?_)
    let _ : Algebra (ringInfPre ϖ hϖ f hR2) (ringInf ϖ hϖ f hR2) :=
      (Subalgebra.inclusion (ringInfPre_le_ringInf ϖ hϖ f hR2)).toAlgebra
    have h1 : evInf ϖ hϖ f hR2 (algebraMap (ringInfPre ϖ hϖ f hR2) (ringInf ϖ hϖ f hR2)
        ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩) =
        algebraMap _ (RatFunc (resFieldL L)) (adjoinReducePoly (zInfCoord ϖ hϖ f hR2) (aeval_zInf_inj ϖ hϖ f hR2)
          ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩) :=
      locReduceRatFunc_algebraMap (ringInfPre_le_ringInf ϖ hϖ f hR2) _ (ringInf_isLoc_ringInfPre ϖ hϖ f hR2) _ (evInfPre_denomInf_ne ϖ hϖ f hR2) _
    have hEq : (⟨((zInfCoord ϖ hϖ f hR2) ^ (f.natDegree / 2) / ratC (S.β R0)) ^ 2 *
          fRat (algebraMap K L c) (f.map (algebraMap K L)), hsq⟩ : ringInf ϖ hϖ f hR2) =
        algebraMap (ringInfPre ϖ hϖ f hR2) (ringInf ϖ hϖ f hR2) ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩ :=
      Subtype.ext (coverRingInf_sq_eq (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2)
    rw [hEq, h1]; exact fun h0 => evInfPre_denomInf_ne ϖ hϖ f hR2 (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
  · -- `s^{sm}`-chart
    have hg_ne : (ratC (S.β s))⁻¹ ≠ 0 := inv_ne_zero ((_root_.map_ne_zero _).mpr (S.β_ne s))
    have hsq : ((ratC (S.β s))⁻¹) ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈ ringSm ϖ hϖ f s :=
      (coverRingSm_sq_eq (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s).symm ▸
        mul_mem (ringSmPre_le_ringSm ϖ hϖ f s (singPolySm_mem_ringSmPre ϖ hϖ f s))
          (ringSmPre_le_ringSm ϖ hϖ f s (denomSm_mem_ringSmPre ϖ hϖ f s))
    refine quadCoverSubalgebra_reduced_mod_varpi c f ϖ hp2 (ringSm ϖ hϖ f s) _ hg_ne hsq
      (fun _ : Unit => evSm ϖ hϖ f s)
      (fun a => ⟨fun h => (evSm_eq_zero_iff ϖ hϖ f s a).mp (h ()),
        fun h _ => (evSm_eq_zero_iff ϖ hϖ f s a).mpr h⟩) (fun _ => ?_)
    have hEq : (⟨((ratC (S.β s))⁻¹) ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)), hsq⟩ : ringSm ϖ hϖ f s) =
        ⟨(∏ r ∈ singChildRoots f s, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))) * denomSm ϖ hϖ f s,
          mul_mem (ringSmPre_le_ringSm ϖ hϖ f s (singPolySm_mem_ringSmPre ϖ hϖ f s))
            (ringSmPre_le_ringSm ϖ hϖ f s (denomSm_mem_ringSmPre ϖ hϖ f s))⟩ :=
      Subtype.ext (coverRingSm_sq_eq (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s)
    rw [hEq]; exact evSm_singPoly_mul_denomSm_ne ϖ hϖ f s
  · -- `t^{an}`-chart (both even and odd!)
    by_cases hev : Even t.1.1.card
    · let A := ringAn ϖ hϖ f t
      let γ := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose
      have hγ_ne := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.1
      have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
      have hu_ne : uCoord ϖ hϖ f t ≠ 0 :=
        div_ne_zero (ratX_sub_ratC_ne_zero _) ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
      let g : RatFunc L := (ratC γ * (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹
      have hg_ne : g ≠ 0 := inv_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr hγ_ne) (pow_ne_zero _ hu_ne))
      have hsq : g ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈ A :=
        (coverRingAn_even_sq_eq (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hev).symm ▸
          ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)
      have hB : quadCoverSubalgebra (L := L) c f A g hg_ne hsq =
          coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) := by
        dsimp only [coverRing, coverRingAn]; rw [dite_eq_left hev]
      refine isReduced_quot_of_subalgebra_eq hB ϖ (quadCoverSubalgebra_reduced_mod_varpi c f ϖ hp2 A g hg_ne hsq
        (fun b : Bool => if b then evAnV ϖ hϖ f t else evAnU ϖ hϖ f t)
        (fun a => ⟨fun h => (evAn_both_zero_iff ϖ hϖ f t a).mp ⟨h false, h true⟩,
          fun hd b => by cases b with | false => exact ((evAn_both_zero_iff ϖ hϖ f t a).mpr hd).1 | true => exact ((evAn_both_zero_iff ϖ hϖ f t a).mpr hd).2⟩)
        (fun b => ?_))
      have hEq : (⟨g ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)), hsq⟩ : A) =
          ⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩ :=
        Subtype.ext (coverRingAn_even_sq_eq (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_splits t hev)
      rw [hEq]; cases b
      · change evAnU ϖ hϖ f t _ ≠ 0; rw [evAnU_denomAn ϖ hϖ f t]
        exact fun h0 => (evAnPre_denomAn_eval_zero_ne ϖ hϖ f t).1
          (by rw [IsFractionRing.injective (Polynomial (resFieldL L)) (RatFunc (resFieldL L)) (h0.trans (map_zero _).symm)]; simp)
      · change evAnV ϖ hϖ f t _ ≠ 0; rw [evAnV_denomAn ϖ hϖ f t]
        exact fun h0 => (evAnPre_denomAn_eval_zero_ne ϖ hϖ f t).2
          (by rw [IsFractionRing.injective (Polynomial (resFieldL L)) (RatFunc (resFieldL L)) (h0.trans (map_zero _).symm)]; simp)
    · exact coverRingAn_odd_reduced_mod_varpi (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t hev

end ExplicitCoverRings

end SimplyBranched.Conductors.DDMM
