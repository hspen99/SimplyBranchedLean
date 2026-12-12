/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ComponentTraceFixedPtEven

/-!
# Pure-Ring Algebraic Helpers for the Odd-Degree Fixed-Point Calculation (`V(φ) = 3`)

Provides standalone pure-ring lemmas isolating the algebraic core of
`hyperelliptic_fixedPointIntersection_odd`:
1. `odd_exists_ratio_of_sq_mul`: integral closure extraction `w' = w * q` with `q^2 = v`.
2. `odd_ker_ev0_S_eq_span_w`: `RingHom.ker ev0_S = Ideal.span {w}`.
3. `odd_q_sq_sub_one_expansion`: `q^2 - 1 = (-b c⁻¹ t⁻¹ h(u)⁻¹) w^2 + e4 w^4`.
4. `odd_stalk_order_contradiction`: odd-order stalk automorphism rules out `ev_stalk q0 = -1`.
5. `odd_ideal_eq_span_w_cube`: `Ideal.span {u' - u, w' - w} = Ideal.span {w^3}`.
6. `odd_finrank_quot_w_cube_eq_three`: `Module.finrank k (S ⧸ (w^3)) = 3`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Polynomial

universe u

/-- In an integrally closed domain `S`, `w' ^ 2 = w ^ 2 * v` with `w ≠ 0` implies `w' = w * q`
for some `q : S` with `q ^ 2 = v`. -/
lemma odd_exists_ratio_of_sq_mul {S : Type u} [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    {w w' v : S} (hw_ne : w ≠ 0) (hw'_sq_v : w' ^ 2 = w ^ 2 * v) :
    ∃ q : S, w' = w * q ∧ q ^ 2 = v := by
  let K := FractionRing S
  let qK : K := algebraMap S K w' / algebraMap S K w
  have hwK_ne : algebraMap S K w ≠ 0 :=
    fun h0 => hw_ne (IsFractionRing.injective S K (h0.trans (map_zero _).symm))
  have hqK_sq : qK ^ 2 = algebraMap S K v := by
    dsimp only [qK]
    rw [div_pow, ← map_pow, ← map_pow, hw'_sq_v, map_mul, map_pow,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hwK_ne)]
  have hint : IsIntegral S qK := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C v, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C v (by norm_num)
    · simp [hqK_sq]
  obtain ⟨q, hqK⟩ := (isIntegrallyClosed_iff K).mp inferInstance hint
  have h1' : algebraMap S K (w * q) = algebraMap S K w' := by
    rw [map_mul, hqK, mul_div_cancel₀ _ hwK_ne]
  have h2' : algebraMap S K (q ^ 2) = algebraMap S K v := by
    rw [map_pow, hqK, hqK_sq]
  exact ⟨q, (IsFractionRing.injective S K h1').symm, IsFractionRing.injective S K h2'⟩

/-- In the localization `S` away from `s1 = (1 + b * u1) * h(u1)`, the kernel of `ev0_S : S →ₐ[k] k`
is the principal ideal `(w)`. -/
lemma odd_ker_ev0_S_eq_span_w {k : Type u} [Field k] (c b : k) (fInf h h1 : Polynomial k)
    (hh1 : h = 1 + Polynomial.X * h1)
    {B S : Type u} [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
    [Algebra B S] [IsScalarTower k B S]
    (eR1 : HyperellipticAffineRing c fInf ≃ₐ[k] B)
    (r_map : B →ₐ[k] S) (hr_eq : ∀ x, r_map x = algebraMap B S x)
    (s1 : B)
    (hs1 : s1 = (1 + algebraMap k B b * eR1 (hyperellipticX c fInf)) *
      Polynomial.aeval (eR1 (hyperellipticX c fInf)) h)
    [IsLocalization.Away s1 S]
    (ev0_S : S →ₐ[k] k)
    (hev0_S_w : ev0_S (r_map (eR1 (hyperellipticY c fInf))) = 0)
    (hu_mem_w : r_map (eR1 (hyperellipticX c fInf)) ∈
      Ideal.span ({r_map (eR1 (hyperellipticY c fInf))} : Set S)) :
    RingHom.ker ev0_S.toRingHom = Ideal.span ({r_map (eR1 (hyperellipticY c fInf))} : Set S) := by
  let u1 : B := eR1 (hyperellipticX c fInf)
  let w1 : B := eR1 (hyperellipticY c fInf)
  let u : S := r_map u1
  let w : S := r_map w1
  have hle_u_w : Ideal.span ({u} : Set S) ≤ Ideal.span ({w} : Set S) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem_w)
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hev0_S_w))
  intro z hz
  obtain ⟨N, a, ha⟩ := IsLocalization.Away.surj s1 z
  have ha' : z * r_map s1 ^ N = r_map a := by rw [hr_eq, hr_eq]; exact ha
  obtain ⟨c0, c1, hmod_V1⟩ := hyperelliptic_mod_X_equiv c fInf eR1 a
  have hmod' : r_map a - (algebraMap k S c0 + algebraMap k S c1 * w) ∈ Ideal.span ({w} : Set S) := by
    have hm := Ideal.mem_map_of_mem r_map.toRingHom hmod_V1
    rw [Ideal.map_span, Set.image_singleton] at hm
    change r_map (a - (algebraMap k B c0 + algebraMap k B c1 * w1)) ∈ Ideal.span ({r_map u1} : Set S) at hm
    rw [map_sub, map_add, map_mul, r_map.commutes, r_map.commutes] at hm
    exact hle_u_w hm
  have hs1_mod : r_map s1 ^ N - 1 ∈ Ideal.span ({w} : Set S) := by
    have hs1_sub : r_map s1 - 1 ∈ Ideal.span ({u} : Set S) := by
      have heq : r_map s1 - 1 = u * (algebraMap k S b + Polynomial.aeval u h1 +
          algebraMap k S b * u * Polynomial.aeval u h1) := by
        have hs1_eval : r_map s1 = (1 + algebraMap k S b * u) * (1 + u * Polynomial.aeval u h1) := by
          rw [hs1]; dsimp only [u, u1]
          rw [map_mul, map_add, map_one, map_mul, r_map.commutes, ← Polynomial.aeval_algHom_apply,
            hh1, map_add, map_one, map_mul, Polynomial.aeval_X]
        rw [hs1_eval]; ring
      rw [heq]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨d, hd⟩ := sub_dvd_pow_sub_pow (r_map s1) 1 N
    rw [one_pow] at hd
    rw [hd]; exact Ideal.mul_mem_right d _ (hle_u_w hs1_sub)
  have hz_mod : z - algebraMap k S c0 ∈ Ideal.span ({w} : Set S) := by
    have heq : z - algebraMap k S c0 =
        (r_map a - (algebraMap k S c0 + algebraMap k S c1 * w)) +
        algebraMap k S c1 * w - z * (r_map s1 ^ N - 1) := by
      calc z - algebraMap k S c0
          = (z * r_map s1 ^ N - (algebraMap k S c0 + algebraMap k S c1 * w)) +
            algebraMap k S c1 * w - z * (r_map s1 ^ N - 1) := by ring
        _ = _ := by rw [ha']
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.add_mem _ hmod' (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))))
      (Ideal.mul_mem_left _ _ hs1_mod)
  have hc0 : c0 = 0 := by
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hz_mod
    have h1' := congrArg ev0_S hd
    have hz0 : ev0_S z = 0 := hz
    rw [map_sub, ev0_S.commutes, map_mul, hz0, hev0_S_w, zero_mul, zero_sub, neg_eq_zero] at h1'
    exact h1'
  simpa [hc0] using hz_mod

/-- Expands `q^2 - 1` modulo `(w^4)` as `(-b c⁻¹ tInv huInv) w^2 + e4 w^4`. -/
lemma odd_q_sq_sub_one_expansion {k : Type u} [Field k] (c b : k) (h : Polynomial k)
    {S : Type u} [CommRing S] [Algebra k S] {u w u' tInv huInv q : S}
    (ht_inv : (1 + algebraMap k S b * u) * tInv = 1)
    (hhu_inv : Polynomial.aeval u h * huInv = 1)
    (hu_eq_w2 : u = algebraMap k S c⁻¹ * huInv * w ^ 2)
    (hspan_w4 : Ideal.span ({u' - u} : Set S) = Ideal.span ({w ^ 4} : Set S))
    (hq_sq : q ^ 2 = tInv * huInv * Polynomial.aeval u' h) :
    ∃ e4 : S, q ^ 2 - 1 =
      (-(algebraMap k S b) * algebraMap k S c⁻¹ * tInv * huInv) * w ^ 2 + e4 * w ^ 4 := by
  have hdiff_h : Polynomial.aeval u' h - Polynomial.aeval u h ∈ Ideal.span ({w ^ 4} : Set S) := by
    obtain ⟨d, hd⟩ := sub_dvd_aeval_sub h u' u
    rw [hd]
    have hu'_mem : u' - u ∈ Ideal.span ({w ^ 4} : Set S) := by
      rw [← hspan_w4]; exact Ideal.subset_span (Set.mem_singleton _)
    exact Ideal.mul_mem_right d _ hu'_mem
  obtain ⟨d4, hd4⟩ := Ideal.mem_span_singleton.mp hdiff_h
  refine ⟨tInv * huInv * d4, ?_⟩
  rw [hq_sq]
  have ht_eq : (1 + algebraMap k S b * u) * Polynomial.aeval u h * (tInv * huInv) = 1 := by
    calc (1 + algebraMap k S b * u) * Polynomial.aeval u h * (tInv * huInv)
        = ((1 + algebraMap k S b * u) * tInv) * (Polynomial.aeval u h * huInv) := by ring
      _ = 1 := by rw [ht_inv, hhu_inv, mul_one]
  have hv_sub : tInv * huInv * Polynomial.aeval u' h - 1 =
      tInv * huInv * ((Polynomial.aeval u' h - Polynomial.aeval u h) -
        algebraMap k S b * u * Polynomial.aeval u h) := by
    calc tInv * huInv * Polynomial.aeval u' h - 1
        = tInv * huInv * Polynomial.aeval u' h -
          (1 + algebraMap k S b * u) * Polynomial.aeval u h * (tInv * huInv) := by rw [ht_eq]
      _ = tInv * huInv * ((Polynomial.aeval u' h - Polynomial.aeval u h) -
          algebraMap k S b * u * Polynomial.aeval u h) := by ring
  have hsub1 : algebraMap k S b * u * Polynomial.aeval u h =
      algebraMap k S b * (algebraMap k S c⁻¹ * huInv * w ^ 2) * Polynomial.aeval u h :=
    congrArg (fun x => algebraMap k S b * x * Polynomial.aeval u h) hu_eq_w2
  rw [hv_sub, hd4, hsub1]
  calc tInv * huInv * (w ^ 4 * d4 -
        algebraMap k S b * (algebraMap k S c⁻¹ * huInv * w ^ 2) * Polynomial.aeval u h)
      = tInv * huInv * w ^ 4 * d4 -
        algebraMap k S b * algebraMap k S c⁻¹ * tInv * huInv * (Polynomial.aeval u h * huInv) * w ^ 2 := by
          ring
    _ = (-(algebraMap k S b) * algebraMap k S c⁻¹ * tInv * huInv) * w ^ 2 +
        tInv * huInv * d4 * w ^ 4 := by rw [hhu_inv]; ring

/-- In a domain `O` with `ev_stalk : O →+* k` whose kernel is `(w0)` (`w0 ≠ 0`), an odd-order
(`p ^ m`, `p > 2`) endomorphism `α` with `α w0 = w0 * q0` and `ev_stalk q0 = -1` contradicts `2 ≠ 0` in `k`. -/
lemma odd_stalk_order_contradiction {p : ℕ} [Fact p.Prime] (hp : 2 < p) (m : ℕ)
    {k : Type u} [Field k] (h2 : (2 : k) ≠ 0)
    {O : Type u} [CommRing O] [IsDomain O]
    (α : O →+* O) (hα_pm : ∀ z : O, α^[p ^ m] z = z)
    (ev_stalk : O →+* k) {w0 q0 : O} (hw0_ne : w0 ≠ 0)
    (hev_w0 : ev_stalk w0 = 0)
    (hker_ev_stalk : RingHom.ker ev_stalk = Ideal.span ({w0} : Set O))
    (hα_w0 : α w0 = w0 * q0) (hev_q0 : ev_stalk q0 = -1) : False := by
  have hq0_add1 : q0 + 1 ∈ Ideal.span ({w0} : Set O) := by
    rw [← hker_ev_stalk]
    change ev_stalk (q0 + 1) = 0
    rw [map_add, hev_q0, map_one, neg_add_cancel]
  have hα_step : α w0 + w0 ∈ Ideal.span ({w0 ^ 2} : Set O) := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hq0_add1
    have heq : α w0 + w0 = w0 ^ 2 * a := by
      rw [hα_w0, show w0 * q0 + w0 = w0 * (q0 + 1) by ring, ha]; ring
    rw [heq]; exact Ideal.mul_mem_right a _ (Ideal.subset_span (Set.mem_singleton _))
  have hα_pres_w2 : ∀ z ∈ Ideal.span ({w0 ^ 2} : Set O), α z ∈ Ideal.span ({w0 ^ 2} : Set O) := by
    intro z hz
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_mul, map_pow, hα_w0, mul_pow]
    rw [show w0 ^ 2 * q0 ^ 2 * α d = w0 ^ 2 * (q0 ^ 2 * α d) by ring]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hiter_mod : ∀ r : ℕ, α^[r] w0 - (-1 : O) ^ r * w0 ∈ Ideal.span ({w0 ^ 2} : Set O) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      have heq : α (α^[r] w0) - (-1 : O) ^ (r + 1) * w0 =
          α (α^[r] w0 - (-1 : O) ^ r * w0) + (-1 : O) ^ r * (α w0 + w0) := by
        rw [map_sub, map_mul, map_pow, map_neg, map_one]; ring
      rw [heq]
      exact Ideal.add_mem _ (hα_pres_w2 _ ih) (Ideal.mul_mem_left _ _ hα_step)
  have hodd_pm : Odd (p ^ m) := (Nat.Prime.odd_of_ne_two Fact.out (by omega)).pow
  have h2w0 : (2 : O) * w0 ∈ Ideal.span ({w0 ^ 2} : Set O) := by
    have hpm_w0 := hiter_mod (p ^ m)
    rw [hα_pm w0, hodd_pm.neg_one_pow, neg_one_mul, sub_neg_eq_add, ← two_mul] at hpm_w0
    exact hpm_w0
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp h2w0
  have h2_eq : (2 : O) = w0 * d :=
    mul_right_cancel₀ hw0_ne (by rw [hd, sq]; ring)
  have h2_zero : (2 : k) = 0 := by
    have h1' := congrArg ev_stalk h2_eq
    rw [show (2 : O) = 1 + 1 from one_add_one_eq_two.symm, map_add, map_one,
      one_add_one_eq_two, map_mul, hev_w0, zero_mul] at h1'
    exact h1'
  exact h2 h2_zero

/-- Proves `Ideal.span {u' - u, w' - w} = Ideal.span {w ^ 3}` from `w' = w * q`, `q - 1 ∈ (w)`,
`q^2 - 1 = lam * w^2 + e4 * w^4` with `IsUnit lam`, and `(u' - u) = (w^4)`. -/
lemma odd_ideal_eq_span_w_cube {k : Type u} [Field k] (h2 : (2 : k) ≠ 0)
    {S : Type u} [CommRing S] [Algebra k S] {u w u' w' q lam e4 : S}
    (hlam_unit : IsUnit lam)
    (hspan_w4 : Ideal.span ({u' - u} : Set S) = Ideal.span ({w ^ 4} : Set S))
    (hq_mul : w' = w * q)
    (he4 : q ^ 2 - 1 = lam * w ^ 2 + e4 * w ^ 4)
    (hq_sub1_mem : q - 1 ∈ Ideal.span ({w} : Set S)) :
    Ideal.span ({u' - u, w' - w} : Set S) = Ideal.span ({w ^ 3} : Set S) := by
  have hprod_w3 : (w' - w) * (q + 1) = lam * w ^ 3 + e4 * w ^ 5 := by
    calc (w' - w) * (q + 1) = (w * q - w) * (q + 1) := by rw [hq_mul]
      _ = w * (q ^ 2 - 1) := by ring
      _ = w * (lam * w ^ 2 + e4 * w ^ 4) := by rw [he4]
      _ = lam * w ^ 3 + e4 * w ^ 5 := by ring
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hq_sub1_mem
  have hww_mem_w3 : w' - w ∈ Ideal.span ({w ^ 3} : Set S) := by
    have hprod_in : (w' - w) * (q + 1) ∈ Ideal.span ({w ^ 3} : Set S) := by
      rw [hprod_w3, show lam * w ^ 3 + e4 * w ^ 5 = w ^ 3 * (lam + e4 * w ^ 2) by ring]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    let z : S := algebraMap k S (2⁻¹ : k) * (w * a)
    have h2inv : algebraMap k S 2 * algebraMap k S (2⁻¹ : k) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h2, map_one]
    have hq1_eq : q + 1 = algebraMap k S 2 * (1 + z) := by
      have hq_eq : q = 1 + w * a := by calc q = 1 + (q - 1) := by ring
        _ = 1 + w * a := by rw [ha]
      have h2eq : algebraMap k S 2 = (2 : S) := map_ofNat (algebraMap k S) 2
      dsimp only [z]
      calc q + 1 = 2 + w * a := by rw [hq_eq]; ring
        _ = algebraMap k S 2 + (algebraMap k S 2 * algebraMap k S (2⁻¹ : k)) * (w * a) := by
            rw [h2inv, one_mul, h2eq]
        _ = algebraMap k S 2 * (1 + algebraMap k S (2⁻¹ : k) * (w * a)) := by ring
    have hinv_id : (q + 1) * (algebraMap k S (2⁻¹ : k) * (1 - z + z ^ 2)) = 1 + z ^ 3 := by
      rw [hq1_eq]
      calc algebraMap k S 2 * (1 + z) * (algebraMap k S (2⁻¹ : k) * (1 - z + z ^ 2))
          = (algebraMap k S 2 * algebraMap k S (2⁻¹ : k)) * ((1 + z) * (1 - z + z ^ 2)) := by ring
        _ = 1 + z ^ 3 := by rw [h2inv, one_mul]; ring
    have hmul := Ideal.mul_mem_right (algebraMap k S (2⁻¹ : k) * (1 - z + z ^ 2)) _ hprod_in
    rw [mul_assoc, hinv_id, mul_add, mul_one] at hmul
    have hz3_in : (w' - w) * z ^ 3 ∈ Ideal.span ({w ^ 3} : Set S) := by
      dsimp only [z]
      rw [show (w' - w) * (algebraMap k S (2⁻¹ : k) * (w * a)) ^ 3 =
        w ^ 3 * ((w' - w) * (algebraMap k S (2⁻¹ : k) * a) ^ 3) by ring]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    simpa using Ideal.sub_mem _ hmul hz3_in
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ (rfl | rfl)
    · have hmem : u' - u ∈ Ideal.span ({w ^ 4} : Set S) := by
        rw [← hspan_w4]; exact Ideal.subset_span (Set.mem_singleton _)
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hmem
      rw [hd, show w ^ 4 * d = w ^ 3 * (w * d) by ring]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · exact hww_mem_w3
  · rintro _ rfl
    have hw4_in : w ^ 4 ∈ Ideal.span ({u' - u, w' - w} : Set S) := by
      have hm : w ^ 4 ∈ Ideal.span ({u' - u} : Set S) := by
        rw [hspan_w4]; exact Ideal.subset_span (Set.mem_singleton _)
      exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hm
    have hprod_in : (w' - w) * (q + 1) ∈ Ideal.span ({u' - u, w' - w} : Set S) :=
      Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hw5_in : e4 * w ^ 5 ∈ Ideal.span ({u' - u, w' - w} : Set S) := by
      rw [show e4 * w ^ 5 = (e4 * w) * w ^ 4 by ring]
      exact Ideal.mul_mem_left _ _ hw4_in
    have hlam_w3 : lam * w ^ 3 ∈ Ideal.span ({u' - u, w' - w} : Set S) := by
      have hsub := Ideal.sub_mem _ hprod_in hw5_in
      rw [hprod_w3, add_sub_cancel_right] at hsub
      exact hsub
    simpa [← mul_assoc, hlam_unit.val_inv_mul] using
      Ideal.mul_mem_left _ ((hlam_unit.unit⁻¹ : Sˣ) : S) hlam_w3

/-- Identifies `S ⧸ (w ^ 3) ≃ₐ[k] k[X] ⧸ (X ^ 3)` and concludes `Module.finrank k (S ⧸ (w ^ 3)) = 3`. -/
lemma odd_finrank_quot_w_cube_eq_three {k : Type u} [Field k] {c b : k} (hc : c ≠ 0)
    (fInf h h1 : Polynomial k) (hfInf_eq : fInf = Polynomial.X * h)
    (hh1 : h = 1 + Polynomial.X * h1)
    {B S : Type u} [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
    [Algebra B S] [IsScalarTower k B S]
    (eR1 : HyperellipticAffineRing c fInf ≃ₐ[k] B)
    (r_map : B →ₐ[k] S) (hr_eq : ∀ x, r_map x = algebraMap B S x)
    (s1 : B)
    (hs1 : s1 = (1 + algebraMap k B b * eR1 (hyperellipticX c fInf)) *
      Polynomial.aeval (eR1 (hyperellipticX c fInf)) h)
    [IsLocalization.Away s1 S]
    {huInv : S}
    (hw_sq : r_map (eR1 (hyperellipticY c fInf)) ^ 2 =
      algebraMap k S c * (r_map (eR1 (hyperellipticX c fInf)) *
        Polynomial.aeval (r_map (eR1 (hyperellipticX c fInf))) h))
    (hu_eq_w2 : r_map (eR1 (hyperellipticX c fInf)) =
      algebraMap k S c⁻¹ * huInv * r_map (eR1 (hyperellipticY c fInf)) ^ 2) :
    Module.finrank k (S ⧸ Ideal.span ({r_map (eR1 (hyperellipticY c fInf)) ^ 3} : Set S)) = 3 := by
  let R1 := HyperellipticAffineRing c fInf
  let u1 : B := eR1 (hyperellipticX c fInf)
  let w1 : B := eR1 (hyperellipticY c fInf)
  let u : S := r_map u1
  let w : S := r_map w1
  let Iw : Ideal S := Ideal.span ({w ^ 3} : Set S)
  let IX3 : Ideal k[X] := Ideal.span ({Polynomial.X ^ 3} : Set k[X])
  let Q3 := k[X] ⧸ IX3
  let T : Q3 := Ideal.Quotient.mk IX3 Polynomial.X
  have hT3 : T ^ 3 = 0 := by
    change Ideal.Quotient.mk IX3 Polynomial.X ^ 3 = 0
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let Φ0 : k[X] →ₐ[k] (S ⧸ Iw) := Polynomial.aeval (Ideal.Quotient.mk Iw w)
  let Φ : Q3 →ₐ[k] (S ⧸ Iw) := Ideal.Quotient.liftₐ IX3 Φ0 (by
    intro q hq
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hq
    dsimp only [Φ0]
    rw [map_mul, map_pow, Polynomial.aeval_X, ← map_pow]
    have h0 : Ideal.Quotient.mk Iw (w ^ 3) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [h0, zero_mul])
  let uQ : Q3 := algebraMap k Q3 c⁻¹ * T ^ 2
  have huQ2 : uQ ^ 2 = 0 := by
    dsimp only [uQ]
    calc (algebraMap k Q3 c⁻¹ * T ^ 2) ^ 2
        = algebraMap k Q3 c⁻¹ ^ 2 * T * T ^ 3 := by ring
      _ = 0 := by rw [hT3, mul_zero]
  let _ : Algebra k[X] Q3 := (Polynomial.aeval uQ).toRingHom.toAlgebra
  have hQ3_rel : T ^ 2 = algebraMap k[X] Q3 (Polynomial.C c * fInf) := by
    rw [hfInf_eq, hh1]
    change T ^ 2 = Polynomial.aeval uQ (Polynomial.C c * (Polynomial.X * (1 + Polynomial.X * h1)))
    rw [map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_add, map_one, map_mul,
      Polynomial.aeval_X]
    calc T ^ 2 = (algebraMap k Q3 c * algebraMap k Q3 c⁻¹) * T ^ 2 := by
            rw [← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
      _ = algebraMap k Q3 c * uQ + algebraMap k Q3 c * uQ ^ 2 * Polynomial.aeval uQ h1 := by
            rw [huQ2, mul_zero, zero_mul, add_zero]; dsimp only [uQ]; ring
      _ = algebraMap k Q3 c * (uQ * (1 + uQ * Polynomial.aeval uQ h1)) := by ring
  let ψ_R1_base : R1 →ₐ[k[X]] Q3 := hyperellipticLift c fInf T hQ3_rel
  let ψ_R1 : R1 →ₐ[k] Q3 :=
    { toRingHom := ψ_R1_base.toRingHom
      commutes' := fun a => by
        change ψ_R1_base (algebraMap k[X] R1 (Polynomial.C a)) = algebraMap k Q3 a
        rw [ψ_R1_base.commutes]
        change Polynomial.aeval uQ (Polynomial.C a) = algebraMap k Q3 a
        exact Polynomial.aeval_C uQ a }
  let ψ_V1 : B →ₐ[k] Q3 := ψ_R1.comp eR1.symm.toAlgHom
  have hψ_V1_u1 : ψ_V1 u1 = uQ := by
    dsimp only [ψ_V1, u1]
    change ψ_R1_base (eR1.symm (eR1 (hyperellipticX c fInf))) = uQ
    rw [eR1.symm_apply_apply]
    change ψ_R1_base (algebraMap k[X] R1 Polynomial.X) = uQ
    rw [ψ_R1_base.commutes]; exact Polynomial.aeval_X uQ
  have hψ_V1_w1 : ψ_V1 w1 = T := by
    dsimp only [ψ_V1, w1]
    change ψ_R1_base (eR1.symm (eR1 (hyperellipticY c fInf))) = T
    rw [eR1.symm_apply_apply]; exact hyperellipticLift_Y c fInf T hQ3_rel
  have hs1_unit_Q3 : IsUnit (ψ_V1 s1) := by
    have hval : ψ_V1 s1 = 1 + uQ * (algebraMap k Q3 b + Polynomial.aeval uQ h1) := by
      rw [hs1]
      change ψ_V1 ((1 + algebraMap k B b * u1) * Polynomial.aeval u1 h) = _
      rw [map_mul, map_add, map_one, map_mul, ψ_V1.commutes, hψ_V1_u1,
        ← Polynomial.aeval_algHom_apply, hψ_V1_u1, hh1, map_add, map_one, map_mul, Polynomial.aeval_X]
      calc (1 + algebraMap k Q3 b * uQ) * (1 + uQ * Polynomial.aeval uQ h1)
          = 1 + uQ * (algebraMap k Q3 b + Polynomial.aeval uQ h1) +
            algebraMap k Q3 b * uQ ^ 2 * Polynomial.aeval uQ h1 := by ring
        _ = 1 + uQ * (algebraMap k Q3 b + Polynomial.aeval uQ h1) := by rw [huQ2, mul_zero, zero_mul, add_zero]
    refine isUnit_iff_exists_inv.mpr ⟨1 - uQ * (algebraMap k Q3 b + Polynomial.aeval uQ h1), ?_⟩
    rw [hval]
    calc (1 + uQ * (algebraMap k Q3 b + Polynomial.aeval uQ h1)) *
          (1 - uQ * (algebraMap k Q3 b + Polynomial.aeval uQ h1))
        = 1 - uQ ^ 2 * (algebraMap k Q3 b + Polynomial.aeval uQ h1) ^ 2 := by ring
      _ = 1 := by rw [huQ2, zero_mul, sub_zero]
  let ψ_S : S →ₐ[k] Q3 := IsLocalization.Away.liftAlgHom (S := S) (f := ψ_V1) s1 hs1_unit_Q3
  have hψ_S_w : ψ_S w = T := by
    dsimp only [w]; rw [hr_eq]
    change IsLocalization.Away.lift s1 (g := ψ_V1.toRingHom) hs1_unit_Q3 (algebraMap B S w1) = T
    rw [IsLocalization.Away.lift_eq]; exact hψ_V1_w1
  have hψ_S_u : ψ_S u = uQ := by
    dsimp only [u]; rw [hr_eq]
    change IsLocalization.Away.lift s1 (g := ψ_V1.toRingHom) hs1_unit_Q3 (algebraMap B S u1) = uQ
    rw [IsLocalization.Away.lift_eq]; exact hψ_V1_u1
  let Ψ : (S ⧸ Iw) →ₐ[k] Q3 := Ideal.Quotient.liftₐ Iw ψ_S (by
    intro s hs
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hs
    rw [map_mul, map_pow, hψ_S_w, hT3, zero_mul])
  let eQ3 : (S ⧸ Iw) ≃ₐ[k] Q3 := AlgEquiv.ofAlgHom Ψ Φ
    (by
      apply Ideal.Quotient.algHom_ext k
      apply Polynomial.algHom_ext
      change Ψ (Polynomial.aeval (Ideal.Quotient.mk Iw w) Polynomial.X) = T
      rw [Polynomial.aeval_X]
      exact hψ_S_w)
    (by
      apply Ideal.Quotient.algHom_ext k
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers s1)
      apply RingHom.ext; intro x
      change (Φ.comp Ψ) (Ideal.Quotient.mk Iw (algebraMap B S x)) =
        Ideal.Quotient.mk Iw (algebraMap B S x)
      rw [← hr_eq]
      set q1 := (hyperellipticBasis c fInf).repr (eR1.symm x) 0
      set q2 := (hyperellipticBasis c fInf).repr (eR1.symm x) 1
      have hq := hyperelliptic_eq_add_mul_Y c fInf (eR1.symm x)
      have hx : x = eR1 (algebraMap k[X] R1 q1) + eR1 (algebraMap k[X] R1 q2) * w1 := by
        have h1' := congrArg eR1 hq
        rw [map_add, map_mul, eR1.apply_symm_apply] at h1'
        exact h1'
      suffices ∀ (g : (S ⧸ Iw) →ₐ[k] (S ⧸ Iw)),
          g (Ideal.Quotient.mk Iw u) = Ideal.Quotient.mk Iw u →
          g (Ideal.Quotient.mk Iw w) = Ideal.Quotient.mk Iw w →
          g (Ideal.Quotient.mk Iw (r_map x)) = Ideal.Quotient.mk Iw (r_map x) by
        apply this (Φ.comp Ψ)
        · change Φ (ψ_S u) = Ideal.Quotient.mk Iw u
          rw [hψ_S_u]
          dsimp only [uQ]
          rw [map_mul, Φ.commutes, map_pow]
          have hΦT : Φ T = Ideal.Quotient.mk Iw w := Polynomial.aeval_X (Ideal.Quotient.mk Iw w)
          rw [hΦT, ← map_pow]
          change Ideal.Quotient.mk Iw (algebraMap k S c⁻¹) * Ideal.Quotient.mk Iw (w ^ 2) =
            Ideal.Quotient.mk Iw u
          rw [← map_mul]
          apply Ideal.Quotient.eq.mpr
          have hdiff : algebraMap k S c⁻¹ * w ^ 2 - u = u ^ 2 * Polynomial.aeval u h1 := by
            rw [hw_sq, hh1, map_add, map_one, map_mul, Polynomial.aeval_X]
            have hc_inv : algebraMap k S c⁻¹ * algebraMap k S c = 1 := by
              rw [← map_mul, inv_mul_cancel₀ hc, map_one]
            calc algebraMap k S c⁻¹ * (algebraMap k S c * (u * (1 + u * Polynomial.aeval u h1))) - u
                = (algebraMap k S c⁻¹ * algebraMap k S c) * (u + u ^ 2 * Polynomial.aeval u h1) - u := by ring
              _ = u ^ 2 * Polynomial.aeval u h1 := by rw [hc_inv, one_mul]; ring
          have hu_eq_w2' : u = algebraMap k S c⁻¹ * huInv * w ^ 2 := hu_eq_w2
          rw [hdiff, show u ^ 2 * Polynomial.aeval u h1 =
              (algebraMap k S c⁻¹ * huInv * w ^ 2) ^ 2 * Polynomial.aeval u h1 from
            congrArg (fun x => x ^ 2 * Polynomial.aeval u h1) hu_eq_w2']
          rw [show (algebraMap k S c⁻¹ * huInv * w ^ 2) ^ 2 * Polynomial.aeval u h1 =
            w ^ 3 * ((algebraMap k S c⁻¹ * huInv) ^ 2 * w * Polynomial.aeval u h1) by ring]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
        · change Φ (ψ_S w) = Ideal.Quotient.mk Iw w
          rw [hψ_S_w]; exact Polynomial.aeval_X (Ideal.Quotient.mk Iw w)
      intro g hgu hgw
      have hpoly : ∀ p : k[X],
          g (Ideal.Quotient.mk Iw (r_map (eR1 (algebraMap k[X] R1 p)))) =
          Ideal.Quotient.mk Iw (r_map (eR1 (algebraMap k[X] R1 p))) := by
        intro p
        have h1' : (r_map.comp (eR1.toAlgHom.comp (IsScalarTower.toAlgHom k k[X] R1))) =
            Polynomial.aeval u := by
          apply Polynomial.algHom_ext
          change r_map (eR1 (hyperellipticX c fInf)) = Polynomial.aeval u Polynomial.X
          rw [Polynomial.aeval_X]
        have hp_eq : r_map (eR1 (algebraMap k[X] R1 p)) = Polynomial.aeval u p := AlgHom.congr_fun h1' p
        rw [hp_eq]
        have hmk : Ideal.Quotient.mk Iw (Polynomial.aeval u p) =
            Polynomial.aeval (Ideal.Quotient.mk Iw u) p :=
          (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ k Iw) u p).symm
        rw [hmk, ← Polynomial.aeval_algHom_apply g (Ideal.Quotient.mk Iw u) p, hgu]
      rw [hx, map_add, map_mul, map_add, map_mul, map_add, map_mul, hpoly q1, hpoly q2, hgw])
  rw [LinearEquiv.finrank_eq eQ3.toLinearEquiv]
  have hX3_ne : (Polynomial.X ^ 3 : k[X]) ≠ 0 := pow_ne_zero 3 Polynomial.X_ne_zero
  rw [finrank_poly_quot_span hX3_ne, Polynomial.natDegree_X_pow]

end SimplyBranched.Conductors.DDMM
