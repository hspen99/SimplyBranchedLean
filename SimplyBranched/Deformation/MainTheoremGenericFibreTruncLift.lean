/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.Deformation.FormalTrunc
public import Mathlib.RingTheory.Etale.Basic

/-!
# Infinitesimal lifting on truncated polynomial rings for formal charts

Constructs `truncLiftOneDim` (`S₀ →+* Ω[[X]]`) and `truncLiftTwoDim`
(`S →+* Ω[[t]][[X]]`, compatible with the `t = 0` reduction) from étale polynomial chart maps
via successive lifts along `TruncRing B m := B[X] / (X^(m+1))`.
-/

@[expose] public noncomputable section

universe u

namespace SimplyBranched.Deformation

section LocalChartTruncLifting

abbrev TruncRing (B : Type u) [CommRing B] (m : ℕ) : Type u :=
  Polynomial B ⧸ Ideal.span {(Polynomial.X : Polynomial B) ^ (m + 1)}

def truncRingAug (B : Type u) [CommRing B] (m : ℕ) : TruncRing B m →+* B :=
  Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial B) ^ (m + 1)})
    (Polynomial.eval₂RingHom (RingHom.id B) 0) fun p hp => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      change Polynomial.eval₂ (RingHom.id B) 0 ((Polynomial.X : Polynomial B) ^ (m + 1) * q) = 0
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, zero_pow (Nat.succ_ne_zero m), zero_mul]

lemma truncRingAug_surjective (B : Type u) [CommRing B] (m : ℕ) :
    Function.Surjective (truncRingAug B m) := fun b =>
  ⟨Ideal.Quotient.mk _ (Polynomial.C b), by change Polynomial.eval₂ (RingHom.id B) 0 (Polynomial.C b) = b; simp⟩

lemma isNilpotent_ker_truncRingAug (B : Type u) [CommRing B] (m : ℕ) :
    IsNilpotent (RingHom.ker (truncRingAug B m)) := by
  let I : Ideal (Polynomial B) := Ideal.span {(Polynomial.X : Polynomial B) ^ (m + 1)}
  let q : Polynomial B →+* TruncRing B m := Ideal.Quotient.mk I
  have hle : RingHom.ker (truncRingAug B m) ≤ Ideal.span {q Polynomial.X} := fun y hy => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hp0 : p.coeff 0 = 0 := by
      have h := RingHom.mem_ker.mp hy; change Polynomial.eval₂ (RingHom.id B) 0 p = 0 at h
      simpa [Polynomial.eval₂_at_zero] using h
    obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hp0
    change q p ∈ Ideal.span {q Polynomial.X}; rw [hr, map_mul]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  refine ⟨m + 1, eq_bot_iff.mpr ((Ideal.pow_right_mono hle (m + 1)).trans ?_)⟩
  rw [Ideal.span_singleton_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), Ideal.span_singleton_zero]

def truncToTruncRing (B : Type u) [CommRing B] (m : ℕ) : PowerSeries B →+* TruncRing B m where
  toFun f := Ideal.Quotient.mk _ (PowerSeries.trunc (m + 1) f)
  map_one' := by rw [PowerSeries.trunc_one]; rfl
  map_mul' f g := by
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]; intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc]
    simp only [hd, ↓reduceIte, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hd, ← Polynomial.coe_mul]; rw [Polynomial.coeff_coe, sub_self]
  map_zero' := by rw [map_zero, map_zero]
  map_add' f g := by rw [map_add, map_add]

lemma truncRingAug_comp_truncToTruncRing (B : Type u) [CommRing B] (m : ℕ) (f : PowerSeries B) :
    truncRingAug B m (truncToTruncRing B m f) = f.constantCoeff := by
  change Polynomial.eval₂ (RingHom.id B) 0 (PowerSeries.trunc (m + 1) f) = f.constantCoeff
  rw [Polynomial.eval₂_at_zero, RingHom.id_apply, PowerSeries.coeff_trunc]; simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

def truncRingProj (B : Type u) [CommRing B] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : TruncRing B m₂ →+* TruncRing B m₁ :=
  Ideal.Quotient.lift _ (Ideal.Quotient.mk _) fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp; rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨Polynomial.X ^ (m₂ - m₁) * q, by rw [show (Polynomial.X : Polynomial B) ^ (m₂ + 1) = Polynomial.X ^ (m₁ + 1) * Polynomial.X ^ (m₂ - m₁) from by rw [← pow_add]; congr 1; omega, mul_assoc]⟩

lemma truncRingProj_comp_truncToTruncRing (B : Type u) [CommRing B] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    (truncRingProj B h).comp (truncToTruncRing B m₂) = truncToTruncRing B m₁ := RingHom.ext fun f => by
  change Ideal.Quotient.mk _ (PowerSeries.trunc (m₂ + 1) f) = Ideal.Quotient.mk _ (PowerSeries.trunc (m₁ + 1) f)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]; intro d hd
  simp [Polynomial.coeff_sub, PowerSeries.coeff_trunc, hd, Nat.lt_of_lt_of_le hd (Nat.add_le_add_right h 1)]

lemma truncRingAug_comp_truncRingProj (B : Type u) [CommRing B] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    (truncRingAug B m₁).comp (truncRingProj B h) = truncRingAug B m₂ := RingHom.ext fun x => Quotient.inductionOn x fun _ => rfl

def truncRingMap {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂] (φ : B₁ →+* B₂) (m : ℕ) : TruncRing B₁ m →+* TruncRing B₂ m :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (Polynomial.mapRingHom φ)) fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [RingHom.comp_apply, map_mul, map_pow, Polynomial.coe_mapRingHom, Polynomial.map_X, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

lemma truncRingMap_mk_C {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂] (φ : B₁ →+* B₂) (m : ℕ) (b : B₁) :
    truncRingMap φ m (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial B₁) ^ (m + 1)}) (Polynomial.C b)) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial B₂) ^ (m + 1)}) (Polynomial.C (φ b)) := by
  change Ideal.Quotient.mk _ ((Polynomial.C b).map φ) = _; rw [Polynomial.map_C]

lemma truncRingAug_comp_truncRingMap {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂] (φ : B₁ →+* B₂) (m : ℕ) :
    (truncRingAug B₂ m).comp (truncRingMap φ m) = φ.comp (truncRingAug B₁ m) := RingHom.ext fun x => Quotient.inductionOn x fun p => by
  change Polynomial.eval₂ (RingHom.id B₂) 0 (p.map φ) = φ (Polynomial.eval₂ (RingHom.id B₁) 0 p); simp [Polynomial.eval₂_at_zero]

def truncRingCoeff (B : Type u) [CommRing B] (m j : ℕ) (hj : j ≤ m) : TruncRing B m →+ B :=
  ((Ideal.span {(Polynomial.X : Polynomial B) ^ (m + 1)}).restrictScalars B |>.liftQ (Polynomial.lcoeff B j) fun p hp => by
    change p ∈ Ideal.span {(Polynomial.X : Polynomial B) ^ (m + 1)} at hp
    rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hp; exact hp j (Nat.lt_succ_of_le hj)).toAddMonoidHom

lemma truncRingCoeff_truncToTruncRing (B : Type u) [CommRing B] (m j : ℕ) (hj : j ≤ m) (f : PowerSeries B) :
    truncRingCoeff B m j hj (truncToTruncRing B m f) = PowerSeries.coeff j f := by
  change (PowerSeries.trunc (m + 1) f).coeff j = _; rw [PowerSeries.coeff_trunc]; simp [Nat.lt_succ_of_le hj]

lemma truncRingCoeff_proj (B : Type u) [CommRing B] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (j : ℕ) (hj : j ≤ m₁) (r : TruncRing B m₂) :
    truncRingCoeff B m₁ j hj (truncRingProj B h r) = truncRingCoeff B m₂ j (hj.trans h) r := Quotient.inductionOn r fun _ => rfl

lemma truncRingCoeff_map {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂] (φ : B₁ →+* B₂) (m j : ℕ) (hj : j ≤ m) (r : TruncRing B₁ m) :
    truncRingCoeff B₂ m j hj (truncRingMap φ m r) = φ (truncRingCoeff B₁ m j hj r) :=
  Quotient.inductionOn r fun p => by change (p.map φ).coeff j = φ (p.coeff j); exact Polynomial.coeff_map φ j

lemma truncRing_ext {B : Type u} [CommRing B] {m : ℕ} {a b : TruncRing B m}
    (h : ∀ j (hj : j ≤ m), truncRingCoeff B m j hj a = truncRingCoeff B m j hj b) : a = b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]; intro d hd; rw [Polynomial.coeff_sub, sub_eq_zero]; exact h d (Nat.lt_succ_iff.mp hd)

lemma truncToTruncRing_X (B : Type u) [CommRing B] (m : ℕ) :
    truncToTruncRing B m PowerSeries.X = Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial B) ^ (m + 1)}) Polynomial.X := by
  refine truncRing_ext fun j hj => ?_; rw [truncRingCoeff_truncToTruncRing, PowerSeries.coeff_X]
  change _ = (Polynomial.X : Polynomial B).coeff j; rw [Polynomial.coeff_X]; cases j with | zero => simp | succ k => cases k <;> simp

lemma etaleLift_exists {A B C S : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing S]
    (α : A →+* S) (hα : α.Etale) (βB : A →+* B) (βC : A →+* C)
    (g : B →+* C) (hg_surj : Function.Surjective g) (hg_ker : IsNilpotent (RingHom.ker g))
    (hg_A : g.comp βB = βC) (f : S →+* C) (hf_A : f.comp α = βC) :
    ∃ h : S →+* B, h.comp α = βB ∧ g.comp h = f := by
  let _ : Algebra A S := α.toAlgebra; let _ : Algebra A B := βB.toAlgebra; let _ : Algebra A C := βC.toAlgebra
  have _ : Algebra.Etale A S := (RingHom.etale_algebraMap (R := A) (S := S)).mp hα
  let gₐ : B →ₐ[A] C := { g with commutes' := fun a => RingHom.congr_fun hg_A a }
  let fₐ : S →ₐ[A] C := { f with commutes' := fun a => RingHom.congr_fun hf_A a }
  let hₐ : S →ₐ[A] B := Algebra.FormallySmooth.liftOfSurjective fₐ gₐ hg_surj hg_ker
  exact ⟨hₐ.toRingHom, RingHom.ext hₐ.commutes, RingHom.ext fun x => by
    change gₐ (hₐ x) = fₐ x; exact AlgHom.congr_fun (Algebra.FormallySmooth.comp_liftOfSurjective fₐ gₐ hg_surj hg_ker) x⟩

lemma etaleLift_unique {A B C S : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing S]
    (α : A →+* S) (hα : α.Etale) (βB : A →+* B) (βC : A →+* C)
    (g : B →+* C) (hg_ker : IsNilpotent (RingHom.ker g)) (hg_A : g.comp βB = βC)
    (h₁ h₂ : S →+* B) (h₁_A : h₁.comp α = βB) (h₂_A : h₂.comp α = βB) (heq : g.comp h₁ = g.comp h₂) : h₁ = h₂ := by
  let _ : Algebra A S := α.toAlgebra; let _ : Algebra A B := βB.toAlgebra; let _ : Algebra A C := βC.toAlgebra
  have _ : Algebra.Etale A S := (RingHom.etale_algebraMap (R := A) (S := S)).mp hα
  exact congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.lift_unique'
    { g with commutes' := fun a => RingHom.congr_fun hg_A a } hg_ker
    { h₁ with commutes' := fun a => RingHom.congr_fun h₁_A a }
    { h₂ with commutes' := fun a => RingHom.congr_fun h₂_A a } (AlgHom.ext fun x => RingHom.congr_fun heq x))

def polyRingHom {R B : Type u} [CommRing R] [CommRing B] (φ : R →+* B) (x : B) : Polynomial R →+* B :=
  Polynomial.eval₂RingHom φ x

@[simp] lemma polyRingHom_C {R B : Type u} [CommRing R] [CommRing B] (φ : R →+* B) (x : B) (r : R) :
    polyRingHom φ x (Polynomial.C r) = φ r := Polynomial.eval₂_C φ x

@[simp] lemma polyRingHom_X {R B : Type u} [CommRing R] [CommRing B] (φ : R →+* B) (x : B) :
    polyRingHom φ x Polynomial.X = x := Polynomial.eval₂_X φ x

lemma polyRingHom_comp {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    (g : B →+* C) (φ : R →+* B) (x : B) : g.comp (polyRingHom φ x) = polyRingHom (g.comp φ) (g x) :=
  Polynomial.ringHom_ext (fun r => by simp) (by simp)

/-- Lift an étale `Ω[X] →+* S₀` map and `Ω`-point `ev₀` to `S₀ →+* Ω[[X]]`. -/
def truncLiftOneDim {Ω S₀ : Type u} [Field Ω] [CommRing S₀]
    (α₀ : Polynomial Ω →+* S₀) (hα₀ : α₀.Etale) (ev₀ : S₀ →+* Ω)
    (hev₀_C : ∀ c : Ω, ev₀ (α₀ (Polynomial.C c)) = c) (hev₀_X : ev₀ (α₀ Polynomial.X) = 0) :
    { Φ₀ : S₀ →+* PowerSeries Ω //
      (∀ c : Ω, Φ₀ (α₀ (Polynomial.C c)) = PowerSeries.C c) ∧
      Φ₀ (α₀ Polynomial.X) = PowerSeries.X ∧ (∀ s, (Φ₀ s).constantCoeff = ev₀ s) } := by
  let β_Ω : Polynomial Ω →+* Ω := polyRingHom (RingHom.id Ω) 0
  have hev₀_A : ev₀.comp α₀ = β_Ω :=
    Polynomial.ringHom_ext (fun c => by rw [RingHom.comp_apply, polyRingHom_C, RingHom.id_apply, hev₀_C])
      (by rw [RingHom.comp_apply, polyRingHom_X, hev₀_X])
  let β : ∀ m, Polynomial Ω →+* TruncRing Ω m :=
    fun m => polyRingHom ((Ideal.Quotient.mk _).comp Polynomial.C) (Ideal.Quotient.mk _ Polynomial.X)
  have hβ_aug : ∀ m, (truncRingAug Ω m).comp (β m) = β_Ω := fun m => by
    rw [polyRingHom_comp]; refine Polynomial.ringHom_ext (fun c => ?_) (by simp [truncRingAug, β_Ω])
    simp only [RingHom.comp_apply, polyRingHom_C, β_Ω]; change Polynomial.eval₂ (RingHom.id Ω) 0 (Polynomial.C c) = c; simp
  let ψ : ∀ m, { h : S₀ →+* TruncRing Ω m // h.comp α₀ = β m ∧ (truncRingAug Ω m).comp h = ev₀ } := fun m =>
    let hex := etaleLift_exists α₀ hα₀ (β m) β_Ω (truncRingAug Ω m) (truncRingAug_surjective Ω m)
      (isNilpotent_ker_truncRingAug Ω m) (hβ_aug m) ev₀ hev₀_A
    ⟨hex.choose, hex.choose_spec⟩
  have hcompat : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂), (truncRingProj Ω h).comp (ψ m₂).1 = (ψ m₁).1 := fun {m₁ m₂} h =>
    etaleLift_unique α₀ hα₀ (β m₁) β_Ω (truncRingAug Ω m₁) (isNilpotent_ker_truncRingAug Ω m₁) (hβ_aug m₁)
      ((truncRingProj Ω h).comp (ψ m₂).1) (ψ m₁).1
      (by rw [RingHom.comp_assoc, (ψ m₂).2.1, polyRingHom_comp]; refine Polynomial.ringHom_ext (fun c => rfl) (by simp [truncRingProj, β]))
      (ψ m₁).2.1 (by rw [← RingHom.comp_assoc, truncRingAug_comp_truncRingProj, (ψ m₂).2.2, (ψ m₁).2.2])
  let toFun : S₀ → PowerSeries Ω := fun s => PowerSeries.mk fun m => truncRingCoeff Ω m m le_rfl ((ψ m).1 s)
  have htrunc : ∀ m s, truncToTruncRing Ω m (toFun s) = (ψ m).1 s := fun m s => truncRing_ext fun j hj => by
    rw [truncRingCoeff_truncToTruncRing]; dsimp only [toFun]
    rw [PowerSeries.coeff_mk, ← hcompat hj, RingHom.comp_apply, truncRingCoeff_proj]
  let Φ₀ : S₀ →+* PowerSeries Ω :=
    { toFun := toFun
      map_one' := by ext m; rw [← truncRingCoeff_truncToTruncRing Ω m m le_rfl (toFun 1), htrunc, map_one, ← map_one (truncToTruncRing Ω m), truncRingCoeff_truncToTruncRing]
      map_mul' := fun x y => by ext m; rw [← truncRingCoeff_truncToTruncRing Ω m m le_rfl (toFun (x * y)), ← truncRingCoeff_truncToTruncRing Ω m m le_rfl (toFun x * toFun y), htrunc, map_mul, ← htrunc, ← htrunc, ← map_mul]
      map_zero' := by ext m; rw [← truncRingCoeff_truncToTruncRing Ω m m le_rfl (toFun 0), htrunc, map_zero, ← map_zero (truncToTruncRing Ω m), truncRingCoeff_truncToTruncRing]
      map_add' := fun x y => by ext m; rw [← truncRingCoeff_truncToTruncRing Ω m m le_rfl (toFun (x + y)), ← truncRingCoeff_truncToTruncRing Ω m m le_rfl (toFun x + toFun y), htrunc, map_add, ← htrunc, ← htrunc, ← map_add] }
  have hΦ_trunc : ∀ m, (truncToTruncRing Ω m).comp Φ₀ = (ψ m).1 := fun m => RingHom.ext (htrunc m)
  refine ⟨Φ₀, fun c => ?_, ?_, fun s => ?_⟩
  · ext m; have h := RingHom.congr_fun (ψ m).2.1 (Polynomial.C c); simp only [RingHom.comp_apply, β, polyRingHom_C] at h
    rw [← truncRingCoeff_truncToTruncRing Ω m m le_rfl (Φ₀ _), ← RingHom.comp_apply, hΦ_trunc m, h, congrArg (Ideal.Quotient.mk _) (PowerSeries.trunc_C m c).symm]
    change truncRingCoeff Ω m m le_rfl (truncToTruncRing Ω m (PowerSeries.C c)) = _
    exact truncRingCoeff_truncToTruncRing Ω m m le_rfl (PowerSeries.C c)
  · ext m; have h := RingHom.congr_fun (ψ m).2.1 Polynomial.X; simp only [RingHom.comp_apply, β, polyRingHom_X] at h
    rw [← truncRingCoeff_truncToTruncRing Ω m m le_rfl (Φ₀ _), ← RingHom.comp_apply, hΦ_trunc m, h, ← truncToTruncRing_X Ω m, truncRingCoeff_truncToTruncRing]
  · rw [← truncRingAug_comp_truncToTruncRing Ω 0 (Φ₀ s), ← RingHom.comp_apply (truncToTruncRing Ω 0) Φ₀, hΦ_trunc 0]; exact RingHom.congr_fun (ψ 0).2.2 s

/-- Two-step infinitesimal lift of an étale `Ω[[t]][X] →+* S` map and `Ω`-point `ev₀` to `S →+* Ω[[t]][[X]]`. -/
def truncLiftTwoDim {Ω S : Type u} [Field Ω] [CommRing S] (α : Polynomial (PowerSeries Ω) →+* S) (hα : α.Etale)
    (ev₀ : S →+* Ω) (hev₀_C : ∀ f : PowerSeries Ω, ev₀ (α (Polynomial.C f)) = f.constantCoeff) (hev₀_X : ev₀ (α Polynomial.X) = 0) :
    { Φ : S →+* PowerSeries (PowerSeries Ω) // (∀ f : PowerSeries Ω, Φ (α (Polynomial.C f)) = PowerSeries.C f) ∧ Φ (α Polynomial.X) = PowerSeries.X ∧
      (∀ (Φ₀_S : S →+* PowerSeries Ω), (∀ f : PowerSeries Ω, Φ₀_S (α (Polynomial.C f)) = PowerSeries.C f.constantCoeff) →
        Φ₀_S (α Polynomial.X) = PowerSeries.X → (∀ s, (Φ₀_S s).constantCoeff = ev₀ s) → ∀ s, Φ₀_S s = (Φ s).map (powerSeriesAug Ω).toRingHom) } := by
  let augΩ := (powerSeriesAug Ω).toRingHom; let β_Ω := polyRingHom augΩ 0
  have hev₀_A : ev₀.comp α = β_Ω :=
    Polynomial.ringHom_ext (fun f => by rw [RingHom.comp_apply, polyRingHom_C, hev₀_C]; rfl)
      (by rw [RingHom.comp_apply, polyRingHom_X, hev₀_X])
  let βt : ∀ n, Polynomial (PowerSeries Ω) →+* TruncRing Ω n := fun n => polyRingHom (truncToTruncRing Ω n) 0
  have hβt_aug : ∀ n, (truncRingAug Ω n).comp (βt n) = β_Ω := fun n => by
    rw [polyRingHom_comp, map_zero]; dsimp only [β_Ω]; congr 1; exact RingHom.ext (truncRingAug_comp_truncToTruncRing Ω n)
  let ψ_t : ∀ n, { h : S →+* TruncRing Ω n // h.comp α = βt n ∧ (truncRingAug Ω n).comp h = ev₀ } := fun n =>
    let hex := etaleLift_exists α hα (βt n) β_Ω (truncRingAug Ω n) (truncRingAug_surjective Ω n) (isNilpotent_ker_truncRingAug Ω n) (hβt_aug n) ev₀ hev₀_A
    ⟨hex.choose, hex.choose_spec⟩
  have hψt_compat : ∀ {n₁ n₂ : ℕ} (h : n₁ ≤ n₂), (truncRingProj Ω h).comp (ψ_t n₂).1 = (ψ_t n₁).1 := fun {n₁ n₂} h =>
    etaleLift_unique α hα (βt n₁) β_Ω (truncRingAug Ω n₁) (isNilpotent_ker_truncRingAug Ω n₁) (hβt_aug n₁) ((truncRingProj Ω h).comp (ψ_t n₂).1) (ψ_t n₁).1
      (by rw [RingHom.comp_assoc, (ψ_t n₂).2.1, polyRingHom_comp, truncRingProj_comp_truncToTruncRing]; simp [βt]) (ψ_t n₁).2.1
      (by rw [← RingHom.comp_assoc, truncRingAug_comp_truncRingProj, (ψ_t n₂).2.2, (ψ_t n₁).2.2])
  let β : ∀ n m, Polynomial (PowerSeries Ω) →+* TruncRing (TruncRing Ω n) m := fun n m =>
    polyRingHom ((Ideal.Quotient.mk _).comp (Polynomial.C.comp (truncToTruncRing Ω n))) (Ideal.Quotient.mk _ Polynomial.X)
  have hβ_aug : ∀ n m, (truncRingAug (TruncRing Ω n) m).comp (β n m) = βt n := fun n m => by
    rw [polyRingHom_comp]; refine Polynomial.ringHom_ext (fun f => ?_) (by simp [truncRingAug, βt])
    simp only [RingHom.comp_apply, polyRingHom_C, βt]; change Polynomial.eval₂ (RingHom.id _) 0 (Polynomial.C _) = _; simp
  let ψ : ∀ n m, { h : S →+* TruncRing (TruncRing Ω n) m // h.comp α = β n m ∧ (truncRingAug (TruncRing Ω n) m).comp h = (ψ_t n).1 } := fun n m =>
    let hex := etaleLift_exists α hα (β n m) (βt n) (truncRingAug (TruncRing Ω n) m) (truncRingAug_surjective _ m)
      (isNilpotent_ker_truncRingAug _ m) (hβ_aug n m) (ψ_t n).1 (ψ_t n).2.1
    ⟨hex.choose, hex.choose_spec⟩
  have hm_compat : ∀ n {m₁ m₂ : ℕ} (h : m₁ ≤ m₂), (truncRingProj (TruncRing Ω n) h).comp (ψ n m₂).1 = (ψ n m₁).1 := fun n {m₁ m₂} h =>
    etaleLift_unique α hα (β n m₁) (βt n) (truncRingAug _ m₁) (isNilpotent_ker_truncRingAug _ m₁) (hβ_aug n m₁)
      ((truncRingProj _ h).comp (ψ n m₂).1) (ψ n m₁).1 (by rw [RingHom.comp_assoc, (ψ n m₂).2.1, polyRingHom_comp]; rfl) (ψ n m₁).2.1
      (by rw [← RingHom.comp_assoc, truncRingAug_comp_truncRingProj, (ψ n m₂).2.2, (ψ n m₁).2.2])
  have hn_compat : ∀ {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (m : ℕ), (truncRingMap (truncRingProj Ω h) m).comp (ψ n₂ m).1 = (ψ n₁ m).1 := fun {n₁ n₂} h m => by
    refine etaleLift_unique α hα (β n₁ m) (βt n₁) (truncRingAug _ m) (isNilpotent_ker_truncRingAug _ m) (hβ_aug n₁ m)
      ((truncRingMap (truncRingProj Ω h) m).comp (ψ n₂ m).1) (ψ n₁ m).1 ?_ (ψ n₁ m).2.1
      (by rw [← RingHom.comp_assoc, truncRingAug_comp_truncRingMap, RingHom.comp_assoc, (ψ n₂ m).2.2, hψt_compat h, (ψ n₁ m).2.2])
    rw [RingHom.comp_assoc, (ψ n₂ m).2.1, polyRingHom_comp]; refine Polynomial.ringHom_ext (fun f => ?_) (by simp [truncRingMap, β])
    simp only [RingHom.comp_apply, polyRingHom_C, β]
    rw [truncRingMap_mk_C, ← RingHom.comp_apply (truncRingProj Ω h), truncRingProj_comp_truncToTruncRing]
  let truncNM : ∀ n m, PowerSeries (PowerSeries Ω) →+* TruncRing (TruncRing Ω n) m := fun n m =>
    (truncToTruncRing (TruncRing Ω n) m).comp (PowerSeries.map (truncToTruncRing Ω n))
  let toFun : S → PowerSeries (PowerSeries Ω) := fun s => PowerSeries.mk fun m => PowerSeries.mk fun n =>
    truncRingCoeff Ω n n le_rfl (truncRingCoeff (TruncRing Ω n) m m le_rfl ((ψ n m).1 s))
  have htruncNM : ∀ n m s, truncNM n m (toFun s) = (ψ n m).1 s := fun n m s => truncRing_ext fun j hj => truncRing_ext fun i hi => by
    rw [RingHom.comp_apply, truncRingCoeff_truncToTruncRing, PowerSeries.coeff_map, truncRingCoeff_truncToTruncRing]
    dsimp only [toFun]; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← hn_compat hi j, RingHom.comp_apply,
      truncRingCoeff_map, ← hm_compat n hj, RingHom.comp_apply, truncRingCoeff_proj, truncRingCoeff_proj]
  have hcoord : ∀ {n m} (f : PowerSeries (PowerSeries Ω)),
      (f.coeff m).coeff n = truncRingCoeff Ω n n le_rfl (truncRingCoeff (TruncRing Ω n) m m le_rfl (truncNM n m f)) :=
    fun f => by dsimp only [truncNM]; rw [RingHom.comp_apply, truncRingCoeff_truncToTruncRing, PowerSeries.coeff_map, truncRingCoeff_truncToTruncRing]
  let Φ : S →+* PowerSeries (PowerSeries Ω) :=
    { toFun := toFun
      map_one' := by ext m n; rw [hcoord (toFun 1), htruncNM, map_one, ← map_one (truncNM n m), ← hcoord 1]
      map_mul' := fun x y => by ext m n; rw [hcoord (toFun (x * y)), hcoord (toFun x * toFun y), htruncNM, map_mul, ← htruncNM, ← htruncNM, ← map_mul]
      map_zero' := by ext m n; rw [hcoord (toFun 0), htruncNM, map_zero, ← map_zero (truncNM n m), ← hcoord 0]
      map_add' := fun x y => by ext m n; rw [hcoord (toFun (x + y)), hcoord (toFun x + toFun y), htruncNM, map_add, ← htruncNM, ← htruncNM, ← map_add] }
  have hΦ_apply : ∀ s, Φ s = toFun s := fun _ => rfl
  refine ⟨Φ, fun f => ?_, ?_, fun Φ₀_S hC hX hcc s => ?_⟩
  · ext m n; have hb := RingHom.congr_fun (ψ n m).2.1 (Polynomial.C f); simp only [RingHom.comp_apply, β, polyRingHom_C] at hb
    have h1 : ((Φ (α (Polynomial.C f))).coeff m).coeff n = truncRingCoeff Ω n n le_rfl (truncRingCoeff (TruncRing Ω n) m m le_rfl ((ψ n m).1 (α (Polynomial.C f)))) := by
      rw [hΦ_apply]; dsimp only [toFun]; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rw [h1, hb]; change truncRingCoeff Ω n n le_rfl ((Polynomial.C (truncToTruncRing Ω n f)).coeff m) = _
    rw [Polynomial.coeff_C, PowerSeries.coeff_C]; cases m with | zero => simp [truncRingCoeff_truncToTruncRing] | succ k => simp
  · ext m n; have hb := RingHom.congr_fun (ψ n m).2.1 Polynomial.X; simp only [RingHom.comp_apply, β, polyRingHom_X] at hb
    have h1 : ((Φ (α Polynomial.X)).coeff m).coeff n = truncRingCoeff Ω n n le_rfl (truncRingCoeff (TruncRing Ω n) m m le_rfl ((ψ n m).1 (α Polynomial.X))) := by
      rw [hΦ_apply]; dsimp only [toFun]; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rw [h1, hb]; change truncRingCoeff Ω n n le_rfl ((Polynomial.X : Polynomial (TruncRing Ω n)).coeff m) = _
    rw [Polynomial.coeff_X, PowerSeries.coeff_X]; cases m with
    | zero => simp
    | succ k => cases k with
      | zero =>
        have hone : truncRingCoeff Ω n n le_rfl (1 : TruncRing Ω n) = PowerSeries.coeff n (1 : PowerSeries Ω) := by
          rw [← map_one (truncToTruncRing Ω n), truncRingCoeff_truncToTruncRing]
        simp [hone]
      | succ l => simp
  · ext m; let π_aug := truncRingAug Ω 0
    let β₀ : Polynomial (PowerSeries Ω) →+* TruncRing Ω m := polyRingHom ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial Ω) ^ (m + 1)})).comp (Polynomial.C.comp augΩ)) (Ideal.Quotient.mk _ Polynomial.X)
    have hβ₀_aug : (truncRingAug Ω m).comp β₀ = β_Ω := by
      rw [polyRingHom_comp]; refine Polynomial.ringHom_ext (fun f => ?_) (by simp [β_Ω, truncRingAug])
      simp only [RingHom.comp_apply, polyRingHom_C, β_Ω]; change Polynomial.eval₂ (RingHom.id Ω) 0 (Polynomial.C (augΩ f)) = augΩ f; simp
    have h_m : (truncToTruncRing Ω m).comp Φ₀_S = (truncRingMap π_aug m).comp (ψ 0 m).1 := by
      refine etaleLift_unique α hα β₀ β_Ω (truncRingAug Ω m) (isNilpotent_ker_truncRingAug Ω m) hβ₀_aug ((truncToTruncRing Ω m).comp Φ₀_S) ((truncRingMap π_aug m).comp (ψ 0 m).1) ?_ ?_ ?_
      · rw [RingHom.comp_assoc]; refine Polynomial.ringHom_ext (fun f => ?_) ?_
        · simp only [RingHom.comp_apply, hC f, β₀, polyRingHom_C]; exact congrArg (Ideal.Quotient.mk _) (PowerSeries.trunc_C m (augΩ f))
        · simp only [RingHom.comp_apply, hX, β₀, polyRingHom_X]; exact truncToTruncRing_X Ω m
      · rw [RingHom.comp_assoc, (ψ 0 m).2.1, polyRingHom_comp]; refine Polynomial.ringHom_ext (fun f => ?_) (by simp [truncRingMap, β₀])
        simp only [RingHom.comp_apply, β₀, polyRingHom_C]; change Ideal.Quotient.mk _ ((Polynomial.C (truncToTruncRing Ω 0 f)).map π_aug) = _; rw [Polynomial.map_C, truncRingAug_comp_truncToTruncRing]; rfl
      · have hrhs : (truncRingAug Ω m).comp ((truncRingMap π_aug m).comp (ψ 0 m).1) = ev₀ := by
          rw [← RingHom.comp_assoc, truncRingAug_comp_truncRingMap, RingHom.comp_assoc, (ψ 0 m).2.2, (ψ_t 0).2.2]
        exact RingHom.ext fun r => by rw [RingHom.comp_apply, RingHom.comp_apply, truncRingAug_comp_truncToTruncRing, hcc]; exact (RingHom.congr_fun hrhs r).symm
    have hm := congrArg (truncRingCoeff Ω m m le_rfl) (RingHom.congr_fun h_m s)
    rw [RingHom.comp_apply, truncRingCoeff_truncToTruncRing, RingHom.comp_apply, truncRingCoeff_map] at hm
    have haug : π_aug (truncRingCoeff (TruncRing Ω 0) m m le_rfl ((ψ 0 m).1 s)) = augΩ (PowerSeries.mk fun n => truncRingCoeff Ω n n le_rfl (truncRingCoeff (TruncRing Ω n) m m le_rfl ((ψ n m).1 s))) := by
      change truncRingAug Ω 0 _ = PowerSeries.constantCoeff _; rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (truncRingCoeff (TruncRing Ω 0) m m le_rfl ((ψ 0 m).1 s))
      rw [← hp]; change Polynomial.eval₂ (RingHom.id Ω) 0 p = Polynomial.lcoeff Ω 0 p; rw [Polynomial.eval₂_at_zero]; rfl
    rw [hm, haug, PowerSeries.coeff_map, hΦ_apply]; dsimp only [toFun]; rw [PowerSeries.coeff_mk]

end LocalChartTruncLifting

end SimplyBranched.Deformation
