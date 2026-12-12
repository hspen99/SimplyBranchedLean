/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ComponentTraceGeom
public import SimplyBranched.Conductors.DDMM.EtaleCohomologyDefs

/-!
# Classification and Infinity-Chart Action of `p`-Power Hyperelliptic Automorphisms

Provides:
1. `algEquiv_poly_translation_of_pPow_order`: any `p`-power-order `k`-automorphism `ψ_A1` of `k[X]`
   in characteristic `p` lifting to a hyperelliptic curve is a translation `X ↦ X + b`.
2. `hyperelliptic_aut_eq_id_of_b_eq_zero`: if `b = 0` and `p > 2`, then `φ = id`.
3. `psi_on_infOpen_basicOpen`: if `b ≠ 0`, `ψ` maps `D(1 + b·U) ⊆ InfOpen` into `InfOpen`
   and satisfies `ψ^*(U) · (1 + b·U) = U`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u

/-! ## Section 1: Open-Subscheme Section Helpers and `isoPow` Compatibilities -/

lemma opens_ι_appTop_comp_topIso_hom {X : Scheme.{u}} (U : X.Opens) :
    U.ι.appTop ≫ U.topIso.hom = X.presheaf.map (homOfLE le_top).op := by
  rw [Scheme.Opens.ι_appTop]
  change X.presheaf.map _ ≫ X.presheaf.map _ = _
  rw [← Functor.map_comp]
  exact congrArg X.presheaf.map (Subsingleton.elim _ _)

lemma opens_homOfLE_appTop_comp_topIso_hom {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V) :
    (X.homOfLE h).appTop ≫ U.topIso.hom = V.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
  rw [opens_topIso_hom_appTop_eq (f := 𝟙 X) h (X.homOfLE h)
    (by rw [Category.comp_id, Scheme.homOfLE_ι])]
  congr 1

private lemma ι_appLE_self_top {X : Scheme.{u}} (U : X.Opens) :
    U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv :=
  (X.presheaf.map_comp _ _).symm.trans (congrArg X.presheaf.map (Subsingleton.elim _ _))

private lemma appLE_top_of_comp_ι {X Y : Scheme.{u}} {U : Y.Opens}
    {f : X ⟶ Y} {g : X ⟶ U.toScheme} (hg : g ≫ U.ι = f) (hf : ⊤ ≤ f ⁻¹ᵁ U) :
    f.appLE U ⊤ hf = U.topIso.inv ≫ g.appTop := by
  subst hg
  rw [← Scheme.Hom.appLE_comp_appLE g U.ι U ⊤ ⊤ U.ι_preimage_self.ge le_rfl, ι_appLE_self_top]
  exact congrArg (U.topIso.inv ≫ ·) (Scheme.Hom.appLE_eq_app g (U := ⊤))

/-- Iterated composition of an endomorphism in a category. -/
private def homPow {C : Type*} [Category C] {X : C} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => f ≫ homPow f n

private lemma homPow_comm {C : Type*} [Category C] {X : C} (f : X ⟶ X) (r : ℕ) :
    f ≫ homPow f r = homPow f r ≫ f := by
  induction r with
  | zero => simp [homPow]
  | succ r ih =>
    dsimp only [homPow]
    rw [Category.assoc, ← ih]

lemma isoPow_comp_eq {C : Type*} [Category C] {X Y : C} (φ : X ≅ X) (ψ : Y ≅ Y)
    (π : X ⟶ Y) (h : φ.hom ≫ π = π ≫ ψ.hom) (r : ℕ) :
    (isoPow φ r).hom ≫ π = π ≫ (isoPow ψ r).hom := by
  induction r with
  | zero => simp [isoPow]
  | succ r ih =>
    change (φ.hom ≫ (isoPow φ r).hom) ≫ π = π ≫ (ψ.hom ≫ (isoPow ψ r).hom)
    rw [Category.assoc, ih, ← Category.assoc, h, Category.assoc]

lemma isoPow_A1_restrict {k : Type u} [Field k]
    (ψ : (projectiveLine k).toScheme ≅ (projectiveLine k).toScheme)
    (ψ_A1 : Polynomial k ≃ₐ[k] Polynomial k)
    (hψ_A1 : (A1Open (Spec (.of k))).ι ≫ ψ.hom =
      (A1SpecIso k).hom ≫ Spec.map (CommRingCat.ofHom ψ_A1.toRingHom) ≫
        (A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι)
    (r : ℕ) :
    (A1Open (Spec (.of k))).ι ≫ (isoPow ψ r).hom =
      (A1SpecIso k).hom ≫ Spec.map (CommRingCat.ofHom (ψ_A1 ^ r).toRingHom) ≫
        (A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι := by
  let U0 : (projectiveLine k).toScheme.Opens := A1Open (Spec (.of k))
  let eA1 : U0.toScheme ≅ Spec (.of k[X]) := A1SpecIso k
  have hψ_A1' : U0.ι ≫ ψ.hom =
      eA1.hom ≫ Spec.map (CommRingCat.ofHom ψ_A1.toRingHom) ≫ eA1.inv ≫ U0.ι := hψ_A1
  change U0.ι ≫ (isoPow ψ r).hom =
      eA1.hom ≫ Spec.map (CommRingCat.ofHom (ψ_A1 ^ r).toRingHom) ≫ eA1.inv ≫ U0.ι
  induction r with
  | zero =>
    have h1 : CommRingCat.ofHom ((ψ_A1 ^ 0).toRingHom) = 𝟙 (CommRingCat.of k[X]) := by
      ext1; rfl
    change U0.ι ≫ 𝟙 _ = _
    rw [h1, Spec.map_id, Category.id_comp, Iso.hom_inv_id_assoc, Category.comp_id]
  | succ r ih =>
    change U0.ι ≫ (ψ.hom ≫ (isoPow ψ r).hom) = _
    rw [← Category.assoc, hψ_A1', Category.assoc, Category.assoc, Category.assoc, ih,
      ← Category.assoc eA1.inv, Iso.inv_hom_id, Category.id_comp,
      ← Category.assoc (Spec.map _), ← Spec.map_comp]
    congr 2
    have hpow : CommRingCat.ofHom (ψ_A1 ^ r).toRingHom ≫ CommRingCat.ofHom ψ_A1.toRingHom =
        CommRingCat.ofHom (ψ_A1 ^ (r + 1)).toRingHom := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro p
      change ψ_A1 ((ψ_A1 ^ r) p) = (ψ_A1 ^ (r + 1)) p
      rw [pow_succ']
      rfl
    rw [hpow]

/-! ## Section 2: Automorphism Classification and `b = 0` Case -/

/-- Any `p`-power-order `k`-algebra automorphism `ψ_A1` of `k[X]` in characteristic `p` arising from
a `p`-power-order automorphism of a hyperelliptic curve is a translation `X ↦ X + b`. -/
theorem algEquiv_poly_translation_of_pPow_order {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p]
    {C : SmoothCurve k} (π : CurveCover k C (projectiveLine k)) (c : k) (f : Polynomial k)
    (hmodel : IsHyperellipticAffineModel π c f)
    (φ : C.toScheme ≅ C.toScheme)
    (ψ : (projectiveLine k).toScheme ≅ (projectiveLine k).toScheme)
    (ψ_A1 : Polynomial k ≃ₐ[k] Polynomial k)
    (hcomm : φ.hom ≫ π.toHom = π.toHom ≫ ψ.hom)
    (hψ_A1 : (A1Open (Spec (.of k))).ι ≫ ψ.hom =
      (A1SpecIso k).hom ≫ Spec.map (CommRingCat.ofHom ψ_A1.toRingHom) ≫
        (A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι)
    (hp_ord : ∃ m : ℕ, (isoPow φ (p ^ m)).hom = 𝟙 C.toScheme) :
    ∃ b : k, ψ_A1 Polynomial.X = Polynomial.X + Polynomial.C b := by
  obtain ⟨m, hm⟩ := hp_ord
  obtain ⟨-, -, -, -, ⟨⟨e0, he0⟩⟩⟩ := hmodel
  let U0 : (projectiveLine k).toScheme.Opens := A1Open (Spec (.of k))
  let V0 := π.toHom ⁻¹ᵁ U0
  let R0 := HyperellipticAffineRing c f
  let eA1 : U0.toScheme ≅ Spec (.of k[X]) := A1SpecIso k
  let e0' : V0.toScheme ≅ Spec (.of R0) := e0
  have he0' : e0'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k[X] R0)) =
      π.toHom.resLE U0 V0 le_rfl ≫ eA1.hom := he0
  have hiso : U0.ι ≫ (isoPow ψ (p ^ m)).hom =
      eA1.hom ≫ Spec.map (CommRingCat.ofHom (ψ_A1 ^ (p ^ m)).toRingHom) ≫ eA1.inv ≫ U0.ι :=
    isoPow_A1_restrict ψ ψ_A1 hψ_A1 (p ^ m)
  have hπ_fix : π.toHom = π.toHom ≫ (isoPow ψ (p ^ m)).hom := by
    have h1 := isoPow_comp_eq φ ψ π.toHom hcomm (p ^ m)
    rw [hm, Category.id_comp] at h1
    exact h1
  have hres_fix : π.toHom.resLE U0 V0 le_rfl ≫ eA1.hom =
      (π.toHom.resLE U0 V0 le_rfl ≫ eA1.hom) ≫
        Spec.map (CommRingCat.ofHom (ψ_A1 ^ (p ^ m)).toRingHom) := by
    have h1 : V0.ι ≫ π.toHom = (V0.ι ≫ π.toHom) ≫ (isoPow ψ (p ^ m)).hom := by
      rw [Category.assoc]; exact congrArg (V0.ι ≫ ·) hπ_fix
    rw [← Scheme.Hom.resLE_comp_ι π.toHom (U := U0) (V := V0) le_rfl,
      Category.assoc (π.toHom.resLE U0 V0 le_rfl), hiso] at h1
    have h2 : π.toHom.resLE U0 V0 le_rfl =
        π.toHom.resLE U0 V0 le_rfl ≫ eA1.hom ≫
          Spec.map (CommRingCat.ofHom (ψ_A1 ^ (p ^ m)).toRingHom) ≫ eA1.inv :=
      (cancel_mono U0.ι).mp (by simpa only [Category.assoc] using h1)
    calc π.toHom.resLE U0 V0 le_rfl ≫ eA1.hom
        = (π.toHom.resLE U0 V0 le_rfl ≫ eA1.hom ≫
            Spec.map (CommRingCat.ofHom (ψ_A1 ^ (p ^ m)).toRingHom) ≫ eA1.inv) ≫ eA1.hom := by
            rw [← h2]
      _ = (π.toHom.resLE U0 V0 le_rfl ≫ eA1.hom) ≫
            Spec.map (CommRingCat.ofHom (ψ_A1 ^ (p ^ m)).toRingHom) := by
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← he0'] at hres_fix
  have hspec : Spec.map (CommRingCat.ofHom (algebraMap k[X] R0)) =
      Spec.map (CommRingCat.ofHom (algebraMap k[X] R0)) ≫
        Spec.map (CommRingCat.ofHom (ψ_A1 ^ (p ^ m)).toRingHom) :=
    (cancel_epi e0'.hom).mp (by simpa only [Category.assoc] using hres_fix)
  rw [← Spec.map_comp] at hspec
  have hring : CommRingCat.ofHom (algebraMap k[X] R0) =
      CommRingCat.ofHom (ψ_A1 ^ (p ^ m)).toRingHom ≫ CommRingCat.ofHom (algebraMap k[X] R0) := by
    have hnat1 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k[X] R0))
    have hnat2 := Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (ψ_A1 ^ (p ^ m)).toRingHom ≫ CommRingCat.ofHom (algebraMap k[X] R0))
    have happ := congrArg Scheme.Hom.appTop hspec
    exact (cancel_epi (Scheme.ΓSpecIso (.of k[X])).hom).mp (by rw [← hnat1, ← hnat2, happ])
  have hpow_id : ∀ q : k[X], (ψ_A1 ^ (p ^ m)) q = q := fun q => by
    apply hyperelliptic_algebraMap_injective c f
    exact (congrArg (fun g : CommRingCat.of k[X] ⟶ CommRingCat.of R0 => g.hom q) hring).symm
  let q := ψ_A1 Polynomial.X
  let r := ψ_A1.symm Polynomial.X
  have hcomp_eq : r.comp q = Polynomial.X := by
    have haeval : ∀ t : k[X], ψ_A1 t = t.comp q := fun t => by
      have h1 : ψ_A1.toAlgHom = Polynomial.aeval q := Polynomial.algHom_ext (by simp [q])
      have h2 := AlgHom.congr_fun h1 t
      simpa [Polynomial.comp_eq_aeval] using h2
    calc r.comp q = ψ_A1 r := (haeval r).symm
      _ = Polynomial.X := ψ_A1.apply_symm_apply Polynomial.X
  have hdeg_mul : r.natDegree * q.natDegree = 1 := by
    rw [← Polynomial.natDegree_comp, hcomp_eq, Polynomial.natDegree_X]
  have hq_deg : q.natDegree = 1 := Nat.eq_one_of_mul_eq_one_left hdeg_mul
  let a : k := q.coeff 1
  let b : k := q.coeff 0
  have hq_eq : q = Polynomial.C a * Polynomial.X + Polynomial.C b := by
    ext n
    rcases n with _ | _ | n
    · simp [b]
    · simp [a]
    · have hgt : q.natDegree < n + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hC : ∀ c : k, ψ_A1 (Polynomial.C c) = Polynomial.C c := fun c => ψ_A1.commutes c
  have hiter : ∀ t : ℕ, ∃ b_t : k, (ψ_A1 ^ t) Polynomial.X =
      Polynomial.C (a ^ t) * Polynomial.X + Polynomial.C b_t := by
    intro t
    induction t with
    | zero => exact ⟨0, by simp⟩
    | succ t ih =>
      obtain ⟨b_t, hbt⟩ := ih
      refine ⟨a ^ t * b + b_t, ?_⟩
      rw [pow_succ']
      change ψ_A1 ((ψ_A1 ^ t) Polynomial.X) = _
      rw [hbt, map_add, map_mul, hC, hC]
      change Polynomial.C (a ^ t) * q + Polynomial.C b_t = _
      rw [hq_eq, mul_add, ← mul_assoc, ← map_mul, pow_succ, ← map_mul, add_assoc, ← map_add]
  obtain ⟨bm, hbm⟩ := hiter (p ^ m)
  have hapow : a ^ (p ^ m) = 1 := by
    have h1 := congrArg (fun g : k[X] => g.coeff 1) (hbm.symm.trans (hpow_id Polynomial.X))
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C, ite_true, one_ne_zero, ite_false, mul_one, add_zero] at h1
    exact h1
  have ha1 : a = 1 := by
    have hsub : (a - 1) ^ (p ^ m) = 0 := by
      rw [sub_pow_char_pow, hapow, one_pow, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  refine ⟨b, ?_⟩
  change q = Polynomial.X + Polynomial.C b
  rw [hq_eq, ha1, map_one, one_mul]

/-- If `b = 0` (`ψ_A1 X = X`) and `p > 2`, then any `p`-power-order automorphism `φ` over `ψ`
is the identity on `C`. -/
theorem hyperelliptic_aut_eq_id_of_b_eq_zero {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {k : Type u} [Field k] [CharP k p]
    {C : SmoothCurve k} (π : CurveCover k C (projectiveLine k)) (c : k) (f : Polynomial k)
    (hmodel : IsHyperellipticAffineModel π c f)
    (φ : C.toScheme ≅ C.toScheme)
    (ψ : (projectiveLine k).toScheme ≅ (projectiveLine k).toScheme)
    (ψ_A1 : Polynomial k ≃ₐ[k] Polynomial k)
    (hφ_over : φ.hom ≫ C.str = C.str)
    (hcomm : φ.hom ≫ π.toHom = π.toHom ≫ ψ.hom)
    (hψ_A1 : (A1Open (Spec (.of k))).ι ≫ ψ.hom =
      (A1SpecIso k).hom ≫ Spec.map (CommRingCat.ofHom ψ_A1.toRingHom) ≫
        (A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι)
    (hp_ord : ∃ m : ℕ, (isoPow φ (p ^ m)).hom = 𝟙 C.toScheme)
    (hψ_X : ψ_A1 Polynomial.X = Polynomial.X) :
    φ.hom = 𝟙 C.toScheme := by
  obtain ⟨m, hm⟩ := hp_ord
  obtain ⟨-, -, -, -, ⟨⟨e0, he0⟩⟩⟩ := hmodel
  have h2 : (2 : k) ≠ 0 := by
    intro h0
    have h2' : ((2 : ℕ) : k) = 0 := by simpa using h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp h2'
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hψ_id_alg : ψ_A1 = AlgEquiv.refl := by
    apply AlgEquiv.ext; intro q
    exact AlgHom.congr_fun (Polynomial.algHom_ext (by simpa using hψ_X) :
      ψ_A1.toAlgHom = AlgHom.id k k[X]) q
  let U0 : (projectiveLine k).toScheme.Opens := A1Open (Spec (.of k))
  let V0 := π.toHom ⁻¹ᵁ U0
  let R0 := HyperellipticAffineRing c f
  let eA1 : U0.toScheme ≅ Spec (.of k[X]) := A1SpecIso k
  let e0' : V0.toScheme ≅ Spec (.of R0) := e0
  have hψ_A1' : U0.ι ≫ ψ.hom =
      eA1.hom ≫ Spec.map (CommRingCat.ofHom ψ_A1.toRingHom) ≫ eA1.inv ≫ U0.ι := hψ_A1
  have he0' : e0'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k[X] R0)) =
      π.toHom.resLE U0 V0 le_rfl ≫ eA1.hom := he0
  have hU0_fix : U0.ι ≫ ψ.hom = U0.ι := by
    rw [hψ_A1', hψ_id_alg]
    have hid : CommRingCat.ofHom (AlgEquiv.refl : k[X] ≃ₐ[k] k[X]).toRingHom =
        𝟙 (CommRingCat.of k[X]) := by ext1; rfl
    rw [hid, Spec.map_id, Category.id_comp, Iso.hom_inv_id_assoc]
  have hV0_le : V0 ≤ φ.hom ⁻¹ᵁ V0 := fun x hx => by
    change π.toHom.base (φ.hom.base x) ∈ U0
    have h1 := congrArg (fun g : C.toScheme ⟶ (projectiveLine k).toScheme => g.base x) hcomm
    change π.toHom.base (φ.hom.base x) = ψ.hom.base (π.toHom.base x) at h1
    rw [h1]
    have h2' := congrArg (fun g : U0.toScheme ⟶ (projectiveLine k).toScheme =>
      g.base ⟨π.toHom.base x, hx⟩) hU0_fix
    exact (h2'.symm ▸ hx : ψ.hom.base (π.toHom.base x) ∈ U0)
  let φ0 : V0.toScheme ⟶ V0.toScheme := φ.hom.resLE V0 V0 hV0_le
  have hφ0_ι : φ0 ≫ V0.ι = V0.ι ≫ φ.hom := Scheme.Hom.resLE_comp_ι φ.hom hV0_le
  have hφ0_π : φ0 ≫ π.toHom.resLE U0 V0 le_rfl = π.toHom.resLE U0 V0 le_rfl := by
    apply (cancel_mono U0.ι).mp
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hφ0_ι, Category.assoc,
      hcomm, ← Category.assoc, ← Scheme.Hom.resLE_comp_ι π.toHom (U := U0) (V := V0) le_rfl,
      Category.assoc, hU0_fix]
  let g0 : Spec (.of R0) ⟶ Spec (.of R0) := e0'.inv ≫ φ0 ≫ e0'.hom
  have hg0_base : g0 ≫ Spec.map (CommRingCat.ofHom (algebraMap k[X] R0)) =
      Spec.map (CommRingCat.ofHom (algebraMap k[X] R0)) := by
    dsimp only [g0]
    rw [Category.assoc, Category.assoc, he0', ← Category.assoc φ0, hφ0_π, ← he0', Iso.inv_hom_id_assoc]
  let αHom : CommRingCat.of R0 ⟶ CommRingCat.of R0 :=
    (Scheme.ΓSpecIso (.of R0)).inv ≫ g0.appTop ≫ (Scheme.ΓSpecIso (.of R0)).hom
  let α : R0 →+* R0 := αHom.hom
  have hg0_eq : g0 = Spec.map αHom := by
    apply ext_of_isAffine
    rw [← cancel_mono (Scheme.ΓSpecIso (.of R0)).hom, Scheme.ΓSpecIso_naturality]
    simp [αHom]
  have hα_base : ∀ q : k[X], α (algebraMap k[X] R0 q) = algebraMap k[X] R0 q := by
    have hring : CommRingCat.ofHom (algebraMap k[X] R0) ≫ αHom =
        CommRingCat.ofHom (algebraMap k[X] R0) := by
      have hspec : Spec.map (CommRingCat.ofHom (algebraMap k[X] R0) ≫ αHom) =
          Spec.map (CommRingCat.ofHom (algebraMap k[X] R0)) := by
        rw [Spec.map_comp, ← hg0_eq, hg0_base]
      have h1 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k[X] R0) ≫ αHom)
      have h2' := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k[X] R0))
      have happ := congrArg Scheme.Hom.appTop hspec
      exact (cancel_epi (Scheme.ΓSpecIso (.of k[X])).hom).mp (by rw [← h1, ← h2', happ])
    intro q
    exact congrArg (fun h : CommRingCat.of k[X] ⟶ CommRingCat.of R0 => h.hom q) hring
  have hφ0_pow : ∀ r : ℕ, homPow φ0 r ≫ V0.ι = V0.ι ≫ (isoPow φ r).hom := by
    intro r
    induction r with
    | zero => simp [homPow, isoPow]
    | succ r ih =>
      change (φ0 ≫ homPow φ0 r) ≫ V0.ι = V0.ι ≫ (φ.hom ≫ (isoPow φ r).hom)
      rw [Category.assoc, ih, ← Category.assoc, hφ0_ι, Category.assoc]
  have hφ0_pm : homPow φ0 (p ^ m) = 𝟙 V0.toScheme := by
    apply (cancel_mono V0.ι).mp
    rw [hφ0_pow (p ^ m), hm, Category.id_comp, Category.comp_id]
  have hg0_pow : ∀ r : ℕ, homPow g0 r = e0'.inv ≫ homPow φ0 r ≫ e0'.hom := by
    intro r
    induction r with
    | zero => simp [homPow]
    | succ r ih =>
      change g0 ≫ homPow g0 r = e0'.inv ≫ (φ0 ≫ homPow φ0 r) ≫ e0'.hom
      rw [ih]; simp [g0, Category.assoc]
  have hg0_pm : homPow g0 (p ^ m) = 𝟙 (Spec (.of R0)) := by
    rw [hg0_pow, hφ0_pm]; simp
  have hα_pow : ∀ r : ℕ, homPow g0 r = Spec.map (homPow αHom r) := by
    intro r
    induction r with
    | zero => dsimp only [homPow]; rw [Spec.map_id]
    | succ r ih =>
      change g0 ≫ homPow g0 r = Spec.map (αHom ≫ homPow αHom r)
      rw [Spec.map_comp, ← hg0_eq, ← ih, homPow_comm]
  have hα_iter : ∀ (r : ℕ) (x : R0), (homPow αHom r).hom x = α^[r] x := by
    intro r x
    induction r generalizing x with
    | zero => rfl
    | succ r ih =>
      change (homPow αHom r).hom (α x) = α^[r + 1] x
      rw [Function.iterate_succ_apply]
      exact ih (α x)
  have hα_pm : ∀ x : R0, α^[p ^ m] x = x := fun x => by
    have hspec : Spec.map (homPow αHom (p ^ m)) = Spec.map (𝟙 (CommRingCat.of R0)) := by
      rw [← hα_pow, hg0_pm, Spec.map_id]
    have h1 := Scheme.ΓSpecIso_naturality (homPow αHom (p ^ m))
    have h2' := Scheme.ΓSpecIso_naturality (𝟙 (CommRingCat.of R0))
    have happ := congrArg Scheme.Hom.appTop hspec
    have heq : homPow αHom (p ^ m) = 𝟙 (CommRingCat.of R0) :=
      (cancel_epi (Scheme.ΓSpecIso (.of R0)).hom).mp (by rw [← h1, ← h2', happ])
    rw [← hα_iter]
    exact congrArg (fun h : CommRingCat.of R0 ⟶ CommRingCat.of R0 => h.hom x) heq
  have hneV0 : Nonempty V0 := by
    obtain ⟨p0⟩ : Nonempty (Spec (.of k[X])) := inferInstance
    obtain ⟨x, hx⟩ := Surjective.surj (f := π.toHom) ((eA1.inv ≫ U0.ι).base p0)
    change π.toHom.base x = (eA1.inv.base p0).1 at hx
    exact ⟨⟨x, show π.toHom.base x ∈ U0 by rw [hx]; exact (eA1.inv.base p0).2⟩⟩
  have hdomV0 : IsDomain Γ(C.toScheme, V0) := @IsIntegral.component_integral C.toScheme _ V0 hneV0
  let eR0 : R0 ≃+* Γ(C.toScheme, V0) :=
    ((Scheme.ΓSpecIso (.of R0)).symm ≪≫ schemeIsoAppTop e0' ≪≫ V0.topIso).commRingCatIsoToRingEquiv
  have : IsDomain R0 := @MulEquiv.isDomain R0 Γ(C.toScheme, V0) _ _ hdomV0 eR0.toMulEquiv
  have hαY_sq : α (hyperellipticY c f) ^ 2 = hyperellipticY c f ^ 2 := by
    rw [← map_pow, hyperellipticY_sq, hα_base]
  have hαY : α (hyperellipticY c f) = hyperellipticY c f := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hαY_sq with hpos | hneg
    · exact hpos
    · exfalso
      have hneg_iter : ∀ r : ℕ, α^[r] (hyperellipticY c f) = (-1 : R0) ^ r * hyperellipticY c f := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_neg, map_one, hneg]
          ring
      have hodd : Odd (p ^ m) := (Nat.Prime.odd_of_ne_two Fact.out (by omega)).pow
      have hpm := hα_pm (hyperellipticY c f)
      rw [hneg_iter (p ^ m), hodd.neg_one_pow, neg_one_mul] at hpm
      have h2y : (2 : R0) * hyperellipticY c f = 0 := by
        rw [two_mul]
        calc hyperellipticY c f + hyperellipticY c f
            = -hyperellipticY c f + hyperellipticY c f :=
                congrArg (· + hyperellipticY c f) hpm.symm
          _ = 0 := neg_add_cancel _
      have h2ne : (2 : R0) ≠ 0 := by
        intro h0
        have hC0 : Polynomial.C (2 : k) = 0 :=
          hyperelliptic_algebraMap_injective c f (by
            rw [map_zero, show (2 : k) = 1 + 1 from one_add_one_eq_two.symm,
              map_add, map_one, map_add, map_one, one_add_one_eq_two]
            exact h0)
        exact h2 (Polynomial.C_eq_zero.mp hC0)
      exact hyperellipticY_ne_zero c f ((mul_eq_zero.mp h2y).resolve_left h2ne)
  have hα_id : αHom = 𝟙 (CommRingCat.of R0) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    rw [hyperelliptic_eq_add_mul_Y c f x]
    set q1 := (hyperellipticBasis c f).repr x 0
    set q2 := (hyperellipticBasis c f).repr x 1
    change α (algebraMap k[X] R0 q1 + algebraMap k[X] R0 q2 * hyperellipticY c f) =
      algebraMap k[X] R0 q1 + algebraMap k[X] R0 q2 * hyperellipticY c f
    rw [map_add, map_mul, hα_base, hα_base, hαY]
  have hφ0_id : φ0 = 𝟙 V0.toScheme := by
    have hg0_id : g0 = 𝟙 (Spec (.of R0)) := by rw [hg0_eq, hα_id, Spec.map_id]
    calc φ0 = e0'.hom ≫ g0 ≫ e0'.inv := by simp [g0, Category.assoc]
      _ = 𝟙 V0.toScheme := by rw [hg0_id, Category.id_comp, Iso.hom_inv_id]
  have hV0_eq : V0.ι ≫ φ.hom = V0.ι ≫ 𝟙 C.toScheme := by
    rw [← hφ0_ι, hφ0_id, Category.id_comp, Category.comp_id]
  have hdom_ι : IsDominant V0.ι :=
    AlgebraicGeometry.Opens.isDominant_ι (V0.isOpen.dense (Set.nonempty_coe_sort.mp hneV0))
  exact @ext_of_isDominant_of_isSeparated _ _ _ _ inferInstance _ _
    C.str inferInstance (by rw [Category.id_comp]; exact hφ_over) V0.ι hdom_ι hV0_eq

/-! ## Section 3: `ψ` on `InfOpen` When `b ≠ 0` -/

/-- Helper: `(Spec.map f).appTop ((ΓSpecIso R).inv r) = (ΓSpecIso S).inv (f r)`. -/
lemma specMap_appTop_ΓSpecIso_inv {R S : CommRingCat.{u}} (f : R ⟶ S) (r : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (f r) := by
  have h := congrArg (fun φ => φ r) (Scheme.ΓSpecIso_inv_naturality f)
  simpa only [CommRingCat.comp_apply] using h.symm

/-- When `ψ_A1 X = X + C b` with `b ≠ 0`, on the basic open `W_U = D(1 + b · U) ⊆ InfOpen` of `ℙ¹`,
`ψ` maps `W_U` into `InfOpen` and satisfies `ψ^*(U) · (1 + b · U) = U`. -/
theorem psi_on_infOpen_basicOpen {k : Type u} [Field k]
    (ψ : (projectiveLine k).toScheme ≅ (projectiveLine k).toScheme)
    (ψ_A1 : Polynomial k ≃ₐ[k] Polynomial k)
    (hψ_over : ψ.hom ≫ (projectiveLine k).str = (projectiveLine k).str)
    (hψ_A1 : (A1Open (Spec (.of k))).ι ≫ ψ.hom =
      (A1SpecIso k).hom ≫ Spec.map (CommRingCat.ofHom ψ_A1.toRingHom) ≫
        (A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι)
    {b : k} (hb : b ≠ 0) (hψ_X : ψ_A1 Polynomial.X = Polynomial.X + Polynomial.C b) :
    let U1 : (projectiveLine k).toScheme.Opens := InfOpen (Spec (.of k))
    let _ : Algebra k Γ((projectiveLine k).toScheme, U1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (projectiveLine k).str.appTop ≫
        (projectiveLine k).toScheme.presheaf.map (homOfLE le_top).op).hom.toAlgebra
    let sU : Γ((projectiveLine k).toScheme, U1) :=
      1 + algebraMap k Γ((projectiveLine k).toScheme, U1) b * InfCoord k
    let W_U := (projectiveLine k).toScheme.basicOpen sU
    ∃ hW : W_U ≤ ψ.hom ⁻¹ᵁ U1,
      ψ.hom.appLE U1 W_U hW (InfCoord k) *
        (projectiveLine k).toScheme.presheaf.map
          (homOfLE ((projectiveLine k).toScheme.basicOpen_le sU)).op sU =
        (projectiveLine k).toScheme.presheaf.map
          (homOfLE ((projectiveLine k).toScheme.basicOpen_le sU)).op (InfCoord k) := by
  intro U1
  let _ : Algebra k Γ((projectiveLine k).toScheme, U1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (projectiveLine k).str.appTop ≫
      (projectiveLine k).toScheme.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  let P1 := (projectiveLine k).toScheme
  let U0 : P1.Opens := A1Open (Spec (.of k))
  let xCoord : Γ(P1, U0) := A1Coord k
  let uCoord : Γ(P1, U1) := InfCoord k
  let eA1 : U0.toScheme ≅ Spec (.of k[X]) := A1SpecIso k
  let eInf : U1.toScheme ≅ Spec (.of k[X]) := InfSpecIso k
  have heA1_over : eA1.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X])) =
      U0.ι ≫ (projectiveLine k).str := ddmmA1SpecIso_hom_over k
  have heInf_over : eInf.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X])) =
      U1.ι ≫ (projectiveLine k).str := InfSpecIso_hom_over k
  have hψ_A1' : U0.ι ≫ ψ.hom =
      eA1.hom ≫ Spec.map (CommRingCat.ofHom ψ_A1.toRingHom) ≫ eA1.inv ≫ U0.ι := hψ_A1
  have hU01_inf : U0 ⊓ U1 = P1.basicOpen uCoord :=
    A1Open_inf_InfOpen_eq_basicOpen_InfCoord k
  have hcoord_mul : P1.presheaf.map (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op xCoord *
      P1.presheaf.map (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op uCoord = 1 :=
    A1Coord_mul_InfCoord_eq_one k
  let hU1aff : IsAffineOpen U1 := isAffineOpen_InfOpen k
  let sU : Γ(P1, U1) := 1 + algebraMap k Γ(P1, U1) b * uCoord
  let W_U : P1.Opens := P1.basicOpen sU
  have hWle : W_U ≤ U1 := P1.basicOpen_le sU
  have hWaff : IsAffineOpen W_U := hU1aff.basicOpen sU
  let _ : Algebra k Γ(P1, W_U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (projectiveLine k).str.appTop ≫
      P1.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  let _ : Algebra Γ(P1, U1) Γ(P1, W_U) := (P1.presheaf.map (homOfLE hWle).op).hom.toAlgebra
  have _ : IsScalarTower k Γ(P1, U1) Γ(P1, W_U) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      change (P1.presheaf.map (homOfLE le_top).op) ((projectiveLine k).str.appTop _) =
        (P1.presheaf.map (homOfLE le_top).op ≫ P1.presheaf.map (homOfLE hWle).op)
          ((projectiveLine k).str.appTop _)
      rw [← Functor.map_comp]
      exact congrArg (fun m => P1.presheaf.map m _) (Subsingleton.elim _ _)
  have _ : IsLocalization.Away sU Γ(P1, W_U) := hU1aff.isLocalization_basicOpen sU
  have hsU_unit : IsUnit (P1.presheaf.map (homOfLE hWle).op sU) :=
    IsLocalization.Away.algebraMap_isUnit sU
  let inv_sU : Γ(P1, W_U) := ((hsU_unit.unit⁻¹ : (Γ(P1, W_U))ˣ) : Γ(P1, W_U))
  have hmul_inv : P1.presheaf.map (homOfLE hWle).op sU * inv_sU = 1 := hsU_unit.mul_val_inv
  let uW : Γ(P1, W_U) := P1.presheaf.map (homOfLE hWle).op uCoord
  let γ : k[X] →ₐ[k] Γ(P1, W_U) := Polynomial.aeval (uW * inv_sU)
  let g_U : W_U.toScheme ⟶ U1.toScheme :=
    hWaff.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ eInf.inv
  have hgW_over : hWaff.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k Γ(P1, W_U))) =
      W_U.ι ≫ (projectiveLine k).str := by
    have _ : IsAffine W_U.toScheme := hWaff
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, hWaff.isoSpec_hom_appTop,
      ← cancel_mono W_U.topIso.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Scheme.ΓSpecIso_naturality,
      Category.assoc, opens_ι_appTop_comp_topIso_hom]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change (P1.presheaf.map (homOfLE le_top).op)
        ((projectiveLine k).str.appTop ((Scheme.ΓSpecIso (.of k)).inv ((Scheme.ΓSpecIso (.of k)).hom a))) =
      (P1.presheaf.map (homOfLE le_top).op) ((projectiveLine k).str.appTop a)
    congr 2
    change ((Scheme.ΓSpecIso (.of k)).hom ≫ (Scheme.ΓSpecIso (.of k)).inv) a = a
    rw [Iso.hom_inv_id]; rfl
  have hg_over : (g_U ≫ U1.ι) ≫ (projectiveLine k).str = W_U.ι ≫ (projectiveLine k).str := by
    dsimp only [g_U]
    have hinv_over : eInf.inv ≫ U1.ι ≫ (projectiveLine k).str =
        Spec.map (CommRingCat.ofHom (algebraMap k k[X])) := by
      rw [← heInf_over, Iso.inv_hom_id_assoc]
    simp only [Category.assoc]
    rw [hinv_over, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (algebraMap k k[X]) ≫ CommRingCat.ofHom γ.toRingHom =
        CommRingCat.ofHom (algebraMap k Γ(P1, W_U)) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact γ.commutes a
    rw [hcomp, hgW_over]
  have hgU_appTop_u : g_U.appTop (U1.topIso.inv uCoord) = W_U.topIso.inv (uW * inv_sU) := by
    have hInfCoord : uCoord =
        U1.topIso.hom (eInf.hom.appTop ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X)) := rfl
    dsimp only [g_U]
    rw [hInfCoord]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [show U1.topIso.inv (U1.topIso.hom (eInf.hom.appTop
          ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X))) =
          eInf.hom.appTop ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X) by
        change (U1.topIso.hom ≫ U1.topIso.inv) _ = _; rw [Iso.hom_inv_id]; rfl]
    rw [show eInf.inv.appTop (eInf.hom.appTop ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X)) =
          (Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X by
        change (eInf.inv ≫ eInf.hom).appTop _ = _; rw [Iso.inv_hom_id, Scheme.Hom.id_appTop]; rfl]
    rw [specMap_appTop_ΓSpecIso_inv, hWaff.isoSpec_hom_appTop, CommRingCat.comp_apply]
    change W_U.topIso.inv ((Scheme.ΓSpecIso Γ(P1, W_U)).hom
      ((Scheme.ΓSpecIso Γ(P1, W_U)).inv (γ Polynomial.X))) = _
    rw [show (Scheme.ΓSpecIso Γ(P1, W_U)).hom ((Scheme.ΓSpecIso Γ(P1, W_U)).inv (γ Polynomial.X)) =
          γ Polynomial.X by
        change ((Scheme.ΓSpecIso Γ(P1, W_U)).inv ≫ (Scheme.ΓSpecIso Γ(P1, W_U)).hom) _ = _
        rw [Iso.inv_hom_id]; rfl]
    simp [γ]
  -- Compare `g_U ≫ U1.ι` and `W_U.ι ≫ ψ.hom` on `D = P1.basicOpen (uCoord * sU)`.
  let D : P1.Opens := P1.basicOpen (uCoord * sU)
  have hD_le_W : D ≤ W_U := by dsimp only [D, W_U]; rw [Scheme.basicOpen_mul]; exact inf_le_right
  have hD_le_U01 : D ≤ U0 ⊓ U1 := by
    dsimp only [D]; rw [hU01_inf, Scheme.basicOpen_mul]; exact inf_le_left
  have hD_le_U0 : D ≤ U0 := hD_le_U01.trans inf_le_left
  have hD_le_U1 : D ≤ U1 := hD_le_U01.trans inf_le_right
  have hD_aff : IsAffineOpen D := hU1aff.basicOpen (uCoord * sU)
  have hD_ne : (D : Set P1).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have _ : IsReduced P1 := inferInstance
    have hzero : uCoord * sU = 0 :=
      (AlgebraicGeometry.basicOpen_eq_bot_iff _).mp (TopologicalSpace.Opens.ext hemp)
    let eU1 : k[X] ≃+* Γ(P1, U1) :=
      ((Scheme.ΓSpecIso (.of k[X])).symm ≪≫ schemeIsoAppTop eInf ≪≫
        U1.topIso).commRingCatIsoToRingEquiv
    have heC : ∀ a : k, eU1 (Polynomial.C a) = algebraMap k Γ(P1, U1) a := fun a => by
      have h1 := congrArg (fun φ : U1.toScheme ⟶ Spec (.of k) =>
        U1.topIso.hom (φ.appTop ((Scheme.ΓSpecIso (.of k)).inv a))) heInf_over
      have hL : U1.topIso.hom ((eInf.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X]))).appTop
          ((Scheme.ΓSpecIso (.of k)).inv a)) = eU1 (Polynomial.C a) := by
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, specMap_appTop_ΓSpecIso_inv]; rfl
      have hR : U1.topIso.hom ((U1.ι ≫ (projectiveLine k).str).appTop
          ((Scheme.ΓSpecIso (.of k)).inv a)) = algebraMap k Γ(P1, U1) a := by
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
        change (U1.ι.appTop ≫ U1.topIso.hom) ((projectiveLine k).str.appTop _) = _
        rw [opens_ι_appTop_comp_topIso_hom]; rfl
      exact hL.symm.trans (h1.trans hR)
    have hpoly0 : Polynomial.X * (1 + Polynomial.C b * Polynomial.X) = 0 := by
      apply eU1.injective
      rw [map_mul, map_add, map_one, map_mul, heC b, map_zero]
      exact hzero
    have hcoeff2 := congrArg (fun p : k[X] => p.coeff 2) hpoly0
    simp [mul_add, Polynomial.coeff_X_mul, Polynomial.coeff_X] at hcoeff2
    exact hb hcoeff2
  let hmap : D.toScheme ⟶ P1 := P1.homOfLE hD_le_W ≫ g_U ≫ U1.ι
  have hmap_pre_U1 : hmap ⁻¹ᵁ U1 = ⊤ :=
    TopologicalSpace.Opens.ext (Set.eq_univ_iff_forall.mpr fun z =>
      (g_U.base ((P1.homOfLE hD_le_W).base z)).2)
  have hgD_le_U01 : (⊤ : D.toScheme.Opens) ≤ hmap ⁻¹ᵁ (U0 ⊓ U1) := by
    intro x _
    change hmap.base x ∈ U0 ⊓ U1
    rw [hU01_inf]
    change x ∈ hmap ⁻¹ᵁ P1.basicOpen uCoord
    rw [Scheme.preimage_basicOpen]
    have hunit_D : IsUnit (hmap.app U1 uCoord) := by
      have happ_le : hmap.appLE U1 ⊤ hmap_pre_U1.ge =
          U1.topIso.inv ≫ g_U.appTop ≫ (P1.homOfLE hD_le_W).appTop :=
        (appLE_top_of_comp_ι (g := P1.homOfLE hD_le_W ≫ g_U)
          (Category.assoc _ _ _) hmap_pre_U1.ge).trans (by rw [Scheme.Hom.comp_appTop])
      have hres : hmap.app U1 =
          hmap.appLE U1 ⊤ hmap_pre_U1.ge ≫
            D.toScheme.presheaf.map (eqToHom hmap_pre_U1).op :=
        (Scheme.Hom.appLE_eq_app hmap).symm.trans
          (Scheme.Hom.appLE_map' hmap le_rfl hmap_pre_U1).symm
      rw [hres, happ_le, CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.comp_apply,
        hgU_appTop_u]
      have _ : IsLocalization.Away (uCoord * sU) Γ(P1, D) :=
        hU1aff.isLocalization_basicOpen (uCoord * sU)
      have huD_unit : IsUnit (P1.presheaf.map (homOfLE hD_le_U1).op uCoord) :=
        IsLocalization.Away.isUnit_of_dvd (S := Γ(P1, D)) (uCoord * sU) (dvd_mul_right _ _)
      have hinv_unit : IsUnit (P1.presheaf.map (homOfLE hD_le_W).op inv_sU) :=
        (hsU_unit.unit⁻¹.isUnit).map (P1.presheaf.map (homOfLE hD_le_W).op).hom
      have hhom : W_U.topIso.inv ≫ (P1.homOfLE hD_le_W).appTop =
          P1.presheaf.map (homOfLE hD_le_W).op ≫ D.topIso.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, opens_homOfLE_appTop_comp_topIso_hom]
      have hval := congrArg (fun f => f (uW * inv_sU)) hhom
      simp only [CommRingCat.comp_apply] at hval
      rw [hval, map_mul, show P1.presheaf.map (homOfLE hD_le_W).op uW =
          P1.presheaf.map (homOfLE hD_le_U1).op uCoord by
        dsimp only [uW]; rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl]
      exact ((huD_unit.mul hinv_unit).map D.topIso.inv.hom).map
        (D.toScheme.presheaf.map (eqToHom hmap_pre_U1).op).hom
    rw [D.toScheme.basicOpen_of_isUnit hunit_D, hmap_pre_U1]; trivial
  have hD_eq : hmap = P1.homOfLE hD_le_W ≫ W_U.ι ≫ ψ.hom := by
    have hD_le_ψU0 : D ≤ ψ.hom ⁻¹ᵁ U0 := fun z hz => by
      have hz0 : z ∈ U0 := hD_le_U0 hz
      have h1 := congrArg (fun f : U0.toScheme ⟶ P1 => f.base ⟨z, hz0⟩) hψ_A1'
      change ψ.hom.base z = _ at h1
      change ψ.hom.base z ∈ U0
      rw [h1]
      exact ((eA1.hom ≫ Spec.map (CommRingCat.ofHom ψ_A1.toRingHom) ≫ eA1.inv).base ⟨z, hz0⟩).2
    let hmapU0 : D.toScheme ⟶ U0.toScheme :=
      IsOpenImmersion.lift U0.ι hmap (by
        rintro _ ⟨z, rfl⟩
        exact ⟨⟨hmap.base z, (@hgD_le_U01 z trivial).1⟩, rfl⟩)
    have hhmapU0 : hmapU0 ≫ U0.ι = hmap := IsOpenImmersion.lift_fac _ _ _
    let f1 : D.toScheme ⟶ Spec (.of k[X]) := hmapU0 ≫ eA1.hom
    let f2 : D.toScheme ⟶ Spec (.of k[X]) := ψ.hom.resLE U0 D hD_le_ψU0 ≫ eA1.hom
    suffices hf : f1 = f2 by
      have h1 : f1 ≫ eA1.inv ≫ U0.ι = hmap := by
        dsimp only [f1]
        rw [Category.assoc, Iso.hom_inv_id_assoc, hhmapU0]
      have h2 : f2 ≫ eA1.inv ≫ U0.ι = P1.homOfLE hD_le_W ≫ W_U.ι ≫ ψ.hom := by
        dsimp only [f2]
        rw [Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι_assoc]
      rw [← h1, ← h2, hf]
    have _ : IsAffine D.toScheme := hD_aff
    apply ext_of_isAffine
    apply (cancel_epi (Scheme.ΓSpecIso (.of k[X])).inv).mp
    apply (cancel_mono D.topIso.hom).mp
    have hf1_over : f1 ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X])) =
        D.ι ≫ (projectiveLine k).str := by
      dsimp only [f1]
      rw [Category.assoc, heA1_over, ← Category.assoc, hhmapU0]
      dsimp only [hmap]
      rw [Category.assoc, hg_over, Scheme.homOfLE_ι_assoc]
    have hf2_over : f2 ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X])) =
        D.ι ≫ (projectiveLine k).str := by
      dsimp only [f2]
      rw [Category.assoc, heA1_over, Scheme.Hom.resLE_comp_ι_assoc, hψ_over]
    let _ : Algebra k Γ(P1, D) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (projectiveLine k).str.appTop ≫
        P1.presheaf.map (homOfLE le_top).op).hom.toAlgebra
    let α1 : k[X] →ₐ[k] Γ(P1, D) :=
      { toRingHom := ((Scheme.ΓSpecIso (.of k[X])).inv ≫ f1.appTop ≫ D.topIso.hom).hom
        commutes' := fun a => by
          have h := congrArg (fun g : D.toScheme ⟶ Spec (.of k) =>
            D.topIso.hom (g.appTop ((Scheme.ΓSpecIso (.of k)).inv a))) hf1_over
          have hL : D.topIso.hom ((f1 ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X]))).appTop
              ((Scheme.ΓSpecIso (.of k)).inv a)) =
              ((Scheme.ΓSpecIso (.of k[X])).inv ≫ f1.appTop ≫ D.topIso.hom) (Polynomial.C a) := by
            rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, specMap_appTop_ΓSpecIso_inv]; rfl
          have hR : D.topIso.hom ((D.ι ≫ (projectiveLine k).str).appTop ((Scheme.ΓSpecIso (.of k)).inv a)) =
              algebraMap k Γ(P1, D) a := by
            rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
            change (D.ι.appTop ≫ D.topIso.hom) ((projectiveLine k).str.appTop _) = _
            rw [opens_ι_appTop_comp_topIso_hom]; rfl
          exact hL.symm.trans (h.trans hR) }
    let α2 : k[X] →ₐ[k] Γ(P1, D) :=
      { toRingHom := ((Scheme.ΓSpecIso (.of k[X])).inv ≫ f2.appTop ≫ D.topIso.hom).hom
        commutes' := fun a => by
          have h := congrArg (fun g : D.toScheme ⟶ Spec (.of k) =>
            D.topIso.hom (g.appTop ((Scheme.ΓSpecIso (.of k)).inv a))) hf2_over
          have hL : D.topIso.hom ((f2 ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X]))).appTop
              ((Scheme.ΓSpecIso (.of k)).inv a)) =
              ((Scheme.ΓSpecIso (.of k[X])).inv ≫ f2.appTop ≫ D.topIso.hom) (Polynomial.C a) := by
            rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, specMap_appTop_ΓSpecIso_inv]; rfl
          have hR : D.topIso.hom ((D.ι ≫ (projectiveLine k).str).appTop ((Scheme.ΓSpecIso (.of k)).inv a)) =
              algebraMap k Γ(P1, D) a := by
            rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
            change (D.ι.appTop ≫ D.topIso.hom) ((projectiveLine k).str.appTop _) = _
            rw [opens_ι_appTop_comp_topIso_hom]; rfl
          exact hL.symm.trans (h.trans hR) }
    suffices hα : α1 Polynomial.X = α2 Polynomial.X by
      have heq : α1 = α2 := Polynomial.algHom_ext hα
      apply CommRingCat.hom_ext; apply RingHom.ext; intro q; exact AlgHom.congr_fun heq q
    let xD : Γ(P1, D) := P1.presheaf.map (homOfLE hD_le_U0).op xCoord
    let uD : Γ(P1, D) := P1.presheaf.map (homOfLE hD_le_U1).op uCoord
    let inv_sU_D : Γ(P1, D) := P1.presheaf.map (homOfLE hD_le_W).op inv_sU
    have hxCoord : xCoord =
        U0.topIso.hom (eA1.hom.appTop ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X)) := rfl
    have hα2X : α2 Polynomial.X = xD + algebraMap k Γ(P1, D) b := by
      have hf2_eq : f2 = P1.homOfLE hD_le_U0 ≫ eA1.hom ≫
          Spec.map (CommRingCat.ofHom ψ_A1.toRingHom) := by
        apply (cancel_mono eA1.inv).mp
        apply (cancel_mono U0.ι).mp
        dsimp only [f2]
        rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι,
          Category.assoc, Category.assoc, Category.assoc, ← hψ_A1', Scheme.homOfLE_ι_assoc]
      change D.topIso.hom (f2.appTop ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X)) = _
      rw [hf2_eq, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        CommRingCat.comp_apply, specMap_appTop_ΓSpecIso_inv]
      change D.topIso.hom ((P1.homOfLE hD_le_U0).appTop (eA1.hom.appTop
        ((Scheme.ΓSpecIso (.of k[X])).inv (ψ_A1 Polynomial.X)))) = _
      rw [hψ_X, map_add, map_add, map_add, map_add]
      have hX_term : D.topIso.hom ((P1.homOfLE hD_le_U0).appTop
          (eA1.hom.appTop ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X))) = xD := by
        have hval := congrArg (fun f => f (eA1.hom.appTop
          ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X))) (opens_homOfLE_appTop_comp_topIso_hom hD_le_U0)
        simp only [CommRingCat.comp_apply] at hval
        exact hval.trans (congrArg (P1.presheaf.map (homOfLE hD_le_U0).op) hxCoord.symm)
      have hC_term : D.topIso.hom ((P1.homOfLE hD_le_U0).appTop
          (eA1.hom.appTop ((Scheme.ΓSpecIso (.of k[X])).inv (Polynomial.C b)))) =
          algebraMap k Γ(P1, D) b := by
        have h1 := congrArg (fun g : U0.toScheme ⟶ Spec (.of k) =>
          D.topIso.hom ((P1.homOfLE hD_le_U0).appTop (g.appTop ((Scheme.ΓSpecIso (.of k)).inv b))))
          heA1_over
        have hL : D.topIso.hom ((P1.homOfLE hD_le_U0).appTop
            ((eA1.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X]))).appTop
              ((Scheme.ΓSpecIso (.of k)).inv b))) =
            D.topIso.hom ((P1.homOfLE hD_le_U0).appTop
              (eA1.hom.appTop ((Scheme.ΓSpecIso (.of k[X])).inv (Polynomial.C b)))) := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, specMap_appTop_ΓSpecIso_inv]; rfl
        have hR : D.topIso.hom ((P1.homOfLE hD_le_U0).appTop
            ((U0.ι ≫ (projectiveLine k).str).appTop ((Scheme.ΓSpecIso (.of k)).inv b))) =
            algebraMap k Γ(P1, D) b := by
          change D.topIso.hom (((P1.homOfLE hD_le_U0) ≫ U0.ι ≫ (projectiveLine k).str).appTop _) = _
          rw [Scheme.homOfLE_ι_assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
          change (D.ι.appTop ≫ D.topIso.hom) ((projectiveLine k).str.appTop _) = _
          rw [opens_ι_appTop_comp_topIso_hom]; rfl
        exact hL.symm.trans (h1.trans hR)
      rw [hX_term, hC_term]
    have hprod1 : α1 Polynomial.X * (uD * inv_sU_D) = 1 := by
      have hmap_app : hmap.appLE (U0 ⊓ U1) ⊤ hgD_le_U01
          (P1.presheaf.map (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op xCoord *
           P1.presheaf.map (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op uCoord) = 1 := by
        rw [hcoord_mul, map_one]
      rw [map_mul] at hmap_app
      have hleft : D.topIso.hom (hmap.appLE (U0 ⊓ U1) ⊤ hgD_le_U01
          (P1.presheaf.map (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op xCoord)) = α1 Polynomial.X := by
        have hstep : hmap.appLE (U0 ⊓ U1) ⊤ hgD_le_U01
            (P1.presheaf.map (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op xCoord) =
            hmap.appLE U0 ⊤ (fun z hz => (@hgD_le_U01 z hz).1) xCoord := by
          change (P1.presheaf.map (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op ≫
            hmap.appLE (U0 ⊓ U1) ⊤ hgD_le_U01) xCoord = _
          rw [Scheme.Hom.map_appLE]
        rw [hstep]
        have h2 : hmap.appLE U0 ⊤ (fun z hz => (@hgD_le_U01 z hz).1) =
            U0.topIso.inv ≫ hmapU0.appTop :=
          appLE_top_of_comp_ι hhmapU0 _
        rw [h2, CommRingCat.comp_apply, hxCoord]
        change D.topIso.hom (hmapU0.appTop (U0.topIso.inv (U0.topIso.hom
            (eA1.hom.appTop ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X))))) =
          D.topIso.hom ((hmapU0 ≫ eA1.hom).appTop ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X))
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
        congr 1; congr 1
        change (U0.topIso.hom ≫ U0.topIso.inv) _ = _
        rw [Iso.hom_inv_id]; rfl
      have hright : D.topIso.hom (hmap.appLE (U0 ⊓ U1) ⊤ hgD_le_U01
          (P1.presheaf.map (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op uCoord)) = uD * inv_sU_D := by
        have hstep : hmap.appLE (U0 ⊓ U1) ⊤ hgD_le_U01
            (P1.presheaf.map (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op uCoord) =
            hmap.appLE U1 ⊤ (fun z hz => (@hgD_le_U01 z hz).2) uCoord := by
          change (P1.presheaf.map (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op ≫
            hmap.appLE (U0 ⊓ U1) ⊤ hgD_le_U01) uCoord = _
          rw [Scheme.Hom.map_appLE]
        rw [hstep]
        have h2 : hmap.appLE U1 ⊤ (fun z hz => (@hgD_le_U01 z hz).2) =
            U1.topIso.inv ≫ g_U.appTop ≫ (P1.homOfLE hD_le_W).appTop :=
          (appLE_top_of_comp_ι (g := P1.homOfLE hD_le_W ≫ g_U)
            (Category.assoc _ _ _) _).trans (by rw [Scheme.Hom.comp_appTop])
        rw [h2, CommRingCat.comp_apply, CommRingCat.comp_apply, hgU_appTop_u]
        have hval := congrArg (fun f => f (W_U.topIso.inv (uW * inv_sU)))
          (opens_homOfLE_appTop_comp_topIso_hom hD_le_W)
        simp only [CommRingCat.comp_apply] at hval
        rw [hval, show W_U.topIso.hom (W_U.topIso.inv (uW * inv_sU)) = uW * inv_sU by
          change (W_U.topIso.inv ≫ W_U.topIso.hom) _ = _; rw [Iso.inv_hom_id]; rfl, map_mul]
        congr 1; dsimp only [uW, uD]
        change (P1.presheaf.map (homOfLE hWle).op ≫ P1.presheaf.map (homOfLE hD_le_W).op) _ = _
        rw [← Functor.map_comp]
        exact congrArg (fun m => P1.presheaf.map m _) (Subsingleton.elim _ _)
      have hres := congrArg D.topIso.hom hmap_app
      rw [map_mul, map_one, hleft, hright] at hres
      exact hres
    have hprod2 : (xD + algebraMap k Γ(P1, D) b) * (uD * inv_sU_D) = 1 := by
      have hxu : xD * uD = 1 := by
        have h := congrArg (P1.presheaf.map (homOfLE hD_le_U01).op) hcoord_mul
        rw [map_mul, map_one] at h
        refine (congrArg₂ (· * ·) ?_ ?_).symm.trans h
        · change (P1.presheaf.map _ ≫ P1.presheaf.map _) _ = _
          rw [← Functor.map_comp]
          exact congrArg (fun m => P1.presheaf.map m _) (Subsingleton.elim _ _)
        · change (P1.presheaf.map _ ≫ P1.presheaf.map _) _ = _
          rw [← Functor.map_comp]
          exact congrArg (fun m => P1.presheaf.map m _) (Subsingleton.elim _ _)
      have hsU_D : P1.presheaf.map (homOfLE hD_le_W).op (P1.presheaf.map (homOfLE hWle).op sU) =
          1 + algebraMap k Γ(P1, D) b * uD := by
        dsimp only [sU, uD]
        rw [map_add, map_one, map_mul, map_add, map_one, map_mul]
        refine congrArg (1 + ·) (congrArg₂ (· * ·) ?_ ?_)
        · change (P1.presheaf.map (homOfLE le_top).op ≫ P1.presheaf.map (homOfLE hWle).op ≫
              P1.presheaf.map (homOfLE hD_le_W).op)
              ((projectiveLine k).str.appTop ((Scheme.ΓSpecIso (.of k)).inv b)) =
            P1.presheaf.map (homOfLE le_top).op
              ((projectiveLine k).str.appTop ((Scheme.ΓSpecIso (.of k)).inv b))
          rw [← Functor.map_comp, ← Functor.map_comp]
          exact congrArg (fun m => P1.presheaf.map m _) (Subsingleton.elim _ _)
        · change (P1.presheaf.map (homOfLE hWle).op ≫ P1.presheaf.map (homOfLE hD_le_W).op)
              uCoord =
            P1.presheaf.map (homOfLE hD_le_U1).op uCoord
          rw [← Functor.map_comp]
          exact congrArg (fun m => P1.presheaf.map m _) (Subsingleton.elim _ _)
      have hinv_D : (1 + algebraMap k Γ(P1, D) b * uD) * inv_sU_D = 1 := by
        rw [← hsU_D, ← map_mul, hmul_inv, map_one]
      calc (xD + algebraMap k Γ(P1, D) b) * (uD * inv_sU_D)
          = (xD * uD + algebraMap k Γ(P1, D) b * uD) * inv_sU_D := by ring
        _ = (1 + algebraMap k Γ(P1, D) b * uD) * inv_sU_D := by rw [hxu]
        _ = 1 := hinv_D
    rw [hα2X]
    calc α1 Polynomial.X
        = α1 Polynomial.X * ((xD + algebraMap k Γ(P1, D) b) * (uD * inv_sU_D)) := by
            rw [hprod2, mul_one]
      _ = (α1 Polynomial.X * (uD * inv_sU_D)) * (xD + algebraMap k Γ(P1, D) b) := by ring
      _ = xD + algebraMap k Γ(P1, D) b := by rw [hprod1, one_mul]
  have hdom_DW : IsDominant (P1.homOfLE hD_le_W) :=
    AlgebraicGeometry.Opens.isDominant_homOfLE (D.isOpen.dense hD_ne) hD_le_W
  have hg_eq : g_U ≫ U1.ι = W_U.ι ≫ ψ.hom :=
    @ext_of_isDominant_of_isSeparated _ _ _ _ inferInstance _ _ (projectiveLine k).str inferInstance
      (by rw [hg_over, Category.assoc, hψ_over]) (P1.homOfLE hD_le_W) hdom_DW hD_eq
  have hW : W_U ≤ ψ.hom ⁻¹ᵁ U1 := fun z hz => by
    have h1 := congrArg (fun f : W_U.toScheme ⟶ P1 => f.base ⟨z, hz⟩) hg_eq
    change (g_U ≫ U1.ι).base ⟨z, hz⟩ = ψ.hom.base z at h1
    change ψ.hom.base z ∈ U1
    rw [← h1]
    exact (g_U.base ⟨z, hz⟩).2
  refine ⟨hW, ?_⟩
  change ψ.hom.appLE U1 W_U hW uCoord * P1.presheaf.map (homOfLE hWle).op sU = uW
  have hres : ψ.hom.resLE U1 W_U hW = g_U := by
    apply (cancel_mono U1.ι).mp
    rw [Scheme.Hom.resLE_comp_ι, hg_eq]
  have happ_u : ψ.hom.appLE U1 W_U hW uCoord = uW * inv_sU := by
    have h1 : ψ.hom.appLE U1 W_U hW = U1.topIso.inv ≫ (ψ.hom.resLE U1 W_U hW).appTop ≫ W_U.topIso.hom := by
      rw [opens_topIso_hom_appTop_eq hW (ψ.hom.resLE U1 W_U hW) (Scheme.Hom.resLE_comp_ι ψ.hom hW),
        Iso.inv_hom_id_assoc]
    rw [h1, hres, CommRingCat.comp_apply, CommRingCat.comp_apply, hgU_appTop_u]
    change (W_U.topIso.inv ≫ W_U.topIso.hom) (uW * inv_sU) = _
    rw [Iso.inv_hom_id]; rfl
  rw [happ_u, mul_assoc, mul_comm inv_sU, hmul_inv, mul_one]

end SimplyBranched.Conductors.DDMM
