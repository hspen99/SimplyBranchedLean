/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HilbertDifferent
public import SimplyBranched.Conductors.DDMM.LocalMonogenicity
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.DedekindDomain.Different

/-!
# Conductor–Discriminant Formula for Permutation Representations (`w_K_poly = Sw(permRep)`)

This file proves the local conductor–discriminant identity equating Spencer's polynomial wild
weight `w_K_poly p K f` with the Swan conductor `swanConductorFinite p K L (permRep ℚ_[ℓ])` of
the permutation representation of `Gal(L/K)` on the root set `polyRootSetIn L f`:
1. `permRep_orbit_codim_formula`: Dimension of `N`-invariants of `permRep`, orbit decomposition
   over `G`-orbits, and Burnside's formula for normal `N ⊴ G`.
2. `ramification_tower_bridge`: Compatibility of lower ramification subgroups, different
   exponents, ramification indices, and degree `e · f = [M : K]` across `K ≤ M ≤ L`.
3. `w_K_poly_eq_swanConductor_permRep`: Orbit-by-orbit identification combining
   `localValRing_monogenic`, `hilbert_different_formula`,
   `card_lowerRamificationGroup_zero_eq_ramificationIdx`, `permRep_orbit_codim_formula`, and
   `ramification_tower_bridge`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open SimplyBranched SimplyBranched.WildConductor
open scoped Polynomial IntermediateField

universe u

/-! ## Section 1: Permutation Representation Invariants and Burnside Formula -/

/-- For a finite group `G` acting on a finite set `α`, a subgroup `N ≤ G`, and a field `k`:
1. `dim_k (k[α]^N) = |α / N|`;
2. `α / N` is in bijection with the disjoint union of `(G · x₀) / N` over `G`-orbits;
3. If `N ⊴ G`, then `|N| · |(G · x₀) / N| = |G · x₀| · |N ∩ Stab_G(x₀)|`. -/
theorem permRep_orbit_codim_formula {G α : Type*} [Group G] [Fintype G] [Fintype α]
    [MulAction G α] (N : Subgroup G) (k : Type*) [Field k] :
    Module.finrank k (fixedBySubgroup (permRep (G := G) (α := α) k) N) =
      Nat.card (Quotient (MulAction.orbitRel N α)) ∧
    Nonempty ((Σ q : Quotient (MulAction.orbitRel G α),
      Quotient (MulAction.orbitRel N (MulAction.orbit G (Quotient.out q)))) ≃
      Quotient (MulAction.orbitRel N α)) ∧
    (N.Normal → ∀ x₀ : α,
      Nat.card N * Nat.card (Quotient (MulAction.orbitRel N (MulAction.orbit G x₀))) =
        Nat.card (MulAction.orbit G x₀) *
          Nat.card (N ⊓ MulAction.stabilizer G x₀ : Subgroup G)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · let eFix : (Quotient (MulAction.orbitRel N α) → k) ≃ₗ[k]
        fixedBySubgroup (permRep (G := G) (α := α) k) N :=
      { toFun := fun φ =>
          ⟨fun a => φ (⟦a⟧ : Quotient (MulAction.orbitRel N α)), fun g hg => by
            funext a
            change φ (⟦g⁻¹ • a⟧ : Quotient (MulAction.orbitRel N α)) =
              φ (⟦a⟧ : Quotient (MulAction.orbitRel N α))
            congr 1
            exact Quotient.sound ⟨⟨g⁻¹, N.inv_mem hg⟩, rfl⟩⟩
        invFun := fun f =>
          Quotient.lift f.1 fun a b hab => by
            obtain ⟨n, hn⟩ := hab
            have hinv : (n : G)⁻¹ ∈ N := N.inv_mem n.2
            have hfix := congrFun (f.2 (n : G)⁻¹ hinv) b
            change f.1 (((n : G)⁻¹)⁻¹ • b) = f.1 b at hfix
            rw [inv_inv] at hfix
            have hnb : (n : G) • b = a := hn
            rw [← hnb]
            exact hfix
        left_inv := fun φ => by
          funext q
          induction q using Quotient.inductionOn with
          | h a => rfl
        right_inv := fun f => by
          apply Subtype.ext
          funext a
          rfl
        map_add' := fun _ _ => Subtype.ext (funext fun _ => rfl)
        map_smul' := fun _ _ => Subtype.ext (funext fun _ => rfl) }
    let _ : Fintype (Quotient (MulAction.orbitRel N α)) := Fintype.ofFinite _
    rw [← eFix.finrank_eq, Module.finrank_fintype_fun_eq_card k, ← Nat.card_eq_fintype_card]
  · have hmem_out : ∀ a : α,
        a ∈ MulAction.orbit G (Quotient.out (⟦a⟧ : Quotient (MulAction.orbitRel G α))) := by
      intro a
      exact Quotient.exact (Quotient.out_eq (⟦a⟧ : Quotient (MulAction.orbitRel G α))).symm
    have hsigma : ∀ {q₁ q₂ : Quotient (MulAction.orbitRel G α)}
        (_hq : q₁ = q₂)
        (y₁ : MulAction.orbit G (Quotient.out q₁))
        (y₂ : MulAction.orbit G (Quotient.out q₂)),
        (∃ n : N, (n : G) • y₂.1 = y₁.1) →
        (⟨q₁, (⟦y₁⟧ : Quotient (MulAction.orbitRel N (MulAction.orbit G (Quotient.out q₁))))⟩ :
          Σ q : Quotient (MulAction.orbitRel G α),
            Quotient (MulAction.orbitRel N (MulAction.orbit G (Quotient.out q)))) =
        ⟨q₂, (⟦y₂⟧ : Quotient (MulAction.orbitRel N (MulAction.orbit G (Quotient.out q₂))))⟩ := by
      rintro q₁ _ rfl y₁ y₂ ⟨n, hn⟩
      exact congrArg (Sigma.mk q₁) (Quotient.sound ⟨n, Subtype.ext hn⟩)
    refine ⟨{
      toFun := fun ⟨_, u⟩ =>
        Quotient.liftOn u (fun y => (⟦y.1⟧ : Quotient (MulAction.orbitRel N α))) fun y₁ y₂ h => by
          obtain ⟨n, hn⟩ := h
          exact Quotient.sound ⟨n, congrArg Subtype.val hn⟩
      invFun := fun u =>
        Quotient.liftOn u
          (fun a =>
            ⟨(⟦a⟧ : Quotient (MulAction.orbitRel G α)),
              (⟦⟨a, hmem_out a⟩⟧ :
                Quotient (MulAction.orbitRel N
                  (MulAction.orbit G
                    (Quotient.out (⟦a⟧ : Quotient (MulAction.orbitRel G α))))))⟩)
          fun a b hab => by
            obtain ⟨n, hn⟩ := hab
            have hq : (⟦a⟧ : Quotient (MulAction.orbitRel G α)) = ⟦b⟧ :=
              Quotient.sound ⟨(n : G), hn⟩
            exact hsigma hq ⟨a, hmem_out a⟩ ⟨b, hmem_out b⟩ ⟨n, hn⟩
      left_inv := fun ⟨q, u⟩ => by
        induction u using Quotient.inductionOn with
        | h y =>
          have hq : (⟦y.1⟧ : Quotient (MulAction.orbitRel G α)) = q :=
            calc (⟦y.1⟧ : Quotient (MulAction.orbitRel G α))
                = ⟦Quotient.out q⟧ := Quotient.sound y.2
              _ = q := Quotient.out_eq q
          exact hsigma hq ⟨y.1, hmem_out y.1⟩ y ⟨1, one_smul G y.1⟩
      right_inv := fun u => by
        induction u using Quotient.inductionOn with
        | h a => rfl }⟩
  · intro hN x₀
    let O := MulAction.orbit G x₀
    let eStab : ∀ y : O, MulAction.stabilizer N y ≃ (N ⊓ MulAction.stabilizer G x₀ : Subgroup G) :=
      fun y =>
        let g : G := Classical.choose (MulAction.mem_orbit_iff.mp y.2)
        have hg : g • x₀ = y.1 := Classical.choose_spec (MulAction.mem_orbit_iff.mp y.2)
        { toFun := fun ⟨n, hn⟩ =>
            ⟨g⁻¹ * (n : G) * g,
              ⟨hN.conj_mem' (n : G) n.2 g, by
                change g⁻¹ * (n : G) * g ∈ MulAction.stabilizer G x₀
                rw [MulAction.mem_stabilizer_iff]
                have hny : (n : G) • y.1 = y.1 := congrArg Subtype.val hn
                rw [mul_smul, mul_smul, hg, hny, ← hg, inv_smul_smul]⟩⟩
          invFun := fun ⟨m, hmN, hmS⟩ =>
            ⟨⟨g * m * g⁻¹, hN.conj_mem m hmN g⟩, by
              rw [MulAction.mem_stabilizer_iff]
              apply Subtype.ext
              change (g * m * g⁻¹) • y.1 = y.1
              have hmx : m • x₀ = x₀ := hmS
              rw [mul_smul, mul_smul, ← hg, inv_smul_smul, hmx]⟩
          left_inv := fun ⟨n, _⟩ => by
            apply Subtype.ext
            apply Subtype.ext
            change g * (g⁻¹ * (n : G) * g) * g⁻¹ = (n : G)
            simp [mul_assoc]
          right_inv := fun ⟨m, _⟩ => by
            apply Subtype.ext
            change g⁻¹ * (g * m * g⁻¹) * g = m
            simp [mul_assoc] }
    let eSwap : (Σ n : N, MulAction.fixedBy O n) ≃ (Σ y : O, MulAction.stabilizer N y) :=
      { toFun := fun ⟨n, ⟨y, hy⟩⟩ => ⟨y, ⟨n, hy⟩⟩
        invFun := fun ⟨y, ⟨n, hn⟩⟩ => ⟨n, ⟨y, hn⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eAll : Quotient (MulAction.orbitRel N O) × N ≃
        O × (N ⊓ MulAction.stabilizer G x₀ : Subgroup G) :=
      (MulAction.sigmaFixedByEquivOrbitsProdGroup N O).symm.trans
        (eSwap.trans ((Equiv.sigmaCongrRight eStab).trans (Equiv.sigmaEquivProd O _)))
    have hcard := Nat.card_congr eAll
    rw [Nat.card_prod, Nat.card_prod,
      mul_comm (Nat.card (Quotient (MulAction.orbitRel N O)))] at hcard
    exact hcard

/-! ## Section 2: Ramification Tower Bridge -/

private lemma localValRing_map_maximalIdeal (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (A B : Type*) [NontriviallyNormedField A] [IsUltrametricDist A]
    [NormedAlgebra K A] [FiniteDimensional K A]
    [NontriviallyNormedField B] [IsUltrametricDist B]
    [NormedAlgebra K B] [FiniteDimensional K B]
    [NormedAlgebra A B] [FiniteDimensional A B] [IsScalarTower K A B] :
    Ideal.map (algebraMap (LocalValRing p K A) (LocalValRing p K B))
      (IsLocalRing.maximalIdeal (LocalValRing p K A)) =
      IsLocalRing.maximalIdeal (LocalValRing p K B) ^
        Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K B))
          (LocalValRing p K A) := by
  have _ : CharZero A :=
    charZero_of_injective_ringHom (f := (algebraMap K A).comp (algebraMap ℚ_[p] K))
      ((algebraMap K A).injective.comp (algebraMap ℚ_[p] K).injective)
  have _ : Algebra.IsSeparable A B := inferInstance
  exact ideal_map_maximalIdeal_eq_pow_ramificationIdx
    (LocalValRing p K A) A (LocalValRing p K B) B
    (hTowerABL := LocalValRing.instIsScalarTowerField p K A B)
    (hTowerAML := LocalValRing.instIsScalarTowerBaseField p K A B)
    (hFracAM := LocalValRing.instIsFractionRing p K A)
    (hFracBL := LocalValRing.instIsFractionRing p K B)

private lemma ramification_tower_subgroup (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (M : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K M] (hML : M ≤ L) :
    let L' := TowerTop M L hML
    let H := (IntermediateField.inclusion hML).fieldRange.fixingSubgroup
    ∀ i : ℕ,
      Nat.card (lowerRamificationGroup K L i ⊓ H : Subgroup (L ≃ₐ[K] L)) =
        Nat.card (lowerRamificationGroup M L' i) ∧
      (lowerRamificationGroup K L i = ⊥ → lowerRamificationGroup M L' i = ⊥) := by
  intro L' H
  let eL : L ≃ₐ[K] L' := TowerTop.equiv M L hML
  let φ : H ≃ (L' ≃ₐ[M] L') :=
    { toFun := fun σ =>
        { toFun := fun x => eL (σ.1 (eL.symm x))
          invFun := fun x => eL (σ.1.symm (eL.symm x))
          left_inv := fun x => by simp
          right_inv := fun x => by simp
          map_mul' := fun x y => by simp
          map_add' := fun x y => by simp
          commutes' := fun m => by
            have hfix : σ.1 (IntermediateField.inclusion hML m) =
                IntermediateField.inclusion hML m :=
              σ.2 ⟨IntermediateField.inclusion hML m, ⟨m, rfl⟩⟩
            change eL (σ.1 (IntermediateField.inclusion hML m)) =
              eL (IntermediateField.inclusion hML m)
            rw [hfix] }
      invFun := fun τ =>
        ⟨{ toFun := fun x => eL.symm (τ (eL x))
           invFun := fun x => eL.symm (τ.symm (eL x))
           left_inv := fun x => by simp
           right_inv := fun x => by simp
           map_mul' := fun x y => by simp
           map_add' := fun x y => by simp
           commutes' := fun c => by
             have hc : eL (algebraMap K L c) = algebraMap M L' (algebraMap K M c) := by
               rw [eL.commutes, IsScalarTower.algebraMap_apply K M L' c]
             rw [hc, τ.commutes, ← hc, eL.symm_apply_apply] },
         by
           rw [IntermediateField.mem_fixingSubgroup_iff]
           intro x hx
           rw [AlgHom.mem_fieldRange] at hx
           obtain ⟨m, rfl⟩ := hx
           change eL.symm (τ (algebraMap M L' m)) = IntermediateField.inclusion hML m
           rw [τ.commutes]
           rfl⟩
      left_inv := fun σ => Subtype.ext (AlgEquiv.ext fun x => by simp)
      right_inv := fun τ => AlgEquiv.ext fun x => by simp }
  have hgal_eq : ∀ (σ : H) (x : normRingOfIntegers L),
      (galRingEquiv (K := M) (L := L') (φ σ) x : normRingOfIntegers L) =
        galRingEquiv (K := K) (L := L) σ.1 x :=
    fun _ _ => Subtype.ext rfl
  have hmem_iff : ∀ (σ : H) (i : ℕ),
      σ.1 ∈ lowerRamificationGroup K L i ↔ φ σ ∈ lowerRamificationGroup M L' i := by
    intro σ i
    constructor
    · intro hσ x
      have h1 := hσ x
      rwa [← hgal_eq σ x] at h1
    · intro hτ x
      have h1 := hτ x
      rwa [hgal_eq σ x] at h1
  intro i
  refine ⟨?_, ?_⟩
  · let eRam : (lowerRamificationGroup K L i ⊓ H : Subgroup (L ≃ₐ[K] L)) ≃
        lowerRamificationGroup M L' i :=
      { toFun := fun ⟨σ, hσ⟩ => ⟨φ ⟨σ, hσ.2⟩, (hmem_iff ⟨σ, hσ.2⟩ i).mp hσ.1⟩
        invFun := fun ⟨τ, hτ⟩ =>
          ⟨(φ.symm τ).1,
            ⟨(hmem_iff (φ.symm τ) i).mpr (by rw [φ.apply_symm_apply]; exact hτ),
              (φ.symm τ).2⟩⟩
        left_inv := fun ⟨σ, hσ⟩ => by
          apply Subtype.ext
          exact congrArg (fun x : H => x.1) (φ.symm_apply_apply ⟨σ, hσ.2⟩)
        right_inv := fun ⟨τ, _⟩ => by
          apply Subtype.ext
          exact φ.apply_symm_apply τ }
    exact Nat.card_congr eRam
  · intro hbot
    rw [eq_bot_iff]
    intro τ hτ
    rw [Subgroup.mem_bot]
    have hmem : (φ.symm τ).1 ∈ lowerRamificationGroup K L i :=
      (hmem_iff (φ.symm τ) i).mpr (by rw [φ.apply_symm_apply]; exact hτ)
    rw [hbot, Subgroup.mem_bot] at hmem
    rw [← φ.apply_symm_apply τ]
    apply AlgEquiv.ext
    intro x
    change eL ((φ.symm τ).1 (eL.symm x)) = x
    rw [hmem]
    simp

private lemma ramification_tower_different (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (M : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K M] (hML : M ≤ L) :
    let L' := TowerTop M L hML
    differentExponent p K L =
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K L'))
        (LocalValRing p K M) * differentExponent p K M +
      idealValDVR (LocalValRing p K L')
        (differentIdeal (LocalValRing p K M) (LocalValRing p K L'))
        differentIdeal_ne_bot := by
  intro L'
  let 𝒪K := LocalValRing p K K
  let 𝒪M := LocalValRing p K M
  let 𝒪L' := LocalValRing p K L'
  have hmap_ML' := localValRing_map_maximalIdeal p (K := K) M L'
  have hdiff_tower : differentIdeal 𝒪K 𝒪L' =
      Ideal.map (algebraMap 𝒪M 𝒪L') (differentIdeal 𝒪K 𝒪M) * differentIdeal 𝒪M 𝒪L' := by
    rw [mul_comm]
    exact differentIdeal_eq_differentIdeal_mul_differentIdeal (A := 𝒪K) (B := 𝒪M) 𝒪L'
  let v := idealValDVR 𝒪L' (differentIdeal 𝒪M 𝒪L') differentIdeal_ne_bot
  have hdiff_ML' : differentIdeal 𝒪M 𝒪L' = IsLocalRing.maximalIdeal 𝒪L' ^ v :=
    (maximalIdeal_pow_idealValDVR (differentIdeal 𝒪M 𝒪L') differentIdeal_ne_bot).symm
  have hdiff_L'_eq : differentIdeal 𝒪K 𝒪L' =
      IsLocalRing.maximalIdeal 𝒪L' ^
        (Ideal.ramificationIdx (IsLocalRing.maximalIdeal 𝒪L') 𝒪M * differentExponent p K M + v) := by
    calc differentIdeal 𝒪K 𝒪L'
        = Ideal.map (algebraMap 𝒪M 𝒪L') (differentIdeal 𝒪K 𝒪M) * differentIdeal 𝒪M 𝒪L' :=
          hdiff_tower
      _ = Ideal.map (algebraMap 𝒪M 𝒪L') (IsLocalRing.maximalIdeal 𝒪M ^ differentExponent p K M) *
            IsLocalRing.maximalIdeal 𝒪L' ^ v := by
          rw [← maximalIdeal_pow_differentExponent p K M, hdiff_ML']
      _ = (IsLocalRing.maximalIdeal 𝒪L' ^
            Ideal.ramificationIdx (IsLocalRing.maximalIdeal 𝒪L') 𝒪M) ^ differentExponent p K M *
            IsLocalRing.maximalIdeal 𝒪L' ^ v := by
          rw [Ideal.map_pow, hmap_ML']
      _ = IsLocalRing.maximalIdeal 𝒪L' ^
            (Ideal.ramificationIdx (IsLocalRing.maximalIdeal 𝒪L') 𝒪M *
              differentExponent p K M + v) := by
          rw [← pow_mul, ← pow_add]
  have hpow : IsLocalRing.maximalIdeal 𝒪L' ^ differentExponent p K L =
      IsLocalRing.maximalIdeal 𝒪L' ^
        (Ideal.ramificationIdx (IsLocalRing.maximalIdeal 𝒪L') 𝒪M * differentExponent p K M + v) :=
    (maximalIdeal_pow_differentExponent p K L).trans hdiff_L'_eq
  exact maximalIdeal_pow_injective hpow

private lemma ramification_tower_ramIdx (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (M : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K M] (hML : M ≤ L) :
    let L' := TowerTop M L hML
    Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K L))
        (LocalValRing p K K) =
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K L'))
        (LocalValRing p K M) *
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K M))
        (LocalValRing p K K) := by
  intro L'
  let 𝒪K := LocalValRing p K K
  let 𝒪M := LocalValRing p K M
  let 𝒪L' := LocalValRing p K L'
  have hmap_KM := localValRing_map_maximalIdeal p (K := K) K M
  have hmap_ML' := localValRing_map_maximalIdeal p (K := K) M L'
  have hmap_KL' := localValRing_map_maximalIdeal p (K := K) K L'
  change Ideal.ramificationIdx (IsLocalRing.maximalIdeal 𝒪L') 𝒪K =
    Ideal.ramificationIdx (IsLocalRing.maximalIdeal 𝒪L') 𝒪M *
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal 𝒪M) 𝒪K
  have hpow_e : IsLocalRing.maximalIdeal 𝒪L' ^
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal 𝒪L') 𝒪K =
      IsLocalRing.maximalIdeal 𝒪L' ^
        (Ideal.ramificationIdx (IsLocalRing.maximalIdeal 𝒪L') 𝒪M *
          Ideal.ramificationIdx (IsLocalRing.maximalIdeal 𝒪M) 𝒪K) := by
    rw [← hmap_KL', IsScalarTower.algebraMap_eq 𝒪K 𝒪M 𝒪L', ← Ideal.map_map, hmap_KM,
      Ideal.map_pow, hmap_ML', ← pow_mul]
  exact maximalIdeal_pow_injective hpow_e

/-- Compatibility of lower ramification subgroups, different exponents, ramification indices,
and fundamental identity `e(M/K) · f(M/K) = [M : K]` across a tower `K ≤ M ≤ L`. -/
theorem ramification_tower_bridge (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    (M : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K M] (hML : M ≤ L) :
    let L' := TowerTop M L hML
    let H := (IntermediateField.inclusion hML).fieldRange.fixingSubgroup
    (∀ i : ℕ,
      Nat.card (lowerRamificationGroup K L i ⊓ H : Subgroup (L ≃ₐ[K] L)) =
        Nat.card (lowerRamificationGroup M L' i) ∧
      (lowerRamificationGroup K L i = ⊥ → lowerRamificationGroup M L' i = ⊥)) ∧
    differentExponent p K L =
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K L'))
        (LocalValRing p K M) * differentExponent p K M +
      idealValDVR (LocalValRing p K L')
        (differentIdeal (LocalValRing p K M) (LocalValRing p K L'))
        differentIdeal_ne_bot ∧
    (Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K L))
        (LocalValRing p K K) =
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K L'))
        (LocalValRing p K M) *
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K M))
        (LocalValRing p K K)) ∧
    (Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K M))
        (LocalValRing p K K) *
      Ideal.inertiaDeg (IsLocalRing.maximalIdeal (LocalValRing p K M))
        (LocalValRing p K K) = Module.finrank K M) :=
  ⟨ramification_tower_subgroup p L M hML,
    ramification_tower_different p L M hML,
    ramification_tower_ramIdx p L M hML,
    ramificationIdx_mul_inertiaDeg_eq_finrank (LocalValRing p K K) K (LocalValRing p K M) M
      (hTowerABL := LocalValRing.instIsScalarTowerField p K K M)
      (hTowerAML := LocalValRing.instIsScalarTowerBaseField p K K M)
      (hFracAM := LocalValRing.instIsFractionRing p K K)
      (hFracBL := LocalValRing.instIsFractionRing p K M)⟩

/-! ## Section 3: Conductor–Discriminant Formula for `w_K_poly` -/

private abbrev rootOrbField {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (L : IntermediateField K (NormedAlgCl K)) (f : Polynomial K)
    (q : Quotient (MulAction.orbitRel (L ≃ₐ[K] L) (polyRootSetIn L f))) :
    IntermediateField K (NormedAlgCl K) :=
  IntermediateField.adjoin K {((Quotient.out q).1 : NormedAlgCl K)}

private lemma rootOrbField_le {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (L : IntermediateField K (NormedAlgCl K)) (f : Polynomial K)
    (q : Quotient (MulAction.orbitRel (L ≃ₐ[K] L) (polyRootSetIn L f))) :
    rootOrbField L f q ≤ L := by
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  exact (Quotient.out q).1.2

private lemma stabilizer_polyRootSetIn_eq {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K]
    (L : IntermediateField K (NormedAlgCl K)) (f : Polynomial K)
    (r₀ : polyRootSetIn L f) :
    MulAction.stabilizer (L ≃ₐ[K] L) r₀ =
      (IntermediateField.inclusion
        (show IntermediateField.adjoin K {(r₀.1 : NormedAlgCl K)} ≤ L by
          rw [IntermediateField.adjoin_le_iff]
          intro x hx
          rw [Set.mem_singleton_iff.mp hx]
          exact r₀.1.2)).fieldRange.fixingSubgroup := by
  let M₀ := IntermediateField.adjoin K {(r₀.1 : NormedAlgCl K)}
  let hM : M₀ ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact r₀.1.2
  ext σ
  rw [MulAction.mem_stabilizer_iff, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hσ x hx
    rw [AlgHom.mem_fieldRange] at hx
    obtain ⟨y, rfl⟩ := hx
    let eqF : IntermediateField K L :=
      { carrier := { z : L | σ z = z }
        mul_mem' := fun {a b} ha hb => by change σ (a * b) = a * b; rw [map_mul, ha, hb]
        one_mem' := map_one σ
        add_mem' := fun {a b} ha hb => by change σ (a + b) = a + b; rw [map_add, ha, hb]
        zero_mem' := map_zero σ
        algebraMap_mem' := fun c => σ.commutes c
        inv_mem' := fun {a} ha => by change σ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
    have hsub : M₀ ≤ eqF.map L.val := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      refine ⟨r₀.1, ?_, rfl⟩
      exact congrArg Subtype.val hσ
    obtain ⟨z, hz, hz_eq⟩ := hsub y.2
    have hzy : z = IntermediateField.inclusion hM y := Subtype.ext hz_eq
    rwa [← hzy]
  · intro hfix
    apply Subtype.ext
    have hr0_mem : r₀.1 ∈ (IntermediateField.inclusion hM).fieldRange :=
      ⟨⟨(r₀.1 : NormedAlgCl K), IntermediateField.mem_adjoin_simple_self K _⟩,
        Subtype.ext rfl⟩
    exact hfix r₀.1 hr0_mem

private lemma card_orbit_polyRootSetIn_eq {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    (f : Polynomial K)
    (q : Quotient (MulAction.orbitRel (L ≃ₐ[K] L) (polyRootSetIn L f))) :
    Nat.card (MulAction.orbit (L ≃ₐ[K] L) (Quotient.out q)) =
      Module.finrank K (rootOrbField L f q) := by
  classical
  let G := (L ≃ₐ[K] L)
  let _ : Fintype G := Fintype.ofFinite G
  let r₀ := Quotient.out q
  let M := rootOrbField L f q
  let hM : M ≤ L := rootOrbField_le L f q
  let M_in_L := (IntermediateField.inclusion hM).fieldRange
  let _ : Fintype (MulAction.orbit G r₀) := Fintype.ofFinite _
  let _ : Fintype (MulAction.stabilizer G r₀) := Fintype.ofFinite _
  have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G r₀
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hmul
  have hstab_card : Nat.card (MulAction.stabilizer G r₀) = Module.finrank M_in_L L := by
    rw [stabilizer_polyRootSetIn_eq L f r₀]
    exact IsGalois.card_fixingSubgroup_eq_finrank M_in_L
  have hG_card : Nat.card G = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  have heqM : M ≃ₐ[K] M_in_L :=
    AlgEquiv.ofInjectiveField (IntermediateField.inclusion hM)
  have hfinM : Module.finrank K M = Module.finrank K M_in_L := heqM.toLinearEquiv.finrank_eq
  have htower := Module.finrank_mul_finrank K M_in_L L
  rw [← hfinM] at htower
  rw [hstab_card, hG_card, ← htower] at hmul
  exact mul_right_cancel₀ (Module.finrank_pos (R := M_in_L) (M := L)).ne' hmul

private def rootOrbitSigmaEquiv {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K]
    (L : IntermediateField K (NormedAlgCl K)) (f : Polynomial K) :
    (Σ q : Quotient (MulAction.orbitRel (L ≃ₐ[K] L) (polyRootSetIn L f)),
      MulAction.orbit (L ≃ₐ[K] L) (Quotient.out q)) ≃ polyRootSetIn L f where
  toFun := fun ⟨_, r⟩ => r.1
  invFun := fun r => ⟨⟦r⟧, ⟨r, by
    have hr : (⟦r⟧ : Quotient (MulAction.orbitRel (L ≃ₐ[K] L) (polyRootSetIn L f))) =
        ⟦Quotient.out (⟦r⟧ : Quotient (MulAction.orbitRel (L ≃ₐ[K] L) (polyRootSetIn L f)))⟧ :=
      (Quotient.out_eq _).symm
    exact Quotient.exact hr⟩⟩
  left_inv := fun ⟨q, ⟨r, hr⟩⟩ => by
    have hq : (⟦r⟧ : Quotient (MulAction.orbitRel (L ≃ₐ[K] L) (polyRootSetIn L f))) = q :=
      calc (⟦r⟧ : Quotient (MulAction.orbitRel (L ≃ₐ[K] L) (polyRootSetIn L f)))
          = ⟦Quotient.out q⟧ := Quotient.sound hr
        _ = q := Quotient.out_eq q
    subst hq
    rfl
  right_inv := fun _ => rfl

private lemma w_K_poly_eq_sum_orbits (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {f : Polynomial K} (hf_monic : f.Monic) (hf_sep : Polynomial.Separable f)
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    (hf_splits : (f.map (algebraMap K L)).Splits)
    [Fintype (Quotient (MulAction.orbitRel (L ≃ₐ[K] L) (polyRootSetIn L f)))] :
    (w_K_poly p K f : ℚ) =
      ∑ q : Quotient (MulAction.orbitRel (L ≃ₐ[K] L) (polyRootSetIn L f)),
        (localWildTerm p K (rootOrbField L f q) : ℚ) := by
  classical
  let R := polyRootSetIn L f
  let G := (L ≃ₐ[K] L)
  let eFib := rootOrbitSigmaEquiv L f
  rw [w_K_poly_eq_sum_aroots p K hf_monic.ne_zero]
  have hnodup : (f.aroots L).Nodup := by
    rw [Polynomial.aroots_def]
    exact Polynomial.nodup_roots hf_sep.map
  have hR_val : R.val = f.aroots L := by
    dsimp only [R, polyRootSetIn]
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  have haroots_eq :
      f.aroots (NormedAlgCl K) = (f.aroots L).map (algebraMap L (NormedAlgCl K)) := by
    rw [Polynomial.aroots_def, Polynomial.aroots_def]
    have hmap : f.map (algebraMap K (NormedAlgCl K)) =
        (f.map (algebraMap K L)).map (algebraMap L (NormedAlgCl K)) := by
      have hring : algebraMap K (NormedAlgCl K) =
          (algebraMap L (NormedAlgCl K)).comp (algebraMap K L) :=
        RingHom.ext fun x => (IsScalarTower.algebraMap_apply K L (NormedAlgCl K) x).symm
      rw [hring, Polynomial.map_map]
    rw [hmap]
    exact Polynomial.Splits.roots_map hf_splits (algebraMap L (NormedAlgCl K))
  rw [haroots_eq, ← hR_val, Multiset.map_map]
  have hsum_finset : (Multiset.map (Function.comp
      (fun β : NormedAlgCl K =>
        (localWildTerm p K (IntermediateField.adjoin K {β}) : ℚ) /
          (Module.finrank K (IntermediateField.adjoin K {β}) : ℚ))
      (algebraMap L (NormedAlgCl K))) R.val).sum =
      ∑ r : R, (localWildTerm p K (IntermediateField.adjoin K {(r.1 : NormedAlgCl K)}) : ℚ) /
        (Module.finrank K (IntermediateField.adjoin K {(r.1 : NormedAlgCl K)}) : ℚ) := by
    change (∑ r ∈ R, (localWildTerm p K (IntermediateField.adjoin K {(r : NormedAlgCl K)}) : ℚ) /
        (Module.finrank K (IntermediateField.adjoin K {(r : NormedAlgCl K)}) : ℚ)) = _
    exact (Finset.sum_coe_sort R (fun r : L =>
      (localWildTerm p K (IntermediateField.adjoin K {(r : NormedAlgCl K)}) : ℚ) /
        (Module.finrank K (IntermediateField.adjoin K {(r : NormedAlgCl K)}) : ℚ))).symm
  rw [hsum_finset]
  rw [Fintype.sum_equiv eFib.symm _ (fun x =>
    (localWildTerm p K (IntermediateField.adjoin K {((eFib x).1 : NormedAlgCl K)}) : ℚ) /
      (Module.finrank K (IntermediateField.adjoin K {((eFib x).1 : NormedAlgCl K)}) : ℚ))
    (fun r => by rw [eFib.apply_symm_apply r])]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hconst : ∀ r : MulAction.orbit G (Quotient.out q),
      (localWildTerm p K (IntermediateField.adjoin K {(r.1.1 : NormedAlgCl K)}) : ℚ) /
        (Module.finrank K (IntermediateField.adjoin K {(r.1.1 : NormedAlgCl K)}) : ℚ) =
      (localWildTerm p K (rootOrbField L f q) : ℚ) / (Module.finrank K (rootOrbField L f q) : ℚ) := by
    intro ⟨r, hr⟩
    obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp hr
    let g := minpoly K ((Quotient.out q).1 : NormedAlgCl K)
    have hg_irr : Irreducible g := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
    have hr0_root : Polynomial.aeval ((Quotient.out q).1 : NormedAlgCl K) g = 0 :=
      minpoly.aeval K _
    have hr_root : Polynomial.aeval (r.1 : NormedAlgCl K) g = 0 := by
      have hr_eq : r.1 = σ (Quotient.out q).1 := (congrArg Subtype.val hσ).symm
      have hmin_L : minpoly K (Quotient.out q).1 = g :=
        (minpoly.algHom_eq L.val Subtype.coe_injective (Quotient.out q).1).symm
      have hmin_r : minpoly K r.1 = minpoly K (Quotient.out q).1 := by
        rw [hr_eq]
        exact minpoly.algEquiv_eq σ (Quotient.out q).1
      have haev_L : Polynomial.aeval r.1 g = 0 := by
        rw [← hmin_L, ← hmin_r]
        exact minpoly.aeval K r.1
      have hcoe : Polynomial.aeval (r.1 : NormedAlgCl K) g =
          ((Polynomial.aeval r.1 g : L) : NormedAlgCl K) := by
        simp
      rw [hcoe, haev_L]
      simp
    let eAdjoin : IntermediateField.adjoin K {(r.1 : NormedAlgCl K)} ≃ₐ[K] rootOrbField L f q :=
      adjoinEquivOfRoot hg_irr hr_root hr0_root
    rw [localWildTerm_congr p K eAdjoin, eAdjoin.toLinearEquiv.finrank_eq]
  have hconst_fib : ∀ r : MulAction.orbit G (Quotient.out q),
      (localWildTerm p K (IntermediateField.adjoin K {((eFib ⟨q, r⟩).1 : NormedAlgCl K)}) : ℚ) /
        (Module.finrank K (IntermediateField.adjoin K {((eFib ⟨q, r⟩).1 : NormedAlgCl K)}) : ℚ) =
      (localWildTerm p K (rootOrbField L f q) : ℚ) / (Module.finrank K (rootOrbField L f q) : ℚ) :=
    fun r => hconst r
  rw [Finset.sum_congr rfl fun r _ => hconst_fib r, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, card_orbit_polyRootSetIn_eq L f q]
  have hpos : (Module.finrank K (rootOrbField L f q) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := rootOrbField L f q)).ne'
  exact mul_div_cancel₀ _ hpos

private lemma pure_burnside_term_eq (gi g0 orb fix_orb stab hi_sub m : ℚ)
    (h1 : gi * fix_orb = orb * stab) (h2 : stab = hi_sub) (h3 : orb = m) :
    (gi / g0) * (orb - fix_orb) = (m / g0) * (gi - hi_sub) := by
  subst h2; subst h3
  calc (gi / g0) * (orb - fix_orb) = (orb * gi - gi * fix_orb) / g0 := by ring
    _ = (orb * gi - orb * stab) / g0 := by rw [h1]
    _ = (orb / g0) * (gi - stab) := by ring

private lemma swanConductorFinite_permRep_term_eq (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (f : Polynomial K) (L : IntermediateField K (NormedAlgCl K))
    [FiniteDimensional K L] [IsGalois K L]
    [Fintype (Quotient (MulAction.orbitRel (L ≃ₐ[K] L) (polyRootSetIn L f)))]
    (i : ℕ) :
    ((Nat.card (lowerRamificationGroup K L i) : ℚ) /
      (Nat.card (lowerRamificationGroup K L 0) : ℚ)) *
      (Module.finrank ℚ_[ℓ]
        ((polyRootSetIn L f → ℚ_[ℓ]) ⧸
          fixedBySubgroup (permRep (G := L ≃ₐ[K] L) (α := polyRootSetIn L f) ℚ_[ℓ])
            (lowerRamificationGroup K L i)) : ℚ) =
    ∑ q : Quotient (MulAction.orbitRel (L ≃ₐ[K] L) (polyRootSetIn L f)),
      ((Module.finrank K (rootOrbField L f q) : ℚ) /
        (Nat.card (lowerRamificationGroup K L 0) : ℚ)) *
        ((Nat.card (lowerRamificationGroup K L i) : ℚ) -
          (Nat.card (lowerRamificationGroup (rootOrbField L f q)
            (TowerTop (rootOrbField L f q) L (rootOrbField_le L f q)) i) : ℚ)) := by
  classical
  let R := polyRootSetIn L f
  let G := (L ≃ₐ[K] L)
  let _ : Fintype G := Fintype.ofFinite G
  let eFib := rootOrbitSigmaEquiv L f
  have hquot := Submodule.finrank_quotient_add_finrank
    (fixedBySubgroup (permRep (G := G) (α := R) ℚ_[ℓ]) (lowerRamificationGroup K L i))
  have htot : Module.finrank ℚ_[ℓ] (R → ℚ_[ℓ]) = Fintype.card R :=
    Module.finrank_fintype_fun_eq_card ℚ_[ℓ]
  obtain ⟨hdim, ⟨hbij⟩, hburn⟩ :=
    permRep_orbit_codim_formula (G := G) (α := R) (lowerRamificationGroup K L i) ℚ_[ℓ]
  have hnorm : (lowerRamificationGroup K L i).Normal :=
    instNormalLowerRamificationGroup K L i
  have hcard_fix : Module.finrank ℚ_[ℓ]
      (fixedBySubgroup (permRep (G := G) (α := R) ℚ_[ℓ]) (lowerRamificationGroup K L i)) =
      ∑ q : Quotient (MulAction.orbitRel G R),
        Nat.card (Quotient (MulAction.orbitRel (lowerRamificationGroup K L i)
          (MulAction.orbit G (Quotient.out q)))) := by
    rw [hdim, ← Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Nat.card_eq_fintype_card]
  have hcard_R : Fintype.card R =
      ∑ q : Quotient (MulAction.orbitRel G R),
        Nat.card (MulAction.orbit G (Quotient.out q)) := by
    rw [← Fintype.card_congr eFib, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Nat.card_eq_fintype_card]
  have hdim_sub : (Module.finrank ℚ_[ℓ]
      ((R → ℚ_[ℓ]) ⧸ fixedBySubgroup (permRep (G := G) (α := R) ℚ_[ℓ])
        (lowerRamificationGroup K L i)) : ℚ) =
      (Fintype.card R : ℚ) -
        (Module.finrank ℚ_[ℓ]
          (fixedBySubgroup (permRep (G := G) (α := R) ℚ_[ℓ])
            (lowerRamificationGroup K L i)) : ℚ) := by
    have hq' : (Module.finrank ℚ_[ℓ]
        ((R → ℚ_[ℓ]) ⧸ fixedBySubgroup (permRep (G := G) (α := R) ℚ_[ℓ])
          (lowerRamificationGroup K L i)) : ℚ) +
        (Module.finrank ℚ_[ℓ]
          (fixedBySubgroup (permRep (G := G) (α := R) ℚ_[ℓ])
            (lowerRamificationGroup K L i)) : ℚ) = (Fintype.card R : ℚ) := by
      exact_mod_cast hquot.trans htot
    exact eq_sub_of_add_eq hq'
  rw [hdim_sub, hcard_R, hcard_fix]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hb_q : (Nat.card (lowerRamificationGroup K L i) : ℚ) *
      (Nat.card (Quotient (MulAction.orbitRel (lowerRamificationGroup K L i)
        (MulAction.orbit G (Quotient.out q)))) : ℚ) =
      (Nat.card (MulAction.orbit G (Quotient.out q)) : ℚ) *
        (Nat.card (lowerRamificationGroup K L i ⊓
          MulAction.stabilizer G (Quotient.out q) : Subgroup G) : ℚ) := by
    exact_mod_cast hburn hnorm (Quotient.out q)
  have hbridge_i := (ramification_tower_subgroup p L (rootOrbField L f q) (rootOrbField_le L f q) i).1
  rw [← stabilizer_polyRootSetIn_eq L f (Quotient.out q)] at hbridge_i
  have hbridge_q : (Nat.card (lowerRamificationGroup K L i ⊓
      MulAction.stabilizer G (Quotient.out q) : Subgroup G) : ℚ) =
      (Nat.card (lowerRamificationGroup (rootOrbField L f q)
        (TowerTop (rootOrbField L f q) L (rootOrbField_le L f q)) i) : ℚ) := by
    exact_mod_cast hbridge_i
  have horb_q : (Nat.card (MulAction.orbit G (Quotient.out q)) : ℚ) =
      (Module.finrank K (rootOrbField L f q) : ℚ) := by
    exact_mod_cast card_orbit_polyRootSetIn_eq L f q
  exact pure_burnside_term_eq _ _ _ _ _ _ _ hb_q hbridge_q horb_q

private lemma sum_Ico_zero_sub_one_cast {G : ℕ → Type*} [∀ i, Finite (G i)] [∀ i, Nonempty (G i)]
    {N : ℕ} (hN : 1 ≤ N) :
    ((∑ i ∈ Finset.Ico 0 N, (Nat.card (G i) - 1) : ℕ) : ℚ) =
      ((Nat.card (G 0) : ℚ) - 1) +
        ∑ i ∈ Finset.Ico 1 N, ((Nat.card (G i) : ℚ) - 1) := by
  push_cast
  rw [Finset.sum_eq_sum_Ico_succ_bot hN]
  congr 1
  · have hpos : 1 ≤ Nat.card (G 0) := Nat.card_pos
    rw [Nat.cast_sub hpos, Nat.cast_one]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hpos : 1 ≤ Nat.card (G i) := Nat.card_pos
    rw [Nat.cast_sub hpos, Nat.cast_one]

private lemma pure_orbit_swan_eq (dL dLp dM e0 e1 f0 g0 h0 degM s1 s2 sdiff : ℚ)
    (h1 : dL = (g0 - 1) + s1) (h2 : dLp = (h0 - 1) + s2)
    (h3 : dL = e1 * dM + dLp) (h4 : g0 = e1 * e0) (h5 : h0 = e1)
    (h6 : e0 * f0 = degM) (h7 : 0 < g0) (h8 : sdiff = s1 - s2) :
    f0 * dM - degM + f0 = (degM / g0) * sdiff := by
  have he10 : e1 ≠ 0 := by intro h0'; rw [h0', zero_mul] at h4; linarith
  have he00 : e0 ≠ 0 := by intro h0'; rw [h0', mul_zero] at h4; linarith
  have hs : sdiff = e1 * dM - g0 + h0 := by linarith
  rw [hs, h4, h5, ← h6]
  have hmul_ne : e1 * e0 ≠ 0 := mul_ne_zero he10 he00
  rw [div_mul_eq_mul_div, eq_div_iff hmul_ne]
  ring

private lemma orbit_localWildTerm_eq_ramification_sum (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    (M : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K M] (hM : M ≤ L)
    (N : ℕ) (hN_ge1 : 1 ≤ N) (hN_L : ∀ i ≥ N, lowerRamificationGroup K L i = ⊥) :
    (localWildTerm p K M : ℚ) =
      ((Module.finrank K M : ℚ) / (Nat.card (lowerRamificationGroup K L 0) : ℚ)) *
        ∑ i ∈ Finset.Ico 1 N,
          ((Nat.card (lowerRamificationGroup K L i) : ℚ) -
            (Nat.card (lowerRamificationGroup M (TowerTop M L hM) i) : ℚ)) := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let L' := TowerTop M L hM
  have _ : Normal K L' := Normal.of_algEquiv (TowerTop.equiv M L hM)
  have _ : IsGalois K L' := ⟨⟩
  have _ : IsGalois M L' := IsGalois.tower_top_of_isGalois K M L'
  obtain ⟨αL, hαL⟩ := localValRing_monogenic p (K := K) K L
  obtain ⟨αL', hαL'⟩ := localValRing_monogenic p (K := K) M L'
  obtain ⟨hsub_bridge, hd_bridge, he_bridge, hdeg_M⟩ := ramification_tower_bridge p L M hM
  have hN_L' : ∀ i ≥ N, lowerRamificationGroup M L' i = ⊥ :=
    fun i hi => (hsub_bridge i).2 (hN_L i hi)
  have hdiff_L := hilbert_different_formula p (K := K) K L αL hαL N hN_L
  have hdiff_L' := hilbert_different_formula p (K := K) M L' αL' hαL' N hN_L'
  have hd_L : (differentExponent p K L : ℚ) =
      ((Nat.card (lowerRamificationGroup K L 0) : ℚ) - 1) +
        ∑ i ∈ Finset.Ico 1 N, ((Nat.card (lowerRamificationGroup K L i) : ℚ) - 1) := by
    change (idealValDVR (LocalValRing p K L)
      (differentIdeal (LocalValRing p K K) (LocalValRing p K L)) differentIdeal_ne_bot : ℚ) = _
    rw [hdiff_L]
    exact sum_Ico_zero_sub_one_cast (G := fun i => ↥(lowerRamificationGroup K L i)) hN_ge1
  have hd_L' : (idealValDVR (LocalValRing p K L')
      (differentIdeal (LocalValRing p K M) (LocalValRing p K L')) differentIdeal_ne_bot : ℚ) =
      ((Nat.card (lowerRamificationGroup M L' 0) : ℚ) - 1) +
        ∑ i ∈ Finset.Ico 1 N, ((Nat.card (lowerRamificationGroup M L' i) : ℚ) - 1) := by
    rw [hdiff_L']
    exact sum_Ico_zero_sub_one_cast (G := fun i => ↥(lowerRamificationGroup M L' i)) hN_ge1
  have he_L := card_lowerRamificationGroup_zero_eq_ramificationIdx p (K := K) K L
  have he_L' := card_lowerRamificationGroup_zero_eq_ramificationIdx p (K := K) M L'
  have hd_bridge_q : (differentExponent p K L : ℚ) =
      (Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K L'))
        (LocalValRing p K M) : ℚ) * (differentExponent p K M : ℚ) +
      (idealValDVR (LocalValRing p K L')
        (differentIdeal (LocalValRing p K M) (LocalValRing p K L'))
        differentIdeal_ne_bot : ℚ) := by exact_mod_cast hd_bridge
  have he_bridge_q : (Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K L))
        (LocalValRing p K K) : ℚ) =
      (Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K L'))
        (LocalValRing p K M) : ℚ) *
      (Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K M))
        (LocalValRing p K K) : ℚ) := by exact_mod_cast he_bridge
  have hdeg_M_q : (Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K M))
        (LocalValRing p K K) : ℚ) *
      (Ideal.inertiaDeg (IsLocalRing.maximalIdeal (LocalValRing p K M))
        (LocalValRing p K K) : ℚ) = (Module.finrank K M : ℚ) := by exact_mod_cast hdeg_M
  have he_L_q : (Nat.card (lowerRamificationGroup K L 0) : ℚ) =
      (Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K L'))
        (LocalValRing p K M) : ℚ) *
      (Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K M))
        (LocalValRing p K K) : ℚ) := by
    rw [← he_bridge_q]
    exact_mod_cast he_L
  have he_L'_q : (Nat.card (lowerRamificationGroup M L' 0) : ℚ) =
      (Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K L'))
        (LocalValRing p K M) : ℚ) := by exact_mod_cast he_L'
  have hG0_pos : (0 : ℚ) < (Nat.card (lowerRamificationGroup K L 0) : ℚ) :=
    Nat.cast_pos.mpr Nat.card_pos
  have hsum_sub : ∑ i ∈ Finset.Ico 1 N,
      ((Nat.card (lowerRamificationGroup K L i) : ℚ) -
        (Nat.card (lowerRamificationGroup M L' i) : ℚ)) =
      (∑ i ∈ Finset.Ico 1 N, ((Nat.card (lowerRamificationGroup K L i) : ℚ) - 1)) -
      (∑ i ∈ Finset.Ico 1 N, ((Nat.card (lowerRamificationGroup M L' i) : ℚ) - 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hfinal := pure_orbit_swan_eq _ _ _ _ _ _ _ _ _ _ _ _
    hd_L hd_L' hd_bridge_q he_L_q he_L'_q hdeg_M_q hG0_pos hsum_sub
  have hwild_eq : (localWildTerm p K M : ℚ) =
      (Ideal.inertiaDeg (IsLocalRing.maximalIdeal (LocalValRing p K M))
        (LocalValRing p K K) : ℚ) * (differentExponent p K M : ℚ) -
      (Module.finrank K M : ℚ) +
      (Ideal.inertiaDeg (IsLocalRing.maximalIdeal (LocalValRing p K M))
        (LocalValRing p K K) : ℚ) := by
    simp only [localWildTerm, discriminantValuation]
    push_cast
    ring
  exact hwild_eq.trans hfinal

/-- **Conductor–discriminant formula for `w_K_poly`**: for a monic separable polynomial `f ∈ K[X]`
splitting over a finite Galois extension `L / K` of `ℚ_[p]`-local fields,
`(w_K_poly p K f : ℚ) = swanConductorFinite p K L (permRep ℚ_[ℓ])`. -/
theorem w_K_poly_eq_swanConductor_permRep (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {f : Polynomial K} (hf_monic : f.Monic) (hf_sep : Polynomial.Separable f)
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    (hf_splits : (f.map (algebraMap K L)).Splits) :
    (w_K_poly p K f : ℚ) =
      swanConductorFinite p K L (permRep (G := L ≃ₐ[K] L) (α := polyRootSetIn L f) ℚ_[ℓ]) := by
  classical
  let _ : Fintype (Quotient (MulAction.orbitRel (L ≃ₐ[K] L) (polyRootSetIn L f))) :=
    Fintype.ofFinite _
  let N := max 1 (ramificationBound p K L)
  have hN_ge1 : 1 ≤ N := le_max_left 1 _
  have hN_bound : ramificationBound p K L ≤ N := le_max_right 1 _
  have hN_L : ∀ i ≥ N, lowerRamificationGroup K L i = ⊥ :=
    fun i hi => lowerRamificationGroup_eq_bot_of_ge p K L (hN_bound.trans hi)
  have hLHS := w_K_poly_eq_sum_orbits p hf_monic hf_sep L hf_splits
  have hRHS : swanConductorFinite p K L
      (permRep (G := L ≃ₐ[K] L) (α := polyRootSetIn L f) ℚ_[ℓ]) =
      ∑ q : Quotient (MulAction.orbitRel (L ≃ₐ[K] L) (polyRootSetIn L f)),
        ((Module.finrank K (rootOrbField L f q) : ℚ) /
          (Nat.card (lowerRamificationGroup K L 0) : ℚ)) *
          ∑ i ∈ Finset.Ico 1 N,
            ((Nat.card (lowerRamificationGroup K L i) : ℚ) -
              (Nat.card (lowerRamificationGroup (rootOrbField L f q)
                (TowerTop (rootOrbField L f q) L (rootOrbField_le L f q)) i) : ℚ)) := by
    rw [swanConductorFinite_eq_sum_of_le p K L _ hN_bound]
    rw [Finset.sum_congr rfl fun i _ => swanConductorFinite_permRep_term_eq p ℓ f L i,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact orbit_localWildTerm_eq_ramification_sum p L (rootOrbField L f q) (rootOrbField_le L f q)
    N hN_ge1 hN_L

end SimplyBranched.Conductors.DDMM
