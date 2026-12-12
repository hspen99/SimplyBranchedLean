/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import SimplyBranched.Basic
public import SimplyBranched.PadicTopology
public import SimplyBranched.Conductors.WildConductor
public import SimplyBranched.Conductors.BranchPolynomial
public import SimplyBranched.FixedSource.CurveFoundations
public import SimplyBranched.Deformation.SimplyBranchedOpen

/-!
# Kähler-Differential Localization and Ramification Multiplicity Identity

This file establishes the Kähler-differential stalk localization identity
`loc_kaehler_finrank_eq_sum_ramificationIdx_sub_one` used by `MainApplication.lean` to relate
branch polynomial root multiplicities to geometric ramification indices `∑ (e_r - 1)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Polynomial
open scoped TensorProduct

universe u

namespace SimplyBranched.Conductors

open SimplyBranched.WildConductor

private lemma algEquiv_irreducible {k₀ A : Type u} [Field k₀] [CommRing A] [Algebra k₀ A]
    (eA : A ≃ₐ[k₀] k₀[X]) {p : k₀[X]} (hp : Irreducible p) : Irreducible (eA.symm p) where
  not_isUnit h := hp.not_isUnit (by simpa using h.map (eA : A →* k₀[X]))
  isUnit_or_isUnit a b hab := by
    rcases hp.isUnit_or_isUnit (a := eA a) (b := eA b)
        (by rw [← map_mul, ← hab, AlgEquiv.apply_symm_apply]) with h | h
    · exact Or.inl (by simpa using h.map (eA.symm : k₀[X] →* A))
    · exact Or.inr (by simpa using h.map (eA.symm : k₀[X] →* A))

lemma span_X_sub_C_ker {k₀ A : Type u} [Field k₀] [CommRing A] [Algebra k₀ A]
    (eA : A ≃ₐ[k₀] k₀[X]) (α : k₀) :
    RingHom.ker ((Polynomial.aeval (R := k₀) α).comp eA.toAlgHom).toRingHom =
      Ideal.span {eA.symm (Polynomial.X - Polynomial.C α)} := by
  ext s; rw [RingHom.mem_ker]; change Polynomial.aeval α (eA s) = 0 ↔ s ∈ Ideal.span {_}
  rw [Ideal.mem_span_singleton]
  exact ⟨fun h0 => let ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0; ⟨eA.symm q, eA.injective (by simp [hq])⟩,
    fun ⟨q, hq⟩ => by subst hq; simp⟩

lemma span_X_sub_C_isPrime {k₀ A : Type u} [Field k₀] [CommRing A] [Algebra k₀ A]
    (eA : A ≃ₐ[k₀] k₀[X]) (α : k₀) : (Ideal.span {eA.symm (Polynomial.X - Polynomial.C α)}).IsPrime :=
  span_X_sub_C_ker eA α ▸ RingHom.ker_isPrime _

lemma maxGenEigenspace_equiv_loc {k₀ A B : Type u} [Field k₀] [IsAlgClosed k₀] [CommRing A]
    [CommRing B] [Algebra k₀ A] [Algebra A B] [Algebra k₀ B] [IsScalarTower k₀ A B]
    (eA : A ≃ₐ[k₀] k₀[X]) (hfin : FiniteDimensional k₀ Ω[B ⁄ A]) (α : k₀) :
    let ϖ : A := eA.symm (Polynomial.X - Polynomial.C α)
    let p_A : Ideal A := Ideal.span {ϖ}
    let _ : p_A.IsPrime := span_X_sub_C_isPrime eA α
    let μ_X := Algebra.lsmul k₀ k₀ Ω[B ⁄ A] (algebraMap A B (eA.symm Polynomial.X))
    ∃ _ : μ_X.maxGenEigenspace α ≃ₗ[k₀] (Localization.AtPrime p_A ⊗[A] Ω[B ⁄ A]),
      ∃ N ≥ 1, ∀ z : Localization.AtPrime p_A ⊗[A] Ω[B ⁄ A], (ϖ ^ N) • z = 0 := by
  intro ϖ p_A hp μ_X
  let _ : p_A.IsPrime := hp
  let A_loc := Localization.AtPrime p_A
  let toLoc : μ_X.maxGenEigenspace α →ₗ[k₀] (A_loc ⊗[A] Ω[B ⁄ A]) :=
    { toFun := fun ⟨m, _⟩ => (1 : A_loc) ⊗ₜ[A] m
      map_add' := fun _ _ => by simp [TensorProduct.tmul_add]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, Submodule.coe_smul]
        rw [← IsScalarTower.algebraMap_smul A c x.1, TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul] }
  have hact_pow : ∀ (β : k₀) (n : ℕ) (m : Ω[B ⁄ A]),
      ((eA.symm (Polynomial.X - Polynomial.C β)) ^ n) • m = ((μ_X - β • (1 : Module.End k₀ Ω[B ⁄ A])) ^ n) m := by
    intro β n m
    have h1 : ∀ w : Ω[B ⁄ A], (eA.symm (Polynomial.X - Polynomial.C β)) • w = (μ_X - β • (1 : Module.End k₀ Ω[B ⁄ A])) w := fun w => by
      have heq : eA.symm (Polynomial.X - Polynomial.C β) = eA.symm Polynomial.X - algebraMap k₀ A β := by
        rw [map_sub, ← Polynomial.algebraMap_eq, AlgEquiv.commutes]
      rw [heq, sub_smul, IsScalarTower.algebraMap_smul, ← IsScalarTower.algebraMap_smul B]; rfl
    induction n generalizing m with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, pow_succ, Module.End.mul_apply, ih, h1]
  have hcoprime : ∀ (s : A) (n : ℕ), s ∉ p_A → ∃ u v : A, u * s + v * ϖ ^ n = 1 := fun s n hs => by
    have hndvd : ¬ (Polynomial.X - Polynomial.C α) ∣ eA s := fun ⟨q, hq⟩ => hs (Ideal.mem_span_singleton.mpr ⟨eA.symm q, eA.injective (by simp [hq, ϖ])⟩)
    obtain ⟨u', v', huv⟩ := ((Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd.mpr hndvd).symm.pow_right (n := n)
    exact ⟨eA.symm u', eA.symm v', eA.injective (by simpa [map_add, map_mul, map_pow, ϖ] using huv)⟩
  have hinj : Function.Injective toLoc := by
    rw [injective_iff_map_eq_zero]; intro ⟨m, hm⟩ hzero; obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace μ_X α m).mp hm
    have _ : IsLocalizedModule p_A.primeCompl (TensorProduct.mk A A_loc Ω[B ⁄ A] 1) := inferInstance
    have hzero' : TensorProduct.mk A A_loc Ω[B ⁄ A] 1 m = TensorProduct.mk A A_loc Ω[B ⁄ A] 1 0 := by simpa [toLoc] using hzero
    obtain ⟨⟨s, hs⟩, hs_eq⟩ := IsLocalizedModule.exists_of_eq (S := p_A.primeCompl) (f := TensorProduct.mk A A_loc Ω[B ⁄ A] 1) hzero'
    simp only [Submonoid.smul_def, smul_zero] at hs_eq; obtain ⟨u, v, huv⟩ := hcoprime s n hs
    exact Subtype.ext <| calc m = (1 : A) • m := (one_smul _ _).symm
      _ = (u * s + v * ϖ ^ n) • m := by rw [huv]
      _ = u • (s • m) + v • ((ϖ ^ n) • m) := by rw [add_smul, mul_smul, mul_smul]
      _ = 0 := by rw [hs_eq, smul_zero, hact_pow α n m, hn, smul_zero, add_zero]
  have hsurj : Function.Surjective toLoc := fun z => by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => obtain ⟨mx, rfl⟩ := hx; obtain ⟨my, rfl⟩ := hy; exact ⟨mx + my, map_add toLoc _ _⟩
    | tmul a m =>
      have hspan : m ∈ ⨆ β : k₀, μ_X.maxGenEigenspace β := by rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
      refine Submodule.iSup_induction (p := fun β : k₀ => μ_X.maxGenEigenspace β)
        (motive := fun m => ∃ w, toLoc w = a ⊗ₜ[A] m) hspan
        (fun β m_β hm_β => ?_) ⟨0, by simp⟩ (fun x y hx hy => ?_)
      · obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace μ_X β m_β).mp hm_β
        have hpow_β : ((eA.symm (Polynomial.X - Polynomial.C β)) ^ k) • m_β = 0 := by rw [hact_pow, hk]
        by_cases hβα : β = α
        · subst hβα
          obtain ⟨⟨r, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective p_A.primeCompl a
          obtain ⟨u, v, huv⟩ := hcoprime s k hs
          have hmem : r • (u • m_β) ∈ μ_X.maxGenEigenspace β :=
            (Module.End.mem_maxGenEigenspace μ_X β _).mpr ⟨k, by
              rw [← hact_pow, smul_comm, smul_comm _ u, hpow_β, smul_zero, smul_zero]⟩
          have hm_rep : m_β = s • (u • m_β) := calc
            m_β = (u * s + v * ϖ ^ k) • m_β := by rw [huv, one_smul]
            _ = s • (u • m_β) := by rw [add_smul, mul_comm u s, mul_smul, mul_smul, hpow_β, smul_zero, add_zero]
          refine ⟨⟨r • (u • m_β), hmem⟩, ?_⟩
          change (1 : A_loc) ⊗ₜ[A] (r • (u • m_β)) = IsLocalization.mk' A_loc r ⟨s, hs⟩ ⊗ₜ[A] m_β
          conv_rhs => rw [hm_rep, ← TensorProduct.smul_tmul]
          rw [Algebra.smul_def, IsLocalization.mul_mk'_eq_mk'_of_mul]
          change (1 : A_loc) ⊗ₜ[A] (r • (u • m_β)) =
            IsLocalization.mk' A_loc ((⟨s, hs⟩ : p_A.primeCompl) * r) ⟨s, hs⟩ ⊗ₜ[A] (u • m_β)
          rw [IsLocalization.mk'_mul_cancel_left, ← mul_one (algebraMap A A_loc r), ← Algebra.smul_def, TensorProduct.smul_tmul]
        · have hnot : (eA.symm (Polynomial.X - Polynomial.C β)) ^ k ∉ p_A :=
            p_A.primeCompl.pow_mem (fun hmem => by
              obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
              have h0 := congrArg (Polynomial.eval α) (congrArg eA hq)
              simp [ϖ] at h0; exact hβα (sub_eq_zero.mp h0).symm) k
          let s₀ : p_A.primeCompl := ⟨_, hnot⟩
          have ha_eq : a = ((eA.symm (Polynomial.X - Polynomial.C β)) ^ k) • (a * IsLocalization.mk' A_loc (1 : A) s₀) := by
            rw [Algebra.smul_def, mul_comm, mul_assoc]
            have hs0 : IsLocalization.mk' A_loc (1 : A) s₀ * algebraMap A A_loc (s₀ : A) = 1 := by simp
            exact (mul_one a).symm.trans (congrArg (a * ·) hs0.symm)
          exact ⟨0, by rw [map_zero, eq_comm, ha_eq, TensorProduct.smul_tmul, hpow_β, TensorProduct.tmul_zero]⟩
      · obtain ⟨wx, hwx⟩ := hx; obtain ⟨wy, hwy⟩ := hy; exact ⟨wx + wy, by rw [map_add, TensorProduct.tmul_add, hwx, hwy]⟩
  let e := LinearEquiv.ofBijective toLoc ⟨hinj, hsurj⟩; refine ⟨e, ?_⟩
  let b := Module.Free.chooseBasis k₀ (μ_X.maxGenEigenspace α)
  have _ : Finite (Module.Free.ChooseBasisIndex k₀ (μ_X.maxGenEigenspace α)) := inferInstance
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex k₀ (μ_X.maxGenEigenspace α))
  choose k hk using fun i => (Module.End.mem_maxGenEigenspace μ_X α (b i).1).mp (b i).2
  let N := (∑ i, k i) + 1; refine ⟨N, by omega, fun z => ?_⟩; obtain ⟨w, rfl⟩ := e.surjective z
  have hw_span : w ∈ Submodule.span k₀ (Set.range b) := by rw [b.span_eq]; trivial
  induction hw_span using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, smul_add, hx, hy, add_zero]
  | smul _ _ _ hx => rw [map_smul, smul_comm, hx, smul_zero]
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx; have hki : k i ≤ N := Nat.le_succ_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have hkill : (ϖ ^ N) • (b i).1 = 0 := by rw [hact_pow, ← Nat.sub_add_cancel hki, pow_add, Module.End.mul_apply, hk i, map_zero]
    change (ϖ ^ N) • ((1 : A_loc) ⊗ₜ[A] (b i).1) = 0; rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul, hkill, TensorProduct.tmul_zero]

private lemma dvr_kaehler_finrank_eq_sub_one {k₀ R_D R_C : Type u} [Field k₀] [CharZero k₀]
    [CommRing R_D] [IsDomain R_D] [IsDiscreteValuationRing R_D]
    [CommRing R_C] [IsDomain R_C] [IsDiscreteValuationRing R_C]
    [Algebra k₀ R_D] [Algebra R_D R_C] [Algebra k₀ R_C] [IsScalarTower k₀ R_D R_C]
    (hres_C : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap k₀ R_C)))
    {ϖ_D : R_D} (hgen_D : ∀ ω : Ω[R_D ⁄ k₀], ∃ r : R_D, ω = r • KaehlerDifferential.D k₀ R_D ϖ_D)
    {t_C : R_C} (ht_C : Irreducible t_C) (hΩ_C_fin : Module.Finite R_C Ω[R_C ⁄ k₀])
    (hΩ_C_rank1 : Module.finrank (FractionRing R_C) (FractionRing R_C ⊗[R_C] Ω[R_C ⁄ k₀]) = 1)
    {e : ℕ} (he : 1 ≤ e) (u : R_Cˣ) (heq_ϖ : algebraMap R_D R_C ϖ_D = (u : R_C) * t_C ^ e) :
    Module.finrank k₀ Ω[R_C ⁄ R_D] = e - 1 := by
  let _ : Module.Finite R_C Ω[R_C ⁄ k₀] := hΩ_C_fin
  have hstep_C : ∀ r : R_C, ∃ c : k₀, ∃ s : R_C, r = algebraMap k₀ R_C c + t_C * s := by
    intro r; obtain ⟨c_res, hc_res⟩ := hres_C (IsLocalRing.residue R_C r); obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective c_res
    have hmem : r - algebraMap k₀ R_C c ∈ IsLocalRing.maximalIdeal R_C := (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, sub_eq_zero]; exact hc_res.symm)
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t_C).mp ht_C, Ideal.mem_span_singleton] at hmem
    obtain ⟨s, hs⟩ := hmem; exact ⟨c, s, by linear_combination hs⟩
  have hgen_C : Submodule.span R_C {KaehlerDifferential.D k₀ R_C t_C} = ⊤ := by
    have hle : (⊤ : Submodule R_C Ω[R_C ⁄ k₀]) ≤
        Submodule.span R_C {KaehlerDifferential.D k₀ R_C t_C} ⊔ IsLocalRing.maximalIdeal R_C • (⊤ : Submodule R_C Ω[R_C ⁄ k₀]) := by
      rintro ω -
      have hmem : ω ∈ Submodule.span R_C (Set.range (KaehlerDifferential.D k₀ R_C)) := by rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction (p := fun ω _ => ω ∈ _) (fun _ hz => ?_) (Submodule.zero_mem _) (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
        (fun r _ _ hx => Submodule.smul_mem _ r hx) hmem
      obtain ⟨r, rfl⟩ := hz; obtain ⟨c, s, rfl⟩ := hstep_C r
      rw [map_add, Derivation.map_algebraMap, zero_add, Derivation.leibniz]
      refine Submodule.mem_sup.mpr ⟨_, Submodule.smul_mem _ s (Submodule.subset_span rfl), _, Submodule.smul_mem_smul ?_ Submodule.mem_top, by rw [add_comm]⟩
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t_C).mp ht_C]; exact Ideal.subset_span rfl
    have hsup := Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R_C) bot_ne_top]) hle
    rw [sup_top_eq, Submodule.bot_smul, sup_bot_eq] at hsup; exact hsup.symm
  let toΩ : R_C →ₗ[R_C] Ω[R_C ⁄ k₀] := LinearMap.toSpanSingleton R_C Ω[R_C ⁄ k₀] (KaehlerDifferential.D k₀ R_C t_C)
  have htoΩ_surj : Function.Surjective toΩ := by rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton, hgen_C]
  have htoΩ_inj : Function.Injective toΩ := by
    rw [injective_iff_map_eq_zero]; intro r hr; let L := FractionRing R_C
    have h0L : (1 : L) ⊗ₜ[R_C] toΩ r = 0 := by rw [hr, TensorProduct.tmul_zero]
    have hne : (1 : L) ⊗ₜ[R_C] KaehlerDifferential.D k₀ R_C t_C ≠ 0 := fun h0 => by
      have hL_span : Submodule.span L {(1 : L) ⊗ₜ[R_C] KaehlerDifferential.D k₀ R_C t_C} = ⊤ := by
        rw [eq_top_iff]; rintro z -; induction z using TensorProduct.inductionOn with
        | add _ _ hx hy => exact Submodule.add_mem _ hx hy
        | tmul c ω =>
          have hω : ω ∈ Submodule.span R_C {KaehlerDifferential.D k₀ R_C t_C} := by rw [hgen_C]; trivial
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hω; rw [Submodule.mem_span_singleton]
          exact ⟨c * algebraMap R_C L a, by rw [mul_smul, IsScalarTower.algebraMap_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]⟩
      have _ : Subsingleton (L ⊗[R_C] Ω[R_C ⁄ k₀]) := subsingleton_iff.mpr fun x y => by
        have hx : x ∈ Submodule.span L {(1 : L) ⊗ₜ[R_C] KaehlerDifferential.D k₀ R_C t_C} := hL_span.symm ▸ trivial
        have hy : y ∈ Submodule.span L {(1 : L) ⊗ₜ[R_C] KaehlerDifferential.D k₀ R_C t_C} := hL_span.symm ▸ trivial
        rw [h0, Submodule.span_zero_singleton L, Submodule.mem_bot] at hx hy; rw [hx, hy]
      linarith [Module.finrank_zero_of_subsingleton (R := L) (M := L ⊗[R_C] Ω[R_C ⁄ k₀]), hΩ_C_rank1]
    have hmul : algebraMap R_C L r • ((1 : L) ⊗ₜ[R_C] KaehlerDifferential.D k₀ R_C t_C) = 0 := by rw [IsScalarTower.algebraMap_smul, ← TensorProduct.tmul_smul]; exact h0L
    exact IsFractionRing.injective R_C L ((Or.resolve_right (smul_eq_zero.mp hmul) hne).trans (map_zero _).symm)
  let eΩ_C := LinearEquiv.ofBijective toΩ ⟨htoΩ_inj, htoΩ_surj⟩
  have heΩ_C_symm_D : eΩ_C.symm (KaehlerDifferential.D k₀ R_C t_C) = 1 := eΩ_C.symm_apply_eq.mpr (one_smul R_C _).symm
  let δ_u := eΩ_C.symm (KaehlerDifferential.D k₀ R_C (u : R_C))
  have hD_varpi : KaehlerDifferential.D k₀ R_C (algebraMap R_D R_C ϖ_D) =
      (((e : R_C) * (u : R_C) + t_C * δ_u) * t_C ^ (e - 1)) • KaehlerDifferential.D k₀ R_C t_C := by
    rw [heq_ϖ, Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul R_C, smul_smul, smul_smul]
    have hδu : KaehlerDifferential.D k₀ R_C (u : R_C) = δ_u • KaehlerDifferential.D k₀ R_C t_C := (eΩ_C.apply_symm_apply _).symm
    have hpow : t_C ^ e = t_C * t_C ^ (e - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
    rw [hδu, smul_smul, ← add_smul, hpow]; congr 1; ring
  let w_unit : R_C := (e : R_C) * (u : R_C) + t_C * δ_u
  have hw_unit : IsUnit w_unit := by
    by_contra hnot; have hw_mem := (IsLocalRing.mem_maximalIdeal w_unit).mpr hnot
    have ht_mem : t_C * δ_u ∈ IsLocalRing.maximalIdeal R_C := by
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t_C).mp ht_C]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have heu_mem := (IsLocalRing.maximalIdeal R_C).sub_mem hw_mem ht_mem
    rw [show w_unit - t_C * δ_u = (e : R_C) * (u : R_C) by ring] at heu_mem
    have he_unit : IsUnit (e : R_C) := by simpa only [map_natCast] using (Ne.isUnit (Nat.cast_ne_zero.mpr (by omega) : (e : k₀) ≠ 0)).map (algebraMap k₀ R_C)
    exact (IsLocalRing.maximalIdeal.isMaximal R_C).ne_top ((Ideal.eq_top_iff_one _).mpr <| by
      have h1 := (IsLocalRing.maximalIdeal R_C).mul_mem_left (↑(he_unit.mul u.isUnit).unit⁻¹ : R_C) heu_mem
      rwa [IsUnit.val_inv_mul (he_unit.mul u.isUnit)] at h1)
  let _ : Algebra k₀ (R_C ⧸ Ideal.span {t_C ^ (e - 1)}) := Ideal.Quotient.algebra k₀
  let map_C := (Submodule.mkQ (Ideal.span {t_C ^ (e - 1)})).comp eΩ_C.symm.toLinearMap
  have hker_map_C : LinearMap.ker (KaehlerDifferential.map k₀ R_D R_C R_C) = LinearMap.ker map_C := by
    rw [← KaehlerDifferential.range_mapBaseChange k₀ R_D R_C]; ext ω; rw [LinearMap.mem_range, LinearMap.mem_ker]; constructor
    · rintro ⟨z, rfl⟩
      have hz_range : ∀ z : R_C ⊗[R_D] Ω[R_D ⁄ k₀], ∃ r : R_C, KaehlerDifferential.mapBaseChange k₀ R_D R_C z = r • KaehlerDifferential.D k₀ R_C (algebraMap R_D R_C ϖ_D) := fun z => by
        induction z using TensorProduct.inductionOn with
        | add _ _ hx hy => obtain ⟨rx, hrx⟩ := hx; obtain ⟨ry, hry⟩ := hy; exact ⟨rx + ry, by rw [map_add, hrx, hry, add_smul]⟩
        | tmul c d => obtain ⟨s, rfl⟩ := hgen_D d; exact ⟨c * algebraMap R_D R_C s, by
            rw [KaehlerDifferential.mapBaseChange_tmul, LinearMap.map_smul, KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_smul R_C s (KaehlerDifferential.D k₀ R_C (algebraMap R_D R_C ϖ_D)), smul_smul]⟩
      obtain ⟨r, hr⟩ := hz_range z; rw [hr, hD_varpi, smul_smul]
      change Submodule.mkQ (Ideal.span {t_C ^ (e - 1)}) (eΩ_C.symm ((r * (w_unit * t_C ^ (e - 1))) • KaehlerDifferential.D k₀ R_C t_C)) = 0
      rw [LinearEquiv.map_smul, heΩ_C_symm_D, smul_eq_mul, mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← mul_assoc]
      exact Ideal.mul_mem_left _ (r * w_unit) (Ideal.subset_span rfl)
    · intro hω; obtain ⟨r, rfl⟩ := eΩ_C.surjective ω
      simp only [map_C, LinearMap.coe_comp, Submodule.mkQ_apply, Function.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hω
      obtain ⟨q, hq⟩ := hω; refine ⟨(q * (↑hw_unit.unit⁻¹ : R_C)) ⊗ₜ[R_D] KaehlerDifferential.D k₀ R_D ϖ_D, ?_⟩
      have hcoeff : q * (↑hw_unit.unit⁻¹ : R_C) * (w_unit * t_C ^ (e - 1)) = r := calc
        q * (↑hw_unit.unit⁻¹ : R_C) * (w_unit * t_C ^ (e - 1)) = q * ((↑hw_unit.unit⁻¹ : R_C) * w_unit) * t_C ^ (e - 1) := by ring
        _ = r := by rw [IsUnit.val_inv_mul hw_unit, mul_one, mul_comm, ← hq]
      rw [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, hD_varpi, smul_smul]; exact congrArg (· • KaehlerDifferential.D k₀ R_C t_C) hcoeff
  let e_fib : Ω[R_C ⁄ R_D] ≃ₗ[R_C] (R_C ⧸ Ideal.span {t_C ^ (e - 1)}) :=
    (LinearMap.quotKerEquivOfSurjective _ (KaehlerDifferential.map_surjective k₀ R_D R_C)).symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ hker_map_C ≪≫ₗ LinearMap.quotKerEquivOfSurjective _ ((Submodule.mkQ_surjective _).comp eΩ_C.symm.surjective)
  rw [(e_fib.restrictScalars k₀).finrank_eq]; exact SimplyBranched.Deformation.finrank_quot_pow_uniformizer_eq ht_C hres_C (e - 1)

private lemma kaehler_algEquiv_poly_gen {k₀ A : Type u} [Field k₀] [CommRing A] [Algebra k₀ A]
    (eA : A ≃ₐ[k₀] k₀[X]) (α : k₀) :
    let ϖ₀ : A := eA.symm (Polynomial.X - Polynomial.C α)
    ∀ ω : Ω[A ⁄ k₀], ∃ a : A, ω = a • KaehlerDifferential.D k₀ A ϖ₀ := by
  intro ϖ₀ ω
  have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D k₀ A)) := by rw [KaehlerDifferential.span_range_derivation]; trivial
  have hDX : KaehlerDifferential.D k₀ A (eA.symm Polynomial.X) = KaehlerDifferential.D k₀ A ϖ₀ := by
    have hX : eA.symm Polynomial.X = ϖ₀ + algebraMap k₀ A α := by dsimp only [ϖ₀]; rw [map_sub, ← Polynomial.algebraMap_eq, AlgEquiv.commutes, sub_add_cancel]
    rw [hX, map_add, Derivation.map_algebraMap, add_zero]
  have hD_eA : ∀ P : k₀[X], ∃ a : A, KaehlerDifferential.D k₀ A (eA.symm P) = a • KaehlerDifferential.D k₀ A ϖ₀ := fun P => by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => obtain ⟨aP, haP⟩ := hP; obtain ⟨aQ, haQ⟩ := hQ; exact ⟨aP + aQ, by rw [map_add, map_add, haP, haQ, add_smul]⟩
    | monomial n c =>
      induction n with
      | zero => rw [Polynomial.monomial_zero_left]; exact ⟨0, by rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes, Derivation.map_algebraMap, zero_smul]⟩
      | succ n ihn =>
        have hm : Polynomial.monomial (n + 1) c = Polynomial.X * Polynomial.monomial n c := by ext k; simp
        rw [hm, map_mul, Derivation.leibniz]; obtain ⟨an, han⟩ := ihn
        exact ⟨eA.symm (Polynomial.monomial n c) + eA.symm Polynomial.X * an, by rw [han, hDX, smul_smul, add_smul, add_comm]⟩
  induction hmem using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ hx hy => obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, (add_smul _ _ _).symm⟩
  | smul r _ _ hx => obtain ⟨a, rfl⟩ := hx; exact ⟨r * a, (mul_smul _ _ _).symm⟩
  | mem _ hz => obtain ⟨a, rfl⟩ := hz; simpa using hD_eA (eA a)

private lemma kaehler_fractionRing_finrank_one {k₀ A B R_C : Type u} [Field k₀] [CharZero k₀]
    [CommRing A] [CommRing B] [IsDomain B] [CommRing R_C] [IsDomain R_C]
    [Algebra k₀ A] [Algebra A B] [Algebra k₀ B] [IsScalarTower k₀ A B]
    [Algebra B R_C] [Algebra k₀ R_C] [IsScalarTower k₀ B R_C]
    (eA : A ≃ₐ[k₀] k₀[X]) [Module.Finite A B] (hinj_AB : Function.Injective (algebraMap A B))
    {m : Ideal B} (hm : m.IsPrime) [IsLocalization.AtPrime R_C m] :
    Module.finrank (FractionRing R_C) (FractionRing R_C ⊗[R_C] Ω[R_C ⁄ k₀]) = 1 := by
  let L := FractionRing R_C
  let _ : Algebra A R_C := Algebra.compHom R_C ((algebraMap B R_C).comp (algebraMap A B))
  have _ : IsScalarTower A B R_C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower k₀ A R_C := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k₀ B R_C c, IsScalarTower.algebraMap_apply k₀ A B c]; rfl
  have hm_le : m.primeCompl ≤ nonZeroDivisors B := fun _ hx =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => hx (h0 ▸ m.zero_mem)
  have hinj_BR : Function.Injective (algebraMap B R_C) := IsLocalization.injective R_C hm_le
  let L_B := FractionRing B
  let _ : Algebra R_C L_B := IsLocalization.localizationAlgebraOfSubmonoidLe R_C L_B _ _ hm_le
  have _ : IsScalarTower B R_C L_B :=
    IsLocalization.localization_isScalarTower_of_submonoid_le R_C L_B _ _ hm_le
  have _ : IsFractionRing R_C L_B :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization m.primeCompl R_C L_B
  let e_BL : L_B ≃ₐ[B] L :=
    { (FractionRing.algEquiv (A := R_C) L_B).symm.toRingEquiv with
      commutes' := fun b => by
        change (FractionRing.algEquiv (A := R_C) L_B).symm (algebraMap B L_B b) = algebraMap B L b
        rw [IsScalarTower.algebraMap_apply B R_C L_B, AlgEquiv.commutes,
          ← IsScalarTower.algebraMap_apply B R_C L] }
  have _ : IsFractionRing B L := IsFractionRing.of_algEquiv e_BL
  have _ : IsScalarTower k₀ A L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k₀ R_C L c, IsScalarTower.algebraMap_apply k₀ A R_C c,
      ← IsScalarTower.algebraMap_apply A R_C L]
  have _ : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr <| by
    have : algebraMap A L = (algebraMap R_C L).comp ((algebraMap B R_C).comp (algebraMap A B)) := rfl
    rw [this]; exact (IsFractionRing.injective R_C L).comp (hinj_BR.comp hinj_AB)
  have _ : IsDomain A := @MulEquiv.isDomain A k₀[X] _ _ _ eA.toMulEquiv
  let _ : Algebra (FractionRing A) L := FractionRing.liftAlgebra A L
  have _ : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have _ : Algebra.IsAlgebraic (FractionRing A) L := isAlgebraic_of_isFractionRing A B (FractionRing A) L
  have _ : CharZero A := charZero_of_injective_algebraMap (R := k₀) (A := A)
    fun _ _ h => Polynomial.C_injective (by simpa [AlgEquiv.commutes] using congrArg eA h)
  have _ : CharZero (FractionRing A) := charZero_of_injective_algebraMap (IsFractionRing.injective A _)
  have _ : Algebra.IsIntegral (FractionRing A) L := Algebra.IsAlgebraic.isIntegral
  have _ : Algebra.IsSeparable (FractionRing A) L := Algebra.IsSeparable.of_integral (FractionRing A) L
  have _ : Algebra.FormallyEtale (FractionRing A) L := Algebra.FormallyEtale.of_isSeparable (FractionRing A) L
  have _ : Algebra.FormallyEtale A (FractionRing A) := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  have _ : Algebra.FormallyEtale A L := Algebra.FormallyEtale.comp A (FractionRing A) L
  have _ : Algebra.FormallyEtale R_C L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R_C)
  let e_iso : L ⊗[R_C] Ω[R_C ⁄ k₀] ≃ₗ[L] L ⊗[A] Ω[A ⁄ k₀] :=
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k₀ R_C L).trans
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k₀ A L).symm
  rw [e_iso.finrank_eq]
  let x_A : A := eA.symm (Polynomial.X : k₀[X])
  let δ : Derivation k₀ A A :=
    { toLinearMap :=
        { toFun := fun a => eA.symm ((eA a).derivative), map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by rw [map_smul, Polynomial.smul_eq_C_mul, Polynomial.derivative_C_mul, ← Polynomial.smul_eq_C_mul, map_smul]; rfl }
      map_one_eq_zero' := by simp, leibniz' := fun _ _ => by simp [Polynomial.derivative_mul, add_comm, mul_comm, smul_eq_mul] }
  have hDx_ne : (1 : L) ⊗ₜ[A] KaehlerDifferential.D k₀ A x_A ≠ 0 := fun h0 => by
    have h2 := congrArg (TensorProduct.AlgebraTensorModule.rid A L L) (congrArg (LinearMap.lTensor L δ.liftKaehlerDifferential) h0)
    simp only [map_zero, LinearMap.lTensor_tmul, Derivation.liftKaehlerDifferential_comp_D, TensorProduct.AlgebraTensorModule.rid_tmul] at h2
    have hδx : δ x_A = 1 := by change eA.symm ((eA (eA.symm (Polynomial.X : k₀[X]))).derivative) = 1; rw [AlgEquiv.apply_symm_apply, Polynomial.derivative_X, map_one]
    rw [hδx, one_smul] at h2; exact one_ne_zero h2
  have hgen_A := kaehler_algEquiv_poly_gen eA 0
  have hx_0 : eA.symm (Polynomial.X - Polynomial.C 0) = x_A := by simp [x_A]
  let to_gen : L →ₗ[L] L ⊗[A] Ω[A ⁄ k₀] := LinearMap.toSpanSingleton L _ ((1 : L) ⊗ₜ[A] KaehlerDifferential.D k₀ A x_A)
  refine (LinearEquiv.ofBijective to_gen ⟨fun l₁ l₂ hl => ?_, fun z => ?_⟩).symm.finrank_eq.trans (Module.finrank_self L)
  · rw [← sub_eq_zero, ← map_sub] at hl; dsimp only [to_gen] at hl; rw [LinearMap.toSpanSingleton_apply] at hl; exact sub_eq_zero.mp ((smul_eq_zero.mp hl).resolve_right hDx_ne)
  · induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a + b, by rw [map_add, ha, hb]⟩
    | tmul l ω => obtain ⟨a, rfl⟩ := hgen_A ω; rw [hx_0]; exact ⟨l * algebraMap A L a, by dsimp only [to_gen]; rw [LinearMap.toSpanSingleton_apply, mul_smul, IsScalarTower.algebraMap_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]⟩

def algEquivOfOpensIsoSpecOver {k₀ : Type u} [Field k₀] {X : Scheme.{u}} (str : X ⟶ Spec (.of k₀))
    (V : X.Opens) (eV : V.toScheme ≅ Spec (.of k₀[X]))
    (heV_over : eV.hom ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = V.ι ≫ str) :
    let _ : Algebra k₀ Γ(X, V) := SimplyBranched.Padic.chartAlg str V
    Γ(X, V) ≃ₐ[k₀] k₀[X] := by
  let _ : Algebra k₀ Γ(X, V) := SimplyBranched.Padic.chartAlg str V
  refine algEquivOfOpensIsoSpec eV fun r => ?_
  have hV_le : V ≤ str ⁻¹ᵁ ⊤ := le_top.trans_eq (Scheme.Hom.preimage_top _).symm
  change ((Scheme.ΓSpecIso (.of k₀[X])).inv ≫ eV.hom.appTop ≫ V.topIso.hom)
      ((CommRingCat.ofHom Polynomial.C) r) =
    ((Scheme.ΓSpecIso (.of k₀)).inv ≫ str.appLE ⊤ V hV_le) r
  have hι_top : V.topIso.inv = V.ι.appLE V ⊤ V.ι_preimage_self.ge := by erw [Scheme.ofRestrict_appLE]; change X.presheaf.map _ = X.presheaf.map _; congr 1
  have hV_str : (V.ι ≫ str).appTop ≫ V.topIso.hom = str.appLE ⊤ V hV_le := by
    have hcomp := (Scheme.Hom.appLE_comp_appLE V.ι str ⊤ V ⊤ hV_le V.ι_preimage_self.ge).symm
    have happ : (V.ι ≫ str).appLE ⊤ ⊤ (V.ι_preimage_self.ge.trans ((Opens.map V.ι.base).map (homOfLE hV_le)).le) = (V.ι ≫ str).appTop := Scheme.Hom.appLE_eq_app (V.ι ≫ str)
    rw [happ, ← hι_top] at hcomp; rw [hcomp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop_assoc,
    heV_over, hV_str]

private lemma appLE_comp_opens_ι {X Z : Scheme.{u}} {V : X.Opens} (g : Z ⟶ V.toScheme) (hg : ⊤ ≤ (g ≫ V.ι) ⁻¹ᵁ V) :
    (g ≫ V.ι).appLE V ⊤ hg = V.topIso.inv ≫ g.appTop := by
  have hι : V.topIso.inv = V.ι.appLE V ⊤ V.ι_preimage_self.ge := by erw [Scheme.ofRestrict_appLE]; change X.presheaf.map _ = X.presheaf.map _; congr 1
  have hcomp := (Scheme.Hom.appLE_comp_appLE g V.ι V ⊤ ⊤ V.ι_preimage_self.ge le_rfl).symm; rw [← hι] at hcomp
  exact hcomp.trans (congrArg (V.topIso.inv ≫ ·) (Scheme.Hom.appLE_eq_app g))

private lemma fibre_eq_of_isIso_res {k₀ : Type u} [Field k₀] [IsAlgClosed k₀]
    {C D : SmoothCurve k₀} (π : CurveCover k₀ C D)
    {V : D.toScheme.Opens} (hV : IsAffineOpen V) (eV : V.toScheme ≅ Spec (.of k₀[X]))
    (heV_over : eV.hom ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = V.ι ≫ D.str) (α : k₀) :
    let _ : Algebra k₀ Γ(D.toScheme, V) := SimplyBranched.Padic.chartAlg D.str V
    let eA := algEquivOfOpensIsoSpecOver D.str V eV heV_over
    let ϖ₀ : Γ(D.toScheme, V) := eA.symm (Polynomial.X - Polynomial.C α)
    let p_A : Ideal Γ(D.toScheme, V) := Ideal.span {ϖ₀}
    let y_α : GeomPoint D.toScheme := ⟨k₀, Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k₀) α).toRingHom) ≫ eV.inv ≫ V.ι⟩
    let b_α := y_α.toHom.base (IsLocalRing.closedPoint k₀)
    ∃ (hbV : b_α ∈ V), (hV.primeIdealOf ⟨b_α, hbV⟩).asIdeal = p_A ∧ (b_α ≠ genericPoint D.toScheme) ∧
      (∀ (a : C.toScheme), π.toHom.base a = b_α → ∃! r : π.fibrePts y_α, (pullback.fst π.toHom y_α.toHom).base r = a) ∧
      (∀ (r : π.fibrePts y_α),
        let a := (pullback.fst π.toHom y_α.toHom).base r
        π.toHom.base a = b_α ∧
        ∃ eSt : (geomFibre π.toHom y_α).presheaf.stalk r ≃+* (C.toScheme.presheaf.stalk a) ⧸
            (IsLocalRing.maximalIdeal (D.toScheme.presheaf.stalk b_α)).map
              ((D.toScheme.presheaf.stalkCongr (.of_eq (
                ((congrArg (fun f : geomFibre π.toHom y_α ⟶ D.toScheme => f.base r)
                  (pullback.condition (f := π.toHom) (g := y_α.toHom))).trans
                  (congrArg y_α.toHom.base (Subsingleton.elim _ _))).symm))).hom ≫ π.toHom.stalkMap a).hom,
          ∀ c : k₀, eSt ((let _ := geomFibreStalkAlgebra π.toHom y_α r; algebraMap k₀ _ c)) =
            Ideal.Quotient.mk _ ((let _ := SimplyBranched.Deformation.smoothCurveStalkAlgebra C a; algebraMap k₀ _ c))) := by
  intro _ eA ϖ₀ p_A y_α b_α
  have hbV : b_α ∈ V := (eV.inv.base ((Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k₀) α).toRingHom)).base (IsLocalRing.closedPoint k₀))).2
  let eval_A : Γ(D.toScheme, V) →ₐ[k₀] k₀ := (Polynomial.aeval (R := k₀) α).comp eA.toAlgHom
  have hy_top : (⊤ : (Spec (.of k₀)).Opens) ≤ y_α.toHom ⁻¹ᵁ V := fun z _ => by rw [Subsingleton.elim z (IsLocalRing.closedPoint k₀)]; exact hbV
  have happ_eq : (y_α.toHom.appLE V ⊤ hy_top ≫ (Scheme.ΓSpecIso (.of k₀)).hom) = CommRingCat.ofHom eval_A.toRingHom := by
    let g_α : Spec (.of k₀) ⟶ V.toScheme := Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k₀) α).toRingHom) ≫ eV.inv
    have hcomp : y_α.toHom.appLE V ⊤ hy_top = V.topIso.inv ≫ g_α.appTop := by simpa [y_α, g_α, Category.assoc] using appLE_comp_opens_ι g_α hy_top
    ext s
    have hres := congrArg (fun φ : Γ(D.toScheme, V) ⟶ Γ(Spec (.of k₀), ⊤) => ((Scheme.ΓSpecIso (.of k₀)).hom).hom (φ.hom s)) hcomp
    dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hres ⊢
    rw [hres]
    change (Scheme.ΓSpecIso (.of k₀)).hom ((Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k₀) α).toRingHom)).appTop
      (eV.inv.appTop (V.topIso.inv s))) = eval_A s
    rw [← CommRingCat.comp_apply, Scheme.Hom.appTop, Scheme.ΓSpecIso_naturality]; rfl
  have hprime_eq : (hV.primeIdealOf ⟨b_α, hbV⟩).asIdeal = p_A := by
    have hcom := SimplyBranched.Deformation.comap_primeIdealOf_eq_of_appLE y_α.toHom hV
      (isAffineOpen_top (Spec (.of k₀))) hy_top (IsLocalRing.closedPoint k₀) trivial
    have hspec_bot : ((isAffineOpen_top (Spec (.of k₀))).primeIdealOf ⟨IsLocalRing.closedPoint k₀, trivial⟩).asIdeal =
        RingHom.ker ((Scheme.ΓSpecIso (.of k₀)).hom.hom) := by
      let eSpec : PrimeSpectrum Γ(Spec (.of k₀), ⊤) ≃ PrimeSpectrum k₀ :=
        (Scheme.Spec.mapIso (Scheme.ΓSpecIso (.of k₀)).op).hom.homeomorph.toEquiv.symm
      have : Subsingleton (PrimeSpectrum Γ(Spec (.of k₀), ⊤)) := eSpec.subsingleton
      exact congrArg PrimeSpectrum.asIdeal
        (Subsingleton.elim _ ⟨RingHom.ker ((Scheme.ΓSpecIso (.of k₀)).hom.hom), RingHom.ker_isPrime _⟩)
    have hcom' : PrimeSpectrum.comap (y_α.toHom.appLE V ⊤ hy_top ≫ (Scheme.ΓSpecIso (.of k₀)).hom).hom
        (⊥ : PrimeSpectrum k₀) = hV.primeIdealOf ⟨b_α, hbV⟩ := by
      rw [← hcom]; apply PrimeSpectrum.ext; ext s
      simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]; rw [hspec_bot]; rfl
    rw [← hcom', happ_eq]; exact span_X_sub_C_ker eA α
  have hne_gen : b_α ≠ genericPoint D.toScheme := fun hgen => by
    have _ : IsDomain Γ(D.toScheme, V) := @MulEquiv.isDomain _ k₀[X] _ _ _ eA.toMulEquiv
    let _ : IrreducibleSpace D.toScheme := AlgebraicGeometry.irreducibleSpace_of_isIntegral D.toScheme
    let botPt : PrimeSpectrum Γ(D.toScheme, V) := ⟨⊥, Ideal.isPrime_bot⟩
    have hsp : hV.primeIdealOf ⟨b_α, hbV⟩ ⤳ botPt := by
      refine hV.fromSpec.isOpenEmbedding.specializes_iff.mp ?_
      have h1 : hV.fromSpec (hV.primeIdealOf ⟨b_α, hbV⟩) = b_α := hV.fromSpec_primeIdealOf ⟨b_α, hbV⟩
      exact (h1.trans hgen).symm ▸ genericPoint_specializes (hV.fromSpec botPt)
    have hmem_bot : ϖ₀ ∈ (⊥ : Ideal Γ(D.toScheme, V)) :=
      (PrimeSpectrum.le_iff_specializes (hV.primeIdealOf ⟨b_α, hbV⟩) botPt).mpr hsp
        (hprime_eq.symm ▸ (Ideal.subset_span rfl : ϖ₀ ∈ p_A))
    have h1 := congrArg (fun P : k₀[X] => P.coeff 1) (congrArg eA (Ideal.mem_bot.mp hmem_bot))
    simp [ϖ₀] at h1
  have hy_str : y_α.toHom ≫ D.str = 𝟙 (Spec (.of k₀)) := by
    change Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k₀) α).toRingHom) ≫ eV.inv ≫ V.ι ≫ D.str = _
    rw [← heV_over, Iso.inv_hom_id_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hid : (Polynomial.aeval (R := k₀) α).toRingHom.comp Polynomial.C = RingHom.id k₀ := by ext c; simp
    rw [hid, CommRingCat.ofHom_id, Spec.map_id]
  let _ : Algebra k₀ (D.toScheme.residueField b_α) := SimplyBranched.Deformation.smoothCurveResidueFieldAlgebra D b_α
  have hbij_res := SimplyBranched.Deformation.algebraMap_bijective_residueField_of_isAlgClosed D hne_gen
  let φ_y : D.toScheme.residueField b_α →+* k₀ := (D.toScheme.descResidueField (Scheme.stalkClosedPointTo (R := CommRingCat.of k₀) y_α.toHom)).hom
  have hfac_y : Spec.map (CommRingCat.ofHom φ_y) ≫ D.toScheme.fromSpecResidueField b_α = y_α.toHom :=
    D.toScheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k₀ y_α.toHom
  have hcomp_id : φ_y.comp (algebraMap k₀ (D.toScheme.residueField b_α)) = RingHom.id k₀ := by
    have hy_app := congrArg (fun f : Spec (.of k₀) ⟶ Spec (.of k₀) => (Scheme.ΓSpecIso (.of k₀)).inv ≫ f.appTop ≫ (Scheme.ΓSpecIso (.of k₀)).hom)
      ((congrArg (· ≫ D.str) hfac_y).trans hy_str)
    rw [Scheme.Hom.comp_appTop, SimplyBranched.Deformation.specMap_fromSpecResidueField_appTop] at hy_app
    simp only [Category.assoc, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id] at hy_app
    exact congrArg CommRingCat.Hom.hom hy_app
  have hbij_φ : Function.Bijective φ_y := (Function.Bijective.of_comp_iff φ_y hbij_res).mp <| by
    rw [show (φ_y ∘ algebraMap k₀ (D.toScheme.residueField b_α)) = id from by ext c; exact congrArg (fun f : k₀ →+* k₀ => f c) hcomp_id]; exact Function.bijective_id
  let e_res_iso := Scheme.Spec.mapIso (RingEquiv.ofBijective φ_y hbij_φ).toCommRingCatIso.op
  let iso_fib := (pullbackSymmetry π.toHom y_α.toHom) ≪≫ asIso (pullback.map y_α.toHom π.toHom (D.toScheme.fromSpecResidueField b_α) π.toHom
    e_res_iso.hom (𝟙 C.toScheme) (𝟙 D.toScheme) (by rw [Category.comp_id]; exact hfac_y.symm) (by simp))
  have hiso_fst : iso_fib.hom ≫ pullback.snd (D.toScheme.fromSpecResidueField b_α) π.toHom = pullback.fst π.toHom y_α.toHom :=
    (Category.assoc _ _ _).trans ((congrArg ((pullbackSymmetry π.toHom y_α.toHom).hom ≫ ·)
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _))).trans (pullbackSymmetry_hom_comp_snd π.toHom y_α.toHom))
  have hiso_inv_fst : iso_fib.inv ≫ pullback.fst π.toHom y_α.toHom = pullback.snd (D.toScheme.fromSpecResidueField b_α) π.toHom :=
    (congrArg (iso_fib.inv ≫ ·) hiso_fst.symm).trans (Iso.inv_hom_id_assoc iso_fib _)
  refine ⟨hbV, hprime_eq, hne_gen, fun a ha => ?_, fun r => ?_⟩
  · obtain ⟨x₀, hx₀, hx_uniq⟩ := (SimplyBranched.Deformation.stalk_fibre_equiv_quot_maximalIdeal π.toHom ha).1
    refine ⟨iso_fib.inv.base x₀, (congrArg (fun φ : _ ⟶ C.toScheme => φ.base x₀) hiso_inv_fst).trans hx₀,
      fun r hr => (congrArg (fun φ : geomFibre π.toHom y_α ⟶ geomFibre π.toHom y_α => φ.base r) iso_fib.hom_inv_id).symm.trans
        (congrArg iso_fib.inv.base (hx_uniq (iso_fib.hom.base r) ((congrArg (fun φ : _ ⟶ C.toScheme => φ.base r) hiso_fst).trans hr)))⟩
  · have ha : π.toHom.base ((pullback.fst π.toHom y_α.toHom).base r) = b_α := by
      have hc := congrArg (fun f : geomFibre π.toHom y_α ⟶ D.toScheme => f.base r) (pullback.condition (f := π.toHom) (g := y_α.toHom))
      change π.toHom.base ((pullback.fst π.toHom y_α.toHom).base r) = y_α.toHom.base ((pullback.snd π.toHom y_α.toHom).base r) at hc
      rwa [Subsingleton.elim ((pullback.snd π.toHom y_α.toHom).base r) (IsLocalRing.closedPoint k₀)] at hc
    refine ⟨ha, ?_⟩
    let a := (pullback.fst π.toHom y_α.toHom).base r
    have hx_eq : (pullback.snd (D.toScheme.fromSpecResidueField b_α) π.toHom).base (iso_fib.hom r) = a := congrArg (fun φ : _ ⟶ C.toScheme => φ.base r) hiso_fst
    obtain ⟨e_st, he_st⟩ := (SimplyBranched.Deformation.stalk_fibre_equiv_quot_maximalIdeal π.toHom ha).2 (iso_fib.hom r) hx_eq
    have _ : IsIso (iso_fib.hom.stalkMap r) := ((AlgebraicGeometry.isIso_iff_isIso_stalkMap iso_fib.hom).mp inferInstance).2 r
    let e_iso_st : (geomFibre π.toHom y_α).presheaf.stalk r ≃+* (pullback (D.toScheme.fromSpecResidueField b_α) π.toHom).presheaf.stalk (iso_fib.hom r) :=
      (asIso (iso_fib.hom.stalkMap r)).commRingCatIsoToRingEquiv.symm
    refine ⟨e_iso_st.trans e_st, fun c => ?_⟩
    let c₀ : Γ(C.toScheme, ⊤) := C.str.appTop ((Scheme.ΓSpecIso (.of k₀)).inv c)
    have hsnd_eq : pullback.snd π.toHom y_α.toHom = pullback.fst π.toHom y_α.toHom ≫ C.str := by
      rw [← Category.comp_id (pullback.snd _ _), ← hy_str, ← Category.assoc, ← pullback.condition, Category.assoc, π.over]
    have hgerm_left : e_iso_st.symm ((pullback.snd (D.toScheme.fromSpecResidueField b_α) π.toHom).stalkMap (iso_fib.hom r)
        ((C.toScheme.presheaf.stalkCongr (.of_eq hx_eq)).inv ((C.toScheme.presheaf.germ ⊤ a trivial).hom c₀))) = (let _ := geomFibreStalkAlgebra π.toHom y_α r; algebraMap k₀ _ c) := by
      have h1 : C.toScheme.presheaf.germ ⊤ a trivial ≫ (C.toScheme.presheaf.stalkCongr (.of_eq hx_eq)).inv =
          C.toScheme.presheaf.germ ⊤ ((pullback.snd (D.toScheme.fromSpecResidueField b_α) π.toHom).base (iso_fib.hom r)) trivial :=
        (congrArg (C.toScheme.presheaf.germ ⊤ a trivial ≫ ·) (TopCat.Presheaf.stalkCongr_inv C.toScheme.presheaf (.of_eq hx_eq))).trans
          (C.toScheme.presheaf.germ_stalkSpecializes (U := ⊤) trivial (Inseparable.of_eq hx_eq).specializes)
      have h2 : C.toScheme.presheaf.germ ⊤ ((pullback.snd (D.toScheme.fromSpecResidueField b_α) π.toHom).base (iso_fib.hom r)) trivial ≫
          (pullback.snd (D.toScheme.fromSpecResidueField b_α) π.toHom).stalkMap (iso_fib.hom r) =
          (pullback.snd (D.toScheme.fromSpecResidueField b_α) π.toHom).appTop ≫
            (pullback (D.toScheme.fromSpecResidueField b_α) π.toHom).presheaf.germ ⊤ (iso_fib.hom r) trivial :=
        Scheme.Hom.germ_stalkMap (pullback.snd (D.toScheme.fromSpecResidueField b_α) π.toHom) ⊤ (iso_fib.hom r) trivial
      have h3 : (pullback (D.toScheme.fromSpecResidueField b_α) π.toHom).presheaf.germ ⊤ (iso_fib.hom r) trivial ≫ iso_fib.hom.stalkMap r =
          iso_fib.hom.appTop ≫ (geomFibre π.toHom y_α).presheaf.germ ⊤ r trivial := Scheme.Hom.germ_stalkMap iso_fib.hom ⊤ r trivial
      have hm : C.toScheme.presheaf.germ ⊤ a trivial ≫ (C.toScheme.presheaf.stalkCongr (.of_eq hx_eq)).inv ≫
          (pullback.snd (D.toScheme.fromSpecResidueField b_α) π.toHom).stalkMap (iso_fib.hom r) ≫ iso_fib.hom.stalkMap r =
          (pullback.fst π.toHom y_α.toHom).appTop ≫ (geomFibre π.toHom y_α).presheaf.germ ⊤ r trivial :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h3).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
            ((Scheme.Hom.comp_appTop iso_fib.hom _).symm.trans (congrArg Scheme.Hom.appTop hiso_fst)))))))))
      exact (ConcreteCategory.congr_hom hm c₀).trans (congrArg ((geomFibre π.toHom y_α).presheaf.germ ⊤ r trivial).hom
        (ConcreteCategory.congr_hom ((Scheme.Hom.comp_appTop (pullback.fst π.toHom y_α.toHom) C.str).symm.trans
          (congrArg Scheme.Hom.appTop hsnd_eq.symm)) ((Scheme.ΓSpecIso (.of k₀)).inv.hom c)))
    have hc₀_eq : (let _ := SimplyBranched.Deformation.smoothCurveStalkAlgebra C a; algebraMap k₀ _ c) = (C.toScheme.presheaf.germ ⊤ a trivial).hom c₀ :=
      congrArg (fun φ : Γ(Spec (.of k₀), ⊤) ⟶ Γ(C.toScheme, ⊤) =>
        (C.toScheme.presheaf.germ ⊤ a trivial).hom (φ.hom ((Scheme.ΓSpecIso (.of k₀)).inv.hom c)))
        (Scheme.Hom.appLE_eq_app C.str (U := ⊤))
    rw [hc₀_eq]
    change e_st (e_iso_st (let _ := geomFibreStalkAlgebra π.toHom y_α r; algebraMap k₀ _ c)) = _
    rw [← hgerm_left, e_iso_st.apply_symm_apply]; exact he_st ((C.toScheme.presheaf.germ ⊤ a trivial).hom c₀)

private lemma isLocalization_atPrime_stalk_of_loc {A B B_loc R_C : Type u}
    [CommRing A] [CommRing B] [CommRing B_loc] [CommRing R_C]
    [Algebra A B] [Algebra A B_loc] [Algebra B B_loc] [IsScalarTower A B B_loc]
    [Algebra B R_C] {p_A : Ideal A} [hp : p_A.IsPrime]
    [IsLocalization (Algebra.algebraMapSubmonoid B p_A.primeCompl) B_loc]
    {m : Ideal B} (hm : m.IsPrime) (hm_over : m.comap (algebraMap A B) = p_A)
    [IsLocalization.AtPrime R_C m] :
    let q : Ideal B_loc := Ideal.map (algebraMap B B_loc) m
    have hdisj : Disjoint (Algebra.algebraMapSubmonoid B p_A.primeCompl : Set B) (m : Set B) :=
      Set.disjoint_left.mpr fun _ ⟨_, hs, hsq⟩ hsm => hs (hm_over ▸ Ideal.mem_comap.mpr (hsq ▸ hsm))
    have _ : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ B_loc m hm hdisj
    have hle : Algebra.algebraMapSubmonoid B p_A.primeCompl ≤ m.primeCompl :=
      fun _ ⟨_, hs, hsq⟩ h => hs (hm_over ▸ Ideal.mem_comap.mpr (hsq ▸ h))
    let _ : Algebra B_loc R_C := IsLocalization.localizationAlgebraOfSubmonoidLe B_loc R_C _ _ hle
    IsScalarTower B B_loc R_C ∧ IsLocalization.AtPrime R_C q := by
  intro q hdisj _ hle _
  have htower : IsScalarTower B B_loc R_C := IsLocalization.localization_isScalarTower_of_submonoid_le B_loc R_C _ _ hle
  have _ : IsLocalization (m.primeCompl.map (algebraMap B B_loc)) R_C := IsLocalization.isLocalization_of_submonoid_le B_loc R_C (Algebra.algebraMapSubmonoid B p_A.primeCompl) m.primeCompl hle
  have hsub : m.primeCompl.map (algebraMap B B_loc) ≤ q.primeCompl := by
    rintro _ ⟨t, ht, rfl⟩ hmem
    have hcom := IsLocalization.under_map_of_isPrime_disjoint (Algebra.algebraMapSubmonoid B p_A.primeCompl) B_loc hm hdisj
    exact ht (by rw [← hcom]; exact hmem)
  refine ⟨htower, IsLocalization.isLocalization_of_is_exists_mul_mem (R := B_loc) (S := R_C)
    (m.primeCompl.map (algebraMap B B_loc)) q.primeCompl hsub fun ⟨z, hz⟩ => ?_⟩
  obtain ⟨⟨b, ⟨_, s, hs, rfl⟩⟩, hbz⟩ := IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid B p_A.primeCompl) z; dsimp only at hbz
  refine ⟨algebraMap B B_loc (algebraMap A B s), b, fun hbm => hz (by rw [← hbz, IsLocalization.mk'_eq_mul_mk'_one]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hbm)),
    by dsimp only; rw [← hbz]; exact (IsLocalization.mk'_spec' B_loc b (⟨algebraMap A B s, ⟨s, hs, rfl⟩⟩ : Algebra.algebraMapSubmonoid B p_A.primeCompl)).symm⟩

private lemma dvr_atPrime_of_polyEquiv {k₀ A : Type u} [Field k₀] [CommRing A] [Algebra k₀ A]
    (eA : A ≃ₐ[k₀] k₀[X]) (α : k₀) (hp : (Ideal.span {eA.symm (Polynomial.X - Polynomial.C α)}).IsPrime) :
    let ϖ₀ : A := eA.symm (Polynomial.X - Polynomial.C α); let p_A : Ideal A := Ideal.span {ϖ₀}
    let _ : p_A.IsPrime := hp; let A_loc := Localization.AtPrime p_A; let ϖ_A : A_loc := algebraMap A A_loc ϖ₀
    let _ : IsDomain A := Function.Injective.isDomain eA.toRingHom eA.injective
    IsDiscreteValuationRing A_loc ∧ Function.Surjective (IsLocalRing.ResidueField.map (algebraMap k₀ A_loc)) ∧
      Irreducible ϖ_A ∧ (∀ ω : Ω[A_loc ⁄ k₀], ∃ r : A_loc, ω = r • KaehlerDifferential.D k₀ A_loc ϖ_A) := by
  intro ϖ₀ p_A _ A_loc ϖ_A _
  have hirr_ϖ₀ : Irreducible ϖ₀ := algEquiv_irreducible eA (Polynomial.irreducible_X_sub_C α)
  have _ : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective eA.symm.toRingHom eA.symm.surjective
  have _ : IsDedekindDomain A := inferInstance
  have hdvr : IsDiscreteValuationRing A_loc := @IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A _ _ p_A
    (fun hbot => hirr_ϖ₀.ne_zero (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl))) hp A_loc _ _ _ _
  have hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap k₀ A_loc)) := fun z => by
    obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective p_A.primeCompl w
    have hcs : Polynomial.eval α (eA s) ≠ 0 := fun h0 => hs (by
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0; exact Ideal.mem_span_singleton.mpr ⟨eA.symm q, eA.injective (by simp [hq, ϖ₀])⟩)
    let c : k₀ := Polynomial.eval α (eA a) / Polynomial.eval α (eA s)
    have hdiff : a - algebraMap k₀ A c * s ∈ p_A := by
      have hev : Polynomial.eval α (eA (a - algebraMap k₀ A c * s)) = 0 := by
        rw [map_sub, map_mul, AlgEquiv.commutes, Polynomial.algebraMap_eq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        dsimp only [c]; field_simp [hcs]; ring
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hev; exact Ideal.mem_span_singleton.mpr ⟨eA.symm q, eA.injective (by simp [hq, ϖ₀])⟩
    have hmk_eq : IsLocalization.mk' A_loc a ⟨s, hs⟩ - algebraMap k₀ A_loc c = IsLocalization.mk' A_loc (a - algebraMap k₀ A c * s) ⟨s, hs⟩ := by
      apply (IsLocalization.map_units A_loc ⟨s, hs⟩).mul_left_injective; dsimp only
      rw [sub_mul, IsLocalization.mk'_spec, IsLocalization.mk'_spec, IsScalarTower.algebraMap_apply k₀ A A_loc, ← map_mul, ← map_sub]
    refine ⟨IsLocalRing.residue k₀ c, ?_⟩
    rw [IsLocalRing.ResidueField.map_residue, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ← neg_sub, (IsLocalRing.maximalIdeal A_loc).neg_mem_iff, hmk_eq, ← IsLocalization.AtPrime.map_eq_maximalIdeal p_A A_loc, IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hdiff)
  have hirr_A : Irreducible ϖ_A := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← IsLocalization.AtPrime.map_eq_maximalIdeal p_A A_loc, Ideal.map_span, Set.image_singleton]
  have hgen_loc : ∀ ω : Ω[A_loc ⁄ k₀], ∃ r : A_loc, ω = r • KaehlerDifferential.D k₀ A_loc ϖ_A := by
    have hgen_A := kaehler_algEquiv_poly_gen eA α; have _ : Algebra.FormallyEtale A A_loc := Algebra.FormallyEtale.of_isLocalization p_A.primeCompl
    let e_loc_A := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k₀ A A_loc
    intro ω; obtain ⟨z, rfl⟩ := e_loc_A.surjective ω
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => obtain ⟨rx, hrx⟩ := hx; obtain ⟨ry, hry⟩ := hy; exact ⟨rx + ry, by rw [map_add, hrx, hry, add_smul]⟩
    | tmul r ω₀ =>
      obtain ⟨a, rfl⟩ := hgen_A ω₀; refine ⟨r * algebraMap A A_loc a, ?_⟩
      rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul A_loc a (r ⊗ₜ _), LinearEquiv.map_smul,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, smul_smul, mul_comm]
  exact ⟨hdvr, hres, hirr_A, hgen_loc⟩

private lemma artinian_quot_decomp {k₀ A_loc B_loc : Type u} [Field k₀] [CommRing A_loc]
    [CommRing B_loc] [Algebra k₀ A_loc] [Algebra A_loc B_loc] [Algebra k₀ B_loc]
    [IsScalarTower k₀ A_loc B_loc] [Module.Finite A_loc B_loc] [IsDomain A_loc]
    [IsDiscreteValuationRing A_loc] [FiniteDimensional k₀ Ω[B_loc ⁄ A_loc]] {ϖ_A : A_loc}
    (hirr_ϖ_A : Irreducible ϖ_A)
    (hres_A_loc : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap k₀ A_loc)))
    {N : ℕ} (hN1 : 1 ≤ N)
    (hN_B : ∀ ω : Ω[B_loc ⁄ A_loc], (algebraMap A_loc B_loc ϖ_A ^ N) • ω = 0) :
    let I_N : Ideal B_loc := Ideal.span {algebraMap A_loc B_loc ϖ_A ^ N}; let Q := B_loc ⧸ I_N
    ∃ (P : MaximalSpectrum Q → Submodule B_loc Ω[B_loc ⁄ A_loc]),
      (∀ [Fintype (MaximalSpectrum Q)],
        Module.finrank k₀ Ω[B_loc ⁄ A_loc] = ∑ i : MaximalSpectrum Q, Module.finrank k₀ (P i)) ∧
      ∀ i : MaximalSpectrum Q, ∃ ι_B : Ω[B_loc ⁄ A_loc] →ₗ[B_loc] P i,
        IsLocalizedModule (i.asIdeal.comap (Ideal.Quotient.mk I_N)).primeCompl ι_B := by
  classical
  intro I_N Q
  let _ : Algebra k₀ Q := Ideal.Quotient.algebra k₀; let _ : Algebra A_loc Q := Ideal.Quotient.algebra A_loc
  have _ : IsScalarTower k₀ A_loc Q := inferInstance
  let _ : SMul Q Ω[B_loc ⁄ A_loc] :=
    { smul := fun q ω => Quotient.liftOn' q (fun b => b • ω) fun b₁ b₂ h => by
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def I_N).mp h)
        exact sub_eq_zero.mp (by rw [← sub_smul, hc, mul_comm, mul_smul, hN_B, smul_zero]) }
  let _ : Module Q Ω[B_loc ⁄ A_loc] :=
    { smul := (· • ·), one_smul := one_smul B_loc, zero_smul := zero_smul B_loc
      mul_smul := fun q₁ q₂ ω => by obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁; obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂; exact mul_smul b₁ b₂ ω
      smul_zero := fun q => by obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q; exact smul_zero b
      smul_add := fun q ω₁ ω₂ => by obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q; exact smul_add b ω₁ ω₂
      add_smul := fun q₁ q₂ ω => by obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁; obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂; exact add_smul b₁ b₂ ω }
  have _ : IsScalarTower k₀ Q Ω[B_loc ⁄ A_loc] := ⟨fun c q ω => by obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q; change (c • b) • ω = c • (b • ω); rw [smul_assoc]⟩
  have _ : Module.Finite A_loc Q := Module.Finite.quotient A_loc I_N
  let I_A : Ideal A_loc := Ideal.span {ϖ_A ^ N}
  let _ : Algebra (A_loc ⧸ I_A) Q :=
    (Ideal.Quotient.lift I_A ((Ideal.Quotient.mkₐ A_loc I_N).toRingHom.comp (algebraMap A_loc B_loc)) fun _ ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha; exact Ideal.Quotient.eq_zero_iff_mem.mpr <| by
        change algebraMap A_loc B_loc (ϖ_A ^ N * c) ∈ I_N; rw [map_mul, map_pow]; exact I_N.mul_mem_right _ (Ideal.subset_span rfl)).toAlgebra
  have _ : IsScalarTower A_loc (A_loc ⧸ I_A) Q := ⟨fun a q₁ q₂ => by
    obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    change Ideal.Quotient.mk I_N (algebraMap A_loc B_loc (a * a₁)) * Ideal.Quotient.mk I_N b = Ideal.Quotient.mk I_N (a • (algebraMap A_loc B_loc a₁ * b))
    rw [map_mul, ← map_mul (Ideal.Quotient.mk I_N), Algebra.smul_def, mul_assoc]⟩
  have _ : IsScalarTower k₀ (A_loc ⧸ I_A) Q := ⟨fun c q₁ q₂ => by
    obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    change Ideal.Quotient.mk I_N (algebraMap A_loc B_loc (c • a₁)) * Ideal.Quotient.mk I_N b =
      c • (Ideal.Quotient.mk I_N (algebraMap A_loc B_loc a₁) * Ideal.Quotient.mk I_N b)
    rw [Algebra.smul_def (R := k₀) c a₁, map_mul, ← IsScalarTower.algebraMap_apply k₀ A_loc B_loc, map_mul (Ideal.Quotient.mk I_N), mul_assoc]
    exact (Algebra.smul_def (R := k₀) (A := Q) c _).symm⟩
  have _ : Module.Finite (A_loc ⧸ I_A) Q := Module.Finite.of_restrictScalars_finite A_loc (A_loc ⧸ I_A) Q
  have hfin_IA : Module.finrank k₀ (A_loc ⧸ I_A) = N := SimplyBranched.Deformation.finrank_quot_pow_uniformizer_eq hirr_ϖ_A hres_A_loc N
  have _ : Module.Free k₀ (A_loc ⧸ I_A) := Module.Free.of_divisionRing k₀ (A_loc ⧸ I_A)
  have _ : FiniteDimensional k₀ (A_loc ⧸ I_A) := Module.finite_of_finrank_pos (by rw [hfin_IA]; omega)
  have _ : FiniteDimensional k₀ Q := Module.Finite.trans (A_loc ⧸ I_A) Q
  have _ : IsArtinianRing Q := isArtinian_of_tower k₀ inferInstance
  let _ : Fintype (MaximalSpectrum Q) := Fintype.ofFinite _
  obtain ⟨m_nil, hm_nil⟩ := IsArtinianRing.isNilpotent_nilradical (R := Q); let n_nil := m_nil + 1
  have hk : nilradical Q ^ n_nil = ⊥ := by rw [pow_succ, hm_nil, zero_mul]; rfl
  let e_Q : Q ≃ₐ[Q] ∀ i : MaximalSpectrum Q, Q ⧸ i.asIdeal ^ n_nil :=
    (AlgEquiv.quotientBot Q Q).symm.trans <| (Ideal.quotientEquivAlgOfEq Q hk.symm).trans (IsArtinianRing.quotNilradicalPowEquivPi Q n_nil)
  let e_i (i : MaximalSpectrum Q) : Q := e_Q.symm (Pi.single i 1)
  have he_Q_apply (q : Q) (i : MaximalSpectrum Q) : e_Q q i = Ideal.Quotient.mk (i.asIdeal ^ n_nil) q := congrFun (e_Q.commutes q) i
  have he_i_not_mem (i : MaximalSpectrum Q) : e_i i ∉ i.asIdeal := fun hmem => by
    have hpow : Ideal.Quotient.mk (i.asIdeal ^ n_nil) (e_i i ^ n_nil) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hmem n_nil)
    have h1 : e_Q (e_i i ^ n_nil) i = 1 := by rw [map_pow]; change (e_Q (e_i i) i) ^ n_nil = 1; rw [e_Q.apply_symm_apply]; simp
    rw [he_Q_apply, hpow] at h1
    exact i.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr <| Ideal.pow_le_self (Nat.succ_ne_zero m_nil) (Ideal.Quotient.eq_zero_iff_mem.mp h1.symm))
  let P_i (i : MaximalSpectrum Q) : Submodule B_loc Ω[B_loc ⁄ A_loc] :=
    { carrier := { ω | ∃ ω₀ : Ω[B_loc ⁄ A_loc], e_i i • ω₀ = ω }, zero_mem' := ⟨0, smul_zero _⟩
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [smul_add, ha, hb]⟩
      smul_mem' := fun b _ ⟨a, ha⟩ => ⟨b • a, by rw [← ha]; change e_i i • (Ideal.Quotient.mk I_N b • a) = Ideal.Quotient.mk I_N b • (e_i i • a); rw [← mul_smul, ← mul_smul, mul_comm]⟩ }
  let e_prod : Ω[B_loc ⁄ A_loc] ≃ₗ[k₀] (∀ i : MaximalSpectrum Q, P_i i) :=
    { toFun := fun ω i => ⟨e_i i • ω, ω, rfl⟩, invFun := fun v => ∑ i : MaximalSpectrum Q, (v i).1
      left_inv := fun ω => by
        have hsum1 : ∑ i : MaximalSpectrum Q, e_i i = 1 := e_Q.injective (by ext j; rw [map_sum, map_one]; simp [e_i])
        change (∑ i, e_i i • ω) = ω; rw [← Finset.sum_smul, hsum1, one_smul]
      right_inv := fun v => by
        ext j; change e_i j • (∑ i : MaximalSpectrum Q, (v i).1) = (v j).1; rw [Finset.smul_sum, Finset.sum_eq_single j]
        · obtain ⟨w, hw⟩ := (v j).2; rw [← hw, ← mul_smul]
          have hid : e_i j * e_i j = e_i j := e_Q.injective (by
            ext l; rw [map_mul, e_Q.apply_symm_apply]; by_cases hl : l = j
            · subst hl; simp
            · simp [hl])
          rw [hid]
        · intro i _ hij; obtain ⟨w, hw⟩ := (v i).2; rw [← hw, ← mul_smul]
          have h0 : e_i j * e_i i = 0 := e_Q.injective (by
            ext l; rw [map_mul, e_Q.apply_symm_apply, e_Q.apply_symm_apply]; by_cases hl : l = j
            · subst hl; simp [Ne.symm hij]
            · simp [hl])
          rw [h0, zero_smul]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      map_add' := fun ω₁ ω₂ => by ext i; exact smul_add (e_i i) ω₁ ω₂
      map_smul' := fun c ω => by ext i; exact smul_comm (e_i i) c ω }
  have _ (i : MaximalSpectrum Q) : FiniteDimensional k₀ (P_i i) :=
    FiniteDimensional.of_injective ((P_i i).subtype.restrictScalars k₀) Subtype.val_injective
  refine ⟨P_i, ?_, fun i => ?_⟩
  · intro _; convert (e_prod.finrank_eq.trans (Module.finrank_pi_fintype k₀))
  · let ι_B : Ω[B_loc ⁄ A_loc] →ₗ[B_loc] P_i i :=
      { toFun := fun ω => ⟨e_i i • ω, ω, rfl⟩, map_add' := fun _ _ => Subtype.ext (smul_add _ _ _)
        map_smul' := fun b ω => Subtype.ext <| by change e_i i • (Ideal.Quotient.mk I_N b • ω) = Ideal.Quotient.mk I_N b • (e_i i • ω); rw [← mul_smul, ← mul_smul, mul_comm] }
    refine ⟨ι_B, {
      map_units := fun s => by
        obtain ⟨u, i_k, hi_k, hu⟩ := Ideal.IsMaximal.exists_inv_pow i.asIdeal s.2 n_nil
        obtain ⟨u_B, hu_B⟩ := Ideal.Quotient.mk_surjective u
        have hid : (u * Ideal.Quotient.mk I_N s.1) * e_i i = e_i i := e_Q.injective <| by
          ext j; change e_Q (u * Ideal.Quotient.mk I_N s.1) j * e_Q (e_i i) j = e_Q (e_i i) j
          rw [e_Q.apply_symm_apply]; by_cases hj : j = i
          · subst hj; rw [Pi.single_eq_same, mul_one, he_Q_apply,
              show u * Ideal.Quotient.mk I_N s.1 = 1 - i_k by linear_combination hu,
              map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hi_k, sub_zero]
          · rw [Pi.single_eq_of_ne hj, mul_zero]
        have hinv : ∀ y : P_i i, s.1 • (u_B • y) = y ∧ u_B • (s.1 • y) = y := fun y => by
          obtain ⟨y_val, ω, hy⟩ := y; refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
          · change Ideal.Quotient.mk I_N s.1 • (Ideal.Quotient.mk I_N u_B • y_val) = y_val
            rw [← hy, hu_B, ← mul_smul, mul_comm (Ideal.Quotient.mk I_N s.1) u, ← mul_smul, hid]
          · change Ideal.Quotient.mk I_N u_B • (Ideal.Quotient.mk I_N s.1 • y_val) = y_val
            rw [← hy, hu_B, ← mul_smul, ← mul_smul, hid]
        exact ⟨⟨algebraMap B_loc (Module.End B_loc (P_i i)) s.1, algebraMap B_loc (Module.End B_loc (P_i i)) u_B,
          LinearMap.ext fun y => (hinv y).1, LinearMap.ext fun y => (hinv y).2⟩, rfl⟩
      surj := fun y => ⟨⟨y.2.choose, 1⟩, by rw [one_smul]; exact Subtype.ext y.2.choose_spec.symm⟩
      exists_of_eq := fun h => by
        obtain ⟨e_B, he_B⟩ := Ideal.Quotient.mk_surjective (e_i i)
        refine ⟨⟨e_B, fun hq => he_i_not_mem i (he_B ▸ hq)⟩, ?_⟩
        rw [Submonoid.smul_def, Submonoid.smul_def]; dsimp only
        have h' : e_i i • _ = e_i i • _ := congrArg Subtype.val h; rw [← he_B] at h'; exact h' }⟩

private lemma fibre_pt_kaehler_finrank_eq {k₀ : Type u} [Field k₀] [CharZero k₀] [IsAlgClosed k₀]
    {C D : SmoothCurve k₀} (π : CurveCover k₀ C D) {V : D.toScheme.Opens} (hV : IsAffineOpen V)
    (eV : V.toScheme ≅ Spec (.of k₀[X]))
    (heV_over : eV.hom ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = V.ι ≫ D.str) (α : k₀)
    (r : π.fibrePts ⟨k₀, Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k₀) α).toRingHom) ≫ eV.inv ≫ V.ι⟩) :
    let _ : Algebra k₀ Γ(D.toScheme, V) := SimplyBranched.Padic.chartAlg D.str V
    let W := π.toHom ⁻¹ᵁ V; let _ : Algebra k₀ Γ(C.toScheme, W) := SimplyBranched.Padic.chartAlg C.str W
    let _ : Algebra Γ(D.toScheme, V) Γ(C.toScheme, W) := (π.toHom.appLE V W le_rfl).hom.toAlgebra
    have _ := chartAlg_isScalarTower π.toHom π.over (le_rfl : W ≤ π.toHom ⁻¹ᵁ V)
    let eA := algEquivOfOpensIsoSpecOver D.str V eV heV_over
    let p_A : Ideal Γ(D.toScheme, V) := Ideal.span {eA.symm (Polynomial.X - Polynomial.C α)}
    let _ : p_A.IsPrime := span_X_sub_C_isPrime eA α
    let A_loc := Localization.AtPrime p_A; let B_loc := Localization (Algebra.algebraMapSubmonoid Γ(C.toScheme, W) p_A.primeCompl)
    let y_α : GeomPoint D.toScheme := ⟨k₀, Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k₀) α).toRingHom) ≫ eV.inv ≫ V.ι⟩
    let b_α := y_α.toHom.base (IsLocalRing.closedPoint k₀)
    ∀ (hbV : b_α ∈ V) (_hprime_b : (hV.primeIdealOf ⟨b_α, hbV⟩).asIdeal = p_A) (_hb_ne_gen : b_α ≠ genericPoint D.toScheme)
      (ha : π.toHom.base ((pullback.fst π.toHom y_α.toHom).base r) = b_α)
      (_hstalk : ∃ eSt : (geomFibre π.toHom y_α).presheaf.stalk r ≃+* (C.toScheme.presheaf.stalk ((pullback.fst π.toHom y_α.toHom).base r)) ⧸
          (IsLocalRing.maximalIdeal (D.toScheme.presheaf.stalk b_α)).map
            ((D.toScheme.presheaf.stalkCongr (.of_eq (
              ((congrArg (fun f : geomFibre π.toHom y_α ⟶ D.toScheme => f.base r)
                (pullback.condition (f := π.toHom) (g := y_α.toHom))).trans
                (congrArg y_α.toHom.base (Subsingleton.elim _ _))).symm))).hom ≫ π.toHom.stalkMap ((pullback.fst π.toHom y_α.toHom).base r)).hom,
        ∀ c : k₀, eSt ((let _ := geomFibreStalkAlgebra π.toHom y_α r; algebraMap k₀ _ c)) =
          Ideal.Quotient.mk _ ((let _ := SimplyBranched.Deformation.smoothCurveStalkAlgebra C ((pullback.fst π.toHom y_α.toHom).base r); algebraMap k₀ _ c)))
      (q_r : Ideal B_loc) [q_r.IsPrime]
      (_hq_eq : q_r = Ideal.map (algebraMap Γ(C.toScheme, W) B_loc)
        ((hV.preimage π.toHom).primeIdealOf ⟨(pullback.fst π.toHom y_α.toHom).base r, by change π.toHom.base _ ∈ V; rw [ha]; exact hbV⟩).asIdeal)
      (P_r : Submodule B_loc Ω[B_loc ⁄ A_loc]) (ι_B : Ω[B_loc ⁄ A_loc] →ₗ[B_loc] P_r),
      IsLocalizedModule q_r.primeCompl ι_B → Module.finrank k₀ P_r = π.ramificationIdx y_α r - 1 := by
  intro _ W _ _ _ eA p_A hp_prime A_loc B_loc y_α b_α hbV hprime_b hb_ne_gen ha hstalk q_r hq_prime hq_eq P_r ι_B hloc_P'
  let A := Γ(D.toScheme, V); let B := Γ(C.toScheme, W); let ϖ₀ : A := eA.symm (Polynomial.X - Polynomial.C α)
  let ϖ_A : A_loc := algebraMap A A_loc ϖ₀; have hW_aff : IsAffineOpen W := hV.preimage π.toHom
  have hirr_ϖ₀ : Irreducible ϖ₀ := algEquiv_irreducible eA (Polynomial.irreducible_X_sub_C α)
  have _ : IsDomain A := Function.Injective.isDomain eA.toRingHom eA.injective
  obtain ⟨_, _, hirr_ϖ_A, hgen_A_loc⟩ := dvr_atPrime_of_polyEquiv eA α hp_prime
  have _ : IsScalarTower k₀ A_loc B_loc := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k₀ A B_loc, IsScalarTower.algebraMap_apply A A_loc B_loc, ← IsScalarTower.algebraMap_apply k₀ A A_loc]
  have _ : Module.Finite A B := RingHom.finite_algebraMap.mp (by
    change (π.toHom.appLE V W le_rfl).hom.Finite
    exact (congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_eq_app π.toHom (U := V))).symm ▸ π.toHom.finite_app V hV)
  let a := (pullback.fst π.toHom y_α.toHom).base r
  have haW : a ∈ W := by change π.toHom.base a ∈ V; rw [ha]; exact hbV
  let m_r : Ideal B := (hW_aff.primeIdealOf ⟨a, haW⟩).asIdeal; have hm_p : m_r.IsPrime := PrimeSpectrum.isPrime _
  have hm_over : m_r.comap (algebraMap A B) = p_A :=
    (congrArg PrimeSpectrum.asIdeal (SimplyBranched.Deformation.comap_primeIdealOf_eq_of_appLE π.toHom hV hW_aff le_rfl a haW)).trans
      ((congrArg (PrimeSpectrum.asIdeal ∘ hV.primeIdealOf) (Subtype.ext ha)).trans hprime_b)
  have ha_ne_gen : a ≠ genericPoint C.toScheme := SimplyBranched.Deformation.curveCover_preimage_ne_genericPoint π (ha ▸ hb_ne_gen)
  let R_C := C.toScheme.presheaf.stalk a; let _ : Algebra B R_C := C.toScheme.presheaf.algebra_section_stalk ⟨a, haW⟩
  have _ : IsLocalization.AtPrime R_C m_r := hW_aff.isLocalization_stalk ⟨a, haW⟩
  let hle : Algebra.algebraMapSubmonoid B p_A.primeCompl ≤ m_r.primeCompl := fun _ ⟨s, hs, hsq⟩ => hsq ▸ fun h => hs (by rw [← hm_over]; exact h)
  let _ : Algebra B_loc R_C := IsLocalization.localizationAlgebraOfSubmonoidLe B_loc R_C _ _ hle
  have ⟨_, hloc_map⟩ := isLocalization_atPrime_stalk_of_loc (B_loc := B_loc) hm_p hm_over (R_C := R_C)
  have _ : IsLocalization.AtPrime R_C q_r := by convert hloc_map using 1
  let _ : Algebra A_loc R_C := ((algebraMap B_loc R_C).comp (algebraMap A_loc B_loc)).toAlgebra
  let _ : Algebra k₀ R_C := ((algebraMap B_loc R_C).comp (algebraMap k₀ B_loc)).toAlgebra
  have _ : IsScalarTower A_loc B_loc R_C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower k₀ B_loc R_C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower k₀ A_loc R_C := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap B_loc R_C (algebraMap k₀ B_loc c) = algebraMap B_loc R_C (algebraMap A_loc B_loc (algebraMap k₀ A_loc c)); rw [← IsScalarTower.algebraMap_apply k₀ A_loc B_loc]
  have _ : IsScalarTower k₀ B R_C := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap B_loc R_C (algebraMap k₀ B_loc c) = algebraMap B R_C (algebraMap k₀ B c)
    rw [IsScalarTower.algebraMap_apply k₀ B B_loc, ← IsScalarTower.algebraMap_apply B B_loc R_C]
  have _ : IsLocalizedModule q_r.primeCompl (KaehlerDifferential.map A_loc A_loc B_loc R_C) := KaehlerDifferential.isLocalizedModule_map A_loc B_loc R_C q_r.primeCompl
  let e_P : P_r ≃ₗ[k₀] Ω[R_C ⁄ A_loc] := ((IsLocalizedModule.iso q_r.primeCompl ι_B).symm.trans
    (IsLocalizedModule.iso q_r.primeCompl (KaehlerDifferential.map A_loc A_loc B_loc R_C))).restrictScalars k₀
  rw [e_P.finrank_eq]
  have _ : IsDiscreteValuationRing R_C := SimplyBranched.Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint C ha_ne_gen
  have halg_Ω : ∀ c : k₀, algebraMap k₀ R_C c = (let _ := SimplyBranched.Deformation.smoothCurveStalkAlgebra C a; algebraMap k₀ R_C c) := fun c => by
    rw [IsScalarTower.algebraMap_apply k₀ B R_C]
    have hres_germ : C.str.appLE ⊤ W le_top ≫ C.toScheme.presheaf.germ W a haW =
        C.str.appLE ⊤ ⊤ le_top ≫ C.toScheme.presheaf.Γgerm a := by
      dsimp only [TopCat.Presheaf.Γgerm]; simp only [Scheme.Hom.appLE, Category.assoc, C.toScheme.presheaf.germ_res]
      exact congrArg (C.str.app ⊤ ≫ ·) (C.toScheme.presheaf.germ_res (homOfLE (Scheme.Hom.preimage_top C.str).ge) a trivial).symm
    exact ConcreteCategory.congr_hom hres_germ ((Scheme.ΓSpecIso (.of k₀)).inv.hom c)
  have hres_C : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap k₀ R_C)) := fun z => by
    obtain ⟨c, hc⟩ := (SimplyBranched.Deformation.algebraMap_bijective_residueField_of_isAlgClosed C ha_ne_gen).2 z
    refine ⟨IsLocalRing.residue k₀ c, ?_⟩
    rw [← hc, IsLocalRing.ResidueField.map_residue, halg_Ω c]
    exact congrArg (fun φ : Γ(Spec (.of k₀), ⊤) ⟶ Γ(C.toScheme, ⊤) =>
      IsLocalRing.residue R_C ((C.toScheme.presheaf.Γgerm a).hom (φ.hom ((Scheme.ΓSpecIso (.of k₀)).inv.hom c))))
      (Scheme.Hom.appLE_eq_app C.str (U := ⊤))
  have _ : IsDomain B := @IsIntegral.component_integral C.toScheme (SimplyBranched.smoothCurve_isIntegral C) W ⟨⟨a, haW⟩⟩
  have hm_le : m_r.primeCompl ≤ nonZeroDivisors B := fun _ hx => mem_nonZeroDivisors_of_ne_zero fun h0 => hx (h0 ▸ m_r.zero_mem)
  have _ : IsDomain R_C := IsLocalization.isDomain_of_le_nonZeroDivisors R_C hm_le
  have hinj_AB : Function.Injective (algebraMap A B) := Module.isTorsionFree_iff_algebraMap_injective.mp
    (@Module.Flat.isTorsionFree A B _ _ _ (RingHom.flat_algebraMap_iff.mp (π.toHom.flat_appLE hV hW_aff le_rfl)))
  have _ : Algebra.FiniteType k₀ A := Algebra.FiniteType.of_surjective eA.symm.toAlgHom eA.symm.surjective
  have _ : Algebra.FiniteType k₀ B := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k₀ A) (inferInstance : Algebra.FiniteType A B)
  have hΩ_C_fin : Module.Finite R_C Ω[R_C ⁄ k₀] :=
    have _ : Algebra.FormallyEtale B R_C := Algebra.FormallyEtale.of_isLocalization m_r.primeCompl
    Module.Finite.equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k₀ B R_C)
  have hΩ_C_rank1 := kaehler_fractionRing_finrank_one eA hinj_AB hm_p (R_C := R_C)
  let R_D_st := D.toScheme.presheaf.stalk b_α; let _ : Algebra A R_D_st := D.toScheme.presheaf.algebra_section_stalk ⟨b_α, hbV⟩
  have _ : IsLocalization.AtPrime R_D_st p_A := by convert hV.isLocalization_stalk ⟨b_α, hbV⟩; rw [hprime_b]
  let e_AD : A_loc ≃ₐ[A] R_D_st := IsLocalization.algEquiv p_A.primeCompl A_loc R_D_st
  have ha' : (pullback.fst π.toHom y_α.toHom ≫ π.toHom).base r = b_α := by rw [pullback.condition]; exact congrArg y_α.toHom.base (Subsingleton.elim _ _)
  let φ_st : R_D_st →+* R_C := ((D.toScheme.presheaf.stalkCongr (.of_eq ha'.symm)).hom ≫ π.toHom.stalkMap a).hom
  have hφ_comp : φ_st.comp e_AD.toRingHom = algebraMap A_loc R_C := by
    apply IsLocalization.ringHom_ext p_A.primeCompl; ext s
    have heq1 : e_AD (algebraMap A A_loc s) = algebraMap A R_D_st s := e_AD.commutes s
    have hg1 : algebraMap A R_D_st s = (D.toScheme.presheaf.germ V b_α hbV).hom s := rfl
    have hsp : (D.toScheme.presheaf.stalkCongr (.of_eq ha'.symm)).hom.hom ((D.toScheme.presheaf.germ V b_α hbV).hom s) =
        (D.toScheme.presheaf.germ V (π.toHom.base a) (ha ▸ hbV)).hom s :=
      ConcreteCategory.congr_hom ((congrArg (D.toScheme.presheaf.germ V b_α hbV ≫ ·)
        (TopCat.Presheaf.stalkCongr_hom D.toScheme.presheaf (.of_eq ha'.symm))).trans
        (D.toScheme.presheaf.germ_stalkSpecializes (U := V) (ha ▸ hbV) (Inseparable.of_eq ha').specializes)) s
    have hg2 : (π.toHom.stalkMap a).hom ((D.toScheme.presheaf.germ V (π.toHom.base a) (ha ▸ hbV)).hom s) = (C.toScheme.presheaf.germ W a haW).hom (algebraMap A B s) := by
      change ((D.toScheme.presheaf.germ V (π.toHom.base a) (ha ▸ hbV) ≫ π.toHom.stalkMap a).hom) s = _; rw [Scheme.Hom.germ_stalkMap]
      change (C.toScheme.presheaf.germ W a haW).hom ((π.toHom.app V).hom s) = (C.toScheme.presheaf.germ W a haW).hom ((π.toHom.appLE V W le_rfl).hom s)
      exact (congrArg (fun φ : Γ(D.toScheme, V) ⟶ Γ(C.toScheme, W) => (C.toScheme.presheaf.germ W a haW).hom (φ.hom s)) (Scheme.Hom.appLE_eq_app π.toHom (U := V))).symm
    change φ_st (e_AD (algebraMap A A_loc s)) = algebraMap A_loc R_C (algebraMap A A_loc s)
    rw [heq1, hg1]
    change (π.toHom.stalkMap a).hom ((D.toScheme.presheaf.stalkCongr (.of_eq ha'.symm)).hom.hom ((D.toScheme.presheaf.germ V b_α hbV).hom s)) = _
    rw [hsp, hg2, IsScalarTower.algebraMap_apply A_loc B_loc R_C, ← IsScalarTower.algebraMap_apply A A_loc B_loc, IsScalarTower.algebraMap_apply A B B_loc, ← IsScalarTower.algebraMap_apply B B_loc R_C]; rfl
  have hmax_AD : Ideal.map e_AD.toRingHom (IsLocalRing.maximalIdeal A_loc) = IsLocalRing.maximalIdeal R_D_st := by
    ext x; rw [Ideal.mem_map_iff_of_surjective e_AD.toRingHom e_AD.surjective]; refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩; exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu => (IsLocalRing.mem_maximalIdeal _).mp hy (e_AD.symm_apply_apply y ▸ hu.map e_AD.symm.toRingHom)
    · intro hx; exact ⟨e_AD.symm x, (IsLocalRing.mem_maximalIdeal _).mpr fun hu => (IsLocalRing.mem_maximalIdeal _).mp hx (e_AD.apply_symm_apply x ▸ hu.map e_AD.toRingHom), e_AD.apply_symm_apply x⟩
  have hmap_eq : Ideal.map φ_st (IsLocalRing.maximalIdeal R_D_st) = Ideal.span {algebraMap A_loc R_C ϖ_A} := by
    rw [← hmax_AD, Ideal.map_map, hφ_comp, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ_A).mp hirr_ϖ_A, Ideal.map_span, Set.image_singleton]
  have halg_ϖ : algebraMap A_loc R_C ϖ_A = algebraMap B R_C (algebraMap A B ϖ₀) := by
    rw [IsScalarTower.algebraMap_apply A_loc B_loc R_C, ← IsScalarTower.algebraMap_apply A A_loc B_loc, IsScalarTower.algebraMap_apply A B B_loc, ← IsScalarTower.algebraMap_apply B B_loc R_C]
  have hϖ_ne : algebraMap A_loc R_C ϖ_A ≠ 0 := fun h0 => hirr_ϖ₀.ne_zero <| hinj_AB <|
    (IsLocalization.injective R_C hm_le ((halg_ϖ.symm.trans h0).trans (map_zero (algebraMap B R_C)).symm)).trans (map_zero (algebraMap A B)).symm
  have hϖ_mem : algebraMap A_loc R_C ϖ_A ∈ IsLocalRing.maximalIdeal R_C := by
    rw [halg_ϖ, ← IsLocalization.AtPrime.map_eq_maximalIdeal m_r R_C]
    exact Ideal.mem_map_of_mem _ (by change ϖ₀ ∈ m_r.comap (algebraMap A B); rw [hm_over]; exact Ideal.subset_span rfl)
  obtain ⟨t_C, ht_C⟩ := IsDiscreteValuationRing.exists_irreducible R_C
  obtain ⟨k_e, u, heq_ϖ⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hϖ_ne ht_C
  have hspan_eq : Ideal.span {algebraMap A_loc R_C ϖ_A} = Ideal.span {t_C ^ k_e} := by
    rw [heq_ϖ]; refine le_antisymm
      (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr <| Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr ?_)
    have h := Ideal.mul_mem_left _ (↑(u⁻¹ : R_Cˣ) : R_C) (Ideal.subset_span (s := {(u : R_C) * t_C ^ k_e}) rfl)
    rwa [← mul_assoc, Units.inv_mul, one_mul] at h
  have hk_ge : 1 ≤ k_e := by
    by_contra hlt; obtain rfl : k_e = 0 := (by omega)
    rw [pow_zero, mul_one] at heq_ϖ
    have h1 := (IsLocalRing.maximalIdeal R_C).mul_mem_left (↑(u⁻¹ : R_Cˣ) : R_C) (heq_ϖ ▸ hϖ_mem)
    rw [Units.inv_mul] at h1; exact (IsLocalRing.maximalIdeal.isMaximal R_C).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨eSt, heSt⟩ := hstalk
  let e_quot := Ideal.quotEquivOfEq (show Ideal.map φ_st (IsLocalRing.maximalIdeal R_D_st) = Ideal.span {t_C ^ k_e} from hmap_eq.trans hspan_eq)
  let _ : Algebra k₀ ((geomFibre π.toHom y_α).presheaf.stalk r) := geomFibreStalkAlgebra π.toHom y_α r
  let _ : Algebra k₀ (R_C ⧸ Ideal.span {t_C ^ k_e}) := Ideal.Quotient.algebra k₀
  let e_fib_alg : (geomFibre π.toHom y_α).presheaf.stalk r ≃ₐ[k₀] (R_C ⧸ Ideal.span {t_C ^ k_e}) :=
    { toRingEquiv := eSt.trans e_quot
      commutes' := fun c => by change e_quot (eSt ((let _ := geomFibreStalkAlgebra π.toHom y_α r; algebraMap k₀ _ c))) = Ideal.Quotient.mk _ (algebraMap k₀ R_C c); rw [heSt, ← halg_Ω c]; rfl }
  have hk_eq : k_e = π.ramificationIdx y_α r := by
    rw [← SimplyBranched.Deformation.finrank_quot_pow_uniformizer_eq ht_C hres_C k_e, ← e_fib_alg.toLinearEquiv.finrank_eq]; rfl
  rw [← hk_eq]; exact dvr_kaehler_finrank_eq_sub_one hres_C hgen_A_loc ht_C hΩ_C_fin hΩ_C_rank1 hk_ge u heq_ϖ

lemma loc_kaehler_finrank_eq_sum_ramificationIdx_sub_one {k₀ : Type u} [Field k₀]
    [CharZero k₀] [IsAlgClosed k₀] {C D : SmoothCurve k₀} (π : CurveCover k₀ C D)
    {V : D.toScheme.Opens} (hV : IsAffineOpen V) (eV : V.toScheme ≅ Spec (.of k₀[X]))
    (heV_over : eV.hom ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = V.ι ≫ D.str)
    (hfin_Ω : let _ : Algebra k₀ Γ(D.toScheme, V) := SimplyBranched.Padic.chartAlg D.str V
      let W := π.toHom ⁻¹ᵁ V; let _ : Algebra k₀ Γ(C.toScheme, W) := SimplyBranched.Padic.chartAlg C.str W
      let _ : Algebra Γ(D.toScheme, V) Γ(C.toScheme, W) := (π.toHom.appLE V W le_rfl).hom.toAlgebra
      have _ := chartAlg_isScalarTower π.toHom π.over (le_rfl : W ≤ π.toHom ⁻¹ᵁ V)
      FiniteDimensional k₀ Ω[Γ(C.toScheme, W) ⁄ Γ(D.toScheme, V)])
    (α : k₀) :
    let _ : Algebra k₀ Γ(D.toScheme, V) := SimplyBranched.Padic.chartAlg D.str V
    let W := π.toHom ⁻¹ᵁ V; let _ : Algebra k₀ Γ(C.toScheme, W) := SimplyBranched.Padic.chartAlg C.str W
    let _ : Algebra Γ(D.toScheme, V) Γ(C.toScheme, W) := (π.toHom.appLE V W le_rfl).hom.toAlgebra
    have _ := chartAlg_isScalarTower π.toHom π.over (le_rfl : W ≤ π.toHom ⁻¹ᵁ V)
    let eA := algEquivOfOpensIsoSpecOver D.str V eV heV_over
    let p_A : Ideal Γ(D.toScheme, V) := Ideal.span {eA.symm (Polynomial.X - Polynomial.C α)}
    let _ : p_A.IsPrime := span_X_sub_C_isPrime eA α
    let y_α : GeomPoint D.toScheme := ⟨k₀, Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k₀) α).toRingHom) ≫ eV.inv ≫ V.ι⟩
    let _ : Fintype (π.fibrePts y_α) := Fintype.ofFinite _
    Module.finrank k₀ (Localization.AtPrime p_A ⊗[Γ(D.toScheme, V)] Ω[Γ(C.toScheme, W) ⁄ Γ(D.toScheme, V)]) =
      ∑ r : π.fibrePts y_α, (π.ramificationIdx y_α r - 1) := by
  intro _ W _ _ _ eA p_A hp_prime y_α _
  let A := Γ(D.toScheme, V); let B := Γ(C.toScheme, W); let ϖ₀ : A := eA.symm (Polynomial.X - Polynomial.C α)
  have hp_max : p_A.IsMaximal := by
    change (Ideal.span {ϖ₀}).IsMaximal; rw [← span_X_sub_C_ker eA α]
    exact RingHom.ker_isMaximal_of_surjective _ fun c =>
      ⟨algebraMap k₀ A c, by change Polynomial.eval α (eA (algebraMap k₀ A c)) = c; rw [AlgEquiv.commutes]; exact Polynomial.eval_C⟩
  have hW_aff : IsAffineOpen W := hV.preimage π.toHom; let b_α := y_α.toHom.base (IsLocalRing.closedPoint k₀)
  obtain ⟨hbV, hprime_b, hb_ne_gen, huniq_r, hstalk_r⟩ := fibre_eq_of_isIso_res π hV eV heV_over α
  obtain ⟨e_eig, N, hN1, hN_kill⟩ := maxGenEigenspace_equiv_loc eA hfin_Ω α
  let A_loc := Localization.AtPrime p_A; let B_loc := Localization (Algebra.algebraMapSubmonoid B p_A.primeCompl)
  have _ : IsScalarTower k₀ A_loc B_loc := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k₀ A B_loc, IsScalarTower.algebraMap_apply A A_loc B_loc, ← IsScalarTower.algebraMap_apply k₀ A A_loc]
  have _ : Algebra.IsPushout A A_loc B B_loc := (Algebra.isPushout_of_isLocalization p_A.primeCompl A_loc B B_loc).symm
  let e_kaeh_loc := KaehlerDifferential.tensorKaehlerEquivBase A A_loc B B_loc; let ϖ_A : A_loc := algebraMap A A_loc ϖ₀
  have _ : FiniteDimensional k₀ Ω[B_loc ⁄ A_loc] := Module.Finite.equiv (e_eig.trans (e_kaeh_loc.restrictScalars k₀))
  have hN_B : ∀ ω : Ω[B_loc ⁄ A_loc], (algebraMap A_loc B_loc ϖ_A ^ N) • ω = 0 := fun ω => by
    obtain ⟨z, rfl⟩ := e_kaeh_loc.surjective ω
    have heq : (algebraMap A_loc B_loc ϖ_A ^ N) • e_kaeh_loc z = e_kaeh_loc ((algebraMap A A_loc (ϖ₀ ^ N)) • z) := by
      rw [LinearEquiv.map_smul, ← IsScalarTower.algebraMap_smul B_loc (algebraMap A A_loc (ϖ₀ ^ N)) (e_kaeh_loc z), map_pow, map_pow]
    rw [heq, IsScalarTower.algebraMap_smul, hN_kill z, map_zero]
  have _ : Module.Finite A B := RingHom.finite_algebraMap.mp (by
    change (π.toHom.appLE V W le_rfl).hom.Finite
    exact (congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_eq_app π.toHom (U := V))).symm ▸ π.toHom.finite_app V hV)
  have _ : Module.Finite A_loc B_loc := Module.Finite.of_isLocalization A B p_A.primeCompl
  have _ : IsDomain A := Function.Injective.isDomain eA.toRingHom eA.injective
  obtain ⟨_, hres_A_loc, hirr_ϖ_A, _⟩ := dvr_atPrime_of_polyEquiv eA α hp_prime
  let I_N : Ideal B_loc := Ideal.span {algebraMap A_loc B_loc ϖ_A ^ N}; let Q := B_loc ⧸ I_N
  obtain ⟨P_i, hsum_P, hloc_P⟩ := artinian_quot_decomp hirr_ϖ_A hres_A_loc hN1 hN_B
  let m_of_r (r : π.fibrePts y_α) : Ideal B :=
    (hW_aff.primeIdealOf ⟨(pullback.fst π.toHom y_α.toHom).base r,
      by change π.toHom.base ((pullback.fst π.toHom y_α.toHom).base r) ∈ V; rw [(hstalk_r r).1]; exact hbV⟩).asIdeal
  have hm_over (r : π.fibrePts y_α) : (m_of_r r).comap (algebraMap A B) = p_A := by
    have haW : (pullback.fst π.toHom y_α.toHom).base r ∈ W := by change π.toHom.base ((pullback.fst π.toHom y_α.toHom).base r) ∈ V; rw [(hstalk_r r).1]; exact hbV
    exact (congrArg PrimeSpectrum.asIdeal (SimplyBranched.Deformation.comap_primeIdealOf_eq_of_appLE π.toHom hV hW_aff le_rfl ((pullback.fst π.toHom y_α.toHom).base r) haW)).trans
      ((congrArg (PrimeSpectrum.asIdeal ∘ hV.primeIdealOf) (Subtype.ext (hstalk_r r).1)).trans hprime_b)
  let q_of_r (r : π.fibrePts y_α) : Ideal B_loc := Ideal.map (algebraMap B B_loc) (m_of_r r)
  have hq_disj (r : π.fibrePts y_α) : Disjoint (Algebra.algebraMapSubmonoid B p_A.primeCompl : Set B) (m_of_r r : Set B) :=
    Set.disjoint_left.mpr fun _ ⟨s, hs, hsq⟩ hsm => hs (by rw [← hm_over r]; exact Ideal.mem_comap.mpr (hsq ▸ hsm))
  have hq_IN (r : π.fibrePts y_α) : I_N ≤ q_of_r r := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr <| by
    rw [← IsScalarTower.algebraMap_apply A A_loc B_loc, IsScalarTower.algebraMap_apply A B B_loc]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0); rw [pow_succ]
    exact (q_of_r r).mul_mem_left _ (Ideal.mem_map_of_mem _ (by change ϖ₀ ∈ (m_of_r r).comap (algebraMap A B); rw [hm_over r]; exact Ideal.subset_span rfl)))
  have hq_max (r : π.fibrePts y_α) : (q_of_r r).IsMaximal := by
    let _ : Algebra (A ⧸ p_A) (B ⧸ m_of_r r) := (Ideal.quotientMap (m_of_r r) (algebraMap A B) (hm_over r).symm.le).toAlgebra
    have _ : IsScalarTower A (A ⧸ p_A) (B ⧸ m_of_r r) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have _ : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
    have _ : Algebra.IsIntegral (A ⧸ p_A) (B ⧸ m_of_r r) := ⟨fun x => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ((Algebra.IsIntegral.isIntegral (R := A) b).map (Ideal.Quotient.mkₐ A (m_of_r r))).tower_top⟩
    have _ : p_A.IsMaximal := hp_max; let _ : Field (A ⧸ p_A) := Ideal.Quotient.field p_A
    have _ : IsDomain (B ⧸ m_of_r r) := Ideal.Quotient.isDomain (m_of_r r)
    have hm_max : (m_of_r r).IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient (m_of_r r)).mpr
      ((Algebra.IsIntegral.isField_iff_isField (R := A ⧸ p_A) (S := B ⧸ m_of_r r) (RingHom.injective _)).mp (Field.toIsField _))
    let _ := Ideal.Quotient.field (m_of_r r); let φ₀ : B →+* (B ⧸ m_of_r r) := Ideal.Quotient.mk (m_of_r r)
    let φ : B_loc →+* (B ⧸ m_of_r r) := IsLocalization.lift (M := Algebra.algebraMapSubmonoid B p_A.primeCompl)
      (g := φ₀) fun ⟨_, s, hs, rfl⟩ => Ne.isUnit fun h0 => hs (by rw [← hm_over r]; exact Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    have hφ_surj : Function.Surjective φ := fun z => let ⟨b, hb⟩ := Ideal.Quotient.mk_surjective z; ⟨algebraMap B B_loc b, by simp [φ, φ₀, hb]⟩
    have hker : RingHom.ker φ = q_of_r r := le_antisymm (fun z hz => by
      obtain ⟨⟨b, u⟩, rfl⟩ := IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid B p_A.primeCompl) z; dsimp only at hz ⊢
      have hb0 : φ (algebraMap B B_loc b) = 0 := by rw [← IsLocalization.mk'_spec' B_loc b u, map_mul, RingHom.mem_ker.mp hz, mul_zero]
      rw [IsLocalization.lift_eq] at hb0; rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp hb0)))
      (Ideal.map_le_iff_le_comap.mpr fun b hb => by simp [φ, φ₀, Ideal.Quotient.eq_zero_iff_mem.mpr hb])
    exact hker ▸ RingHom.ker_isMaximal_of_surjective φ hφ_surj
  let mk_i (r : π.fibrePts y_α) : MaximalSpectrum Q :=
    ⟨Ideal.map (Ideal.Quotient.mk I_N) (q_of_r r),
      have _ := hq_max r; Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (Ideal.mk_ker.le.trans (hq_IN r))⟩
  have hq_comap (r : π.fibrePts y_α) : (mk_i r).asIdeal.comap (Ideal.Quotient.mk I_N) = q_of_r r :=
    (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective _).trans
      (by rw [show Ideal.comap (Ideal.Quotient.mk I_N) ⊥ = I_N from Ideal.mk_ker, sup_eq_left.mpr (hq_IN r)])
  have hmk_inj : Function.Injective mk_i := fun r₁ r₂ h => by
    have hq_eq : q_of_r r₁ = q_of_r r₂ := by rw [← hq_comap r₁, ← hq_comap r₂, h]
    have hm_eq : m_of_r r₁ = m_of_r r₂ := by
      have hp1 : (m_of_r r₁).IsPrime := PrimeSpectrum.isPrime _; have hp2 : (m_of_r r₂).IsPrime := PrimeSpectrum.isPrime _
      rw [← IsLocalization.under_map_of_isPrime_disjoint (Algebra.algebraMapSubmonoid B p_A.primeCompl) B_loc hp1 (hq_disj r₁),
          ← IsLocalization.under_map_of_isPrime_disjoint (Algebra.algebraMapSubmonoid B p_A.primeCompl) B_loc hp2 (hq_disj r₂)]
      exact congrArg (Ideal.under B) hq_eq
    have ha_eq : (pullback.fst π.toHom y_α.toHom).base r₁ = (pullback.fst π.toHom y_α.toHom).base r₂ := by
      simpa [m_of_r, hW_aff.fromSpec_primeIdealOf] using congrArg hW_aff.fromSpec (PrimeSpectrum.ext hm_eq)
    exact (huniq_r _ (hstalk_r r₁).1).unique rfl ha_eq.symm
  have hmk_surj : Function.Surjective mk_i := fun i => by
    let q : Ideal B_loc := i.asIdeal.comap (Ideal.Quotient.mk I_N)
    have hq_p : q.IsPrime := Ideal.IsPrime.comap _
    have hIN_q : I_N ≤ q := fun x hx => by show Ideal.Quotient.mk I_N x ∈ i.asIdeal; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact i.asIdeal.zero_mem
    let m : Ideal B := q.comap (algebraMap B B_loc); have hm_p : m.IsPrime := Ideal.IsPrime.comap _
    have hm_over' : m.comap (algebraMap A B) = p_A := (hp_max.eq_of_le
      (fun htop => (Ideal.IsPrime.comap (algebraMap A B) : (m.comap (algebraMap A B)).IsPrime).ne_top htop)
      (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr <| hq_p.mem_of_pow_mem N <| by
        change algebraMap B B_loc (algebraMap A B ϖ₀) ^ N ∈ q
        rw [← IsScalarTower.algebraMap_apply A B B_loc, IsScalarTower.algebraMap_apply A A_loc B_loc]
        exact hIN_q (Ideal.subset_span rfl))).symm
    let a_W : W := hW_aff.isoSpec.inv ⟨m, hm_p⟩; have haV : π.toHom.base a_W.1 ∈ V := a_W.2
    have hprime_aW : hW_aff.primeIdealOf ⟨a_W.1, a_W.2⟩ = ⟨m, hm_p⟩ := by
      change (hW_aff.isoSpec.inv ≫ hW_aff.isoSpec.hom).base ⟨m, hm_p⟩ = ⟨m, hm_p⟩; rw [hW_aff.isoSpec.inv_hom_id]; rfl
    have hcom_b := SimplyBranched.Deformation.comap_primeIdealOf_eq_of_appLE π.toHom hV hW_aff le_rfl a_W.1 a_W.2
    have hp_b : hV.primeIdealOf ⟨π.toHom.base a_W.1, haV⟩ = hV.primeIdealOf ⟨b_α, hbV⟩ := by
      rw [← hcom_b, hprime_aW]; exact PrimeSpectrum.ext (hm_over'.trans hprime_b.symm)
    have ha_b : π.toHom.base a_W.1 = b_α := by simpa [hV.fromSpec_primeIdealOf] using congrArg hV.fromSpec hp_b
    obtain ⟨r, hr, _⟩ := huniq_r a_W.1 ha_b
    refine ⟨r, MaximalSpectrum.ext ?_⟩
    have hm_r_eq : m_of_r r = m := by
      have h1 : hW_aff.primeIdealOf ⟨(pullback.fst π.toHom y_α.toHom).base r, by
          change π.toHom.base ((pullback.fst π.toHom y_α.toHom).base r) ∈ V; rw [(hstalk_r r).1]; exact hbV⟩ = hW_aff.primeIdealOf ⟨a_W.1, a_W.2⟩ := by
        congr 1; exact Subtype.ext hr
      exact (congrArg PrimeSpectrum.asIdeal h1).trans (congrArg PrimeSpectrum.asIdeal hprime_aW)
    have hq_r_eq : q_of_r r = q := by change Ideal.map (algebraMap B B_loc) (m_of_r r) = q; rw [hm_r_eq]; exact IsLocalization.map_under (Algebra.algebraMapSubmonoid B p_A.primeCompl) B_loc q
    show Ideal.map (Ideal.Quotient.mk I_N) (q_of_r r) = i.asIdeal; rw [hq_r_eq]; exact Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
  let e_idx : π.fibrePts y_α ≃ MaximalSpectrum Q := Equiv.ofBijective mk_i ⟨hmk_inj, hmk_surj⟩
  let _ : Fintype (MaximalSpectrum Q) := Fintype.ofEquiv _ e_idx
  rw [(e_kaeh_loc.restrictScalars k₀).finrank_eq, hsum_P, ← Equiv.sum_comp e_idx]
  refine Finset.sum_congr rfl fun r _ => ?_
  obtain ⟨ι_B, hloc_i⟩ := hloc_P (mk_i r)
  have _ : (q_of_r r).IsPrime := (hq_max r).isPrime
  have hloc_r : IsLocalizedModule (q_of_r r).primeCompl ι_B := by
    convert hloc_i using 1; ext x; exact not_congr (by rw [hq_comap r])
  exact fibre_pt_kaehler_finrank_eq π hV eV heV_over α r hbV hprime_b hb_ne_gen (hstalk_r r).1 (hstalk_r r).2
    (q_of_r r) rfl (P_i (mk_i r)) ι_B hloc_r

end SimplyBranched.Conductors
