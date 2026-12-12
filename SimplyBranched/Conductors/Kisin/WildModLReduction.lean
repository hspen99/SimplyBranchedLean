/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.Kisin.ProLKernelHelpers
public import SimplyBranched.Conductors.DDMM.EllAdicTorsionBridge
public import SimplyBranched.Conductors.DDMM.WeilPairingOrthogonality
public import SimplyBranched.Conductors.DDMM.HerbrandSurjectivity

/-!
# Mod-`ℓ` Reduction of Wild Conductor Exponents

For distinct primes `p ≠ ℓ` and a smooth proper geometrically connected curve `C` over a finite
extension `K / ℚ_[p]`, we show that for every `u > 0`, the wild upper ramification group `G_K^u`
acts on `Λ := H¹_proét(C_{K̄}, ℤ_[ℓ])` through a finite `p`-group whose order is a unit in `ℤ_[ℓ]`.
Via the `ℤ_[ℓ]`-Reynolds idempotent splitting `Λ ≃ₗ[ℤ_[ℓ]] Λ^{G_K^u} × ker(e)`, we prove:

1. `finrank_elladicH1_quot_fixedBy_eq_modL`:
   `finrank_{ℚ_[ℓ]}(V / V^{G_K^u}) = finrank_{ZMod ℓ}(V̄ / V̄^{G_K^u})` for all `u > 0`.
2. `wildConductorExponent_eq_of_etaleH1_modL_equiv` and
   `wildConductorExponent_eq_of_etaleH1_modL_addEquiv`:
   any `Gal(K̄/K)`-equivariant `ZMod ℓ`-linear (or merely additive) isomorphism
   `H¹_ét(C_{K̄}, ZMod ℓ) ≃ H¹_ét(C'_{K̄}, ZMod ℓ)` implies
   `wildConductorExponent p C ℓ = wildConductorExponent p C' ℓ`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.Kisin

open AlgebraicGeometry CategoryTheory Limits
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors SimplyBranched.Conductors.DDMM
open scoped TensorProduct

universe u v

section ReynoldsSplitting

/-- The mod-`ℓ` Galois representation of `Gal(K̄/K)` on `H¹_ét(C_{K̄}, ZMod ℓ)`. -/
def etaleH1Rep {K : Type u} [Field K] (C : SmoothCurve K) (ℓ : ℕ) [Fact ℓ.Prime] :
    Representation (ZMod ℓ) (Field.absoluteGaloisGroup K) (etaleH1 (geomBaseChange C) (ZMod ℓ)) where
  toFun σ := etaleH1AutOfIso (geomBaseChange C) (ZMod ℓ) (baseGalIso C σ)
  map_one' := etaleH1AutOfIso_baseGalIso_one C (ZMod ℓ)
  map_mul' σ τ := etaleH1AutOfIso_baseGalIso_mul C (ZMod ℓ) σ τ

/-- Equality of `ZMod (ℓ ^ 1)` and `ZMod ℓ` cast to `etaleH1` endomorphisms. -/
private lemma etaleH1AutOfIso_pow_one_eq_id {K : Type u} [Field K] (C : SmoothCurve K) (ℓ : ℕ)
    (σ : Field.absoluteGaloisGroup K)
    (h1 : etaleH1AutOfIso (geomBaseChange C) (ZMod ℓ) (baseGalIso C σ) = LinearMap.id) :
    etaleH1AutOfIso (geomBaseChange C) (ZMod (ℓ ^ 1)) (baseGalIso C σ) = LinearMap.id := by
  have hgen : ∀ (m : ℕ) (hm : m = ℓ),
      etaleH1AutOfIso (geomBaseChange C) (ZMod m) (baseGalIso C σ) = LinearMap.id := by
    rintro _ rfl
    exact h1
  exact hgen (ℓ ^ 1) (pow_one ℓ)

/-- Additive equivalence between `etaleH1 X (ZMod m)` and `etaleH1 X (ZMod n)` along `m = n`. -/
private def etaleH1CastEq (X : Scheme.{u}) {m n : ℕ} (h : m = n) :
    etaleH1 X (ZMod m) ≃+ etaleH1 X (ZMod n) :=
  h ▸ AddEquiv.refl (etaleH1 X (ZMod m))

/-- Additive equivalence between `etaleH1 X (ZMod (ℓ ^ 1))` and `etaleH1 X (ZMod ℓ)`
intertwining `etaleH1AutOfIso`. -/
private def etaleH1PowOneEquiv (X : Scheme.{u}) (ℓ : ℕ) :
    etaleH1 X (ZMod (ℓ ^ 1)) ≃+ etaleH1 X (ZMod ℓ) :=
  etaleH1CastEq X (pow_one ℓ)

private lemma etaleH1PowOneEquiv_aut (X : Scheme.{u}) (ℓ : ℕ) (h : X ≅ X)
    (x : etaleH1 X (ZMod (ℓ ^ 1))) :
    etaleH1PowOneEquiv X ℓ (etaleH1AutOfIso X (ZMod (ℓ ^ 1)) h x) =
      etaleH1AutOfIso X (ZMod ℓ) h (etaleH1PowOneEquiv X ℓ x) := by
  have hgen : ∀ (m : ℕ) (hm : m = ℓ) (z : etaleH1 X (ZMod m)),
      etaleH1CastEq X hm (etaleH1AutOfIso X (ZMod m) h z) =
        etaleH1AutOfIso X (ZMod ℓ) h (etaleH1CastEq X hm z) := by
    rintro _ rfl z
    rfl
  exact hgen (ℓ ^ 1) (pow_one ℓ) x

/-- Any idempotent linear endomorphism `e : M →ₗ[R] M` yields `M ⧸ range e ≃ₗ[R] ker e`. -/
private def quotRangeEquivKerOfIdem {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (e : M →ₗ[R] M) (he : e.comp e = e) :
    (M ⧸ LinearMap.range e) ≃ₗ[R] LinearMap.ker e := by
  let proj : M →ₗ[R] LinearMap.ker e :=
    { toFun := fun x => ⟨x - e x, by
        rw [LinearMap.mem_ker, map_sub]
        have h : e (e x) = e x := LinearMap.congr_fun he x
        rw [h, sub_self]⟩
      map_add' := fun x y => Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun r x => Subtype.ext (by simp [map_smul, smul_sub]) }
  have hker : LinearMap.range e ≤ LinearMap.ker proj := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change e x - e (e x) = 0
    have h : e (e x) = e x := LinearMap.congr_fun he x
    rw [h, sub_self]
  let f : (M ⧸ LinearMap.range e) →ₗ[R] LinearMap.ker e := Submodule.liftQ _ proj hker
  let g : LinearMap.ker e →ₗ[R] (M ⧸ LinearMap.range e) :=
    (Submodule.mkQ (LinearMap.range e)).comp (LinearMap.ker e).subtype
  refine LinearEquiv.ofLinearMap f g ?_ ?_
  · apply LinearMap.ext
    rintro ⟨x, hx⟩
    apply Subtype.ext
    change x - e x = x
    rw [LinearMap.mem_ker.mp hx, sub_zero]
  · apply Submodule.linearMap_qext
    apply LinearMap.ext
    intro x
    change Submodule.Quotient.mk (x - e x) = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    have hneg : x - e x - x = -(e x) := by abel
    rw [hneg]
    exact (LinearMap.range e).neg_mem ⟨x, rfl⟩

/-- **Mod-`ℓ` Reynolds comparison**: for `p ≠ ℓ` primes and `u > 0`, the codimension of
`G_K^u`-invariants on `H¹_proét(C_{K̄}, ℚ_[ℓ])` equals the codimension of `G_K^u`-invariants on
`H¹_ét(C_{K̄}, ZMod ℓ)`. -/
theorem finrank_elladicH1_quot_fixedBy_eq_modL (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (C : SmoothCurve K) {u : ℝ} (hu : 0 < u) :
    Module.finrank ℚ_[ℓ]
        (elladicH1 C ℓ ⧸
          fixedBySubgroup (elladicH1Rep C ℓ) (absUpperRamificationGroup p K u)) =
      Module.finrank (ZMod ℓ)
        (etaleH1 (geomBaseChange C) (ZMod ℓ) ⧸
          fixedBySubgroup (etaleH1Rep C ℓ) (absUpperRamificationGroup p K u)) := by
  let k := AlgebraicClosure K
  let Cbar : SmoothCurve k := geomBaseChangeSmoothCurve C
  have _ : IsCurve k Cbar.str := smoothCurve_isCurve Cbar
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have _ : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have hℓ_unit : IsUnit (ℓ : k) :=
    Ne.isUnit (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  let r := 2 * genus Cbar.str
  have heq_n : ∀ n : ℕ,
      Nonempty (etaleH1 (geomBaseChange C) (ZMod (ℓ ^ n)) ≃ₗ[ZMod (ℓ ^ n)]
        (Fin r → ZMod (ℓ ^ n))) := fun n =>
    etaleH1_linearEquiv_fin_two_mul_genus Cbar.str ℓ n hℓ_unit
  have hfin : ∀ n : ℕ, 1 ≤ n → Finite (etaleH1 (geomBaseChange C) (ZMod (ℓ ^ n))) := by
    intro n _
    obtain ⟨E⟩ := heq_n n
    have _ : NeZero (ℓ ^ n) := ⟨(pow_pos (Fact.out : ℓ.Prime).pos n).ne'⟩
    exact Finite.of_equiv _ E.toEquiv.symm
  have hfree : ∀ n : ℕ, 1 ≤ n →
      Module.Free (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange C) (ZMod (ℓ ^ n))) := by
    intro n _
    obtain ⟨E⟩ := heq_n n
    exact Module.Free.of_equiv E.symm
  have hrank : ∀ n : ℕ, 1 ≤ n →
      Module.finrank (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange C) (ZMod (ℓ ^ n))) = r := by
    intro n hn
    obtain ⟨E⟩ := heq_n n
    have hpow_gt : 1 < ℓ ^ n := one_lt_pow₀ (Fact.out : ℓ.Prime).one_lt (by omega)
    have _ : Nontrivial (ZMod (ℓ ^ n)) := ZMod.nontrivial_iff.mpr (by omega)
    rw [LinearEquiv.finrank_eq E, Module.finrank_fin_fun]
  have hsurj : ∀ n : ℕ, 1 ≤ n → Function.Surjective (etaleH1Cast (geomBaseChange C) ℓ n) :=
    fun n _ => etaleH1Cast_surjective Cbar.str ℓ n hℓ_unit
  -- Pro-étale Milnor isomorphism `Ψ : Λ ≃ₗ[ℤ_[ℓ]] S.lim` and inverse limit freeness.
  let X := geomBaseChange C
  let Λ := X.EllAdicCohomology ℓ 1
  let V := elladicH1 C ℓ
  let Vbar := etaleH1 X (ZMod ℓ)
  let S := etaleH1Tower X ℓ
  have hconn : ConnectedSpace X :=
    C.geometricallyConnected.geometrically_connectedSpace
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
      (Limits.pullback.fst C.str _) (Limits.pullback.snd C.str _)
      (IsPullback.of_hasPullback C.str _)
  have _ : ConnectedSpace X := hconn
  have _ : Nonempty X := hconn.toNonempty
  obtain ⟨red, hcompat, hses, hsmul, hpull⟩ := ellAdicSheaf_ses_proEtale X ℓ
  obtain ⟨Ψ, hΨ_aut⟩ := milnor_cohomology_iso_lim_etaleH1 X ℓ red hcompat hses hsmul hpull
  obtain ⟨hFreeLim, hFinLim, _, _, _, hmaps⟩ :=
    inverseLimit_zmodPow_free_algebra ℓ S r hfin hfree hrank hsurj
  have _ : Module.Free ℤ_[ℓ] S.lim := hFreeLim
  have _ : Module.Finite ℤ_[ℓ] S.lim := hFinLim
  have _ : Module.Free ℤ_[ℓ] Λ := Module.Free.of_equiv Ψ.symm
  have _ : Module.Finite ℤ_[ℓ] Λ := Module.Finite.equiv Ψ.symm
  have _ : Finite Vbar := by
    have _ : Finite (etaleH1 X (ZMod (ℓ ^ 1))) := hfin 1 le_rfl
    exact Finite.of_equiv _ (etaleH1PowOneEquiv X ℓ).toEquiv
  -- Step 1: Any `τ ∈ H := G_K^u` acting trivially on `Vbar` acts trivially on `Λ`.
  let H := absUpperRamificationGroup p K u
  have hker_incl : ∀ (τ : Field.absoluteGaloisGroup K), τ ∈ H →
      etaleH1AutOfIso X (ZMod ℓ) (baseGalIso C τ) = LinearMap.id →
      ellAdicAutOfSchemeIso X ℓ 1 (baseGalIso C τ) = LinearMap.id := by
    intro τ hτ h1
    have hτ_wild : τ ∈ absWildInertia p K := absUpperRamificationGroup_le_absWildInertia p hu hτ
    have hid_n : ∀ n : ℕ, 1 ≤ n →
        etaleH1AutOfIso X (ZMod (ℓ ^ n)) (baseGalIso C τ) = LinearMap.id := by
      intro n hn
      obtain ⟨m, hm⟩ := exists_pow_p_etaleH1AutOfIso_eq_id p ℓ hpℓ C n τ hτ_wild
      have hmod_ell : ∀ v : etaleH1 X (ZMod (ℓ ^ n)), ∃ y : etaleH1 X (ZMod (ℓ ^ n)),
          etaleH1AutOfIso X (ZMod (ℓ ^ n)) (baseGalIso C τ) v - v = (ℓ : ZMod (ℓ ^ n)) • y := by
        cases n with
        | zero => omega
        | succ j =>
          intro v
          have hker := ker_towerProjDown_eq_smul S hfin hfree hrank hsurj j
            ((etaleH1AutOfIso X (ZMod (ℓ ^ (j + 1))) (baseGalIso C τ) v : S.M (j + 1)) -
              (v : S.M (j + 1)))
          refine hker.mp ?_
          obtain ⟨yLim, hyLim⟩ := exists_lim_eval_eq S hsurj (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) v
          let xΛ : Λ := Ψ.symm yLim
          have hx_eval : (Ψ xΛ).1 (j + 1) = (v : S.M (j + 1)) := by
            dsimp only [xΛ]
            rw [Ψ.apply_symm_apply]
            exact hyLim
          have hw_eval : (Ψ (ellAdicAutOfSchemeIso X ℓ 1 (baseGalIso C τ) xΛ)).1 (j + 1) =
              (etaleH1AutOfIso X (ZMod (ℓ ^ (j + 1))) (baseGalIso C τ) v : S.M (j + 1)) := by
            rw [hΨ_aut (baseGalIso C τ) xΛ (j + 1), hx_eval]
          have h1_eq : (Ψ (ellAdicAutOfSchemeIso X ℓ 1 (baseGalIso C τ) xΛ)).1 1 = (Ψ xΛ).1 1 := by
            rw [hΨ_aut (baseGalIso C τ) xΛ 1, etaleH1AutOfIso_pow_one_eq_id C ℓ τ h1]
            rfl
          have hproj_w : towerProjDown S j
              (etaleH1AutOfIso X (ZMod (ℓ ^ (j + 1))) (baseGalIso C τ) v : S.M (j + 1)) =
              (Ψ xΛ).1 1 := by
            rw [← hw_eval, towerProjDown_lim S j, h1_eq]
          have hproj_v : towerProjDown S j (v : S.M (j + 1)) = (Ψ xΛ).1 1 := by
            rw [← hx_eval, towerProjDown_lim S j]
          exact (map_sub (towerProjDown S j)
            (etaleH1AutOfIso X (ZMod (ℓ ^ (j + 1))) (baseGalIso C τ) v : S.M (j + 1))
            (v : S.M (j + 1))).trans ((congrArg₂ (· - ·) hproj_w hproj_v).trans (sub_self _))
      have hpow_ell :
          (etaleH1AutOfIso X (ZMod (ℓ ^ n)) (baseGalIso C τ)) ^ (ℓ ^ (n - 1)) = LinearMap.id :=
        pow_ell_pow_eq_id_of_sub_mem_smul hn _ hmod_ell
      exact eq_one_of_pow_p_and_pow_ell hpℓ _ m (n - 1) hm hpow_ell
    let φ : S.lim →ₗ[ℤ_[ℓ]] S.lim := Ψ.conj (ellAdicAutOfSchemeIso X ℓ 1 (baseGalIso C τ))
    have hφ_compat : ∀ (n : ℕ) (x : S.lim),
        (φ x).1 n = etaleH1AutOfIso X (ZMod (ℓ ^ n)) (baseGalIso C τ) (x.1 n) := by
      intro n x
      dsimp only [φ, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hΨ_aut (baseGalIso C τ) (Ψ.symm x) n, Ψ.apply_symm_apply]
    have hφ_id : φ = LinearMap.id := (hmaps φ _ hφ_compat).2 hid_n |>.1
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun hφ_id (Ψ x)
    dsimp only [φ, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.id_apply] at hx
    rw [Ψ.symm_apply_apply] at hx
    exact Ψ.injective hx
  -- Step 2: `H` acts on `Vbar` and `Λ` through a finite `p`-group `Q` of order a unit in `ℤ_[ℓ]`.
  let ρBarH : H →* (Vbar ≃ₗ[ZMod ℓ] Vbar) :=
    { toFun := fun σ => baseGalIsoEtaleH1Equiv C (ZMod ℓ) σ.1
      map_one' := by
        apply LinearEquiv.ext; intro x
        exact LinearMap.congr_fun (etaleH1AutOfIso_baseGalIso_one C (ZMod ℓ)) x
      map_mul' := fun σ τ => by
        apply LinearEquiv.ext; intro x
        exact LinearMap.congr_fun (etaleH1AutOfIso_baseGalIso_mul C (ZMod ℓ) σ.1 τ.1) x }
  let ρΛH : H →* (Λ ≃ₗ[ℤ_[ℓ]] Λ) :=
    { toFun := fun σ => LinearEquiv.ofLinearMap
        (ellAdicAutOfSchemeIso X ℓ 1 (baseGalIso C σ.1))
        (ellAdicAutOfSchemeIso X ℓ 1 (baseGalIso C σ.1⁻¹))
        (by
          apply LinearMap.ext; intro x
          rw [LinearMap.comp_apply, LinearMap.id_apply, ← ellAdicAutOfSchemeIso_comp,
            ← baseGalIso_mul, mul_inv_cancel, baseGalIso_one, ellAdicAutOfSchemeIso_id])
        (by
          apply LinearMap.ext; intro x
          rw [LinearMap.comp_apply, LinearMap.id_apply, ← ellAdicAutOfSchemeIso_comp,
            ← baseGalIso_mul, inv_mul_cancel, baseGalIso_one, ellAdicAutOfSchemeIso_id])
      map_one' := by
        apply LinearEquiv.ext; intro x
        change ellAdicAutOfSchemeIso X ℓ 1 (baseGalIso C 1) x = x
        rw [baseGalIso_one, ellAdicAutOfSchemeIso_id]
      map_mul' := fun σ τ => by
        apply LinearEquiv.ext; intro x
        change ellAdicAutOfSchemeIso X ℓ 1 (baseGalIso C (σ.1 * τ.1)) x =
          ellAdicAutOfSchemeIso X ℓ 1 (baseGalIso C σ.1)
            (ellAdicAutOfSchemeIso X ℓ 1 (baseGalIso C τ.1) x)
        rw [baseGalIso_mul, ellAdicAutOfSchemeIso_comp] }
  let Q := ρBarH.range
  have _ : Finite (Vbar ≃ₗ[ZMod ℓ] Vbar) :=
    Finite.of_injective (fun e : Vbar ≃ₗ[ZMod ℓ] Vbar => (e : Vbar → Vbar)) DFunLike.coe_injective
  have _ : Finite Q := inferInstance
  let _ : Fintype Q := Fintype.ofFinite Q
  have hQp : IsPGroup p Q := by
    intro q
    obtain ⟨σ, hσ⟩ := q.2
    have hσ_wild : σ.1 ∈ absWildInertia p K := absUpperRamificationGroup_le_absWildInertia p hu σ.2
    obtain ⟨m, hm⟩ := exists_pow_p_etaleH1AutOfIso_eq_id p ℓ hpℓ C 1 σ.1 hσ_wild
    refine ⟨m, ?_⟩
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one, ← hσ, ← map_pow]
    apply LinearEquiv.ext
    intro x
    change etaleH1AutOfIso X (ZMod ℓ) (baseGalIso C (σ.1 ^ (p ^ m))) x = x
    have hpow_bar : etaleH1AutOfIso X (ZMod (ℓ ^ 1)) (baseGalIso C (σ.1 ^ (p ^ m))) = LinearMap.id := by
      rw [← etaleH1AutOfIso_baseGalIso_pow, hm]
    have hgen : ∀ (d : ℕ) (hd : d = ℓ),
        etaleH1AutOfIso X (ZMod d) (baseGalIso C (σ.1 ^ (p ^ m))) = LinearMap.id →
        etaleH1AutOfIso X (ZMod ℓ) (baseGalIso C (σ.1 ^ (p ^ m))) = LinearMap.id := by
      rintro _ rfl h
      exact h
    exact LinearMap.congr_fun (hgen (ℓ ^ 1) (pow_one ℓ) hpow_bar) x
  obtain ⟨kQ, hkQ⟩ := IsPGroup.iff_card.mp hQp
  have hQ_card : Fintype.card Q = p ^ kQ := by
    rw [← Nat.card_eq_fintype_card]
    exact hkQ
  have hQ_not_dvd : ¬ (ℓ ∣ Fintype.card Q) := by
    rw [hQ_card]
    intro hdvd
    have hlp : ℓ ∣ p := (Fact.out : ℓ.Prime).dvd_of_dvd_pow hdvd
    exact hpℓ (((Fact.out : p.Prime).eq_one_or_self_of_dvd ℓ hlp).resolve_left
      (Fact.out : ℓ.Prime).ne_one).symm
  have hQ_unit_Z : IsUnit (Fintype.card Q : ℤ_[ℓ]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast,
      ZMod.natCast_eq_zero_iff]
    exact hQ_not_dvd
  have hQ_ne_zero_mod : (Fintype.card Q : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hQ_not_dvd
  -- Factor `ρΛH` through `Q`.
  have hker_le : ρBarH.ker ≤ ρΛH.ker := by
    intro σ hσ
    rw [MonoidHom.mem_ker] at hσ ⊢
    apply LinearEquiv.ext
    intro x
    have h1 : etaleH1AutOfIso X (ZMod ℓ) (baseGalIso C σ.1) = LinearMap.id := by
      apply LinearMap.ext; intro v
      exact DFunLike.congr_fun hσ v
    exact LinearMap.congr_fun (hker_incl σ.1 σ.2 h1) x
  let ρΛQ : Q →* (Λ ≃ₗ[ℤ_[ℓ]] Λ) :=
    (QuotientGroup.lift ρBarH.ker ρΛH hker_le).comp
      (QuotientGroup.quotientKerEquivRange ρBarH).symm.toMonoidHom
  have hρΛQ_app : ∀ (σ : H), ρΛQ (ρBarH.rangeRestrict σ) = ρΛH σ := fun σ => by
    change QuotientGroup.lift ρBarH.ker ρΛH hker_le
      ((QuotientGroup.quotientKerEquivRange ρBarH).symm (ρBarH.rangeRestrict σ)) = ρΛH σ
    have hq : (QuotientGroup.quotientKerEquivRange ρBarH).symm (ρBarH.rangeRestrict σ) =
        QuotientGroup.mk σ := by
      apply (QuotientGroup.quotientKerEquivRange ρBarH).injective
      rw [MulEquiv.apply_symm_apply]
      rfl
    rw [hq]
    rfl
  -- Step 3: Reynolds idempotent `e : Λ →ₗ[ℤ_[ℓ]] Λ`, `eV : V →ₗ[ℚ_[ℓ]] V`, `eBar : Vbar →ₗ[ZMod ℓ] Vbar`.
  let uQ : ℤ_[ℓ]ˣ := hQ_unit_Z.unit
  let invQ : ℤ_[ℓ] := (uQ⁻¹ : ℤ_[ℓ]ˣ)
  have huQ_val : (uQ : ℤ_[ℓ]) = (Fintype.card Q : ℤ_[ℓ]) := hQ_unit_Z.unit_spec
  let e : Λ →ₗ[ℤ_[ℓ]] Λ := invQ • ∑ q : Q, (ρΛQ q).toLinearMap
  have he_app : ∀ x : Λ, e x = invQ • ∑ q : Q, ρΛQ q x := fun x => by
    simp [e]
  have he_smul : ∀ (q : Q) (x : Λ), ρΛQ q (e x) = e x := by
    intro q x
    rw [he_app, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft q) _ _ fun q' => ?_
    change ρΛQ q (ρΛQ q' x) = ρΛQ (q * q') x
    rw [map_mul]
    rfl
  have he_fixed : ∀ x : Λ, (∀ q : Q, ρΛQ q x = x) → e x = x := by
    intro x hx
    rw [he_app]
    simp_rw [hx, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ], smul_smul,
      ← huQ_val]
    have hinv : invQ * (uQ : ℤ_[ℓ]) = 1 := Units.inv_mul uQ
    rw [hinv, one_smul]
  have he_idem : e.comp e = e := by
    apply LinearMap.ext; intro x
    exact he_fixed (e x) fun q => he_smul q x
  -- Step 4: `B := LinearMap.ker e` is finite free over the PID `ℤ_[ℓ]`.
  let B := LinearMap.ker e
  have _ : Module.Finite ℤ_[ℓ] B := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian B)
  have _ : Module.IsTorsionFree ℤ_[ℓ] B := inferInstance
  have _ : Module.Free ℤ_[ℓ] B := Module.free_of_finite_type_torsion_free'
  let rB := Module.finrank ℤ_[ℓ] B
  -- Step 5: Compute `finrank ℚ_[ℓ] (V ⧸ V^H) = rB`.
  let eV : V →ₗ[ℚ_[ℓ]] V := TensorProduct.AlgebraTensorModule.map LinearMap.id e
  let ρVQ : Q →* (V ≃ₗ[ℚ_[ℓ]] V) :=
    { toFun := fun q => TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ_[ℓ] ℚ_[ℓ]) (ρΛQ q)
      map_one' := by
        apply LinearEquiv.ext; intro v
        change (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ_[ℓ] ℚ_[ℓ]) (ρΛQ 1)) v = v
        induction v using TensorProduct.inductionOn with
        | tmul a x => simp
        | add x y hx hy => rw [map_add, hx, hy]
      map_mul' := fun q₁ q₂ => by
        apply LinearEquiv.ext; intro v
        change (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ_[ℓ] ℚ_[ℓ]) (ρΛQ (q₁ * q₂))) v =
          (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ_[ℓ] ℚ_[ℓ]) (ρΛQ q₁))
            ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ_[ℓ] ℚ_[ℓ]) (ρΛQ q₂)) v)
        induction v using TensorProduct.inductionOn with
        | tmul a x =>
          change a ⊗ₜ[ℤ_[ℓ]] ρΛQ (q₁ * q₂) x = a ⊗ₜ[ℤ_[ℓ]] ρΛQ q₁ (ρΛQ q₂ x)
          rw [map_mul]; rfl
        | add x y hx hy => rw [map_add, map_add, map_add, hx, hy] }
  have hρVQ_H : ∀ (σ : H) (v : V), ρVQ (ρBarH.rangeRestrict σ) v = elladicH1Rep C ℓ σ.1 v := by
    intro σ v
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
      change a ⊗ₜ[ℤ_[ℓ]] (ρΛQ (ρBarH.rangeRestrict σ) x) =
        a ⊗ₜ[ℤ_[ℓ]] (ellAdicAutOfSchemeIso X ℓ 1 (baseGalIso C σ.1) x)
      rw [hρΛQ_app σ]
      rfl
    | add x y hx hy =>
      exact (map_add (ρVQ (ρBarH.rangeRestrict σ)) x y).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add (elladicH1Rep C ℓ σ.1) x y).symm)
  have heV_eq : ∀ v : V,
      eV v = (algebraMap ℤ_[ℓ] ℚ_[ℓ] invQ) • ∑ q : Q, ρVQ q v := by
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
      change a ⊗ₜ[ℤ_[ℓ]] (e x) =
        (algebraMap ℤ_[ℓ] ℚ_[ℓ] invQ) • ∑ q : Q, (a ⊗ₜ[ℤ_[ℓ]] ρΛQ q x)
      rw [he_app, ← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_sum]
    | add x y hx hy =>
      have hL : eV (x + y) = eV x + eV y := map_add eV x y
      have hR : ∀ q : Q, ρVQ q (x + y) = ρVQ q x + ρVQ q y := fun q => map_add (ρVQ q) x y
      rw [hL, hx, hy, ← smul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun q _ => (hR q).symm
  have heV_idem : eV.comp eV = eV := by
    apply LinearMap.ext; intro v
    change eV (eV v) = eV v
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
      change a ⊗ₜ[ℤ_[ℓ]] e (e x) = a ⊗ₜ[ℤ_[ℓ]] e x
      have h : e (e x) = e x := LinearMap.congr_fun he_idem x
      rw [h]
    | add x y hx hy =>
      exact (congrArg eV (map_add eV x y)).trans
        ((map_add eV (eV x) (eV y)).trans
          ((congrArg₂ (· + ·) hx hy).trans (map_add eV x y).symm))
  have heV_range : LinearMap.range eV = fixedBySubgroup (elladicH1Rep C ℓ) H := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩ σ hσ
      rw [← hρVQ_H ⟨σ, hσ⟩, heV_eq w, map_smul, map_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft (ρBarH.rangeRestrict ⟨σ, hσ⟩)) _ _ fun q => ?_
      change ρVQ _ (ρVQ q w) = ρVQ (_ * q) w
      rw [map_mul]; rfl
    · intro hv
      refine ⟨v, ?_⟩
      rw [heV_eq v]
      have hconst : ∀ q : Q, ρVQ q v = v := by
        intro q
        obtain ⟨σ, hσ⟩ := q.2
        have hq : q = ρBarH.rangeRestrict σ := Subtype.ext hσ.symm
        rw [hq, hρVQ_H σ v]
        exact hv σ.1 σ.2
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ],
        smul_smul]
      have hmul : algebraMap ℤ_[ℓ] ℚ_[ℓ] invQ * (Fintype.card Q : ℚ_[ℓ]) = 1 := by
        have hinv : invQ * (uQ : ℤ_[ℓ]) = 1 := Units.inv_mul uQ
        rw [← map_natCast (algebraMap ℤ_[ℓ] ℚ_[ℓ]), ← huQ_val, ← map_mul, hinv, map_one]
      rw [hmul, one_smul]
  -- Identify `LinearMap.ker eV ≃ₗ[ℚ_[ℓ]] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] B)`.
  let projB : Λ →ₗ[ℤ_[ℓ]] B :=
    { toFun := fun x => ⟨x - e x, by
        rw [LinearMap.mem_ker, map_sub]
        have h : e (e x) = e x := LinearMap.congr_fun he_idem x
        rw [h, sub_self]⟩
      map_add' := fun x y => Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun c x => Subtype.ext (by simp [map_smul, smul_sub]) }
  let fwdRaw : (ℚ_[ℓ] ⊗[ℤ_[ℓ]] B) →ₗ[ℚ_[ℓ]] V :=
    TensorProduct.AlgebraTensorModule.map LinearMap.id B.subtype
  let bwdRaw : V →ₗ[ℚ_[ℓ]] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] B) :=
    TensorProduct.AlgebraTensorModule.map LinearMap.id projB
  let fwdB : (ℚ_[ℓ] ⊗[ℤ_[ℓ]] B) →ₗ[ℚ_[ℓ]] LinearMap.ker eV :=
    LinearMap.codRestrict (LinearMap.ker eV) fwdRaw fun w => by
      induction w using TensorProduct.inductionOn with
      | tmul a b =>
        rw [LinearMap.mem_ker]
        change a ⊗ₜ[ℤ_[ℓ]] e b.1 = 0
        rw [LinearMap.mem_ker.mp b.2, TensorProduct.tmul_zero]
      | add x y hx hy =>
        rw [fwdRaw.map_add x y]; exact (LinearMap.ker eV).add_mem hx hy
  let bwdB : LinearMap.ker eV →ₗ[ℚ_[ℓ]] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] B) :=
    bwdRaw.comp (LinearMap.ker eV).subtype
  let equivKerV : (ℚ_[ℓ] ⊗[ℤ_[ℓ]] B) ≃ₗ[ℚ_[ℓ]] LinearMap.ker eV :=
    LinearEquiv.ofLinearMap fwdB bwdB
      (by
        apply LinearMap.ext; rintro ⟨v, hv⟩
        apply Subtype.ext
        have hstep : ∀ w : V, fwdRaw (bwdRaw w) = w - eV w := by
          intro w
          induction w using TensorProduct.inductionOn with
          | tmul a x =>
            change a ⊗ₜ[ℤ_[ℓ]] (x - e x) = a ⊗ₜ[ℤ_[ℓ]] x - a ⊗ₜ[ℤ_[ℓ]] e x
            exact TensorProduct.tmul_sub a x (e x)
          | add x y hx hy =>
            have h1 : bwdRaw (x + y) = bwdRaw x + bwdRaw y := map_add bwdRaw x y
            have h2 : fwdRaw (bwdRaw x + bwdRaw y) = fwdRaw (bwdRaw x) + fwdRaw (bwdRaw y) :=
              map_add fwdRaw _ _
            have h3 : eV (x + y) = eV x + eV y := map_add eV x y
            rw [h1, h2, h3, hx, hy]
            have habel : ∀ (a b c d : V), a - c + (b - d) = a + b - (c + d) := fun a b c d => by abel
            exact habel x y (eV x) (eV y)
        change fwdRaw (bwdRaw v) = v
        rw [hstep v, LinearMap.mem_ker.mp hv, sub_zero])
      (by
        apply LinearMap.ext; intro w
        change bwdB (fwdB w) = w
        induction w using TensorProduct.inductionOn with
        | tmul a b =>
          change a ⊗ₜ[ℤ_[ℓ]] projB b.1 = a ⊗ₜ[ℤ_[ℓ]] b
          congr 1
          apply Subtype.ext
          change b.1 - e b.1 = b.1
          rw [LinearMap.mem_ker.mp b.2, sub_zero]
        | add x y hx hy => rw [map_add, map_add, hx, hy])
  have hfinrankV :
      Module.finrank ℚ_[ℓ] (V ⧸ fixedBySubgroup (elladicH1Rep C ℓ) H) = rB := by
    rw [← heV_range, (quotRangeEquivKerOfIdem eV heV_idem).finrank_eq, ← equivKerV.finrank_eq]
    let bB : Module.Basis (Fin rB) ℤ_[ℓ] B := Module.finBasis ℤ_[ℓ] B
    let bQB : Module.Basis (Fin rB) ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] B) := bB.baseChange ℚ_[ℓ]
    rw [Module.finrank_eq_card_basis bQB, Fintype.card_fin]
  -- Step 6: Compute `finrank (ZMod ℓ) (Vbar ⧸ Vbar^H) = rB`.
  let eBar : Vbar →ₗ[ZMod ℓ] Vbar :=
    ((Fintype.card Q : ZMod ℓ)⁻¹) • ∑ q : Q, q.1.toLinearMap
  have heBar_app : ∀ v : Vbar, eBar v = ((Fintype.card Q : ZMod ℓ)⁻¹) • ∑ q : Q, q.1 v :=
    fun v => by simp [eBar]
  have heBar_smul : ∀ (q : Q) (v : Vbar), q.1 (eBar v) = eBar v := by
    intro q v
    rw [heBar_app, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft q) _ _ fun q' => ?_
    rfl
  have heBar_fixed : ∀ v : Vbar, (∀ q : Q, q.1 v = v) → eBar v = v := by
    intro v hv
    rw [heBar_app]
    simp_rw [hv, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (ZMod ℓ), smul_smul,
      inv_mul_cancel₀ hQ_ne_zero_mod, one_smul]
  have heBar_idem : eBar.comp eBar = eBar := by
    apply LinearMap.ext; intro v
    exact heBar_fixed (eBar v) fun q => heBar_smul q v
  have heBar_range : LinearMap.range eBar = fixedBySubgroup (etaleH1Rep C ℓ) H := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩ σ hσ
      exact heBar_smul (ρBarH.rangeRestrict ⟨σ, hσ⟩) w
    · intro hv
      refine ⟨v, heBar_fixed v fun q => ?_⟩
      obtain ⟨σ, hσ⟩ := q.2
      rw [← hσ]
      exact hv σ.1 σ.2
  -- Reduction homomorphism `redBar : Λ →+ Vbar` intertwining `ρΛQ` with `q.1` and `e` with `eBar`.
  let redBar : Λ →+ Vbar :=
    (etaleH1PowOneEquiv X ℓ).toAddMonoidHom.comp ((towerLimEval1 S).comp Ψ.toAddMonoidHom)
  have hredBar_surj : Function.Surjective redBar :=
    (etaleH1PowOneEquiv X ℓ).surjective.comp
      ((towerLimEval1_surjective S hsurj).comp Ψ.surjective)
  have hredBar_ker : ∀ x : Λ, redBar x = 0 ↔ ∃ y : Λ, x = (ℓ : ℤ_[ℓ]) • y := by
    intro x
    have hzero : redBar x = 0 ↔ towerLimEval1 S (Ψ x) = 0 :=
      AddEquiv.map_eq_zero_iff (etaleH1PowOneEquiv X ℓ)
    rw [hzero, ker_towerLimEval1_eq_smul S hfin hfree hrank hsurj]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Ψ.symm y, ?_⟩
      apply Ψ.injective
      rw [map_smul, Ψ.apply_symm_apply]
      exact hy
    · rintro ⟨y, rfl⟩
      exact ⟨Ψ y, map_smul Ψ (ℓ : ℤ_[ℓ]) y⟩
  have hredBar_equiv : ∀ (q : Q) (x : Λ), redBar (ρΛQ q x) = q.1 (redBar x) := by
    intro q x
    obtain ⟨σ, hσ⟩ := q.2
    have hq : q = ρBarH.rangeRestrict σ := Subtype.ext hσ.symm
    rw [hq, hρΛQ_app σ]
    change etaleH1PowOneEquiv X ℓ ((Ψ (ellAdicAutOfSchemeIso X ℓ 1 (baseGalIso C σ.1) x)).1 1) =
      etaleH1AutOfIso X (ZMod ℓ) (baseGalIso C σ.1) (etaleH1PowOneEquiv X ℓ ((Ψ x).1 1))
    rw [hΨ_aut (baseGalIso C σ.1) x 1]
    exact etaleH1PowOneEquiv_aut X ℓ (baseGalIso C σ.1) ((Ψ x).1 1)
  have hredBar_e : ∀ x : Λ, redBar (e x) = eBar (redBar x) := by
    intro x
    have hmul_Λ : (Fintype.card Q : ℕ) • e x = ∑ q : Q, ρΛQ q x := by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], ← huQ_val, he_app, smul_smul]
      have hinv : (uQ : ℤ_[ℓ]) * invQ = 1 := Units.mul_inv uQ
      rw [hinv, one_smul]
    have hmul_bar : (Fintype.card Q : ZMod ℓ) • redBar (e x) =
        (Fintype.card Q : ZMod ℓ) • eBar (redBar x) := by
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hmul_Λ, map_sum, heBar_app]
      simp_rw [hredBar_equiv]
      rw [smul_smul, mul_inv_cancel₀ hQ_ne_zero_mod, one_smul]
    have hinv := congrArg (((Fintype.card Q : ZMod ℓ)⁻¹) • ·) hmul_bar
    simpa only [smul_smul, inv_mul_cancel₀ hQ_ne_zero_mod, one_smul] using hinv
  -- Restrict `redBar` to `B = ker e →+ ker eBar`: surjective with kernel `(ℓ : ℤ_[ℓ]) • B`.
  let redB : B →+ LinearMap.ker eBar :=
    { toFun := fun b => ⟨redBar b.1, by
        rw [LinearMap.mem_ker, ← hredBar_e, LinearMap.mem_ker.mp b.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero redBar)
      map_add' := fun b₁ b₂ => Subtype.ext (map_add redBar b₁.1 b₂.1) }
  have hredB_surj : Function.Surjective redB := by
    rintro ⟨v, hv⟩
    obtain ⟨x, rfl⟩ := hredBar_surj v
    refine ⟨projB x, Subtype.ext ?_⟩
    change redBar (x - e x) = redBar x
    rw [map_sub, hredBar_e, LinearMap.mem_ker.mp hv, sub_zero]
  let LB : AddSubgroup B :=
    { carrier := { b | ∃ c : B, b = (ℓ : ℤ_[ℓ]) • c }
      add_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, (smul_add _ _ _).symm⟩
      zero_mem' := ⟨0, (smul_zero _).symm⟩
      neg_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨-c, (smul_neg _ _).symm⟩ }
  have hredB_ker : redB.ker = LB := by
    ext b
    constructor
    · intro hb
      have hb0 : redBar b.1 = 0 := congrArg Subtype.val hb
      obtain ⟨y, hy⟩ := (hredBar_ker b.1).mp hb0
      refine ⟨projB y, Subtype.ext ?_⟩
      change b.1 = (ℓ : ℤ_[ℓ]) • (y - e y)
      rw [smul_sub, ← hy, ← map_smul, ← hy, LinearMap.mem_ker.mp b.2, sub_zero]
    · rintro ⟨c, rfl⟩
      apply Subtype.ext
      exact (hredBar_ker ((ℓ : ℤ_[ℓ]) • c.1)).mpr ⟨c.1, rfl⟩
  have hcard_kerBar : Nat.card (LinearMap.ker eBar) = ℓ ^ rB := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective redB hredB_surj).toEquiv,
      hredB_ker]
    exact card_quot_smul_ell_padicInt (rfl : Module.finrank ℤ_[ℓ] B = rB)
  have hfinrankBar :
      Module.finrank (ZMod ℓ) (Vbar ⧸ fixedBySubgroup (etaleH1Rep C ℓ) H) = rB := by
    rw [← heBar_range, (quotRangeEquivKerOfIdem eBar heBar_idem).finrank_eq]
    have _ : Finite (LinearMap.ker eBar) := inferInstance
    have _ : Module.Finite (ZMod ℓ) (LinearMap.ker eBar) := Module.Finite.of_finite
    let bBar := Module.finBasis (ZMod ℓ) (LinearMap.ker eBar)
    have hcard_bBar : Nat.card (LinearMap.ker eBar) = ℓ ^ Module.finrank (ZMod ℓ) (LinearMap.ker eBar) := by
      have _ : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
      rw [Nat.card_congr bBar.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    exact Nat.pow_right_injective (Fact.out : ℓ.Prime).one_lt (hcard_bBar.symm.trans hcard_kerBar)
  exact hfinrankV.trans hfinrankBar.symm

end ReynoldsSplitting

/-! ## Section 4: Wild Conductor Invariance from Mod-`ℓ` Galois Isomorphism -/

section WildConductorInvariance

/-- A `Gal(K̄/K)`-equivariant `ZMod ℓ`-linear isomorphism on `H¹_ét(-_{K̄}, ZMod ℓ)` preserves the
wild conductor exponent `wildConductorExponent p - ℓ` when `p ≠ ℓ`. -/
theorem wildConductorExponent_eq_of_etaleH1_modL_equiv (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (C C' : SmoothCurve K)
    (e : etaleH1 (geomBaseChange C) (ZMod ℓ) ≃ₗ[ZMod ℓ]
      etaleH1 (geomBaseChange C') (ZMod ℓ))
    (he : ∀ (σ : Field.absoluteGaloisGroup K) (x : etaleH1 (geomBaseChange C) (ZMod ℓ)),
      etaleH1AutOfIso (geomBaseChange C') (ZMod ℓ) (baseGalIso C' σ) (e x) =
        e (etaleH1AutOfIso (geomBaseChange C) (ZMod ℓ) (baseGalIso C σ) x)) :
    wildConductorExponent p C ℓ = wildConductorExponent p C' ℓ := by
  have hcodim : ∀ (u : ℝ), 0 < u →
      Module.finrank ℚ_[ℓ]
          (elladicH1 C ℓ ⧸
            fixedBySubgroup (elladicH1Rep C ℓ) (absUpperRamificationGroup p K u)) =
        Module.finrank ℚ_[ℓ]
          (elladicH1 C' ℓ ⧸
            fixedBySubgroup (elladicH1Rep C' ℓ) (absUpperRamificationGroup p K u)) := by
    intro u hu
    rw [finrank_elladicH1_quot_fixedBy_eq_modL p ℓ hpℓ C hu,
      finrank_elladicH1_quot_fixedBy_eq_modL p ℓ hpℓ C' hu]
    let H := absUpperRamificationGroup p K u
    let pH := fixedBySubgroup (etaleH1Rep C ℓ) H
    let qH := fixedBySubgroup (etaleH1Rep C' ℓ) H
    have hmap_le : pH ≤ qH.comap e.toLinearMap := by
      intro x hx σ hσ
      change etaleH1AutOfIso (geomBaseChange C') (ZMod ℓ) (baseGalIso C' σ) (e x) = e x
      exact (he σ x).trans (congrArg e (hx σ hσ))
    have hmap_symm_le : qH ≤ pH.comap e.symm.toLinearMap := by
      intro y hy σ hσ
      apply e.injective
      change e (etaleH1AutOfIso (geomBaseChange C) (ZMod ℓ) (baseGalIso C σ) (e.symm y)) = e (e.symm y)
      rw [← he σ (e.symm y), e.apply_symm_apply]
      exact hy σ hσ
    let eQ : (etaleH1 (geomBaseChange C) (ZMod ℓ) ⧸ pH) ≃ₗ[ZMod ℓ]
        (etaleH1 (geomBaseChange C') (ZMod ℓ) ⧸ qH) :=
      LinearEquiv.ofLinearMap
        (Submodule.mapQ pH qH e.toLinearMap hmap_le)
        (Submodule.mapQ qH pH e.symm.toLinearMap hmap_symm_le)
        (by apply Submodule.linearMap_qext; apply LinearMap.ext; intro y; simp)
        (by apply Submodule.linearMap_qext; apply LinearMap.ext; intro x; simp)
    exact eQ.finrank_eq
  exact swanConductor_congr_codim p K (elladicH1Rep C ℓ) (elladicH1Rep C' ℓ) hcodim

/-- Additive-equivalence version of `wildConductorExponent_eq_of_etaleH1_modL_equiv`
(since any `AddEquiv` of `ZMod ℓ`-modules is automatically `ZMod ℓ`-linear). -/
theorem wildConductorExponent_eq_of_etaleH1_modL_addEquiv (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (C C' : SmoothCurve K)
    (e : etaleH1 (geomBaseChange C) (ZMod ℓ) ≃+
      etaleH1 (geomBaseChange C') (ZMod ℓ))
    (he : ∀ (σ : Field.absoluteGaloisGroup K) (x : etaleH1 (geomBaseChange C) (ZMod ℓ)),
      etaleH1AutOfIso (geomBaseChange C') (ZMod ℓ) (baseGalIso C' σ) (e x) =
        e (etaleH1AutOfIso (geomBaseChange C) (ZMod ℓ) (baseGalIso C σ) x)) :
    wildConductorExponent p C ℓ = wildConductorExponent p C' ℓ :=
  wildConductorExponent_eq_of_etaleH1_modL_equiv p ℓ hpℓ C C'
    (addEquivToZModLinearEquiv ℓ e) he

/-- **Boundedness of the Swan conductor Riemann-sum set for `elladicH1Rep C ℓ`**:
because wild inertia acts on `H¹_ét(C_{K̄}, ZMod ℓ)` through a finite normal extension `M / K`
and `finrank_{ℚ_[ℓ]}(V / V^{G_K^u}) = finrank_{ZMod ℓ}(V̄ / V̄^{G_K^u})` for `u > 0`, the codimension
vanishes for `u > φ_{M/K}(N - 1)`. Consequently the `sSup` defining `wildConductorExponent p C ℓ`
is bounded above and never triggers the unbounded-set fallback `0`. -/
theorem bddAbove_swanConductor_elladicH1Rep (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (C : SmoothCurve K) :
    BddAbove { s : ℝ | ∃ (n : ℕ) (q : Fin (n + 1) → ℚ),
      q 0 = 0 ∧ StrictMono q ∧
      s = ∑ k : Fin n, ((q k.succ - q k.castSucc : ℚ) : ℝ) *
        (Module.finrank ℚ_[ℓ]
          (elladicH1 C ℓ ⧸
            fixedBySubgroup (elladicH1Rep C ℓ)
              (absUpperRamificationGroup p K (q k.succ : ℝ))) : ℝ) } := by
  obtain ⟨M, hfinM, hnormM, htriv⟩ :=
    exists_finite_normal_wildInertia_trivial_etaleH1 p ℓ hpℓ C 1
  have _ : FiniteDimensional K M := hfinM
  have _ : Normal K M := hnormM
  let N : ℕ := max 1 (ramificationBound p K M)
  let U : ℝ := herbrandPhi p K M (N - 1 : ℕ)
  have hU_nonneg : 0 ≤ U := by
    dsimp only [U]
    rw [← herbrandPhi_zero p K M]
    exact (herbrandPhi_strictMono p K M).monotone (Nat.cast_nonneg _)
  have hzero : ∀ u : ℝ, U < u →
      Module.finrank ℚ_[ℓ]
        (elladicH1 C ℓ ⧸
          fixedBySubgroup (elladicH1Rep C ℓ) (absUpperRamificationGroup p K u)) = 0 := by
    intro u hUu
    have hu : 0 < u := lt_of_le_of_lt hU_nonneg hUu
    rw [finrank_elladicH1_quot_fixedBy_eq_modL p ℓ hpℓ C hu]
    have htop : fixedBySubgroup (etaleH1Rep C ℓ) (absUpperRamificationGroup p K u) = ⊤ := by
      ext v
      simp only [Submodule.mem_top, iff_true]
      intro τ hτ
      have hτ_wild : τ ∈ absWildInertia p K := absUpperRamificationGroup_le_absWildInertia p hu hτ
      have hτM : PadicAlgClExt.absGalRestrictHom p K M τ ∈ upperRamificationGroup p K M u := hτ M
      have hle : upperRamificationGroup p K M u ≤
          @lowerRamificationGroup K M _ _ (FiniteDimensional.complete ℚ_[p] K) _ _ _
            (Algebra.IsAlgebraic.of_finite K M) N :=
        upperRamificationGroup_le_of_lt p K M (le_max_left 1 _) hUu
      have hbot : @lowerRamificationGroup K M _ _ (FiniteDimensional.complete ℚ_[p] K) _ _ _
          (Algebra.IsAlgebraic.of_finite K M) N = ⊥ :=
        lowerRamificationGroup_eq_bot_of_ge p K M (le_max_right 1 _)
      have hres1 : PadicAlgClExt.absGalRestrictHom p K M τ = 1 :=
        Subgroup.mem_bot.mp (hbot ▸ hle hτM)
      have hid1 := htriv τ hτ_wild hres1
      obtain ⟨w, rfl⟩ := (etaleH1PowOneEquiv (geomBaseChange C) ℓ).surjective v
      change etaleH1AutOfIso (geomBaseChange C) (ZMod ℓ) (baseGalIso C τ)
        (etaleH1PowOneEquiv (geomBaseChange C) ℓ w) = etaleH1PowOneEquiv (geomBaseChange C) ℓ w
      rw [← etaleH1PowOneEquiv_aut, hid1, LinearMap.id_apply]
    rw [htop, finrank_quotient_top_eq_zero]
  have _ : Module.Finite ℚ_[ℓ] (elladicH1 C ℓ) := (elladicH1_torsion_bridge p ℓ C).1
  let D : ℝ := (Module.finrank ℚ_[ℓ] (elladicH1 C ℓ) : ℝ)
  have hdim_le : ∀ u : ℝ,
      (Module.finrank ℚ_[ℓ]
        (elladicH1 C ℓ ⧸
          fixedBySubgroup (elladicH1Rep C ℓ) (absUpperRamificationGroup p K u)) : ℝ) ≤ D := by
    intro u
    have hadd := (fixedBySubgroup (elladicH1Rep C ℓ)
      (absUpperRamificationGroup p K u)).finrank_quotient_add_finrank
    have hle_nat : Module.finrank ℚ_[ℓ]
        (elladicH1 C ℓ ⧸
          fixedBySubgroup (elladicH1Rep C ℓ) (absUpperRamificationGroup p K u)) ≤
        Module.finrank ℚ_[ℓ] (elladicH1 C ℓ) := by omega
    exact Nat.cast_le.mpr hle_nat
  have htele : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
      ∑ k : Fin m, (f k.succ - f k.castSucc) = f (Fin.last m) - f 0 := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have hsum : ∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc) =
          ∑ i : Fin m, (f i.succ.castSucc - f i.castSucc.castSucc) :=
        Finset.sum_congr rfl fun i _ => by
          have : i.castSucc.succ = i.succ.castSucc := by ext; simp
          rw [this]
      rw [hsum, ih (fun i => f i.castSucc)]
      have h2 : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
      have h0 : (0 : Fin (m + 1)).castSucc = 0 := by ext; simp
      rw [h2, h0]
      ring
  refine ⟨U * D, ?_⟩
  rintro s ⟨n, q, hq0, hqm, rfl⟩
  have hterm : ∀ k : Fin n,
      ((q k.succ - q k.castSucc : ℚ) : ℝ) *
        (Module.finrank ℚ_[ℓ]
          (elladicH1 C ℓ ⧸
            fixedBySubgroup (elladicH1Rep C ℓ)
              (absUpperRamificationGroup p K (q k.succ : ℝ))) : ℝ) ≤
      (min (q k.succ : ℝ) U - min (q k.castSucc : ℝ) U) * D := by
    intro k
    have hlt : (q k.castSucc : ℝ) < (q k.succ : ℝ) := by
      exact_mod_cast hqm Fin.castSucc_lt_succ
    by_cases hle : (q k.succ : ℝ) ≤ U
    · rw [min_eq_left hle, min_eq_left (hlt.le.trans hle), Rat.cast_sub]
      exact mul_le_mul_of_nonneg_left (hdim_le _) (sub_nonneg.mpr hlt.le)
    · rw [hzero _ (lt_of_not_ge hle), Nat.cast_zero, mul_zero]
      exact mul_nonneg (sub_nonneg.mpr (min_le_min_right U hlt.le)) (Nat.cast_nonneg _)
  calc ∑ k : Fin n, ((q k.succ - q k.castSucc : ℚ) : ℝ) *
        (Module.finrank ℚ_[ℓ]
          (elladicH1 C ℓ ⧸
            fixedBySubgroup (elladicH1Rep C ℓ)
              (absUpperRamificationGroup p K (q k.succ : ℝ))) : ℝ)
      ≤ ∑ k : Fin n, (min (q k.succ : ℝ) U - min (q k.castSucc : ℝ) U) * D :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (∑ k : Fin n, (min (q k.succ : ℝ) U - min (q k.castSucc : ℝ) U)) * D :=
        (Finset.sum_mul ..).symm
    _ = (min (q (Fin.last n) : ℝ) U - min (q 0 : ℝ) U) * D := by
        rw [htele n (fun i => min (q i : ℝ) U)]
    _ ≤ U * D := by
        have h0 : min (q 0 : ℝ) U = 0 := by rw [hq0, Rat.cast_zero, min_eq_left hU_nonneg]
        rw [h0, sub_zero]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)

end WildConductorInvariance

end SimplyBranched.Conductors.Kisin
