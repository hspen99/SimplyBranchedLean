/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.Kisin.WildModLReduction
public import SimplyBranched.Conductors.Kisin.FiniteEtaleRepresentingScheme
public import SimplyBranched.Conductors.Kisin.FibreStalkComparison
public import SimplyBranched.Conductors.Kisin.PadicTrivialization

/-!
# Kisin's `p`-Adic Local Constancy of Wild Conductors in Families

Combines the four components (`WildModLReduction`, `FiniteEtaleRepresentingScheme`,
`FibreStalkComparison`, `PadicTrivialization`) to prove `kisin_local_constancy`:

1. Restrict `T` to a Noetherian affine open neighborhood `U ∋ t₀` where `ℓ` is a unit
   (`exists_noetherian_affineOpen_unit`).
2. Represent `R¹ (q_U)_* (ZMod ℓ)` by a finite étale `U`-scheme `e : Y ⟶ U` with Yoneda-induced
   addition `addY : Y ×_U Y ⟶ Y` (`exists_representingFiniteEtaleData`).
3. Trivialize `Y` over a `p`-adic open neighborhood `W_U ⊆ U(K)` of `t₀_U` to obtain
   `Gal(K̄/K)`-equivariant `addY`-preserving bijections `Y_{t₀}(K̄) ≃ Y_t(K̄)` for all `t ∈ W_U`
   (`exists_padic_nhds_geomFibre_equiv`).
4. Push `W_U` along the open embedding `U(K) ↪ T(K)` (`isOpenEmbedding_of_isOpenImmersion`),
   transfer `Y_{t₀}(K̄) ≃ Y_t(K̄)` via proper base change (`geomFibreEquivEtaleH1`) to a
   `Gal(K̄/K)`-equivariant additive isomorphism
   `H¹_ét((qT.fibre t)_{K̄}, ZMod ℓ) ≃+ H¹_ét((qT.fibre t₀)_{K̄}, ZMod ℓ)`, and apply mod-`ℓ`
   reduction (`wildConductorExponent_eq_of_etaleH1_modL_addEquiv`) to conclude
   `wildConductorExponent p (qT.fibre t.1) ℓ = wildConductorExponent p (qT.fibre t₀.1) ℓ`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.Kisin

open AlgebraicGeometry CategoryTheory Limits
open SimplyBranched SimplyBranched.Padic SimplyBranched.WildConductor SimplyBranched.Conductors.DDMM

universe u

/-- Purely algebraic transport of an additive equivalence along an addition-preserving bijection
between two sets equipped with equivalences to additive types. -/
private def transferAddEquiv {A B C D : Type*} [Add C] [Add D]
    (addA : A → A → A) (addB : B → B → B)
    (eA : A ≃ C) (heA : ∀ x y, eA (addA x y) = eA x + eA y)
    (eB : B ≃ D) (heB : ∀ x y, eB (addB x y) = eB x + eB y)
    (f : A ≃ B) (hf : ∀ x y, f (addA x y) = addB (f x) (f y)) :
    D ≃+ C where
  toEquiv := eB.symm.trans (f.symm.trans eA)
  map_add' x₁ x₂ := by
    let a₁ := f.symm (eB.symm x₁)
    let a₂ := f.symm (eB.symm x₂)
    have h1 : eB (addB (eB.symm x₁) (eB.symm x₂)) = x₁ + x₂ := by
      rw [heB, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h2 : eB.symm (x₁ + x₂) = addB (eB.symm x₁) (eB.symm x₂) :=
      eB.injective (by rw [Equiv.apply_symm_apply, h1])
    have h3 : f (addA a₁ a₂) = addB (eB.symm x₁) (eB.symm x₂) := by
      rw [hf, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h4 : f.symm (eB.symm (x₁ + x₂)) = addA a₁ a₂ :=
      f.injective (by rw [Equiv.apply_symm_apply, h2, h3])
    show eA (f.symm (eB.symm (x₁ + x₂))) = eA a₁ + eA a₂
    rw [h4, heA]

private lemma transferAddEquiv_equivariant {G A B C D : Type*} [Add C] [Add D]
    (addA : A → A → A) (addB : B → B → B)
    (actA : G → A → A) (actB : G → B → B) (actC : G → C → C) (actD : G → D → D)
    (eA : A ≃ C) (heA : ∀ x y, eA (addA x y) = eA x + eA y)
    (heA_act : ∀ g x, eA (actA g x) = actC g (eA x))
    (eB : B ≃ D) (heB : ∀ x y, eB (addB x y) = eB x + eB y)
    (heB_act : ∀ g x, eB (actB g x) = actD g (eB x))
    (f : A ≃ B) (hf : ∀ x y, f (addA x y) = addB (f x) (f y))
    (hf_act : ∀ g x, f (actA g x) = actB g (f x))
    (g : G) (x : D) :
    actC g (transferAddEquiv addA addB eA heA eB heB f hf x) =
      transferAddEquiv addA addB eA heA eB heB f hf (actD g x) := by
  let a := f.symm (eB.symm x)
  show actC g (eA a) = eA (f.symm (eB.symm (actD g x)))
  rw [← heA_act g a]
  congr 1
  apply f.injective
  rw [Equiv.apply_symm_apply, hf_act g a]
  apply eB.injective
  simp only [a, heB_act, Equiv.apply_symm_apply]

/-- **Kisin's `p`-adic local constancy of wild conductors in families** (for `p ≠ ℓ` primes):
for a relative smooth proper curve `qT` over a scheme `T` locally of finite type over a finite
extension `K / ℚ_[p]` and a `K`-point `t₀ ∈ T(K)`, the wild conductor exponent
`wildConductorExponent p (qT.fibre t.1) ℓ` is constant on a `p`-adic neighborhood of `t₀`. -/
theorem kisin_local_constancy (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {T : Scheme.{u}} {strT : T ⟶ Spec (.of K)} [LocallyOfFiniteType strT]
    (qT : RelativeSmoothCurve T) (t₀ : KPointOver strT) :
    ∀ᶠ t in @nhds _ (@padicTopology K _ _ T strT) t₀,
      wildConductorExponent p (qT.fibre t.1) ℓ = wildConductorExponent p (qT.fibre t₀.1) ℓ := by
  let _ := padicTopology strT
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hℓK : IsUnit (ℓ : K) :=
    Ne.isUnit (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  -- Step 1: Choose a Noetherian affine open `U ∋ t₀` where `ℓ` is invertible.
  obtain ⟨U, hU_aff, ht₀U, hU_noeth, hℓU⟩ := exists_noetherian_affineOpen_unit hℓK strT t₀
  have _ : IsAffine U.toScheme := hU_aff
  have _ : IsNoetherian U.toScheme := hU_noeth
  let strU : U.toScheme ⟶ Spec (.of K) := U.ι ≫ strT
  let _ := padicTopology strU
  let qU : RelativeSmoothCurve U.toScheme := qT.baseChange U.ι
  -- Lift `t₀` to `t₀U : KPointOver strU`.
  have hsub₀ : Set.range t₀.1 ⊆ Set.range U.ι := by
    rintro _ ⟨pt, rfl⟩
    rw [Subsingleton.elim pt (specFieldPoint K), Scheme.Opens.range_ι]
    exact ht₀U
  let t₀U : KPointOver strU :=
    ⟨IsOpenImmersion.lift U.ι t₀.1 hsub₀, by
      dsimp only [strU]
      rw [← Category.assoc, IsOpenImmersion.lift_fac, t₀.2]⟩
  have ht₀U_ι : t₀U.1 ≫ U.ι = t₀.1 := IsOpenImmersion.lift_fac U.ι t₀.1 hsub₀
  -- Step 2: Represent `R¹ (q_U)_* (ZMod ℓ)` by a finite étale `U`-scheme `Y` with `addY`.
  obtain ⟨data⟩ := exists_representingFiniteEtaleData qU ℓ hℓU
  have _ : IsFinite data.Y.hom := data.isFinite
  have _ : Etale data.Y.hom := data.Y.prop
  -- Step 3: `p`-adic local trivialization of `(data.Y, data.addY)` around `t₀U`.
  obtain ⟨W_U, hW_U_open, ht₀_W_U, htriv⟩ :=
    exists_padic_nhds_geomFibre_equiv (U := U.toScheme) p data.Y.hom data.addY data.addY_comp t₀U
  -- Step 4: Push `W_U` forward to an open neighborhood `W ⊆ T(K)` of `t₀` via `KPointOver.map U.ι`.
  have hopenEmb := isOpenEmbedding_of_isOpenImmersion U.ι (rfl : U.ι ≫ strT = strU)
  let W : Set (KPointOver strT) := KPointOver.map U.ι (rfl : U.ι ≫ strT = strU) '' W_U
  have hW_open : @IsOpen _ (padicTopology strT) W :=
    hopenEmb.isOpenMap W_U hW_U_open
  have ht₀_W : t₀ ∈ W := ⟨t₀U, ht₀_W_U, Subtype.ext ht₀U_ι⟩
  -- Step 5: On `W`, transfer the geometric-fibre equivalence to `etaleH1` and apply mod-`ℓ` reduction.
  filter_upwards [@IsOpen.mem_nhds _ (padicTopology strT) t₀ W hW_open ht₀_W] with t ht
  obtain ⟨tU, htU_W, htU_eq⟩ := ht
  have htU_ι : tU.1 ≫ U.ι = t.1 := congrArg Subtype.val htU_eq
  obtain ⟨f, hf_gal, hf_add⟩ := htriv tU htU_W
  exact wildConductorExponent_eq_of_etaleH1_modL_addEquiv p ℓ hpℓ (qT.fibre t.1) (qT.fibre t₀.1)
    (transferAddEquiv
      (geomFibreAdd (U := U.toScheme) data.Y.hom data.addY data.addY_comp)
      (geomFibreAdd (U := U.toScheme) data.Y.hom data.addY data.addY_comp)
      (geomFibreEquivEtaleH1 qT U ℓ data t₀ t₀U ht₀U_ι)
      (geomFibreEquivEtaleH1_add qT U ℓ data t₀ t₀U ht₀U_ι)
      (geomFibreEquivEtaleH1 qT U ℓ data t tU htU_ι)
      (geomFibreEquivEtaleH1_add qT U ℓ data t tU htU_ι)
      f hf_add)
    (transferAddEquiv_equivariant
      (geomFibreAdd (U := U.toScheme) data.Y.hom data.addY data.addY_comp)
      (geomFibreAdd (U := U.toScheme) data.Y.hom data.addY data.addY_comp)
      (geomFibreGalAct (U := U.toScheme) data.Y.hom)
      (geomFibreGalAct (U := U.toScheme) data.Y.hom)
      (fun σ => etaleH1AutOfIso (geomBaseChange (qT.fibre t₀.1)) (ZMod ℓ)
        (baseGalIso (qT.fibre t₀.1) σ))
      (fun σ => etaleH1AutOfIso (geomBaseChange (qT.fibre t.1)) (ZMod ℓ)
        (baseGalIso (qT.fibre t.1) σ))
      (geomFibreEquivEtaleH1 qT U ℓ data t₀ t₀U ht₀U_ι)
      (geomFibreEquivEtaleH1_add qT U ℓ data t₀ t₀U ht₀U_ι)
      (geomFibreEquivEtaleH1_galAct qT U ℓ data t₀ t₀U ht₀U_ι)
      (geomFibreEquivEtaleH1 qT U ℓ data t tU htU_ι)
      (geomFibreEquivEtaleH1_add qT U ℓ data t tU htU_ι)
      (geomFibreEquivEtaleH1_galAct qT U ℓ data t tU htU_ι)
      f hf_add hf_gal)

end SimplyBranched.Conductors.Kisin
