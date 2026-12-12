/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreNormFibersHelpers

/-!
# Algebraic Fiber Identifications of `ν : ∐ C_v ⟶ X₀` Over `specChartX₀ i`

Identifies `chartPreimageRingHom i : coverRing S i ⊗[𝒪_L] k̄ →ₐ[k̄] chartPreimageRing i` on all 3 chart types:
1. `prodCompChartEquivQuad`: product of `compChartRing` over vertices with fixed `vertexCluster v = s`
   is isomorphic to `QuadExt (Localization.Away d) g`.
2. `chartPreimageRingHom_bijective_inf_sm`: on `i = ∞` and `i = s^{sm}`, `chartPreimageRingHom i` is bijective
   (hence `Spec.map` is an isomorphism).
3. `chartPreimageAnEquivProd`, `chartPreimageAnEquivProd_comp_even`, and `chartPreimageAnEquivProd_comp_odd`:
   on `i = t^{an}`, identifies `chartPreimageRing (t^{an}) ≃ₐ[k̄] D₁ × D₂` compatibly with
   `Subalgebra.val : AlgFiberProd π₁ π₂ →ₐ[k̄] D₁ × D₂`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial TensorProduct IntermediateField

universe u

section SpecialFibreNormFibersAbstractLocal

/-- Definitional `k`-algebra cast `F v α₁ ≃ₐ[k] F v α₂` along `h : α₁ = α₂`. -/
def piFiberCastEquiv {k : Type u} [CommRing k] {V : Type u} {A : V → Type u}
    (F : ∀ v, A v → Type u) [∀ v α, CommRing (F v α)] [∀ v α, Algebra k (F v α)]
    {v : V} {α₁ α₂ : A v} (h : α₁ = α₂) : F v α₁ ≃ₐ[k] F v α₂ := by
  subst h; exact AlgEquiv.refl

lemma isUnit_two_of_ne_zero {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (h2 : (2 : k) ≠ 0) : IsUnit (2 : A) := by
  rw [← map_ofNat (algebraMap k A) 2]
  exact (isUnit_iff_ne_zero.mpr h2).map (algebraMap k A)

lemma quadExt_eta {A : Type u} {h : A} (z : QuadExt A h) :
    (⟨z.fst, z.snd⟩ : QuadExt A h) = z := rfl

private lemma quadExt_eq_of_prod_eq {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (h2A : IsUnit (2 : A)) {g : A} (hg : g = 1) (p : A × A)
    (hcomm : ∀ r : k,
      ((quadExtOneEquivProd h2A).symm.toRingEquiv) (algebraMap k (A × A) r) =
      let _ : Algebra k (QuadExt A (1 : A)) := ((algebraMap A _).comp (algebraMap k A)).toAlgebra
      algebraMap k (QuadExt A (1 : A)) r)
    (z : QuadExt A g) (h1 : p.1 = z.fst + z.snd) (h2 : p.2 = z.fst - z.snd) :
    let _ : Algebra k (QuadExt A (1 : A)) := ((algebraMap A _).comp (algebraMap k A)).toAlgebra
    let _ : Algebra k (QuadExt A g) := ((algebraMap A _).comp (algebraMap k A)).toAlgebra
    (quadExtMapEquiv (AlgEquiv.refl (R := k) (A₁ := A)) hg.symm)
      ((AlgEquiv.ofRingEquiv (f := (quadExtOneEquivProd h2A).symm.toRingEquiv) hcomm) p) = z := by
  intro _ _
  apply (quadExtMapEquiv (AlgEquiv.refl (R := k) (A₁ := A)) hg).injective
  apply (quadExtOneEquivProd h2A).injective
  rw [quadExtOne_cancel h2A hg p hcomm]
  exact Prod.ext h1 h2

private lemma bijective_of_equiv_comp_eq {O k E : Type u}
    [CommRing O] [CommRing k] [Algebra O k] [CommRing E] [Algebra O E]
    {S₁ S₂ : Subalgebra O E} (hS : S₁ = S₂)
    {B C : Type u} [CommRing B] [CommRing C]
    (f : (S₁ ⊗[O] k) →+* B) (eTarget : B ≃+* C) (eSrc : (S₂ ⊗[O] k) ≃+* C)
    (hcomp : ∀ x : S₂ ⊗[O] k, eTarget (f (hS.symm ▸ x)) = eSrc x) :
    Function.Bijective f := by
  subst hS
  have heq : (f : _ → _) = eTarget.symm ∘ eSrc :=
    funext fun x => by dsimp only [Function.comp_apply]; rw [← hcomp x, eTarget.symm_apply_apply]
  rw [heq]; exact eTarget.symm.bijective.comp eSrc.bijective

lemma locAwayCastEquiv_oneSheet_of_subalg_heq_algHom {k O E : Type u}
    [CommRing k] [CommRing O] [Algebra O k] [CommRing E] [Algebra O E]
    {S₁ S₂ : Subalgebra O E} (hS : S₁ = S₂) {d₁ d₂ q₁ q₂ : k[X]} (hd : d₁ = d₂) (hq_eq : q₁ = q₂)
    (hq : algebraMap k[X] (Localization.Away d₁) q₁ = 1) :
    let _ : Algebra k (S₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (S₂ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
    let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ q₁)) := ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d₂) (algebraMap k[X] _ q₂)) := ((algebraMap (Localization.Away d₂) _).comp (algebraMap k _)).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d₁) (1 : Localization.Away d₁)) := ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
    ∀ {f : (S₁ ⊗[O] k) →ₐ[k] QuadExt (Localization.Away d₁) (algebraMap k[X] _ q₁)}
      {g : (S₂ ⊗[O] k) →ₐ[k] QuadExt (Localization.Away d₂) (algebraMap k[X] _ q₂)},
      HEq f g → ∀ (b : Bool) {x₁ : S₁ ⊗[O] k} {x₂ : S₂ ⊗[O] k}, HEq x₁ x₂ →
      locAwayCastEquiv hd ((quadExtOneSheetProj (k := k) b) (quadExtMapEquiv (AlgEquiv.refl (R := k) (A₁ := Localization.Away d₁)) hq (f x₁))) =
      if b then (g x₂).fst - (g x₂).snd else (g x₂).fst + (g x₂).snd := by
  subst hS; subst hd; subst hq_eq
  intro _ _ _ _ _ _ _ f g hfg b x₁ x₂ hx
  have hfg' := eq_of_heq hfg; subst hfg'; have hx' := eq_of_heq hx; subst hx'; cases b <;> rfl

lemma quadExtLocCastEquiv_of_subalg_heq_algHom {k O E : Type u}
    [CommRing k] [CommRing O] [Algebra O k] [CommRing E] [Algebra O E]
    {S₁ S₂ : Subalgebra O E} (hS : S₁ = S₂) {d₁ d₂ q₁ q₂ : k[X]} (hd : d₁ = d₂) (hq : q₁ = q₂) :
    let _ : Algebra k (S₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (S₂ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
    let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ q₁)) := ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d₂) (algebraMap k[X] _ q₂)) := ((algebraMap (Localization.Away d₂) _).comp (algebraMap k _)).toAlgebra
    ∀ {f : (S₁ ⊗[O] k) →ₐ[k] QuadExt (Localization.Away d₁) (algebraMap k[X] _ q₁)}
      {g : (S₂ ⊗[O] k) →ₐ[k] QuadExt (Localization.Away d₂) (algebraMap k[X] _ q₂)},
      HEq f g → ∀ {x₁ : S₁ ⊗[O] k} {x₂ : S₂ ⊗[O] k}, HEq x₁ x₂ →
      quadExtLocCastEquiv hd hq (f x₁) = g x₂ := by
  subst hS; subst hd; subst hq
  intro _ _ _ _ _ _ f g hfg x₁ x₂ hx
  have hfg' := eq_of_heq hfg; subst hfg'; have hx' := eq_of_heq hx; subst hx'; rfl

end SpecialFibreNormFibersAbstractLocal

section SpecialFibreNormFibers

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])

/-! ## Section 3: Algebraic Identification of `chartPreimageRingHom i` on All 3 Chart Types -/

private lemma chartPreimageFactorHom_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f) (s : ChartPreimageIdx f hR2 i) (α : CompChartIdx f s.1)
    (hα : s.2.choose = α) (hαi : compChartToChartIdx f hR2 s.1 α = i)
    (x : let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L) :
    piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2) hα
      (chartPreimageFactorHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i s x) =
      compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 s.1 α (hαi.symm ▸ x) := by
  subst hα
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  exact algHomCastDomain_apply
    (S := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    s.2.choose_spec
    (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 s.1 s.2.choose)
    x

private def chartPreimageSingleSplit (hR2 : 2 ≤ (polyRootSetIn L f).card) (i : ChartIdx L f)
    (s : ProperCluster L f) (αOf : ∀ v : ClusterVertex L f, vertexCluster f v = s → CompChartIdx f v)
    (hv_iff : ∀ v : ClusterVertex L f, (∃ α, compChartToChartIdx f hR2 v α = i) ↔ vertexCluster f v = s)
    (hchoose : ∀ u : { v : ClusterVertex L f // vertexCluster f v = s },
      (⟨u.1, (hv_iff u.1).mpr u.2⟩ : ChartPreimageIdx f hR2 i).2.choose = αOf u.1 u.2) :
    chartPreimageRing ϖ hϖ f hR2 i ≃ₐ[residueAlgCl L]
      (∀ u : { v : ClusterVertex L f // vertexCluster f v = s }, compChartRing ϖ hϖ f hR2 u.1 (αOf u.1 u.2)) where
  toFun g u := piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2) (hchoose u)
    (g ⟨u.1, (hv_iff u.1).mpr u.2⟩)
  invFun p u := (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2)
    (hchoose ⟨u.1, (hv_iff u.1).mp u.2⟩)).symm (p ⟨u.1, (hv_iff u.1).mp u.2⟩)
  left_inv g := by
    funext u; dsimp only
    exact (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2)
      (hchoose ⟨u.1, (hv_iff u.1).mp u.2⟩)).symm_apply_apply (g u)
  right_inv p := by
    funext u; dsimp only
    exact (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2) (hchoose u)).apply_symm_apply (p u)
  map_mul' _ _ := by
    funext u
    exact map_mul (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2) (hchoose u)) _ _
  map_add' _ _ := by
    funext u
    exact map_add (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2) (hchoose u)) _ _
  commutes' _ := by
    funext u
    exact (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2) (hchoose u)).commutes _

private lemma chartPreimageSingleSplit_ringHom (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f) (s : ProperCluster L f)
    (αOf : ∀ v : ClusterVertex L f, vertexCluster f v = s → CompChartIdx f v)
    (hv_iff : ∀ v : ClusterVertex L f, (∃ α, compChartToChartIdx f hR2 v α = i) ↔ vertexCluster f v = s)
    (hchoose : ∀ u : { v : ClusterVertex L f // vertexCluster f v = s },
      (⟨u.1, (hv_iff u.1).mpr u.2⟩ : ChartPreimageIdx f hR2 i).2.choose = αOf u.1 u.2)
    (u : { v : ClusterVertex L f // vertexCluster f v = s })
    (hαi : compChartToChartIdx f hR2 u.1 (αOf u.1 u.2) = i)
    (x : let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L) :
    chartPreimageSingleSplit ϖ hϖ f hR2 i s αOf hv_iff hchoose
        (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i x) u =
      compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 u.1 (αOf u.1 u.2)
        (hαi.symm ▸ x) :=
  chartPreimageFactorHom_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    i ⟨u.1, (hv_iff u.1).mpr u.2⟩ (αOf u.1 u.2) (hchoose u) hαi x

/-- Helper: product of `compChartRing` over vertices with fixed `vertexCluster v = s` is `≃ₐ[k̄] QuadExt (Away d) g`. -/
def prodCompChartEquivQuad (hp : 2 < p) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (s : ProperCluster L f)
    (αOf : ∀ v : ClusterVertex L f, vertexCluster f v = s → CompChartIdx f v)
    (d : (residueAlgCl L)[X]) (g : (residueAlgCl L)[X])
    (hd : ∀ v hv, compChartDenom ϖ hϖ f hR2 v (αOf v hv) = d)
    (hg : ∀ v hv, compChartPoly ϖ hϖ f v (αOf v hv) = g) :
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L) (QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] _ g)) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap (residueAlgCl L) _)).toAlgebra
    (∀ u : { v : ClusterVertex L f // vertexCluster f v = s },
      compChartRing ϖ hϖ f hR2 u.1 (αOf u.1 u.2)) ≃ₐ[residueAlgCl L]
      QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] (Localization.Away d) g) := by
  intro _ _
  let A := Localization.Away d
  let _ : Algebra (residueAlgCl L) A := ((algebraMap (residueAlgCl L)[X] A).comp Polynomial.C).toAlgebra
  by_cases hub : IsUberEven (polyRootSetIn L f) s.1
  · let su : UberEvenCluster L f := ⟨s.1, s.2.1, s.2.2, hub⟩
    let uF : { v : ClusterVertex L f // vertexCluster f v = s } := ⟨Sum.inr (su, false), rfl⟩
    let uT : { v : ClusterVertex L f // vertexCluster f v = s } := ⟨Sum.inr (su, true), rfl⟩
    have hg1 : g = 1 := (hg uF.1 uF.2).symm.trans (compChartPoly_eq_one_of_uberEven ϖ hϖ f su false _)
    have h2 : (2 : residueAlgCl L) ≠ 0 := resBar_two_ne_zero (L := L) hp
    let eF : compChartRing ϖ hϖ f hR2 uF.1 (αOf uF.1 uF.2) ≃ₐ[residueAlgCl L] A := locAwayCastEquiv (hd uF.1 uF.2)
    let eT : compChartRing ϖ hϖ f hR2 uT.1 (αOf uT.1 uT.2) ≃ₐ[residueAlgCl L] A := locAwayCastEquiv (hd uT.1 uT.2)
    let ePi : (∀ u : { v : ClusterVertex L f // vertexCluster f v = s },
        compChartRing ϖ hϖ f hR2 u.1 (αOf u.1 u.2)) ≃ₐ[residueAlgCl L] (A × A) :=
      { toFun := fun x => (eF (x uF), eT (x uT))
        invFun := fun p ⟨v, hv⟩ => by
          cases v with
          | inl sn => exact absurd ((congrArg (fun u : ProperCluster L f => u.1) hv).symm ▸ hub) sn.2.2.2
          | inr sb =>
              rcases sb with ⟨s', b⟩
              have hs' : s' = su := Subtype.ext (congrArg (fun u : ProperCluster L f => u.1) hv)
              subst hs'; cases b; exact eF.symm p.1; exact eT.symm p.2
        left_inv := fun x => by
          funext ⟨v, hv⟩; cases v with
          | inl sn => exact absurd ((congrArg (fun u : ProperCluster L f => u.1) hv).symm ▸ hub) sn.2.2.2
          | inr sb =>
              rcases sb with ⟨s', b⟩
              have hs' : s' = su := Subtype.ext (congrArg (fun u : ProperCluster L f => u.1) hv)
              subst hs'; cases b <;> dsimp <;> exact AlgEquiv.symm_apply_apply _ _
        right_inv := fun p => Prod.ext (eF.apply_symm_apply p.1) (eT.apply_symm_apply p.2)
        map_mul' := fun _ _ => Prod.ext (map_mul eF _ _) (map_mul eT _ _)
        map_add' := fun _ _ => Prod.ext (map_add eF _ _) (map_add eT _ _)
        commutes' := fun r => Prod.ext (eF.commutes r) (eT.commutes r) }
    have h2A : IsUnit (2 : A) := isUnit_two_of_ne_zero h2
    let _ : Algebra (residueAlgCl L) (QuadExt A (1 : A)) :=
      ((algebraMap A (QuadExt A (1 : A))).comp (algebraMap (residueAlgCl L) A)).toAlgebra
    let eQ : (A × A) ≃ₐ[residueAlgCl L] QuadExt A (algebraMap (residueAlgCl L)[X] A g) :=
      (AlgEquiv.ofRingEquiv (f := (quadExtOneEquivProd h2A).symm.toRingEquiv) (fun r => by
        apply (quadExtOneEquivProd h2A).injective
        change (quadExtOneEquivProd h2A) ((quadExtOneEquivProd h2A).symm _) = _
        rw [(quadExtOneEquivProd h2A).apply_symm_apply]
        exact Prod.ext (add_zero _).symm (sub_zero _).symm)).trans
        (quadExtMapEquiv (AlgEquiv.refl (R := residueAlgCl L) (A₁ := A))
          (by rw [hg1, map_one] : algebraMap (residueAlgCl L)[X] A g = 1).symm)
    exact ePi.trans eQ
  · let sn : NonUberEvenCluster L f := ⟨s.1, s.2.1, s.2.2, hub⟩
    let u0 : { v : ClusterVertex L f // vertexCluster f v = s } := ⟨Sum.inl sn, rfl⟩
    let e0 : compChartRing ϖ hϖ f hR2 u0.1 (αOf u0.1 u0.2) ≃ₐ[residueAlgCl L]
        QuadExt A (algebraMap (residueAlgCl L)[X] A g) := quadExtLocCastEquiv (hd u0.1 u0.2) (hg u0.1 u0.2)
    exact
      { toFun := fun x => e0 (x u0)
        invFun := fun q ⟨v, hv⟩ => by
          cases v with
          | inl s' =>
              have hs' : s' = sn := Subtype.ext (congrArg (fun u : ProperCluster L f => u.1) hv)
              subst hs'; exact e0.symm q
          | inr sb => exact absurd ((congrArg (fun u : ProperCluster L f => u.1) hv) ▸ sb.1.2.2.2) hub
        left_inv := fun x => by
          funext ⟨v, hv⟩; cases v with
          | inl s' =>
              have hs' : s' = sn := Subtype.ext (congrArg (fun u : ProperCluster L f => u.1) hv)
              subst hs'; exact e0.symm_apply_apply _
          | inr sb => exact absurd ((congrArg (fun u : ProperCluster L f => u.1) hv) ▸ sb.1.2.2.2) hub
        right_inv := fun q => e0.apply_symm_apply q
        map_mul' := fun _ _ => map_mul e0 _ _
        map_add' := fun _ _ => map_add e0 _ _
        commutes' := fun r => e0.commutes r }

private lemma dite_algEquiv_apply_right {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] {P : Prop} [Decidable P]
    (e₁ : P → (A ≃ₐ[k] B)) (e₂ : ¬P → (A ≃ₐ[k] B)) (h : ¬P) (x : A) :
    (dite P e₁ e₂) x = e₂ h x := by
  rw [dite_eq_right h]

private lemma prodCompChartEquivQuad_apply_not_uberEven (hp : 2 < p)
    (hR2 : 2 ≤ (polyRootSetIn L f).card) (s : ProperCluster L f)
    (αOf : ∀ v : ClusterVertex L f, vertexCluster f v = s → CompChartIdx f v)
    (d g : (residueAlgCl L)[X])
    (hd : ∀ v hv, compChartDenom ϖ hϖ f hR2 v (αOf v hv) = d)
    (hg : ∀ v hv, compChartPoly ϖ hϖ f v (αOf v hv) = g)
    (hnot : ¬ IsUberEven (polyRootSetIn L f) s.1)
    (p : ∀ u : { v : ClusterVertex L f // vertexCluster f v = s },
      compChartRing ϖ hϖ f hR2 u.1 (αOf u.1 u.2)) :
    prodCompChartEquivQuad ϖ hϖ f hp hR2 s αOf d g hd hg p =
      quadExtLocCastEquiv (hd (Sum.inl ⟨s.1, s.2.1, s.2.2, hnot⟩) rfl)
        (hg (Sum.inl ⟨s.1, s.2.1, s.2.2, hnot⟩) rfl)
        (p ⟨Sum.inl ⟨s.1, s.2.1, s.2.2, hnot⟩, rfl⟩) := by
  let A := Localization.Away d
  let _ : Algebra (residueAlgCl L) A := ((algebraMap (residueAlgCl L)[X] A).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) (QuadExt A (algebraMap (residueAlgCl L)[X] A g)) :=
    ((algebraMap A _).comp (algebraMap (residueAlgCl L) A)).toAlgebra
  dsimp only [prodCompChartEquivQuad]
  exact dite_algEquiv_apply_right _ _ hnot p

private lemma prodCompChartEquivQuad_eq_of_uberEven (hp : 2 < p)
    (hR2 : 2 ≤ (polyRootSetIn L f).card) (s : ProperCluster L f)
    (αOf : ∀ v : ClusterVertex L f, vertexCluster f v = s → CompChartIdx f v)
    (d g : (residueAlgCl L)[X])
    (hd : ∀ v hv, compChartDenom ϖ hϖ f hR2 v (αOf v hv) = d)
    (hg : ∀ v hv, compChartPoly ϖ hϖ f v (αOf v hv) = g)
    (hub : IsUberEven (polyRootSetIn L f) s.1)
    (p : ∀ u : { v : ClusterVertex L f // vertexCluster f v = s },
      compChartRing ϖ hϖ f hR2 u.1 (αOf u.1 u.2))
    (z : QuadExt (Localization.Away d) (algebraMap (residueAlgCl L)[X] (Localization.Away d) g))
    (hF : locAwayCastEquiv (hd (Sum.inr (⟨s.1, s.2.1, s.2.2, hub⟩, false)) rfl)
        (p ⟨Sum.inr (⟨s.1, s.2.1, s.2.2, hub⟩, false), rfl⟩) = z.fst + z.snd)
    (hT : locAwayCastEquiv (hd (Sum.inr (⟨s.1, s.2.1, s.2.2, hub⟩, true)) rfl)
        (p ⟨Sum.inr (⟨s.1, s.2.1, s.2.2, hub⟩, true), rfl⟩) = z.fst - z.snd) :
    prodCompChartEquivQuad ϖ hϖ f hp hR2 s αOf d g hd hg p = z := by
  dsimp only [prodCompChartEquivQuad]
  rw [dite_eq_left hub]
  dsimp only [AlgEquiv.trans_apply]
  let A := Localization.Away d
  let _ : Algebra (residueAlgCl L) A := ((algebraMap (residueAlgCl L)[X] A).comp Polynomial.C).toAlgebra
  let su : UberEvenCluster L f := ⟨s.1, s.2.1, s.2.2, hub⟩
  have hg1 : algebraMap (residueAlgCl L)[X] A g = 1 := by
    have h0 : g = 1 := (hg (Sum.inr (su, false)) rfl).symm.trans (compChartPoly_eq_one_of_uberEven ϖ hϖ f su false _)
    rw [h0, map_one]
  have h2A : IsUnit (2 : A) := isUnit_two_of_ne_zero (resBar_two_ne_zero (L := L) hp)
  exact quadExt_eq_of_prod_eq h2A hg1 _ _ z hF hT

private lemma chartPreimageRingHom_bijective_inf (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    Function.Bijective (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩)) := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let R0 := rootProper f hR2
  let eInf := coverChartInfEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2
  have hv_iff : ∀ v : ClusterVertex L f, (∃ α, compChartToChartIdx f hR2 v α = Sum.inl ⟨()⟩) ↔ vertexCluster f v = R0 := fun v => by
    constructor
    · rintro ⟨α, hα⟩; rcases α with _ | (_ | t)
      · cases hα
      · dsimp only [compChartToChartIdx] at hα
        by_cases hR : (vertexCluster f v).1 = polyRootSetIn L f
        · exact Subtype.ext hR
        · rw [dite_eq_right hR] at hα; cases hα
      · cases hα
    · intro hv
      have hv' : (vertexCluster f v).1 = polyRootSetIn L f := congrArg Subtype.val hv
      exact ⟨some none, by dsimp only [compChartToChartIdx]; rw [dite_eq_left hv']⟩
  have hchoose : ∀ u : { v : ClusterVertex L f // vertexCluster f v = R0 },
      (⟨u.1, (hv_iff u.1).mpr u.2⟩ : ChartPreimageIdx f hR2 (Sum.inl ⟨()⟩)).2.choose = some none := fun u => by
    have hu' : (vertexCluster f u.1).1 = polyRootSetIn L f := congrArg Subtype.val u.2
    exact compChartToChartIdx_injective f hR2 u.1 ((⟨u.1, (hv_iff u.1).mpr u.2⟩ : ChartPreimageIdx f hR2 _).2.choose_spec.trans (by
      dsimp only [compChartToChartIdx]; rw [dite_eq_left hu']))
  have hd : ∀ (v : ClusterVertex L f), vertexCluster f v = R0 →
      compChartDenom ϖ hϖ f hR2 v (some none) = denomInfBar ϖ hϖ f hR2 := fun v hv => by
    have hv' : (vertexCluster f v).1 = polyRootSetIn L f := congrArg Subtype.val hv
    dsimp only [compChartDenom]; rw [dite_eq_left hv']
  have hg : ∀ (v : ClusterVertex L f), vertexCluster f v = R0 →
      compChartPoly ϖ hϖ f v (some none) = hyperellipticInfPoly (compPoly ϖ hϖ f R0) := fun v hv => by
    dsimp [compChartPoly]; rw [hv]
  let eSplit := chartPreimageSingleSplit ϖ hϖ f hR2 (Sum.inl ⟨()⟩) R0 (fun _ _ => some none) hv_iff hchoose
  let eTarget := eSplit.trans (prodCompChartEquivQuad ϖ hϖ f hp hR2 R0 (fun _ _ => some none)
    (denomInfBar ϖ hϖ f hR2) (hyperellipticInfPoly (compPoly ϖ hϖ f R0)) hd hg)
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩)
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra (residueAlgCl L)
      (coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  refine bijective_of_equiv_comp_eq (hS := (rfl : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩) =
      coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2))
    (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩)).toRingHom
    eTarget.toRingEquiv eInf.toRingEquiv fun x => ?_
  let x' : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩)
      ⊗[normRingOfIntegers L] residueAlgCl L := x
  change prodCompChartEquivQuad ϖ hϖ f hp hR2 R0 (fun _ _ => some none)
    (denomInfBar ϖ hϖ f hR2) (hyperellipticInfPoly (compPoly ϖ hϖ f R0)) hd hg
    (chartPreimageSingleSplit ϖ hϖ f hR2 (Sum.inl ⟨()⟩) R0 (fun _ _ => some none) hv_iff hchoose
      (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩) x')) =
    eInf x
  by_cases hub : IsUberEven (polyRootSetIn L f) R0.1
  · let su : UberEvenCluster L f := ⟨R0.1, R0.2.1, R0.2.2, hub⟩
    have heval : ∀ b : Bool,
        locAwayCastEquiv (hd (Sum.inr (su, b)) rfl)
          (chartPreimageSingleSplit ϖ hϖ f hR2 (Sum.inl ⟨()⟩) R0 (fun _ _ => some none) hv_iff hchoose
            (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
              (Sum.inl ⟨()⟩) x') ⟨Sum.inr (su, b), rfl⟩) =
        if b then (eInf x).fst - (eInf x).snd else (eInf x).fst + (eInf x).snd := fun b => by
      have h_idx : compChartToChartIdx f hR2 (Sum.inr (su, b)) (some none) = Sum.inl ⟨()⟩ := by
        have hR : (vertexCluster f (Sum.inr (su, b))).1 = polyRootSetIn L f := rfl
        dsimp only [compChartToChartIdx]; exact dite_eq_left hR
      refine (congrArg (locAwayCastEquiv (hd (Sum.inr (su, b)) rfl))
        (chartPreimageSingleSplit_ringHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
          (Sum.inl ⟨()⟩) R0 (fun _ _ => some none) hv_iff hchoose ⟨Sum.inr (su, b), rfl⟩ h_idx x')).trans ?_
      exact locAwayCastEquiv_oneSheet_of_subalg_heq_algHom
        (by rw [h_idx]; rfl) (hd (Sum.inr (su, b)) rfl) rfl
        (by rw [compChartPoly_eq_one_of_uberEven ϖ hϖ f su b (some none), map_one])
        (compChartToQuad_some_none_inf_heq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (su, b)) rfl)
        b (eq_rec_heq_right (F := fun j => coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 j ⊗[normRingOfIntegers L] residueAlgCl L) h_idx x')
    exact prodCompChartEquivQuad_eq_of_uberEven ϖ hϖ f hp hR2 R0 (fun _ _ => some none)
      (denomInfBar ϖ hϖ f hR2) (hyperellipticInfPoly (compPoly ϖ hϖ f R0)) hd hg hub _ (eInf x)
      (heval false) (heval true)
  · let sn : NonUberEvenCluster L f := ⟨R0.1, R0.2.1, R0.2.2, hub⟩
    have h_idx : compChartToChartIdx f hR2 (Sum.inl sn) (some none) = Sum.inl ⟨()⟩ := by
      have hR : (vertexCluster f (Sum.inl sn)).1 = polyRootSetIn L f := rfl
      dsimp only [compChartToChartIdx]; exact dite_eq_left hR
    refine (prodCompChartEquivQuad_apply_not_uberEven ϖ hϖ f hp hR2 R0 (fun _ _ => some none)
      (denomInfBar ϖ hϖ f hR2) (hyperellipticInfPoly (compPoly ϖ hϖ f R0)) hd hg hub _).trans ?_
    refine (congrArg (quadExtLocCastEquiv (hd (Sum.inl sn) rfl) (hg (Sum.inl sn) rfl))
      (chartPreimageSingleSplit_ringHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (Sum.inl ⟨()⟩) R0 (fun _ _ => some none) hv_iff hchoose ⟨Sum.inl sn, rfl⟩ h_idx x')).trans ?_
    exact (quadExtLocCastEquiv_of_subalg_heq_algHom
      (by rw [h_idx]; rfl) (hd (Sum.inl sn) rfl) (hg (Sum.inl sn) rfl)
      (compChartToQuad_some_none_inf_heq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl sn) rfl)
      (eq_rec_heq_right (F := fun j => coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 j ⊗[normRingOfIntegers L] residueAlgCl L) h_idx x')).trans (quadExt_eta _)

private lemma chartPreimageRingHom_bijective_sm (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (s : ProperCluster L f) :
    Function.Bijective (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s))) := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let eSm := coverChartSmEquiv (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s
  have hv_iff : ∀ v : ClusterVertex L f, (∃ α, compChartToChartIdx f hR2 v α = Sum.inr (Sum.inl s)) ↔ vertexCluster f v = s := fun v => by
    constructor
    · rintro ⟨α, hα⟩; rcases α with _ | (_ | t)
      · exact Sum.inl.inj (Sum.inr.inj hα)
      · dsimp only [compChartToChartIdx] at hα
        by_cases hR : (vertexCluster f v).1 = polyRootSetIn L f <;>
          [(rw [dite_eq_left hR] at hα; cases hα); (rw [dite_eq_right hR] at hα; cases hα)]
      · cases hα
    · intro hv; exact ⟨none, congrArg (Sum.inr ∘ Sum.inl) hv⟩
  have hchoose : ∀ u : { v : ClusterVertex L f // vertexCluster f v = s },
      (⟨u.1, (hv_iff u.1).mpr u.2⟩ : ChartPreimageIdx f hR2 (Sum.inr (Sum.inl s))).2.choose = none := fun u =>
    compChartToChartIdx_injective f hR2 u.1 ((⟨u.1, (hv_iff u.1).mpr u.2⟩ : ChartPreimageIdx f hR2 _).2.choose_spec.trans
      (congrArg (Sum.inr ∘ Sum.inl) u.2.symm))
  have hd : ∀ (v : ClusterVertex L f), vertexCluster f v = s →
      compChartDenom ϖ hϖ f hR2 v none = denomSmBar ϖ hϖ f s := fun v hv => by
    dsimp [compChartDenom]; rw [hv]
  have hg : ∀ (v : ClusterVertex L f), vertexCluster f v = s →
      compChartPoly ϖ hϖ f v none = compPoly ϖ hϖ f s := fun v hv => by
    dsimp [compChartPoly]; rw [hv]
  let eSplit := chartPreimageSingleSplit ϖ hϖ f hR2 (Sum.inr (Sum.inl s)) s (fun _ _ => none) hv_iff hchoose
  let eTarget := eSplit.trans (prodCompChartEquivQuad ϖ hϖ f hp hR2 s (fun _ _ => none)
    (denomSmBar ϖ hϖ f s) (compPoly ϖ hϖ f s) hd hg)
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s))
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra (residueAlgCl L)
      (coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  refine bijective_of_equiv_comp_eq (hS := (rfl : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s)) =
      coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s))
    (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s))).toRingHom
    eTarget.toRingEquiv eSm.toRingEquiv fun x => ?_
  let x' : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s))
      ⊗[normRingOfIntegers L] residueAlgCl L := x
  change prodCompChartEquivQuad ϖ hϖ f hp hR2 s (fun _ _ => none)
    (denomSmBar ϖ hϖ f s) (compPoly ϖ hϖ f s) hd hg
    (chartPreimageSingleSplit ϖ hϖ f hR2 (Sum.inr (Sum.inl s)) s (fun _ _ => none) hv_iff hchoose
      (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s)) x')) =
    eSm x
  by_cases hub : IsUberEven (polyRootSetIn L f) s.1
  · let su : UberEvenCluster L f := ⟨s.1, s.2.1, s.2.2, hub⟩
    refine prodCompChartEquivQuad_eq_of_uberEven ϖ hϖ f hp hR2 s (fun _ _ => none)
      (denomSmBar ϖ hϖ f s) (compPoly ϖ hϖ f s) hd hg hub _ (eSm x) ?_ ?_
    · refine (congrArg (locAwayCastEquiv (hd (Sum.inr (su, false)) rfl))
        (chartPreimageSingleSplit_ringHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
          (Sum.inr (Sum.inl s)) s (fun _ _ => none) hv_iff hchoose ⟨Sum.inr (su, false), rfl⟩ rfl x')).trans rfl
    · refine (congrArg (locAwayCastEquiv (hd (Sum.inr (su, true)) rfl))
        (chartPreimageSingleSplit_ringHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
          (Sum.inr (Sum.inl s)) s (fun _ _ => none) hv_iff hchoose ⟨Sum.inr (su, true), rfl⟩ rfl x')).trans rfl
  · let sn : NonUberEvenCluster L f := ⟨s.1, s.2.1, s.2.2, hub⟩
    refine (prodCompChartEquivQuad_apply_not_uberEven ϖ hϖ f hp hR2 s (fun _ _ => none)
      (denomSmBar ϖ hϖ f s) (compPoly ϖ hϖ f s) hd hg hub _).trans ?_
    exact (congrArg (quadExtLocCastEquiv (hd (Sum.inl sn) rfl) (hg (Sum.inl sn) rfl))
      (chartPreimageSingleSplit_ringHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (Sum.inr (Sum.inl s)) s (fun _ _ => none) hv_iff hchoose ⟨Sum.inl sn, rfl⟩ rfl x')).trans rfl

/-- On `i = ∞` and `i = s^{sm}`, `chartPreimageRingHom i` is an ALGEBRA EQUIVALENCE (hence `Spec.map` is an isomorphism). -/
lemma chartPreimageRingHom_bijective_inf_sm (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f) (hi : i = Sum.inl ⟨()⟩ ∨ ∃ s, i = Sum.inr (Sum.inl s)) :
    Function.Bijective (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i) := by
  rcases hi with rfl | ⟨s, rfl⟩
  · exact chartPreimageRingHom_bijective_inf (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  · exact chartPreimageRingHom_bijective_sm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 s

/-! ## Section 4: Annulus Chart Fiber Identification (`chartPreimageAnEquivProd`) -/

omit [FiniteDimensional K L] [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma mem_properChildren_parentProper
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    t.1.1 ∈ properChildren f (parentProper f t) :=
  Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr t.1.2.1.1, isChildCluster_clusterParent t.1.2.1 t.2⟩, t.1.2.2⟩

omit [FiniteDimensional K L] [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma parentProper_ne_self
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    parentProper f t ≠ t.1 := fun h => by
  have hlt := Finset.card_lt_card (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1
  have hp_eq : clusterParent (polyRootSetIn L f) t.1.1 = (parentProper f t).1 := rfl
  rw [hp_eq, h] at hlt; exact lt_irrefl _ hlt

omit [FiniteDimensional K L] [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma chartPreimageAn_hv_iff (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (v : ClusterVertex L f) :
    (∃ α, compChartToChartIdx f hR2 v α = Sum.inr (Sum.inr t)) ↔
      (vertexCluster f v = parentProper f t ∨ vertexCluster f v = t.1) := by
  constructor
  · rintro ⟨α, hα⟩; rcases α with _ | (_ | t')
    · cases hα
    · dsimp only [compChartToChartIdx] at hα
      by_cases hR : (vertexCluster f v).1 = polyRootSetIn L f
      · rw [dite_eq_left hR] at hα; cases hα
      · rw [dite_eq_right hR] at hα
        exact Or.inr (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj hα)))
    · exact Or.inl (by rw [← parentProper_of_mem_properChildren f t', Sum.inr.inj (Sum.inr.inj hα)])
  · rintro (hvs | hvt)
    · exact ⟨some (some ⟨t, hvs.symm ▸ mem_properChildren_parentProper f t⟩), rfl⟩
    · have hvt' : (vertexCluster f v).1 ≠ polyRootSetIn L f := by rw [hvt]; exact t.2
      exact ⟨some none, by dsimp only [compChartToChartIdx]; rw [dite_eq_right hvt']; exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hvt)⟩

omit [FiniteDimensional K L] [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma chartPreimageAn_hch_par (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (u : { v : ClusterVertex L f // vertexCluster f v = parentProper f t }) :
    (⟨u.1, (chartPreimageAn_hv_iff f hR2 t u.1).mpr (Or.inl u.2)⟩ : ChartPreimageIdx f hR2 (Sum.inr (Sum.inr t))).2.choose =
      some (some ⟨t, u.2.symm ▸ mem_properChildren_parentProper f t⟩) :=
  compChartToChartIdx_injective f hR2 u.1
    (⟨u.1, (chartPreimageAn_hv_iff f hR2 t u.1).mpr (Or.inl u.2)⟩ : ChartPreimageIdx f hR2 _).2.choose_spec

omit [FiniteDimensional K L] [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma chartPreimageAn_hch_ch (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (u : { v : ClusterVertex L f // vertexCluster f v = t.1 }) :
    (⟨u.1, (chartPreimageAn_hv_iff f hR2 t u.1).mpr (Or.inr u.2)⟩ : ChartPreimageIdx f hR2 (Sum.inr (Sum.inr t))).2.choose =
      some none := by
  have hu' : (vertexCluster f u.1).1 ≠ polyRootSetIn L f := by rw [u.2]; exact t.2
  exact compChartToChartIdx_injective f hR2 u.1
    ((⟨u.1, (chartPreimageAn_hv_iff f hR2 t u.1).mpr (Or.inr u.2)⟩ : ChartPreimageIdx f hR2 _).2.choose_spec.trans (by
      dsimp only [compChartToChartIdx]; rw [dite_eq_right hu']; exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext u.2.symm)))

omit [FiniteDimensional K L] in
lemma chartPreimageAn_hd_ch (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (v : ClusterVertex L f) (hv : vertexCluster f v = t.1) :
    compChartDenom ϖ hϖ f hR2 v (some none) = denomAnVBar ϖ hϖ f t := by
  have hv' : (vertexCluster f v).1 ≠ polyRootSetIn L f := by rw [hv]; exact t.2
  dsimp only [compChartDenom]; rw [dite_eq_right hv']; congr 1; exact Subtype.ext hv

omit [FiniteDimensional K L] in
lemma chartPreimageAn_hg_par (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (v : ClusterVertex L f) (hv : vertexCluster f v = parentProper f t) :
    compChartPoly ϖ hϖ f v (some (some ⟨t, hv.symm ▸ mem_properChildren_parentProper f t⟩)) =
      compPoly ϖ hϖ f (parentProper f t) := by
  dsimp [compChartPoly]; rw [hv]

omit [FiniteDimensional K L] in
lemma chartPreimageAn_hg_ch (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (v : ClusterVertex L f) (hv : vertexCluster f v = t.1) :
    compChartPoly ϖ hϖ f v (some none) = hyperellipticInfPoly (compPoly ϖ hϖ f t.1) := by
  dsimp [compChartPoly]; rw [hv]

/-- Splitting `chartPreimageRing (t^{an})` into parent-cluster and child-cluster products. -/
def chartPreimageAnSplit (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    chartPreimageRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t)) ≃ₐ[residueAlgCl L]
      ((∀ u : { v : ClusterVertex L f // vertexCluster f v = parentProper f t },
          compChartRing ϖ hϖ f hR2 u.1 (some (some ⟨t, u.2.symm ▸ mem_properChildren_parentProper f t⟩))) ×
       (∀ u : { v : ClusterVertex L f // vertexCluster f v = t.1 },
          compChartRing ϖ hϖ f hR2 u.1 (some none))) where
  toFun g :=
    (fun u => piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2)
        (chartPreimageAn_hch_par f hR2 t u)
        (g ⟨u.1, (chartPreimageAn_hv_iff f hR2 t u.1).mpr (Or.inl u.2)⟩),
     fun u => piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2)
        (chartPreimageAn_hch_ch f hR2 t u)
        (g ⟨u.1, (chartPreimageAn_hv_iff f hR2 t u.1).mpr (Or.inr u.2)⟩))
  invFun p u :=
    if h : vertexCluster f u.1 = parentProper f t then
      (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2)
        (chartPreimageAn_hch_par f hR2 t ⟨u.1, h⟩)).symm (p.1 ⟨u.1, h⟩)
    else
      (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2)
        (chartPreimageAn_hch_ch f hR2 t ⟨u.1, ((chartPreimageAn_hv_iff f hR2 t u.1).mp u.2).resolve_left h⟩)).symm
        (p.2 ⟨u.1, ((chartPreimageAn_hv_iff f hR2 t u.1).mp u.2).resolve_left h⟩)
  left_inv g := by
    funext u; dsimp only; by_cases h : vertexCluster f u.1 = parentProper f t
    · rw [dite_eq_left h]
      exact (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2)
        (chartPreimageAn_hch_par f hR2 t ⟨u.1, h⟩)).symm_apply_apply (g u)
    · rw [dite_eq_right h]
      exact (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2)
        (chartPreimageAn_hch_ch f hR2 t ⟨u.1, ((chartPreimageAn_hv_iff f hR2 t u.1).mp u.2).resolve_left h⟩)).symm_apply_apply (g u)
  right_inv p := Prod.ext
    (by funext u; dsimp only; rw [dite_eq_left u.2]
        exact (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2)
          (chartPreimageAn_hch_par f hR2 t u)).apply_symm_apply (p.1 u))
    (by funext u; dsimp only; rw [dite_eq_right (fun h => parentProper_ne_self f t (h.symm.trans u.2))]
        exact (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2)
          (chartPreimageAn_hch_ch f hR2 t u)).apply_symm_apply (p.2 u))
  map_mul' _ _ := Prod.ext
    (by funext u; exact map_mul (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2) (chartPreimageAn_hch_par f hR2 t u)) _ _)
    (by funext u; exact map_mul (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2) (chartPreimageAn_hch_ch f hR2 t u)) _ _)
  map_add' _ _ := Prod.ext
    (by funext u; exact map_add (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2) (chartPreimageAn_hch_par f hR2 t u)) _ _)
    (by funext u; exact map_add (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2) (chartPreimageAn_hch_ch f hR2 t u)) _ _)
  commutes' _ := Prod.ext
    (by funext u; exact (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2) (chartPreimageAn_hch_par f hR2 t u)).commutes _)
    (by funext u; exact (piFiberCastEquiv (k := residueAlgCl L) (compChartRing ϖ hϖ f hR2) (chartPreimageAn_hch_ch f hR2 t u)).commutes _)

/-- On `i = t^{an}`, identifies `chartPreimageRing (t^{an}) ≃ₐ[k̄] D₁ × D₂` compatibly with
`Subalgebra.val : AlgFiberProd π₁ π₂ →ₐ[k̄] D₁ × D₂`. -/
def chartPreimageAnEquivProd (hp : 2 < p) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let s := parentProper f t
    let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
    let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
    let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
    let D₁ := QuadExt AU (algebraMap (residueAlgCl L)[X] AU (compPoly ϖ hϖ f s))
    let D₂ := QuadExt AV (algebraMap (residueAlgCl L)[X] AV (hyperellipticInfPoly (compPoly ϖ hϖ f t.1)))
    let _ : Algebra (residueAlgCl L) D₁ := ((algebraMap AU _).comp (algebraMap (residueAlgCl L) AU)).toAlgebra
    let _ : Algebra (residueAlgCl L) D₂ := ((algebraMap AV _).comp (algebraMap (residueAlgCl L) AV)).toAlgebra
    chartPreimageRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t)) ≃ₐ[residueAlgCl L] (D₁ × D₂) :=
  let s := parentProper f t
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) (QuadExt AU (algebraMap (residueAlgCl L)[X] AU (compPoly ϖ hϖ f s))) :=
    ((algebraMap AU _).comp (algebraMap (residueAlgCl L) AU)).toAlgebra
  let _ : Algebra (residueAlgCl L) (QuadExt AV (algebraMap (residueAlgCl L)[X] AV (hyperellipticInfPoly (compPoly ϖ hϖ f t.1)))) :=
    ((algebraMap AV _).comp (algebraMap (residueAlgCl L) AV)).toAlgebra
  (chartPreimageAnSplit ϖ hϖ f hR2 t).trans (AlgEquiv.prodCongr
    (prodCompChartEquivQuad ϖ hϖ f hp hR2 s
      (fun _ hv => some (some ⟨t, hv.symm ▸ mem_properChildren_parentProper f t⟩))
      (denomAnUxBar ϖ hϖ f t) (compPoly ϖ hϖ f s)
      (fun _ _ => rfl) (chartPreimageAn_hg_par ϖ hϖ f t))
    (prodCompChartEquivQuad ϖ hϖ f hp hR2 t.1
      (fun _ _ => some none)
      (denomAnVBar ϖ hϖ f t) (hyperellipticInfPoly (compPoly ϖ hϖ f t.1))
      (chartPreimageAn_hd_ch ϖ hϖ f hR2 t) (chartPreimageAn_hg_ch ϖ hϖ f t)))

private lemma chartPreimageAnEquivProd_fst (hp : 2 < p) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (g : chartPreimageRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t))) :
    (chartPreimageAnEquivProd ϖ hϖ f hp hR2 t g).1 =
      prodCompChartEquivQuad ϖ hϖ f hp hR2 (parentProper f t)
        (fun _ hv => some (some ⟨t, hv.symm ▸ mem_properChildren_parentProper f t⟩))
        (denomAnUxBar ϖ hϖ f t) (compPoly ϖ hϖ f (parentProper f t))
        (fun _ _ => rfl) (chartPreimageAn_hg_par ϖ hϖ f t)
        (chartPreimageAnSplit ϖ hϖ f hR2 t g).1 := rfl

private lemma chartPreimageAnEquivProd_snd (hp : 2 < p) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (g : chartPreimageRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t))) :
    (chartPreimageAnEquivProd ϖ hϖ f hp hR2 t g).2 =
      prodCompChartEquivQuad ϖ hϖ f hp hR2 t.1
        (fun _ _ => some none)
        (denomAnVBar ϖ hϖ f t) (hyperellipticInfPoly (compPoly ϖ hϖ f t.1))
        (chartPreimageAn_hd_ch ϖ hϖ f hR2 t) (chartPreimageAn_hg_ch ϖ hϖ f t)
        (chartPreimageAnSplit ϖ hϖ f hR2 t g).2 := rfl

private lemma chartPreimageAnSplit_ringHom_fst (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (u : { v : ClusterVertex L f // vertexCluster f v = parentProper f t })
    (x : let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
        ⊗[normRingOfIntegers L] residueAlgCl L) :
    (chartPreimageAnSplit ϖ hϖ f hR2 t
      (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (Sum.inr (Sum.inr t)) x)).1 u =
      compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        u.1 (some (some ⟨t, u.2.symm ▸ mem_properChildren_parentProper f t⟩)) x :=
  chartPreimageFactorHom_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    (Sum.inr (Sum.inr t)) ⟨u.1, (chartPreimageAn_hv_iff f hR2 t u.1).mpr (Or.inl u.2)⟩
    (some (some ⟨t, u.2.symm ▸ mem_properChildren_parentProper f t⟩))
    (chartPreimageAn_hch_par f hR2 t u) rfl x

private lemma chartPreimageAnSplit_ringHom_snd (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (u : { v : ClusterVertex L f // vertexCluster f v = t.1 })
    (hαi : compChartToChartIdx f hR2 u.1 (some none) = Sum.inr (Sum.inr t))
    (x : let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
        ⊗[normRingOfIntegers L] residueAlgCl L) :
    (chartPreimageAnSplit ϖ hϖ f hR2 t
      (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (Sum.inr (Sum.inr t)) x)).2 u =
      compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        u.1 (some none) (hαi.symm ▸ x) :=
  chartPreimageFactorHom_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    (Sum.inr (Sum.inr t)) ⟨u.1, (chartPreimageAn_hv_iff f hR2 t u.1).mpr (Or.inr u.2)⟩
    (some none) (chartPreimageAn_hch_ch f hR2 t u) hαi x

lemma compChartToQuad_anParent_even_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card)
    (v : ClusterVertex L f) (ht_v : t.1.1 ∈ properChildren f (vertexCluster f v))
    (x : let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L) :
    compChartToQuad_anParent (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v ⟨t, ht_v⟩ x =
      let z := (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev x).1.1
      ⟨z.fst, z.snd⟩ := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L)
      (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L)
      (QuadExt AU (algebraMap (residueAlgCl L)[X] AU (compPoly ϖ hϖ f (vertexCluster f v)))) :=
    ((algebraMap AU _).comp (algebraMap (residueAlgCl L) AU)).toAlgebra
  dsimp only [compChartToQuad_anParent]
  exact dite_algHom_apply_left
    (k := residueAlgCl L)
    (A := coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L)
    (B := QuadExt AU (algebraMap (residueAlgCl L)[X] AU (compPoly ϖ hϖ f (vertexCluster f v))))
    _ _ hev x

lemma compChartToQuad_anParent_odd_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card)
    (v : ClusterVertex L f) (ht_v : t.1.1 ∈ properChildren f (vertexCluster f v))
    (x : let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L) :
    compChartToQuad_anParent (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v ⟨t, ht_v⟩ x =
      let z := (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd x).1.1
      ⟨z.fst, z.snd⟩ := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L)
      (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L)
      (QuadExt AU (algebraMap (residueAlgCl L)[X] AU (compPoly ϖ hϖ f (vertexCluster f v)))) :=
    ((algebraMap AU _).comp (algebraMap (residueAlgCl L) AU)).toAlgebra
  dsimp only [compChartToQuad_anParent]
  exact dite_algHom_apply_right
    (k := residueAlgCl L)
    (A := coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L)
    (B := QuadExt AU (algebraMap (residueAlgCl L)[X] AU (compPoly ϖ hϖ f (vertexCluster f v))))
    _ _ (Nat.not_even_iff_odd.mpr hodd) x

private lemma chartPreimageAnEquivProd_comp_even_fst (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    ∀ x : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L,
      (chartPreimageAnEquivProd (p := p) ϖ hϖ f hp hR2 t
        (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) x)).1 =
        (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev x).1.1 := by
  intro _ x
  let s := parentProper f t
  let x' : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
      ⊗[normRingOfIntegers L] residueAlgCl L := x
  refine (chartPreimageAnEquivProd_fst ϖ hϖ f hp hR2 t
    (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) x')).trans ?_
  by_cases hub : IsUberEven (polyRootSetIn L f) s.1
  · let su : UberEvenCluster L f := ⟨s.1, s.2.1, s.2.2, hub⟩
    refine prodCompChartEquivQuad_eq_of_uberEven ϖ hϖ f hp hR2 s _ _ _ _ _ hub _
      (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev x).1.1 ?_ ?_
    · refine (congrArg (locAwayCastEquiv (rfl : compChartDenom ϖ hϖ f hR2 (Sum.inr (su, false)) _ = denomAnUxBar ϖ hϖ f t))
        (chartPreimageAnSplit_ringHom_fst (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t
          ⟨Sum.inr (su, false), rfl⟩ x')).trans ?_
      exact (congrArg (compChartQuadProj ϖ hϖ f hR2 (Sum.inr (su, false)) (some (some ⟨t, mem_properChildren_parentProper f t⟩)))
        (compChartToQuad_anParent_even_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev
          (Sum.inr (su, false)) (mem_properChildren_parentProper f t) x)).trans rfl
    · refine (congrArg (locAwayCastEquiv (rfl : compChartDenom ϖ hϖ f hR2 (Sum.inr (su, true)) _ = denomAnUxBar ϖ hϖ f t))
        (chartPreimageAnSplit_ringHom_fst (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t
          ⟨Sum.inr (su, true), rfl⟩ x')).trans ?_
      exact (congrArg (compChartQuadProj ϖ hϖ f hR2 (Sum.inr (su, true)) (some (some ⟨t, mem_properChildren_parentProper f t⟩)))
        (compChartToQuad_anParent_even_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev
          (Sum.inr (su, true)) (mem_properChildren_parentProper f t) x)).trans rfl
  · let sn : NonUberEvenCluster L f := ⟨s.1, s.2.1, s.2.2, hub⟩
    refine (prodCompChartEquivQuad_apply_not_uberEven ϖ hϖ f hp hR2 s _ _ _ _ _ hub _).trans ?_
    refine (congrArg (quadExtLocCastEquiv (rfl : compChartDenom ϖ hϖ f hR2 (Sum.inl sn) _ = denomAnUxBar ϖ hϖ f t)
        (chartPreimageAn_hg_par ϖ hϖ f t (Sum.inl sn) rfl))
      (chartPreimageAnSplit_ringHom_fst (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t
        ⟨Sum.inl sn, rfl⟩ x')).trans ?_
    exact (compChartToQuad_anParent_even_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev
      (Sum.inl sn) (mem_properChildren_parentProper f t) x).trans (quadExt_eta _)

private lemma chartPreimageAnEquivProd_comp_even_snd (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    ∀ x : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L,
      (chartPreimageAnEquivProd (p := p) ϖ hϖ f hp hR2 t
        (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) x)).2 =
        (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev x).1.2 := by
  intro _ x
  let x' : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
      ⊗[normRingOfIntegers L] residueAlgCl L := x
  refine (chartPreimageAnEquivProd_snd ϖ hϖ f hp hR2 t
    (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) x')).trans ?_
  by_cases hub : IsUberEven (polyRootSetIn L f) t.1.1
  · let tu : UberEvenCluster L f := ⟨t.1.1, t.1.2.1, t.1.2.2, hub⟩
    have heval : ∀ b : Bool,
        locAwayCastEquiv (chartPreimageAn_hd_ch ϖ hϖ f hR2 t (Sum.inr (tu, b)) rfl)
          ((chartPreimageAnSplit ϖ hϖ f hR2 t
            (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
              (Sum.inr (Sum.inr t)) x')).2 ⟨Sum.inr (tu, b), rfl⟩) =
        let z := (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev x).1.2
        if b then z.fst - z.snd else z.fst + z.snd := fun b => by
      have h_idx : compChartToChartIdx f hR2 (Sum.inr (tu, b)) (some none) = Sum.inr (Sum.inr t) := by
        have hne : (vertexCluster f (Sum.inr (tu, b))).1 ≠ polyRootSetIn L f := t.2
        dsimp only [compChartToChartIdx]; exact dite_eq_right hne
      refine (congrArg (locAwayCastEquiv (chartPreimageAn_hd_ch ϖ hϖ f hR2 t (Sum.inr (tu, b)) rfl))
        (chartPreimageAnSplit_ringHom_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t
          ⟨Sum.inr (tu, b), rfl⟩ h_idx x')).trans ?_
      exact locAwayCastEquiv_oneSheet_of_subalg_heq_algHom
        (by rw [h_idx]; rfl) (chartPreimageAn_hd_ch ϖ hϖ f hR2 t (Sum.inr (tu, b)) rfl) rfl
        (by rw [compChartPoly_eq_one_of_uberEven ϖ hϖ f tu b (some none), map_one])
        (compChartToQuad_some_none_anChild_even_heq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (tu, b)) t.2 hev)
        b (eq_rec_heq_right (F := fun j => coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 j ⊗[normRingOfIntegers L] residueAlgCl L) h_idx x')
    exact prodCompChartEquivQuad_eq_of_uberEven ϖ hϖ f hp hR2 t.1 _ _ _ _ _ hub _
      (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev x).1.2
      (heval false) (heval true)
  · let tn : NonUberEvenCluster L f := ⟨t.1.1, t.1.2.1, t.1.2.2, hub⟩
    have h_idx : compChartToChartIdx f hR2 (Sum.inl tn) (some none) = Sum.inr (Sum.inr t) := by
      have hne : (vertexCluster f (Sum.inl tn)).1 ≠ polyRootSetIn L f := t.2
      dsimp only [compChartToChartIdx]; exact dite_eq_right hne
    refine (prodCompChartEquivQuad_apply_not_uberEven ϖ hϖ f hp hR2 t.1 _ _ _ _ _ hub _).trans ?_
    refine (congrArg (quadExtLocCastEquiv (chartPreimageAn_hd_ch ϖ hϖ f hR2 t (Sum.inl tn) rfl)
        (chartPreimageAn_hg_ch ϖ hϖ f t (Sum.inl tn) rfl))
      (chartPreimageAnSplit_ringHom_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t
        ⟨Sum.inl tn, rfl⟩ h_idx x')).trans ?_
    exact quadExtLocCastEquiv_of_subalg_heq_algHom
      (by rw [h_idx]; rfl) (chartPreimageAn_hd_ch ϖ hϖ f hR2 t (Sum.inl tn) rfl)
      (chartPreimageAn_hg_ch ϖ hϖ f t (Sum.inl tn) rfl)
      (compChartToQuad_some_none_anChild_even_heq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl tn) t.2 hev)
      (eq_rec_heq_right (F := fun j => coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 j ⊗[normRingOfIntegers L] residueAlgCl L) h_idx x')

lemma chartPreimageAnEquivProd_comp_even (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    ∀ x : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L,
      chartPreimageAnEquivProd (p := p) ϖ hϖ f hp hR2 t
        (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) x) =
        (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev x).1 :=
  fun x => Prod.ext
    (chartPreimageAnEquivProd_comp_even_fst (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t hev x)
    (chartPreimageAnEquivProd_comp_even_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t hev x)

private lemma chartPreimageAnEquivProd_comp_odd_fst (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    ∀ x : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L,
      (chartPreimageAnEquivProd (p := p) ϖ hϖ f hp hR2 t
        (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) x)).1 =
        (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd x).1.1 := by
  intro _ x
  have hnot : ¬ Even t.1.1.card := Nat.not_even_iff_odd.mpr hodd
  have hnot_par : ¬ IsUberEven (polyRootSetIn L f) (parentProper f t).1 := fun h =>
    hnot (h.2 t.1.1 (isChildCluster_clusterParent t.1.2.1 t.2))
  let s := parentProper f t
  let sn : NonUberEvenCluster L f := ⟨s.1, s.2.1, s.2.2, hnot_par⟩
  let x' : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
      ⊗[normRingOfIntegers L] residueAlgCl L := x
  refine (chartPreimageAnEquivProd_fst ϖ hϖ f hp hR2 t
    (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) x')).trans ?_
  refine (prodCompChartEquivQuad_apply_not_uberEven ϖ hϖ f hp hR2 s _ _ _ _ _ hnot_par _).trans ?_
  refine (congrArg (quadExtLocCastEquiv (rfl : compChartDenom ϖ hϖ f hR2 (Sum.inl sn) _ = denomAnUxBar ϖ hϖ f t)
      (chartPreimageAn_hg_par ϖ hϖ f t (Sum.inl sn) rfl))
    (chartPreimageAnSplit_ringHom_fst (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t
      ⟨Sum.inl sn, rfl⟩ x')).trans ?_
  exact (compChartToQuad_anParent_odd_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd
    (Sum.inl sn) (mem_properChildren_parentProper f t) x).trans (quadExt_eta _)

private lemma chartPreimageAnEquivProd_comp_odd_snd (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    ∀ x : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L,
      (chartPreimageAnEquivProd (p := p) ϖ hϖ f hp hR2 t
        (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) x)).2 =
        (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd x).1.2 := by
  rcases t with ⟨⟨tS, ht1, ht2⟩, htne⟩
  intro _ x
  let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨⟨tS, ht1, ht2⟩, htne⟩
  have hnot : ¬ Even tS.card := Nat.not_even_iff_odd.mpr hodd
  have hnot_ch : ¬ IsUberEven (polyRootSetIn L f) tS := fun h => hnot h.1
  let tn : NonUberEvenCluster L f := ⟨tS, ht1, ht2, hnot_ch⟩
  let x' : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
      ⊗[normRingOfIntegers L] residueAlgCl L := x
  have h_idx : compChartToChartIdx f hR2 (Sum.inl tn) (some none) = Sum.inr (Sum.inr t) := by
    have hne : (vertexCluster f (Sum.inl tn)).1 ≠ polyRootSetIn L f := htne
    dsimp only [compChartToChartIdx]; exact dite_eq_right hne
  refine (chartPreimageAnEquivProd_snd ϖ hϖ f hp hR2 t
    (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) x')).trans ?_
  refine (prodCompChartEquivQuad_apply_not_uberEven ϖ hϖ f hp hR2 t.1 _ _ _ _ _ hnot_ch _).trans ?_
  refine (congrArg (quadExtLocCastEquiv (chartPreimageAn_hd_ch ϖ hϖ f hR2 t (Sum.inl tn) rfl)
      (chartPreimageAn_hg_ch ϖ hϖ f t (Sum.inl tn) rfl))
    (chartPreimageAnSplit_ringHom_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t
      ⟨Sum.inl tn, rfl⟩ h_idx x')).trans ?_
  have h_eq := quadExtLocCastEquiv_of_subalg_heq_algHom
    (by rw [h_idx]; rfl) (chartPreimageAn_hd_ch ϖ hϖ f hR2 t (Sum.inl tn) rfl)
    (chartPreimageAn_hg_ch ϖ hϖ f t (Sum.inl tn) rfl)
    (compChartToQuad_some_none_anChild_odd_heq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl tn) htne hnot)
    (eq_rec_heq_right (F := fun j => coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 j ⊗[normRingOfIntegers L] residueAlgCl L) h_idx x')
  exact h_eq

lemma chartPreimageAnEquivProd_comp_odd (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    ∀ x : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t ⊗[normRingOfIntegers L] residueAlgCl L,
      chartPreimageAnEquivProd (p := p) ϖ hϖ f hp hR2 t
        (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) x) =
        (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd x).1 :=
  fun x => Prod.ext
    (chartPreimageAnEquivProd_comp_odd_fst (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t hodd x)
    (chartPreimageAnEquivProd_comp_odd_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t hodd x)

end SpecialFibreNormFibers

end SimplyBranched.Conductors.DDMM
