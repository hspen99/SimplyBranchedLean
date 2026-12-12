/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreNormSmooth

/-!
# Nodal Preimages, Connectedness, and `SpecialFibreNormData`

Defines `clusterNormPSrc`, `clusterNormPDst`, proves `clusterNormPSrc_ne_PDst`,
`clusterNorm_node_fiber`, `clusterSpecialFibre_nonempty`, `clusterSpecialFibre_connected`,
and packages `clusterSpecialFibreNorm : SpecialFibreNormData ...`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial TensorProduct IntermediateField

universe u

section SpecialFibreNormPropsAbstract

/-! ## Section 1: Opaque Fiber-Product Prime & Spec-Map Helpers -/

private lemma prime_comap_snd_of_fst_one_mem {D₁ D₂ : Type u} [CommRing D₁] [CommRing D₂]
    (M : PrimeSpectrum (D₁ × D₂)) (h10 : ((1 : D₁), (0 : D₂)) ∈ M.asIdeal)
    {J : Ideal D₂} (hJmax : J.IsMaximal) (hle : ∀ d ∈ J, ((0 : D₁), d) ∈ M.asIdeal) :
    M.asIdeal = Ideal.comap (RingHom.snd D₁ D₂) J := by
  let I₂ : Ideal D₂ :=
    { carrier := { d : D₂ | ((0 : D₁), d) ∈ M.asIdeal }, zero_mem' := M.asIdeal.zero_mem
      add_mem' := fun ha hb => by simpa using M.asIdeal.add_mem ha hb
      smul_mem' := fun c _ hd => by simpa using M.asIdeal.mul_mem_left ((0 : D₁), c) hd }
  have hM_eq : M.asIdeal = Ideal.comap (RingHom.snd D₁ D₂) I₂ := by
    ext ⟨a, b⟩; change (a, b) ∈ M.asIdeal ↔ ((0 : D₁), b) ∈ M.asIdeal
    have ha0 : (a, (0 : D₂)) ∈ M.asIdeal := by simpa using M.asIdeal.mul_mem_left (a, (0 : D₂)) h10
    exact ⟨fun hab => by simpa using M.asIdeal.sub_mem hab ha0, fun h0b => by simpa using M.asIdeal.add_mem ha0 h0b⟩
  have hne_top : I₂ ≠ ⊤ := fun htop =>
    M.isPrime.ne_top ((Ideal.eq_top_iff_one M.asIdeal).mpr (by change ((1 : D₁), (1 : D₂)) ∈ M.asIdeal; simpa using M.asIdeal.add_mem h10 ((Ideal.eq_top_iff_one I₂).mp htop)))
  rw [hM_eq, (hJmax.eq_of_le hne_top hle).symm]

private lemma prime_comap_fst_of_snd_one_mem {D₁ D₂ : Type u} [CommRing D₁] [CommRing D₂]
    (M : PrimeSpectrum (D₁ × D₂)) (h01 : ((0 : D₁), (1 : D₂)) ∈ M.asIdeal)
    {J : Ideal D₁} (hJmax : J.IsMaximal) (hle : ∀ a ∈ J, (a, (0 : D₂)) ∈ M.asIdeal) :
    M.asIdeal = Ideal.comap (RingHom.fst D₁ D₂) J := by
  let I₁ : Ideal D₁ :=
    { carrier := { a : D₁ | (a, (0 : D₂)) ∈ M.asIdeal }, zero_mem' := M.asIdeal.zero_mem
      add_mem' := fun ha hb => by simpa using M.asIdeal.add_mem ha hb
      smul_mem' := fun c _ ha => by simpa using M.asIdeal.mul_mem_left (c, (0 : D₂)) ha }
  have hM_eq : M.asIdeal = Ideal.comap (RingHom.fst D₁ D₂) I₁ := by
    ext ⟨a, b⟩; change (a, b) ∈ M.asIdeal ↔ (a, (0 : D₂)) ∈ M.asIdeal
    have h0b : ((0 : D₁), b) ∈ M.asIdeal := by simpa using M.asIdeal.mul_mem_left ((0 : D₁), b) h01
    exact ⟨fun hab => by simpa using M.asIdeal.sub_mem hab h0b, fun ha0 => by simpa using M.asIdeal.add_mem ha0 h0b⟩
  have hne_top : I₁ ≠ ⊤ := fun htop =>
    M.isPrime.ne_top ((Ideal.eq_top_iff_one M.asIdeal).mpr (by change ((1 : D₁), (1 : D₂)) ∈ M.asIdeal; simpa using M.asIdeal.add_mem ((Ideal.eq_top_iff_one I₁).mp htop) h01))
  rw [hM_eq, (hJmax.eq_of_le hne_top hle).symm]

/-- Prime ideal preimage of `nodeIdeal1` in `D₁ × D₂` (implicit `Algebra` instances avoid TC blowup). -/
private lemma algFiberProd_node_primes_1 {k D₁ D₂ : Type u} [Field k] [CommRing D₁] [CommRing D₂]
    {instD₁ : Algebra k D₁} {instD₂ : Algebra k D₂}
    (π₁ : D₁ →ₐ[k] k) (π₂ : D₂ →ₐ[k] k)
    (hs₁ : Function.Surjective π₁) (hs₂ : Function.Surjective π₂) (M : PrimeSpectrum (D₁ × D₂)) :
    Ideal.comap (Subalgebra.val (AlgFiberProd π₁ π₂)).toRingHom M.asIdeal = nodeIdeal1 π₁ π₂ ↔
      M.asIdeal = Ideal.comap (RingHom.fst D₁ D₂) (RingHom.ker π₁.toRingHom) ∨
      M.asIdeal = Ideal.comap (RingHom.snd D₁ D₂) (RingHom.ker π₂.toRingHom) := by
  constructor
  · intro hcomap
    have h0 : ((1 : D₁), (0 : D₂)) * ((0 : D₁), (1 : D₂)) ∈ M.asIdeal := by
      show ((1 : D₁) * 0, (0 : D₂) * 1) ∈ M.asIdeal; rw [mul_zero, zero_mul]; exact M.asIdeal.zero_mem
    rcases M.isPrime.mem_or_mem h0 with h10 | h01
    · refine Or.inr (prime_comap_snd_of_fst_one_mem M h10 (RingHom.ker_isMaximal_of_surjective _ hs₂) fun d hd => ?_)
      have hmem : (⟨((0 : D₁), d), by change π₁ 0 = π₂ d; rw [map_zero]; exact hd.symm⟩ : AlgFiberProd π₁ π₂) ∈
          nodeIdeal1 π₁ π₂ := by change π₁ 0 = 0; exact map_zero _
      rw [← hcomap] at hmem; exact hmem
    · refine Or.inl (prime_comap_fst_of_snd_one_mem M h01 (RingHom.ker_isMaximal_of_surjective _ hs₁) fun a ha => ?_)
      have hmem : (⟨(a, (0 : D₂)), by change π₁ a = π₂ 0; rw [map_zero]; exact ha⟩ : AlgFiberProd π₁ π₂) ∈
          nodeIdeal1 π₁ π₂ := ha
      rw [← hcomap] at hmem; exact hmem
  · rintro (h | h)
    · ext ⟨⟨a, b⟩, _⟩; rw [h]; rfl
    · ext ⟨⟨a, b⟩, hab⟩; rw [h]; change π₂ b = 0 ↔ π₁ a = 0; change π₁ a = π₂ b at hab; rw [hab]

/-- Prime ideal preimage of `nodeIdeal2 b` in `D₁ × D₂` (implicit `Algebra` instances avoid TC blowup). -/
private lemma algFiberProd_node_primes_2 {k D₁ D₂ : Type u} [Field k] [CommRing D₁] [CommRing D₂]
    {instD₁ : Algebra k D₁} {instD₂ : Algebra k D₂}
    (π₁ : D₁ →ₐ[k] k × k) (π₂ : D₂ →ₐ[k] k × k)
    (hs₁ : Function.Surjective π₁) (hs₂ : Function.Surjective π₂) (b : Bool) (M : PrimeSpectrum (D₁ × D₂)) :
    let proj : k × k →+* k := match b with | false => RingHom.fst k k | true => RingHom.snd k k
    Ideal.comap (Subalgebra.val (AlgFiberProd π₁ π₂)).toRingHom M.asIdeal = nodeIdeal2 π₁ π₂ b ↔
      M.asIdeal = Ideal.comap (RingHom.fst D₁ D₂) (RingHom.ker (proj.comp π₁.toRingHom)) ∨
      M.asIdeal = Ideal.comap (RingHom.snd D₁ D₂) (RingHom.ker (proj.comp π₂.toRingHom)) := by
  intro proj
  have hproj_surj : Function.Surjective proj := by cases b; exact Prod.fst_surjective; exact Prod.snd_surjective
  constructor
  · intro hcomap
    have h0 : ((1 : D₁), (0 : D₂)) * ((0 : D₁), (1 : D₂)) ∈ M.asIdeal := by
      show ((1 : D₁) * 0, (0 : D₂) * 1) ∈ M.asIdeal; rw [mul_zero, zero_mul]; exact M.asIdeal.zero_mem
    rcases M.isPrime.mem_or_mem h0 with h10 | h01
    · refine Or.inr (prime_comap_snd_of_fst_one_mem M h10
        (RingHom.ker_isMaximal_of_surjective _ (hproj_surj.comp hs₂)) fun d hd => ?_)
      obtain ⟨a, ha⟩ := hs₁ (π₂ d)
      have hmem : (⟨(a, d), ha⟩ : AlgFiberProd π₁ π₂) ∈ nodeIdeal2 π₁ π₂ b := by
        cases b <;> simp [nodeIdeal2, proj, ha] at hd ⊢ <;> exact hd
      rw [← hcomap] at hmem
      have ha0 : (a, (0 : D₂)) ∈ M.asIdeal := by simpa using M.asIdeal.mul_mem_left (a, (0 : D₂)) h10
      simpa using M.asIdeal.sub_mem hmem ha0
    · refine Or.inl (prime_comap_fst_of_snd_one_mem M h01
        (RingHom.ker_isMaximal_of_surjective _ (hproj_surj.comp hs₁)) fun a ha => ?_)
      obtain ⟨d, hd⟩ := hs₂ (π₁ a)
      have hmem : (⟨(a, d), hd.symm⟩ : AlgFiberProd π₁ π₂) ∈ nodeIdeal2 π₁ π₂ b := by
        cases b <;> simp [nodeIdeal2, proj] at ha ⊢ <;> exact ha
      rw [← hcomap] at hmem
      have h0d : ((0 : D₁), d) ∈ M.asIdeal := by simpa using M.asIdeal.mul_mem_left ((0 : D₁), d) h01
      simpa using M.asIdeal.sub_mem hmem h0d
  · rintro (h | h)
    · ext ⟨⟨a, d⟩, _⟩; rw [h]; cases b <;> rfl
    · ext ⟨⟨a, d⟩, had⟩; rw [h]; change π₁ a = π₂ d at had
      cases b
      · change (π₂ d).1 = 0 ↔ (π₁ a).1 = 0; rw [had]
      · change (π₂ d).2 = 0 ↔ (π₁ a).2 = 0; rw [had]

private lemma eq_or_eq_of_mem_pair {α : Type*} {a b x y z : α}
    (hab : a ≠ b) (ha : a = x ∨ a = y) (hb : b = x ∨ b = y) (hz : z = x ∨ z = y) :
    z = a ∨ z = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | exact absurd rfl hab | exact Or.inl rfl | exact Or.inr rfl

private lemma specMap_base_eq_of_idx {ι : Type*} {O k E R A : Type u}
    [CommRing O] [CommRing k] [Algebra O k] [CommRing E] [Algebra O E] [CommRing R] [CommRing A]
    {X : Scheme.{u}} {S : ι → Subalgebra O E} (σ : ∀ j : ι, Spec (.of (S j ⊗[O] k)) ⟶ X)
    {j i : ι} (hji : j = i) {S₂ : Subalgebra O E} (hS : S i = S₂)
    (φ : (S j ⊗[O] k) →+* R) (ψ : (S₂ ⊗[O] k) →+* A) (P : PrimeSpectrum R) (Q : PrimeSpectrum A)
    (hiff : ∀ x : S₂ ⊗[O] k, φ (((congrArg S hji).trans hS).symm ▸ x) ∈ P.asIdeal ↔ ψ x ∈ Q.asIdeal) :
    (σ j).base ((Spec.map (CommRingCat.ofHom φ)).base P) =
      (σ i).base (hS.symm ▸ (Spec.map (CommRingCat.ofHom ψ)).base Q) := by
  subst hji; subst hS; congr 1; apply PrimeSpectrum.ext; ext x; exact hiff x

private lemma specMap_eq_of_comp_ringEquiv_symm {C B R₁ R₂ : Type u}
    [CommRing C] [CommRing B] [CommRing R₁] [CommRing R₂]
    (e : C ≃+* B) (f₁ : C →+* R₁) (f₂ : C →+* R₂) (Q₁ : PrimeSpectrum R₁) (Q₂ : PrimeSpectrum R₂)
    (h : (Spec.map (CommRingCat.ofHom (f₁.comp e.symm.toRingHom))).base Q₁ =
         (Spec.map (CommRingCat.ofHom (f₂.comp e.symm.toRingHom))).base Q₂) :
    (Spec.map (CommRingCat.ofHom f₁)).base Q₁ = (Spec.map (CommRingCat.ofHom f₂)).base Q₂ := by
  apply PrimeSpectrum.ext; ext x
  have hx := congrArg (fun p : PrimeSpectrum B => e x ∈ p.asIdeal) h
  change (f₁ (e.symm (e x)) ∈ Q₁.asIdeal) = (f₂ (e.symm (e x)) ∈ Q₂.asIdeal) at hx
  rw [e.symm_apply_apply] at hx; exact Eq.to_iff hx

private lemma pullback_factor_base_eq {X : Scheme.{u}} {V : Type u} {C : V → Scheme.{u}}
    {A : Type u} [CommRing A] {I : Type u} {R : I → Type u} [∀ s, CommRing (R s)]
    (ν : (∐ C) ⟶ X) (νC : ∀ v, C v ⟶ X) (hν : ∀ v, Sigma.ι C v ≫ ν = νC v)
    (σ : Spec (.of A) ⟶ X) (φ : A →+* (∀ s, R s)) (iso : Spec (.of (∀ s, R s)) ≅ pullback ν σ)
    (h_snd : iso.hom ≫ pullback.snd ν σ = Spec.map (CommRingCat.ofHom φ))
    (vOf : I → V) (ι : ∀ s, Spec (.of (R s)) ⟶ C (vOf s))
    (h_fst : ∀ s, Spec.map (CommRingCat.ofHom (Pi.evalRingHom R s)) ≫ iso.hom ≫ pullback.fst ν σ = ι s ≫ Sigma.ι C (vOf s))
    (s₀ : I) (Q₀ : Spec (.of (R s₀))) :
    (νC (vOf s₀)).base ((ι s₀).base Q₀) =
      σ.base ((Spec.map (CommRingCat.ofHom φ)).base ((Spec.map (CommRingCat.ofHom (Pi.evalRingHom R s₀))).base Q₀)) := by
  have hm : ι s₀ ≫ νC (vOf s₀) = Spec.map (CommRingCat.ofHom (Pi.evalRingHom R s₀)) ≫ Spec.map (CommRingCat.ofHom φ) ≫ σ := by
    rw [← hν (vOf s₀), ← Category.assoc, ← h_fst s₀, Category.assoc, Category.assoc, pullback.condition, ← Category.assoc iso.hom, h_snd]
  simpa only [Scheme.Hom.comp_apply] using congrArg (fun m => m.base Q₀) hm

private lemma comap_val_eq_of_specMap_eq {O k E R C A B : Type u}
    [CommRing O] [CommRing k] [Algebra O k] [CommRing E] [Algebra O E]
    [CommRing R] [CommRing C] [CommRing A] [CommRing B]
    {S₁ S₂ : Subalgebra O E} (hS : S₁ = S₂) (φ : (S₁ ⊗[O] k) →+* C) (ev : C →+* R)
    (eA : (S₂ ⊗[O] k) ≃+* A) (eB : C ≃+* B) (ι : A →+* B)
    (hcomp : ∀ x : S₂ ⊗[O] k, eB (φ (hS.symm ▸ x)) = ι (eA x))
    (Q₀ : PrimeSpectrum R) (I : PrimeSpectrum A)
    (hPeq : (Spec.map (CommRingCat.ofHom φ)).base ((Spec.map (CommRingCat.ofHom ev)).base Q₀) =
      hS.symm ▸ (Spec.map (CommRingCat.ofHom eA.toRingHom)).base I) :
    Ideal.comap ι ((Spec.map (CommRingCat.ofHom (ev.comp eB.symm.toRingHom))).base Q₀).asIdeal = I.asIdeal := by
  subst hS; ext z
  have h1 := congrArg (fun p : PrimeSpectrum (S₁ ⊗[O] k) => eA.symm z ∈ p.asIdeal) hPeq
  have h2 : φ (eA.symm z) = eB.symm (ι z) :=
    eB.injective (by rw [eB.apply_symm_apply, hcomp (eA.symm z), eA.apply_symm_apply])
  have hL : (eA.symm z ∈ ((Spec.map (CommRingCat.ofHom φ)).base ((Spec.map (CommRingCat.ofHom ev)).base Q₀)).asIdeal) =
      (ev (eB.symm (ι z)) ∈ Q₀.asIdeal) := by change (ev (φ (eA.symm z)) ∈ Q₀.asIdeal) = _; rw [h2]
  have hR : (eA.symm z ∈ ((Spec.map (CommRingCat.ofHom eA.toRingHom)).base I).asIdeal) = (z ∈ I.asIdeal) := by
    change (eA (eA.symm z) ∈ I.asIdeal) = _; rw [eA.apply_symm_apply]
  exact Eq.to_iff (hL.symm.trans (h1.trans hR))

end SpecialFibreNormPropsAbstract

section SpecialFibreNormProps

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])

/-! ## Section 2: Nodal Preimages `p_src`, `p_dst` & Node Fiber Theorem -/

/-- Typed `Scheme` cast between component curves along `v₁ = v₂`. -/
def compCurveCast (hp : 2 < p) {v₁ v₂ : ClusterVertex L f} (hv : v₁ = v₂) :
    (clusterCompCurve ϖ hϖ f hp v₁).toScheme ⟶ (clusterCompCurve ϖ hϖ f hp v₂).toScheme :=
  eqToHom (by rw [hv])

/-- Preimage of the node `e` on its source (child) component `C_{src e}`. -/
def clusterNormPSrc (hp : 2 < p) (hR2 : 2 ≤ (polyRootSetIn L f).card) (e : ClusterEdge L f) :
    (clusterCompCurve ϖ hϖ f hp (clusterEdgeSrc L f e)).toScheme :=
  match e with
  | Sum.inl t =>
      let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t.1, t.2.1⟩
      have hnot : ¬ IsUberEven (polyRootSetIn L f) t.1.1 := fun h => (Nat.not_even_iff_odd.mpr t.2.2) h.1
      let v0 : ClusterVertex L f := Sum.inl ⟨t.1.1, t.1.2.1, t.1.2.2, hnot⟩
      have hsrc : clusterEdgeSrc L f (Sum.inl t) = v0 := by
        dsimp only [clusterEdgeSrc, clusterVertexOfProper]; exact dite_eq_right hnot
      have hd : compChartDenom ϖ hϖ f hR2 v0 (some none) = denomAnVBar ϖ hϖ f t' := by
        have hne : (vertexCluster f v0).1 ≠ polyRootSetIn L f := t.2.1
        dsimp only [compChartDenom]; exact dite_eq_right hne
      let P : PrimeSpectrum (compChartRing ϖ hϖ f hR2 v0 (some none)) :=
        (Spec.map (CommRingCat.ofHom (quadExtLocCastEquiv hd rfl).toRingHom)).base
          ⟨RingHom.ker (evAnOddChild ϖ hϖ f t' t.2.2).toRingHom,
            (RingHom.ker_isMaximal_of_surjective _ (evAnOddChild_surjective ϖ hϖ f t' t.2.2)).isPrime⟩
      (compCurveCast ϖ hϖ f hp hsrc.symm).base ((compChartOpen ϖ hϖ f hp hR2 v0 (some none)).base P)
  | Sum.inr (t, b) =>
      let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t.1, t.2.1⟩
      let AV := Localization.Away (denomAnVBar ϖ hϖ f t')
      let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
      let _ : Algebra (residueAlgCl L)
          (QuadExt AV (algebraMap (residueAlgCl L)[X] AV (hyperellipticInfPoly (compPoly ϖ hϖ f t'.1)))) :=
        ((algebraMap AV _).comp (algebraMap (residueAlgCl L) AV)).toAlgebra
      let proj : residueAlgCl L × residueAlgCl L →ₐ[residueAlgCl L] residueAlgCl L :=
        match b with | false => AlgHom.fst _ _ _ | true => AlgHom.snd _ _ _
      have hproj_surj : Function.Surjective proj := by cases b; exact Prod.fst_surjective; exact Prod.snd_surjective
      have hV : (denomAnVBar ϖ hϖ f t').eval 0 ≠ 0 := by rw [denomAnVBar_eval_zero]; exact anNodeConstBar_ne_zero ϖ hϖ f t'
      if hub : IsUberEven (polyRootSetIn L f) t.1.1 then
        let v0 : ClusterVertex L f := Sum.inr (⟨t.1.1, t.1.2.1, t.1.2.2, hub⟩, b)
        have hsrc : clusterEdgeSrc L f (Sum.inr (t, b)) = v0 := by
          dsimp only [clusterEdgeSrc, clusterVertexOfProper]; exact dite_eq_left hub
        have hd : compChartDenom ϖ hϖ f hR2 v0 (some none) = denomAnVBar ϖ hϖ f t' := by
          have hne : (vertexCluster f v0).1 ≠ polyRootSetIn L f := t.2.1
          dsimp only [compChartDenom]; exact dite_eq_right hne
        let P : PrimeSpectrum (compChartRing ϖ hϖ f hR2 v0 (some none)) :=
          (Spec.map (CommRingCat.ofHom (locAwayCastEquiv hd).toRingHom)).base
            ⟨RingHom.ker (evalLocAt (0 : residueAlgCl L) hV).toRingHom,
              (RingHom.ker_isMaximal_of_surjective _ fun r => ⟨algebraMap (residueAlgCl L) _ r, AlgHom.commutes _ r⟩).isPrime⟩
        (compCurveCast ϖ hϖ f hp hsrc.symm).base ((compChartOpen ϖ hϖ f hp hR2 v0 (some none)).base P)
      else
        let v0 : ClusterVertex L f := Sum.inl ⟨t.1.1, t.1.2.1, t.1.2.2, hub⟩
        have hsrc : clusterEdgeSrc L f (Sum.inr (t, b)) = v0 := by
          dsimp only [clusterEdgeSrc, clusterVertexOfProper]; exact dite_eq_right hub
        have hd : compChartDenom ϖ hϖ f hR2 v0 (some none) = denomAnVBar ϖ hϖ f t' := by
          have hne : (vertexCluster f v0).1 ≠ polyRootSetIn L f := t.2.1
          dsimp only [compChartDenom]; exact dite_eq_right hne
        have hsurj : Function.Surjective (proj.comp (evAnEvenChild ϖ hϖ f t' t.2.2)).toRingHom :=
          hproj_surj.comp (evAnEvenChild_surjective ϖ hϖ f hp t' t.2.2)
        let P : PrimeSpectrum (compChartRing ϖ hϖ f hR2 v0 (some none)) :=
          (Spec.map (CommRingCat.ofHom (quadExtLocCastEquiv hd rfl).toRingHom)).base
            ⟨RingHom.ker (proj.comp (evAnEvenChild ϖ hϖ f t' t.2.2)).toRingHom,
              (RingHom.ker_isMaximal_of_surjective _ hsurj).isPrime⟩
        (compCurveCast ϖ hϖ f hp hsrc.symm).base ((compChartOpen ϖ hϖ f hp hR2 v0 (some none)).base P)

/-- Preimage of the node `e` on its destination (parent) component `C_{dst e}`. -/
def clusterNormPDst (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hR2 : 2 ≤ (polyRootSetIn L f).card) (e : ClusterEdge L f) :
    (clusterCompCurve ϖ hϖ f hp (clusterEdgeDst L f e)).toScheme :=
  match e with
  | Sum.inl t =>
      let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t.1, t.2.1⟩
      let s := parentProper f t'
      have hnot : ¬ IsUberEven (polyRootSetIn L f) s.1 := fun h =>
        (Nat.not_even_iff_odd.mpr t.2.2) (h.2 t.1.1 (isChildCluster_clusterParent t.1.2.1 t.2.1))
      have hdst : clusterEdgeDst L f (Sum.inl t) = Sum.inl ⟨s.1, s.2.1, s.2.2, hnot⟩ := by
        have hnot' : ¬ IsUberEven (polyRootSetIn L f) (clusterParent (polyRootSetIn L f) t.1.1) := hnot
        dsimp only [clusterEdgeDst, clusterVertexOfProper]; exact dite_eq_right hnot'
      have ht_mem : t'.1.1 ∈ properChildren f s := mem_properChildren_parentProper f t'
      let P : PrimeSpectrum (compChartRing ϖ hϖ f hR2 (Sum.inl ⟨s.1, s.2.1, s.2.2, hnot⟩) (some (some ⟨t', ht_mem⟩))) :=
        ⟨RingHom.ker (evAnOddParent ϖ hϖ f t' t.2.2).toRingHom,
          (RingHom.ker_isMaximal_of_surjective _ (evAnOddParent_surjective ϖ hϖ f t' t.2.2)).isPrime⟩
      (compCurveCast ϖ hϖ f hp hdst.symm).base
        ((compChartOpen ϖ hϖ f hp hR2 (Sum.inl ⟨s.1, s.2.1, s.2.2, hnot⟩) (some (some ⟨t', ht_mem⟩))).base P)
  | Sum.inr (t, b) =>
      let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t.1, t.2.1⟩
      let s := parentProper f t'
      let AU := Localization.Away (denomAnUxBar ϖ hϖ f t')
      let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
      let _ : Algebra (residueAlgCl L)
          (QuadExt AU (algebraMap (residueAlgCl L)[X] AU (compPoly ϖ hϖ f s))) :=
        ((algebraMap AU _).comp (algebraMap (residueAlgCl L) AU)).toAlgebra
      have ht_mem : t'.1.1 ∈ properChildren f s := mem_properChildren_parentProper f t'
      let proj : residueAlgCl L × residueAlgCl L →ₐ[residueAlgCl L] residueAlgCl L :=
        match b with | false => AlgHom.fst _ _ _ | true => AlgHom.snd _ _ _
      have hproj_surj : Function.Surjective proj := by cases b; exact Prod.fst_surjective; exact Prod.snd_surjective
      have hU : (denomAnUxBar ϖ hϖ f t').eval (childCenterBar ϖ hϖ f s t'.1.1) ≠ 0 := by
        rw [denomAnUxBar_eval_center]; exact anNodeConstBar_ne_zero ϖ hϖ f t'
      if hub : IsUberEven (polyRootSetIn L f) s.1 then
        have hdst : clusterEdgeDst L f (Sum.inr (t, b)) = Sum.inr (⟨s.1, s.2.1, s.2.2, hub⟩, b) := by
          have hub' : IsUberEven (polyRootSetIn L f) (clusterParent (polyRootSetIn L f) t.1.1) := hub
          dsimp only [clusterEdgeDst, clusterVertexOfProper]; exact dite_eq_left hub'
        let P : PrimeSpectrum (compChartRing ϖ hϖ f hR2 (Sum.inr (⟨s.1, s.2.1, s.2.2, hub⟩, b)) (some (some ⟨t', ht_mem⟩))) :=
          ⟨RingHom.ker (evalLocAt (childCenterBar ϖ hϖ f s t'.1.1) hU).toRingHom,
            (RingHom.ker_isMaximal_of_surjective _ fun r => ⟨algebraMap (residueAlgCl L) _ r, AlgHom.commutes _ r⟩).isPrime⟩
        (compCurveCast ϖ hϖ f hp hdst.symm).base
          ((compChartOpen ϖ hϖ f hp hR2 (Sum.inr (⟨s.1, s.2.1, s.2.2, hub⟩, b)) (some (some ⟨t', ht_mem⟩))).base P)
      else
        have hdst : clusterEdgeDst L f (Sum.inr (t, b)) = Sum.inl ⟨s.1, s.2.1, s.2.2, hub⟩ := by
          have hub' : ¬ IsUberEven (polyRootSetIn L f) (clusterParent (polyRootSetIn L f) t.1.1) := hub
          dsimp only [clusterEdgeDst, clusterVertexOfProper]; exact dite_eq_right hub'
        have hsurj : Function.Surjective (proj.comp (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' t.2.2)).toRingHom :=
          hproj_surj.comp (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t' t.2.2)
        let P : PrimeSpectrum (compChartRing ϖ hϖ f hR2 (Sum.inl ⟨s.1, s.2.1, s.2.2, hub⟩) (some (some ⟨t', ht_mem⟩))) :=
          ⟨RingHom.ker (proj.comp (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' t.2.2)).toRingHom,
            (RingHom.ker_isMaximal_of_surjective _ hsurj).isPrime⟩
        (compCurveCast ϖ hϖ f hp hdst.symm).base
          ((compChartOpen ϖ hϖ f hp hR2 (Sum.inl ⟨s.1, s.2.1, s.2.2, hub⟩) (some (some ⟨t', ht_mem⟩))).base P)

lemma clusterNormPSrc_ne_PDst (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hR2 : 2 ≤ (polyRootSetIn L f).card) (e : ClusterEdge L f) :
    (⟨clusterEdgeSrc L f e, clusterNormPSrc ϖ hϖ f hp hR2 e⟩ :
        Σ v : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp v).toScheme) ≠
      ⟨clusterEdgeDst L f e, clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 e⟩ := by
  intro heq
  have hv := congrArg (fun z : Σ v : ClusterVertex L f, _ => (vertexCluster f z.1).1) heq
  have hsrc_v : (vertexCluster f (clusterEdgeSrc L f e)).1 = match e with | Sum.inl t => t.1.1 | Sum.inr (t, _) => t.1.1 := by
    rcases e with t | ⟨t, b⟩ <;> dsimp [clusterEdgeSrc, clusterVertexOfProper] <;> split_ifs <;> rfl
  have hdst_v : (vertexCluster f (clusterEdgeDst L f e)).1 =
      clusterParent (polyRootSetIn L f) (match e with | Sum.inl t => t.1.1 | Sum.inr (t, _) => t.1.1) := by
    rcases e with t | ⟨t, b⟩ <;> dsimp [clusterEdgeDst, clusterVertexOfProper] <;> split_ifs <;> rfl
  rw [hsrc_v, hdst_v] at hv
  rcases e with t | ⟨t, _⟩ <;>
    (have hlt := Finset.card_lt_card (isChildCluster_clusterParent t.1.2.1 t.2.1).2.2.1; rw [← hv] at hlt; exact lt_irrefl _ hlt)

section NodalPreimageHelpers

variable (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
  (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
  (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
  (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)

private lemma clusterNormComp_compCurveCast_apply {v₁ v₂ : ClusterVertex L f} (hv : v₁ = v₂)
    (y : (clusterCompCurve ϖ hϖ f hp v₁).toScheme) :
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v₂).base
        ((compCurveCast ϖ hϖ f hp hv).base y) =
      (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v₁).base y := by
  subst hv; simp [compCurveCast]

private lemma clusterNodeIso_inl_eq' (t0 : ProperCluster L f) (ht0 : t0.1 ≠ polyRootSetIn L f) (hodd : Odd t0.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t0, ht0⟩
    let _ : Algebra (residueAlgCl L)
        (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (Sum.inl ⟨t0, ht0, hodd⟩)).1 =
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).base
        ((Spec.map (CommRingCat.ofHom
          (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd).toRingEquiv.toRingHom)).base
          ⟨nodeIdeal1 (evAnOddParent ϖ hϖ f t hodd) (evAnOddChild ϖ hϖ f t hodd),
            (nodeIdeal1_isMaximal (evAnOddParent ϖ hϖ f t hodd) (evAnOddChild ϖ hϖ f t hodd)).isPrime⟩) := rfl

private lemma clusterNodeIso_inr_eq' (t0 : ProperCluster L f) (ht0 : t0.1 ≠ polyRootSetIn L f)
    (hev : Even t0.1.card) (b : Bool) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t0, ht0⟩
    let _ : Algebra (residueAlgCl L)
        (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (Sum.inr (⟨t0, ht0, hev⟩, b))).1 =
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).base
        ((Spec.map (CommRingCat.ofHom
          (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev).toRingEquiv.toRingHom)).base
          ⟨nodeIdeal2 (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev) (evAnEvenChild ϖ hϖ f t hev) b,
            (nodeIdeal2_isMaximal (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev) (evAnEvenChild ϖ hϖ f t hev)
              (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t hev)
              (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t hev) b).isPrime⟩) := rfl

private lemma clusterNormComp_compChartOpen_base (v : ClusterVertex L f) (α : CompChartIdx f v)
    (P : Spec (.of (compChartRing ϖ hϖ f hR2 v α))) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
          (compChartToChartIdx f hR2 v α) ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v).base
        ((compChartOpen ϖ hϖ f hp hR2 v α).base P) =
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (compChartToChartIdx f hR2 v α)).base
        ((Spec.map (CommRingCat.ofHom
          (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α).toRingHom)).base P) :=
  (Scheme.Hom.comp_apply _ _ P).symm.trans
    ((congrArg (fun m => m.base P)
      (compChartOpen_clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α)).trans
      (Scheme.Hom.comp_apply _ _ P))

private lemma clusterNormComp_chart_eq_specMap {v₁ v₂ : ClusterVertex L f} (hv : v₁ = v₂)
    (α : CompChartIdx f v₁) (i : ChartIdx L f) (hi : compChartToChartIdx f hR2 v₁ α = i)
    {S₂ : Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f)}
    (hS : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i = S₂)
    {A : Type u} [CommRing A] (P : PrimeSpectrum (compChartRing ϖ hϖ f hR2 v₁ α))
    (ψ : let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
         (S₂ ⊗[normRingOfIntegers L] residueAlgCl L) →+* A) (Q : PrimeSpectrum A)
    (hiff : let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      ∀ x : S₂ ⊗[normRingOfIntegers L] residueAlgCl L,
        (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v₁ α)
          (((congrArg (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2) hi).trans hS).symm ▸ x) ∈
          P.asIdeal ↔ ψ x ∈ Q.asIdeal) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v₂).base
        ((compCurveCast ϖ hϖ f hp hv).base ((compChartOpen ϖ hϖ f hp hR2 v₁ α).base P)) =
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).base
        (hS.symm ▸ (Spec.map (CommRingCat.ofHom ψ)).base Q) := by
  intro _
  refine (clusterNormComp_compCurveCast_apply (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 hv _).trans
    ((clusterNormComp_compChartOpen_base (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v₁ α P).trans ?_)
  let _ : Algebra (residueAlgCl L) (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (compChartToChartIdx f hR2 v₁ α) ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let φv : (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (compChartToChartIdx f hR2 v₁ α)
      ⊗[normRingOfIntegers L] residueAlgCl L) →+* compChartRing ϖ hϖ f hR2 v₁ α :=
    (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v₁ α).toRingHom
  exact specMap_base_eq_of_idx (S := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    hi hS φv ψ P Q (fun x => hiff x)

omit [FiniteDimensional K L] [IsDiscreteValuationRing (normRingOfIntegers L)] in
private lemma compChartToChartIdx_some_none_of_ne (v : ClusterVertex L f) (hne : (vertexCluster f v).1 ≠ polyRootSetIn L f) :
    compChartToChartIdx f hR2 v (some none) = Sum.inr (Sum.inr ⟨vertexCluster f v, hne⟩) := by
  dsimp only [compChartToChartIdx]; exact dite_eq_right hne

omit [FiniteDimensional K L] in
private lemma compChartDenom_some_none_of_ne (v : ClusterVertex L f) (hne : (vertexCluster f v).1 ≠ polyRootSetIn L f) :
    compChartDenom ϖ hϖ f hR2 v (some none) = denomAnVBar ϖ hϖ f ⟨vertexCluster f v, hne⟩ := by
  dsimp only [compChartDenom]; exact dite_eq_right hne

private lemma quadExtEvalTwo_eq_of_val_one {k A : Type u} [Field k] [CommRing A] {instA : Algebra k A}
    {h : A} (π : A →ₐ[k] k) (a : kˣ) (ha : a.1 = 1) {hsq : (a : k) ^ 2 = π h} (w : QuadExt A h) :
    quadExtEvalTwo π a hsq w = (π (w.fst + w.snd), π (w.fst - w.snd)) :=
  Prod.ext (by change π w.fst + a.1 * π w.snd = π (w.fst + w.snd); rw [ha, one_mul, map_add])
    (by change π w.fst - a.1 * π w.snd = π (w.fst - w.snd); rw [ha, one_mul, map_sub])

private lemma pSrc_odd_hq (tS : Finset L) (ht1 : IsCluster (polyRootSetIn L f) tS) (ht2 : 2 ≤ tS.card)
    (htne : tS ≠ polyRootSetIn L f) (hodd : Odd tS.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨⟨tS, ht1, ht2⟩, htne⟩
    let tn : NonUberEvenCluster L f := ⟨tS, ht1, ht2, fun h => (Nat.not_even_iff_odd.mpr hodd) h.1⟩
    let _ : Algebra (residueAlgCl L) (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    ∀ (hd : compChartDenom ϖ hϖ f hR2 (Sum.inl tn) (some none) = denomAnVBar ϖ hϖ f t')
      (hS' : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (compChartToChartIdx f hR2 (Sum.inl tn) (some none)) =
        coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t')
      (x : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L),
      quadExtLocCastEquiv hd rfl (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl tn) (some none) (hS'.symm ▸ x)) =
        (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' hodd x).1.2 := by
  intro _ t' tn _ hd hS' x
  have h_eq := quadExtLocCastEquiv_of_subalg_heq_algHom hS' hd (chartPreimageAn_hg_ch ϖ hϖ f t' (Sum.inl tn) rfl)
    (compChartToQuad_some_none_anChild_odd_heq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl tn) htne (Nat.not_even_iff_odd.mpr hodd))
    (eq_rec_heq_right (F := fun U : Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f) => U ⊗[normRingOfIntegers L] residueAlgCl L) hS' x)
  exact h_eq

private lemma clusterNormComp_pSrc_odd (tS : Finset L) (ht1 : IsCluster (polyRootSetIn L f) tS)
    (ht2 : 2 ≤ tS.card) (htne : tS ≠ polyRootSetIn L f) (hodd : Odd tS.card) :
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (clusterEdgeSrc L f (Sum.inl ⟨⟨tS, ht1, ht2⟩, htne, hodd⟩))).base
        (clusterNormPSrc ϖ hϖ f hp hR2 (Sum.inl ⟨⟨tS, ht1, ht2⟩, htne, hodd⟩)) =
      (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (Sum.inl ⟨⟨tS, ht1, ht2⟩, htne, hodd⟩)).1 := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f ∧ Odd t.1.card } := ⟨⟨tS, ht1, ht2⟩, htne, hodd⟩
  let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨⟨tS, ht1, ht2⟩, htne⟩
  have hnot : ¬ IsUberEven (polyRootSetIn L f) tS := fun h => (Nat.not_even_iff_odd.mpr hodd) h.1
  let tn : NonUberEvenCluster L f := ⟨tS, ht1, ht2, hnot⟩
  have hsrc : clusterEdgeSrc L f (Sum.inl t) = Sum.inl tn := by
    have hnot' : ¬ IsUberEven (polyRootSetIn L f) t.1.1 := hnot; dsimp only [clusterEdgeSrc, clusterVertexOfProper]; exact dite_eq_right hnot'
  have hi : compChartToChartIdx f hR2 (Sum.inl tn) (some none) = Sum.inr (Sum.inr t') := compChartToChartIdx_some_none_of_ne f hR2 (Sum.inl tn) htne
  have hd : compChartDenom ϖ hϖ f hR2 (Sum.inl tn) (some none) = denomAnVBar ϖ hϖ f t' := compChartDenom_some_none_of_ne ϖ hϖ f hR2 (Sum.inl tn) htne
  dsimp only [clusterNormPSrc]
  let _ : Algebra (residueAlgCl L) (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  have hS : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t')) =
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' := rfl
  refine (clusterNormComp_chart_eq_specMap (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    hsrc.symm (some none) (Sum.inr (Sum.inr t')) hi hS _
    (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' hodd).toRingEquiv.toRingHom _
    fun x => ?_).trans
    (clusterNodeIso_inl_eq' (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ⟨tS, ht1, ht2⟩ htne hodd).symm
  have hS' := (congrArg (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2) hi).trans hS
  let z := coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' hodd x
  have hq := pSrc_odd_hq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 tS ht1 ht2 htne hodd hd hS' x
  have hz_eq : evAnOddParent ϖ hϖ f t' hodd z.1.1 = evAnOddChild ϖ hϖ f t' hodd z.1.2 := z.2
  change evAnOddChild ϖ hϖ f t' hodd (quadExtLocCastEquiv hd rfl
    (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl tn) (some none) (hS'.symm ▸ x))) = 0 ↔
    evAnOddParent ϖ hϖ f t' hodd z.1.1 = 0
  exact iff_of_eq ((congrArg (fun w => evAnOddChild ϖ hϖ f t' hodd w = 0) hq).trans (congrArg (· = 0) hz_eq.symm))

private lemma pSrc_even_uberEven_hq (tS : Finset L) (ht1 : IsCluster (polyRootSetIn L f) tS) (ht2 : 2 ≤ tS.card)
    (htne : tS ≠ polyRootSetIn L f) (hev : Even tS.card) (b : Bool) (hub : IsUberEven (polyRootSetIn L f) tS) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨⟨tS, ht1, ht2⟩, htne⟩
    let v0 : ClusterVertex L f := Sum.inr (⟨tS, ht1, ht2, hub⟩, b)
    let _ : Algebra (residueAlgCl L) (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    ∀ (hd : compChartDenom ϖ hϖ f hR2 v0 (some none) = denomAnVBar ϖ hϖ f t')
      (hS' : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (compChartToChartIdx f hR2 v0 (some none)) =
        coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t')
      (x : coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L),
      let z := coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' hev x
      locAwayCastEquiv hd (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v0 (some none) (hS'.symm ▸ x)) =
        if b then z.1.2.fst - z.1.2.snd else z.1.2.fst + z.1.2.snd := by
  intro _ t' v0 _ hd hS' x
  exact locAwayCastEquiv_oneSheet_of_subalg_heq_algHom hS' hd rfl
    (by rw [compChartPoly_eq_one_of_uberEven ϖ hϖ f ⟨tS, ht1, ht2, hub⟩ b (some none), map_one])
    (compChartToQuad_some_none_anChild_even_heq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v0 htne hev)
    b (eq_rec_heq_right (F := fun U : Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f) => U ⊗[normRingOfIntegers L] residueAlgCl L) hS' x)

private lemma clusterNormComp_pSrc_even_uberEven (tS : Finset L) (ht1 : IsCluster (polyRootSetIn L f) tS)
    (ht2 : 2 ≤ tS.card) (htne : tS ≠ polyRootSetIn L f) (hev : Even tS.card) (b : Bool)
    (hub : IsUberEven (polyRootSetIn L f) tS) :
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (clusterEdgeSrc L f (Sum.inr (⟨⟨tS, ht1, ht2⟩, htne, hev⟩, b)))).base
        (clusterNormPSrc ϖ hϖ f hp hR2 (Sum.inr (⟨⟨tS, ht1, ht2⟩, htne, hev⟩, b))) =
      (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (Sum.inr (⟨⟨tS, ht1, ht2⟩, htne, hev⟩, b))).1 := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f ∧ Even t.1.card } := ⟨⟨tS, ht1, ht2⟩, htne, hev⟩
  let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨⟨tS, ht1, ht2⟩, htne⟩
  let v0 : ClusterVertex L f := Sum.inr (⟨tS, ht1, ht2, hub⟩, b)
  have hsrc : clusterEdgeSrc L f (Sum.inr (t, b)) = v0 := by
    have hub' : IsUberEven (polyRootSetIn L f) t.1.1 := hub; dsimp only [clusterEdgeSrc, clusterVertexOfProper]; exact dite_eq_left hub'
  have hi : compChartToChartIdx f hR2 v0 (some none) = Sum.inr (Sum.inr t') := compChartToChartIdx_some_none_of_ne f hR2 v0 htne
  have hd : compChartDenom ϖ hϖ f hR2 v0 (some none) = denomAnVBar ϖ hϖ f t' := compChartDenom_some_none_of_ne ϖ hϖ f hR2 v0 htne
  dsimp only [clusterNormPSrc]; rw [dite_eq_left hub]
  let _ : Algebra (residueAlgCl L) (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  have hS : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t')) =
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' := rfl
  refine (clusterNormComp_chart_eq_specMap (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    hsrc.symm (some none) (Sum.inr (Sum.inr t')) hi hS _
    (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' hev).toRingEquiv.toRingHom _
    fun x => ?_).trans
    (clusterNodeIso_inr_eq' (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ⟨tS, ht1, ht2⟩ htne hev b).symm
  have hS' := (congrArg (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2) hi).trans hS
  let z := coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' hev x
  have hq := pSrc_even_uberEven_hq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 tS ht1 ht2 htne hev b hub hd hS' x
  have hz_eq : evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' hev z.1.1 = evAnEvenChild ϖ hϖ f t' hev z.1.2 := z.2
  have hV : (denomAnVBar ϖ hϖ f t').eval 0 ≠ 0 := by rw [denomAnVBar_eval_zero]; exact anNodeConstBar_ne_zero ϖ hϖ f t'
  have hz2 : evAnEvenChild ϖ hϖ f t' hev z.1.2 = (evalLocAt 0 hV (z.1.2.fst + z.1.2.snd), evalLocAt 0 hV (z.1.2.fst - z.1.2.snd)) := by
    dsimp only [evAnEvenChild]; exact quadExtEvalTwo_eq_of_val_one _ _ Units.val_one z.1.2
  have hL : evalLocAt 0 hV (locAwayCastEquiv hd (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v0 (some none) (hS'.symm ▸ x))) =
      if b then (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' hev z.1.1).2
      else (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' hev z.1.1).1 :=
    (congrArg (evalLocAt 0 hV) hq).trans (by cases b; exact (congrArg Prod.fst (hz_eq.trans hz2)).symm; exact (congrArg Prod.snd (hz_eq.trans hz2)).symm)
  cases b <;> exact iff_of_eq (congrArg (· = 0) hL)

private lemma clusterNormComp_pSrc_even_not_uberEven (tS : Finset L) (ht1 : IsCluster (polyRootSetIn L f) tS)
    (ht2 : 2 ≤ tS.card) (htne : tS ≠ polyRootSetIn L f) (hev : Even tS.card) (b : Bool)
    (hub : ¬ IsUberEven (polyRootSetIn L f) tS) :
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (clusterEdgeSrc L f (Sum.inr (⟨⟨tS, ht1, ht2⟩, htne, hev⟩, b)))).base
        (clusterNormPSrc ϖ hϖ f hp hR2 (Sum.inr (⟨⟨tS, ht1, ht2⟩, htne, hev⟩, b))) =
      (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (Sum.inr (⟨⟨tS, ht1, ht2⟩, htne, hev⟩, b))).1 := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f ∧ Even t.1.card } := ⟨⟨tS, ht1, ht2⟩, htne, hev⟩
  let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨⟨tS, ht1, ht2⟩, htne⟩
  let v0 : ClusterVertex L f := Sum.inl ⟨tS, ht1, ht2, hub⟩
  have hsrc : clusterEdgeSrc L f (Sum.inr (t, b)) = v0 := by
    have hub' : ¬ IsUberEven (polyRootSetIn L f) t.1.1 := hub; dsimp only [clusterEdgeSrc, clusterVertexOfProper]; exact dite_eq_right hub'
  have hi : compChartToChartIdx f hR2 v0 (some none) = Sum.inr (Sum.inr t') := compChartToChartIdx_some_none_of_ne f hR2 v0 htne
  have hd : compChartDenom ϖ hϖ f hR2 v0 (some none) = denomAnVBar ϖ hϖ f t' := compChartDenom_some_none_of_ne ϖ hϖ f hR2 v0 htne
  dsimp only [clusterNormPSrc]; rw [dite_eq_right hub]
  let _ : Algebra (residueAlgCl L) (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let hS : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t')) =
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' := rfl
  refine (clusterNormComp_chart_eq_specMap (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    hsrc.symm (some none) (Sum.inr (Sum.inr t')) hi hS _
    (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' hev).toRingEquiv.toRingHom _
    fun x => ?_).trans
    (clusterNodeIso_inr_eq' (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ⟨tS, ht1, ht2⟩ htne hev b).symm
  let hS' := (congrArg (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2) hi).trans hS
  let z := coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' hev x
  have hq : quadExtLocCastEquiv hd rfl
      (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v0 (some none) (hS'.symm ▸ x)) = z.1.2 :=
    quadExtLocCastEquiv_of_subalg_heq_algHom hS' hd rfl
      (compChartToQuad_some_none_anChild_even_heq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v0 htne hev)
      (eq_rec_heq_right (F := fun U : Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f) => U ⊗[normRingOfIntegers L] residueAlgCl L) hS' x)
  have hz_eq : evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' hev z.1.1 = evAnEvenChild ϖ hϖ f t' hev z.1.2 := z.2
  cases b
  · change (evAnEvenChild ϖ hϖ f t' hev (quadExtLocCastEquiv hd rfl (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v0 (some none) (hS'.symm ▸ x)))).1 = 0 ↔ (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' hev z.1.1).1 = 0
    exact iff_of_eq ((congrArg (fun w => (evAnEvenChild ϖ hϖ f t' hev w).1 = 0) hq).trans (congrArg (· = 0) (congrArg Prod.fst hz_eq.symm)))
  · change (evAnEvenChild ϖ hϖ f t' hev (quadExtLocCastEquiv hd rfl (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v0 (some none) (hS'.symm ▸ x)))).2 = 0 ↔ (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' hev z.1.1).2 = 0
    exact iff_of_eq ((congrArg (fun w => (evAnEvenChild ϖ hϖ f t' hev w).2 = 0) hq).trans (congrArg (· = 0) (congrArg Prod.snd hz_eq.symm)))

private lemma clusterNormComp_pSrc_eq (e : ClusterEdge L f) :
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (clusterEdgeSrc L f e)).base (clusterNormPSrc ϖ hϖ f hp hR2 e) =
      (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e).1 := by
  rcases e with ⟨⟨tS, ht1, ht2⟩, htne, hodd⟩ | ⟨⟨⟨tS, ht1, ht2⟩, htne, hev⟩, b⟩
  · exact clusterNormComp_pSrc_odd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 tS ht1 ht2 htne hodd
  · by_cases hub : IsUberEven (polyRootSetIn L f) tS
    · exact clusterNormComp_pSrc_even_uberEven (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 tS ht1 ht2 htne hev b hub
    · exact clusterNormComp_pSrc_even_not_uberEven (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 tS ht1 ht2 htne hev b hub

private lemma clusterNormComp_pDst_odd (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f ∧ Odd t.1.card }) :
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (clusterEdgeDst L f (Sum.inl t))).base (clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 (Sum.inl t)) =
      (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl t)).1 := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t.1, t.2.1⟩
  let s := parentProper f t'
  have hnot : ¬ IsUberEven (polyRootSetIn L f) s.1 := fun h =>
    (Nat.not_even_iff_odd.mpr t.2.2) (h.2 t.1.1 (isChildCluster_clusterParent t.1.2.1 t.2.1))
  let v0 : ClusterVertex L f := Sum.inl ⟨s.1, s.2.1, s.2.2, hnot⟩
  have hdst : clusterEdgeDst L f (Sum.inl t) = v0 := by
    have hnot' : ¬ IsUberEven (polyRootSetIn L f) (clusterParent (polyRootSetIn L f) t.1.1) := hnot
    dsimp only [clusterEdgeDst, clusterVertexOfProper]; exact dite_eq_right hnot'
  have ht_mem : t'.1.1 ∈ properChildren f s := mem_properChildren_parentProper f t'
  let _ : Algebra (residueAlgCl L) (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let hS : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t')) =
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' := rfl
  refine (clusterNormComp_chart_eq_specMap (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    hdst.symm (some (some ⟨t', ht_mem⟩)) (Sum.inr (Sum.inr t')) rfl hS _
    (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' t.2.2).toRingEquiv.toRingHom _
    fun x => ?_).trans
    (clusterNodeIso_inl_eq' (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t.1 t.2.1 t.2.2).symm
  let z := coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' t.2.2 x
  have hq : compChartToQuad_anParent (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v0 ⟨t', ht_mem⟩ x = z.1.1 :=
    (compChartToQuad_anParent_odd_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' t.2.2 v0 ht_mem x).trans (quadExt_eta _)
  change evAnOddParent ϖ hϖ f t' t.2.2
    (compChartToQuad_anParent (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v0 ⟨t', ht_mem⟩ x) = 0 ↔
    evAnOddParent ϖ hϖ f t' t.2.2 z.1.1 = 0
  exact iff_of_eq (congrArg (fun w => evAnOddParent ϖ hϖ f t' t.2.2 w = 0) hq)

private lemma clusterNormComp_pDst_even_uberEven (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f ∧ Even t.1.card })
    (b : Bool) (hub : IsUberEven (polyRootSetIn L f) (parentProper f ⟨t.1, t.2.1⟩).1) :
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (clusterEdgeDst L f (Sum.inr (t, b)))).base (clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 (Sum.inr (t, b))) =
      (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (t, b))).1 := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t.1, t.2.1⟩
  let s := parentProper f t'
  let v0 : ClusterVertex L f := Sum.inr (⟨s.1, s.2.1, s.2.2, hub⟩, b)
  have hdst : clusterEdgeDst L f (Sum.inr (t, b)) = v0 := by
    have hub' : IsUberEven (polyRootSetIn L f) (clusterParent (polyRootSetIn L f) t.1.1) := hub
    dsimp only [clusterEdgeDst, clusterVertexOfProper]; exact dite_eq_left hub'
  have ht_mem : t'.1.1 ∈ properChildren f s := mem_properChildren_parentProper f t'
  dsimp only [clusterNormPDst]; rw [dite_eq_left hub]
  let _ : Algebra (residueAlgCl L) (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let hS : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t')) =
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' := rfl
  refine (clusterNormComp_chart_eq_specMap (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    hdst.symm (some (some ⟨t', ht_mem⟩)) (Sum.inr (Sum.inr t')) rfl hS _
    (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' t.2.2).toRingEquiv.toRingHom _
    fun x => ?_).trans
    (clusterNodeIso_inr_eq' (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t.1 t.2.1 t.2.2 b).symm
  let z := coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' t.2.2 x
  have hq : compChartToQuad_anParent (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v0 ⟨t', ht_mem⟩ x = z.1.1 :=
    (compChartToQuad_anParent_even_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' t.2.2 v0 ht_mem x).trans (quadExt_eta _)
  have hq' : compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
      v0 (some (some ⟨t', ht_mem⟩)) x = if b then z.1.1.fst - z.1.1.snd else z.1.1.fst + z.1.1.snd :=
    (congrArg (compChartQuadProj ϖ hϖ f hR2 v0 (some (some ⟨t', ht_mem⟩))) hq).trans rfl
  have hU : (denomAnUxBar ϖ hϖ f t').eval (childCenterBar ϖ hϖ f s t'.1.1) ≠ 0 := by
    rw [denomAnUxBar_eval_center]; exact anNodeConstBar_ne_zero ϖ hϖ f t'
  have ha_eq := anScaleBar_eq_parentUnit_of_isUberEven (p := p) ϖ hϖ f hp hc S heven_d t' hub
  have hrat1 : (Units.mk0 (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t')
      (anScaleBar_ne_zero (p := p) ϖ hϖ f hp hc S heven_d t') *
      (Units.mk0 ((anParentUnitPoly ϖ hϖ f t').eval (childCenterBar ϖ hϖ f s t'.1.1))
        (anParentUnitPoly_eval_center_ne_zero ϖ hϖ f t'))⁻¹).1 = 1 := by
    change anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t' *
      ((anParentUnitPoly ϖ hϖ f t').eval (childCenterBar ϖ hϖ f s t'.1.1))⁻¹ = 1
    rw [← ha_eq, mul_inv_cancel₀ (anParentUnitPoly_eval_center_ne_zero ϖ hϖ f t')]
  have hz1 : evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' t.2.2 z.1.1 =
      (evalLocAt (childCenterBar ϖ hϖ f s t'.1.1) hU (z.1.1.fst + z.1.1.snd),
       evalLocAt (childCenterBar ϖ hϖ f s t'.1.1) hU (z.1.1.fst - z.1.1.snd)) := by
    dsimp only [evAnEvenParent]; exact quadExtEvalTwo_eq_of_val_one _ _ hrat1 z.1.1
  cases b
  · change evalLocAt (childCenterBar ϖ hϖ f s t'.1.1) hU (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v0 (some (some ⟨t', ht_mem⟩)) x) = 0 ↔ (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' t.2.2 z.1.1).1 = 0
    exact iff_of_eq ((congrArg (fun w => evalLocAt (childCenterBar ϖ hϖ f s t'.1.1) hU w = 0) hq').trans (congrArg (· = 0) (congrArg Prod.fst hz1).symm))
  · change evalLocAt (childCenterBar ϖ hϖ f s t'.1.1) hU (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v0 (some (some ⟨t', ht_mem⟩)) x) = 0 ↔ (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' t.2.2 z.1.1).2 = 0
    exact iff_of_eq ((congrArg (fun w => evalLocAt (childCenterBar ϖ hϖ f s t'.1.1) hU w = 0) hq').trans (congrArg (· = 0) (congrArg Prod.snd hz1).symm))

private lemma clusterNormComp_pDst_even_not_uberEven (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f ∧ Even t.1.card })
    (b : Bool) (hub : ¬ IsUberEven (polyRootSetIn L f) (parentProper f ⟨t.1, t.2.1⟩).1) :
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (clusterEdgeDst L f (Sum.inr (t, b)))).base (clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 (Sum.inr (t, b))) =
      (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (t, b))).1 := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t.1, t.2.1⟩
  let s := parentProper f t'
  let v0 : ClusterVertex L f := Sum.inl ⟨s.1, s.2.1, s.2.2, hub⟩
  have hdst : clusterEdgeDst L f (Sum.inr (t, b)) = v0 := by
    have hub' : ¬ IsUberEven (polyRootSetIn L f) (clusterParent (polyRootSetIn L f) t.1.1) := hub
    dsimp only [clusterEdgeDst, clusterVertexOfProper]; exact dite_eq_right hub'
  have ht_mem : t'.1.1 ∈ properChildren f s := mem_properChildren_parentProper f t'
  dsimp only [clusterNormPDst]; rw [dite_eq_right hub]
  let _ : Algebra (residueAlgCl L) (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let hS : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t')) =
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' := rfl
  refine (clusterNormComp_chart_eq_specMap (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    hdst.symm (some (some ⟨t', ht_mem⟩)) (Sum.inr (Sum.inr t')) rfl hS _
    (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' t.2.2).toRingEquiv.toRingHom _
    fun x => ?_).trans
    (clusterNodeIso_inr_eq' (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t.1 t.2.1 t.2.2 b).symm
  let z := coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' t.2.2 x
  have hq : compChartToQuad_anParent (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v0 ⟨t', ht_mem⟩ x = z.1.1 :=
    (compChartToQuad_anParent_even_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' t.2.2 v0 ht_mem x).trans (quadExt_eta _)
  cases b
  · change (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' t.2.2 (compChartToQuad_anParent (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v0 ⟨t', ht_mem⟩ x)).1 = 0 ↔ (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' t.2.2 z.1.1).1 = 0
    exact iff_of_eq (congrArg (fun w => (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' t.2.2 w).1 = 0) hq)
  · change (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' t.2.2 (compChartToQuad_anParent (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits v0 ⟨t', ht_mem⟩ x)).2 = 0 ↔ (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' t.2.2 z.1.1).2 = 0
    exact iff_of_eq (congrArg (fun w => (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' t.2.2 w).2 = 0) hq)

private lemma clusterNormComp_pDst_eq (e : ClusterEdge L f) :
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (clusterEdgeDst L f e)).base (clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 e) =
      (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e).1 := by
  rcases e with t | ⟨t, b⟩
  · exact clusterNormComp_pDst_odd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t
  · by_cases hub : IsUberEven (polyRootSetIn L f) (parentProper f ⟨t.1, t.2.1⟩).1
    · exact clusterNormComp_pDst_even_uberEven (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t b hub
    · exact clusterNormComp_pDst_even_not_uberEven (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t b hub

private lemma clusterNorm_node_fiber_of_two (e : ClusterEdge L f) (i : ChartIdx L f)
    {B : Type u} [CommRing B] (eB : chartPreimageRing ϖ hϖ f hR2 i ≃+* B) (I₁ I₂ : Ideal B)
    [IsOpenImmersion (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i)]
    (hnode_in : (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e).1 ∈
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).opensRange)
    (hmem : ∀ (s₀ : ChartPreimageIdx f hR2 i) (Q₀ : Spec (.of (compChartRing ϖ hϖ f hR2 s₀.1 s₀.2.choose))),
      let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      let R_i : ChartPreimageIdx f hR2 i → Type u := fun s => compChartRing ϖ hϖ f hR2 s.1 s.2.choose
      let _ : Algebra (residueAlgCl L)
          (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
            ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
      let φi : (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
            ⊗[normRingOfIntegers L] residueAlgCl L) →+* chartPreimageRing ϖ hϖ f hR2 i :=
        (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).toRingHom
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).base
        ((Spec.map (CommRingCat.ofHom φi)).base
          ((Spec.map (CommRingCat.ofHom (Pi.evalRingHom R_i s₀))).base Q₀)) =
        (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e).1 →
      ((Spec.map (CommRingCat.ofHom ((Pi.evalRingHom R_i s₀).comp eB.symm.toRingHom))).base Q₀).asIdeal = I₁ ∨
      ((Spec.map (CommRingCat.ofHom ((Pi.evalRingHom R_i s₀).comp eB.symm.toRingHom))).base Q₀).asIdeal = I₂)
    (v : ClusterVertex L f) (y : (clusterCompCurve ϖ hϖ f hp v).toScheme) :
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v).base y =
        (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e).1 ↔
      ((⟨v, y⟩ : Σ w : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp w).toScheme) =
          ⟨clusterEdgeSrc L f e, clusterNormPSrc ϖ hϖ f hp hR2 e⟩ ∨
       (⟨v, y⟩ : Σ w : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp w).toScheme) =
          ⟨clusterEdgeDst L f e, clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 e⟩) := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let ν := clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  let _ : Algebra (residueAlgCl L) (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let σi := specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  have _ := specChartX₀_isOpenImmersion (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  let R_i : ChartPreimageIdx f hR2 i → Type u := fun s => compChartRing ϖ hϖ f hR2 s.1 s.2.choose
  let φi : (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L) →+* chartPreimageRing ϖ hϖ f hR2 i :=
    (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).toRingHom
  have hsrc_maps := clusterNormComp_pSrc_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e
  have hdst_maps := clusterNormComp_pDst_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e
  constructor
  · intro hvy
    have hopen_of : ∀ (w : ClusterVertex L f) (z : (clusterCompCurve ϖ hϖ f hp w).toScheme),
        (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 w).base z =
          (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e).1 →
        ∃ (hw_ex : ∃ α : CompChartIdx f w, compChartToChartIdx f hR2 w α = i)
          (Q₀ : Spec (.of (compChartRing ϖ hϖ f hR2 w hw_ex.choose))),
          (compChartOpen ϖ hϖ f hp hR2 w hw_ex.choose).base Q₀ = z := fun w z hwz => by
      have hz_in : z ∈ (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 w) ⁻¹ᵁ σi.opensRange := by
        change (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 w).base z ∈ σi.opensRange; rw [hwz]; exact hnode_in
      have hw_ex : ∃ α : CompChartIdx f w, compChartToChartIdx f hR2 w α = i := by
        by_contra hno; rw [(clusterNormComp_preimage_specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 w i).2 hno] at hz_in; exact hz_in
      have _ := compChartOpen_isOpenImmersion ϖ hϖ f hp hR2 w hw_ex.choose
      obtain ⟨Q₀, hQ₀⟩ : z ∈ (compChartOpen ϖ hϖ f hp hR2 w hw_ex.choose).opensRange := by
        rw [← (clusterNormComp_preimage_specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 w i).1 hw_ex.choose hw_ex.choose_spec]; exact hz_in
      exact ⟨hw_ex, Q₀, hQ₀⟩
    obtain ⟨hv_ex, Q, hQ⟩ := hopen_of v y hvy; obtain ⟨hsrc_ex, Q_src, hQ_src⟩ := hopen_of _ _ hsrc_maps; obtain ⟨hdst_ex, Q_dst, hQ_dst⟩ := hopen_of _ _ hdst_maps
    let sIdx : ChartPreimageIdx f hR2 i := ⟨v, hv_ex⟩; let sSrc : ChartPreimageIdx f hR2 i := ⟨clusterEdgeSrc L f e, hsrc_ex⟩; let sDst : ChartPreimageIdx f hR2 i := ⟨clusterEdgeDst L f e, hdst_ex⟩
    let M : PrimeSpectrum B := (Spec.map (CommRingCat.ofHom ((Pi.evalRingHom R_i sIdx).comp eB.symm.toRingHom))).base Q
    let M_src : PrimeSpectrum B := (Spec.map (CommRingCat.ofHom ((Pi.evalRingHom R_i sSrc).comp eB.symm.toRingHom))).base Q_src
    let M_dst : PrimeSpectrum B := (Spec.map (CommRingCat.ofHom ((Pi.evalRingHom R_i sDst).comp eB.symm.toRingHom))).base Q_dst
    have hM_inj : ∀ (s₁ s₂ : ChartPreimageIdx f hR2 i) (Q₁ : Spec (.of (compChartRing ϖ hϖ f hR2 s₁.1 s₁.2.choose))) (Q₂ : Spec (.of (compChartRing ϖ hϖ f hR2 s₂.1 s₂.2.choose))),
        (Spec.map (CommRingCat.ofHom ((Pi.evalRingHom R_i s₁).comp eB.symm.toRingHom))).base Q₁ = (Spec.map (CommRingCat.ofHom ((Pi.evalRingHom R_i s₂).comp eB.symm.toRingHom))).base Q₂ →
        (⟨s₁.1, (compChartOpen ϖ hϖ f hp hR2 s₁.1 s₁.2.choose).base Q₁⟩ : Σ w : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp w).toScheme) =
        ⟨s₂.1, (compChartOpen ϖ hϖ f hp hR2 s₂.1 s₂.2.choose).base Q₂⟩ := fun s₁ s₂ Q₁ Q₂ hMeq => by
      have hQpi := specMap_eq_of_comp_ringEquiv_symm eB (Pi.evalRingHom R_i s₁) (Pi.evalRingHom R_i s₂) Q₁ Q₂ hMeq
      have hfst := congrArg ((chartPreimageIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).hom ≫ pullback.fst ν σi).base hQpi
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, chartPreimageIso_factor_fst, chartPreimageIso_factor_fst, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hfst
      exact (sigmaι_eq_iff (fun w : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp w).toScheme) _ _ _ _).mp hfst
    have hpull_s : ∀ (s₀ : ChartPreimageIdx f hR2 i) (Q₀ : Spec (.of (compChartRing ϖ hϖ f hR2 s₀.1 s₀.2.choose))),
        (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 s₀.1).base ((compChartOpen ϖ hϖ f hp hR2 s₀.1 s₀.2.choose).base Q₀) =
        σi.base ((Spec.map (CommRingCat.ofHom φi)).base ((Spec.map (CommRingCat.ofHom (Pi.evalRingHom R_i s₀))).base Q₀)) :=
      fun s₀ Q₀ => pullback_factor_base_eq ν (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
        (sigma_ι_clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) σi φi
        (chartPreimageIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i)
        (chartPreimageIso_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i) Subtype.val
        (fun s => compChartOpen ϖ hϖ f hp hR2 s.1 s.2.choose) (chartPreimageIso_factor_fst (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i) s₀ Q₀
    have hsd_ne : M_src.asIdeal ≠ M_dst.asIdeal := fun heq =>
      clusterNormPSrc_ne_PDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 e (by rw [← hQ_src, ← hQ_dst]; exact hM_inj sSrc sDst Q_src Q_dst (PrimeSpectrum.ext heq))
    have hM_or : M = M_src ∨ M = M_dst :=
      (eq_or_eq_of_mem_pair hsd_ne (hmem sSrc Q_src (by rw [← hpull_s, hQ_src]; exact hsrc_maps))
        (hmem sDst Q_dst (by rw [← hpull_s, hQ_dst]; exact hdst_maps)) (hmem sIdx Q (by rw [← hpull_s, hQ]; exact hvy))).imp PrimeSpectrum.ext PrimeSpectrum.ext
    rcases hM_or with hMS | hMD
    · exact Or.inl (by rw [← hQ, ← hQ_src]; exact hM_inj sIdx sSrc Q Q_src hMS)
    · exact Or.inr (by rw [← hQ, ← hQ_dst]; exact hM_inj sIdx sDst Q Q_dst hMD)
  · rintro (h | h)
    · rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hy⟩; rw [eq_of_heq hy]; exact hsrc_maps
    · rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hy⟩; rw [eq_of_heq hy]; exact hdst_maps

private lemma clusterNorm_node_fiber_odd (t0 : ProperCluster L f) (ht0 : t0.1 ≠ polyRootSetIn L f)
    (hodd : Odd t0.1.card) (v : ClusterVertex L f) (y : (clusterCompCurve ϖ hϖ f hp v).toScheme) :
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v).base y =
        (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨t0, ht0, hodd⟩)).1 ↔
      ((⟨v, y⟩ : Σ w : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp w).toScheme) =
          ⟨clusterEdgeSrc L f (Sum.inl ⟨t0, ht0, hodd⟩), clusterNormPSrc ϖ hϖ f hp hR2 (Sum.inl ⟨t0, ht0, hodd⟩)⟩ ∨
       (⟨v, y⟩ : Σ w : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp w).toScheme) =
          ⟨clusterEdgeDst L f (Sum.inl ⟨t0, ht0, hodd⟩), clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 (Sum.inl ⟨t0, ht0, hodd⟩)⟩) := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t0, ht0⟩
  let i : ChartIdx L f := Sum.inr (Sum.inr t')
  have _ := specChartX₀_isOpenImmersion (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  let π₁ := evAnOddParent ϖ hϖ f t' hodd
  let π₂ := evAnOddChild ϖ hϖ f t' hodd
  let eP := (chartPreimageAnEquivProd (p := p) ϖ hϖ f hp hR2 t').toRingEquiv
  refine clusterNorm_node_fiber_of_two (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    (Sum.inl ⟨t0, ht0, hodd⟩) i eP
    (Ideal.comap (RingHom.fst _ _) (RingHom.ker π₁.toRingHom))
    (Ideal.comap (RingHom.snd _ _) (RingHom.ker π₂.toRingHom))
    (by rw [clusterNodeIso_inl_eq' (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t0 ht0 hodd]; exact ⟨_, rfl⟩)
    (fun s₀ Q₀ hEq => ?_) v y
  let _ : Algebra (residueAlgCl L) (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let R_i : ChartPreimageIdx f hR2 i → Type u := fun s => compChartRing ϖ hϖ f hR2 s.1 s.2.choose
  let φi : (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L) →+* chartPreimageRing ϖ hϖ f hR2 i :=
    (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).toRingHom
  let _ : Algebra (residueAlgCl L) (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let hS : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i = coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' := rfl
  have hPeq := (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).isOpenEmbedding.injective
    (hEq.trans (clusterNodeIso_inl_eq' (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t0 ht0 hodd))
  exact (algFiberProd_node_primes_1 π₁ π₂ (evAnOddParent_surjective ϖ hϖ f t' hodd) (evAnOddChild_surjective ϖ hϖ f t' hodd) _).mp
    (comap_val_eq_of_specMap_eq hS φi (Pi.evalRingHom R_i s₀)
      (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' hodd).toRingEquiv eP
      (Subalgebra.val (AlgFiberProd π₁ π₂)).toRingHom
      (chartPreimageAnEquivProd_comp_odd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t' hodd)
      Q₀ ⟨nodeIdeal1 π₁ π₂, (nodeIdeal1_isMaximal π₁ π₂).isPrime⟩ hPeq)

private lemma clusterNorm_node_fiber_even (t0 : ProperCluster L f) (ht0 : t0.1 ≠ polyRootSetIn L f)
    (hev : Even t0.1.card) (b : Bool) (v : ClusterVertex L f) (y : (clusterCompCurve ϖ hϖ f hp v).toScheme) :
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v).base y =
        (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (⟨t0, ht0, hev⟩, b))).1 ↔
      ((⟨v, y⟩ : Σ w : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp w).toScheme) =
          ⟨clusterEdgeSrc L f (Sum.inr (⟨t0, ht0, hev⟩, b)), clusterNormPSrc ϖ hϖ f hp hR2 (Sum.inr (⟨t0, ht0, hev⟩, b))⟩ ∨
       (⟨v, y⟩ : Σ w : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp w).toScheme) =
          ⟨clusterEdgeDst L f (Sum.inr (⟨t0, ht0, hev⟩, b)), clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 (Sum.inr (⟨t0, ht0, hev⟩, b))⟩) := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t0, ht0⟩
  let i : ChartIdx L f := Sum.inr (Sum.inr t')
  have _ := specChartX₀_isOpenImmersion (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  let π₁ := evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t' hev
  let π₂ := evAnEvenChild ϖ hϖ f t' hev
  let proj : residueAlgCl L × residueAlgCl L →+* residueAlgCl L := match b with | false => RingHom.fst _ _ | true => RingHom.snd _ _
  let eP := (chartPreimageAnEquivProd (p := p) ϖ hϖ f hp hR2 t').toRingEquiv
  refine clusterNorm_node_fiber_of_two (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    (Sum.inr (⟨t0, ht0, hev⟩, b)) i eP
    (Ideal.comap (RingHom.fst _ _) (RingHom.ker (proj.comp π₁.toRingHom)))
    (Ideal.comap (RingHom.snd _ _) (RingHom.ker (proj.comp π₂.toRingHom)))
    (by rw [clusterNodeIso_inr_eq' (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t0 ht0 hev b]; exact ⟨_, rfl⟩)
    (fun s₀ Q₀ hEq => ?_) v y
  let _ : Algebra (residueAlgCl L) (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let R_i : ChartPreimageIdx f hR2 i → Type u := fun s => compChartRing ϖ hϖ f hR2 s.1 s.2.choose
  let φi : (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⊗[normRingOfIntegers L] residueAlgCl L) →+* chartPreimageRing ϖ hϖ f hR2 i :=
    (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).toRingHom
  let _ : Algebra (residueAlgCl L) (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let hS : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i = coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t' := rfl
  let eA := (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t' hev).toRingEquiv
  let I : PrimeSpectrum (AlgFiberProd π₁ π₂) := ⟨nodeIdeal2 π₁ π₂ b, (nodeIdeal2_isMaximal π₁ π₂ (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t' hev) (evAnEvenChild_surjective ϖ hϖ f hp t' hev) b).isPrime⟩
  have hPeq := (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).isOpenEmbedding.injective
    (hEq.trans (clusterNodeIso_inr_eq' (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t0 ht0 hev b))
  let M := (Spec.map (CommRingCat.ofHom ((Pi.evalRingHom R_i s₀).comp eP.symm.toRingHom))).base Q₀
  have hcomap : Ideal.comap (Subalgebra.val (AlgFiberProd π₁ π₂)).toRingHom M.asIdeal = nodeIdeal2 π₁ π₂ b := by
    refine comap_val_eq_of_specMap_eq hS φi (Pi.evalRingHom R_i s₀) eA eP (Subalgebra.val (AlgFiberProd π₁ π₂)).toRingHom ?_ Q₀ I ?_
    · exact chartPreimageAnEquivProd_comp_even (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t' hev
    · exact hPeq
  exact (algFiberProd_node_primes_2 π₁ π₂ (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t' hev) (evAnEvenChild_surjective ϖ hϖ f hp t' hev) b M).mp hcomap

end NodalPreimageHelpers

lemma clusterNorm_node_fiber (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (e : ClusterEdge L f) (v : ClusterVertex L f) (y : (clusterCompCurve ϖ hϖ f hp v).toScheme) :
    (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v).base y =
        (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e).1 ↔
      ((⟨v, y⟩ : Σ w : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp w).toScheme) =
          ⟨clusterEdgeSrc L f e, clusterNormPSrc ϖ hϖ f hp hR2 e⟩ ∨
       (⟨v, y⟩ : Σ w : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp w).toScheme) =
          ⟨clusterEdgeDst L f e, clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 e⟩) := by
  rcases e with ⟨t0, ht0, hodd⟩ | ⟨⟨t0, ht0, hev⟩, b⟩
  · exact clusterNorm_node_fiber_odd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t0 ht0 hodd v y
  · exact clusterNorm_node_fiber_even (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t0 ht0 hev b v y

/-! ## Section 3: Connectedness, Nonemptiness & `SpecialFibreNormData` Assembly -/

lemma clusterSpecialFibre_nonempty (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    Nonempty (specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)) := by
  let v₀ := clusterVertexOfProper L f (rootProper f hR2) false
  let y₀ := (Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v₀ none).toRingHom) ≫
    compChartOpen ϖ hϖ f hp hR2 v₀ none).base ⟨⊥, Ideal.isPrime_bot⟩
  exact ⟨(clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v₀).base y₀⟩

lemma clusterSpecialFibre_connected (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    ConnectedSpace (specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)) := by
  have _ := clusterSpecialFibre_nonempty (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  have hdeg : 2 ≤ f.natDegree := by rw [← polyRootSetIn_card L hf_sep hf_splits]; exact hR2
  refine connectedSpace_iff_clopen.mpr ⟨inferInstance, fun U hU => ?_⟩
  by_cases hUne : U.Nonempty
  · right
    obtain ⟨x₀, hx₀⟩ := hUne
    have hsurj := (clusterNorm_surj (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).surj
    have hconst_v : ∀ v : ClusterVertex L f,
        (∀ y : (clusterCompCurve ϖ hϖ f hp v).toScheme,
          (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v).base y ∈ U) ∨
        (∀ y : (clusterCompCurve ϖ hϖ f hp v).toScheme,
          (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v).base y ∉ U) := fun v => by
      have _ : IsIntegral (clusterCompCurve ϖ hϖ f hp v).toScheme := SimplyBranched.smoothCurve_isIntegral _
      let νv := clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v
      have hcl : IsClopen (νv.base ⁻¹' U) := hU.preimage νv.continuous
      rcases isClopen_iff.mp hcl with hempty | huniv
      · exact Or.inr fun y hy => by change y ∈ _ ⁻¹' U at hy; rw [hempty] at hy; exact hy
      · exact Or.inl fun y => by change y ∈ _ ⁻¹' U; rw [huniv]; trivial
    let P : ClusterVertex L f → Prop := fun v =>
      ∀ y : (clusterCompCurve ϖ hϖ f hp v).toScheme,
        (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v).base y ∈ U
    have hedge : ∀ u v : ClusterVertex L f, ClusterGraph L f u v → (P u ↔ P v) := by
      rintro u v ⟨e, hdir⟩
      have heq : (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (clusterEdgeSrc L f e)).base
          (clusterNormPSrc ϖ hϖ f hp hR2 e) =
        (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (clusterEdgeDst L f e)).base
          (clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 e) :=
        ((clusterNorm_node_fiber (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e _ _).mpr (Or.inl rfl)).trans
          ((clusterNorm_node_fiber (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e _ _).mpr (Or.inr rfl)).symm
      have hsd : P (clusterEdgeSrc L f e) ↔ P (clusterEdgeDst L f e) :=
        ⟨fun hu => (hconst_v (clusterEdgeDst L f e)).resolve_right fun hv =>
            hv (clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 e) (heq ▸ hu (clusterNormPSrc ϖ hϖ f hp hR2 e)),
         fun hv => (hconst_v (clusterEdgeSrc L f e)).resolve_right fun hu =>
            hu (clusterNormPSrc ϖ hϖ f hp hR2 e) (heq.symm ▸ hv (clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 e))⟩
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hsd; exact hsd.symm
    obtain ⟨p₀, hp₀⟩ := hsurj x₀
    obtain ⟨⟨v₀, y₀⟩, hvy₀⟩ := (sigmaMk (fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).toScheme)).surjective p₀
    have hPv₀ : P v₀ := by
      rcases hconst_v v₀ with h | h; exact h
      have h1 : (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v₀).base y₀ = x₀ := by
        rw [← sigma_ι_clusterNorm, Scheme.Hom.comp_apply, ← sigmaMk_mk, hvy₀, hp₀]
      exact absurd (h1.symm ▸ hx₀) (h y₀)
    have hPall : ∀ v : ClusterVertex L f, P v := fun v => by
      have hpath := clusterGraph_connected L hf_sep hf_splits hdeg v₀ v
      induction hpath with
      | refl => exact hPv₀
      | tail _ hbc ih => exact (hedge _ _ hbc).mp ih
    ext x; simp only [Set.mem_univ, iff_true]
    obtain ⟨px, hpx⟩ := hsurj x
    obtain ⟨⟨vx, yx⟩, hvyx⟩ := (sigmaMk (fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).toScheme)).surjective px
    have h1 : (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 vx).base yx = x := by
      rw [← sigma_ι_clusterNorm, Scheme.Hom.comp_apply, ← sigmaMk_mk, hvyx, hpx]
    exact h1 ▸ hPall vx yx
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hUne)

/-- Complete `SpecialFibreNormData` for the cluster-tree semistable model. -/
def clusterSpecialFibreNorm {H : SmoothCurve K} {π_H : CurveCover K H (projectiveLine K)}
    (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (hchart : IsHyperellipticChartA1 π_H c f) :
    SpecialFibreNormData
      (clusterIntegralModel (p := p) ϖ hϖ π_H c f hp hchart hf_splits S heven_d)
      (clusterDualGraph ϖ hϖ f hp hc heven heven_d S) where
  specialFiberNodal := clusterSpecialFiberNodal (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  reduced_X₀ := specialFibre_isReduced (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  connected_X₀ := clusterSpecialFibre_connected (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  nonempty_X₀ := clusterSpecialFibre_nonempty (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  nodeIso := clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  ν_v := clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  ν_v_over := clusterNormComp_over (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  ν_finite := clusterNorm_finite (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  ν_surj := clusterNorm_surj (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  ν_smooth_iso := clusterNorm_smooth_iso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  p_src := clusterNormPSrc ϖ hϖ f hp hR2
  p_dst := clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2
  p_src_ne_p_dst := clusterNormPSrc_ne_PDst (p := p) ϖ hϖ c f hp hc S heven_d hR2
  ν_node_fiber := clusterNorm_node_fiber (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2

end SpecialFibreNormProps

end SimplyBranched.Conductors.DDMM
