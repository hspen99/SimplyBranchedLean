/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.EtaleCohomologyDefs
public import SimplyBranched.Conductors.DDMM.SemistableSpecialFibre

/-!
# Cluster-Tree Semistable Model of Hyperelliptic Curves

Assembles the complete cluster-tree semistable model theorem and dual-graph trace bridge:
1. `ClusterTreeModelData`: packages the combinatorial and geometric dictionary between a
   `SemistableModel p L H` and the cluster dual graph `(ClusterVertex L f, ClusterEdge L f)`,
   including the smooth hyperelliptic component models `y² = f_v(x)` for non-über-even clusters,
   `ℙ¹` identifications for über-even clusters, wild-inertia equivariance, `p`-power order
   (`isoPow`), and fixed-root counts.
2. `clusterTreeModelData`: instantiates `ClusterTreeModelData` for `clusterSemistableModel`.
3. `exists_semistable_model_cluster_tree`: existence theorem constructing a finite Galois
   extension `L / K` splitting `f`, a normal semistable model `M : SemistableModel p L H`, and
   `ClusterTreeModelData p L H c f M`.
4. `cluster_tree_model_rank_identity`, `cluster_tree_model_trace_identity`, and
   `cluster_tree_model_rank_and_trace`: bridge theorems transporting
   `ClusterCombinatorics.cluster_tree_rank_identity` and `cluster_tree_trace_identity` onto any
   `SemistableModel p L H` carrying `ClusterTreeModelData`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u

/-! ## Section 1: `ClusterTreeModelData` Structure -/

/-- Combinatorial and geometric dictionary connecting a `SemistableModel p L H` to the cluster dual
graph of `f : K[X]` over `L`. -/
structure ClusterTreeModelData (p : ℕ) [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (H : SmoothCurve K) (c : K) (f : Polynomial K) (M : SemistableModel p L H) where
  vertexEquiv : M.graph.V ≃ ClusterVertex L f
  edgeEquiv : M.graph.E ≃ ClusterEdge L f
  vertex_wild_smul : ∀ (σ : wildInertiaSubgroup p K L) (v : M.graph.V),
    vertexEquiv (M.graph.actionV.smul (wildToInertia σ) v) =
      clusterVertexAction σ (vertexEquiv v)
  edge_wild_smul : ∀ (σ : wildInertiaSubgroup p K L) (e : M.graph.E),
    edgeEquiv (M.graph.actionE.smul (wildToInertia σ) e) =
      clusterEdgeAction σ (edgeEquiv e)
  uberEven_P1 : ∀ (v : M.graph.V) (s : UberEvenCluster L f) (b : Bool),
    vertexEquiv v = Sum.inr (s, b) →
    Nonempty ((M.graph.C v).toScheme ≅ (projectiveLine (residueAlgCl L)).toScheme)
  π_v : ∀ s : NonUberEvenCluster L f,
    CurveCover (residueAlgCl L)
      (M.graph.C (vertexEquiv.symm (Sum.inl s)))
      (projectiveLine (residueAlgCl L))
  c_v : NonUberEvenCluster L f → residueAlgCl L
  f_v : NonUberEvenCluster L f → Polynomial (residueAlgCl L)
  model_v : ∀ s : NonUberEvenCluster L f, IsHyperellipticAffineModel (π_v s) (c_v s) (f_v s)
  deg_v : ∀ s : NonUberEvenCluster L f,
    (f_v s).natDegree = oddFixedChildCount L f 1 s.1
  mod2_v : ∀ s : NonUberEvenCluster L f, (f_v s).natDegree % 2 = s.1.card % 2
  ψ_v : ∀ (σ : wildInertiaSubgroup p K L) (s : NonUberEvenCluster L f),
    M.graph.actionV.smul (wildToInertia σ) (vertexEquiv.symm (Sum.inl s)) =
      vertexEquiv.symm (Sum.inl s) →
    ((projectiveLine (residueAlgCl L)).toScheme ≅ (projectiveLine (residueAlgCl L)).toScheme)
  ψ_A1 : ∀ (σ : wildInertiaSubgroup p K L) (s : NonUberEvenCluster L f),
    M.graph.actionV.smul (wildToInertia σ) (vertexEquiv.symm (Sum.inl s)) =
      vertexEquiv.symm (Sum.inl s) →
    Polynomial (residueAlgCl L) ≃ₐ[residueAlgCl L] Polynomial (residueAlgCl L)
  ψ_over : ∀ (σ : wildInertiaSubgroup p K L) (s : NonUberEvenCluster L f)
    (hv : M.graph.actionV.smul (wildToInertia σ) (vertexEquiv.symm (Sum.inl s)) =
      vertexEquiv.symm (Sum.inl s)),
    (ψ_v σ s hv).hom ≫ (projectiveLine (residueAlgCl L)).str =
      (projectiveLine (residueAlgCl L)).str
  φ_covers_ψ : ∀ (σ : wildInertiaSubgroup p K L) (s : NonUberEvenCluster L f)
    (hv : M.graph.actionV.smul (wildToInertia σ) (vertexEquiv.symm (Sum.inl s)) =
      vertexEquiv.symm (Sum.inl s)),
    (M.graph.compAut (wildToInertia σ) (vertexEquiv.symm (Sum.inl s)) hv).hom ≫
      (π_v s).toHom = (π_v s).toHom ≫ (ψ_v σ s hv).hom
  ψ_restrict_A1 : ∀ (σ : wildInertiaSubgroup p K L) (s : NonUberEvenCluster L f)
    (hv : M.graph.actionV.smul (wildToInertia σ) (vertexEquiv.symm (Sum.inl s)) =
      vertexEquiv.symm (Sum.inl s)),
    (A1Open (Spec (.of (residueAlgCl L)))).ι ≫ (ψ_v σ s hv).hom =
      (A1SpecIso (residueAlgCl L)).hom ≫
        Spec.map (CommRingCat.ofHom (ψ_A1 σ s hv).toRingHom) ≫
        (A1SpecIso (residueAlgCl L)).inv ≫ (A1Open (Spec (.of (residueAlgCl L)))).ι
  φ_p_power_order : ∀ (σ : wildInertiaSubgroup p K L) (s : NonUberEvenCluster L f)
    (hv : M.graph.actionV.smul (wildToInertia σ) (vertexEquiv.symm (Sum.inl s)) =
      vertexEquiv.symm (Sum.inl s)),
    ∃ m : ℕ,
      (isoPow (M.graph.compAut (wildToInertia σ) (vertexEquiv.symm (Sum.inl s)) hv) (p ^ m)).hom =
        𝟙 (M.graph.C (vertexEquiv.symm (Sum.inl s))).toScheme
  fixed_roots_count : ∀ (σ : wildInertiaSubgroup p K L) (s : NonUberEvenCluster L f)
    (hv : M.graph.actionV.smul (wildToInertia σ) (vertexEquiv.symm (Sum.inl s)) =
      vertexEquiv.symm (Sum.inl s)),
    Nat.card { α : residueAlgCl L //
      α ∈ (f_v s).aroots (residueAlgCl L) ∧
      Polynomial.eval α ((ψ_A1 σ s hv) Polynomial.X) = α } =
      oddFixedChildCount L f σ.1 s.1

/-! ## Section 2: Instantiation of `ClusterTreeModelData` and `s5` Existence Theorem -/

section ClusterTreeAssembly

lemma isoPow_hom_eq_end_pow {C : Type*} [Category C] {X : C} (φ : X ≅ X) (n : ℕ) :
    (isoPow φ n).hom = ((CategoryTheory.End.of φ.hom) ^ n).asHom := by
  induction n with
  | zero => simp [isoPow]
  | succ m ih =>
    rw [isoPow, Iso.trans_hom, ih, pow_succ, CategoryTheory.End.mul_asHom]

lemma eqToHom_comp_smoothHyperellipticCover_eq {k : Type u} [Field k] (h2 : (2 : k) ≠ 0)
    {g₁ g₂ : k[X]} (hg₁_mon : g₁.Monic) (hg₁_sep : g₁.Separable) (hg₁_deg : 1 ≤ g₁.natDegree)
    (hg₂_mon : g₂.Monic) (hg₂_sep : g₂.Separable) (hg₂_deg : 1 ≤ g₂.natDegree)
    (hg : g₁ = g₂) :
    eqToHom (show (smoothHyperellipticCurve h2 g₁ hg₁_mon hg₁_sep hg₁_deg).toScheme =
        (smoothHyperellipticCurve h2 g₂ hg₂_mon hg₂_sep hg₂_deg).toScheme by subst hg; rfl) ≫
      (smoothHyperellipticCover h2 g₂ hg₂_mon hg₂_sep hg₂_deg).toHom =
    (smoothHyperellipticCover h2 g₁ hg₁_mon hg₁_sep hg₁_deg).toHom := by
  subst hg
  exact Category.id_comp _

/-- Complete `ClusterTreeModelData` attached to `clusterSemistableModel`. -/
def clusterTreeModelData {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])
    {H : SmoothCurve K} {π_H : CurveCover K H (projectiveLine K)}
    (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (hchart : IsHyperellipticChartA1 π_H c f) :
    ClusterTreeModelData p L H c f
      (clusterSemistableModel (p := p) ϖ hϖ c f hp hc heven heven_d S
        hf_mon hf_sep hf_even hf_splits hR2 hchart) where
  vertexEquiv := Equiv.refl (ClusterVertex L f)
  edgeEquiv := Equiv.refl (ClusterEdge L f)
  vertex_wild_smul := fun σ v =>
    clusterInertiaActionV_wild ϖ hϖ f hp hc heven S σ v
  edge_wild_smul := fun σ e =>
    clusterInertiaActionE_wild ϖ hϖ f hp hc heven S σ e
  uberEven_P1 := fun v s b hv => by
    have hv' : v = Sum.inr (s, b) := hv
    subst hv'
    exact ⟨Iso.refl _⟩
  π_v := fun s =>
    smoothHyperellipticCover (resBar_two_ne_zero (L := L) hp)
      (compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
      (compPoly_monic ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
      (compPoly_separable ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
      (compPoly_natDegree_pos ϖ hϖ f s)
  c_v := fun _ => (1 : residueAlgCl L)
  f_v := fun s => compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩
  model_v := fun s =>
    isHyperellipticAffineModel_smoothHyperellipticCurve (resBar_two_ne_zero (L := L) hp)
      (compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
      (compPoly_monic ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
      (compPoly_separable ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
      (compPoly_natDegree_pos ϖ hϖ f s)
  deg_v := fun s => compPoly_natDegree ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩
  mod2_v := fun s => compPoly_natDegree_mod_two ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩
  ψ_v := fun σ s _ =>
    p1AffineIso (residueAlgCl L) 1
      (inertiaShiftGamma ϖ hϖ f (wildToInertia σ) ⟨s.1, s.2.1, s.2.2.1⟩)
  ψ_A1 := fun σ s _ =>
    polyTranslationEquiv (inertiaShiftGamma ϖ hϖ f (wildToInertia σ) ⟨s.1, s.2.1, s.2.2.1⟩)
  ψ_over := fun σ s _ =>
    p1AffineIso_over (residueAlgCl L) 1
      (inertiaShiftGamma ϖ hϖ f (wildToInertia σ) ⟨s.1, s.2.1, s.2.2.1⟩)
  φ_covers_ψ := fun σ s hv => by
    classical
    let sp : ProperCluster L f := ⟨s.1, s.2.1, s.2.2.1⟩
    let s' : NonUberEvenCluster L f :=
      ⟨s.1.image (wildToInertia σ).1,
        (isCluster_image_galois_iff L f (wildToInertia σ).1).mpr s.2.1,
        by rw [Finset.card_image_of_injective _ (wildToInertia σ).1.injective]; exact s.2.2.1,
        fun h => s.2.2.2 ((isUberEven_image_galois_iff L f (wildToInertia σ).1).mp h)⟩
    have hs : s.1.image (wildToInertia σ).1 = s.1 :=
      congrArg (fun v : ClusterVertex L f => match v with | Sum.inl u => u.1 | Sum.inr (u, _) => u.1) hv
    have hsp : properClusterAction (wildToInertia σ).1 sp = sp := Subtype.ext hs
    have hg : compPoly ϖ hϖ f (properClusterAction (wildToInertia σ).1 sp) = compPoly ϖ hϖ f sp :=
      congrArg (compPoly ϖ hϖ f) hsp
    have hv' : (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul (wildToInertia σ) (Sum.inl s) = Sum.inl s := hv
    have heq_cov :
        eqToHom (show (clusterCompCurve ϖ hϖ f hp
            ((clusterInertiaActionV ϖ hϖ f hp hc heven S).smul (wildToInertia σ) (Sum.inl s))).toScheme =
          (clusterCompCurve ϖ hϖ f hp (Sum.inl s)).toScheme by rw [hv']) ≫
          (smoothHyperellipticCover (resBar_two_ne_zero (L := L) hp) (compPoly ϖ hϖ f sp)
            (compPoly_monic ϖ hϖ f sp) (compPoly_separable ϖ hϖ f sp)
            (compPoly_natDegree_pos ϖ hϖ f s)).toHom =
        (smoothHyperellipticCover (resBar_two_ne_zero (L := L) hp)
          (compPoly ϖ hϖ f (properClusterAction (wildToInertia σ).1 sp))
          (compPoly_monic ϖ hϖ f (properClusterAction (wildToInertia σ).1 sp))
          (compPoly_separable ϖ hϖ f (properClusterAction (wildToInertia σ).1 sp))
          (compPoly_natDegree_pos ϖ hϖ f s')).toHom :=
      eqToHom_comp_smoothHyperellipticCover_eq (resBar_two_ne_zero (L := L) hp)
        (compPoly_monic ϖ hϖ f (properClusterAction (wildToInertia σ).1 sp))
        (compPoly_separable ϖ hϖ f (properClusterAction (wildToInertia σ).1 sp))
        (compPoly_natDegree_pos ϖ hϖ f s')
        (compPoly_monic ϖ hϖ f sp) (compPoly_separable ϖ hϖ f sp)
        (compPoly_natDegree_pos ϖ hϖ f s) hg
    have h1 : ((clusterDualGraph ϖ hϖ f hp hc heven heven_d S).compAut
          (wildToInertia σ) (Sum.inl s) hv).hom ≫
          (smoothHyperellipticCover (resBar_two_ne_zero (L := L) hp) (compPoly ϖ hϖ f sp)
            (compPoly_monic ϖ hϖ f sp) (compPoly_separable ϖ hϖ f sp)
            (compPoly_natDegree_pos ϖ hϖ f s)).toHom =
        (clusterCompIso ϖ hϖ f hp hc heven heven_d S (wildToInertia σ) (Sum.inl s)).hom ≫
          (eqToHom (show (clusterCompCurve ϖ hϖ f hp
              ((clusterInertiaActionV ϖ hϖ f hp hc heven S).smul (wildToInertia σ) (Sum.inl s))).toScheme =
            (clusterCompCurve ϖ hϖ f hp (Sum.inl s)).toScheme by rw [hv']) ≫
            (smoothHyperellipticCover (resBar_two_ne_zero (L := L) hp) (compPoly ϖ hϖ f sp)
              (compPoly_monic ϖ hϖ f sp) (compPoly_separable ϖ hϖ f sp)
              (compPoly_natDegree_pos ϖ hϖ f s)).toHom) := by
      dsimp only [clusterDualGraph]
      simp only [Iso.trans_hom, eqToIso.hom]
      exact Category.assoc _ _ _
    have h3 : (clusterCompIso ϖ hϖ f hp hc heven heven_d S (wildToInertia σ) (Sum.inl s)).hom ≫
        (smoothHyperellipticCover (resBar_two_ne_zero (L := L) hp)
          (compPoly ϖ hϖ f (properClusterAction (wildToInertia σ).1 sp))
          (compPoly_monic ϖ hϖ f (properClusterAction (wildToInertia σ).1 sp))
          (compPoly_separable ϖ hϖ f (properClusterAction (wildToInertia σ).1 sp))
          (compPoly_natDegree_pos ϖ hϖ f s')).toHom =
        (smoothHyperellipticCover (resBar_two_ne_zero (L := L) hp) (compPoly ϖ hϖ f sp)
          (compPoly_monic ϖ hϖ f sp) (compPoly_separable ϖ hϖ f sp)
          (compPoly_natDegree_pos ϖ hϖ f s)).toHom ≫
        (p1AffineIso (residueAlgCl L) (inertiaScaleA ϖ hϖ f (wildToInertia σ) sp)
          (inertiaShiftGamma ϖ hϖ f (wildToInertia σ) sp)).hom :=
      smoothHyperellipticCurveIsoOfAffine_cover (resBar_two_ne_zero (L := L) hp)
        (compPoly_monic ϖ hϖ f (properClusterAction (wildToInertia σ).1 sp))
        (compPoly_separable ϖ hϖ f (properClusterAction (wildToInertia σ).1 sp))
        (compPoly_natDegree_pos ϖ hϖ f s')
        (compPoly_monic ϖ hϖ f sp) (compPoly_separable ϖ hϖ f sp)
        (compPoly_natDegree_pos ϖ hϖ f s)
        (inertiaScaleA ϖ hϖ f (wildToInertia σ) sp)
        (inertiaShiftGamma ϖ hϖ f (wildToInertia σ) sp)
        (inertiaScaleB ϖ hϖ f S (wildToInertia σ) sp)
        (compPoly_comp_inertia ϖ hϖ f S heven_d (wildToInertia σ) sp)
    refine h1.trans ((congrArg ((clusterCompIso ϖ hϖ f hp hc heven heven_d S (wildToInertia σ) (Sum.inl s)).hom ≫ ·) heq_cov).trans
      (h3.trans ?_))
    rw [inertiaScaleA_wild]
    rfl
  ψ_restrict_A1 := fun σ s _ => by
    rw [p1AffineIso_restrict_A1, polyAffineEquiv_one]
  φ_p_power_order := fun σ s hv =>
    ⟨1, (isoPow_hom_eq_end_pow _ (p ^ 1)).trans
      (clusterCompAut_wild_p_pow_eq_one ϖ hϖ f hp hc heven heven_d S σ s hv)⟩
  fixed_roots_count := fun σ s hv => by
    classical
    have hs : s.1.image σ.1 = s.1 :=
      congrArg (fun v : ClusterVertex L f => match v with | Sum.inl u => u.1 | Sum.inr (u, _) => u.1) hv
    exact compPoly_fixed_roots_count ϖ hϖ f σ ⟨s.1, s.2.1, s.2.2.1⟩ hs

/-- **Cluster-tree semistable model existence**:
every smooth hyperelliptic curve `H → ℙ¹_K` over a finite extension `K / ℚ_[p]` (`p > 2`) with
affine model `y² = c · f(x)` (`f` monic separable of even degree `≥ 2`) acquires a normal
semistable model over a finite Galois extension `L / K` splitting `f`, whose dual graph,
components, and wild inertia action match the cluster tree of `f`. -/
theorem exists_semistable_model_cluster_tree (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (c : K) (f : Polynomial K) (hchart : IsHyperellipticChartA1 π_H c f) :
    ∃ (L : IntermediateField K (NormedAlgCl K)) (_ : FiniteDimensional K L) (_ : IsGalois K L),
      (f.map (algebraMap K L)).Splits ∧
      ∃ M : SemistableModel p L H, Nonempty (ClusterTreeModelData p L H c f M) := by
  have ⟨⟨hc, hf_mon, hf_sep, _, _⟩, hf_even, hf_deg2⟩ := hchart
  obtain ⟨L, hfinL, hgalL, hf_splits, hc_sq, _, hroots⟩ :=
    exists_even_depth_all_squares_galois_ext p hp c f hf_mon hf_sep hf_deg2
  let _ : FiniteDimensional K L := hfinL
  let _ : IsGalois K L := hgalL
  let _ : NormedAlgebra ℚ_[p] L := NormedAlgebra.restrictScalars ℚ_[p] K L
  have _ : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _ : FiniteDimensional ℚ_[p] L := Module.Finite.trans K L
  have hlocL := localFieldData_of_padicExt p L
  let _ : IsDiscreteValuationRing (normRingOfIntegers L) := hlocL.1
  let _ : CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p := hlocL.2.2.2.2
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (normRingOfIntegers L)
  have heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n) :=
    fun r₁ hr₁ r₂ hr₂ hne => (hroots ϖ hϖ r₁ hr₁ r₂ hr₂ hne).2
  have heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u) :=
    fun u => clusterDepth_even ϖ hϖ f heven u
  have hR2 : 2 ≤ (polyRootSetIn L f).card := by
    rw [polyRootSetIn_card L hf_sep hf_splits]
    exact hf_deg2
  obtain ⟨S⟩ := exists_clusterScaling (p := p) (L := L) hp ϖ hϖ c hc f hc_sq (hroots ϖ hϖ)
  exact ⟨L, hfinL, hgalL, hf_splits,
    clusterSemistableModel (p := p) ϖ hϖ c f hp hc heven heven_d S
      hf_mon hf_sep hf_even hf_splits hR2 hchart,
    ⟨clusterTreeModelData (p := p) ϖ hϖ c f hp hc heven heven_d S
      hf_mon hf_sep hf_even hf_splits hR2 hchart⟩⟩

end ClusterTreeAssembly

/-! ## Section 3: Bridge Theorems (Transporting Cluster Rank & Trace Identities to `M`) -/

section ClusterTreeTraceBridge

/-- **Cluster-tree model rank identity**: transports
`ClusterCombinatorics.cluster_tree_rank_identity` onto any `SemistableModel p L H` carrying
`ClusterTreeModelData p L H c f M`. -/
theorem cluster_tree_model_rank_identity (p : ℕ) [Fact p.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    (H : SmoothCurve K) (c : K) (f : Polynomial K)
    (hf_sep : Polynomial.Separable f) (hf_splits : (f.map (algebraMap K L)).Splits)
    (heven : Even f.natDegree) (hdeg4 : 4 ≤ f.natDegree)
    (M : SemistableModel p L H) (D : ClusterTreeModelData p L H c f M) :
    2 * ((Fintype.card M.graph.E : ℤ) - (Fintype.card M.graph.V : ℤ) + 1) +
      ∑ s : NonUberEvenCluster L f,
        (((D.f_v s).natDegree + (D.f_v s).natDegree % 2 - 2 : ℕ) : ℤ) =
      ((f.natDegree - 2 : ℕ) : ℤ) := by
  have hrank := cluster_tree_rank_identity p L f hf_sep hf_splits heven hdeg4
  have hE : Fintype.card M.graph.E = Nat.card (ClusterEdge L f) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr D.edgeEquiv]
  have hV : Fintype.card M.graph.V = Nat.card (ClusterVertex L f) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr D.vertexEquiv]
  have hsum :
      ∑ s : NonUberEvenCluster L f,
        (((D.f_v s).natDegree + (D.f_v s).natDegree % 2 - 2 : ℕ) : ℤ) =
      ∑ s : NonUberEvenCluster L f,
        (((oddFixedChildCount L f 1 s.1 + oddFixedChildCount L f 1 s.1 % 2 - 2 : ℕ) : ℤ)) :=
    Finset.sum_congr rfl fun s _ => by rw [D.deg_v s]
  rw [hE, hV, hsum]
  exact hrank

/-- **Cluster-tree model trace identity**: transports
`ClusterCombinatorics.cluster_tree_trace_identity` onto any `SemistableModel p L H` carrying
`ClusterTreeModelData p L H c f M`. -/
theorem cluster_tree_model_trace_identity (p : ℕ) [Fact p.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    (H : SmoothCurve K) (c : K) (f : Polynomial K)
    (hf_sep : Polynomial.Separable f) (hf_splits : (f.map (algebraMap K L)).Splits)
    (heven : Even f.natDegree) (hdeg4 : 4 ≤ f.natDegree)
    (M : SemistableModel p L H) (D : ClusterTreeModelData p L H c f M)
    (σ : wildInertiaSubgroup p K L) :
    let σ_I : inertiaSubgroup p K L := wildToInertia σ
    2 * ((Nat.card { e : M.graph.E // M.graph.actionE.smul σ_I e = e } : ℤ) -
      (Nat.card { v : M.graph.V // M.graph.actionV.smul σ_I v = v } : ℤ) + 1) +
    ∑ s : { s : NonUberEvenCluster L f //
        M.graph.actionV.smul σ_I (D.vertexEquiv.symm (Sum.inl s)) =
          D.vertexEquiv.symm (Sum.inl s) },
      (((Nat.card { α : residueAlgCl L //
        α ∈ (D.f_v s.1).aroots (residueAlgCl L) ∧
        Polynomial.eval α ((D.ψ_A1 σ s.1 s.2) Polynomial.X) = α } : ℤ) +
        ((D.f_v s.1).natDegree % 2 : ℤ) - 2)) =
    (Nat.card { r : polyRootSetIn L f // σ.1 r.1 = r.1 } : ℤ) - 2 := by
  intro σ_I
  classical
  have htr := cluster_tree_trace_identity p L f hf_sep hf_splits heven hdeg4 σ
  have hE : Nat.card { e : M.graph.E // M.graph.actionE.smul σ_I e = e } =
      Nat.card { e : ClusterEdge L f // clusterEdgeAction σ e = e } := by
    refine Nat.card_congr
      { toFun := fun e => ⟨D.edgeEquiv e.1, by rw [← D.edge_wild_smul σ e.1, e.2]⟩
        invFun := fun e => ⟨D.edgeEquiv.symm e.1, D.edgeEquiv.injective (by
          rw [D.edge_wild_smul σ, D.edgeEquiv.apply_symm_apply, e.2])⟩
        left_inv := fun e => Subtype.ext (D.edgeEquiv.symm_apply_apply e.1)
        right_inv := fun e => Subtype.ext (D.edgeEquiv.apply_symm_apply e.1) }
  have hV : Nat.card { v : M.graph.V // M.graph.actionV.smul σ_I v = v } =
      Nat.card { v : ClusterVertex L f // clusterVertexAction σ v = v } := by
    refine Nat.card_congr
      { toFun := fun v => ⟨D.vertexEquiv v.1, by rw [← D.vertex_wild_smul σ v.1, v.2]⟩
        invFun := fun v => ⟨D.vertexEquiv.symm v.1, D.vertexEquiv.injective (by
          rw [D.vertex_wild_smul σ, D.vertexEquiv.apply_symm_apply, v.2])⟩
        left_inv := fun v => Subtype.ext (D.vertexEquiv.symm_apply_apply v.1)
        right_inv := fun v => Subtype.ext (D.vertexEquiv.apply_symm_apply v.1) }
  have hfix_iff : ∀ s : NonUberEvenCluster L f,
      M.graph.actionV.smul σ_I (D.vertexEquiv.symm (Sum.inl s)) =
        D.vertexEquiv.symm (Sum.inl s) ↔ s.1.image σ.1 = s.1 := fun s => by
    constructor
    · intro hv
      have h1 : clusterVertexAction σ (Sum.inl s) = Sum.inl s := by
        calc clusterVertexAction σ (Sum.inl s)
            = clusterVertexAction σ (D.vertexEquiv (D.vertexEquiv.symm (Sum.inl s))) := by
                rw [D.vertexEquiv.apply_symm_apply]
          _ = D.vertexEquiv (M.graph.actionV.smul σ_I (D.vertexEquiv.symm (Sum.inl s))) :=
                (D.vertex_wild_smul σ _).symm
          _ = Sum.inl s := by rw [hv, D.vertexEquiv.apply_symm_apply]
      exact congrArg
        (fun v : ClusterVertex L f => match v with | Sum.inl u => u.1 | Sum.inr (u, _) => u.1) h1
    · intro hs
      apply D.vertexEquiv.injective
      rw [D.vertex_wild_smul σ, D.vertexEquiv.apply_symm_apply]
      exact congrArg Sum.inl (Subtype.ext hs)
  rw [hE, hV, ← htr]
  congr 1
  let eS : { s : NonUberEvenCluster L f //
        M.graph.actionV.smul σ_I (D.vertexEquiv.symm (Sum.inl s)) =
          D.vertexEquiv.symm (Sum.inl s) } ≃
      { s : NonUberEvenCluster L f // s.1.image σ.1 = s.1 } :=
    Equiv.subtypeEquivRight hfix_iff
  refine Fintype.sum_equiv eS _ _ fun s => ?_
  rw [D.fixed_roots_count σ s.1 s.2]
  have hmod2 : ((D.f_v s.1).natDegree : ℤ) % 2 = (if Odd s.1.1.card then (1 : ℤ) else 0) := by
    have hm := D.mod2_v s.1
    by_cases ho : Odd s.1.1.card
    · rw [ite_eq_left ho]; rw [Nat.odd_iff.mp ho] at hm; omega
    · rw [ite_eq_right ho]; rw [Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)] at hm; omega
  change ((oddFixedChildCount L f σ.1 s.1.1 : ℤ) + ((D.f_v s.1).natDegree : ℤ) % 2 - 2) =
    (((oddFixedChildCount L f σ.1 s.1.1 : ℤ) + if Odd s.1.1.card then 1 else 0) - 2)
  rw [hmod2]

/-- Combined cluster-tree rank and wild-inertia trace identities for a semistable model `M`
equipped with `ClusterTreeModelData`. -/
theorem cluster_tree_model_rank_and_trace (p : ℕ) [Fact p.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    (H : SmoothCurve K) (c : K) (f : Polynomial K)
    (hf_sep : Polynomial.Separable f) (hf_splits : (f.map (algebraMap K L)).Splits)
    (heven : Even f.natDegree) (hdeg4 : 4 ≤ f.natDegree)
    (M : SemistableModel p L H) (D : ClusterTreeModelData p L H c f M) :
    (2 * ((Fintype.card M.graph.E : ℤ) - (Fintype.card M.graph.V : ℤ) + 1) +
      ∑ s : NonUberEvenCluster L f,
        (((D.f_v s).natDegree + (D.f_v s).natDegree % 2 - 2 : ℕ) : ℤ) =
      ((f.natDegree - 2 : ℕ) : ℤ)) ∧
    (∀ (σ : wildInertiaSubgroup p K L),
      let σ_I : inertiaSubgroup p K L := wildToInertia σ
      2 * ((Nat.card { e : M.graph.E // M.graph.actionE.smul σ_I e = e } : ℤ) -
        (Nat.card { v : M.graph.V // M.graph.actionV.smul σ_I v = v } : ℤ) + 1) +
      ∑ s : { s : NonUberEvenCluster L f //
          M.graph.actionV.smul σ_I (D.vertexEquiv.symm (Sum.inl s)) =
            D.vertexEquiv.symm (Sum.inl s) },
        (((Nat.card { α : residueAlgCl L //
          α ∈ (D.f_v s.1).aroots (residueAlgCl L) ∧
          Polynomial.eval α ((D.ψ_A1 σ s.1 s.2) Polynomial.X) = α } : ℤ) +
          ((D.f_v s.1).natDegree % 2 : ℤ) - 2)) =
      (Nat.card { r : polyRootSetIn L f // σ.1 r.1 = r.1 } : ℤ) - 2) :=
  ⟨cluster_tree_model_rank_identity p L H c f hf_sep hf_splits heven hdeg4 M D,
   fun σ => cluster_tree_model_trace_identity p L H c f hf_sep hf_splits heven hdeg4 M D σ⟩

end ClusterTreeTraceBridge

end SimplyBranched.Conductors.DDMM
