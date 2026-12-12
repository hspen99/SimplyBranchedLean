/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SemistableModelDef
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Trace

/-!
# Dual Graph Cohomology and Trace Formula for Semistable Models

For a finite connected multigraph `(V, E, src, dst)` and a commutative ring `Λ`
(in particular `Λ = ZMod (ℓ ^ n)`), this file proves:

1. **Connectedness of the dual graph** (`dualGraph_isConnected`): from
   `M.norm.connected_X₀`, `M.norm.nonempty_X₀`, `M.norm.ν_surj`, `M.norm.ν_finite`,
   `M.norm.ν_smooth_iso`, `M.norm.ν_node_fiber`, and connectedness of each `M.graph.C v`,
   the dual graph `(M.graph.V, M.graph.E, M.graph.src, M.graph.dst)` is nonempty and connected.
2. **Cellular coboundary & `H¹(Γ, Λ)`** (`graphCoboundary`, `graphH1Of`, `graphH1`):
   - `ker_graphCoboundary_eq_const`: `ker d_Γ` consists of constant functions `≃ₗ[Λ] Λ`.
   - Spanning-tree splitting (`exists_spanningTree_splitting`): produces `T : Finset E` of size
     `|V| - 1` such that `d_Γ` maps `{f : V → Λ // f v₀ = 0}` isomorphically onto `T → Λ`,
     giving `graphH1Of src dst Λ ≃ₗ[Λ] ({e : E // e ∉ T} → Λ)`.
   - `graphH1 M Λ` is finite and free over `Λ` of rank `|E| - |V| + 1`.
3. **Inertia action & Graph Trace Formula** (`graphH1Aut`, `trace_graphH1Aut`,
   `trace_graphH1Aut_wild`):
   - Contravariant pullback action `graphH1Aut M Λ σ` induced by
     `f ↦ fun e => f (M.graph.actionE.smul σ e)`.
   - Exact trace formula over any commutative ring `Λ`:
     `LinearMap.trace Λ (graphH1 M Λ) (graphH1Aut M Λ σ) = ((Nat.card {e // σ • e = e} : ℤ) - (Nat.card {v // σ • v = v} : ℤ) + 1 : Λ)`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u v

/-! ## Section 1: Abstract Finite Connected Multigraphs and Spanning-Tree Splitting -/

section AbstractGraph

/-- Undirected adjacency relation on the vertices of a finite multigraph `(V, E, src, dst)`. -/
def DualGraphAdj {V E : Type u} (src dst : E → V) (u w : V) : Prop :=
  ∃ e : E, (src e = u ∧ dst e = w) ∨ (src e = w ∧ dst e = u)

/-- A multigraph `(V, E, src, dst)` is connected if `V` is nonempty and any two vertices are
joined by a finite sequence of undirected edges. -/
def IsConnectedGraph {V E : Type u} (src dst : E → V) : Prop :=
  Nonempty V ∧ ∀ u w : V, Relation.ReflTransGen (DualGraphAdj src dst) u w

/-- Cellular coboundary `d_Γ : (V → Λ) →ₗ[Λ] (E → Λ)` sending `f ↦ (e ↦ f (dst e) - f (src e))`. -/
def graphCoboundary {V E : Type u} (src dst : E → V) (Λ : Type v) [CommRing Λ] :
    (V → Λ) →ₗ[Λ] (E → Λ) where
  toFun f e := f (dst e) - f (src e)
  map_add' f g := by ext e; simp [add_sub_add_comm]
  map_smul' c f := by ext e; simp [mul_sub]

@[simp]
lemma graphCoboundary_apply {V E : Type u} (src dst : E → V) (Λ : Type v) [CommRing Λ]
    (f : V → Λ) (e : E) :
    graphCoboundary src dst Λ f e = f (dst e) - f (src e) :=
  rfl

/-- First cellular cohomology `H¹(Γ, Λ) := (E → Λ) ⧸ range d_Γ` of a multigraph. -/
abbrev graphH1Of {V E : Type u} (src dst : E → V) (Λ : Type v) [CommRing Λ] : Type (max u v) :=
  (E → Λ) ⧸ LinearMap.range (graphCoboundary src dst Λ)

/-- On a connected multigraph, `ker d_Γ` consists exactly of the constant functions `V → Λ`. -/
theorem ker_graphCoboundary_eq_const {V E : Type u} (src dst : E → V) (Λ : Type v) [CommRing Λ]
    (hconn : IsConnectedGraph src dst) (f : V → Λ) :
    f ∈ LinearMap.ker (graphCoboundary src dst Λ) ↔ ∃ c : Λ, f = Function.const V c := by
  constructor
  · intro hf
    obtain ⟨v₀⟩ := hconn.1
    refine ⟨f v₀, funext fun w => ?_⟩
    have hpath := hconn.2 v₀ w
    induction hpath with
    | refl => rfl
    | @tail a b _ hadj ih =>
      obtain ⟨e, ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩⟩ := hadj
      · have he : f (dst e) - f (src e) = 0 := congrFun hf e
        rw [hsrc, hdst, sub_eq_zero] at he
        exact he.trans ih
      · have he : f (dst e) - f (src e) = 0 := congrFun hf e
        rw [hsrc, hdst, sub_eq_zero] at he
        exact he.symm.trans ih
  · rintro ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    ext e
    simp [graphCoboundary]

/-- Constant-function linear inclusion `Λ →ₗ[Λ] (V → Λ)`. -/
def graphConstMap (V : Type u) (Λ : Type v) [CommRing Λ] : Λ →ₗ[Λ] (V → Λ) where
  toFun c _ := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma graphConstMap_injective {V : Type u} [Nonempty V] (Λ : Type v) [CommRing Λ] :
    Function.Injective (graphConstMap V Λ) := by
  intro a b hab
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact congrFun hab v₀

lemma range_graphConstMap_eq_ker {V E : Type u} (src dst : E → V) (Λ : Type v) [CommRing Λ]
    (hconn : IsConnectedGraph src dst) :
    LinearMap.range (graphConstMap V Λ) = LinearMap.ker (graphCoboundary src dst Λ) := by
  ext f
  rw [LinearMap.mem_range, ker_graphCoboundary_eq_const src dst Λ hconn]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩

/-- Inductive invariant for growing a rooted spanning tree `(S, T)` inside a finite connected
multigraph `(V, E, src, dst)`: `v₀ ∈ S`, `|T| + 1 = |S|`, all edges in `T` have endpoints in `S`,
and the coboundary on `T` is a bijection from `{g : S → Λ // g v₀ = 0}` onto `T → Λ`. -/
private structure RootedSpanningStep {V E : Type u} (src dst : E → V)
    (Λ : Type v) [CommRing Λ] (v₀ : V) (S : Finset V) (T : Finset E) : Prop where
  mem_v₀ : v₀ ∈ S
  card_eq : T.card + 1 = S.card
  endpoints_mem : ∀ e ∈ T, src e ∈ S ∧ dst e ∈ S
  bijective_eval :
    Function.Bijective
      (fun (f : {g : S → Λ // g ⟨v₀, mem_v₀⟩ = 0}) (e : T) =>
        f.1 ⟨dst e.1, (endpoints_mem e.1 e.2).2⟩ - f.1 ⟨src e.1, (endpoints_mem e.1 e.2).1⟩)

private lemma exists_crossing_edge {V E : Type u} [DecidableEq V] (src dst : E → V)
    (S : Finset V) {a b : V} (ha : a ∈ S) (hb : b ∉ S)
    (hpath : Relation.ReflTransGen (DualGraphAdj src dst) a b) :
    ∃ u ∈ S, ∃ w ∉ S, ∃ e : E, (src e = u ∧ dst e = w) ∨ (src e = w ∧ dst e = u) := by
  induction hpath with
  | refl => exact absurd ha hb
  | @tail c d _ hadj ih =>
    by_cases hc : c ∈ S
    · obtain ⟨e, he⟩ := hadj
      exact ⟨c, hc, d, hb, e, he⟩
    · exact ih hc

private lemma rootedSpanningStep_base {V E : Type u} [DecidableEq V] (src dst : E → V)
    (Λ : Type v) [CommRing Λ] (v₀ : V) :
    RootedSpanningStep src dst Λ v₀ {v₀} ∅ where
  mem_v₀ := Finset.mem_singleton_self v₀
  card_eq := by simp
  endpoints_mem e he := absurd he (Finset.notMem_empty e)
  bijective_eval := by
    constructor
    · intro f₁ f₂ _
      apply Subtype.ext
      funext ⟨x, hx⟩
      have hxv : x = v₀ := Finset.mem_singleton.mp hx
      subst hxv
      exact f₁.2.trans f₂.2.symm
    · intro α
      refine ⟨⟨fun _ => 0, rfl⟩, ?_⟩
      funext ⟨e, he⟩
      exact absurd he (Finset.notMem_empty e)

private lemma rootedSpanningStep_insert {V E : Type u} [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (Λ : Type v) [CommRing Λ] {v₀ : V} {S : Finset V} {T : Finset E}
    (h : RootedSpanningStep src dst Λ v₀ S T)
    {u w : V} (hu : u ∈ S) (hw : w ∉ S) {e₀ : E}
    (he₀ : (src e₀ = u ∧ dst e₀ = w) ∨ (src e₀ = w ∧ dst e₀ = u)) :
    RootedSpanningStep src dst Λ v₀ (insert w S) (insert e₀ T) := by
  have he₀_notMem : e₀ ∉ T := by
    intro hmem
    have hend := h.endpoints_mem e₀ hmem
    rcases he₀ with ⟨_, hdst⟩ | ⟨hsrc, _⟩
    · exact hw (hdst ▸ hend.2)
    · exact hw (hsrc ▸ hend.1)
  let S' : Finset V := insert w S
  have hmem_v₀' : v₀ ∈ S' := Finset.mem_insert_of_mem h.mem_v₀
  have hcard' : (insert e₀ T).card + 1 = S'.card := by
    rw [Finset.card_insert_of_notMem he₀_notMem, Finset.card_insert_of_notMem hw, h.card_eq]
  have hend' : ∀ e ∈ insert e₀ T, src e ∈ S' ∧ dst e ∈ S' := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | heT
    · rcases he₀ with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
      · exact ⟨hsrc ▸ Finset.mem_insert_of_mem hu, hdst ▸ Finset.mem_insert_self w S⟩
      · exact ⟨hsrc ▸ Finset.mem_insert_self w S, hdst ▸ Finset.mem_insert_of_mem hu⟩
    · exact ⟨Finset.mem_insert_of_mem (h.endpoints_mem e heT).1,
        Finset.mem_insert_of_mem (h.endpoints_mem e heT).2⟩
  refine ⟨hmem_v₀', hcard', hend', ?_, ?_⟩
  · intro f₁ f₂ hfeq
    let f₁S : {g : S → Λ // g ⟨v₀, h.mem_v₀⟩ = 0} :=
      ⟨fun x => f₁.1 ⟨x.1, Finset.mem_insert_of_mem x.2⟩, f₁.2⟩
    let f₂S : {g : S → Λ // g ⟨v₀, h.mem_v₀⟩ = 0} :=
      ⟨fun x => f₂.1 ⟨x.1, Finset.mem_insert_of_mem x.2⟩, f₂.2⟩
    have hS_eq : f₁S = f₂S := h.bijective_eval.1 (funext fun e =>
      congrFun hfeq ⟨e.1, Finset.mem_insert_of_mem e.2⟩)
    have hvalS : ∀ x (hx : x ∈ S),
        f₁.1 ⟨x, Finset.mem_insert_of_mem hx⟩ = f₂.1 ⟨x, Finset.mem_insert_of_mem hx⟩ :=
      fun x hx => congrFun (congrArg Subtype.val hS_eq) ⟨x, hx⟩
    have he₀_eq := congrFun hfeq ⟨e₀, Finset.mem_insert_self e₀ T⟩
    dsimp only at he₀_eq
    have hval_w : f₁.1 ⟨w, Finset.mem_insert_self w S⟩ = f₂.1 ⟨w, Finset.mem_insert_self w S⟩ := by
      rcases he₀ with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
      · have h1 : (⟨dst e₀, (hend' e₀ (Finset.mem_insert_self e₀ T)).2⟩ : S') =
            ⟨w, Finset.mem_insert_self w S⟩ := Subtype.ext hdst
        have h2 : (⟨src e₀, (hend' e₀ (Finset.mem_insert_self e₀ T)).1⟩ : S') =
            ⟨u, Finset.mem_insert_of_mem hu⟩ := Subtype.ext hsrc
        rw [h1, h2, hvalS u hu] at he₀_eq
        exact sub_left_inj.mp he₀_eq
      · have h1 : (⟨dst e₀, (hend' e₀ (Finset.mem_insert_self e₀ T)).2⟩ : S') =
            ⟨u, Finset.mem_insert_of_mem hu⟩ := Subtype.ext hdst
        have h2 : (⟨src e₀, (hend' e₀ (Finset.mem_insert_self e₀ T)).1⟩ : S') =
            ⟨w, Finset.mem_insert_self w S⟩ := Subtype.ext hsrc
        rw [h1, h2, hvalS u hu] at he₀_eq
        exact sub_right_inj.mp he₀_eq
    apply Subtype.ext
    funext ⟨x, hx⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact hval_w
    · exact hvalS x hxS
  · intro α
    let αT : T → Λ := fun e => α ⟨e.1, Finset.mem_insert_of_mem e.2⟩
    obtain ⟨g₀, hg₀⟩ := h.bijective_eval.2 αT
    let c_w : Λ :=
      if src e₀ = u ∧ dst e₀ = w then
        g₀.1 ⟨u, hu⟩ + α ⟨e₀, Finset.mem_insert_self e₀ T⟩
      else
        g₀.1 ⟨u, hu⟩ - α ⟨e₀, Finset.mem_insert_self e₀ T⟩
    let g : S' → Λ := fun x =>
      if hx : x.1 ∈ S then g₀.1 ⟨x.1, hx⟩ else c_w
    have hg_v₀ : g ⟨v₀, hmem_v₀'⟩ = 0 := by
      dsimp only [g]
      rw [dite_eq_left h.mem_v₀]
      exact g₀.2
    refine ⟨⟨g, hg_v₀⟩, funext fun ⟨e, he⟩ => ?_⟩
    rcases Finset.mem_insert.mp he with he_eq | heT
    · dsimp only [g]
      have hα_eq : α ⟨e, he⟩ = α ⟨e₀, Finset.mem_insert_self e₀ T⟩ := congrArg α (Subtype.ext he_eq)
      rw [hα_eq]
      by_cases hdir : src e₀ = u ∧ dst e₀ = w
      · have hsrc_mem : src e ∈ S := by rw [he_eq, hdir.1]; exact hu
        have hdst_notMem : dst e ∉ S := by rw [he_eq, hdir.2]; exact hw
        rw [dite_eq_right hdst_notMem, dite_eq_left hsrc_mem]
        have hgu : g₀.1 ⟨src e, hsrc_mem⟩ = g₀.1 ⟨u, hu⟩ :=
          congrArg g₀.1 (Subtype.ext ((congrArg src he_eq).trans hdir.1))
        rw [hgu]
        simp only [c_w, ite_eq_left hdir, add_sub_cancel_left]
      · have hdir2 : src e₀ = w ∧ dst e₀ = u := he₀.resolve_left hdir
        have hsrc_notMem : src e ∉ S := by rw [he_eq, hdir2.1]; exact hw
        have hdst_mem : dst e ∈ S := by rw [he_eq, hdir2.2]; exact hu
        rw [dite_eq_left hdst_mem, dite_eq_right hsrc_notMem]
        have hgu : g₀.1 ⟨dst e, hdst_mem⟩ = g₀.1 ⟨u, hu⟩ :=
          congrArg g₀.1 (Subtype.ext ((congrArg dst he_eq).trans hdir2.2))
        rw [hgu]
        simp only [c_w, ite_eq_right hdir, sub_sub_cancel]
    · dsimp only [g]
      rw [dite_eq_left (h.endpoints_mem e heT).2, dite_eq_left (h.endpoints_mem e heT).1]
      exact congrFun hg₀ ⟨e, heT⟩

private lemma exists_rootedSpanningStep_univ {V E : Type u} [Fintype V] [DecidableEq V]
    [DecidableEq E] (src dst : E → V) (Λ : Type v) [CommRing Λ]
    (hconn : IsConnectedGraph src dst) (v₀ : V) :
    ∃ T : Finset E, RootedSpanningStep src dst Λ v₀ Finset.univ T := by
  have hind : ∀ k : ℕ, ∀ (S : Finset V) (T : Finset E),
      Fintype.card V - S.card = k →
      RootedSpanningStep src dst Λ v₀ S T →
      ∃ T_all : Finset E, RootedSpanningStep src dst Λ v₀ Finset.univ T_all := by
    intro k
    induction k with
    | zero =>
      intro S T hk hstep
      have hcard : S.card = Fintype.card V :=
        le_antisymm (Finset.card_le_univ S) (Nat.le_of_sub_eq_zero hk)
      have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hcard
      subst hSuniv
      exact ⟨T, hstep⟩
    | succ k ih =>
      intro S T hk hstep
      have hlt : S.card < Fintype.card V := by omega
      have hne : S ≠ Finset.univ := by
        intro hEq; rw [hEq, Finset.card_univ] at hlt; exact lt_irrefl _ hlt
      have hex : ∃ w : V, w ∉ S := by
        by_contra hall
        push Not at hall
        exact hne (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨w₀, hw₀⟩ := hex
      obtain ⟨u, hu, w, hw, e₀, he₀⟩ :=
        exists_crossing_edge src dst S hstep.mem_v₀ hw₀ (hconn.2 v₀ w₀)
      have hstep' := rootedSpanningStep_insert src dst Λ hstep hu hw he₀
      have hk' : Fintype.card V - (insert w S).card = k := by
        rw [Finset.card_insert_of_notMem hw]; omega
      exact ih (insert w S) (insert e₀ T) hk' hstep'
  exact hind (Fintype.card V - ({v₀} : Finset V).card) {v₀} ∅ rfl
    (rootedSpanningStep_base src dst Λ v₀)

/-- Submodule of `V → Λ` vanishing at a chosen root vertex `v₀ : V`. -/
abbrev zeroAtRoot {V : Type u} (Λ : Type v) [CommRing Λ] (v₀ : V) : Submodule Λ (V → Λ) :=
  LinearMap.ker (LinearMap.proj (R := Λ) (φ := fun _ : V => Λ) v₀)

/-- Spanning-tree splitting package for a finite connected multigraph `(V, E, src, dst)` over `Λ`. -/
structure SpanningTreeSplitting {V E : Type u} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src dst : E → V) (Λ : Type v) [CommRing Λ] where
  root : V
  tree : Finset E
  tree_card : tree.card + 1 = Fintype.card V
  evalTree : zeroAtRoot Λ root ≃ₗ[Λ] (tree → Λ)
  evalTree_apply : ∀ f e, evalTree f e = f.1 (dst e.1) - f.1 (src e.1)

/-- Every finite connected multigraph admits a spanning-tree splitting over any commutative ring `Λ`. -/
theorem exists_spanningTreeSplitting {V E : Type u} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src dst : E → V) (Λ : Type v) [CommRing Λ]
    (hconn : IsConnectedGraph src dst) :
    Nonempty (SpanningTreeSplitting src dst Λ) := by
  obtain ⟨v₀⟩ := hconn.1
  obtain ⟨T, hT⟩ := exists_rootedSpanningStep_univ src dst Λ hconn v₀
  let U : Finset V := Finset.univ
  let e_dom : zeroAtRoot Λ v₀ ≃ {g : U → Λ // g ⟨v₀, hT.mem_v₀⟩ = 0} :=
    { toFun := fun f => ⟨fun x => f.1 x.1, f.2⟩
      invFun := fun g => ⟨fun x => g.1 ⟨x, Finset.mem_univ x⟩, g.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let L : zeroAtRoot Λ v₀ →ₗ[Λ] (T → Λ) :=
    { toFun := fun f e => f.1 (dst e.1) - f.1 (src e.1)
      map_add' := fun f g => by ext e; simp [add_sub_add_comm]
      map_smul' := fun c f => by ext e; simp [mul_sub] }
  have hL_bij : Function.Bijective L := by
    have hcomp : (L : zeroAtRoot Λ v₀ → (T → Λ)) =
        (fun (f : {g : U → Λ // g ⟨v₀, hT.mem_v₀⟩ = 0}) (e : T) =>
          f.1 ⟨dst e.1, (hT.endpoints_mem e.1 e.2).2⟩ -
            f.1 ⟨src e.1, (hT.endpoints_mem e.1 e.2).1⟩) ∘ e_dom := rfl
    rw [hcomp]
    exact hT.bijective_eval.comp e_dom.bijective
  refine ⟨{
    root := v₀
    tree := T
    tree_card := by simpa only [Finset.card_univ] using hT.card_eq
    evalTree := LinearEquiv.ofBijective L hL_bij
    evalTree_apply := fun _ _ => rfl }⟩

/-- From a spanning-tree splitting, `LinearMap.range d_Γ ≃ₗ[Λ] (T → Λ)`. -/
def SpanningTreeSplitting.rangeEquiv {V E : Type u} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {src dst : E → V} {Λ : Type v} [CommRing Λ]
    (S : SpanningTreeSplitting src dst Λ) :
    LinearMap.range (graphCoboundary src dst Λ) ≃ₗ[Λ] (S.tree → Λ) :=
  let toFun : LinearMap.range (graphCoboundary src dst Λ) →ₗ[Λ] (S.tree → Λ) :=
    { toFun := fun y e => y.1 e.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let invFun : (S.tree → Λ) →ₗ[Λ] LinearMap.range (graphCoboundary src dst Λ) :=
    { toFun := fun β => ⟨graphCoboundary src dst Λ (S.evalTree.symm β).1, ⟨_, rfl⟩⟩
      map_add' := fun β₁ β₂ => Subtype.ext <| by
        change graphCoboundary src dst Λ (S.evalTree.symm (β₁ + β₂)).1 =
          graphCoboundary src dst Λ (S.evalTree.symm β₁).1 +
            graphCoboundary src dst Λ (S.evalTree.symm β₂).1
        rw [map_add]
        exact map_add (graphCoboundary src dst Λ) (S.evalTree.symm β₁).1 (S.evalTree.symm β₂).1
      map_smul' := fun c β => Subtype.ext <| by
        change graphCoboundary src dst Λ (S.evalTree.symm (c • β)).1 =
          c • graphCoboundary src dst Λ (S.evalTree.symm β).1
        rw [map_smul]
        exact map_smul (graphCoboundary src dst Λ) c (S.evalTree.symm β).1 }
  LinearEquiv.ofLinearMap toFun invFun
    (LinearMap.ext fun β => funext fun e => by
      change (S.evalTree.symm β).1 (dst e.1) - (S.evalTree.symm β).1 (src e.1) = β e
      rw [← S.evalTree_apply (S.evalTree.symm β) e, S.evalTree.apply_symm_apply])
    (LinearMap.ext fun ⟨y, f, hf⟩ => Subtype.ext <| funext fun e => by
      let f₀ : zeroAtRoot Λ S.root := ⟨fun x => f x - f S.root, sub_self _⟩
      have hf₀ : graphCoboundary src dst Λ f₀.1 = y := by
        rw [← hf]; ext e'
        simp only [graphCoboundary_apply, f₀, sub_sub_sub_cancel_right]
      have htree : S.evalTree f₀ = fun e' : S.tree => y e'.1 := by
        funext e'
        rw [S.evalTree_apply, ← graphCoboundary_apply, hf₀]
      have heq : S.evalTree.symm (fun e' : S.tree => y e'.1) = f₀ := by
        rw [← htree, S.evalTree.symm_apply_apply]
      change graphCoboundary src dst Λ (S.evalTree.symm (fun e' : S.tree => y e'.1)).1 e = y e
      rw [heq, hf₀])

/-- From a spanning-tree splitting, `graphH1Of src dst Λ ≃ₗ[Λ] ({e : E // e ∉ T} → Λ)`. -/
def SpanningTreeSplitting.graphH1Equiv {V E : Type u} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {src dst : E → V} {Λ : Type v} [CommRing Λ]
    (S : SpanningTreeSplitting src dst Λ) :
    graphH1Of src dst Λ ≃ₗ[Λ] ({e : E // e ∉ S.tree} → Λ) :=
  let proj : (E → Λ) →ₗ[Λ] ({e : E // e ∉ S.tree} → Λ) :=
    { toFun := fun α e =>
        α e.1 - graphCoboundary src dst Λ (S.evalTree.symm (fun t : S.tree => α t.1)).1 e.1
      map_add' := fun α₁ α₂ => funext fun e => by
        have hadd : (S.evalTree.symm (fun t : S.tree => (α₁ + α₂) t.1)).1 =
            (S.evalTree.symm (fun t : S.tree => α₁ t.1)).1 +
              (S.evalTree.symm (fun t : S.tree => α₂ t.1)).1 := by
          change (S.evalTree.symm ((fun t : S.tree => α₁ t.1) + (fun t : S.tree => α₂ t.1))).1 = _
          rw [map_add]; rfl
        change (α₁ + α₂) e.1 -
            graphCoboundary src dst Λ (S.evalTree.symm (fun t : S.tree => (α₁ + α₂) t.1)).1 e.1 =
          (α₁ e.1 - graphCoboundary src dst Λ (S.evalTree.symm (fun t : S.tree => α₁ t.1)).1 e.1) +
            (α₂ e.1 - graphCoboundary src dst Λ (S.evalTree.symm (fun t : S.tree => α₂ t.1)).1 e.1)
        rw [hadd, map_add]; simp only [Pi.add_apply]; ring
      map_smul' := fun c α => funext fun e => by
        have hsmul : (S.evalTree.symm (fun t : S.tree => (c • α) t.1)).1 =
            c • (S.evalTree.symm (fun t : S.tree => α t.1)).1 := by
          change (S.evalTree.symm (c • (fun t : S.tree => α t.1))).1 = _
          rw [map_smul]; rfl
        change (c • α) e.1 -
            graphCoboundary src dst Λ (S.evalTree.symm (fun t : S.tree => (c • α) t.1)).1 e.1 =
          c • (α e.1 - graphCoboundary src dst Λ (S.evalTree.symm (fun t : S.tree => α t.1)).1 e.1)
        rw [hsmul, map_smul]; simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have hsurj : Function.Surjective proj := by
    intro β
    let α : E → Λ := fun e => if he : e ∈ S.tree then 0 else β ⟨e, he⟩
    refine ⟨α, funext fun ⟨e, he⟩ => ?_⟩
    have hαT : (fun t : S.tree => α t.1) = 0 := funext fun t => by
      dsimp only [α]; rw [dite_eq_left t.2]; rfl
    change α e - graphCoboundary src dst Λ (S.evalTree.symm (fun t : S.tree => α t.1)).1 e =
      β ⟨e, he⟩
    rw [hαT, map_zero]
    change α e - graphCoboundary src dst Λ 0 e = β ⟨e, he⟩
    rw [map_zero, Pi.zero_apply, sub_zero]
    dsimp only [α]
    rw [dite_eq_right he]
  have hker : LinearMap.range (graphCoboundary src dst Λ) = LinearMap.ker proj := by
    ext α
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨f, rfl⟩
      funext ⟨e, he⟩
      let f₀ : zeroAtRoot Λ S.root := ⟨fun x => f x - f S.root, sub_self _⟩
      have hf₀ : graphCoboundary src dst Λ f₀.1 = graphCoboundary src dst Λ f := by
        ext e'; simp only [graphCoboundary_apply, f₀, sub_sub_sub_cancel_right]
      have htree : S.evalTree f₀ = fun t : S.tree => graphCoboundary src dst Λ f t.1 := by
        funext t; rw [S.evalTree_apply, ← graphCoboundary_apply, hf₀]
      have heq : S.evalTree.symm (fun t : S.tree => graphCoboundary src dst Λ f t.1) = f₀ := by
        rw [← htree, S.evalTree.symm_apply_apply]
      change graphCoboundary src dst Λ f e -
        graphCoboundary src dst Λ (S.evalTree.symm _).1 e = 0
      rw [heq, hf₀, sub_self]
    · intro hproj
      refine ⟨(S.evalTree.symm (fun t : S.tree => α t.1)).1, funext fun e => ?_⟩
      by_cases he : e ∈ S.tree
      · have := congrFun (S.evalTree.apply_symm_apply (fun t : S.tree => α t.1)) ⟨e, he⟩
        rw [S.evalTree_apply] at this
        exact this
      · have h0 := congrFun hproj ⟨e, he⟩
        exact (sub_eq_zero.mp h0).symm
  (Submodule.quotEquivOfEq _ _ hker).trans (proj.quotKerEquivOfSurjective hsurj)

/-- Split-section map `graphH1Of src dst Λ →ₗ[Λ] (E → Λ)` associated to a spanning tree `T`
(extending a complement cochain by `0` on `T`). -/
def SpanningTreeSplitting.graphH1Section {V E : Type u} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {src dst : E → V} {Λ : Type v} [CommRing Λ]
    (S : SpanningTreeSplitting src dst Λ) :
    graphH1Of src dst Λ →ₗ[Λ] (E → Λ) :=
  let extZero : ({e : E // e ∉ S.tree} → Λ) →ₗ[Λ] (E → Λ) :=
    { toFun := fun β e => if he : e ∈ S.tree then 0 else β ⟨e, he⟩
      map_add' := fun β₁ β₂ => funext fun e => by
        by_cases he : e ∈ S.tree
        · simp [dite_eq_left he]
        · simp [dite_eq_right he]
      map_smul' := fun c β => funext fun e => by
        by_cases he : e ∈ S.tree
        · simp [dite_eq_left he]
        · simp [dite_eq_right he] }
  extZero.comp S.graphH1Equiv.toLinearMap

lemma SpanningTreeSplitting.mkQ_comp_graphH1Section {V E : Type u} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {src dst : E → V} {Λ : Type v} [CommRing Λ]
    (S : SpanningTreeSplitting src dst Λ) (x : graphH1Of src dst Λ) :
    (LinearMap.range (graphCoboundary src dst Λ)).mkQ (S.graphH1Section x) = x := by
  apply S.graphH1Equiv.injective
  let β := S.graphH1Equiv x
  have hsec : S.graphH1Section x = fun e => if he : e ∈ S.tree then 0 else β ⟨e, he⟩ := rfl
  have hT0 : (fun t : S.tree => S.graphH1Section x t.1) = 0 := funext fun t => by
    rw [hsec]; dsimp only; rw [dite_eq_left t.2]; rfl
  funext ⟨e, he⟩
  change S.graphH1Section x e -
      graphCoboundary src dst Λ (S.evalTree.symm (fun t : S.tree => S.graphH1Section x t.1)).1 e =
    β ⟨e, he⟩
  rw [hT0, map_zero]
  change S.graphH1Section x e - graphCoboundary src dst Λ 0 e = β ⟨e, he⟩
  rw [map_zero, Pi.zero_apply, sub_zero, hsec]
  dsimp only
  rw [dite_eq_right he]

/-! ## Section 2: Trace Additivity on Split Short Exact Sequences of Finite Free Modules -/

/-- For a split short exact sequence `0 → N → M → Q → 0` of finite free `Λ`-modules over any
commutative ring `Λ`, the trace of an equivariant endomorphism is additive:
`Tr(T_M) = Tr(T_N) + Tr(T_Q)`. -/
theorem trace_add_of_split_shortExact {Λ : Type v} [CommRing Λ]
    {N M Q : Type*} [AddCommGroup N] [Module Λ N] [AddCommGroup M] [Module Λ M]
    [AddCommGroup Q] [Module Λ Q]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (bN : Module.Basis ι₁ Λ N) (bQ : Module.Basis ι₂ Λ Q)
    (i : N →ₗ[Λ] M) (p : M →ₗ[Λ] Q) (s : Q →ₗ[Λ] M)
    (hi : Function.Injective i) (hps : ∀ q, p (s q) = q)
    (hex : LinearMap.range i = LinearMap.ker p)
    (TN : N →ₗ[Λ] N) (TM : M →ₗ[Λ] M) (TQ : Q →ₗ[Λ] Q)
    (hcomm_i : ∀ n, TM (i n) = i (TN n)) (hcomm_p : ∀ m, p (TM m) = TQ (p m)) :
    LinearMap.trace Λ M TM = LinearMap.trace Λ N TN + LinearMap.trace Λ Q TQ := by
  let e_lin : N × Q →ₗ[Λ] M :=
    { toFun := fun x => i x.1 + s x.2
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add] }
  have hp_i : ∀ n, p (i n) = 0 := fun n => by
    have : i n ∈ LinearMap.ker p := hex ▸ LinearMap.mem_range_self i n
    exact this
  have he_bij : Function.Bijective e_lin := by
    constructor
    · intro x y hxy
      have hp_eq := congrArg p hxy
      simp only [e_lin, LinearMap.coe_mk, AddHom.coe_mk, map_add, hp_i, zero_add, hps] at hp_eq
      have hi_eq : i x.1 = i y.1 := by
        have h1 : i x.1 + s x.2 = i y.1 + s y.2 := hxy
        rw [hp_eq] at h1
        exact add_right_cancel h1
      exact Prod.ext (hi hi_eq) hp_eq
    · intro m
      have hker : m - s (p m) ∈ LinearMap.ker p := by
        rw [LinearMap.mem_ker, map_sub, hps, sub_self]
      rw [← hex] at hker
      obtain ⟨n, hn⟩ := hker
      exact ⟨(n, p m), by
        change i n + s (p m) = m
        rw [hn, sub_add_cancel]⟩
  let e : (N × Q) ≃ₗ[Λ] M := LinearEquiv.ofBijective e_lin he_bij
  have he_snd : ∀ m, (e.symm m).2 = p m := fun m => by
    have h1 := congrArg p (e.apply_symm_apply m)
    change p (i (e.symm m).1 + s (e.symm m).2) = p m at h1
    rw [map_add, hp_i, zero_add, hps] at h1
    exact h1
  let L : (N × Q) →ₗ[Λ] (N × Q) := e.symm.conj TM
  have hL_inl : ∀ n, L (n, 0) = (TN n, 0) := fun n => by
    change e.symm (TM (i n + s 0)) = (TN n, 0)
    rw [map_zero, add_zero, hcomm_i n]
    apply e.injective
    rw [e.apply_symm_apply]
    change i (TN n) = i (TN n) + s 0
    rw [map_zero, add_zero]
  have hL_inr_snd : ∀ q, (L (0, q)).2 = TQ q := fun q => by
    change (e.symm (TM (i 0 + s q))).2 = TQ q
    rw [he_snd, hcomm_p, map_add, map_zero, map_zero, zero_add, hps]
  have hconj : LinearMap.trace Λ M TM = LinearMap.trace Λ (N × Q) L :=
    (LinearMap.trace_conj' TM e.symm).symm
  rw [hconj, LinearMap.trace_eq_matrix_trace Λ (bN.prod bQ) L,
    LinearMap.trace_eq_matrix_trace Λ bN TN, LinearMap.trace_eq_matrix_trace Λ bQ TQ]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hb : bN.prod bQ (Sum.inl k) = (bN k, 0) :=
      Prod.ext (bN.prod_apply_inl_fst bQ k) (bN.prod_apply_inl_snd bQ k)
    rw [hb, hL_inl, Module.Basis.prod_repr_inl]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hb : bN.prod bQ (Sum.inr k) = (0, bQ k) :=
      Prod.ext (bN.prod_apply_inr_fst bQ k) (bN.prod_apply_inr_snd bQ k)
    rw [hb, Module.Basis.prod_repr_inr, hL_inr_snd]

/-- The trace of a precomposition endomorphism `f ↦ f ∘ π` on `α → Λ` equals the number of fixed
points of `π`, cast into `Λ`. -/
theorem trace_precomp_pi {α : Type u} [Fintype α] [DecidableEq α]
    (Λ : Type v) [CommRing Λ] (π : α → α) :
    LinearMap.trace Λ (α → Λ)
        ({ toFun := fun f a => f (π a)
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : (α → Λ) →ₗ[Λ] (α → Λ)) =
      (Nat.card {a : α // π a = a} : Λ) := by
  let T : (α → Λ) →ₗ[Λ] (α → Λ) :=
    { toFun := fun f a => f (π a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [LinearMap.trace_eq_matrix_trace Λ (Pi.basisFun Λ α) T]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply]
  have hterm : ∀ a : α, (T (Pi.single (M := fun _ : α => Λ) a (1 : Λ))) a =
      if π a = a then (1 : Λ) else 0 := fun a => by
    change Pi.single (M := fun _ : α => Λ) a (1 : Λ) (π a) = if π a = a then 1 else 0
    by_cases h : π a = a
    · rw [h, Pi.single_eq_same, ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne h, ite_eq_right h]
  simp_rw [hterm, Finset.sum_boole]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Abstract graph trace formula: for any endomorphism `(πV, πE)` of a finite connected
multigraph `(V, E, src, dst)` preserving `src` and `dst`, the trace of the induced pullback
action on `H¹(Γ, Λ)` equals `|Fix(πE)| - |Fix(πV)| + 1` in `Λ`. -/
theorem trace_graphH1Of_pullback {V E : Type u} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src dst : E → V) (Λ : Type v) [CommRing Λ]
    (hconn : IsConnectedGraph src dst)
    (πV : V → V) (πE : E → E)
    (hsrc : ∀ e, src (πE e) = πV (src e)) (hdst : ∀ e, dst (πE e) = πV (dst e)) :
    let TE : (E → Λ) →ₗ[Λ] (E → Λ) :=
      { toFun := fun f e => f (πE e), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hinv : LinearMap.range (graphCoboundary src dst Λ) ≤
        Submodule.comap TE (LinearMap.range (graphCoboundary src dst Λ)) := by
      rintro _ ⟨f, rfl⟩
      refine ⟨fun w => f (πV w), funext fun e => ?_⟩
      simp only [TE, graphCoboundary_apply, hsrc, hdst, LinearMap.coe_mk, AddHom.coe_mk]
    LinearMap.trace Λ (graphH1Of src dst Λ)
        ((LinearMap.range (graphCoboundary src dst Λ)).mapQ _ TE hinv) =
      ((Nat.card {e : E // πE e = e} : ℤ) - (Nat.card {w : V // πV w = w} : ℤ) + 1 : Λ) := by
  intro TE hinv
  obtain ⟨S⟩ := exists_spanningTreeSplitting src dst Λ hconn
  have _ : Nonempty V := hconn.1
  let TV : (V → Λ) →ₗ[Λ] (V → Λ) :=
    { toFun := fun f w => f (πV w), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Tim : LinearMap.range (graphCoboundary src dst Λ) →ₗ[Λ]
      LinearMap.range (graphCoboundary src dst Λ) :=
    TE.restrict (fun x hx => hinv hx)
  let TH1 : graphH1Of src dst Λ →ₗ[Λ] graphH1Of src dst Λ :=
    (LinearMap.range (graphCoboundary src dst Λ)).mapQ _ TE hinv
  let bΛ : Module.Basis Unit Λ Λ := Module.Basis.singleton Unit Λ
  let bim : Module.Basis S.tree Λ (LinearMap.range (graphCoboundary src dst Λ)) :=
    (Pi.basisFun Λ S.tree).map S.rangeEquiv.symm
  let bH1 : Module.Basis {e : E // e ∉ S.tree} Λ (graphH1Of src dst Λ) :=
    (Pi.basisFun Λ {e : E // e ∉ S.tree}).map S.graphH1Equiv.symm
  -- First split SES: 0 → Λ → (V → Λ) → range d_Γ → 0
  let pV : (V → Λ) →ₗ[Λ] LinearMap.range (graphCoboundary src dst Λ) :=
    (graphCoboundary src dst Λ).rangeRestrict
  let sV : LinearMap.range (graphCoboundary src dst Λ) →ₗ[Λ] (V → Λ) :=
    { toFun := fun y => (S.evalTree.symm (S.rangeEquiv y)).1
      map_add' := fun y₁ y₂ => by
        change (S.evalTree.symm (S.rangeEquiv (y₁ + y₂))).1 = _
        rw [map_add, map_add]; rfl
      map_smul' := fun c y => by
        change (S.evalTree.symm (S.rangeEquiv (c • y))).1 = _
        rw [map_smul, map_smul]; rfl }
  have hpV_sV : ∀ y, pV (sV y) = y := fun y => by
    change ⟨graphCoboundary src dst Λ (S.evalTree.symm (S.rangeEquiv y)).1, _⟩ = y
    exact S.rangeEquiv.symm_apply_apply y
  have hex1 : LinearMap.range (graphConstMap V Λ) = LinearMap.ker pV := by
    rw [range_graphConstMap_eq_ker src dst Λ hconn, LinearMap.ker_rangeRestrict]
  have htrV : LinearMap.trace Λ (V → Λ) TV =
      LinearMap.trace Λ Λ LinearMap.id +
        LinearMap.trace Λ (LinearMap.range (graphCoboundary src dst Λ)) Tim :=
    trace_add_of_split_shortExact bΛ bim (graphConstMap V Λ) pV sV
      (graphConstMap_injective Λ) hpV_sV hex1 LinearMap.id TV Tim
      (fun _ => rfl)
      (fun f => Subtype.ext <| funext fun e => by
        change f (πV (dst e)) - f (πV (src e)) = f (dst (πE e)) - f (src (πE e))
        rw [hsrc, hdst])
  -- Second split SES: 0 → range d_Γ → (E → Λ) → graphH1 → 0
  have htrE : LinearMap.trace Λ (E → Λ) TE =
      LinearMap.trace Λ (LinearMap.range (graphCoboundary src dst Λ)) Tim +
        LinearMap.trace Λ (graphH1Of src dst Λ) TH1 :=
    trace_add_of_split_shortExact bim bH1
      (LinearMap.range (graphCoboundary src dst Λ)).subtype
      (LinearMap.range (graphCoboundary src dst Λ)).mkQ
      S.graphH1Section
      Subtype.val_injective S.mkQ_comp_graphH1Section
      (by rw [Submodule.range_subtype, Submodule.ker_mkQ])
      Tim TE TH1
      (fun _ => rfl)
      (fun _ => rfl)
  have htr_id : LinearMap.trace Λ Λ LinearMap.id = (1 : Λ) := by
    rw [LinearMap.trace_eq_matrix_trace Λ bΛ LinearMap.id]
    simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, bΛ]
  have htrV_val : LinearMap.trace Λ (V → Λ) TV = (Nat.card {w : V // πV w = w} : Λ) :=
    trace_precomp_pi Λ πV
  have htrE_val : LinearMap.trace Λ (E → Λ) TE = (Nat.card {e : E // πE e = e} : Λ) :=
    trace_precomp_pi Λ πE
  rw [htr_id, htrV_val] at htrV
  rw [htrE_val] at htrE
  have hsub : LinearMap.trace Λ (graphH1Of src dst Λ) TH1 =
      (Nat.card {e : E // πE e = e} : Λ) - (Nat.card {w : V // πV w = w} : Λ) + 1 := by
    calc LinearMap.trace Λ (graphH1Of src dst Λ) TH1
        = (Nat.card {e : E // πE e = e} : Λ) -
            LinearMap.trace Λ (LinearMap.range (graphCoboundary src dst Λ)) Tim :=
          eq_sub_of_add_eq' htrE.symm
      _ = (Nat.card {e : E // πE e = e} : Λ) - ((Nat.card {w : V // πV w = w} : Λ) - 1) := by
          rw [eq_sub_of_add_eq' htrV.symm]
      _ = (Nat.card {e : E // πE e = e} : Λ) - (Nat.card {w : V // πV w = w} : Λ) + 1 := by
          ring
  rw [hsub]
  push_cast
  rfl

end AbstractGraph

/-! ## Section 3: Dual Graph of a Semistable Model -/

section SemistableDualGraph

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

/-- The dual graph of a semistable model is nonempty and connected. -/
theorem dualGraph_isConnected (M : SemistableModel p L H) :
    IsConnectedGraph M.graph.src M.graph.dst := by
  let F : M.graph.V → Scheme.{u} := fun w => (M.graph.C w).toScheme
  let ν : (∐ F) ⟶ M.specialFibre := Limits.Sigma.desc M.norm.ν_v
  have _ : IsFinite ν := M.norm.ν_finite
  have _ : Surjective ν := M.norm.ν_surj
  have hneV : Nonempty M.graph.V := by
    obtain ⟨x₀⟩ := M.norm.nonempty_X₀
    obtain ⟨z, _⟩ := (M.norm.ν_surj.surj) x₀
    exact ⟨((AlgebraicGeometry.sigmaMk F).symm z).1⟩
  refine ⟨hneV, fun v₀ w₀ => ?_⟩
  let S : Set M.graph.V := {w | Relation.ReflTransGen (DualGraphAdj M.graph.src M.graph.dst) v₀ w}
  by_contra hw₀_notMem
  let A₁ : Set (∐ F : Scheme.{u}) := (AlgebraicGeometry.sigmaMk F) '' {q : Σ w, F w | q.1 ∈ S}
  let A₂ : Set (∐ F : Scheme.{u}) := (AlgebraicGeometry.sigmaMk F) '' {q : Σ w, F w | q.1 ∉ S}
  have hA₁_closed : IsClosed A₁ := by
    refine (AlgebraicGeometry.sigmaMk F).isClosedMap _ (isClosed_sigma_iff.mpr fun w => ?_)
    by_cases hw : w ∈ S
    · convert isClosed_univ; ext y; exact iff_true_intro hw
    · convert isClosed_empty; ext y; exact iff_false_intro hw
  have hA₂_closed : IsClosed A₂ := by
    refine (AlgebraicGeometry.sigmaMk F).isClosedMap _ (isClosed_sigma_iff.mpr fun w => ?_)
    by_cases hw : w ∈ S
    · convert isClosed_empty; ext y; exact iff_false_intro (not_not.mpr hw)
    · convert isClosed_univ; ext y; exact iff_true_intro hw
  let U₁ : Set M.specialFibre := ν '' A₁
  let U₂ : Set M.specialFibre := ν '' A₂
  have hU₁_closed : IsClosed U₁ := ν.isClosedMap A₁ hA₁_closed
  have hU₂_closed : IsClosed U₂ := ν.isClosedMap A₂ hA₂_closed
  have hU₁_ne : U₁.Nonempty := by
    obtain ⟨y₀⟩ := (inferInstance : Nonempty (M.graph.C v₀).toScheme)
    refine ⟨ν (AlgebraicGeometry.sigmaMk F ⟨v₀, y₀⟩), AlgebraicGeometry.sigmaMk F ⟨v₀, y₀⟩,
      ⟨⟨v₀, y₀⟩, Relation.ReflTransGen.refl, rfl⟩, rfl⟩
  have hU₂_ne : U₂.Nonempty := by
    obtain ⟨y₁⟩ := (inferInstance : Nonempty (M.graph.C w₀).toScheme)
    refine ⟨ν (AlgebraicGeometry.sigmaMk F ⟨w₀, y₁⟩), AlgebraicGeometry.sigmaMk F ⟨w₀, y₁⟩,
      ⟨⟨w₀, y₁⟩, hw₀_notMem, rfl⟩, rfl⟩
  have hunion : U₁ ∪ U₂ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨z, hz⟩ := M.norm.ν_surj.surj x
    let q := (AlgebraicGeometry.sigmaMk F).symm z
    have hqz : AlgebraicGeometry.sigmaMk F q = z := (AlgebraicGeometry.sigmaMk F).apply_symm_apply z
    by_cases hq : q.1 ∈ S
    · exact Or.inl ⟨z, ⟨q, hq, hqz⟩, hz⟩
    · exact Or.inr ⟨z, ⟨q, hq, hqz⟩, hz⟩
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    rintro x ⟨z₁, ⟨⟨v₁, y₁⟩, hq₁S, rfl⟩, hx₁⟩ ⟨z₂, ⟨⟨v₂, y₂⟩, hq₂S, rfl⟩, hx₂⟩
    let q₁ : Σ w, F w := ⟨v₁, y₁⟩
    let q₂ : Σ w, F w := ⟨v₂, y₂⟩
    have hval₁ : (M.norm.ν_v q₁.1).base q₁.2 = x := by
      have h1 : ν (Limits.Sigma.ι F v₁ y₁) = (M.norm.ν_v v₁) y₁ := by
        rw [← Scheme.Hom.comp_apply]; dsimp only [ν]; rw [Limits.Sigma.ι_comp_desc]
      simpa only [AlgebraicGeometry.sigmaMk_mk, h1] using hx₁
    have hval₂ : (M.norm.ν_v q₂.1).base q₂.2 = x := by
      have h2 : ν (Limits.Sigma.ι F v₂ y₂) = (M.norm.ν_v v₂) y₂ := by
        rw [← Scheme.Hom.comp_apply]; dsimp only [ν]; rw [Limits.Sigma.ι_comp_desc]
      simpa only [AlgebraicGeometry.sigmaMk_mk, h2] using hx₂
    have hne_v : q₁.1 ≠ q₂.1 := fun h => hq₂S (h ▸ hq₁S)
    by_cases hnode : ∃ e : M.graph.E, x = (M.norm.nodeIso e).1
    · obtain ⟨e, rfl⟩ := hnode
      have hfib₁ := (M.norm.ν_node_fiber e q₁.1 q₁.2).mp hval₁
      have hfib₂ := (M.norm.ν_node_fiber e q₂.1 q₂.2).mp hval₂
      have hv₁ : q₁.1 = M.graph.src e ∨ q₁.1 = M.graph.dst e := by
        rcases hfib₁ with h | h
        · exact Or.inl (congrArg Sigma.fst h)
        · exact Or.inr (congrArg Sigma.fst h)
      have hv₂ : q₂.1 = M.graph.src e ∨ q₂.1 = M.graph.dst e := by
        rcases hfib₂ with h | h
        · exact Or.inl (congrArg Sigma.fst h)
        · exact Or.inr (congrArg Sigma.fst h)
      have hadj : DualGraphAdj M.graph.src M.graph.dst q₁.1 q₂.1 := by
        rcases hv₁ with h1 | h1 <;> rcases hv₂ with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_v
        · exact ⟨e, Or.inl ⟨h1.symm, h2.symm⟩⟩
        · exact ⟨e, Or.inr ⟨h2.symm, h1.symm⟩⟩
        · exact absurd (h1.trans h2.symm) hne_v
      exact hq₂S (Relation.ReflTransGen.tail hq₁S hadj)
    · push Not at hnode
      obtain ⟨⟨q, _, huniq⟩, _⟩ := M.norm.ν_smooth_iso x hnode
      have hq₁_eq : q₁ = q := huniq q₁ hval₁
      have hq₂_eq : q₂ = q := huniq q₂ hval₂
      exact hne_v (congrArg Sigma.fst (hq₁_eq.trans hq₂_eq.symm))
  have hcompl : U₁ᶜ = U₂ := by
    ext x
    constructor
    · intro hx
      have hmem : x ∈ U₁ ∪ U₂ := hunion.symm ▸ Set.mem_univ x
      exact hmem.resolve_left hx
    · intro hx hx₁
      exact Set.disjoint_left.mp hdisj hx₁ hx
  have hclopen : IsClopen U₁ := ⟨hU₁_closed, by rw [← isClosed_compl_iff, hcompl]; exact hU₂_closed⟩
  have _ : ConnectedSpace M.specialFibre := M.norm.connected_X₀
  rcases isClopen_iff.mp hclopen with h0 | huniv
  · exact hU₁_ne.ne_empty h0
  · obtain ⟨x, hx⟩ := hU₂_ne
    exact Set.disjoint_left.mp hdisj (huniv.symm ▸ Set.mem_univ x) hx

/-- Cellular coboundary `d_Γ : (M.graph.V → Λ) →ₗ[Λ] (M.graph.E → Λ)` of a semistable model. -/
abbrev graphCoboundaryM (M : SemistableModel p L H) (Λ : Type v) [CommRing Λ] :
    (M.graph.V → Λ) →ₗ[Λ] (M.graph.E → Λ) :=
  graphCoboundary M.graph.src M.graph.dst Λ

/-- Dual-graph cohomology `H¹(Γ, Λ) := (M.graph.E → Λ) ⧸ LinearMap.range (graphCoboundaryM M Λ)`. -/
abbrev graphH1 (M : SemistableModel p L H) (Λ : Type v) [CommRing Λ] : Type (max u v) :=
  graphH1Of M.graph.src M.graph.dst Λ

/-- Vertex count bound `|V| ≤ |E| + 1` for the connected dual graph of a semistable model. -/
theorem card_V_le_card_E_add_one (M : SemistableModel p L H) :
    Fintype.card M.graph.V ≤ Fintype.card M.graph.E + 1 := by
  obtain ⟨S⟩ := exists_spanningTreeSplitting M.graph.src M.graph.dst ℤ (dualGraph_isConnected M)
  have hle : S.tree.card ≤ Fintype.card M.graph.E := Finset.card_le_univ S.tree
  have hcard := S.tree_card
  omega

/-- Vertex count positivity `1 ≤ |V|` for the nonempty dual graph of a semistable model. -/
theorem one_le_card_V (M : SemistableModel p L H) :
    1 ≤ Fintype.card M.graph.V := by
  have _ : Nonempty M.graph.V := (dualGraph_isConnected M).1
  exact Fintype.card_pos

/-- `graphH1 M Λ` is a free `Λ`-module. -/
instance instModuleFreeGraphH1 (M : SemistableModel p L H) (Λ : Type v) [CommRing Λ] :
    Module.Free Λ (graphH1 M Λ) := by
  obtain ⟨S⟩ := exists_spanningTreeSplitting M.graph.src M.graph.dst Λ (dualGraph_isConnected M)
  exact Module.Free.of_equiv S.graphH1Equiv.symm

/-- `graphH1 M Λ` is a finitely generated `Λ`-module. -/
instance instModuleFiniteGraphH1 (M : SemistableModel p L H) (Λ : Type v) [CommRing Λ] :
    Module.Finite Λ (graphH1 M Λ) := by
  obtain ⟨S⟩ := exists_spanningTreeSplitting M.graph.src M.graph.dst Λ (dualGraph_isConnected M)
  exact Module.Finite.equiv S.graphH1Equiv.symm

/-- The rank of `graphH1 M Λ` over any nontrivial commutative ring `Λ` is `|E| + 1 - |V|`. -/
theorem finrank_graphH1 (M : SemistableModel p L H) (Λ : Type v) [CommRing Λ] [Nontrivial Λ] :
    Module.finrank Λ (graphH1 M Λ) = Fintype.card M.graph.E + 1 - Fintype.card M.graph.V := by
  obtain ⟨S⟩ := exists_spanningTreeSplitting M.graph.src M.graph.dst Λ (dualGraph_isConnected M)
  rw [S.graphH1Equiv.finrank_eq, Module.finrank_fintype_fun_eq_card Λ]
  have hcard_compl : Fintype.card {e : M.graph.E // e ∉ S.tree} =
      Fintype.card M.graph.E - S.tree.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have htree_le : S.tree.card ≤ Fintype.card M.graph.E := Finset.card_le_univ S.tree
  have hcard_tree := S.tree_card
  omega

/-- Integer-valued rank of `graphH1 M Λ`: `(|E| : ℤ) - |V| + 1`. -/
theorem finrank_graphH1_int (M : SemistableModel p L H) (Λ : Type v) [CommRing Λ] [Nontrivial Λ] :
    (Module.finrank Λ (graphH1 M Λ) : ℤ) =
      (Fintype.card M.graph.E : ℤ) - (Fintype.card M.graph.V : ℤ) + 1 := by
  have hle : Fintype.card M.graph.V ≤ Fintype.card M.graph.E + 1 := card_V_le_card_E_add_one M
  rw [finrank_graphH1 M Λ]
  omega

/-- Contravariant pullback action of `σ : inertiaSubgroup p K L` on `graphH1 M Λ`,
induced by `f ↦ fun e => f (M.graph.actionE.smul σ e)`. -/
def graphH1Aut (M : SemistableModel p L H) (Λ : Type v) [CommRing Λ]
    (σ : inertiaSubgroup p K L) :
    graphH1 M Λ →ₗ[Λ] graphH1 M Λ :=
  let TE : (M.graph.E → Λ) →ₗ[Λ] (M.graph.E → Λ) :=
    { toFun := fun f e => f (M.graph.actionE.smul σ e)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinv : LinearMap.range (graphCoboundaryM M Λ) ≤
      Submodule.comap TE (LinearMap.range (graphCoboundaryM M Λ)) := by
    rintro _ ⟨f, rfl⟩
    refine ⟨fun w => f (M.graph.actionV.smul σ w), funext fun e => ?_⟩
    simp only [TE, graphCoboundary_apply, M.graph.src_smul, M.graph.dst_smul,
      LinearMap.coe_mk, AddHom.coe_mk]
  (LinearMap.range (graphCoboundaryM M Λ)).mapQ _ TE hinv

@[simp]
lemma graphH1Aut_mk (M : SemistableModel p L H) (Λ : Type v) [CommRing Λ]
    (σ : inertiaSubgroup p K L) (f : M.graph.E → Λ) :
    graphH1Aut M Λ σ (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (fun e => f (M.graph.actionE.smul σ e)) :=
  rfl

lemma graphH1Aut_one (M : SemistableModel p L H) (Λ : Type v) [CommRing Λ] :
    graphH1Aut M Λ 1 = LinearMap.id :=
  LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun g => by
    rw [graphH1Aut_mk, LinearMap.id_apply]
    congr 1; funext e
    exact congrArg g (M.graph.actionE.one_smul e)

lemma graphH1Aut_mul (M : SemistableModel p L H) (Λ : Type v) [CommRing Λ]
    (σ τ : inertiaSubgroup p K L) :
    graphH1Aut M Λ (σ * τ) = (graphH1Aut M Λ τ).comp (graphH1Aut M Λ σ) :=
  LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun g => by
    simp only [LinearMap.comp_apply, graphH1Aut_mk]
    congr 1; funext e
    exact congrArg g (M.graph.actionE.mul_smul σ τ e)

/-- **Graph Trace Formula**: for any `σ : inertiaSubgroup p K L` and commutative ring `Λ`,
`Tr(graphH1Aut M Λ σ) = |E^σ| - |V^σ| + 1` in `Λ`. -/
theorem trace_graphH1Aut (M : SemistableModel p L H) (Λ : Type v) [CommRing Λ]
    (σ : inertiaSubgroup p K L) :
    LinearMap.trace Λ (graphH1 M Λ) (graphH1Aut M Λ σ) =
      ((Nat.card {e : M.graph.E // M.graph.actionE.smul σ e = e} : ℤ) -
        (Nat.card {w : M.graph.V // M.graph.actionV.smul σ w = w} : ℤ) + 1 : Λ) :=
  trace_graphH1Of_pullback M.graph.src M.graph.dst Λ (dualGraph_isConnected M)
    (M.graph.actionV.smul σ) (M.graph.actionE.smul σ)
    (M.graph.src_smul σ) (M.graph.dst_smul σ)

/-- **Graph Trace Formula on Wild Inertia**: specialization of `trace_graphH1Aut` to
`σ_I := wildToInertia σ` for `σ : wildInertiaSubgroup p K L`. -/
theorem trace_graphH1Aut_wild (M : SemistableModel p L H) (Λ : Type v) [CommRing Λ]
    (σ : wildInertiaSubgroup p K L) :
    let σ_I := wildToInertia σ
    LinearMap.trace Λ (graphH1 M Λ) (graphH1Aut M Λ σ_I) =
      ((Nat.card {e : M.graph.E // M.graph.actionE.smul σ_I e = e} : ℤ) -
        (Nat.card {w : M.graph.V // M.graph.actionV.smul σ_I w = w} : ℤ) + 1 : Λ) :=
  trace_graphH1Aut M Λ (wildToInertia σ)

end SemistableDualGraph

end SimplyBranched.Conductors.DDMM
