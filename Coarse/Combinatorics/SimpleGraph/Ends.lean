/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Ends.Properties
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.LinearAlgebra.Quotient.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The number of ends of a graph

The number of ends of a simple graph is the supremum, over finite sets `K` of vertices, of the
number of infinite components of the complement of `K`. For a preconnected locally finite graph
it is the number of Mathlib's ends `SimpleGraph.end`. Connected locally finite graphs related by a
bijection that moves adjacent vertices a bounded distance, in both directions, have the same
number of ends. On a connected locally finite graph with `n` ends, the functions on the vertices
that change across finitely many edges, modulo the finitely supported functions, form a space of
dimension `n`.

## Main definitions

* `SimpleGraph.numEnds G`: the number of ends of `G`, in `ℕ∞`.
* `SimpleGraph.almostConst G k`: the functions `V → k` that change across finitely many edges.

## Main statements

* `SimpleGraph.numEnds_eq_card_end`: for a preconnected locally finite graph, the number of ends
  is the number of Mathlib's ends.
* `SimpleGraph.numEnds_eq_of_equiv`: invariance of the number of ends under bijections that move
  adjacent vertices a bounded distance.
* `SimpleGraph.finrank_almostConst_quotient`: almost constant functions modulo finitely supported
  ones form a space whose dimension is the number of ends.

## Implementation notes

The number of ends is Druțu–Kapovich's number of ends of a space, for graphs: finite sets of
vertices play the role of compact sets, and infinite components that of unbounded ones. It takes
values in `ℕ∞`. The finitely supported functions are the range of
`Finsupp.lcoeFun`.

## References

* [C. Druțu, M. Kapovich, *Geometric Group Theory*][drutu2018], Section 9.1
* [R. Geoghegan, *Topological Methods in Group Theory*][geoghegan2008], Sections 12.2 and 13.4
* [C. Löh, *Geometric Group Theory: An Introduction*][loeh2017], Section 8.2

## Tags

ends of a graph, number of ends, almost invariant set, Freudenthal–Hopf
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*} (G : SimpleGraph V)

/-- The **number of ends** of a simple graph: the supremum, over finite sets `K` of vertices, of
the number of infinite components of the complement of `K`.

[C. Druțu, M. Kapovich, *Geometric Group Theory*][drutu2018], Definition 9.3, for graphs. -/
noncomputable def numEnds : ℕ∞ :=
  ⨆ K : Finset V, ENat.card {C : G.ComponentCompl (K : Set V) // (C : Set V).Infinite}

section End

open CategoryTheory

/-- Every infinite component of the complement of a finite set is chosen by some end. -/
private theorem exists_end_eq [G.LocallyFinite] [Fact G.Preconnected] (K : Finset V)
    (C : G.ComponentCompl (K : Set V)) (hC : (C : Set V).Infinite) :
    ∃ e : G.end, e.val (Opposite.op K) = C := by
  have : Infinite V := hC.to_subtype.of_injective _ Subtype.val_injective
  have (j : (Finset V)ᵒᵖ) : Finite (G.componentComplFunctor.obj j) :=
    G.componentCompl_finite j.unop
  have (j : (Finset V)ᵒᵖ) : Nonempty (G.componentComplFunctor.obj j) :=
    G.componentCompl_nonempty_of_infinite j.unop
  have hML : G.componentComplFunctor.IsMittagLeffler :=
    G.componentComplFunctor.isMittagLeffler_of_exists_finite_range fun j ↦
      ⟨j, 𝟙 j, Set.toFinite _⟩
  have := G.componentComplFunctor.toEventualRanges_nonempty hML
  have hC' : C ∈ G.componentComplFunctor.eventualRange (Opposite.op K) :=
    (G.infinite_iff_in_eventualRange (K := Opposite.op K) C).mp hC
  obtain ⟨s, hs⟩ := G.componentComplFunctor.toEventualRanges.eval_section_surjective_of_surjective
    (G.componentComplFunctor.surjective_toEventualRanges hML) (Opposite.op K) ⟨C, hC'⟩
  exact ⟨G.componentComplFunctor.toEventualRangesSectionsEquiv s, congrArg Subtype.val hs⟩

/-- The component chosen by an end is infinite. -/
private theorem end_val_infinite (e : G.end) (K : Finset V) :
    (e.val (Opposite.op K)).supp.Infinite :=
  (e.val (Opposite.op K)).infinite_iff_in_all_ranges.mpr fun L h ↦
    ⟨e.val (Opposite.op L), e.prop (opHomOfLE h)⟩

/-- Finitely many ends choose pairwise distinct components outside some finite set. -/
private theorem exists_injOn_end (S : Finset G.end) :
    ∃ K : Finset V, Set.InjOn (fun e : G.end ↦ e.val (Opposite.op K)) S := by
  classical
  have h (e e' : G.end) (hne : e ≠ e') : ∃ L : Finset V,
      e.val (Opposite.op L) ≠ e'.val (Opposite.op L) := by
    by_contra! h
    exact hne (Subtype.ext (funext fun L ↦ h L.unop))
  choose! L hL using h
  refine ⟨(S ×ˢ S).biUnion fun p ↦ L p.1 p.2, fun e he e' he' heq ↦ ?_⟩
  by_contra hne
  apply hL e e' hne
  have hsub : L e e' ⊆ (S ×ˢ S).biUnion fun p ↦ L p.1 p.2 :=
    Finset.subset_biUnion_of_mem (fun p : G.end × G.end ↦ L p.1 p.2) (x := (e, e'))
      (by simp_all)
  rw [← e.prop (opHomOfLE hsub), ← e'.prop (opHomOfLE hsub)]
  exact congrArg _ heq

/-- A finite set of ends has at most `G.numEnds` elements. -/
private theorem card_finset_end_le (S : Finset G.end) : (S.card : ℕ∞) ≤ G.numEnds := by
  obtain ⟨K, hK⟩ := G.exists_injOn_end S
  calc (S.card : ℕ∞) = ENat.card S := by simp
    _ ≤ ENat.card {C : G.ComponentCompl (K : Set V) // (C : Set V).Infinite} :=
      ENat.card_le_card_of_injective
        (f := fun e : S ↦ ⟨e.val.val (Opposite.op K), G.end_val_infinite e.val K⟩)
        fun a b h ↦ Subtype.ext (hK a.property b.property (congrArg Subtype.val h))
    _ ≤ G.numEnds :=
      le_iSup (fun K : Finset V ↦
        ENat.card {C : G.ComponentCompl (K : Set V) // (C : Set V).Infinite}) K

/-- For a preconnected locally finite graph, the number of ends is the number of Mathlib's ends.

[C. Druțu, M. Kapovich, *Geometric Group Theory*][drutu2018], Exercise 9.16, for graphs;
[R. Geoghegan, *Topological Methods in Group Theory*][geoghegan2008], Propositions 13.4.7 and
13.4.8. -/
theorem numEnds_eq_card_end [G.LocallyFinite] [Fact G.Preconnected] :
    G.numEnds = ENat.card G.end := by
  refine le_antisymm (iSup_le fun K ↦ ?_) ?_
  -- Each infinite component outside `K` is chosen by an end, distinct ones by distinct ends
  · choose f hf using fun C : {C : G.ComponentCompl (K : Set V) // (C : Set V).Infinite} ↦
      G.exists_end_eq K C.val C.property
    exact ENat.card_le_card_of_injective (f := f) fun C D h ↦
      Subtype.ext ((hf C).symm.trans (h ▸ hf D))
  -- Finitely many ends give as many infinite components outside some finite set
  · rcases finite_or_infinite G.end with hfin | hinf
    · have := Fintype.ofFinite G.end
      simpa [ENat.card_eq_coe_fintype_card] using G.card_finset_end_le Finset.univ
    · rw [ENat.card_eq_top_of_infinite]
      refine (ENat.eq_top_iff_forall_ge.2 fun n ↦ ?_).ge
      obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq G.end n
      exact hS ▸ G.card_finset_end_le S

end End

/-- In a connected locally finite graph, balls are finite. -/
private lemma finite_setOf_dist_le [G.LocallyFinite] (hG : G.Connected) (u : V) (r : ℕ) :
    {v | G.dist u v ≤ r}.Finite := by
  suffices h : ∀ r : ℕ, {v | ∃ p : G.Walk v u, p.length ≤ r}.Finite by
    refine (h r).subset fun v hv ↦ ?_
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v u
    exact ⟨p, hp ▸ G.dist_comm ▸ hv⟩
  intro r
  induction r with
  | zero =>
    refine (Set.finite_singleton u).subset ?_
    rintro v ⟨p, hp⟩
    exact Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp)
  | succ r ih =>
    refine (ih.union (ih.biUnion fun w _ ↦ (G.neighborSet w).toFinite)).subset ?_
    rintro v ⟨p, hp⟩
    cases p with
    | nil => exact Or.inl ⟨Walk.nil, by simp⟩
    | cons h q =>
      exact Or.inr (Set.mem_biUnion (x := _) ⟨q, by simp at hp; omega⟩ (h.symm : G.Adj _ v))

/-- A map moving adjacent vertices at most `C` apart is `C`-Lipschitz for the graph distances. -/
private lemma dist_le_mul {H : SimpleGraph W} {f : V → W} {C : ℕ} (hG : G.Connected)
    (hH : H.Connected) (hf : ∀ ⦃x y⦄, G.Adj x y → H.dist (f x) (f y) ≤ C) (x y : V) :
    H.dist (f x) (f y) ≤ C * G.dist x y := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | cons h q ih =>
    calc _ ≤ H.dist (f _) (f _) + H.dist (f _) (f _) := hH.dist_triangle
      _ ≤ C + C * q.length := add_le_add (hf h) ih
      _ = C * (Walk.cons h q).length := by rw [Walk.length_cons]; ring

/-- A walk avoiding `K` stays in one component of the complement of `K`. -/
private lemma componentComplMk_eq_of_walk {K : Set V} :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∉ K),
      G.componentComplMk (hp u p.start_mem_support) = G.componentComplMk (hp v p.end_mem_support)
  | _, _, .nil, _ => rfl
  | _, _, .cons h q, hp =>
    (G.componentComplMk_eq_of_adj _ _ h).trans
      (componentComplMk_eq_of_walk q fun w hw ↦ hp w (by simp [hw]))

/-- Two components of the complement of `K` sharing a vertex are equal. -/
private lemma ComponentCompl.eq_of_mem {K : Set V} {C D : G.ComponentCompl K} {x : V}
    (hC : x ∈ C) (hD : x ∈ D) : C = D := by
  obtain ⟨_, rfl⟩ := hC
  obtain ⟨_, rfl⟩ := hD
  rfl

/-- A map moving adjacent vertices at most `C` apart, whose `C`-neighbourhood of the image of the
complement of `A` avoids `B`, induces a map of the components of the complements. -/
private lemma exists_componentCompl_map {H : SimpleGraph W} {f : V → W} {C : ℕ}
    (hH : H.Connected) (hf : ∀ ⦃x y⦄, G.Adj x y → H.dist (f x) (f y) ≤ C) {A : Set V}
    {B : Set W} (hAB : ∀ ⦃x⦄, x ∉ A → ∀ ⦃w⦄, H.dist (f x) w ≤ C → w ∉ B) :
    ∃ Φ : G.ComponentCompl A → H.ComponentCompl B, ∀ D : G.ComponentCompl A, ∀ x ∈ D,
      f x ∈ Φ D := by
  classical
  refine ⟨ComponentCompl.lift (fun x hx ↦ H.componentComplMk (hAB hx (w := f x) (by simp)))
    fun x y hx hy hxy ↦ ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist (f x) (f y)
    exact componentComplMk_eq_of_walk H p fun w hw ↦ hAB hx <|
      (dist_le (p.takeUntil w hw)).trans <| (p.length_takeUntil_le_length hw).trans (hp ▸ hf hxy)
  · rintro D x ⟨hx, rfl⟩
    exact H.componentComplMk_mem _

/-- One half of `numEnds_eq_of_equiv`. -/
private lemma numEnds_le_of_equiv {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (hG : G.Connected) (hH : H.Connected) (e : V ≃ W) {C : ℕ}
    (h₁ : ∀ ⦃x y⦄, G.Adj x y → H.dist (e x) (e y) ≤ C)
    (h₂ : ∀ ⦃x y⦄, H.Adj x y → G.dist (e.symm x) (e.symm y) ≤ C) :
    G.numEnds ≤ H.numEnds := by
  classical
  have : Fact G.Preconnected := ⟨hG.preconnected⟩
  refine iSup_le fun K ↦ ?_
  have lip₁ := dist_le_mul G hG hH h₁
  have lip₂ := dist_le_mul H hH hG h₂
  -- `L`: the vertices of `H` within `C * C` of `e '' K`
  have hLf : {w | ∃ k ∈ K, H.dist (e k) w ≤ C * C}.Finite :=
    (K.finite_toSet.biUnion fun k _ ↦ finite_setOf_dist_le H hH (e k) (C * C)).subset
      fun w ⟨k, hk, hw⟩ ↦ Set.mem_biUnion hk hw
  obtain ⟨L, hL⟩ : ∃ L : Finset W, ∀ w, w ∈ L ↔ ∃ k ∈ K, H.dist (e k) w ≤ C * C :=
    ⟨hLf.toFinset, fun w ↦ hLf.mem_toFinset⟩
  -- `K₁`: the vertices of `G` within `C * C` of `e.symm '' L`
  have hK₁f : {x | ∃ l ∈ L, G.dist (e.symm l) x ≤ C * C}.Finite :=
    (L.finite_toSet.biUnion fun l _ ↦ finite_setOf_dist_le G hG (e.symm l) (C * C)).subset
      fun x ⟨l, hl, hx⟩ ↦ Set.mem_biUnion hl hx
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : Finset V, ∀ x, x ∈ K₁ ↔ ∃ l ∈ L, G.dist (e.symm l) x ≤ C * C :=
    ⟨hK₁f.toFinset, fun x ↦ hK₁f.mem_toFinset⟩
  have hKK₁ : (K : Set V) ⊆ K₁ := fun k hk ↦
    (hK₁ k).2 ⟨e k, (hL _).2 ⟨k, hk, by simp⟩, by simp⟩
  -- Components of `G - K₁` map to components of `H - L`
  obtain ⟨Φ₁, hΦ₁⟩ := exists_componentCompl_map G hH h₁ (A := (K₁ : Set V)) (B := (L : Set W))
    fun x hx w hw hwL ↦ hx <| (hK₁ x).2 ⟨w, hwL, by
      calc G.dist (e.symm w) x = G.dist (e.symm w) (e.symm (e x)) := by simp
        _ ≤ C * H.dist w (e x) := lip₂ _ _
        _ ≤ C * C := Nat.mul_le_mul_left _ (H.dist_comm ▸ hw)⟩
  -- Components of `H - L` map to components of `G - K`
  obtain ⟨Φ₂, hΦ₂⟩ := exists_componentCompl_map H hG h₂ (A := (L : Set W)) (B := (K : Set V))
    fun w hw p hp hpK ↦ hw <| (hL w).2 ⟨p, hpK, by
      calc H.dist (e p) w = H.dist (e p) (e (e.symm w)) := by simp
        _ ≤ C * G.dist p (e.symm w) := lip₁ _ _
        _ ≤ C * C := Nat.mul_le_mul_left _ (G.dist_comm ▸ hp)⟩
  have key : ∀ D : G.ComponentCompl K₁, Φ₂ (Φ₁ D) = D.hom hKK₁ := fun D ↦ by
    obtain ⟨x, hx⟩ := D.nonempty
    have h := hΦ₂ _ _ (hΦ₁ _ _ hx)
    rw [e.symm_apply_apply] at h
    exact ComponentCompl.eq_of_mem G h (D.subset_hom hKK₁ hx)
  -- Each infinite component of `G - K` contains an infinite component of `G - K₁`
  have hD : ∀ C' : G.ComponentCompl K, (C' : Set V).Infinite →
      ∃ D : G.ComponentCompl K₁, D.hom hKK₁ = C' ∧ (D : Set V).Infinite := by
    intro C' hC'
    by_contra! h
    refine hC' ((K₁.finite_toSet.union (Set.finite_iUnion fun D : G.ComponentCompl K₁ ↦
      Set.finite_iUnion fun hD : D.hom hKK₁ = C' ↦ h D hD)).subset fun x hx ↦ ?_)
    by_cases hx₁ : x ∈ K₁
    · exact Or.inl hx₁
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨G.componentComplMk hx₁,
        ComponentCompl.eq_of_mem G (G.componentComplMk_mem_hom hx₁ hKK₁) hx,
        G.componentComplMk_mem hx₁⟩)
  -- The resulting injection of infinite components
  let Ψ : {C' : G.ComponentCompl K // (C' : Set V).Infinite} →
      {E : H.ComponentCompl L // (E : Set W).Infinite} := fun C' ↦
    ⟨Φ₁ (hD C'.val C'.property).choose,
      ((hD C'.val C'.property).choose_spec.2.image e.injective.injOn).mono
        (by rintro _ ⟨x, hx, rfl⟩; exact hΦ₁ _ _ hx)⟩
  have hΨ : ∀ C', Φ₂ (Ψ C').val = C'.val := fun C' ↦
    (key _).trans (hD C'.val C'.property).choose_spec.1
  refine le_iSup_of_le L (ENat.card_le_card_of_injective (f := Ψ) fun C₁ C₂ h ↦ Subtype.ext ?_)
  rw [← hΨ C₁, ← hΨ C₂, h]

/-- Connected locally finite graphs related by a bijection that moves adjacent vertices a bounded
distance, in both directions, have the same number of ends.

[C. Druțu, M. Kapovich, *Geometric Group Theory*][drutu2018], Lemma 9.5, for such bijections of
graphs; [C. Löh, *Geometric Group Theory*][loeh2017], Proposition 8.2.8. -/
theorem numEnds_eq_of_equiv {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (hG : G.Connected) (hH : H.Connected) (e : V ≃ W) {C : ℕ}
    (h₁ : ∀ ⦃x y⦄, G.Adj x y → H.dist (e x) (e y) ≤ C)
    (h₂ : ∀ ⦃x y⦄, H.Adj x y → G.dist (e.symm x) (e.symm y) ≤ C) :
    G.numEnds = H.numEnds :=
  le_antisymm (numEnds_le_of_equiv G hG hH e h₁ h₂)
    (numEnds_le_of_equiv H hH hG e.symm h₂ (by simpa using h₁))

variable (k : Type*) [Field k]

/-- The **almost constant** functions on the vertices of a graph: the functions `V → k` that take
different values at the two ends of only finitely many edges. -/
def almostConst : Submodule k (V → k) where
  carrier := {f | {p : V × V | G.Adj p.1 p.2 ∧ f p.1 ≠ f p.2}.Finite}
  add_mem' {f g} hf hg := (hf.union hg).subset fun p ⟨hp, hfg⟩ ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at h
    exact hfg (by simp [h.1 hp, h.2 hp])
  zero_mem' := by simp
  smul_mem' c {f} hf := hf.subset fun p ⟨hp, hcf⟩ ↦ ⟨hp, fun h ↦ hcf (by simp [h])⟩

/-- In a locally finite graph, finitely many edges have an endpoint in a given finite set. -/
private lemma finite_adj_endpoint_mem [G.LocallyFinite] {K : Set V} (hK : K.Finite) :
    {p : V × V | G.Adj p.1 p.2 ∧ (p.1 ∈ K ∨ p.2 ∈ K)}.Finite := by
  refine ((hK.biUnion fun u _ ↦ (Set.finite_singleton u).prod (G.neighborSet u).toFinite).union
    (hK.biUnion fun u _ ↦ ((G.neighborSet u).toFinite).prod (Set.finite_singleton u))).subset ?_
  rintro ⟨u, v⟩ ⟨huv, hu | hv⟩
  · exact Or.inl (Set.mem_biUnion hu ⟨rfl, huv⟩)
  · exact Or.inr (Set.mem_biUnion hv ⟨huv.symm, rfl⟩)

/-- The indicator function of a component of the complement of a finite set is almost
constant. -/
private lemma indicator_mem_almostConst [G.LocallyFinite] {K : Set V} (hK : K.Finite)
    (C : G.ComponentCompl K) : (C : Set V).indicator (fun _ ↦ (1 : k)) ∈ G.almostConst k := by
  refine (G.finite_adj_endpoint_mem hK).subset ?_
  rintro ⟨u, v⟩ ⟨huv, hne⟩
  refine ⟨huv, ?_⟩
  by_contra! h
  have hiff : u ∈ C ↔ v ∈ C :=
    ⟨fun hu ↦ ComponentCompl.mem_of_adj u v hu h.2 huv,
      fun hv ↦ ComponentCompl.mem_of_adj v u hv h.1 huv.symm⟩
  classical exact hne (by simp only [Set.indicator_apply, SetLike.mem_coe, hiff])

/-- An infinite component of the complement of `K` contains an infinite component of the
complement of any larger finite set. -/
private lemma exists_infinite_hom_eq [G.LocallyFinite] [Fact G.Preconnected] {K : Set V}
    {L : Finset V} (h : K ⊆ L) (C : G.ComponentCompl K) (hC : (C : Set V).Infinite) :
    ∃ D : G.ComponentCompl (L : Set V), (D : Set V).Infinite ∧ D.hom h = C := by
  by_contra! hfin
  refine (hC.sdiff L.finite_toSet) (Set.Finite.subset (Set.finite_iUnion fun D ↦
    Set.finite_iUnion fun hD : D.hom h = C ↦ Set.not_infinite.1 fun hD' ↦ hfin D hD' hD) ?_)
  rintro v ⟨⟨vK, rfl⟩, vL⟩
  exact Set.mem_iUnion₂.2 ⟨G.componentComplMk vL, rfl, G.componentComplMk_mem vL⟩

/-- An almost constant function is constant, up to finitely many vertices, on each infinite
component of the complement of a finite set that realises the number of ends. -/
private lemma exists_eventually_eq [G.LocallyFinite] [Fact G.Preconnected] {n : ℕ}
    {K₀ : Finset V}
    (hK₀ : ENat.card {C : G.ComponentCompl (K₀ : Set V) // (C : Set V).Infinite} = n)
    (hle : ∀ L : Finset V,
      ENat.card {C : G.ComponentCompl (L : Set V) // (C : Set V).Infinite} ≤ n)
    {f : V → k} (hf : f ∈ G.almostConst k) (C : G.ComponentCompl (K₀ : Set V))
    (hC : (C : Set V).Infinite) :
    ∃ c : k, {v | v ∈ C ∧ f v ≠ c}.Finite := by
  classical
  -- `L` adds to `K₀` the endpoints of the edges across which `f` changes
  have hE : {p : V × V | G.Adj p.1 p.2 ∧ f p.1 ≠ f p.2}.Finite := hf
  let L : Finset V := K₀ ∪ (hE.image Prod.fst).toFinset ∪ (hE.image Prod.snd).toFinset
  have hKL : (K₀ : Set V) ⊆ L := fun v hv ↦ by simp [L, Finset.mem_coe.1 hv]
  have hconst : ∀ ⦃u v⦄, G.Adj u v → u ∉ (L : Set V) → f u = f v := by
    intro u v huv hu
    by_contra hne
    exact hu (by simp only [L, Finset.coe_union, Set.Finite.coe_toFinset]
                 exact Or.inl (Or.inr ⟨(u, v), ⟨huv, hne⟩, rfl⟩))
  -- `f` is constant on each component of the complement of `L`
  let g := ComponentCompl.lift (G := G) (K := (L : Set V)) (fun v _ ↦ f v)
    fun v _ hv _ hvw ↦ hconst hvw hv
  have hcomp : ∀ D : G.ComponentCompl (L : Set V), ∀ u ∈ D, ∀ v ∈ D, f u = f v := by
    rintro D u ⟨hu, rfl⟩ v ⟨hv, hD⟩
    calc f u = g (G.componentComplMk hu) := rfl
      _ = g (G.componentComplMk hv) := by rw [hD]
      _ = f v := rfl
  -- Each infinite component of the complement of `K₀` contains exactly one infinite component
  -- of the complement of `L`
  let φ : {D : G.ComponentCompl (L : Set V) // (D : Set V).Infinite} →
      {C : G.ComponentCompl (K₀ : Set V) // (C : Set V).Infinite} :=
    fun D ↦ ⟨D.val.hom hKL, D.val.hom_infinite hKL D.property⟩
  have hsurj : φ.Surjective := fun C ↦
    let ⟨D, hD, hDC⟩ := G.exists_infinite_hom_eq hKL C.val C.property
    ⟨⟨D, hD⟩, Subtype.ext hDC⟩
  have hcard := hle L
  rw [ENat.card_eq_coe_natCard, ← hK₀, ENat.card_eq_coe_natCard, Nat.cast_le] at hcard
  have hinj := (hsurj.bijective_of_nat_card_le hcard).1
  obtain ⟨D₀, hD₀⟩ := hsurj ⟨C, hC⟩
  obtain ⟨d₀, hd₀⟩ := D₀.val.nonempty
  -- Off `L`, the vertices of `C` where `f` differs from `f d₀` lie in finite components
  refine ⟨f d₀, (L.finite_toSet.union (Set.finite_iUnion fun D : G.ComponentCompl (L : Set V) ↦
    Set.finite_iUnion fun hD : (D : Set V).Finite ↦ hD)).subset ?_⟩
  rintro v ⟨hvC, hv⟩
  by_cases hvL : v ∈ (L : Set V)
  · exact Or.inl hvL
  refine Or.inr (Set.mem_iUnion₂.2 ⟨G.componentComplMk hvL, ?_, G.componentComplMk_mem hvL⟩)
  by_contra hinf
  have hD : (⟨G.componentComplMk hvL, hinf⟩ : {D : G.ComponentCompl (L : Set V) //
      (D : Set V).Infinite}) = D₀ := hinj <| by
    rw [hD₀]
    exact Subtype.ext ((ComponentCompl.hom_eq_iff_not_disjoint _ hKL _).2
      (Set.not_disjoint_iff.2 ⟨v, G.componentComplMk_mem hvL, hvC⟩))
  have hvD₀ : v ∈ D₀.val := by rw [← hD]; exact G.componentComplMk_mem hvL
  exact hv (hcomp D₀.val v hvD₀ d₀ hd₀)

/-- On a connected locally finite graph with `n` ends, the almost constant functions modulo the
finitely supported functions form a space of dimension `n`. This quotient is Geoghegan's
cohomology of the end in degree `0`.

[R. Geoghegan, *Topological Methods in Group Theory*][geoghegan2008], Proposition 13.4.11. -/
theorem finrank_almostConst_quotient [G.LocallyFinite] (hG : G.Connected) {n : ℕ}
    (hn : G.numEnds = n) :
    Module.finrank k (G.almostConst k ⧸
      (LinearMap.range (Finsupp.lcoeFun : (V →₀ k) →ₗ[k] V → k)).comap
        (G.almostConst k).subtype) = n := by
  classical
  have : Fact G.Preconnected := ⟨hG.preconnected⟩
  -- The supremum defining `numEnds` is attained at some finite set `K₀`
  have hle : ∀ L : Finset V,
      ENat.card {C : G.ComponentCompl (L : Set V) // (C : Set V).Infinite} ≤ n := fun L ↦
    hn ▸ le_iSup (fun K : Finset V ↦
      ENat.card {C : G.ComponentCompl (K : Set V) // (C : Set V).Infinite}) L
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : Finset V,
      ENat.card {C : G.ComponentCompl (K₀ : Set V) // (C : Set V).Infinite} = n := by
    by_contra! h
    cases n with
    | zero => exact h ∅ (nonpos_iff_eq_zero.1 (by simpa using hle ∅))
    | succ m =>
      have hm : G.numEnds ≤ m := iSup_le fun K ↦
        Order.le_of_lt_add_one (by simpa using (hle K).lt_of_ne (h K))
      rw [hn, Nat.cast_le] at hm
      omega
  set ι := {C : G.ComponentCompl (K₀ : Set V) // (C : Set V).Infinite}
  have : Fintype ι := Fintype.ofFinite ι
  have hι : Fintype.card ι = n := by
    rw [ENat.card_eq_coe_natCard, Nat.cast_inj, Nat.card_eq_fintype_card] at hK₀
    exact hK₀
  -- `ψ c` takes the value `c C` on each infinite component `C` of the complement of `K₀`
  let ψ : (ι → k) →ₗ[k] G.almostConst k := LinearMap.codRestrict (G.almostConst k)
    (Fintype.linearCombination k fun C : ι ↦ (C.val : Set V).indicator fun _ ↦ (1 : k))
    fun c ↦ by
      rw [Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ fun C _ ↦
        Submodule.smul_mem _ _ (G.indicator_mem_almostConst k K₀.finite_toSet C.val)
  have hψ : ∀ c (C : ι) v, v ∈ C.val → (ψ c : V → k) v = c C := by
    intro c C v hv
    simp only [ψ, LinearMap.codRestrict_apply, Fintype.linearCombination_apply,
      Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single C]
    · simp [Set.indicator_of_mem (show v ∈ (C.val : Set V) from hv)]
    · intro D _ hDC
      rw [Set.indicator_of_notMem, smul_zero]
      exact Set.disjoint_right.1
        (ComponentCompl.pairwise_disjoint fun h ↦ hDC (Subtype.ext h)) hv
    · simp
  -- `ψ` followed by the quotient map is bijective
  let Φ := (Submodule.mkQ ((LinearMap.range (Finsupp.lcoeFun : (V →₀ k) →ₗ[k] V → k)).comap
    (G.almostConst k).subtype)).comp ψ
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun c hc ↦ ?_
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap] at hc
    obtain ⟨g, hg⟩ := hc
    funext C
    by_contra hne
    refine C.property (g.support.finite_toSet.subset fun v hv ↦ ?_)
    rw [Finset.mem_coe, Finsupp.mem_support_iff, ← Finsupp.lcoeFun_apply (R := k), hg]
    exact (hψ c C v hv).trans_ne hne
  have hsurj : Function.Surjective Φ := by
    intro x
    obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    choose c hc using fun C : ι ↦ G.exists_eventually_eq k hK₀ hle hf C.val C.property
    refine ⟨c, ?_⟩
    have hfin : (Function.support fun v ↦ (ψ c : V → k) v - f v).Finite := by
      refine (K₀.finite_toSet.union ((Set.finite_iUnion fun D : G.ComponentCompl (K₀ : Set V) ↦
        Set.finite_iUnion fun hD : (D : Set V).Finite ↦ hD).union
        (Set.finite_iUnion fun C : ι ↦ hc C))).subset fun v hv ↦ ?_
      by_cases hvK : v ∈ (K₀ : Set V)
      · exact Or.inl hvK
      by_cases hD : (G.componentComplMk hvK : Set V).Finite
      · exact Or.inr (Or.inl (Set.mem_iUnion₂.2 ⟨_, hD, G.componentComplMk_mem hvK⟩))
      refine Or.inr (Or.inr (Set.mem_iUnion.2 ⟨⟨_, hD⟩, G.componentComplMk_mem hvK, ?_⟩))
      rw [← hψ c ⟨_, hD⟩ v (G.componentComplMk_mem hvK)]
      exact fun h ↦ hv (sub_eq_zero.2 h.symm)
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap]
    exact ⟨Finsupp.ofSupportFinite _ hfin, by
      rw [Finsupp.lcoeFun_apply, Finsupp.ofSupportFinite_coe]; rfl⟩
  rw [← (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).finrank_eq,
    Module.finrank_fintype_fun_eq_card, hι]

end SimpleGraph
