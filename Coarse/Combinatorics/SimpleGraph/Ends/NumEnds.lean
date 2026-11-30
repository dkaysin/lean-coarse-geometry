/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Ends.Properties
public import Coarse.Combinatorics.SimpleGraph.WithDist
public import Coarse.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The number of ends of a graph

The number of ends of a simple graph is the supremum, over finite sets `K` of vertices, of the
number of infinite components of the complement of `K`. For a preconnected locally finite graph
it is the number of Mathlib's ends `SimpleGraph.end`. Connected locally finite graphs whose graph
metrics are quasi-isometric have the same number of ends.

## Main definitions

* `SimpleGraph.numEnds G`: the number of ends of `G`, in `ℕ∞`.

## Main statements

* `SimpleGraph.numEnds_eq_card_end`: for a preconnected locally finite graph, the number of ends
  is the number of Mathlib's ends.
* `SimpleGraph.numEnds_eq_of_isQuasiIsometry`: invariance of the number of ends under
  quasi-isometries of the graph metrics.
* `SimpleGraph.Iso.numEnds_eq`: isomorphic graphs have the same number of ends.

## Implementation notes

The number of ends is Druțu–Kapovich's number of ends of a space, for graphs: finite sets of
vertices play the role of compact sets, and infinite components that of unbounded ones. It takes
values in `ℕ∞`.

## References

* [C. Druțu, M. Kapovich, *Geometric Group Theory*][drutu2018], Section 9.1
* [R. Geoghegan, *Topological Methods in Group Theory*][geoghegan2008], Section 13.4
* [C. Löh, *Geometric Group Theory: An Introduction*][loeh2017], Section 8.2

## Tags

ends of a graph, number of ends
-/

@[expose] public section

open scoped NNReal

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

/-- An infinite component of the complement of `K` contains an infinite component of the
complement of any larger finite set. -/
theorem exists_infinite_hom_eq [G.LocallyFinite] [Fact G.Preconnected] {K : Set V}
    {L : Finset V} (h : K ⊆ L) (C : G.ComponentCompl K) (hC : (C : Set V).Infinite) :
    ∃ D : G.ComponentCompl (L : Set V), (D : Set V).Infinite ∧ D.hom h = C := by
  by_contra! hfin
  refine (hC.sdiff L.finite_toSet) (Set.Finite.subset (Set.finite_iUnion fun D ↦
    Set.finite_iUnion fun hD : D.hom h = C ↦ Set.not_infinite.1 fun hD' ↦ hfin D hD' hD) ?_)
  rintro v ⟨⟨vK, rfl⟩, vL⟩
  exact Set.mem_iUnion₂.2 ⟨G.componentComplMk vL, rfl, G.componentComplMk_mem vL⟩

/-- In a connected locally finite graph, the vertices within distance `r` of the image of a finite
set form a finite set. -/
private lemma exists_finset_dist_le {X : Type*} [G.LocallyFinite] (hG : G.Preconnected)
    (A : Finset X) (f : X → V) (r : ℕ) :
    ∃ B : Finset V, ∀ v, v ∈ B ↔ ∃ a ∈ A, G.dist (f a) v ≤ r := by
  have hB : {v | ∃ a ∈ A, G.dist (f a) v ≤ r}.Finite :=
    (A.finite_toSet.biUnion fun a _ ↦ Preconnected.finite_setOf_dist_le G hG (f a) r).subset
      fun v ⟨a, ha, hv⟩ ↦ Set.mem_biUnion ha hv
  exact ⟨hB.toFinset, fun v ↦ hB.mem_toFinset⟩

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
    (hH : H.Preconnected) (hf : ∀ ⦃x y⦄, G.Adj x y → H.dist (f x) (f y) ≤ C) {A : Set V}
    {B : Set W} (hAB : ∀ ⦃x⦄, x ∉ A → ∀ ⦃w⦄, H.dist (f x) w ≤ C → w ∉ B) :
    ∃ Φ : G.ComponentCompl A → H.ComponentCompl B, ∀ D : G.ComponentCompl A, ∀ x ∈ D,
      f x ∈ Φ D := by
  classical
  refine ⟨ComponentCompl.lift (fun x hx ↦ H.componentComplMk (hAB hx (w := f x) (by simp)))
    fun x y hx hy hxy ↦ ?_, ?_⟩
  · obtain ⟨p, hp⟩ := (hH (f x) (f y)).exists_walk_length_eq_dist
    exact componentComplMk_eq_of_walk H p fun w hw ↦ hAB hx <|
      (dist_le (p.takeUntil w hw)).trans <| (p.length_takeUntil_le_length hw).trans (hp ▸ hf hxy)
  · rintro D x ⟨hx, rfl⟩
    exact H.componentComplMk_mem _

/-- One half of `numEnds_eq_of_isQuasiIsometry`, for maps of vertices. -/
private lemma numEnds_le_of_coarse {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (hG : G.Preconnected) (hH : H.Preconnected) {f : V → W} {g : W → V} {C A : ℕ}
    (hf : ∀ x y, H.dist (f x) (f y) ≤ C * G.dist x y + C)
    (hg : ∀ x y, G.dist (g x) (g y) ≤ C * H.dist x y + C)
    (hgf : ∀ x, G.dist (g (f x)) x ≤ A) (hfg : ∀ y, H.dist (f (g y)) y ≤ A) :
    G.numEnds ≤ H.numEnds := by
  classical
  have : Fact G.Preconnected := ⟨hG⟩
  refine iSup_le fun K ↦ ?_
  -- Adjacent vertices go at most `2 * C` apart, and points `2 * C` apart at most `M + C` apart
  have hf₁ : ∀ ⦃x y⦄, G.Adj x y → H.dist (f x) (f y) ≤ 2 * C := fun x y h ↦ by
    have := hf x y
    rw [dist_eq_one_iff_adj.2 h] at this
    omega
  have hg₁ : ∀ ⦃x y⦄, H.Adj x y → G.dist (g x) (g y) ≤ 2 * C := fun x y h ↦ by
    have := hg x y
    rw [dist_eq_one_iff_adj.2 h] at this
    omega
  obtain ⟨M, hM⟩ : ∃ M, M = C * (2 * C) := ⟨_, rfl⟩
  have hf₂ : ∀ ⦃x y⦄, G.dist x y ≤ 2 * C → H.dist (f x) (f y) ≤ M + C := fun x y h ↦
    (hf x y).trans (hM ▸ Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
  have hg₂ : ∀ ⦃x y⦄, H.dist x y ≤ 2 * C → G.dist (g x) (g y) ≤ M + C := fun x y h ↦
    (hg x y).trans (hM ▸ Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
  -- `L`: the vertices of `H` within `R` of `f '' K`; `K₁`: those of `G` within `R` of `g '' L`
  obtain ⟨L, hL⟩ := exists_finset_dist_le H hH K f (M + C + 2 * A)
  obtain ⟨K₁, hK₁⟩ := exists_finset_dist_le G hG L g (M + C + 2 * A)
  -- `K₁` contains the `A`-neighbourhood of `K`
  have hK : ∀ ⦃k x⦄, k ∈ K → G.dist k x ≤ A → x ∈ K₁ := fun k x hk hx ↦
    (hK₁ x).2 ⟨f k, (hL _).2 ⟨k, hk, by simp⟩, by
      have := (hG (g (f k)) k).dist_triangle_left x
      have := hgf k
      omega⟩
  have hKK₁ : (K : Set V) ⊆ K₁ := fun k hk ↦ hK hk (by simp)
  -- Components of `G - K₁` map to components of `H - L`
  obtain ⟨Φ₁, hΦ₁⟩ := exists_componentCompl_map G hH hf₁ (A := (K₁ : Set V))
    (B := (L : Set W))
    fun x hx w hw hwL ↦ hx <| (hK₁ x).2 ⟨w, hwL, by
      have := (hG (g w) (g (f x))).dist_triangle_left x
      have := hg₂ (H.dist_comm ▸ hw)
      have := hgf x
      omega⟩
  -- Components of `H - L` map to components of `G - K`
  obtain ⟨Φ₂, hΦ₂⟩ := exists_componentCompl_map H hG hg₁ (A := (L : Set W))
    (B := (K : Set V))
    fun w hw v hv hvK ↦ hw <| (hL w).2 ⟨v, hvK, by
      have := (hH (f v) (f (g w))).dist_triangle_left w
      have := hf₂ (G.dist_comm ▸ hv)
      have := hfg w
      omega⟩
  -- For `x` outside `K₁`, a shortest walk from `x` to `g (f x)` avoids `K`
  have key : ∀ D : G.ComponentCompl K₁, Φ₂ (Φ₁ D) = D.hom hKK₁ := fun D ↦ by
    obtain ⟨x, hx⟩ := D.nonempty
    obtain ⟨p, hp⟩ := (hG x (g (f x))).exists_walk_length_eq_dist
    have hpK : ∀ w ∈ p.support, w ∉ (K : Set V) := fun w hw hwK ↦
      ComponentCompl.notMem_of_mem hx <| hK hwK <| G.dist_comm ▸
        ((dist_le (p.takeUntil w hw)).trans <| (p.length_takeUntil_le_length hw).trans <|
          hp ▸ G.dist_comm ▸ hgf x)
    refine ComponentCompl.eq_of_mem G (hΦ₂ _ _ (hΦ₁ _ _ hx)) ?_
    rw [ComponentCompl.eq_of_mem G (D.subset_hom hKK₁ hx) (G.componentComplMk_mem
      (hpK x p.start_mem_support)), componentComplMk_eq_of_walk G p hpK]
    exact G.componentComplMk_mem _
  -- `f` has finite fibres, so it maps infinite sets to infinite sets
  have himg : ∀ S : Set V, S.Infinite → (f '' S).Infinite := fun S hS hfin ↦
    hS ((hfin.biUnion fun w _ ↦ Preconnected.finite_setOf_dist_le G hG (g w) A).subset
      fun x hx ↦ Set.mem_biUnion (Set.mem_image_of_mem f hx) (hgf x))
  -- Each infinite component of `G - K` contains an infinite component of `G - K₁`, which gives
  -- an injection of infinite components
  let Ψ : {C' : G.ComponentCompl K // (C' : Set V).Infinite} →
      {E : H.ComponentCompl L // (E : Set W).Infinite} := fun C' ↦
    ⟨Φ₁ (G.exists_infinite_hom_eq hKK₁ C'.val C'.property).choose,
      (himg _ (G.exists_infinite_hom_eq hKK₁ C'.val C'.property).choose_spec.1).mono
        (Set.image_subset_iff.2 fun x hx ↦ hΦ₁ _ _ hx)⟩
  have hΨ : ∀ C', Φ₂ (Ψ C').val = C'.val := fun C' ↦
    (key _).trans (G.exists_infinite_hom_eq hKK₁ C'.val C'.property).choose_spec.2
  refine le_iSup_of_le L <| ENat.card_le_card_of_injective (f := Ψ) fun C₁ C₂ h ↦
    Subtype.ext ?_
  rw [← hΨ C₁, ← hΨ C₂, h]

open WithDist in
/-- Preconnected locally finite graphs whose graph metrics are quasi-isometric have the same number
of ends.

[C. Druțu, M. Kapovich, *Geometric Group Theory*][drutu2018], Lemma 9.5, for graphs. -/
theorem numEnds_eq_of_isQuasiIsometry {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    [Fact G.Preconnected] [Fact H.Preconnected] {f : G.WithDist → H.WithDist}
    (hf : Metric.IsQuasiIsometry f) : G.numEnds = H.numEnds := by
  obtain ⟨⟨c, b, hfq⟩, g, ⟨c', b', hgq⟩, hgf, hfg⟩ := hf
  -- Natural constants for the bounds of `f` and `g`, and a common bound for both
  obtain ⟨C₁, h₁⟩ := hfq.coarseLipschitzWith.exists_graphDist_le
  obtain ⟨C₂, h₂⟩ := hgq.coarseLipschitzWith.exists_graphDist_le
  obtain ⟨A₁, h₃⟩ := hgf.exists_graphDist_le
  obtain ⟨A₂, h₄⟩ := hfg.exists_graphDist_le
  have hC (C' : ℕ) (hC' : C' ≤ max C₁ C₂) (d : ℕ) : C' * d + C' ≤ max C₁ C₂ * d + max C₁ C₂ :=
    Nat.add_le_add (Nat.mul_le_mul_right _ hC') hC'
  exact le_antisymm
    (numEnds_le_of_coarse G Fact.out Fact.out (C := max C₁ C₂) (A := max A₁ A₂)
      (fun x y ↦ (h₁ x y).trans (hC _ (le_max_left _ _) _))
      (fun x y ↦ (h₂ x y).trans (hC _ (le_max_right _ _) _))
      (fun x ↦ (h₃ (toWithDist G x)).trans (le_max_left _ _))
      (fun y ↦ (h₄ (toWithDist H y)).trans (le_max_right _ _)))
    (numEnds_le_of_coarse H Fact.out Fact.out (C := max C₁ C₂) (A := max A₁ A₂)
      (fun x y ↦ (h₂ x y).trans (hC _ (le_max_right _ _) _))
      (fun x y ↦ (h₁ x y).trans (hC _ (le_max_left _ _) _))
      (fun y ↦ (h₄ (toWithDist H y)).trans (le_max_right _ _))
      (fun x ↦ (h₃ (toWithDist G x)).trans (le_max_left _ _)))

/-- Isomorphic preconnected locally finite graphs have the same number of ends. -/
theorem Iso.numEnds_eq {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    [Fact G.Preconnected] [Fact H.Preconnected] (e : G ≃g H) : G.numEnds = H.numEnds :=
  numEnds_eq_of_isQuasiIsometry G (e.isometry_withDist.isQuasiIsometry fun y ↦
    ⟨WithDist.toWithDist G (e.symm y.ofWithDist), by simp⟩)

end SimpleGraph
