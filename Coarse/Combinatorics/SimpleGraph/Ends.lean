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

/-- For a preconnected locally finite graph, the number of ends is the number of Mathlib's ends.

[C. Druțu, M. Kapovich, *Geometric Group Theory*][drutu2018], Exercise 9.16, for graphs;
[R. Geoghegan, *Topological Methods in Group Theory*][geoghegan2008], Propositions 13.4.7 and
13.4.8. -/
theorem numEnds_eq_card_end [G.LocallyFinite] [Fact G.Preconnected] :
    G.numEnds = ENat.card G.end := by
  sorry

/-- Connected locally finite graphs related by a bijection that moves adjacent vertices a bounded
distance, in both directions, have the same number of ends.

[C. Druțu, M. Kapovich, *Geometric Group Theory*][drutu2018], Lemma 9.5, for such bijections of
graphs; [C. Löh, *Geometric Group Theory*][loeh2017], Proposition 8.2.8. -/
theorem numEnds_eq_of_equiv {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (hG : G.Connected) (hH : H.Connected) (e : V ≃ W) {C : ℕ}
    (h₁ : ∀ ⦃x y⦄, G.Adj x y → H.dist (e x) (e y) ≤ C)
    (h₂ : ∀ ⦃x y⦄, H.Adj x y → G.dist (e.symm x) (e.symm y) ≤ C) :
    G.numEnds = H.numEnds := by
  sorry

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

/-- On a connected locally finite graph with `n` ends, the almost constant functions modulo the
finitely supported functions form a space of dimension `n`. This quotient is Geoghegan's
cohomology of the end in degree `0`.

[R. Geoghegan, *Topological Methods in Group Theory*][geoghegan2008], Proposition 13.4.11. -/
theorem finrank_almostConst_quotient [G.LocallyFinite] (hG : G.Connected) {n : ℕ}
    (hn : G.numEnds = n) :
    Module.finrank k (G.almostConst k ⧸
      (LinearMap.range (Finsupp.lcoeFun : (V →₀ k) →ₗ[k] V → k)).comap
        (G.almostConst k).subtype) = n := by
  sorry

end SimpleGraph
