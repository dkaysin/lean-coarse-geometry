/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Combinatorics.SimpleGraph.WithDist
public import Coarse.Geometry.Group.CayleySimpleGraph
public import Coarse.Geometry.Group.WithWordMetric

/-!
# The word metric is the graph metric of the Cayley graph

The Cayley graph of a generating family is connected, and its graph metric is the word metric: the
identity of the group is an isometry from `P.WithWordMetric` to `P.cayleySimpleGraph.WithDist`.

## Main statements

* `Group.Generators.connected_cayleySimpleGraph`: the Cayley graph of a generating family is
  connected.
* `Group.Generators.isometry_toWithDist_cayleySimpleGraph`: the identity of the group is an
  isometry from the word metric to the graph metric of the Cayley graph.

## Tags

Cayley graph, word metric, graph metric, isometry
-/

@[expose] public section

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι)

/-- The Cayley graph of a generating family is connected. -/
theorem connected_cayleySimpleGraph : P.cayleySimpleGraph.Connected := by
  refine ⟨fun g h ↦ ?_⟩
  -- A word for `g⁻¹ * h` gives a walk from `g` to `h`.
  obtain ⟨l, hl⟩ := P.wordProd_surjective (g⁻¹ * h)
  obtain ⟨p, -⟩ := P.exists_walk_of_word g l
  exact ⟨p.copy rfl (by rw [hl, mul_inv_cancel_left])⟩

instance : Fact P.cayleySimpleGraph.Connected := ⟨P.connected_cayleySimpleGraph⟩

/-- The word metric of `P` is the graph metric of its Cayley graph: the identity of the group is
an isometry from `P.WithWordMetric` to `P.cayleySimpleGraph.WithDist`. -/
theorem isometry_toWithDist_cayleySimpleGraph :
    Isometry fun x : P.WithWordMetric ↦
      SimpleGraph.WithDist.toWithDist P.cayleySimpleGraph x.ofWordMetric :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [SimpleGraph.WithDist.dist_toWithDist, dist_cayleySimpleGraph, WithWordMetric.dist_eq]

end Group.Generators
