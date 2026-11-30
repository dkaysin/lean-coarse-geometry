/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# A connected graph with its graph metric

`SimpleGraph.WithDist G` is a copy of the vertex set of `G` that carries the graph distance of `G`
as an instance. For a connected graph the graph distance is a metric, so the notions of metric
spaces (quasi-isometries, coarse Lipschitz maps) apply to graphs.

## Main definitions

* `SimpleGraph.WithDist G`: the vertices of `G` with the graph distance, with the maps
  `toWithDist G : V → G.WithDist` and `ofWithDist : G.WithDist → V`.
* The metric space structure on `G.WithDist`, for `[Fact G.Connected]`.

## Main statements

* `SimpleGraph.WithDist.lipschitzWith_of_adj`: a map out of a connected graph that moves adjacent
  vertices by at most `K` is `K`-Lipschitz for the graph metric.

## Implementation notes

As `Group.Generators.WithWordMetric`, `WithDist G` is a one-field structure, not a type synonym,
so that the vertex type and `G.WithDist` are not identified by unfolding, and graphs on the same
vertex type give different metric spaces. Connectedness is an instance argument
`[Fact G.Connected]`, as `Fact G.Preconnected` is in Mathlib's ends of graphs: without it the
graph distance is `0` between vertices in different components, and the triangle inequality fails.
The metric and its lemmas are stated in `namespace Metric` with `_root_` names, so that `dist`
there is the distance of a metric space and not `SimpleGraph.dist`.

## Tags

graph metric, graph distance, path metric, connected graph
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-- The vertices of `G`, carrying the graph distance of `G` as their metric. -/
structure WithDist (G : SimpleGraph V) where
  /-- A vertex of `G`, as a point of `G.WithDist`. -/
  toWithDist (G) ::
  /-- A point of `G.WithDist`, as a vertex of `G`. -/
  ofWithDist : V

namespace WithDist

variable (G : SimpleGraph V)

@[simp]
lemma ofWithDist_toWithDist (v : V) : ofWithDist (toWithDist G v) = v := rfl

@[simp]
lemma toWithDist_ofWithDist (x : G.WithDist) : toWithDist G (ofWithDist x) = x := rfl

/-- The bijection between `G.WithDist` and the vertices of `G`. -/
def equiv : G.WithDist ≃ V where
  toFun := ofWithDist
  invFun := toWithDist G
  left_inv _ := rfl
  right_inv _ := rfl

end WithDist

end SimpleGraph

namespace Metric

open SimpleGraph.WithDist

variable {V : Type*} (G : SimpleGraph V) [hG : Fact G.Connected]

noncomputable instance _root_.SimpleGraph.WithDist.instMetricSpace : MetricSpace G.WithDist where
  dist x y := G.dist x.ofWithDist y.ofWithDist
  dist_self _ := by simp
  dist_comm _ _ := by rw [SimpleGraph.dist_comm]
  dist_triangle _ _ _ := by exact_mod_cast hG.out.dist_triangle
  eq_of_dist_eq_zero {x y} h := by
    have h' : G.dist x.ofWithDist y.ofWithDist = 0 := by exact_mod_cast h
    rw [← toWithDist_ofWithDist G x, ← toWithDist_ofWithDist G y,
      hG.out.dist_eq_zero_iff.1 h']

theorem _root_.SimpleGraph.WithDist.dist_eq (x y : G.WithDist) :
    dist x y = G.dist x.ofWithDist y.ofWithDist := rfl

@[simp]
theorem _root_.SimpleGraph.WithDist.dist_toWithDist (u v : V) :
    dist (toWithDist G u) (toWithDist G v) = G.dist u v := rfl

/-- A map out of a connected graph that moves adjacent vertices by at most `K` is `K`-Lipschitz
for the graph metric. -/
theorem _root_.SimpleGraph.WithDist.lipschitzWith_of_adj {X : Type*} [PseudoMetricSpace X]
    {φ : V → X} {K : NNReal} (hφ : ∀ u v, G.Adj u v → dist (φ u) (φ v) ≤ (K : ℝ)) :
    LipschitzWith K (φ ∘ ofWithDist : G.WithDist → X) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ hG.out.dist_le_mul_dist hφ x.ofWithDist y.ofWithDist

end Metric
