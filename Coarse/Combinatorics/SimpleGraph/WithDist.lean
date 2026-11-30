/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Combinatorics.SimpleGraph.Metric
public import Coarse.Topology.MetricSpace.CoarselyGeodesic
public import Coarse.Topology.MetricSpace.FiniteDistance
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# A connected graph with its graph metric

`SimpleGraph.WithDist G` is a copy of the vertex set of `G` that carries the graph distance of `G`
as an instance. For a connected graph the graph distance is a metric, so the notions of metric
spaces (quasi-isometries, coarse Lipschitz maps) apply to graphs.

## Main definitions

* `SimpleGraph.WithDist G`: the vertices of `G` with the graph distance, with the maps
  `toWithDist G : V → G.WithDist` and `ofWithDist : G.WithDist → V`.
* The metric space structure on `G.WithDist`, for `[Fact G.Preconnected]`.

## Main statements

* `SimpleGraph.WithDist.isCoarselyGeodesicSpaceWith`: the graph metric is `(1, 1, 0)`-coarsely
  geodesic.
* `SimpleGraph.Iso.isometry_withDist`: an isomorphism of graphs is an isometry of their graph
  metrics.
* `Metric.CoarseLipschitzWith.exists_graphDist_le`, `Metric.HasFiniteDist.exists_graphDist_le`:
  coarse Lipschitz bounds and finite distances of graph metrics, with natural constants.
* `SimpleGraph.WithDist.lipschitzWith_of_adj`: a map out of a preconnected graph that moves adjacent
  vertices by at most `K` is `K`-Lipschitz for the graph metric.

## Implementation notes

As `Group.Generators.WithWordMetric`, `WithDist G` is a one-field structure, not a type synonym,
so that the vertex type and `G.WithDist` are not identified by unfolding, and graphs on the same
vertex type give different metric spaces. Preconnectedness is an instance argument
`[Fact G.Preconnected]`, the form Mathlib's ends of graphs use: without it the graph distance is
`0` between vertices in different components, and the triangle inequality fails.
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

variable {V : Type*} (G : SimpleGraph V) [hG : Fact G.Preconnected]

noncomputable instance _root_.SimpleGraph.WithDist.instMetricSpace : MetricSpace G.WithDist where
  dist x y := G.dist x.ofWithDist y.ofWithDist
  dist_self _ := by simp
  dist_comm _ _ := by rw [SimpleGraph.dist_comm]
  dist_triangle x y z := by
    exact_mod_cast (hG.out x.ofWithDist y.ofWithDist).dist_triangle_left z.ofWithDist
  eq_of_dist_eq_zero {x y} h := by
    have h' : G.dist x.ofWithDist y.ofWithDist = 0 := by exact_mod_cast h
    rw [← toWithDist_ofWithDist G x, ← toWithDist_ofWithDist G y,
      (hG.out x.ofWithDist y.ofWithDist).dist_eq_zero_iff.1 h']

theorem _root_.SimpleGraph.WithDist.dist_eq (x y : G.WithDist) :
    dist x y = G.dist x.ofWithDist y.ofWithDist := rfl

@[simp]
theorem _root_.SimpleGraph.WithDist.dist_toWithDist (u v : V) :
    dist (toWithDist G u) (toWithDist G v) = G.dist u v := rfl

/-- A map out of a preconnected graph that moves adjacent vertices by at most `K` is `K`-Lipschitz
for the graph metric. -/
theorem _root_.SimpleGraph.WithDist.lipschitzWith_of_adj {X : Type*} [PseudoMetricSpace X]
    {φ : G.WithDist → X} {K : NNReal}
    (hφ : ∀ u v, G.Adj u v → dist (φ (toWithDist G u)) (φ (toWithDist G v)) ≤ K) :
    LipschitzWith K φ :=
  LipschitzWith.of_dist_le_mul fun x y ↦
    (hG.out x.ofWithDist y.ofWithDist).dist_le_mul_dist (φ := φ ∘ toWithDist G) hφ

/-- A preconnected graph is `(1, 1, 0)`-coarsely geodesic for its graph metric: a shortest walk is
a `1`-chain. -/
theorem _root_.SimpleGraph.WithDist.isCoarselyGeodesicSpaceWith :
    IsCoarselyGeodesicSpaceWith G.WithDist 1 1 0 := by
  -- Adjacent vertices are at distance `1`, so the edges of `G` are edges of the Rips graph.
  let φ : G →g ripsGraph G.WithDist 1 := ⟨toWithDist G, fun {u v} h ↦
    ⟨fun e ↦ h.ne (congrArg ofWithDist e), by simp [(SimpleGraph.dist_eq_one_iff_adj).2 h]⟩⟩
  refine isCoarselyGeodesicSpaceWith_iff.2 fun x y ↦ ?_
  obtain ⟨p, hp⟩ := (hG.out x.ofWithDist y.ofWithDist).exists_walk_length_eq_dist
  refine ⟨p.map φ, ?_⟩
  rw [SimpleGraph.Walk.length_map, hp, SimpleGraph.WithDist.dist_eq]
  simp

instance : IsCoarselyGeodesicSpace G.WithDist :=
  (SimpleGraph.WithDist.isCoarselyGeodesicSpaceWith G).isCoarselyGeodesicSpace

/-- A coarse Lipschitz map of graph metrics moves vertices by at most `N` times their distance plus
`N`, for some natural number `N`. -/
theorem CoarseLipschitzWith.exists_graphDist_le {W : Type*} {H : SimpleGraph W}
    [Fact H.Preconnected] {L C : NNReal} {f : G.WithDist → H.WithDist}
    (hf : CoarseLipschitzWith L C f) :
    ∃ N : ℕ, ∀ x y : V, H.dist (f (toWithDist G x)).ofWithDist (f (toWithDist G y)).ofWithDist ≤
      N * G.dist x y + N := by
  set N := ⌈(L + C : ℝ)⌉₊
  refine ⟨N, fun x y ↦ ?_⟩
  have hL : (L : ℝ) ≤ N := (le_add_of_nonneg_right C.coe_nonneg).trans (Nat.le_ceil _)
  have hC : (C : ℝ) ≤ N := (le_add_of_nonneg_left L.coe_nonneg).trans (Nat.le_ceil _)
  have h := hf.dist_le (toWithDist G x) (toWithDist G y)
  rw [dist_toWithDist, SimpleGraph.WithDist.dist_eq] at h
  have h' : (H.dist (f (toWithDist G x)).ofWithDist (f (toWithDist G y)).ofWithDist : ℝ) ≤
      N * G.dist x y + N :=
    h.trans (add_le_add (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)) hC)
  exact_mod_cast h'

/-- Maps into a graph metric at finite distance move each point by at most `N`, for some natural
number `N`. -/
theorem HasFiniteDist.exists_graphDist_le {ι : Type*} {k k' : ι → G.WithDist}
    (h : HasFiniteDist k k') : ∃ N : ℕ, ∀ i, G.dist (k i).ofWithDist (k' i).ofWithDist ≤ N := by
  obtain ⟨c, hc⟩ := h
  refine ⟨⌈(c : ℝ)⌉₊, fun i ↦ ?_⟩
  have h := (hc i).trans (Nat.le_ceil _)
  rw [SimpleGraph.WithDist.dist_eq] at h
  exact_mod_cast h

/-- An isomorphism of preconnected graphs is an isometry of their graph metrics. -/
theorem _root_.SimpleGraph.Iso.isometry_withDist {W : Type*} {H : SimpleGraph W}
    [Fact H.Preconnected] (e : G ≃g H) :
    Isometry fun x : G.WithDist ↦ toWithDist H (e x.ofWithDist) :=
  Isometry.of_dist_eq fun x y ↦ by rw [dist_toWithDist, e.dist_eq]; rfl

end Metric
