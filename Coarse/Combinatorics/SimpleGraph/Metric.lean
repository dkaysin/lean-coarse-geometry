/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Graph distance: shortest walks, Lipschitz bounds and finite balls

A walk whose length is the distance between its endpoints is shortest between any two of its
vertices. A map that moves adjacent vertices by at most `K` moves the endpoints of a walk by at
most `K` times its length, and so any two vertices joined by a walk by at most `K` times their
distance (the chain principle). In a preconnected locally finite graph, balls are finite.

## Main statements

* `SimpleGraph.Walk.dist_getVert_of_length_eq_dist`: along a walk `p` of length `G.dist u v`, the
  vertices at positions `i ≤ j` are at distance `j - i`.
* `SimpleGraph.Walk.dist_le_mul_length`: a map moving adjacent vertices by at most `K` moves the
  endpoints of a walk by at most `K` times its length.
* `SimpleGraph.Reachable.dist_le_mul_dist`: such a map moves two vertices joined by a walk by at
  most `K` times their distance.
* `SimpleGraph.Preconnected.finite_setOf_dist_le`: in a preconnected locally finite graph, balls
  are finite.

## Implementation notes

The bounds for maps into a pseudometric space are stated in `namespace Metric` with `_root_`
names, so that `dist` there is the distance of the target and not `SimpleGraph.dist`.

## Tags

graph distance, shortest walk, geodesic walk, chain principle, locally finite graph
-/

@[expose] public section

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- Along a walk `p` of length `G.dist u v`, the vertices at positions `i ≤ j ≤ p.length` are at
distance `j - i`. -/
theorem dist_getVert_of_length_eq_dist {p : G.Walk u v} (hp : p.length = G.dist u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) : G.dist (p.getVert i) (p.getVert j) = j - i := by
  -- The subwalk from position `i` to position `j` is again a shortest walk.
  have h := length_eq_dist_of_subwalk hp ((isSubwalk_take (p.drop i) (j - i)).trans
    (isSubwalk_drop p i))
  rw [take_length, drop_length, drop_getVert, Nat.add_sub_cancel' hij] at h
  omega

end SimpleGraph.Walk

namespace Metric

/-- If `φ` moves adjacent vertices of `G` by at most `K`, then it moves the endpoints of a walk
by at most `K` times the length of the walk. -/
theorem _root_.SimpleGraph.Walk.dist_le_mul_length {V X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph V} {φ : V → X} {K : ℝ} (hφ : ∀ u v, G.Adj u v → dist (φ u) (φ v) ≤ K)
    {u v : V} (p : G.Walk u v) : dist (φ u) (φ v) ≤ K * p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    grw [dist_triangle _ (φ _), hφ _ _ h, ih]
    rw [SimpleGraph.Walk.length_cons, Nat.cast_succ]
    linarith

/-- If `φ` moves adjacent vertices of `G` by at most `K`, then it moves the vertices at positions
`i ≤ j ≤ p.length` of a walk `p` by at most `K * (j - i)`. -/
theorem _root_.SimpleGraph.Walk.dist_getVert_le_mul {V X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph V} {φ : V → X} {K : ℝ} (hφ : ∀ u v, G.Adj u v → dist (φ u) (φ v) ≤ K)
    {u v : V} (p : G.Walk u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    dist (φ (p.getVert i)) (φ (p.getVert j)) ≤ K * (j - i : ℕ) := by
  -- Apply `dist_le_mul_length` to the subwalk from position `i` to position `j`.
  have h := ((p.drop i).take (j - i)).dist_le_mul_length hφ
  rwa [SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length,
    SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' hij,
    min_eq_left (by omega)] at h

/-- A map that moves adjacent vertices by at most `K` moves two vertices joined by a walk by at
most `K` times their distance. -/
theorem _root_.SimpleGraph.Reachable.dist_le_mul_dist {V X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph V} {u v : V} (huv : G.Reachable u v) {φ : V → X} {K : ℝ}
    (hφ : ∀ u v, G.Adj u v → dist (φ u) (φ v) ≤ K) :
    dist (φ u) (φ v) ≤ K * G.dist u v := by
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  rw [← hp]
  exact p.dist_le_mul_length hφ

end Metric

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- In a preconnected locally finite graph, balls are finite. -/
theorem Preconnected.finite_setOf_dist_le [G.LocallyFinite] (hG : G.Preconnected) (u : V)
    (r : ℕ) :
    {v | G.dist u v ≤ r}.Finite := by
  suffices h : ∀ r : ℕ, {v | ∃ p : G.Walk v u, p.length ≤ r}.Finite by
    refine (h r).subset fun v hv ↦ ?_
    obtain ⟨p, hp⟩ := (hG v u).exists_walk_length_eq_dist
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

end SimpleGraph
