/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Topology.MetricSpace.Geodesic
public import Coarse.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The geometric realisation of a graph

The geometric realisation `G.Realization` of a simple graph `G` is the space obtained from a copy
of `[0, 1]` for each edge by gluing its endpoints to the two vertices of the edge, with the length
of a shortest path as the distance. For a preconnected graph it is a geodesic metric space that
contains the vertices isometrically, for the graph distance, and `1 / 2`-densely.

## Main definitions

* `SimpleGraph.Realization G`: the points of the geometric realisation of `G`.
* `SimpleGraph.Realization.vertex G v`: the vertex `v` as a point of the realisation.
* The metric space structure on `G.Realization`, for `[Fact G.Preconnected]`.

## Main statements

* `SimpleGraph.Realization.dist_vertex`: the vertex map preserves distances.
* `SimpleGraph.Realization.quasiDenseRange_vertex`: the vertex map has quasi-dense range.
* `SimpleGraph.Realization.isGeodesicSpace`: the realisation is a geodesic space.

## Implementation notes

A point is represented by a vertex, or by a dart `d` and a parameter `t ∈ (0, 1)`, standing for
the point of the edge of `d` at distance `t` from `d.fst`. The two darts of an edge represent the
same points, so the points are the quotient by `(d, t) ∼ (d.symm, 1 - t)`. Vertices are a
summand of their own, so no endpoint is identified with a vertex.

The distance is given by an explicit formula for unit edges, not as an infimum over paths: two
points of one edge are at the distance of their parameters, and otherwise a shortest path leaves
the edge of the first point through an endpoint, follows a shortest walk in `G`, and enters the
edge of the second point through an endpoint. Preconnectedness is an instance argument
`[Fact G.Preconnected]`, as for `SimpleGraph.WithDist`.

## References

* [M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*][bridson1999],
  Definition I.1.9

## Tags

geometric realisation, metric graph, graph metric, geodesic space
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

namespace Realization

/-- A representative of a point of the geometric realisation of `G`: a vertex, or a dart `d` with
a parameter `t ∈ (0, 1)`, standing for the point of the edge of `d` at distance `t` from
`d.fst`. -/
abbrev Rep := V ⊕ (G.Dart × Set.Ioo (0 : ℝ) 1)

/-- The parameter of a point of an edge, read from the other endpoint. -/
def flipParam (t : Set.Ioo (0 : ℝ) 1) : Set.Ioo (0 : ℝ) 1 :=
  ⟨1 - t, sub_pos.2 t.property.2, sub_lt_self 1 t.property.1⟩

@[simp]
theorem coe_flipParam (t : Set.Ioo (0 : ℝ) 1) : (flipParam t : ℝ) = 1 - t := rfl

/-- Two representatives of the same point of an edge, read from its two endpoints. -/
inductive Rel : Rep G → Rep G → Prop
  | flip (d : G.Dart) (t : Set.Ioo (0 : ℝ) 1) : Rel (.inr (d, t)) (.inr (d.symm, flipParam t))

/-- The distance from the point represented by `p` to the vertex `v`. -/
noncomputable def distVertex : Rep G → V → ℝ
  | .inl u, v => G.dist u v
  | .inr (d, t), v => min (t + G.dist d.fst v) (1 - t + G.dist d.snd v)

open Classical in
/-- The distance between the points represented by `p` and `q`. -/
noncomputable def repDist : Rep G → Rep G → ℝ
  | p, .inl v => distVertex G p v
  | .inl u, .inr (d, s) => min (G.dist u d.fst + s) (G.dist u d.snd + (1 - s))
  | .inr (d, t), .inr (d', s) =>
    if d' = d then |(t : ℝ) - s|
    else if d' = d.symm then |1 - t - s|
    else min (distVertex G (.inr (d, t)) d'.fst + s)
      (distVertex G (.inr (d, t)) d'.snd + (1 - s))

variable {G}

private theorem dart_snd_symm (d : G.Dart) : d.symm.snd = d.fst := rfl

theorem distVertex_flip (d : G.Dart) (t : Set.Ioo (0 : ℝ) 1) (v : V) :
    distVertex G (.inr (d.symm, flipParam t)) v = distVertex G (.inr (d, t)) v := by
  simp only [distVertex, coe_flipParam, Dart.fst_symm, dart_snd_symm, sub_sub_cancel]
  exact min_comm _ _

theorem distVertex_inr_pos (d : G.Dart) (t : Set.Ioo (0 : ℝ) 1) (v : V) :
    0 < distVertex G (.inr (d, t)) v := by
  have := t.property.1
  have := t.property.2
  exact lt_min (by positivity) (by linarith [(G.dist d.snd v).cast_nonneg (α := ℝ)])

theorem repDist_flip_right (p : Rep G) (d : G.Dart) (t : Set.Ioo (0 : ℝ) 1) :
    repDist G p (.inr (d.symm, flipParam t)) = repDist G p (.inr (d, t)) := by
  rcases p with u | ⟨e, s⟩
  · simp only [repDist, coe_flipParam, Dart.fst_symm, dart_snd_symm, sub_sub_cancel]
    exact min_comm _ _
  · simp only [repDist, coe_flipParam, Dart.fst_symm, dart_snd_symm, sub_sub_cancel]
    by_cases h₁ : d = e
    · subst h₁
      simp only [Dart.symm_ne, ↓reduceIte]
      exact abs_eq_abs.2 (Or.inr (by ring))
    by_cases h₂ : d = e.symm
    · subst h₂
      simp only [Dart.symm_symm, ↓reduceIte, h₁]
      exact abs_eq_abs.2 (Or.inr (by ring))
    have h₃ : d.symm ≠ e := fun h ↦ h₂ (by rw [← h, Dart.symm_symm])
    have h₄ : d.symm ≠ e.symm := fun h ↦ h₁ (Dart.symm_involutive.injective h)
    simp only [h₁, h₂, h₃, h₄, ↓reduceIte]
    exact min_comm _ _

theorem repDist_flip_left (d : G.Dart) (t : Set.Ioo (0 : ℝ) 1) (q : Rep G) :
    repDist G (.inr (d.symm, flipParam t)) q = repDist G (.inr (d, t)) q := by
  rcases q with v | ⟨e, s⟩
  · exact distVertex_flip d t v
  · simp only [repDist, distVertex_flip, coe_flipParam, Dart.symm_symm]
    by_cases h₁ : e = d
    · subst h₁
      simp only [(Dart.symm_ne e).symm, Dart.symm_symm, ↓reduceIte]
      congr 1
      ring
    by_cases h₂ : e = d.symm
    · simp only [h₂, ↓reduceIte]
      simp [h₁]
    simp only [h₁, h₂, Dart.symm_symm, ↓reduceIte]

end Realization

/-- The **geometric realisation** of a simple graph `G`: a copy of `[0, 1]` for each edge, with
its endpoints glued to the two vertices of the edge.

[M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*][bridson1999],
Definition I.1.9, for unit edge lengths. -/
def Realization := Quot (Realization.Rel G)

namespace Realization

/-- The point of the geometric realisation represented by `p`. -/
def mk (p : Rep G) : G.Realization := Quot.mk _ p

/-- The vertex `v` of `G`, as a point of its geometric realisation. -/
def vertex (v : V) : G.Realization := mk G (.inl v)

variable {G} in
/-- Every point of the geometric realisation has a representative. -/
@[elab_as_elim]
protected theorem ind {motive : G.Realization → Prop} (mk : ∀ p, motive (mk G p))
    (x : G.Realization) : motive x :=
  Quot.ind mk x

variable {G} in
theorem mk_flip (d : G.Dart) (t : Set.Ioo (0 : ℝ) 1) :
    mk G (.inr (d.symm, flipParam t)) = mk G (.inr (d, t)) :=
  (Quot.sound (Rel.flip d t)).symm

end Realization

end SimpleGraph

namespace Metric

open SimpleGraph.Realization

variable {V : Type*} (G : SimpleGraph V)

/-- The distance of the geometric realisation: two points of one edge are at the distance of
their parameters, and otherwise the distance is the least length of a path that leaves the edge of
the first point through an endpoint, follows a shortest walk in `G`, and enters the edge of the
second point through an endpoint. -/
noncomputable instance _root_.SimpleGraph.Realization.instDist : Dist G.Realization where
  dist := Quot.lift₂ (repDist G)
    (fun p _ _ h ↦ by cases h; exact (repDist_flip_right p _ _).symm)
    (fun _ _ q h ↦ by cases h; exact (repDist_flip_left _ _ q).symm)

variable {G}

theorem _root_.SimpleGraph.Realization.dist_mk (p q : Rep G) :
    dist (mk G p) (mk G q) = repDist G p q := rfl

protected theorem _root_.SimpleGraph.Realization.dist_self (p : G.Realization) : dist p p = 0 := by
  induction p using SimpleGraph.Realization.ind with
  | mk p =>
    rw [dist_mk]
    rcases p with u | ⟨d, t⟩ <;> simp [repDist, distVertex]

protected theorem _root_.SimpleGraph.Realization.dist_comm (p q : G.Realization) :
    dist p q = dist q p := by
  induction p using SimpleGraph.Realization.ind with
  | mk p =>
  induction q using SimpleGraph.Realization.ind with
  | mk q =>
    rw [dist_mk, dist_mk]
    rcases p with u | ⟨d, t⟩ <;> rcases q with v | ⟨e, s⟩
    · simp [repDist, distVertex, SimpleGraph.dist_comm]
    · simp [repDist, distVertex, SimpleGraph.dist_comm, add_comm]
    · simp [repDist, distVertex, SimpleGraph.dist_comm, add_comm]
    · simp only [repDist, distVertex]
      by_cases h₁ : e = d
      · subst h₁
        simp [abs_sub_comm]
      by_cases h₂ : e = d.symm
      · subst h₂
        have h' : d ≠ d.symm := Ne.symm h₁
        simp only [SimpleGraph.Dart.symm_symm, h₁, h', ↓reduceIte]
        rw [sub_right_comm]
      have h₃ : d ≠ e := Ne.symm h₁
      have h₄ : d ≠ e.symm := fun h ↦ h₂ (by rw [h, SimpleGraph.Dart.symm_symm])
      simp only [h₁, h₂, h₃, h₄, ↓reduceIte, ← min_add_add_right]
      rw [min_min_min_comm]
      congr 2 <;> rw [SimpleGraph.dist_comm] <;> ring

/-- The vertex map of the geometric realisation preserves distances: the distance between two
vertices is their graph distance. -/
theorem _root_.SimpleGraph.Realization.dist_vertex (u v : V) :
    dist (vertex G u) (vertex G v) = G.dist u v :=
  rfl

/-! ### The triangle inequality -/

/-- A representative that does not lie inside the edge of the dart `e`. -/
private def OffEdge (p : Rep G) (e : G.Dart) : Prop :=
  ∀ d t, p = .inr (d, t) → d ≠ e ∧ d ≠ e.symm

/-- Every point either lies inside the edge of `e`, with a parameter read from `e.fst`, or has a
representative off that edge. -/
private theorem exists_rep (x : G.Realization) (e : G.Dart) :
    (∃ t, x = mk G (.inr (e, t))) ∨ ∃ p, x = mk G p ∧ OffEdge p e := by
  induction x using SimpleGraph.Realization.ind with
  | mk p =>
    rcases p with u | ⟨d, t⟩
    · exact .inr ⟨_, rfl, fun _ _ h ↦ by cases h⟩
    by_cases h₁ : d = e
    · exact .inl ⟨t, by rw [h₁]⟩
    by_cases h₂ : d = e.symm
    · refine .inl ⟨flipParam t, ?_⟩
      rw [h₂, ← mk_flip e (flipParam t)]
      congr
      exact Subtype.ext (by simp)
    exact .inr ⟨_, rfl, fun d' t' h ↦ by cases h; exact ⟨h₁, h₂⟩⟩

private theorem dist_vertex_le [hG : Fact G.Preconnected] (x : G.Realization) (v w : V) :
    dist x (vertex G v) ≤ dist x (vertex G w) + G.dist w v := by
  have h (a : V) : (G.dist a v : ℝ) ≤ G.dist a w + G.dist w v := by
    exact_mod_cast (hG.out a w).dist_triangle_left v
  induction x using SimpleGraph.Realization.ind with
  | mk p =>
    rw [vertex, vertex, dist_mk, dist_mk]
    rcases p with u | ⟨d, t⟩
    · exact h u
    · simp only [repDist, distVertex]
      rw [← min_add_add_right]
      exact min_le_min (by linarith [h d.fst]) (by linarith [h d.snd])

private theorem dist_of_offEdge {p : Rep G} {e : G.Dart} (hp : OffEdge p e)
    (s : Set.Ioo (0 : ℝ) 1) :
    dist (mk G p) (mk G (.inr (e, s))) =
      min (dist (mk G p) (vertex G e.fst) + s) (dist (mk G p) (vertex G e.snd) + (1 - s)) := by
  rw [vertex, vertex, dist_mk, dist_mk, dist_mk]
  rcases p with u | ⟨d, t⟩
  · rfl
  · obtain ⟨h₁, h₂⟩ := hp d t rfl
    have h₃ : e ≠ d.symm := fun h ↦ h₂ (by rw [h, SimpleGraph.Dart.symm_symm])
    simp only [repDist, Ne.symm h₁, h₃, ↓reduceIte]

private theorem dist_inr_inr (e : G.Dart) (t s : Set.Ioo (0 : ℝ) 1) :
    dist (mk G (.inr (e, t))) (mk G (.inr (e, s))) = |(t : ℝ) - s| := by
  rw [dist_mk]
  simp [repDist]

private theorem dist_inr_vertex (e : G.Dart) (t : Set.Ioo (0 : ℝ) 1) :
    dist (mk G (.inr (e, t))) (vertex G e.fst) = t ∧
      dist (mk G (.inr (e, t))) (vertex G e.snd) = 1 - t := by
  have h₁ : G.dist e.fst e.snd = 1 := SimpleGraph.dist_eq_one_iff_adj.2 e.adj
  have h₂ : G.dist e.snd e.fst = 1 := SimpleGraph.dist_eq_one_iff_adj.2 e.adj.symm
  have := t.property.1
  have := t.property.2
  rw [vertex, vertex, dist_mk, dist_mk]
  simp only [repDist, distVertex, SimpleGraph.dist_self, h₁, h₂, Nat.cast_zero, Nat.cast_one,
    add_zero]
  exact ⟨min_eq_left (by linarith), min_eq_right (by linarith)⟩

/-- A path to a point of the edge of `e` through an endpoint is at least as long as the
distance. -/
private theorem dist_inr_le [Fact G.Preconnected] (x : G.Realization) (e : G.Dart)
    (s : Set.Ioo (0 : ℝ) 1) :
    dist x (mk G (.inr (e, s))) ≤ dist x (vertex G e.fst) + s ∧
      dist x (mk G (.inr (e, s))) ≤ dist x (vertex G e.snd) + (1 - s) := by
  have := s.property.1
  have := s.property.2
  rcases exists_rep x e with ⟨t, rfl⟩ | ⟨p, rfl, hp⟩
  · obtain ⟨h₁, h₂⟩ := dist_inr_vertex e t
    have := t.property.1
    have := t.property.2
    rw [dist_inr_inr, h₁, h₂]
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  · rw [dist_of_offEdge hp]
    exact ⟨min_le_left _ _, min_le_right _ _⟩

/-- The distance to an endpoint of an edge is at most the distance to a point of the edge plus
the distance from that point to the endpoint. -/
private theorem dist_vertex_le_inr [Fact G.Preconnected] (x : G.Realization) (e : G.Dart)
    (s : Set.Ioo (0 : ℝ) 1) :
    dist x (vertex G e.fst) ≤ dist x (mk G (.inr (e, s))) + s ∧
      dist x (vertex G e.snd) ≤ dist x (mk G (.inr (e, s))) + (1 - s) := by
  have := s.property.1
  have := s.property.2
  rcases exists_rep x e with ⟨t, rfl⟩ | ⟨p, rfl, hp⟩
  · obtain ⟨h₁, h₂⟩ := dist_inr_vertex e t
    rw [dist_inr_inr, h₁, h₂]
    constructor <;> linarith [le_abs_self ((t : ℝ) - s), neg_abs_le ((t : ℝ) - s)]
  · have h₁ : G.dist e.fst e.snd = 1 := SimpleGraph.dist_eq_one_iff_adj.2 e.adj
    have h₂ : G.dist e.snd e.fst = 1 := SimpleGraph.dist_eq_one_iff_adj.2 e.adj.symm
    have ha := dist_vertex_le (mk G p) e.fst e.snd
    have hb := dist_vertex_le (mk G p) e.snd e.fst
    rw [h₂, Nat.cast_one] at ha
    rw [h₁, Nat.cast_one] at hb
    rw [dist_of_offEdge hp]
    constructor
    · have := le_min (show dist (mk G p) (vertex G e.fst) - s ≤
          dist (mk G p) (vertex G e.fst) + s by linarith)
        (show dist (mk G p) (vertex G e.fst) - s ≤
          dist (mk G p) (vertex G e.snd) + (1 - s) by linarith)
      linarith
    · have := le_min (show dist (mk G p) (vertex G e.snd) - (1 - s) ≤
          dist (mk G p) (vertex G e.fst) + s by linarith)
        (show dist (mk G p) (vertex G e.snd) - (1 - s) ≤
          dist (mk G p) (vertex G e.snd) + (1 - s) by linarith)
      linarith

/-- The triangle inequality when the third point is a vertex. -/
private theorem dist_vertex_le_add [Fact G.Preconnected] (x y : G.Realization) (v : V) :
    dist x (vertex G v) ≤ dist x y + dist y (vertex G v) := by
  induction y using SimpleGraph.Realization.ind with
  | mk q =>
    rcases q with w | ⟨e, s⟩
    · rw [show mk G (.inl w) = vertex G w from rfl, SimpleGraph.Realization.dist_vertex]
      exact dist_vertex_le x v w
    · have h₁ := dist_vertex_le x v e.fst
      have h₂ := dist_vertex_le x v e.snd
      obtain ⟨h₃, h₄⟩ := dist_vertex_le_inr x e s
      have h₅ : dist (mk G (.inr (e, s))) (vertex G v) =
          min ((s : ℝ) + G.dist e.fst v) (1 - s + G.dist e.snd v) := rfl
      rw [h₅, ← min_add_add_left]
      exact le_min (by linarith) (by linarith)

/-- The triangle inequality for the distance of the geometric realisation of a preconnected
graph. -/
protected theorem _root_.SimpleGraph.Realization.dist_triangle [Fact G.Preconnected]
    (p q r : G.Realization) : dist p r ≤ dist p q + dist q r := by
  induction r using SimpleGraph.Realization.ind with
  | mk r =>
    rcases r with v | ⟨e, s⟩
    · exact dist_vertex_le_add p q v
    rcases exists_rep q e with ⟨t', rfl⟩ | ⟨q, rfl, hq⟩
    · -- `q` lies inside the edge of `r`.
      rw [dist_inr_inr]
      rcases exists_rep p e with ⟨t, rfl⟩ | ⟨p, rfl, hp⟩
      · rw [dist_inr_inr, dist_inr_inr]
        exact abs_sub_le _ _ _
      · rw [dist_of_offEdge hp, dist_of_offEdge hp, ← min_add_add_right]
        exact min_le_min (by linarith [neg_abs_le ((t' : ℝ) - s)])
          (by linarith [le_abs_self ((t' : ℝ) - s)])
    · -- A shortest path from `q` to `r` leaves through an endpoint of the edge of `r`.
      obtain ⟨h₁, h₂⟩ := dist_inr_le p e s
      have h₃ := dist_vertex_le_add p (mk G q) e.fst
      have h₄ := dist_vertex_le_add p (mk G q) e.snd
      rw [dist_of_offEdge hq, ← min_add_add_left]
      exact le_min (by linarith) (by linarith)

protected theorem _root_.SimpleGraph.Realization.eq_of_dist_eq_zero [hG : Fact G.Preconnected]
    {p q : G.Realization} (h : dist p q = 0) : p = q := by
  induction p using SimpleGraph.Realization.ind with
  | mk p =>
  induction q using SimpleGraph.Realization.ind with
  | mk q =>
    rw [dist_mk] at h
    rcases p with u | ⟨d, t⟩ <;> rcases q with v | ⟨e, s⟩
    · simp only [repDist, distVertex, Nat.cast_eq_zero] at h
      rw [(hG.out u v).dist_eq_zero_iff.1 h]
    · rw [← dist_mk, SimpleGraph.Realization.dist_comm, dist_mk] at h
      exact absurd h (distVertex_inr_pos e s u).ne'
    · exact absurd h (distVertex_inr_pos d t v).ne'
    · simp only [repDist] at h
      split_ifs at h with h₁ h₂
      · subst h₁
        rw [abs_eq_zero, sub_eq_zero] at h
        rw [Subtype.ext h]
      · subst h₂
        rw [abs_eq_zero] at h
        have hs : s = flipParam t := Subtype.ext (by rw [coe_flipParam]; linarith)
        rw [hs, mk_flip]
      · exact absurd h (lt_min (by linarith [distVertex_inr_pos d t e.fst, s.property.1])
          (by linarith [distVertex_inr_pos d t e.snd, s.property.2])).ne'

/-- The geometric realisation of a preconnected graph is a metric space. -/
noncomputable instance _root_.SimpleGraph.Realization.instMetricSpace [Fact G.Preconnected] :
    MetricSpace G.Realization where
  dist_self := SimpleGraph.Realization.dist_self
  dist_comm := SimpleGraph.Realization.dist_comm
  dist_triangle := SimpleGraph.Realization.dist_triangle
  eq_of_dist_eq_zero := SimpleGraph.Realization.eq_of_dist_eq_zero

variable [Fact G.Preconnected]

/-- Every point of the geometric realisation is within `1 / 2` of a vertex, so the vertex map has
quasi-dense range. -/
theorem _root_.SimpleGraph.Realization.quasiDenseRange_vertex : QuasiDenseRange (vertex G) := by
  refine ⟨1 / 2, fun p ↦ ?_⟩
  induction p using SimpleGraph.Realization.ind with
  | mk p =>
    rcases p with v | ⟨d, t⟩
    · exact ⟨v, by rw [show mk G (.inl v) = vertex G v from rfl, dist_self]; positivity⟩
    -- A point of an edge is within `1 / 2` of the nearer endpoint.
    rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · refine ⟨d.fst, ?_⟩
      rw [vertex, dist_mk]
      simp only [repDist, SimpleGraph.dist_self, Nat.cast_zero, zero_add, NNReal.coe_div,
        NNReal.coe_one, NNReal.coe_ofNat]
      exact (min_le_left _ _).trans ht
    · refine ⟨d.snd, ?_⟩
      rw [vertex, dist_mk]
      simp only [repDist, SimpleGraph.dist_self, Nat.cast_zero, zero_add, NNReal.coe_div,
        NNReal.coe_one, NNReal.coe_ofNat]
      exact (min_le_right _ _).trans (by linarith)

/-! ### Geodesics -/

/-- The point of the edge of `e` at parameter `τ`, read from `e.fst`; outside `(0, 1)`, an
endpoint. -/
private noncomputable def edgePoint (e : G.Dart) (τ : ℝ) : G.Realization :=
  if h : 0 < τ ∧ τ < 1 then mk G (.inr (e, ⟨τ, h.1, h.2⟩))
  else if τ ≤ 0 then vertex G e.fst else vertex G e.snd

omit [Fact G.Preconnected] in
private theorem edgePoint_zero (e : G.Dart) : edgePoint e 0 = vertex G e.fst := by
  simp [edgePoint]

omit [Fact G.Preconnected] in
private theorem edgePoint_one (e : G.Dart) : edgePoint e 1 = vertex G e.snd := by
  simp [edgePoint]

omit [Fact G.Preconnected] in
private theorem edgePoint_coe (e : G.Dart) (s : Set.Ioo (0 : ℝ) 1) :
    edgePoint e s = mk G (.inr (e, s)) := by
  simp [edgePoint, s.property.1, s.property.2]

private theorem dist_edgePoint_vertex (e : G.Dart) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    dist (edgePoint e σ) (vertex G e.fst) = σ ∧ dist (edgePoint e σ) (vertex G e.snd) = 1 - σ := by
  have h₁ : G.dist e.fst e.snd = 1 := SimpleGraph.dist_eq_one_iff_adj.2 e.adj
  have h₂ : G.dist e.snd e.fst = 1 := SimpleGraph.dist_eq_one_iff_adj.2 e.adj.symm
  rcases hσ.1.eq_or_lt with rfl | h0
  · simp [edgePoint_zero, SimpleGraph.Realization.dist_vertex, h₁]
  rcases hσ.2.lt_or_eq with h1 | rfl
  · exact edgePoint_coe e ⟨σ, h0, h1⟩ ▸ dist_inr_vertex e ⟨σ, h0, h1⟩
  · simp [edgePoint_one, SimpleGraph.Realization.dist_vertex, h₂]

private theorem dist_edgePoint (e : G.Dart) {τ τ' : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hτ' : τ' ∈ Set.Icc (0 : ℝ) 1) : dist (edgePoint e τ) (edgePoint e τ') = |τ - τ'| := by
  obtain ⟨hτ₁, hτ₂⟩ := dist_edgePoint_vertex e hτ
  rcases hτ'.1.eq_or_lt with rfl | h0'
  · rw [edgePoint_zero, hτ₁, sub_zero, abs_of_nonneg hτ.1]
  rcases hτ'.2.lt_or_eq with h1' | rfl
  swap
  · rw [edgePoint_one, hτ₂, abs_sub_comm, abs_of_nonneg (by linarith [hτ.2])]
  obtain ⟨hτ'₁, hτ'₂⟩ := dist_edgePoint_vertex e hτ'
  rcases hτ.1.eq_or_lt with rfl | h0
  · rw [edgePoint_zero, dist_comm, hτ'₁, zero_sub, abs_neg, abs_of_nonneg hτ'.1]
  rcases hτ.2.lt_or_eq with h1 | rfl
  · rw [edgePoint_coe e ⟨τ, h0, h1⟩, edgePoint_coe e ⟨τ', h0', h1'⟩, dist_inr_inr]
  · rw [edgePoint_one, dist_comm, hτ'₂, abs_of_nonneg (by linarith)]

/-- A segment of an edge is a geodesic. -/
private theorem isGeodesic_edgePoint (e : G.Dart) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : IsGeodesic (edgePoint e) a b (edgePoint e a) (edgePoint e b) where
  le := hab
  apply_left := rfl
  apply_right := rfl
  dist_eq _ hs _ hs' :=
    dist_edgePoint e ⟨ha.trans hs.1, hs.2.trans hb⟩ ⟨ha.trans hs'.1, hs'.2.trans hb⟩

/-- Two vertices are joined by a geodesic along a shortest walk. -/
private theorem exists_isGeodesic_vertex (u v : V) :
    ∃ γ : ℝ → G.Realization, IsGeodesic γ 0 (G.dist u v) (vertex G u) (vertex G v) := by
  obtain ⟨p, hp⟩ := ((Fact.out : G.Preconnected) u v).exists_walk_length_eq_dist
  induction p with
  | @nil u =>
    refine ⟨fun _ ↦ vertex G u, ?_⟩
    rw [SimpleGraph.dist_self, Nat.cast_zero]
    exact ⟨le_rfl, rfl, rfl, fun s hs s' hs' ↦ by
      rw [dist_self, le_antisymm hs.2 hs.1, le_antisymm hs'.2 hs'.1, sub_self, abs_zero]⟩
  | @cons u w v h q ih =>
    -- The first edge, then a geodesic along the rest of the walk.
    have hq : q.length = G.dist w v := by
      have h₁ := SimpleGraph.dist_le q
      have h₂ := (SimpleGraph.Adj.reachable h).dist_triangle_left v
      rw [SimpleGraph.dist_eq_one_iff_adj.2 h, ← hp, SimpleGraph.Walk.length_cons] at h₂
      omega
    obtain ⟨γ, hγ⟩ := ih hq
    have hseg := isGeodesic_edgePoint ⟨(u, w), h⟩ le_rfl zero_le_one le_rfl
    rw [edgePoint_zero, edgePoint_one] at hseg
    have hγ' := hγ.comp_sub 1
    rw [zero_add] at hγ'
    have hsum : dist (vertex G u) (vertex G w) + dist (vertex G w) (vertex G v) =
        dist (vertex G u) (vertex G v) := by
      simp only [SimpleGraph.Realization.dist_vertex, SimpleGraph.dist_eq_one_iff_adj.2 h, ← hp,
        SimpleGraph.Walk.length_cons, hq, Nat.cast_add, Nat.cast_one]
      ring
    have hlen : (G.dist u v : ℝ) = G.dist w v + 1 := by
      rw [← hp, SimpleGraph.Walk.length_cons, hq, Nat.cast_add, Nat.cast_one]
    exact ⟨_, hlen ▸ hseg.piecewise hγ' hsum⟩

/-- A point of an edge is joined to a vertex by a geodesic, if a shortest path leaves the edge
through `d.fst`. -/
private theorem exists_isGeodesic_inr_vertex (d : G.Dart)
    (t : Set.Ioo (0 : ℝ) 1) (v : V)
    (h : dist (mk G (.inr (d, t))) (vertex G v) = t + G.dist d.fst v) :
    ∃ (γ : ℝ → G.Realization) (a b : ℝ), IsGeodesic γ a b (mk G (.inr (d, t))) (vertex G v) := by
  have hseg := (isGeodesic_edgePoint d le_rfl t.property.1.le t.property.2.le).symm
  rw [edgePoint_zero, edgePoint_coe] at hseg
  obtain ⟨γ, hγ⟩ := exists_isGeodesic_vertex (G := G) d.fst v
  have hγ' := hγ.comp_sub t
  rw [zero_add] at hγ'
  refine ⟨_, _, _, hseg.piecewise hγ' ?_⟩
  rw [(dist_inr_vertex d t).1, SimpleGraph.Realization.dist_vertex, h]

/-- Every point is joined to a vertex by a geodesic. -/
private theorem exists_isGeodesic_to_vertex (x : G.Realization) (v : V) :
    ∃ (γ : ℝ → G.Realization) (a b : ℝ), IsGeodesic γ a b x (vertex G v) := by
  induction x using SimpleGraph.Realization.ind with
  | mk p =>
    rcases p with u | ⟨d, t⟩
    · obtain ⟨γ, hγ⟩ := exists_isGeodesic_vertex (G := G) u v
      exact ⟨γ, _, _, hγ⟩
    have hdist : dist (mk G (.inr (d, t))) (vertex G v) =
        min ((t : ℝ) + G.dist d.fst v) (1 - t + G.dist d.snd v) := rfl
    rcases min_choice ((t : ℝ) + G.dist d.fst v) (1 - t + G.dist d.snd v) with h | h
    · exact exists_isGeodesic_inr_vertex d t v (hdist.trans h)
    · -- Read the point from the other endpoint of its edge.
      rw [← mk_flip] at hdist ⊢
      refine exists_isGeodesic_inr_vertex d.symm (flipParam t) v (hdist.trans ?_)
      rw [h, coe_flipParam, SimpleGraph.Dart.fst_symm]

/-- A point is joined to a point of the edge of `e` by a geodesic, if a shortest path enters the
edge through `e.fst`. -/
private theorem exists_isGeodesic_of_dist_eq (x : G.Realization)
    (e : G.Dart) (s : Set.Ioo (0 : ℝ) 1)
    (h : dist x (mk G (.inr (e, s))) = dist x (vertex G e.fst) + s) :
    ∃ (γ : ℝ → G.Realization) (a b : ℝ), IsGeodesic γ a b x (mk G (.inr (e, s))) := by
  obtain ⟨γ, a, b, hγ⟩ := exists_isGeodesic_to_vertex x e.fst
  have hseg := (isGeodesic_edgePoint e le_rfl s.property.1.le s.property.2.le).comp_sub b
  rw [edgePoint_zero, edgePoint_coe, zero_add] at hseg
  refine ⟨_, _, _, hγ.piecewise hseg ?_⟩
  rw [dist_comm (vertex G e.fst), (dist_inr_vertex e s).1, h]

/-- The geometric realisation of a preconnected graph is a geodesic space.

[M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*][bridson1999], I.1.9. -/
instance _root_.SimpleGraph.Realization.isGeodesicSpace : IsGeodesicSpace G.Realization := by
  refine ⟨fun x y ↦ ?_⟩
  induction y using SimpleGraph.Realization.ind with
  | mk q =>
    rcases q with v | ⟨e, s⟩
    · exact exists_isGeodesic_to_vertex x v
    rcases exists_rep x e with ⟨t, rfl⟩ | ⟨p, rfl, hp⟩
    · -- Both points lie inside one edge.
      rcases le_total (t : ℝ) s with hts | hts
      · have hseg := isGeodesic_edgePoint e t.property.1.le hts s.property.2.le
        rw [edgePoint_coe, edgePoint_coe] at hseg
        exact ⟨_, _, _, hseg⟩
      · have hseg := (isGeodesic_edgePoint e s.property.1.le hts t.property.2.le).symm
        rw [edgePoint_coe, edgePoint_coe] at hseg
        exact ⟨_, _, _, hseg⟩
    have hdist := dist_of_offEdge hp s
    rcases min_choice (dist (mk G p) (vertex G e.fst) + s)
        (dist (mk G p) (vertex G e.snd) + (1 - s)) with h | h
    · exact exists_isGeodesic_of_dist_eq _ e s (hdist.trans h)
    · -- A shortest path enters the edge through `e.snd`: read the edge from there.
      rw [← mk_flip] at hdist ⊢
      refine exists_isGeodesic_of_dist_eq _ e.symm (flipParam s) (hdist.trans ?_)
      rw [h, coe_flipParam, SimpleGraph.Dart.fst_symm]

end Metric
