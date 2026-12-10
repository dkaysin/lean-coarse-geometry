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
    dist (vertex G u) (vertex G v) = G.dist u v := by
  sorry

/-- The triangle inequality for the distance of the geometric realisation of a preconnected
graph. -/
protected theorem _root_.SimpleGraph.Realization.dist_triangle [Fact G.Preconnected]
    (p q r : G.Realization) : dist p r ≤ dist p q + dist q r := by
  sorry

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
  sorry

/-- The geometric realisation of a preconnected graph is a geodesic space.

[M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*][bridson1999], I.1.9. -/
instance _root_.SimpleGraph.Realization.isGeodesicSpace : IsGeodesicSpace G.Realization := by
  sorry

end Metric
