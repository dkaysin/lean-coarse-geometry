/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Geometry.Group.Hyperbolic
public import Coarse.Geometry.Group.WordMetricBounds
public import Coarse.Combinatorics.SimpleGraph.Realization
public import Coarse.Geometry.Group.CayleyGraphMetric
public import Coarse.Topology.MetricSpace.HyperbolicInvariance

/-!
# Hyperbolicity does not depend on the generating family

A group is hyperbolic (`Group.IsHyperbolic`) if its word metric for some finite generating family
satisfies the four-point condition. This file states that then the word metric of every finite
generating family does, and that this agrees with Löh's definition, by quasi-hyperbolicity of the
word metric. It also relates the definition of hyperbolic groups, which puts the word metric on
`G` itself, to `Group.Generators.WithWordMetric`, which the rest of the library uses, and to
generating families indexed by any finite type.

## Main statements

* `Group.Generators.isHyperbolicWith_iff_withWordMetric`: `G` is `δ`-hyperbolic with respect to `P`
  if and only if `P.WithWordMetric` is a `δ`-hyperbolic space.
* `Group.Generators.IsHyperbolicWith.isHyperbolic`: a group that is `δ`-hyperbolic with respect to
  a finite generating family is hyperbolic.
* `Group.Generators.isQuasiHyperbolic_iff`: for a finite generating family, the word metric is
  quasi-hyperbolic if and only if it satisfies the four-point condition.
* `Group.Generators.isHyperbolic_iff_isQuasiHyperbolic`: a group is hyperbolic if and only if the
  word metric of a given finite generating family is quasi-hyperbolic.
* `Group.Generators.isHyperbolic_iff`: for a finite generating family `P`, the group is hyperbolic
  if and only if it is `δ`-hyperbolic with respect to `P` for some `δ`.

## References

* [C. Löh, *Geometric Group Theory: An Introduction*][loeh2017], Definition 7.3.1

## Tags

hyperbolic group, word metric, generating family, quasi-isometry invariance
-/

@[expose] public section

namespace Group.Generators

variable {G ι : Type*} [Group G]

/-- A group is `δ`-hyperbolic with respect to `P` if and only if `P.WithWordMetric` is a
`δ`-hyperbolic space: the identity of `G` is an isometry between the two metrics. -/
theorem isHyperbolicWith_iff_withWordMetric (P : Generators G ι) {δ : ℝ} :
    P.IsHyperbolicWith δ ↔ Metric.IsHyperbolicWith P.WithWordMetric δ := by
  let := P.normedGroup
  exact ⟨fun h ↦ h.of_isometry (f := WithWordMetric.ofWordMetric)
      (Isometry.of_dist_eq fun _ _ ↦ rfl),
    fun h ↦ h.of_isometry (f := WithWordMetric.toWordMetric P) (Isometry.of_dist_eq fun _ _ ↦ rfl)⟩

/-- A group that is `δ`-hyperbolic with respect to a finite generating family is hyperbolic: the
family reindexed by `Fin n` has the same word metric. -/
theorem IsHyperbolicWith.isHyperbolic [Finite ι] {P : Generators G ι} {δ : ℝ}
    (h : P.IsHyperbolicWith δ) : Group.IsHyperbolic G := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  set Q := P.reindex e.symm.surjective
  refine ⟨n, Q, δ, (isHyperbolicWith_iff_withWordMetric Q).2 ?_⟩
  exact ((isHyperbolicWith_iff_withWordMetric P).1 h).of_isometry (f := WithWordMetric.congr Q P)
    (Isometry.of_dist_eq fun x y ↦ by simp [WithWordMetric.dist_eq, Q])

/-- For a finite generating family, the word metric is quasi-hyperbolic if and only if it
satisfies the four-point condition. -/
theorem isQuasiHyperbolic_iff [Finite ι] (P : Generators G ι) :
    Metric.IsQuasiHyperbolic P.WithWordMetric ↔ Metric.IsHyperbolic P.WithWordMetric := by
  -- The vertex map into the geometric realisation of the Cayley graph is an isometry with
  -- quasi-dense range, and the realisation is geodesic.
  let ι (x : P.WithWordMetric) : P.cayleySimpleGraph.Realization :=
    SimpleGraph.Realization.vertex _ x.ofWordMetric
  have hι : Isometry ι := Isometry.of_dist_eq fun x y ↦ by
    rw [SimpleGraph.Realization.dist_vertex, dist_cayleySimpleGraph, WithWordMetric.dist_eq]
  obtain ⟨c, hc⟩ := SimpleGraph.Realization.quasiDenseRange_vertex (G := P.cayleySimpleGraph)
  have hcι (y : P.cayleySimpleGraph.Realization) : ∃ x, dist (ι x) y ≤ c :=
    let ⟨v, hv⟩ := hc y
    ⟨WithWordMetric.toWordMetric P v, hv⟩
  refine ⟨fun h ↦ ?_, fun ⟨δ, hδ⟩ ↦ ?_⟩
  · -- A quasi-inverse of `ι` makes the realisation quasi-hyperbolic; it then has slim triangles
    -- and satisfies the four-point condition, which passes to the word metric along `ι`.
    obtain ⟨g, hg, -, -⟩ := (Metric.isQuasiIsometry_iff_quasiDenseRange.2
      ⟨hι.isQuasiIsometricEmbedding, ⟨c, hcι⟩⟩).exists_quasiInverse
    have : Metric.IsQuasiHyperbolic P.cayleySimpleGraph.Realization := hg.isQuasiHyperbolic
    obtain ⟨δ, hδ⟩ := Metric.isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith.1 this
    exact ⟨_, hδ.isHyperbolicWith.of_isometry hι⟩
  · -- The realisation satisfies the four-point condition, so it has slim triangles and is
    -- quasi-hyperbolic; then so is the word metric, along `ι`.
    have : Metric.IsQuasiHyperbolic P.cayleySimpleGraph.Realization :=
      Metric.isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith.2
        ⟨_, (hδ.of_isometry_of_quasiDenseRange hι hcι).hasSlimTrianglesWith⟩
    exact hι.isQuasiIsometricEmbedding.isQuasiHyperbolic

/-- A group is hyperbolic if and only if the word metric of a given finite generating family is
quasi-hyperbolic.

[C. Löh, *Geometric Group Theory*][loeh2017], Definition 7.3.1. -/
theorem isHyperbolic_iff_isQuasiHyperbolic [Finite ι] (P : Generators G ι) :
    Group.IsHyperbolic G ↔ Metric.IsQuasiHyperbolic P.WithWordMetric := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- The word metric of a family `Q` given by the definition is quasi-hyperbolic, and the word
    -- metric of `P` is quasi-isometric to it.
    obtain ⟨n, Q, δ, hQ⟩ := Group.IsHyperbolic.exists_isHyperbolicWith G
    have : Metric.IsHyperbolic Q.WithWordMetric := ⟨δ, (isHyperbolicWith_iff_withWordMetric Q).1 hQ⟩
    have := (isQuasiHyperbolic_iff Q).2 this
    exact (WithWordMetric.isQuasiIsometry_congr P Q).isQuasiIsometricEmbedding.isQuasiHyperbolic
  · obtain ⟨δ, hδ⟩ := ((isQuasiHyperbolic_iff P).1 h).exists_isHyperbolicWith
    exact ((isHyperbolicWith_iff_withWordMetric P).2 hδ).isHyperbolic

/-- A group is hyperbolic if and only if its word metric for a given finite generating family
`P` is `δ`-hyperbolic for some `δ`. -/
theorem isHyperbolic_iff [Finite ι] (P : Generators G ι) :
    Group.IsHyperbolic G ↔ ∃ δ, P.IsHyperbolicWith δ := by
  rw [isHyperbolic_iff_isQuasiHyperbolic P, isQuasiHyperbolic_iff P]
  exact ⟨fun ⟨h⟩ ↦ h.imp fun _ ↦ (isHyperbolicWith_iff_withWordMetric P).2,
    fun h ↦ ⟨h.imp fun _ ↦ (isHyperbolicWith_iff_withWordMetric P).1⟩⟩

end Group.Generators
