/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Geometry.Group.Hyperbolic
public import Coarse.Geometry.Group.WordMetricBounds
public import Coarse.Topology.MetricSpace.QuasiHyperbolic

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
  sorry

/-- A group is hyperbolic if and only if the word metric of a given finite generating family is
quasi-hyperbolic.

[C. Löh, *Geometric Group Theory*][loeh2017], Definition 7.3.1. -/
theorem isHyperbolic_iff_isQuasiHyperbolic [Finite ι] (P : Generators G ι) :
    Group.IsHyperbolic G ↔ Metric.IsQuasiHyperbolic P.WithWordMetric := by
  sorry

/-- A group is hyperbolic if and only if its word metric for a given finite generating family
`P` is `δ`-hyperbolic for some `δ`. -/
theorem isHyperbolic_iff [Finite ι] (P : Generators G ι) :
    Group.IsHyperbolic G ↔ ∃ δ, P.IsHyperbolicWith δ := by
  sorry

end Group.Generators
