/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Topology.MetricSpace.CoarseAntilipschitz
public import Coarse.Topology.MetricSpace.CoarseLipschitz
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.UniformSpace.DiscreteUniformity

/-!
# Uniformly discrete spaces and bounded geometry

A pseudometric space is *uniformly discrete* if distinct points are at distance at least some
`ε > 0`, and has *bounded geometry* if, for each `r`, its closed balls of radius `r` have
uniformly boundedly many points. On a uniformly discrete space, coarse Lipschitz bounds are
Lipschitz bounds.

## Main definitions

* `Metric.HasBoundedGeometry X`: for every `r` there is `K : ℕ` such that every closed ball of
  radius `r` in `X` has at most `K` points.

## Main statements

* `Metric.discreteUniformity_iff`: a pseudometric space has the discrete uniformity if and only if
  it is uniformly discrete.
* `Metric.CoarseLipschitzWith.exists_lipschitzWith`: a coarse Lipschitz map out of a uniformly
  discrete space is Lipschitz.
* `Metric.CoarseAntilipschitzWith.exists_antilipschitzWith`: an injective coarse antilipschitz
  map into a uniformly discrete space is antilipschitz.

## Implementation notes

Uniform discreteness is Mathlib's class `DiscreteUniformity`, which says that the diagonal is an
entourage; `Metric.discreteUniformity_iff` gives it in the form of the reference, a gap between
distinct points. A pseudometric space with this class is a metric space.

`Metric.HasBoundedGeometry` is a class, as `ProperSpace` is. It bounds `Set.encard`, so that a
space with an infinite closed ball does not have bounded geometry, and asks for a bound at every
radius `r`, not only for `r > 0` (equivalent, since the balls of radius at most `1` lie in those
of radius `1`). The reference defines bounded geometry for uniformly discrete spaces only; here
the two conditions are independent.

## References

* [P. Nowak, G. Yu, *Large Scale Geometry*][nowak2023], Definition 1.2.6, the remark after
  Definition 1.3.3
* [C. Löh, *Geometric Group Theory: An Introduction*][loeh2017], Proposition 5.2.9

## Tags

uniformly discrete space, bounded geometry, UDBG space, coarse Lipschitz, quasi-isometry
-/

@[expose] public section

open scoped NNReal

namespace Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A pseudometric space has the discrete uniformity if and only if it is **uniformly
discrete**: distinct points are at distance at least some `ε > 0`.

[P. Nowak, G. Yu, *Large Scale Geometry*][nowak2023], Definition 1.2.6 (1). -/
theorem discreteUniformity_iff :
    DiscreteUniformity X ↔ ∃ ε > 0, ∀ x y : X, x ≠ y → ε ≤ dist x y := by
  rw [discreteUniformity_iff_setRelId_mem_uniformity, mem_uniformity_dist]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦
    ⟨fun h x y hxy ↦ not_lt.1 fun h' ↦ hxy (h h'), fun h x y hxy ↦ ?_⟩
  by_contra hne
  exact (h x y hne).not_gt hxy

/-- A pseudometric space has **bounded geometry** if for every `r` there is `K : ℕ` such that
every closed ball of radius `r` has at most `K` points.

[P. Nowak, G. Yu, *Large Scale Geometry*][nowak2023], Definition 1.2.6 (3). -/
class HasBoundedGeometry (X : Type*) [PseudoMetricSpace X] : Prop where
  exists_encard_closedBall_le : ∀ r : ℝ, ∃ K : ℕ, ∀ x : X, (closedBall x r).encard ≤ K

/-- A coarse Lipschitz map out of a uniformly discrete space is Lipschitz.

[P. Nowak, G. Yu, *Large Scale Geometry*][nowak2023], the remark after Definition 1.3.3;
see also [C. Löh, *Geometric Group Theory*][loeh2017], Proposition 5.2.9. -/
theorem CoarseLipschitzWith.exists_lipschitzWith [DiscreteUniformity X] {L C : ℝ≥0} {f : X → Y}
    (hf : CoarseLipschitzWith L C f) : ∃ K, LipschitzWith K f := by
  obtain ⟨ε, hε, h⟩ := discreteUniformity_iff.1 ‹DiscreteUniformity X›
  refine ⟨((L : ℝ) + C / ε).toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  -- Distinct points are at distance at least `ε`, so the additive constant is absorbed.
  have hC : (C : ℝ) ≤ C / ε * dist x y := by
    calc (C : ℝ) = C / ε * ε := by field_simp
      _ ≤ C / ε * dist x y := by gcongr; exact h x y hxy
  have := hf.dist_le x y
  rw [Real.coe_toNNReal _ (by positivity), add_mul]
  linarith

/-- An injective coarse antilipschitz map into a uniformly discrete space is antilipschitz.

See [C. Löh, *Geometric Group Theory*][loeh2017], Proposition 5.2.9. -/
theorem CoarseAntilipschitzWith.exists_antilipschitzWith [DiscreteUniformity Y] {L C : ℝ≥0}
    {f : X → Y} (hf : CoarseAntilipschitzWith L C f) (hinj : Function.Injective f) :
    ∃ K, AntilipschitzWith K f := by
  obtain ⟨ε, hε, h⟩ := discreteUniformity_iff.1 ‹DiscreteUniformity Y›
  refine ⟨((L : ℝ) + C / ε).toNNReal, AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  -- The images of distinct points are distinct, so at distance at least `ε`.
  have hC : (C : ℝ) ≤ C / ε * dist (f x) (f y) := by
    calc (C : ℝ) = C / ε * ε := by field_simp
      _ ≤ C / ε * dist (f x) (f y) := by gcongr; exact h _ _ (hinj.ne hxy)
  have := hf.le_mul_dist x y
  rw [Real.coe_toNNReal _ (by positivity), add_mul]
  linarith

end Metric
