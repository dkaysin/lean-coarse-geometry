/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Topology.MetricSpace.CoarselyGeodesic
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Normed spaces are coarsely geodesic

A real normed space is `(r, r⁻¹, 1)`-coarsely geodesic for every `r > 0`: the segment from `x` to
`y` is cut into steps of length at most `r`.

## Main statements

* `NormedSpace.isCoarselyGeodesicSpaceWith`: a real normed space is `(r, r⁻¹, 1)`-coarsely
  geodesic for every `r > 0`.
* `NormedSpace.isCoarselyGeodesicSpace`: a real normed space is coarsely geodesic.

## Tags

coarsely geodesic, normed space, chain
-/

@[expose] public section

open scoped NNReal

/-- A real normed space is `(r, r⁻¹, 1)`-coarsely geodesic for every `r > 0`. -/
theorem NormedSpace.isCoarselyGeodesicSpaceWith {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ≥0} (hr : 0 < r) : Metric.IsCoarselyGeodesicSpaceWith E r r⁻¹ 1 := by
  refine Metric.isCoarselyGeodesicSpaceWith_iff.2 fun x y ↦ ?_
  -- Cut the segment from `x` to `y` into `m ≥ ‖x - y‖ / r` steps of equal length.
  set m := max ⌈‖x - y‖ / r⌉₊ 1
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hstep (k : ℕ) (_ : k < m) :
      dist (x + ((k : ℝ) / m) • (y - x)) (x + (((k + 1 : ℕ) : ℝ) / m) • (y - x)) ≤ r := by
    have hlen : ‖x - y‖ ≤ m * r := by
      rw [← div_le_iff₀ (by exact_mod_cast hr)]
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_sub_rev y x,
      Nat.cast_succ, ← sub_div, abs_div, abs_of_pos hm, sub_add_cancel_left, abs_neg, abs_one,
      div_mul_eq_mul_div, one_mul, div_le_iff₀ hm, mul_comm]
    exact hlen
  obtain ⟨p, hp⟩ := Metric.exists_ripsGraph_walk_length_le _ m hstep
  refine ⟨p.copy (by simp) (by simp [hm.ne']), ?_⟩
  -- The number of steps is `m ≤ ‖x - y‖ / r + 1`.
  have hm' : (m : ℝ) ≤ ‖x - y‖ / r + 1 := by
    rcases max_choice ⌈‖x - y‖ / r⌉₊ 1 with h | h <;> rw [show m = _ from h]
    · exact (Nat.ceil_lt_add_one (by positivity)).le
    · simp only [Nat.cast_one, le_add_iff_nonneg_left]
      positivity
  rw [SimpleGraph.Walk.length_copy, dist_eq_norm, NNReal.coe_one, NNReal.coe_inv,
    inv_mul_eq_div]
  exact (Nat.cast_le.2 hp).trans hm'

/-- A real normed space is coarsely geodesic. -/
instance NormedSpace.isCoarselyGeodesicSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] : Metric.IsCoarselyGeodesicSpace E :=
  (NormedSpace.isCoarselyGeodesicSpaceWith one_pos).isCoarselyGeodesicSpace
