/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Topology.MetricSpace.QuasiGeodesicStability
public import Coarse.Topology.MetricSpace.QuasiHyperbolic

/-!
# Quasi-isometry invariance of hyperbolicity on geodesic spaces

By the stability of quasi-geodesics, a geodesic space with slim triangles is quasi-hyperbolic.
Since quasi-hyperbolicity passes back along quasi-isometric embeddings, so does having slim
triangles, among geodesic spaces.

## Main statements

* `Metric.isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith`: a geodesic space is quasi-hyperbolic
  if and only if it has `δ`-slim triangles for some `δ`.
* `Metric.IsQuasiIsometricEmbedding.exists_hasSlimTrianglesWith`: a geodesic space with a
  quasi-isometric embedding into a geodesic space with slim triangles has slim triangles.
* `Metric.IsHyperbolicWith.of_isometry_of_quasiDenseRange`: the four-point condition passes from
  a space to a space in which it embeds isometrically and `C`-densely, with constant `δ + 6 C`.

## References

* [C. Löh, *Geometric Group Theory: An Introduction*][loeh2017], Theorem 7.2.10,
  Corollary 7.2.13
* [M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*][bridson1999],
  Theorem III.H.1.9

## Tags

quasi-hyperbolic space, slim triangles, hyperbolic space, quasi-isometry invariance
-/

@[expose] public section

namespace Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {δ : ℝ}

/-- A geodesic space is quasi-hyperbolic if and only if it has `δ`-slim triangles for some `δ`.

[C. Löh, *Geometric Group Theory*][loeh2017], Theorem 7.2.10. -/
theorem isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith [IsGeodesicSpace X] :
    IsQuasiHyperbolic X ↔ ∃ δ, HasSlimTrianglesWith X δ := by
  refine ⟨fun h ↦ ?_, fun ⟨δ, h⟩ ↦ { exists_hasSlimQuasiGeodesicTrianglesWith := fun c b ↦ ?_ }⟩
  · -- A geodesic triangle is a `(1, 0)`-quasi-geodesic triangle.
    obtain ⟨δ, hδ⟩ := h.exists_hasSlimQuasiGeodesicTrianglesWith 1 0
    exact ⟨δ, fun x y z s₁ s₂ s₃ h₁ h₂ h₃ ↦ hδ h₁.isQuasiGeodesicSegmentWith
      h₂.isQuasiGeodesicSegmentWith h₃.isQuasiGeodesicSegmentWith⟩
  -- A quasi-geodesic side is within Hausdorff distance `R` of a geodesic side with the same
  -- endpoints, and the two sets are bounded.
  obtain ⟨R, hR⟩ := h.exists_hausdorffDist_le c b
  have hnear ⦃s g : Set X⦄ ⦃x y : X⦄ (hs : IsQuasiGeodesicSegmentWith c b s x y)
      (hg : IsGeodesicSegment g x y) :
      hausdorffDist s g < R + 1 ∧ hausdorffEDist s g ≠ ⊤ := by
    obtain ⟨γ, t, t', hγ, rfl⟩ := hs
    exact ⟨(hR hγ hg).trans_lt (lt_add_one R), hausdorffEDist_ne_top_of_nonempty_of_bounded
      ⟨x, hγ.left_mem_image⟩ ⟨x, hg.left_mem⟩ hγ.isBounded_image hg.isCompact.isBounded⟩
  -- A point of the first quasi-geodesic side is near the geodesic side with the same endpoints,
  -- which is `δ`-slim, and a point of another geodesic side is near a quasi-geodesic side.
  refine ⟨2 * (R + 1) + δ, fun x y z s₁ s₂ s₃ h₁ h₂ h₃ p hp ↦ ?_⟩
  obtain ⟨g₁, hg₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  obtain ⟨g₂, hg₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment y z
  obtain ⟨g₃, hg₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment z x
  obtain ⟨q₁, hq₁, hpq₁⟩ :=
    exists_dist_lt_of_hausdorffDist_lt hp (hnear h₁ hg₁).1 (hnear h₁ hg₁).2
  obtain ⟨q₂, hq₂, hq₁₂⟩ := h hg₁ hg₂ hg₃ q₁ hq₁
  obtain ⟨q, hq, hq₂q⟩ : ∃ q ∈ s₂ ∪ s₃, dist q q₂ < R + 1 := by
    rcases hq₂ with hq₂ | hq₂
    · obtain ⟨q, hq, hd⟩ :=
        exists_dist_lt_of_hausdorffDist_lt' hq₂ (hnear h₂ hg₂).1 (hnear h₂ hg₂).2
      exact ⟨q, Or.inl hq, hd⟩
    · obtain ⟨q, hq, hd⟩ :=
        exists_dist_lt_of_hausdorffDist_lt' hq₂ (hnear h₃ hg₃).1 (hnear h₃ hg₃).2
      exact ⟨q, Or.inr hq, hd⟩
  refine ⟨q, hq, ?_⟩
  linarith [dist_triangle4 p q₁ q₂ q, dist_comm q q₂]

/-- A geodesic space with a quasi-isometric embedding into a geodesic space with `δ`-slim triangles
has `δ'`-slim triangles for some `δ'`.

[M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*][bridson1999],
Theorem III.H.1.9; [C. Löh, *Geometric Group Theory*][loeh2017], Corollary 7.2.13. -/
theorem IsQuasiIsometricEmbedding.exists_hasSlimTrianglesWith {f : X → Y}
    (hf : IsQuasiIsometricEmbedding f) [IsGeodesicSpace X] [IsGeodesicSpace Y]
    (h : HasSlimTrianglesWith Y δ) : ∃ δ', HasSlimTrianglesWith X δ' :=
  have : IsQuasiHyperbolic Y := isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith.2 ⟨δ, h⟩
  isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith.1 hf.isQuasiHyperbolic

/-- If `X` is `δ`-hyperbolic and `f : X → Y` is an isometric map such that every point of `Y` is
within `C` of a point of the range of `f`, then `Y` is `(δ + 6 C)`-hyperbolic. -/
theorem IsHyperbolicWith.of_isometry_of_quasiDenseRange {f : X → Y} {C : NNReal}
    (h : IsHyperbolicWith X δ) (hf : Isometry f) (hC : ∀ y, ∃ x, dist (f x) y ≤ C) :
    IsHyperbolicWith Y (δ + 6 * C) := by
  -- Replacing two points by images within `C` of them changes their distance by at most `2 C`,
  -- so a Gromov product, half a sum of three distances, changes by at most `3 C`.
  have hdist (a b : Y) (a' b' : X) (ha : dist (f a') a ≤ C) (hb : dist (f b') b ≤ C) :
      |dist a b - dist a' b'| ≤ 2 * C := by
    rw [← hf.dist_eq a' b', abs_le]
    constructor <;> linarith [dist_triangle4 a (f a') (f b') b, dist_triangle4 (f a') a b (f b'),
      dist_comm (f a') a, dist_comm (f b') b]
  have hgp (a b c : Y) (a' b' c' : X) (ha : dist (f a') a ≤ C) (hb : dist (f b') b ≤ C)
      (hc : dist (f c') c ≤ C) :
      |gromovProduct a b c - gromovProduct a' b' c'| ≤ 3 * C := by
    have h₁ := abs_le.1 (hdist a b a' b' ha hb)
    have h₂ := abs_le.1 (hdist a c a' c' ha hc)
    have h₃ := abs_le.1 (hdist b c b' c' hb hc)
    rw [gromovProduct_eq, gromovProduct_eq, abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
  intro w x y z
  obtain ⟨w', hw⟩ := hC w
  obtain ⟨x', hx⟩ := hC x
  obtain ⟨y', hy⟩ := hC y
  obtain ⟨z', hz⟩ := hC z
  have hxy := abs_le.1 (hgp w x y w' x' y' hw hx hy)
  have hyz := abs_le.1 (hgp w y z w' y' z' hw hy hz)
  have hxz := abs_le.1 (hgp w x z w' x' z' hw hx hz)
  have hmin : min (gromovProduct w x y) (gromovProduct w y z) ≤
      min (gromovProduct w' x' y') (gromovProduct w' y' z') + 3 * C := by
    rw [← min_add_add_right]
    exact min_le_min (by linarith [hxy.1]) (by linarith [hyz.1])
  linarith [h w' x' y' z', hxz.2]

end Metric
