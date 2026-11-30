/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Topology.MetricSpace.Geodesic
public import Coarse.Topology.MetricSpace.Hyperbolic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Slim triangles

A geodesic triangle is `δ`-slim if every point of each side is within distance `δ` of a point of
one of the other two sides. On a geodesic space, having `δ`-slim triangles for some `δ` is
equivalent to the four-point condition.

## Main definitions

* `Metric.HasSlimTrianglesWith X δ`: every geodesic triangle in `X` is `δ`-slim.

## Main statements

* `Metric.HasSlimTrianglesWith.infDist_le_gromovProduct_add`: in a geodesic space with `δ`-slim
  triangles, the distance from `p` to a geodesic segment from `x` to `y` is at most
  `gromovProduct p x y + 2 * δ`.
* `Metric.HasSlimTrianglesWith.isHyperbolicWith`: a geodesic space with `δ`-slim triangles is
  `3 * δ`-hyperbolic.
* `Metric.IsHyperbolicWith.exists_dist_le_gromovProduct_add`: in a `δ`-hyperbolic space, every
  point `p` is within `gromovProduct p x y + 2 * δ` of a point of a geodesic segment from `x` to
  `y`.
* `Metric.IsHyperbolicWith.hasSlimTrianglesWith`: a `δ`-hyperbolic space has `3 * δ`-slim
  triangles.
* `Metric.isHyperbolic_iff_exists_hasSlimTrianglesWith`: a geodesic space is hyperbolic if and only
  if it has `δ`-slim triangles for some `δ`.

## Implementation notes

`HasSlimTrianglesWith` asks the condition for the first side of every triangle only; the other
sides are the first sides of the rotated triangles.

## References

* [C. Löh, *Geometric Group Theory: An Introduction*][loeh2017], Exercise 7.E.10
* [M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*][bridson1999],
  Proposition III.H.1.22
* [C. Druțu, M. Kapovich, *Geometric Group Theory*][drutu2018], Lemma 11.22

## Tags

slim triangles, Rips condition, Gromov hyperbolic space, geodesic space
-/

@[expose] public section

namespace Metric

variable {X : Type*} {δ : ℝ} [PseudoMetricSpace X]

/-! ### Slim triangles -/

/-- A pseudometric space has **`δ`-slim triangles** if for every geodesic triangle, every point of
one side is within distance `δ` of a point of one of the other two sides.

[C. Löh, *Geometric Group Theory*][loeh2017], Definition 7.2.1. -/
def HasSlimTrianglesWith (X : Type*) [PseudoMetricSpace X] (δ : ℝ) : Prop :=
  ∀ ⦃x y z : X⦄ ⦃a b c : Set X⦄,
    IsGeodesicSegment a x y → IsGeodesicSegment b y z → IsGeodesicSegment c z x →
    ∀ p ∈ a, ∃ q ∈ b ∪ c, dist p q ≤ δ

/-- In a nonempty geodesic space, a constant for slim triangles is nonnegative, as a degenerate
triangle shows. -/
theorem HasSlimTrianglesWith.nonneg [IsGeodesicSpace X] [Nonempty X]
    (h : HasSlimTrianglesWith X δ) : 0 ≤ δ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨T, hT⟩ := IsGeodesicSpace.exists_isGeodesicSegment x₀ x₀
  obtain ⟨q, -, hq⟩ := h hT hT hT x₀ hT.left_mem
  exact dist_nonneg.trans hq

/-- In a geodesic space with `δ`-slim triangles, every point `p` is within
`gromovProduct p x y + 2 * δ` of a geodesic segment from `x` to `y`.

[C. Druțu, M. Kapovich, *Geometric Group Theory*][drutu2018], Lemma 11.22. -/
theorem HasSlimTrianglesWith.infDist_le_gromovProduct_add [IsGeodesicSpace X]
    (h : HasSlimTrianglesWith X δ) {s : Set X} {x y : X} (hs : IsGeodesicSegment s x y) (p : X) :
    infDist p s ≤ gromovProduct p x y + 2 * δ := by
  -- A triangle with sides `s`, a geodesic segment `b` from `y` to `p` and one `c` from `p` to `x`.
  obtain ⟨γb, tb, tb', hγb⟩ := IsGeodesicSpace.exists_isGeodesic y p
  obtain ⟨γc, tc, tc', hγc⟩ := IsGeodesicSpace.exists_isGeodesic p x
  have hb : IsGeodesicSegment (γb '' Set.Icc tb tb') y p := hγb.isGeodesicSegment
  have hc : IsGeodesicSegment (γc '' Set.Icc tc tc') p x := hγc.isGeodesicSegment
  generalize γb '' Set.Icc tb tb' = b at hb
  generalize γc '' Set.Icc tc tc' = c at hc
  have hslim := h hs hb hc
  have : Nonempty X := ⟨x⟩
  have hδ : 0 ≤ δ := h.nonneg
  obtain ⟨γ, t, t', hγ, rfl⟩ := hs
  -- The parameters of points within `δ` of `c`, respectively of `b`, form two closed sets that
  -- cover `[t, t']`; the first contains `t` and the second `t'`.
  have hcl (u : Set X) : IsClosed (Set.Icc t t' ∩ (fun τ ↦ infDist (γ τ) u) ⁻¹' Set.Iic δ) :=
    ((continuous_infDist_pt u).comp_continuousOn hγ.continuousOn).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hcov : Set.Icc t t' ⊆ (Set.Icc t t' ∩ (fun τ ↦ infDist (γ τ) c) ⁻¹' Set.Iic δ) ∪
      (Set.Icc t t' ∩ (fun τ ↦ infDist (γ τ) b) ⁻¹' Set.Iic δ) := fun τ hτ ↦ by
    obtain ⟨q, hq | hq, hpq⟩ := hslim (γ τ) ⟨τ, hτ, rfl⟩
    · exact Or.inr ⟨hτ, (infDist_le_dist_of_mem hq).trans hpq⟩
    · exact Or.inl ⟨hτ, (infDist_le_dist_of_mem hq).trans hpq⟩
  have hl : (Set.Icc t t' ∩ (Set.Icc t t' ∩ (fun τ ↦ infDist (γ τ) c) ⁻¹' Set.Iic δ)).Nonempty :=
    ⟨t, Set.left_mem_Icc.2 hγ.le, Set.left_mem_Icc.2 hγ.le, by
      simpa [hγ.apply_left, infDist_zero_of_mem hc.right_mem] using hδ⟩
  have hr : (Set.Icc t t' ∩ (Set.Icc t t' ∩ (fun τ ↦ infDist (γ τ) b) ⁻¹' Set.Iic δ)).Nonempty :=
    ⟨t', Set.right_mem_Icc.2 hγ.le, Set.right_mem_Icc.2 hγ.le, by
      simpa [hγ.apply_right, infDist_zero_of_mem hb.left_mem] using hδ⟩
  -- As `[t, t']` is connected, some `γ τ` is within `δ` of a point of `c` and of a point of `b`.
  obtain ⟨τ, hτ, ⟨-, hτc⟩, -, hτb⟩ :=
    isPreconnected_closed_iff.1 isPreconnected_Icc _ _ (hcl c) (hcl b) hcov hl hr
  obtain ⟨a, ha, hza⟩ := hc.isCompact.exists_infDist_eq_dist ⟨_, hc.left_mem⟩ (γ τ)
  obtain ⟨a', ha', hza'⟩ := hb.isCompact.exists_infDist_eq_dist ⟨_, hb.left_mem⟩ (γ τ)
  rw [Set.mem_preimage, Set.mem_Iic] at hτc hτb
  have h₁ := hc.dist_add_dist ha
  have h₂ := hb.dist_add_dist ha'
  have h₃ := hγ.dist_add_dist hτ
  refine (infDist_le_dist_of_mem (Set.mem_image_of_mem γ hτ)).trans ?_
  rw [gromovProduct_eq]
  linarith [dist_triangle p a (γ τ), dist_triangle x a (γ τ), dist_triangle p a' (γ τ),
    dist_triangle y a' (γ τ), dist_comm a (γ τ), dist_comm a' (γ τ), dist_comm x a,
    dist_comm p a', dist_comm y p, dist_comm y (γ τ)]

/-- A geodesic space with `δ`-slim triangles satisfies the four-point condition with constant
`3 * δ`. -/
theorem HasSlimTrianglesWith.isHyperbolicWith [IsGeodesicSpace X]
    (h : HasSlimTrianglesWith X δ) : IsHyperbolicWith X (3 * δ) := by
  intro w x y z
  -- A triangle with sides `a` from `x` to `z`, `b` from `z` to `y` and `c` from `y` to `x`.
  obtain ⟨γa, ta, ta', hγa⟩ := IsGeodesicSpace.exists_isGeodesic x z
  obtain ⟨γb, tb, tb', hγb⟩ := IsGeodesicSpace.exists_isGeodesic z y
  obtain ⟨γc, tc, tc', hγc⟩ := IsGeodesicSpace.exists_isGeodesic y x
  have ha : IsGeodesicSegment (γa '' Set.Icc ta ta') x z := hγa.isGeodesicSegment
  have hb : IsGeodesicSegment (γb '' Set.Icc tb tb') z y := hγb.isGeodesicSegment
  have hc : IsGeodesicSegment (γc '' Set.Icc tc tc') y x := hγc.isGeodesicSegment
  generalize γa '' Set.Icc ta ta' = a at ha
  generalize γb '' Set.Icc tb tb' = b at hb
  generalize γc '' Set.Icc tc tc' = c at hc
  -- A point `p` of `a` nearest to `w`, and a point `q` of another side within `δ` of `p`.
  obtain ⟨p, hp, hwp⟩ := ha.isCompact.exists_infDist_eq_dist ⟨_, ha.left_mem⟩ w
  have hwa := h.infDist_le_gromovProduct_add ha w
  obtain ⟨q, hq | hq, hpq⟩ := h ha hb hc p hp
  · -- `q` lies between `z` and `y`, so `gromovProduct w y z ≤ dist w q`.
    have hq' := hb.dist_add_dist hq
    have hwq : gromovProduct w y z ≤ dist w q := by
      rw [gromovProduct_eq]
      linarith [dist_triangle w q y, dist_triangle w q z, dist_comm z q, dist_comm y z]
    linarith [min_le_right (gromovProduct w x y) (gromovProduct w y z), dist_triangle w p q]
  · -- `q` lies between `y` and `x`, so `gromovProduct w x y ≤ dist w q`.
    have hq' := hc.dist_add_dist hq
    have hwq : gromovProduct w x y ≤ dist w q := by
      rw [gromovProduct_eq]
      linarith [dist_triangle w q x, dist_triangle w q y, dist_comm y q, dist_comm x y]
    linarith [min_le_left (gromovProduct w x y) (gromovProduct w y z), dist_triangle w p q]

/-- In a space satisfying the four-point condition with constant `δ`, every point `p` is within
`gromovProduct p x y + 2 * δ` of a point of a geodesic segment from `x` to `y`. -/
theorem IsHyperbolicWith.exists_dist_le_gromovProduct_add (h : IsHyperbolicWith X δ) {s : Set X}
    {x y : X} (hs : IsGeodesicSegment s x y) (p : X) :
    ∃ q ∈ s, dist p q ≤ gromovProduct p x y + 2 * δ := by
  -- The point `q` of the segment at distance `gromovProduct x p y` from `x`.
  obtain ⟨q, hq, hxq⟩ := hs.exists_dist_eq (gromovProduct_nonneg x p y)
    (gromovProduct_le_dist_right x p y)
  have hqy := hs.dist_add_dist hq
  -- The four-point condition at `x` and at `y`, for the points `p`, `q` and the other endpoint.
  have h₁ := h x p y q
  have h₂ := h y p x q
  have e₁ : gromovProduct x p y ≤ gromovProduct x y q := by
    simp only [gromovProduct_eq] at hxq ⊢
    linarith [dist_comm y q]
  have e₂ : gromovProduct y p x ≤ gromovProduct y x q := by
    simp only [gromovProduct_eq] at hxq ⊢
    linarith [dist_comm y q, dist_comm y x, dist_comm y p, dist_comm p x]
  rw [min_eq_left e₁] at h₁
  rw [min_eq_left e₂] at h₂
  refine ⟨q, hq, ?_⟩
  simp only [gromovProduct_eq] at hxq h₁ h₂ ⊢
  linarith [dist_comm y q, dist_comm y x, dist_comm y p, dist_comm p x]

/-- A space satisfying the four-point condition with constant `δ` has `3 * δ`-slim triangles. -/
theorem IsHyperbolicWith.hasSlimTrianglesWith (h : IsHyperbolicWith X δ) :
    HasSlimTrianglesWith X (3 * δ) := by
  intro x y z a b c ha hb hc p hp
  -- As `p` lies between `x` and `y`, the four-point condition at `p` makes one of
  -- `gromovProduct p x z` and `gromovProduct p z y` at most `δ`.
  have hp' := ha.dist_add_dist hp
  have h₀ := h p x z y
  have hxy : gromovProduct p x y = 0 := by
    rw [gromovProduct_eq]
    linarith [dist_comm p x]
  rw [hxy] at h₀
  rcases min_le_iff.1 (sub_nonpos.1 h₀) with h' | h'
  · obtain ⟨q, hq, hpq⟩ := h.exists_dist_le_gromovProduct_add hc p
    rw [gromovProduct_comm] at hpq
    exact ⟨q, Or.inr hq, by linarith⟩
  · obtain ⟨q, hq, hpq⟩ := h.exists_dist_le_gromovProduct_add hb p
    rw [gromovProduct_comm] at hpq
    exact ⟨q, Or.inl hq, by linarith⟩

/-- A geodesic space is hyperbolic if and only if it has `δ`-slim triangles for some `δ`.

[C. Löh, *Geometric Group Theory*][loeh2017], Exercise 7.E.10;
[M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*][bridson1999],
Proposition III.H.1.22. -/
theorem isHyperbolic_iff_exists_hasSlimTrianglesWith [IsGeodesicSpace X] :
    IsHyperbolic X ↔ ∃ δ, HasSlimTrianglesWith X δ :=
  ⟨fun ⟨δ, h⟩ ↦ ⟨3 * δ, h.hasSlimTrianglesWith⟩, fun ⟨δ, h⟩ ↦ ⟨3 * δ, h.isHyperbolicWith⟩⟩

end Metric
