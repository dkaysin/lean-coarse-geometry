/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Topology.MetricSpace.QuasiGeodesic

/-!
# Slim quasi-geodesic triangles and quasi-hyperbolic spaces

A *`(c, b)`-quasi-geodesic triangle* consists of three points and `(c, b)`-quasi-geodesic segments
between them, its sides. It is *`δ`-slim* if every point of each side is within distance `δ` of a
point of one of the other two sides. A space is *quasi-hyperbolic* if it is coarsely geodesic and,
for all `c, b`, its `(c, b)`-quasi-geodesic triangles are uniformly slim.

## Main definitions

* `Metric.HasSlimQuasiGeodesicTrianglesWith X c b δ`: every `(c, b)`-quasi-geodesic triangle in
  `X` is `δ`-slim.
* `Metric.IsQuasiHyperbolic X`: `X` is quasi-hyperbolic.

## Main statements

* `Metric.IsQuasiIsometricEmbeddingWith.isQuasiGeodesicWith_comp`: a quasi-isometric embedding
  maps quasi-geodesics to quasi-geodesics.
* `Metric.IsQuasiIsometricEmbedding.isQuasiHyperbolic`: a coarsely geodesic space with a
  quasi-isometric embedding into a quasi-hyperbolic space is quasi-hyperbolic.

## Implementation notes

As for `Metric.HasSlimTrianglesWith`, the condition is asked for the first side of every triangle
only; the other sides are the first sides of the rotated triangles. The constants `c` and `b` may
be `0`; a `(1, 0)`-quasi-geodesic is a geodesic.

`Metric.IsQuasiHyperbolic` is a class extending `Metric.IsCoarselyGeodesicSpace`. It asks for
this chain condition where Löh asks for a quasi-geodesic space (the two are equivalent,
`Metric.isCoarselyGeodesicSpace_iff_isQuasiGeodesicSpace`), and for slim triangles for all `c, b`
where Löh asks for all large enough `c, b` (equivalent, since quasi-geodesics stay quasi-geodesics
for larger constants).

## References

* [C. Löh, *Geometric Group Theory: An Introduction*][loeh2017], Definition 7.2.5,
  Definition 7.2.6, Proposition 7.2.9
* [M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*][bridson1999],
  Section III.H.1, before Corollary 1.8

## Tags

quasi-geodesic triangle, slim triangles, quasi-hyperbolic space, hyperbolic space
-/

@[expose] public section

open scoped NNReal

namespace Metric

/-- A pseudometric space has **`δ`-slim `(c, b)`-quasi-geodesic triangles** if for every
`(c, b)`-quasi-geodesic triangle, every point of one side is within distance `δ` of a point of one
of the other two sides.

[C. Löh, *Geometric Group Theory*][loeh2017], Definition 7.2.5. -/
def HasSlimQuasiGeodesicTrianglesWith (X : Type*) [PseudoMetricSpace X] (c b : ℝ≥0) (δ : ℝ) :
    Prop :=
  ∀ ⦃x y z : X⦄ ⦃s₁ s₂ s₃ : Set X⦄,
    IsQuasiGeodesicSegmentWith c b s₁ x y →
    IsQuasiGeodesicSegmentWith c b s₂ y z →
    IsQuasiGeodesicSegmentWith c b s₃ z x →
    ∀ p ∈ s₁, ∃ q ∈ s₂ ∪ s₃, dist p q ≤ δ

/-- A pseudometric space is **quasi-hyperbolic** if it is coarsely geodesic and, for all `c, b`,
there is `δ` such that its `(c, b)`-quasi-geodesic triangles are `δ`-slim.

[C. Löh, *Geometric Group Theory*][loeh2017], Definition 7.2.6, with a coarsely geodesic space in
place of a quasi-geodesic one. -/
class IsQuasiHyperbolic (X : Type*) [PseudoMetricSpace X] : Prop
    extends IsCoarselyGeodesicSpace X where
  exists_hasSlimQuasiGeodesicTrianglesWith :
    ∀ c b : ℝ≥0, ∃ δ, HasSlimQuasiGeodesicTrianglesWith X c b δ

section QuasiIsometricEmbedding

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {c₀ b₀ : ℝ≥0} {f : X → Y}

/-- A `(c₀, b₀)`-quasi-isometric embedding maps `(c, b)`-quasi-geodesics to
`((c₀ + 1) * (c + 1), c₀ * b + b₀ + (c₀ * b₀ + b))`-quasi-geodesics. -/
theorem IsQuasiIsometricEmbeddingWith.isQuasiGeodesicWith_comp
    (hf : IsQuasiIsometricEmbeddingWith c₀ b₀ f) {c b : ℝ≥0} {γ : ℝ → X} {t t' : ℝ} {x x' : X}
    (hγ : IsQuasiGeodesicWith c b γ t t' x x') :
    IsQuasiGeodesicWith ((c₀ + 1) * (c + 1)) (c₀ * b + b₀ + (c₀ * b₀ + b)) (f ∘ γ) t t'
      (f x) (f x') where
  le := hγ.le
  apply_left := by simp [hγ.apply_left]
  apply_right := by simp [hγ.apply_right]
  dist_le s hs s' hs' := by
    have h₁ := hf.coarseLipschitzWith (γ s) (γ s')
    have h₂ := hγ.dist_le s hs s' hs'
    have h₃ : (0 : ℝ) ≤ |s - s'| := abs_nonneg _
    simp only [Function.comp_apply]
    push_cast at h₁ h₂ ⊢
    nlinarith [c₀.coe_nonneg, c.coe_nonneg, b.coe_nonneg, b₀.coe_nonneg,
      mul_le_mul_of_nonneg_left h₂ c₀.coe_nonneg]
  le_dist s hs s' hs' := by
    have h₁ := hf.coarseAntilipschitzWith (γ s) (γ s')
    have h₂ := hγ.le_dist s hs s' hs'
    have h₃ : (0 : ℝ) ≤ dist (f (γ s)) (f (γ s')) := dist_nonneg
    simp only [Function.comp_apply]
    push_cast at h₁ h₂ ⊢
    have hc₀ := c₀.coe_nonneg
    have hc := c.coe_nonneg
    have hb := b.coe_nonneg
    have hb₀ := b₀.coe_nonneg
    have hA := mul_le_mul_of_nonneg_left h₁ hc
    have hB : (c : ℝ) * c₀ * dist (f (γ s)) (f (γ s')) ≤
        (c₀ + 1) * (c + 1) * dist (f (γ s)) (f (γ s')) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h₃
    have hC : (c : ℝ) * (c₀ * b₀ + b) ≤ (c₀ + 1) * (c + 1) * (c₀ * b + b₀ + (c₀ * b₀ + b)) :=
      mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
    nlinarith

/-- The image of a `(c, b)`-quasi-geodesic segment under a `(c₀, b₀)`-quasi-isometric embedding
is a `((c₀ + 1) * (c + 1), c₀ * b + b₀ + (c₀ * b₀ + b))`-quasi-geodesic segment. -/
theorem IsQuasiIsometricEmbeddingWith.isQuasiGeodesicSegmentWith_image
    (hf : IsQuasiIsometricEmbeddingWith c₀ b₀ f) {c b : ℝ≥0} {s : Set X} {x x' : X}
    (hs : IsQuasiGeodesicSegmentWith c b s x x') :
    IsQuasiGeodesicSegmentWith ((c₀ + 1) * (c + 1)) (c₀ * b + b₀ + (c₀ * b₀ + b)) (f '' s)
      (f x) (f x') := by
  obtain ⟨γ, t, t', hγ, rfl⟩ := hs
  exact ⟨f ∘ γ, t, t', hf.isQuasiGeodesicWith_comp hγ, by rw [Set.image_comp]⟩

/-- A coarsely geodesic space with a quasi-isometric embedding into a quasi-hyperbolic space is
quasi-hyperbolic.

[C. Löh, *Geometric Group Theory*][loeh2017], Proposition 7.2.9. -/
theorem IsQuasiIsometricEmbedding.isQuasiHyperbolic (hf : IsQuasiIsometricEmbedding f)
    [IsCoarselyGeodesicSpace X] [IsQuasiHyperbolic Y] : IsQuasiHyperbolic X := by
  obtain ⟨c₀, b₀, hf⟩ := hf
  refine { exists_hasSlimQuasiGeodesicTrianglesWith := fun c b ↦ ?_ }
  obtain ⟨δ, hδ⟩ := IsQuasiHyperbolic.exists_hasSlimQuasiGeodesicTrianglesWith (X := Y)
    ((c₀ + 1) * (c + 1)) (c₀ * b + b₀ + (c₀ * b₀ + b))
  refine ⟨c₀ * δ + c₀ * b₀, fun x y z s₁ s₂ s₃ h₁ h₂ h₃ p hp ↦ ?_⟩
  obtain ⟨q', hq', hpq'⟩ := hδ (hf.isQuasiGeodesicSegmentWith_image h₁)
    (hf.isQuasiGeodesicSegmentWith_image h₂) (hf.isQuasiGeodesicSegmentWith_image h₃) (f p)
    (Set.mem_image_of_mem f hp)
  rw [← Set.image_union] at hq'
  obtain ⟨q, hq, rfl⟩ := hq'
  refine ⟨q, hq, ?_⟩
  have := hf.coarseAntilipschitzWith p q
  push_cast at this
  nlinarith [c₀.coe_nonneg]

end QuasiIsometricEmbedding

end Metric
