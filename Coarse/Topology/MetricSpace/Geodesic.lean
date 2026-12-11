/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact

/-!
# Geodesics and geodesic spaces

A *geodesic* from `x` to `x'` in a pseudometric space is an isometric map from an interval
`[t, t']` sending `t` to `x` and `t'` to `x'`. A space is *geodesic* if any two points are joined
by a geodesic. A *geodesic segment* from `x` to `x'` is the image of a geodesic from `x` to `x'`.

## Main definitions

* `Metric.IsGeodesic γ t t' x x'`: the map `γ : ℝ → X` is a geodesic on `[t, t']` from `x` to `x'`.
* `Metric.IsGeodesicSegment s x x'`: the set `s` is the image of a geodesic from `x` to `x'`.
* `Metric.IsGeodesicSpace X`: any two points of `X` are joined by a geodesic.

## Main statements

* `Metric.IsGeodesic.piecewise`: a geodesic from `x` to `y` followed by a geodesic from `y` to `z`
  is a geodesic from `x` to `z` if `y` lies between `x` and `z`.
* `Metric.IsGeodesicSegment.dist_add_dist`: a point of a geodesic segment from `x` to `x'` lies
  between `x` and `x'`.
* `Metric.IsGeodesicSegment.exists_dist_eq`: a geodesic segment from `x` to `x'` has a point at
  each distance from `x` up to `dist x x'`.
* `Metric.IsGeodesicSegment.isCompact`: a geodesic segment is compact.

## Implementation notes

A geodesic is a map `γ : ℝ → X` of which only the values on `[t, t']` matter, as for Mathlib's
`Manifold.pathELength`: this avoids subtypes of `ℝ`. The isometry on `[t, t']` forces
`t' - t = dist x x'`. Geodesics are not required to be injective, which matters only in
pseudometric spaces. Where only the points of a geodesic matter, as for the sides of a triangle,
statements use `Metric.IsGeodesicSegment` and leave out the parametrisation.

`Metric.IsGeodesicSpace X` is a class, as `ProperSpace X` is.

## References

* [C. Löh, *Geometric Group Theory: An Introduction*][loeh2017], Definition 5.3.1
* [M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*][bridson1999],
  Definition I.1.3

## Tags

geodesic, geodesic segment, geodesic space, metric space
-/

@[expose] public section

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- A map `γ : ℝ → X` is a **geodesic** on `[t, t']` from `x` to `x'` if it is isometric on
`[t, t']`, with `γ t = x` and `γ t' = x'`. -/
structure IsGeodesic (γ : ℝ → X) (t t' : ℝ) (x x' : X) : Prop where
  le : t ≤ t'
  apply_left : γ t = x
  apply_right : γ t' = x'
  dist_eq : ∀ s ∈ Set.Icc t t', ∀ s' ∈ Set.Icc t t', dist (γ s) (γ s') = |s - s'|

namespace IsGeodesic

variable {γ : ℝ → X} {t t' : ℝ} {x x' : X}

/-- The parameter interval of a geodesic from `x` to `x'` has length `dist x x'`. -/
theorem sub_eq_dist (hγ : IsGeodesic γ t t' x x') : t' - t = dist x x' := by
  have h := hγ.dist_eq t (Set.left_mem_Icc.2 hγ.le) t' (Set.right_mem_Icc.2 hγ.le)
  rw [hγ.apply_left, hγ.apply_right, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hγ.le)] at h
  exact h.symm

/-- A point of a geodesic from `x` to `x'` lies between `x` and `x'`. -/
theorem dist_add_dist (hγ : IsGeodesic γ t t' x x') {s : ℝ} (hs : s ∈ Set.Icc t t') :
    dist x (γ s) + dist (γ s) x' = dist x x' := by
  have h₁ := hγ.dist_eq t (Set.left_mem_Icc.2 hγ.le) s hs
  have h₂ := hγ.dist_eq s hs t' (Set.right_mem_Icc.2 hγ.le)
  rw [hγ.apply_left, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.1)] at h₁
  rw [hγ.apply_right, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)] at h₂
  rw [h₁, h₂, ← hγ.sub_eq_dist]
  ring

/-- A geodesic is continuous on its parameter interval. -/
theorem continuousOn (hγ : IsGeodesic γ t t' x x') : ContinuousOn γ (Set.Icc t t') :=
  (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs s' hs' ↦ by
    rw [hγ.dist_eq s hs s' hs', NNReal.coe_one, one_mul, Real.dist_eq]).continuousOn

/-- The restriction of a geodesic to a subinterval `[a, a']` is a geodesic from `γ a` to
`γ a'`. -/
theorem mono (hγ : IsGeodesic γ t t' x x') {a a' : ℝ} (ha : t ≤ a) (haa' : a ≤ a')
    (ha' : a' ≤ t') : IsGeodesic γ a a' (γ a) (γ a') where
  le := haa'
  apply_left := rfl
  apply_right := rfl
  dist_eq s hs s' hs' :=
    hγ.dist_eq s ⟨ha.trans hs.1, hs.2.trans ha'⟩ s' ⟨ha.trans hs'.1, hs'.2.trans ha'⟩

/-- A geodesic from `x` to `x'`, run backwards, is a geodesic from `x'` to `x`. -/
theorem symm (hγ : IsGeodesic γ t t' x x') :
    IsGeodesic (fun s ↦ γ (t + t' - s)) t t' x' x where
  le := hγ.le
  apply_left := by simpa using hγ.apply_right
  apply_right := by simpa using hγ.apply_left
  dist_eq s hs s' hs' := by
    rw [hγ.dist_eq _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _
      ⟨by linarith [hs'.2], by linarith [hs'.1]⟩, sub_sub_sub_cancel_left, abs_sub_comm]

/-- A geodesic on `[t, t']`, with its parameter shifted by `c`, is a geodesic on
`[t + c, t' + c]`. -/
theorem comp_sub (hγ : IsGeodesic γ t t' x x') (c : ℝ) :
    IsGeodesic (fun s ↦ γ (s - c)) (t + c) (t' + c) x x' where
  le := by linarith [hγ.le]
  apply_left := by simpa using hγ.apply_left
  apply_right := by simpa using hγ.apply_right
  dist_eq s hs s' hs' := by
    rw [hγ.dist_eq _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _
      ⟨by linarith [hs'.1], by linarith [hs'.2]⟩, sub_sub_sub_cancel_right]

/-- A geodesic from `x` to `y` on `[t, t']` followed by a geodesic from `y` to `z` on `[t', t'']`
is a geodesic from `x` to `z` on `[t, t'']` if `y` lies between `x` and `z`. -/
theorem piecewise {γ' : ℝ → X} {t'' : ℝ} {z : X} (hγ : IsGeodesic γ t t' x x')
    (hγ' : IsGeodesic γ' t' t'' x' z) (h : dist x x' + dist x' z = dist x z) :
    IsGeodesic (fun s ↦ if s ≤ t' then γ s else γ' s) t t'' x z := by
  have hl := hγ.sub_eq_dist
  have hl' := hγ'.sub_eq_dist
  -- Two parameters `s ≤ s'` on different sides of `t'`: the distance is at most the length of the
  -- path through `x'`, and at least what the endpoints leave over.
  have hmix {s s' : ℝ} (hs : s ∈ Set.Icc t t') (hs' : s' ∈ Set.Icc t' t'') :
      dist (γ s) (γ' s') = s' - s := by
    have h₁ := hγ.dist_eq t (Set.left_mem_Icc.2 hγ.le) s hs
    have h₂ := hγ.dist_eq s hs t' (Set.right_mem_Icc.2 hγ.le)
    have h₃ := hγ'.dist_eq t' (Set.left_mem_Icc.2 hγ'.le) s' hs'
    have h₄ := hγ'.dist_eq s' hs' t'' (Set.right_mem_Icc.2 hγ'.le)
    rw [hγ.apply_left, abs_sub_comm, abs_of_nonneg (by linarith [hs.1])] at h₁
    rw [hγ.apply_right, abs_of_nonpos (by linarith [hs.2])] at h₂
    rw [hγ'.apply_left, abs_sub_comm, abs_of_nonneg (by linarith [hs'.1])] at h₃
    rw [hγ'.apply_right, abs_of_nonpos (by linarith [hs'.2])] at h₄
    refine le_antisymm ?_ ?_
    · linarith [dist_triangle (γ s) x' (γ' s')]
    · linarith [dist_triangle4 x (γ s) (γ' s') z]
  have hle {s s' : ℝ} (hs : s ∈ Set.Icc t t'') (hs' : s' ∈ Set.Icc t t'') (hss' : s ≤ s') :
      dist (if s ≤ t' then γ s else γ' s) (if s' ≤ t' then γ s' else γ' s') = s' - s := by
    split_ifs with h₁ h₂ h₂
    · rw [hγ.dist_eq s ⟨hs.1, h₁⟩ s' ⟨hs'.1, h₂⟩, abs_of_nonpos (by linarith)]
      ring
    · exact hmix ⟨hs.1, h₁⟩ ⟨by linarith, hs'.2⟩
    · linarith
    · rw [hγ'.dist_eq s ⟨by linarith, hs.2⟩ s' ⟨by linarith, hs'.2⟩, abs_of_nonpos (by linarith)]
      ring
  refine ⟨hγ.le.trans hγ'.le, by simp [hγ.le, hγ.apply_left], ?_, fun s hs s' hs' ↦ ?_⟩
  · split_ifs with h'
    · have ht : t'' = t' := le_antisymm h' hγ'.le
      rw [← hγ'.apply_right, ht, hγ.apply_right, hγ'.apply_left]
    · exact hγ'.apply_right
  · rcases le_total s s' with hss' | hss'
    · rw [hle hs hs' hss', abs_of_nonpos (by linarith)]
      ring
    · rw [dist_comm, hle hs' hs hss', abs_of_nonneg (by linarith)]

end IsGeodesic

/-- A set `s` is a **geodesic segment** from `x` to `x'` if it is the image of a geodesic from `x`
to `x'`. -/
def IsGeodesicSegment (s : Set X) (x x' : X) : Prop :=
  ∃ (γ : ℝ → X) (t t' : ℝ), IsGeodesic γ t t' x x' ∧ γ '' Set.Icc t t' = s

/-- The image of a geodesic from `x` to `x'` is a geodesic segment from `x` to `x'`. -/
theorem IsGeodesic.isGeodesicSegment {γ : ℝ → X} {t t' : ℝ} {x x' : X}
    (hγ : IsGeodesic γ t t' x x') : IsGeodesicSegment (γ '' Set.Icc t t') x x' :=
  ⟨γ, t, t', hγ, rfl⟩

namespace IsGeodesicSegment

variable {s : Set X} {x x' : X}

/-- A geodesic segment from `x` to `x'` contains `x`. -/
theorem left_mem (hs : IsGeodesicSegment s x x') : x ∈ s := by
  obtain ⟨γ, t, t', hγ, rfl⟩ := hs
  exact ⟨t, Set.left_mem_Icc.2 hγ.le, hγ.apply_left⟩

/-- A geodesic segment from `x` to `x'` contains `x'`. -/
theorem right_mem (hs : IsGeodesicSegment s x x') : x' ∈ s := by
  obtain ⟨γ, t, t', hγ, rfl⟩ := hs
  exact ⟨t', Set.right_mem_Icc.2 hγ.le, hγ.apply_right⟩

/-- A geodesic segment from `x` to `x'` is a geodesic segment from `x'` to `x`. -/
theorem symm (hs : IsGeodesicSegment s x x') : IsGeodesicSegment s x' x := by
  obtain ⟨γ, t, t', hγ, rfl⟩ := hs
  refine ⟨_, t, t', hγ.symm, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨t + t' - σ, ⟨by linarith [hσ.2], by linarith [hσ.1]⟩, rfl⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨t + t' - σ, ⟨by linarith [hσ.2], by linarith [hσ.1]⟩, by simp⟩

/-- A geodesic segment is compact. -/
theorem isCompact (hs : IsGeodesicSegment s x x') : IsCompact s := by
  obtain ⟨γ, t, t', hγ, rfl⟩ := hs
  exact isCompact_Icc.image_of_continuousOn hγ.continuousOn

/-- A point of a geodesic segment from `x` to `x'` lies between `x` and `x'`. -/
theorem dist_add_dist (hs : IsGeodesicSegment s x x') {p : X} (hp : p ∈ s) :
    dist x p + dist p x' = dist x x' := by
  obtain ⟨γ, t, t', hγ, rfl⟩ := hs
  obtain ⟨σ, hσ, rfl⟩ := hp
  exact hγ.dist_add_dist hσ

/-- A geodesic segment from `x` to `x'` has a point at each distance `r` from `x` with
`0 ≤ r ≤ dist x x'`. -/
theorem exists_dist_eq (hs : IsGeodesicSegment s x x') {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ dist x x') : ∃ q ∈ s, dist x q = r := by
  obtain ⟨γ, t, t', hγ, rfl⟩ := hs
  have ht := hγ.sub_eq_dist
  have hmem : t + r ∈ Set.Icc t t' := ⟨by linarith, by linarith⟩
  refine ⟨γ (t + r), ⟨t + r, hmem, rfl⟩, ?_⟩
  have h := hγ.dist_eq t (Set.left_mem_Icc.2 hγ.le) (t + r) hmem
  rwa [hγ.apply_left, sub_add_cancel_left, abs_neg, abs_of_nonneg hr] at h

end IsGeodesicSegment

/-- A pseudometric space is **geodesic** if any two points are joined by a geodesic. -/
class IsGeodesicSpace (X : Type*) [PseudoMetricSpace X] : Prop where
  exists_isGeodesic : ∀ x x' : X, ∃ (γ : ℝ → X) (t t' : ℝ), IsGeodesic γ t t' x x'

/-- In a geodesic space, any two points are joined by a geodesic segment. -/
theorem IsGeodesicSpace.exists_isGeodesicSegment [IsGeodesicSpace X] (x x' : X) :
    ∃ s : Set X, IsGeodesicSegment s x x' :=
  let ⟨_, _, _, hγ⟩ := exists_isGeodesic x x'
  ⟨_, hγ.isGeodesicSegment⟩

end Metric
