/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Analysis.Normed.Module.CoarselyGeodesic
public import Coarse.Geometry.Group.SvarcMilnor
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# `ℤⁿ` is quasi-isometric to `ℝⁿ`

`ℤⁿ` acts on `ℝⁿ` by translations, isometrically, metrically properly and coboundedly, so by the
Švarc–Milnor lemma its word metric is quasi-isometric to the Euclidean space.

## Main statements

* `Int.quasiIsometric_pi_euclideanSpace`: `ℤⁿ` with a word metric is quasi-isometric to `ℝⁿ`.

## Implementation notes

`ℤⁿ` is the `WithWordMetric` of an additive generating family of `Fin n → ℤ`, whose own metric is
the sup metric.

## References

* [C. Löh, *Geometric Group Theory: An Introduction*][loeh2017], Example 5.2.8

## Tags

Švarc–Milnor lemma, integer lattice, Euclidean space, quasi-isometry
-/

@[expose] public section

/-- `ℤⁿ` with the word metric of a finite generating family is quasi-isometric to `ℝⁿ`.

[C. Löh, *Geometric Group Theory*][loeh2017], Example 5.2.8. -/
theorem Int.quasiIsometric_pi_euclideanSpace {n : ℕ} {ι : Type*} [Finite ι]
    (P : AddGroup.Generators (Fin n → ℤ) ι) :
    Metric.QuasiIsometric P.WithWordMetric (EuclideanSpace ℝ (Fin n)) := by
  -- `ℤⁿ` acts on `ℝⁿ` by translations.
  let e : (Fin n → ℤ) →+ EuclideanSpace ℝ (Fin n) :=
    AddMonoidHom.mk' (fun v ↦ WithLp.toLp 2 fun i ↦ (v i : ℝ)) fun v w ↦ by ext; simp
  let _ : AddAction (Fin n → ℤ) (EuclideanSpace ℝ (Fin n)) := AddAction.compHom _ e
  have : IsIsometricVAdd (Fin n → ℤ) (EuclideanSpace ℝ (Fin n)) :=
    ⟨fun v ↦ isometry_vadd (EuclideanSpace ℝ (Fin n)) (e v)⟩
  -- Metrically proper: if `e v + a = b` with `a, b ∈ s`, the coordinates of `v` are at most
  -- `diam s` in absolute value.
  have : IsMetricallyProperVAdd (Fin n → ℤ) (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨fun s hs ↦ ?_⟩
    set D := Metric.diam s
    refine (Set.Finite.pi (t := fun _ ↦ Set.Icc (-⌈D⌉) ⌈D⌉) fun _ ↦ Set.finite_Icc _ _).subset ?_
    rintro v ⟨_, ⟨a, ha, rfl⟩, hb⟩ i -
    have hv : |(v i : ℝ)| ≤ D := by
      have h₁ := Metric.dist_le_diam_of_mem hs hb ha
      change dist (e v + a) a ≤ D at h₁
      rw [dist_add_self_left] at h₁
      simpa [e] using (PiLp.norm_apply_le (e v) i).trans h₁
    obtain ⟨hv₁, hv₂⟩ := abs_le.1 hv
    have hD := Int.le_ceil D
    have h₁ : (-⌈D⌉ : ℝ) ≤ v i := by linarith
    have h₂ : (v i : ℝ) ≤ ⌈D⌉ := by linarith
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  -- Cobounded: the translates of the unit cube cover `ℝⁿ`.
  have : IsCoboundedVAdd (Fin n → ℤ) (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨WithLp.toLp 2 '' Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1,
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)).isBounded,
      Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨fun i ↦ ⌊x.ofLp i⌋, ?_⟩⟩
    refine Set.mem_vadd_set.2 ⟨WithLp.toLp 2 fun i ↦ Int.fract (x.ofLp i),
      ⟨_, fun i _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, ?_⟩
    change e _ + _ = x
    ext i
    simp [e, Int.floor_add_fract]
  exact ⟨_, P.isQuasiIsometry_vadd_const (0 : EuclideanSpace ℝ (Fin n))⟩
