/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Topology.MetricSpace.CoarseLipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Maps at finite distance from each other

Two maps `f g : α → β` into a pseudometric space have *finite distance* from each other if the
distance between `f x` and `g x` is bounded independently of `x`. In large scale geometry such
maps are regarded as the same: a quasi-isometry is a quasi-isometric embedding that is invertible
up to finite distance.

## Main definitions

* `Metric.HasFiniteDist f g`: there is a constant `c` with `dist (f x) (g x) ≤ c` for all `x`.

## Main statements

* `Metric.HasFiniteDist.refl`, `Metric.HasFiniteDist.symm`, `Metric.HasFiniteDist.trans`:
  having finite distance is an equivalence relation on maps.
* `Metric.HasFiniteDist.comp_left`: postcomposition with a coarse Lipschitz map preserves finite
  distance.

## Implementation notes

The domain of the maps is an arbitrary type, since only the distance of the codomain is used.

## References

* [C. Löh, *Geometric Group Theory: An Introduction*][loeh2017], Definition 5.1.6

## Tags

finite distance, bounded distance, quasi-isometry, coarse geometry, geometric group theory
-/

@[expose] public section

open scoped NNReal

namespace Metric

variable {α β : Type*} [PseudoMetricSpace β] {f g k : α → β}

/-- Two maps `f` and `g` into a pseudometric space have **finite distance** from each other if
there is a constant `c` such that `dist (f x) (g x) ≤ c` for all `x`.

[C. Löh, *Geometric Group Theory*][loeh2017], Definition 5.1.6. -/
def HasFiniteDist (f g : α → β) : Prop :=
  ∃ c : ℝ≥0, ∀ x, dist (f x) (g x) ≤ c

namespace HasFiniteDist

@[refl]
protected theorem refl (f : α → β) : HasFiniteDist f f :=
  ⟨0, fun x ↦ (dist_self (f x)).le⟩

protected theorem rfl : HasFiniteDist f f :=
  .refl f

@[symm]
protected theorem symm (h : HasFiniteDist f g) : HasFiniteDist g f :=
  let ⟨c, hc⟩ := h
  ⟨c, fun x ↦ (dist_comm (g x) (f x)).trans_le (hc x)⟩

@[trans]
protected theorem trans (hfg : HasFiniteDist f g) (hgk : HasFiniteDist g k) :
    HasFiniteDist f k :=
  let ⟨c₁, h₁⟩ := hfg
  let ⟨c₂, h₂⟩ := hgk
  ⟨c₁ + c₂, fun x ↦ (dist_triangle (f x) (g x) (k x)).trans (add_le_add (h₁ x) (h₂ x))⟩

/-- Precomposition with any map preserves finite distance, with the same constant. -/
theorem comp_right {γ : Type*} (h : HasFiniteDist f g) (k : γ → α) :
    HasFiniteDist (f ∘ k) (g ∘ k) :=
  let ⟨c, hc⟩ := h
  ⟨c, fun x ↦ hc (k x)⟩

/-- Postcomposition with an `(L, C)`-coarse Lipschitz map preserves finite distance: distance `D`
becomes `L * D + C`.

[C. Löh, *Geometric Group Theory*][loeh2017], Proposition 5.1.11 (3). -/
theorem comp_left {ι γ : Type*} [PseudoMetricSpace γ] {g : β → γ} {k k' : ι → β} {L C : ℝ≥0}
    (h : HasFiniteDist k k') (hg : CoarseLipschitzWith L C g) :
    HasFiniteDist (g ∘ k) (g ∘ k') :=
  let ⟨D, hD⟩ := h
  ⟨L * D + C, fun x ↦ by grw [Function.comp_apply, Function.comp_apply, hg.dist_le (k x), hD]; simp⟩

end HasFiniteDist

end Metric
