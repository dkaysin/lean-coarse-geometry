/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Topology.CoarseSpace.Connected
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-!
# Sets bounded modulo a group action

For a group `H` acting on a coarse space `X`, a subset of `X` is bounded modulo `H` if it lies in
the union of the translates of a coarsely bounded set.

## Main definitions

* `CoarseSpace.IsCoarselyBoundedMod H s`: the set `s` lies in `⋃ h : H, h • B` for a coarsely
  bounded set `B`.

## Main statements

* `CoarseSpace.IsCoarselyBoundedMod.union`: in a connected coarse space, the union of two sets
  bounded modulo `H` is bounded modulo `H`.
* `CoarseSpace.IsCoarselyBoundedMod.image`: the image of a set bounded modulo `H` under a
  controlled set that `H` preserves is bounded modulo `H`.

## Tags

coarse space, group action, bounded set
-/

@[expose] public section

open Set
open scoped Pointwise SetRel

namespace CoarseSpace

variable {X : Type*} [CoarseSpace X]

/-- A subset of a coarse space is **bounded modulo** an action of `H` if it lies in the union of
the translates of a coarsely bounded set. -/
def IsCoarselyBoundedMod (H : Type*) [SMul H X] (s : Set X) : Prop :=
  ∃ B : Set X, IsCoarselyBounded B ∧ s ⊆ ⋃ h : H, h • B

variable {H : Type*}

theorem isCoarselyBoundedMod_empty [SMul H X] : IsCoarselyBoundedMod H (∅ : Set X) :=
  ⟨∅, isCoarselyBounded_empty, empty_subset _⟩

theorem IsCoarselyBoundedMod.mono [SMul H X] {s t : Set X} (ht : IsCoarselyBoundedMod H t)
    (hst : s ⊆ t) : IsCoarselyBoundedMod H s :=
  let ⟨B, hB, h⟩ := ht
  ⟨B, hB, hst.trans h⟩

/-- In a connected coarse space, the union of two sets bounded modulo `H` is bounded modulo
`H`. -/
theorem IsCoarselyBoundedMod.union [SMul H X] [IsConnectedSpace X] {s t : Set X}
    (hs : IsCoarselyBoundedMod H s) (ht : IsCoarselyBoundedMod H t) :
    IsCoarselyBoundedMod H (s ∪ t) := by
  obtain ⟨B₁, hB₁, h₁⟩ := hs
  obtain ⟨B₂, hB₂, h₂⟩ := ht
  exact ⟨B₁ ∪ B₂, hB₁.union_of_isConnectedSpace hB₂, union_subset
    (h₁.trans (iUnion_mono fun _ ↦ smul_set_mono subset_union_left))
    (h₂.trans (iUnion_mono fun _ ↦ smul_set_mono subset_union_right))⟩

/-- The image of a set bounded modulo `H` under a controlled set that `H` preserves is bounded
modulo `H`. -/
theorem IsCoarselyBoundedMod.image [Group H] [MulAction H X] {E : SetRel X X} {s : Set X}
    (hs : IsCoarselyBoundedMod H s) (hE : IsControlled E)
    (hinv : ∀ (h : H) (x y : X), (h • x, h • y) ∈ E → (x, y) ∈ E) :
    IsCoarselyBoundedMod H (E.image s) := by
  obtain ⟨B, hB, h⟩ := hs
  refine ⟨E.image B, hE.isCoarselyBounded_image hB, ?_⟩
  rintro z ⟨y, hy, hyz⟩
  obtain ⟨g, b, hb, rfl⟩ := mem_iUnion.mp (h hy)
  refine mem_iUnion.mpr ⟨g, g⁻¹ • z, ⟨b, hb, hinv g b (g⁻¹ • z) ?_⟩, smul_inv_smul g z⟩
  rwa [smul_inv_smul]

end CoarseSpace

end
