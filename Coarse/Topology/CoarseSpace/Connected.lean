/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Topology.CoarseSpace.Metric.Basic
public import Mathlib.Order.Filter.Cofinite

/-!
# Connected coarse structures

A coarse structure is connected if every pair of points lies in a controlled set. In a connected
coarse space every finite set is bounded, and the union of two bounded sets is bounded.

## Main definitions

* `CoarseSpace.IsConnectedSpace X`: the coarse structure of `X` is connected.

## Main statements

* `CoarseSpace.isConnectedSpace_iff`: a coarse structure is connected if and only if every
  singleton of `X × X` is controlled.
* `CoarseSpace.IsControlled.isCoarselyBounded_image`: the image of a bounded set under a
  controlled set is bounded, in any coarse space.
* `CoarseSpace.IsCoarselyBounded.union_of_isConnectedSpace`: in a connected coarse space the
  union of two bounded sets is bounded.
* `PseudoMetricSpace.isConnectedSpace`: the coarse structure of a pseudometric space is
  connected.

## Implementation notes

The class is stated with filters, as `Bornology.le_cofinite` is: the cocontrolled filter is finer
than the cofinite filter of `X × X`.

This is not the notion of `Metric.IsCoarselyConnectedSpace`, in which any two points are joined by
a chain with steps of bounded length. A pseudometric space is always connected in the sense of
this file, and it need not be coarsely connected in that sense.

## References

* [J. Roe, *Lectures on Coarse Geometry*][roe2003], Definition 2.11 and Proposition 2.19

## Tags

coarse space, connected coarse structure, bounded set
-/

@[expose] public section

open Filter Set
open scoped Coarse SetRel

namespace CoarseSpace

/-- A coarse structure is **connected** if every pair of points lies in a controlled set. The
field says that the cocontrolled filter is finer than the cofinite filter of `X × X`.

This is not `Metric.IsCoarselyConnectedSpace`: there two points are joined by a chain with steps
of bounded length.

[J. Roe, *Lectures on Coarse Geometry*][roe2003], Definition 2.11. -/
class IsConnectedSpace (X : Type*) [CoarseSpace X] : Prop where
  /-- The cocontrolled filter is finer than the cofinite filter. -/
  cocontrolled_le_cofinite : (𝓒 : Filter (X × X)) ≤ cofinite

variable {X : Type*} [CoarseSpace X]

/-- In a connected coarse space every finite set of pairs is controlled. -/
theorem _root_.Set.Finite.isControlled [IsConnectedSpace X] {s : SetRel X X} (hs : s.Finite) :
    IsControlled s :=
  IsConnectedSpace.cocontrolled_le_cofinite hs.compl_mem_cofinite

/-- A coarse structure is connected if and only if every singleton of `X × X` is controlled. -/
theorem isConnectedSpace_iff :
    IsConnectedSpace X ↔ ∀ p : X × X, IsControlled ({p} : SetRel X X) := by
  refine ⟨fun _ p ↦ (finite_singleton p).isControlled, fun h ↦ ⟨fun s hs ↦ ?_⟩⟩
  have hfin : sᶜ.Finite := hs
  have hs' : s = ⋂ p ∈ sᶜ, ({p} : Set (X × X))ᶜ := by
    ext q
    simp only [mem_iInter, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun hq p hp hqp ↦ hp (hqp ▸ hq), fun h ↦ by_contra fun hq ↦ h q hq rfl⟩
  rw [hs']
  exact (biInter_mem hfin).2 fun p _ ↦ h p

/-- In a connected coarse space every finite set is coarsely bounded. -/
theorem _root_.Set.Finite.isCoarselyBounded [IsConnectedSpace X] {s : Set X} (hs : s.Finite) :
    IsCoarselyBounded s :=
  (hs.prod hs).isControlled

/-- The image of a coarsely bounded set under a controlled set is coarsely bounded.

[J. Roe, *Lectures on Coarse Geometry*][roe2003], Proposition 2.19 (a). -/
theorem IsControlled.isCoarselyBounded_image {E : SetRel X X} {B : Set X} (hE : IsControlled E)
    (hB : IsCoarselyBounded B) : IsCoarselyBounded (E.image B) :=
  (hE.inv.comp (IsControlled.comp (isCoarselyBounded_iff.1 hB) hE)).subset
    fun ⟨_, _⟩ ⟨⟨b, hb, hby⟩, ⟨b', hb', hby'⟩⟩ ↦ ⟨b, hby, b', ⟨hb, hb'⟩, hby'⟩

/-- In a connected coarse space the union of two coarsely bounded sets is coarsely bounded.

[J. Roe, *Lectures on Coarse Geometry*][roe2003], Proposition 2.19 (b). -/
theorem IsCoarselyBounded.union_of_isConnectedSpace [IsConnectedSpace X] {s t : Set X}
    (hs : IsCoarselyBounded s) (ht : IsCoarselyBounded t) : IsCoarselyBounded (s ∪ t) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simpa using ht
  rcases t.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · simpa using hs
  have hab : IsCoarselyBounded ({a, b} : Set X) := (toFinite _).isCoarselyBounded
  have h1 := hs.union hab ⟨a, ha, by simp⟩
  have h2 := ht.union hab ⟨b, hb, by simp⟩
  exact (h1.union h2 ⟨a, .inr (by simp), .inr (by simp)⟩).subset
    (union_subset_union subset_union_left subset_union_left)

end CoarseSpace

/-- The coarse structure of a pseudometric space is connected. -/
instance PseudoMetricSpace.isConnectedSpace (X : Type*) [PseudoMetricSpace X] :
    CoarseSpace.IsConnectedSpace X :=
  CoarseSpace.isConnectedSpace_iff.2 fun p ↦
    Metric.isControlled_iff.2 ⟨dist p.1 p.2, fun _ hq ↦ (mem_singleton_iff.1 hq ▸ le_rfl)⟩

end
