/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Combinatorics.SimpleGraph.Ends
public import Mathlib.Combinatorics.Quiver.Schreier
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Schreier graphs as simple graphs and their ends

The simple graph underlying a Schreier graph forgets labels, orientation, multiple arrows and
loops. It is locally finite for finitely many generators, and connected for a transitive action
and a generating family. The Cayley graph `SimpleGraph.mulCayley` is the Schreier graph of the
group acting on itself by right multiplication. The number of ends of the Schreier graph of a
coset space does not depend on the finite generating family.

## Main definitions

* `Quiver.SchreierGraph.toSimpleGraph ι`: the simple graph underlying the Schreier graph of `ι`.
* `Quiver.SchreierGraph.mulCayleyIso ι`: the Cayley graph of `Set.range ι` is the Schreier graph
  of right multiplication.

## Main statements

* `Quiver.SchreierGraph.connected_toSimpleGraph`: the Schreier graph of a transitive action and a
  generating family is connected.
* `Quiver.SchreierGraph.numEnds_quotient_eq`: the number of ends of the Schreier graph of
  `G ⧸ H` does not depend on the finite generating family.

## Implementation notes

Geoghegan uses right cosets `H\G`. Mathlib's Schreier graphs use left actions and its coset API
is for left cosets `G ⧸ H`, so this file uses left conventions. Inversion `H g ↦ g⁻¹ H`
identifies the two Schreier graphs of cosets, with the same labels and reversed arrows. The
underlying simple graphs, and hence ends and distances, do not see the orientation.

## References

* [R. Geoghegan, *Topological Methods in Group Theory*][geoghegan2008], Section 13.5

## Tags

Schreier graph, coset graph, Cayley graph, ends of a pair of groups
-/

@[expose] public section

namespace Quiver.SchreierGraph

section Basic

variable {V M S : Type*} [Group M] [MulAction M V] (ι : S → M)

/-- The simple graph underlying the Schreier graph of `ι`: two distinct vertices are adjacent if
an arrow joins them in either direction. Labels, orientation, multiple arrows and loops are
forgotten. -/
def toSimpleGraph : SimpleGraph (SchreierGraph V ι) :=
  SimpleGraph.fromRel fun x y ↦ Nonempty (x ⟶ y)

/-- With finitely many generators, every vertex of a Schreier graph has finitely many
neighbours. -/
theorem finite_neighborSet [Finite S] (x : SchreierGraph V ι) :
    ((toSimpleGraph ι).neighborSet x).Finite := by
  sorry

noncomputable instance [Finite S] : (toSimpleGraph (V := V) ι).LocallyFinite :=
  fun x ↦ (finite_neighborSet ι x).fintype

/-- The Schreier graph of a transitive action and a generating family is connected. -/
theorem connected_toSimpleGraph [MulAction.IsPretransitive M V] [Nonempty V]
    (hι : Subgroup.closure (Set.range ι) = ⊤) : (toSimpleGraph (V := V) ι).Connected := by
  sorry

end Basic

section Cayley

variable {G S : Type*} [Group G] (ι : S → G)

/-- The Cayley graph of `Set.range ι`, with right multiplication, is the simple graph of the
Schreier graph of `ι` acting on `G` by right multiplication, a left action of `Gᵐᵒᵖ`. -/
def mulCayleyIso :
    SimpleGraph.mulCayley (Set.range ι) ≃g
      toSimpleGraph (V := G) (fun s ↦ MulOpposite.op (ι s)) where
  toEquiv := SchreierGraph.equiv _ _
  map_rel_iff' := sorry

end Cayley

/-- The number of ends of the Schreier graph of `G ⧸ H` does not depend on the finite generating
family. It is the number of ends of the pair `(G, H)`.

[R. Geoghegan, *Topological Methods in Group Theory*][geoghegan2008], Section 13.5, the
definition of the number of ends of a pair. -/
theorem numEnds_quotient_eq {G : Type*} [Group G] (H : Subgroup G) {S T : Type*} [Finite S]
    [Finite T] {ι : S → G} {κ : T → G} (hι : Subgroup.closure (Set.range ι) = ⊤)
    (hκ : Subgroup.closure (Set.range κ) = ⊤) :
    (toSimpleGraph (V := G ⧸ H) ι).numEnds = (toSimpleGraph (V := G ⧸ H) κ).numEnds := by
  sorry

end Quiver.SchreierGraph
