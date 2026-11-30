/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Combinatorics.Quiver.SchreierGraph.Metric
public import Coarse.Combinatorics.SimpleGraph.Ends.NumEnds

/-!
# Ends of Schreier graphs of coset spaces

The number of ends of the Schreier graph of `G ⧸ H` does not depend on the finite generating
family: it is the number of ends of the pair `(G, H)`.

## Main statements

* `Quiver.SchreierGraph.numEnds_quotient_eq`: the number of ends of the Schreier graph of
  `G ⧸ H` does not depend on the finite generating family.

## Implementation notes

Geoghegan uses right cosets `H\G`; this file uses Mathlib's left cosets `G ⧸ H`. Inversion
`H g ↦ g⁻¹ H` identifies the two Schreier graphs, with the same labels and reversed arrows, and
the same underlying simple graph.

## References

* [R. Geoghegan, *Topological Methods in Group Theory*][geoghegan2008], Section 13.5

## Tags

Schreier graph, coset graph, ends of a pair of groups
-/

@[expose] public section

namespace Quiver.SchreierGraph

/-- The number of ends of the Schreier graph of `G ⧸ H` does not depend on the finite generating
family. It is the number of ends of the pair `(G, H)`.

[R. Geoghegan, *Topological Methods in Group Theory*][geoghegan2008], Section 13.5, the
definition of the number of ends of a pair. -/
theorem numEnds_quotient_eq {G : Type*} [Group G] (H : Subgroup G) {S T : Type*} [Finite S]
    [Finite T] {ι : S → G} {κ : T → G} (hι : Subgroup.closure (Set.range ι) = ⊤)
    (hκ : Subgroup.closure (Set.range κ) = ⊤) :
    (toSimpleGraph (V := G ⧸ H) ι).numEnds = (toSimpleGraph (V := G ⧸ H) κ).numEnds := by
  -- The two graph metrics are quasi-isometric through the identity of `G ⧸ H`.
  have : Fact (toSimpleGraph (V := G ⧸ H) ι).Preconnected :=
    ⟨(connected_toSimpleGraph ι hι).preconnected⟩
  have : Fact (toSimpleGraph (V := G ⧸ H) κ).Preconnected :=
    ⟨(connected_toSimpleGraph κ hκ).preconnected⟩
  exact SimpleGraph.numEnds_eq_of_isQuasiIsometry _
    (isQuasiIsometry_congr (fun s ↦ hκ ▸ Subgroup.mem_top _) fun t ↦ hι ▸ Subgroup.mem_top _)

end Quiver.SchreierGraph
