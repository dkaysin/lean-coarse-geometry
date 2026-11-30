/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Combinatorics.Quiver.OrbitDiagram
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Conjugacy diagrams

The conjugacy diagram of an element `u` of a group `G` is the orbit diagram of `u` for the
conjugation action: its vertices are the conjugacy class of `u`, with an arrow labelled `s` from
`x` to `ι s * x * (ι s)⁻¹`. As the stabiliser of `u` under conjugation is its centraliser
(`ConjAct.stabilizer_eq_centralizer`), `Quiver.orbitDiagramIso` identifies it with the Schreier
graph of the cosets of the centraliser.

## Main definitions

* `Quiver.ConjDiagram ι u`: the conjugacy diagram of `u`.

## Implementation notes

Naianzin and Arutyunov conjugate on the right, `x ↦ s⁻¹ x s`, and use right cosets of the
centraliser. Here conjugation is the left action of `ConjAct G`, as in Mathlib. The arrows are
reversed and the underlying simple graph is the same.

## References

* [A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
  Definition 1.1, Proposition 1.4

## Tags

conjugacy diagram, conjugacy class, centraliser, Schreier graph
-/

@[expose] public section

namespace Quiver

variable {G S : Type*} [Group G] (ι : S → G)

/-- The **conjugacy diagram** of `u`: the orbit diagram of `u` for the conjugation action, an
arrow labelled `s` joining `x` to `ι s * x * (ι s)⁻¹`.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
Definition 1.1, in left conventions. -/
abbrev ConjDiagram (u : G) :=
  OrbitDiagram (ConjAct.toConjAct ∘ ι) u

end Quiver
