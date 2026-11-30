/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Combinatorics.Quiver.SchreierGraph

/-!
# Orbit diagrams

The orbit diagram of a point `u` under a group action is the Schreier graph of the action on the
orbit of `u`: its vertices are the points `b` of the orbit, with an arrow labelled `s` from `b` to
`ι s • b`. By the orbit–stabiliser theorem it is isomorphic to the Schreier graph of the cosets of
the stabiliser of `u`.

## Main definitions

* `Quiver.OrbitDiagram ι u`: the orbit diagram of `u`.
* `Quiver.orbitDiagramIso ι u`: the simple graph of the orbit diagram of `u` is that of the
  Schreier graph of the cosets of the stabiliser of `u`, by `g • u ↦ g * stabilizer M u`.

## Implementation notes

The orbit diagram is an `abbrev` for a Schreier graph, so that the Schreier-graph API applies to
it. The isomorphism is with left cosets `M ⧸ stabilizer M u`, the coset space of Mathlib, and
needs no inversion.

## Tags

orbit diagram, Schreier graph, coset graph, orbit–stabiliser theorem
-/

@[expose] public section

namespace Quiver

open SchreierGraph

variable {V M S : Type*} [Group M] [MulAction M V] (ι : S → M)

/-- The **orbit diagram** of `u`: the Schreier graph of `ι` acting on the orbit of `u`, an arrow
labelled `s` joining `b` to `ι s • b`. -/
abbrev OrbitDiagram (u : V) :=
  SchreierGraph (MulAction.orbit M u) ι

/-- The orbit diagram of `u` is the Schreier graph of the cosets of the stabiliser of `u`:
`g • u ↦ g * stabilizer M u`. -/
noncomputable def orbitDiagramIso (u : V) :
    toSimpleGraph (V := MulAction.orbit M u) ι ≃g
      toSimpleGraph (V := M ⧸ MulAction.stabilizer M u) ι :=
  let f := MulAction.orbitEquivQuotientStabilizer M u
  -- The orbit–stabiliser bijection is equivariant: check it on its inverse, `g ↦ g • u`.
  have hsymm (m : M) (q : M ⧸ MulAction.stabilizer M u) : f.symm (m • q) = m • f.symm q := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      ext
      simp [f, MulAction.orbit.coe_smul, mul_smul]
  isoOfEquiv ι f fun m x ↦
    f.symm.injective (by rw [hsymm, Equiv.symm_apply_apply, Equiv.symm_apply_apply])

end Quiver
