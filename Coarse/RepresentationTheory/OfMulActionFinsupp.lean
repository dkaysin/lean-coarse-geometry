/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Mathlib.RepresentationTheory.Basic

/-!
# The permutation representation on finitely supported functions

## Main definitions

* `Representation.ofMulActionFinsupp k G X`: for a monoid `G` acting on `X`, the representation of
  `G` on the free module `X →₀ k` in which `g` acts by the map induced by `(g • ·)`.

## Implementation notes

Mathlib's `Representation.ofMulAction k G X` is the same representation on the module
`MonoidAlgebra k X`. This file uses the module `X →₀ k`, on which the endomorphisms of a free
module on a set are stated in this library. For `G` acting on itself by left multiplication, the
algebra homomorphism `(Representation.ofMulActionFinsupp k G G).asAlgebraHom` is
`MonoidAlgebra.leftTranslation k G`.

## Tags

permutation representation, group action, free module
-/

@[expose] public section

noncomputable section

namespace Representation

variable (k G X : Type*) [Semiring k] [Monoid G] [MulAction G X]

/-- The permutation representation of a monoid `G` acting on `X`, on the free module `X →₀ k`:
the element `g` acts by the map induced by `(g • ·)`. -/
def ofMulActionFinsupp : Representation k G (X →₀ k) where
  toFun g := Finsupp.lmapDomain k k (g • · : X → X)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_smul]

variable {k G X} in
@[simp] theorem ofMulActionFinsupp_apply (g : G) :
    ofMulActionFinsupp k G X g = Finsupp.lmapDomain k k (g • · : X → X) := rfl

end Representation

end
