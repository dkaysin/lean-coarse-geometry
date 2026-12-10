/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The monoid algebra acting on a free module by left translations

## Main definitions

* `MonoidAlgebra.leftTranslation k G`: the homomorphism of algebras from `MonoidAlgebra k G` to the
  endomorphisms of the free module `G →₀ k` that sends `g` to the map induced by `(g * ·)`.

## Main statements

* `MonoidAlgebra.leftTranslation_injective`: for a group, this homomorphism is injective.

## Implementation notes

Mathlib's `Representation.ofMulAction k G G` is the same action on the module `MonoidAlgebra k G`.
This file uses the module `G →₀ k`, on which the endomorphisms of a free module on a set are
stated in this library.

## Tags

monoid algebra, group algebra, regular representation, translation
-/

@[expose] public section

noncomputable section

namespace MonoidAlgebra

variable (k G : Type*) [CommSemiring k]

/-- The homomorphism of algebras from the monoid algebra of `G` to the endomorphisms of the free
module `G →₀ k` that sends `g` to the map induced by left multiplication by `g`. -/
def leftTranslation [Monoid G] : MonoidAlgebra k G →ₐ[k] Module.End k (G →₀ k) :=
  MonoidAlgebra.lift k (Module.End k (G →₀ k)) G
    { toFun := fun g ↦ Finsupp.lmapDomain k k (g * ·)
      map_one' := by ext; simp
      map_mul' := fun g g' ↦ by ext; simp [mul_assoc] }

/-- The left translations of the group algebra act faithfully on the free module `G →₀ k`. -/
theorem leftTranslation_injective [Group G] : Function.Injective (leftTranslation k G) := by
  have key (a : MonoidAlgebra k G) : leftTranslation k G a (Finsupp.single 1 1) = a.coeff := by
    induction a using MonoidAlgebra.induction_on with
    | of g => simp [leftTranslation]
    | add x y hx hy => simp [hx, hy]
    | smul r x hx => simp [hx]
  intro a b hab
  apply MonoidAlgebra.coeff_injective
  rw [← key a, hab, key b]

end MonoidAlgebra

end
