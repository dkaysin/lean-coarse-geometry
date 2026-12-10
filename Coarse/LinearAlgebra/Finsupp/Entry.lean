/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Basic.Rel
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Entries of endomorphisms of a free module

An endomorphism `T` of the free module `X →₀ k` has an entry at each pair of points of `X`: the
coefficient of `x` in the image of `y`. This file defines the entries, the set of pairs at which
the entry is nonzero, and the diagonal endomorphism of a function on `X`.

## Main definitions

* `Module.End.entry T x y`: the coefficient of `x` in `T (Finsupp.single y 1)`.
* `Module.End.entrySupport T`: the pairs `(x, y)` with `T.entry x y ≠ 0`.
* `Finsupp.diagonal`: the algebra homomorphism from the functions `X → k` to the endomorphisms
  of `X →₀ k`, pointwise multiplication.

## Main statements

* `Module.End.entrySupport_mul_subset`: the support of a product lies in the composition of the
  supports.
* `Module.End.entry_lie_diagonal`: the commutator of `Finsupp.diagonal F` and `T` has the entry
  `(F x - F y) * T.entry x y` at `(x, y)`.

## Implementation notes

Each column `fun x ↦ T.entry x y` has finite support, and nothing is asked of the rows.
[Roe][roe2003] works with a free module with a basis mapped to a coarse space; here the basis is
the set `X` itself.

## References

* [J. Roe, *Lectures on Coarse Geometry*][roe2003], Section 4.1

## Tags

free module, endomorphism, matrix entry, support
-/

@[expose] public section

open scoped SetRel

noncomputable section

variable {k X : Type*}

namespace Module.End

section CommSemiring

variable [CommSemiring k]

/-- The entry of an endomorphism `T` of the free module `X →₀ k` at `(x, y)`: the coefficient of
`x` in the image of the basis vector of `y`. -/
def entry (T : Module.End k (X →₀ k)) (x y : X) : k := T (Finsupp.single y 1) x

theorem entry_def (T : Module.End k (X →₀ k)) (x y : X) :
    T.entry x y = T (Finsupp.single y 1) x := rfl

@[simp] theorem entry_zero (x y : X) : (0 : Module.End k (X →₀ k)).entry x y = 0 := rfl

@[simp] theorem entry_add (S T : Module.End k (X →₀ k)) (x y : X) :
    (S + T).entry x y = S.entry x y + T.entry x y := rfl

@[simp] theorem entry_smul (c : k) (T : Module.End k (X →₀ k)) (x y : X) :
    (c • T).entry x y = c * T.entry x y := rfl

/-- An endomorphism of `X →₀ k` is given by its entries. -/
theorem apply_apply (T : Module.End k (X →₀ k)) (v : X →₀ k) (x : X) :
    T v x = v.sum fun y a ↦ a * T.entry x y := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [entry_def, ← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The entries of a product: the sum over the column of the second factor. -/
theorem entry_mul (S T : Module.End k (X →₀ k)) (x z : X) :
    (S * T).entry x z = (T (Finsupp.single z 1)).sum fun y a ↦ a * S.entry x y := by
  rw [entry_def, mul_apply_eq_comp, apply_apply]

/-- The support of an endomorphism `T` of the free module `X →₀ k`: the pairs `(x, y)` at which
the entry of `T` is nonzero.

[J. Roe, *Lectures on Coarse Geometry*][roe2003], Section 4.1. -/
def entrySupport (T : Module.End k (X →₀ k)) : SetRel X X := {p | T.entry p.1 p.2 ≠ 0}

@[simp] theorem mem_entrySupport {T : Module.End k (X →₀ k)} {x y : X} :
    (x, y) ∈ T.entrySupport ↔ T.entry x y ≠ 0 := .rfl

/-- The support of a sum lies in the union of the supports.

[J. Roe, *Lectures on Coarse Geometry*][roe2003], Lemma 4.1. -/
theorem entrySupport_add_subset (S T : Module.End k (X →₀ k)) :
    (S + T).entrySupport ⊆ S.entrySupport ∪ T.entrySupport := by
  rintro ⟨x, y⟩ h
  by_contra hne
  simp only [Set.mem_union, mem_entrySupport, not_or, not_not] at hne
  exact h (by rw [entry_add, hne.1, hne.2, add_zero])

/-- The support of a product lies in the composition of the supports.

[J. Roe, *Lectures on Coarse Geometry*][roe2003], Lemma 4.1. -/
theorem entrySupport_mul_subset (S T : Module.End k (X →₀ k)) :
    (S * T).entrySupport ⊆ S.entrySupport ○ T.entrySupport := by
  rintro ⟨x, z⟩ h
  rw [mem_entrySupport, entry_mul] at h
  obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨y, ?_, ?_⟩
  · exact fun h0 ↦ hne (by simp only [show S.entry x y = 0 from h0, mul_zero])
  · exact Finsupp.mem_support_iff.mp hy

theorem entrySupport_smul_subset (c : k) (T : Module.End k (X →₀ k)) :
    (c • T).entrySupport ⊆ T.entrySupport := by
  rintro ⟨x, y⟩ h h0
  exact h (by rw [entry_smul, show T.entry x y = 0 from h0, mul_zero])

theorem entrySupport_one_subset : (1 : Module.End k (X →₀ k)).entrySupport ⊆ SetRel.id := by
  rintro ⟨x, y⟩ h
  by_contra hne
  exact h (by simpa [entry_def] using Finsupp.single_eq_of_ne fun hxy : x = y ↦ hne hxy)

end CommSemiring

end Module.End

/-- The diagonal endomorphism of a function `F : X → k`: pointwise multiplication by `F` on the
free module `X →₀ k`. It is a homomorphism of algebras from the functions on `X`. -/
def Finsupp.diagonal [CommSemiring k] : (X → k) →ₐ[k] Module.End k (X →₀ k) where
  toFun F :=
    { toFun := fun v ↦ F • v
      map_add' := smul_add F
      map_smul' := fun c v ↦ by ext x; simp [mul_left_comm] }
  map_one' := by ext; simp
  map_mul' F F' := by ext; simp [mul_assoc]
  map_zero' := by ext; simp
  map_add' F F' := by ext; simp [add_mul]
  commutes' c := by ext; simp [Algebra.algebraMap_eq_smul_one]

@[simp] theorem Finsupp.diagonal_apply [CommSemiring k] (F : X → k) (v : X →₀ k) (x : X) :
    Finsupp.diagonal F v x = F x * v x := rfl

namespace Module.End

variable [CommRing k]

/-- The commutator of the diagonal endomorphism of `F` and `T` has the entry
`(F x - F y) * T.entry x y` at `(x, y)`. -/
theorem entry_lie_diagonal (F : X → k) (T : Module.End k (X →₀ k)) (x y : X) :
    ⁅Finsupp.diagonal F, T⁆.entry x y = (F x - F y) * T.entry x y := by
  sorry

/-- The support of the commutator of a diagonal endomorphism and `T` lies in the support of
`T`. -/
theorem entrySupport_lie_diagonal_subset (F : X → k) (T : Module.End k (X →₀ k)) :
    ⁅Finsupp.diagonal F, T⁆.entrySupport ⊆ T.entrySupport := by
  sorry

end Module.End

end
