/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Basic.Rel
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.RepresentationTheory.Basic

/-!
# Entries of endomorphisms of a free module

For a set `X`, the free module on `X` is `MonoidAlgebra k X`, written `k[X]`, as in Mathlib's
`Representation.ofMulAction`. No multiplication on `X` is used. An endomorphism `T` of `k[X]` has
an entry at each pair of points of `X`: the coefficient of `x` in the image of the basis vector of
`y`. This file defines the entries, the set of pairs at which the entry is nonzero, and the
diagonal endomorphism of a function on `X`.

## Main definitions

* `Module.End.entry T x y`: the coefficient of `x` in `T (MonoidAlgebra.single y 1)`.
* `Module.End.entrySupport T`: the pairs `(x, y)` with `T.entry x y ≠ 0`.
* `Module.End.ofColumns g`: the endomorphism that sends the basis vector of `y` to `g y`.
* `MonoidAlgebra.diagonal`: the algebra homomorphism from the functions `X → k` to the
  endomorphisms of `k[X]`, multiplication of the coefficients by the values of the function.

## Main statements

* `Module.End.entrySupport_mul_subset`: the support of a product lies in the composition of the
  supports.
* `Module.End.entry_lie_diagonal`: the commutator of the diagonal endomorphism of `F` and `T` has
  the entry `(F x - F y) * T.entry x y` at `(x, y)`.
* `Module.End.commute_ofMulAction_iff`: for a group acting on `X`, an endomorphism commutes with
  the permutation representation of `h` if and only if its entries are invariant under `h`.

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

open MonoidAlgebra
open scoped SetRel

noncomputable section

variable {k X : Type*}

namespace Module.End

section CommSemiring

variable [CommSemiring k]

/-- The entry of an endomorphism `T` of the free module `k[X]` at `(x, y)`: the coefficient of `x`
in the image of the basis vector of `y`. -/
def entry (T : Module.End k k[X]) (x y : X) : k := (T (single y 1)).coeff x

theorem entry_def (T : Module.End k k[X]) (x y : X) :
    T.entry x y = (T (single y 1)).coeff x := rfl

@[simp] theorem entry_zero (x y : X) : (0 : Module.End k k[X]).entry x y = 0 := rfl

@[simp] theorem entry_add (S T : Module.End k k[X]) (x y : X) :
    (S + T).entry x y = S.entry x y + T.entry x y := rfl

@[simp] theorem entry_smul (c : k) (T : Module.End k k[X]) (x y : X) :
    (c • T).entry x y = c * T.entry x y := rfl

/-- An endomorphism of `k[X]` is given by its entries. -/
theorem coeff_apply (T : Module.End k k[X]) (v : k[X]) (x : X) :
    (T v).coeff x = v.coeff.sum fun y a ↦ a * T.entry x y := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, coeff_add, Finsupp.add_apply, hv, hw, coeff_add,
      Finsupp.sum_add_index' (by simp) (by intros; ring)]
  | single y a =>
    rw [coeff_single, Finsupp.sum_single_index (by simp), entry_def,
      show single y a = a • single y (1 : k) by rw [smul_single', mul_one], map_smul, coeff_smul,
      Finsupp.smul_apply, smul_eq_mul]

/-- The entries of a product: the sum over the column of the second factor. -/
theorem entry_mul (S T : Module.End k k[X]) (x z : X) :
    (S * T).entry x z = (T (single z 1)).coeff.sum fun y a ↦ a * S.entry x y := by
  rw [entry_def, mul_apply_eq_comp, coeff_apply]

/-- The support of an endomorphism `T` of the free module `k[X]`: the pairs `(x, y)` at which the
entry of `T` is nonzero.

[J. Roe, *Lectures on Coarse Geometry*][roe2003], Section 4.1. -/
def entrySupport (T : Module.End k k[X]) : SetRel X X := {p | T.entry p.1 p.2 ≠ 0}

@[simp] theorem mem_entrySupport {T : Module.End k k[X]} {x y : X} :
    (x, y) ∈ T.entrySupport ↔ T.entry x y ≠ 0 := .rfl

/-- The support of a sum lies in the union of the supports.

[J. Roe, *Lectures on Coarse Geometry*][roe2003], Lemma 4.1. -/
theorem entrySupport_add_subset (S T : Module.End k k[X]) :
    (S + T).entrySupport ⊆ S.entrySupport ∪ T.entrySupport := by
  rintro ⟨x, y⟩ h
  by_contra hne
  simp only [Set.mem_union, mem_entrySupport, not_or, not_not] at hne
  exact h (by rw [entry_add, hne.1, hne.2, add_zero])

/-- The support of a product lies in the composition of the supports.

[J. Roe, *Lectures on Coarse Geometry*][roe2003], Lemma 4.1. -/
theorem entrySupport_mul_subset (S T : Module.End k k[X]) :
    (S * T).entrySupport ⊆ S.entrySupport ○ T.entrySupport := by
  rintro ⟨x, z⟩ h
  rw [mem_entrySupport, entry_mul] at h
  obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨y, ?_, ?_⟩
  · exact fun h0 ↦ hne (by simp only [show S.entry x y = 0 from h0, mul_zero])
  · exact Finsupp.mem_support_iff.mp hy

theorem entrySupport_smul_subset (c : k) (T : Module.End k k[X]) :
    (c • T).entrySupport ⊆ T.entrySupport := by
  rintro ⟨x, y⟩ h h0
  exact h (by rw [entry_smul, show T.entry x y = 0 from h0, mul_zero])

theorem entrySupport_one_subset : (1 : Module.End k k[X]).entrySupport ⊆ SetRel.id := by
  rintro ⟨x, y⟩ h
  by_contra hne
  exact h (by simpa [entry_def] using Finsupp.single_eq_of_ne fun hxy : x = y ↦ hne hxy)

/-- The endomorphism of `k[X]` with given columns: it sends the basis vector of `y` to `g y`. -/
def ofColumns (g : X → k[X]) : Module.End k k[X] :=
  Finsupp.linearCombination k g ∘ₗ (coeffLinearEquiv k).toLinearMap

@[simp] theorem ofColumns_single (g : X → k[X]) (y : X) (r : k) :
    ofColumns g (single y r) = r • g y := by
  simp [ofColumns, Finsupp.linearCombination_single]

theorem entry_ofColumns (g : X → k[X]) (x y : X) : (ofColumns g).entry x y = (g y).coeff x := by
  simp [entry_def]

/-- For a group acting on `X`, an endomorphism of `k[X]` commutes with the permutation
representation of an element `h` if and only if its entries are invariant under `h`. -/
theorem commute_ofMulAction_iff {H : Type*} [Group H] [MulAction H X] (T : Module.End k k[X])
    (h : H) :
    Commute T (Representation.ofMulAction k H X h) ↔
      ∀ x y : X, T.entry (h • x) (h • y) = T.entry x y := by
  have key (v : k[X]) (x : X) :
      (Representation.ofMulAction k H X h v).coeff (h • x) = v.coeff x := by
    simp [Representation.ofMulAction_def,
      Finsupp.mapDomain_apply_of_injective (MulAction.injective h)]
  constructor
  · intro hc x y
    have := congrArg (fun S : Module.End k k[X] ↦ (S (single y 1)).coeff (h • x)) hc.eq
    simpa [entry_def, key] using this
  · intro hT
    change T * _ = _ * T
    ext y : 2
    apply coeff_injective
    ext x'
    obtain ⟨x, rfl⟩ := MulAction.surjective h x'
    simpa [entry_def, key] using hT x y

end CommSemiring

end Module.End

/-- The diagonal endomorphism of a function `F : X → k`: on the free module `k[X]` it multiplies
the coefficient of each `x` by `F x`. It is a homomorphism of algebras from the functions on
`X`. -/
def MonoidAlgebra.diagonal [CommSemiring k] : (X → k) →ₐ[k] Module.End k k[X] :=
  ((coeffLinearEquiv k (S := k) (M := X)).symm.conjAlgEquiv k).toAlgHom.comp
    (Algebra.lsmul k k (X →₀ k))

@[simp] theorem MonoidAlgebra.coeff_diagonal_apply [CommSemiring k] (F : X → k) (v : k[X])
    (x : X) : (MonoidAlgebra.diagonal F v).coeff x = F x * v.coeff x := rfl

namespace Module.End

variable [CommRing k]

/-- The commutator of the diagonal endomorphism of `F` and `T` has the entry
`(F x - F y) * T.entry x y` at `(x, y)`. -/
theorem entry_lie_diagonal (F : X → k) (T : Module.End k k[X]) (x y : X) :
    ⁅MonoidAlgebra.diagonal F, T⁆.entry x y = (F x - F y) * T.entry x y := by
  have hs : MonoidAlgebra.diagonal F (single y (1 : k)) = F y • single y 1 := by
    classical
    apply coeff_injective
    ext z
    simp only [coeff_diagonal_apply, coeff_single, coeff_smul, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  rw [Ring.lie_def, entry_def]
  change F x * (T (single y 1)).coeff x - (T (MonoidAlgebra.diagonal F (single y 1))).coeff x = _
  rw [hs, map_smul, coeff_smul, Finsupp.smul_apply, smul_eq_mul, entry_def, sub_mul]

/-- The support of the commutator of the diagonal endomorphism of `F` and `T` lies in the support
of `T`. -/
theorem entrySupport_lie_diagonal_subset (F : X → k) (T : Module.End k k[X]) :
    ⁅MonoidAlgebra.diagonal F, T⁆.entrySupport ⊆ T.entrySupport := by
  rintro ⟨x, y⟩ h h0
  exact h (by rw [entry_lie_diagonal, show T.entry x y = 0 from h0, mul_zero])

end Module.End

end
