/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Algebra.MonoidAlgebra.LeftTranslation
public import Coarse.LinearAlgebra.Finsupp.Entry
public import Coarse.Topology.CoarseSpace.Metric.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.Algebra.Group.Subgroup.MulOpposite

/-!
# Translation algebras

The translation algebra of a coarse space `X` over a commutative ring `k` consists of the
endomorphisms of the free module `X →₀ k` whose support is a controlled set. For a group acting
on `X`, the invariant translation algebra consists of those that commute with the action.

## Main definitions

* `CoarseSpace.translationAlgebra k X`: the subalgebra of the endomorphisms of `X →₀ k` with
  controlled support.
* `CoarseSpace.invariantTranslationAlgebra k X H`: for a group `H` acting on `X`, the subalgebra
  of the endomorphisms with controlled support that commute with the action of `H` on `X →₀ k`.

## Main statements

* `CoarseSpace.mem_invariantTranslationAlgebra_iff`: an endomorphism lies in the invariant
  translation algebra if and only if its support is controlled and its entries are invariant
  under the group.
* `Metric.mem_translationAlgebra_iff`: on a pseudometric space, an endomorphism has controlled
  support if and only if it has finite propagation.
* `CoarseSpace.lie_lsmul_mem_invariantTranslationAlgebra`: the commutator with pointwise
  multiplication by a function that the action changes by constants preserves the invariant
  translation algebra.
* `MonoidAlgebra.leftTranslation_mem_invariantTranslationAlgebra`: the left translations of a
  group algebra lie in the invariant translation algebra of right multiplication by a subgroup.

## Implementation notes

[Roe][roe2003] defines the translation algebra of a free module with a basis mapped properly to
the coarse space. Here the module is the free module on the space itself, which Roe denotes by
`A(X)`, and the space is not assumed to be uniformly discrete. The entries of an element are not
assumed to be bounded.

## References

* [J. Roe, *Lectures on Coarse Geometry*][roe2003], Definition 4.2

## Tags

coarse space, translation algebra, finite propagation, controlled support
-/

@[expose] public section

open CoarseSpace

noncomputable section

namespace CoarseSpace

variable (k X : Type*)

section Algebra

variable [CommSemiring k] [CoarseSpace X]

/-- The **translation algebra** of a coarse space `X` over `k`: the endomorphisms of the free
module `X →₀ k` whose support is controlled.

[J. Roe, *Lectures on Coarse Geometry*][roe2003], Definition 4.2. -/
def translationAlgebra : Subalgebra k (Module.End k (X →₀ k)) where
  carrier := {T | IsControlled T.entrySupport}
  mul_mem' hS hT := (hS.comp hT).subset (Module.End.entrySupport_mul_subset _ _)
  add_mem' hS hT := (hS.union hT).subset (Module.End.entrySupport_add_subset _ _)
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact isControlled_id.subset
      ((Module.End.entrySupport_smul_subset c 1).trans Module.End.entrySupport_one_subset)

variable {k X} in
theorem mem_translationAlgebra {T : Module.End k (X →₀ k)} :
    T ∈ translationAlgebra k X ↔ IsControlled T.entrySupport := .rfl

/-- The **invariant translation algebra** of a group `H` acting on a coarse space `X`: the
endomorphisms of `X →₀ k` with controlled support that commute with the maps induced by the
elements of `H`. -/
def invariantTranslationAlgebra (H : Type*) [Group H] [MulAction H X] :
    Subalgebra k (Module.End k (X →₀ k)) :=
  translationAlgebra k X ⊓
    Subalgebra.centralizer k (Set.range fun h : H ↦ Finsupp.lmapDomain k k (h • · : X → X))

variable {k X} in
/-- An endomorphism of `X →₀ k` lies in the invariant translation algebra of a group `H` if and
only if its support is controlled and its entries are invariant under `H`. -/
theorem mem_invariantTranslationAlgebra_iff {H : Type*} [Group H] [MulAction H X]
    {T : Module.End k (X →₀ k)} :
    T ∈ invariantTranslationAlgebra k X H ↔
      T ∈ translationAlgebra k X ∧
        ∀ (h : H) (x y : X), T.entry (h • x) (h • y) = T.entry x y := by
  rw [invariantTranslationAlgebra, Algebra.mem_inf, Subalgebra.mem_centralizer_iff]
  refine and_congr_right fun _ ↦ ⟨fun hc h ↦ ?_, ?_⟩
  · exact (Module.End.commute_lmapDomain_smul_iff T h).mp (hc _ ⟨h, rfl⟩).symm
  · rintro hT _ ⟨h, rfl⟩
    exact ((Module.End.commute_lmapDomain_smul_iff T h).mpr (hT h)).eq.symm

end Algebra

/-- If a function `F` on `X` satisfies `F (h • x) = F x + κ h` for all `h` and `x`, then the
commutator of pointwise multiplication by `F` with an element of the invariant translation
algebra lies in the invariant translation algebra. -/
theorem lie_lsmul_mem_invariantTranslationAlgebra {k X H : Type*} [CommRing k] [CoarseSpace X]
    [Group H] [MulAction H X] {F : X → k} {κ : H → k}
    (hF : ∀ (h : H) (x : X), F (h • x) = F x + κ h) {T : Module.End k (X →₀ k)}
    (hT : T ∈ invariantTranslationAlgebra k X H) :
    ⁅Algebra.lsmul k k (X →₀ k) F, T⁆ ∈ invariantTranslationAlgebra k X H := by
  rw [mem_invariantTranslationAlgebra_iff] at hT ⊢
  refine ⟨(mem_translationAlgebra.mp hT.1).subset (Module.End.entrySupport_lie_lsmul_subset F T),
    fun h x y ↦ ?_⟩
  rw [Module.End.entry_lie_lsmul, Module.End.entry_lie_lsmul, hF, hF, hT.2]
  ring

end CoarseSpace

/-- On a pseudometric space, an endomorphism of `X →₀ k` lies in the translation algebra if and
only if it has finite propagation: its entries vanish at pairs of points at distance greater than
some `r`. -/
theorem Metric.mem_translationAlgebra_iff {k X : Type*} [CommSemiring k] [PseudoMetricSpace X]
    {T : Module.End k (X →₀ k)} :
    T ∈ translationAlgebra k X ↔ ∃ r : ℝ, ∀ x y : X, r < dist x y → T.entry x y = 0 := by
  rw [mem_translationAlgebra, Metric.isControlled_iff]
  refine exists_congr fun r ↦ ⟨fun h x y hxy ↦ ?_, fun h p hp ↦ ?_⟩
  · by_contra h0
    exact absurd (h (x, y) h0) (not_le.mpr hxy)
  · by_contra hr
    exact hp (h p.1 p.2 (not_le.mp hr))

/-- If every left multiplication of a group `G` is close to the identity, then the left
translations of the group algebra lie in the invariant translation algebra of right
multiplication by any subgroup. -/
theorem MonoidAlgebra.leftTranslation_mem_invariantTranslationAlgebra {k G : Type*}
    [CommSemiring k] [Group G] [CoarseSpace G] (hG : ∀ g : G, (g * · : G → G) =ᶜ id)
    (K : Subgroup G) (a : MonoidAlgebra k G) :
    MonoidAlgebra.leftTranslation k G a ∈ invariantTranslationAlgebra k G K.op := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    have hentry (x y : G) :
        (MonoidAlgebra.leftTranslation k G (MonoidAlgebra.of k G g)).entry x y =
          Finsupp.single (g * y) (1 : k) x := by
      simp [MonoidAlgebra.leftTranslation, Module.End.entry_def]
    rw [mem_invariantTranslationAlgebra_iff]
    refine ⟨mem_translationAlgebra.mpr ((hG g).subset ?_), fun h x y ↦ ?_⟩
    · rintro ⟨x, y⟩ hxy
      rw [Module.End.mem_entrySupport, hentry] at hxy
      have hx : g * y = x := by
        by_contra hne
        exact hxy (Finsupp.single_eq_of_ne' hne)
      exact ⟨(y, y), rfl, by simp [hx]⟩
    · classical
      rw [hentry, hentry]
      simp [Finsupp.single_apply, Subgroup.smul_def, MulOpposite.smul_eq_mul_unop, ← mul_assoc]
  | add x y hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul r x hx =>
    rw [map_smul]
    exact Subalgebra.smul_mem _ hx r

end
