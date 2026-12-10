/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.GroupTheory.GroupAction.Character
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# The flux of a character through a partial translation

For an action of a group `G` on a set `X`, a pair `(g, x)` stands for the morphism from `x` to
`g • x` of the action groupoid. A partial translation is a set of such pairs with finitely many
group elements, in which each point is the source of at most one pair and the target of at most
one. The flux of a function on `G × X` through a set of pairs is the sum of its values on the set.

## Main definitions

* `MulAction.IsPartialTranslation U`: the set `U` of pairs is a partial translation.
* `MulAction.IsTranslation U`: moreover each point is the source of a pair of `U` and the target
  of a pair of `U`.
* `MulAction.flux χ U`: the flux of `χ` through `U`.

## Main statements

* `MulAction.flux_coboundary_eq_zero`: the flux of the coboundary of a finitely supported function
  through a partial translation with the same sources and targets is zero.

## Implementation notes

The flux is a `finsum`, so it is zero when infinitely many of its terms are nonzero. For a locally
finite character and a partial translation finitely many terms are nonzero.

## Tags

group action, character, partial translation, flux
-/

@[expose] public section

namespace MulAction

variable {G X : Type*}

/-- A set of pairs `(g, x)` is a **partial translation** if it has finitely many first
components, and each point is the source `x` of at most one pair and the target `g • x` of at
most one pair. -/
structure IsPartialTranslation [SMul G X] (U : Set (G × X)) : Prop where
  /-- The pairs have finitely many first components. -/
  finite_image_fst : (Prod.fst '' U).Finite
  /-- Each point is the source of at most one pair. -/
  injOn_snd : Set.InjOn Prod.snd U
  /-- Each point is the target of at most one pair. -/
  injOn_smul : Set.InjOn (fun p : G × X ↦ p.1 • p.2) U

/-- A partial translation is a **translation** if each point is the source of a pair and the
target of a pair. -/
structure IsTranslation [SMul G X] (U : Set (G × X)) : Prop extends IsPartialTranslation U where
  /-- Each point is the source of a pair. -/
  surjOn_snd : Set.SurjOn Prod.snd U Set.univ
  /-- Each point is the target of a pair. -/
  surjOn_smul : Set.SurjOn (fun p : G × X ↦ p.1 • p.2) U Set.univ

/-- The **flux** of a function `χ` on `G × X` through a set `U` of pairs is the sum of the values
of `χ` on `U`. It is zero if infinitely many of these values are nonzero. -/
noncomputable def flux {M : Type*} [AddCommMonoid M] (χ : G → X → M) (U : Set (G × X)) : M :=
  ∑ᶠ p ∈ U, χ p.1 p.2

/-- The flux of the coboundary of a finitely supported function through a partial translation is
zero, if the points that are sources of its pairs are the points that are targets. This holds
for a translation, and for the pairs `(g, x)` with `x` in one orbit of the powers of `g`. -/
theorem flux_coboundary_eq_zero {k : Type*} [CommRing k] [Group G] [MulAction G X] {f : X → k}
    (hf : (Function.support f).Finite) {U : Set (G × X)} (hU : IsPartialTranslation U)
    (hU' : Prod.snd '' U = (fun p : G × X ↦ p.1 • p.2) '' U) :
    flux (coboundary k G X f) U = 0 := by
  have hfin : ∀ φ : G × X → X, Set.InjOn φ U →
      (U ∩ Function.support fun p ↦ f (φ p)).Finite := fun φ hφ ↦
    Set.Finite.of_finite_image (hf.subset (by rintro _ ⟨p, hp, rfl⟩; exact hp.2))
      (hφ.mono Set.inter_subset_left)
  have hsub : ∑ᶠ p ∈ U, (f (p.1 • p.2) - f p.2) =
      ∑ᶠ p ∈ U, f (p.1 • p.2) - ∑ᶠ p ∈ U, f p.2 := by
    simp only [finsum_mem_def, Set.indicator_sub]
    exact finsum_sub_distrib
      (by simpa [Function.HasFiniteSupport, Set.support_indicator] using hfin _ hU.injOn_smul)
      (by simpa [Function.HasFiniteSupport, Set.support_indicator] using hfin _ hU.injOn_snd)
  simp only [flux, coboundary_apply]
  rw [hsub, ← finsum_mem_image hU.injOn_smul, ← finsum_mem_image hU.injOn_snd, hU', sub_self]

end MulAction
