/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.GroupTheory.GroupAction.Character
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Locally finite characters and cocycles of the permutation module

For a group `G` acting on a set `X`, the locally finite characters of the action are the
`1`-cocycles of `G` in the permutation module `k[X]`: a character `χ` corresponds to the cocycle
`g ↦ ∑ x, χ g x • (g • x)`. The coboundaries of finitely supported functions correspond to the
`1`-coboundaries.

## Main definitions

* `MulAction.cochain k G X`: the linear map taking a locally finite character `χ` to the function
  `g ↦ ∑ x, χ g x • (g • x)` from `G` to `k[X]`.
* `MulAction.locallyFiniteCharactersEquivCocycles k G X`: the linear equivalence of the locally
  finite characters with `groupCohomology.cocycles₁ (Rep.ofMulAction k G X)`.

## Main statements

* `MulAction.range_cochain`: the functions `MulAction.cochain k G X χ` are the `1`-cocycles.
* `MulAction.map_finiteCoboundaries`: the finite coboundaries correspond to the `1`-coboundaries.

## Implementation notes

The coefficient of `x` in `MulAction.cochain k G X χ g` is `χ g (g⁻¹ • x)`. The types `k`, `G`
and `X` are in one universe, as `Rep.ofMulAction` asks.

## References

* [C. H. Houghton, *The first cohomology of a group with permutation module
  coefficients*][houghton1978], §2
* [A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
  Remark 2.15

## Tags

group action, character, cocycle, group cohomology, permutation module
-/

@[expose] public section

universe u

namespace MulAction

open groupCohomology

variable (k G X : Type u) [CommRing k] [Group G] [MulAction G X]

/-- The linear map taking a locally finite character `χ` to the function
`g ↦ ∑ x, χ g x • (g • x)` from `G` to the permutation module `k[X]`. -/
noncomputable def cochain : locallyFiniteCharacters k G X →ₗ[k] G → Rep.ofMulAction k G X :=
  LinearMap.pi fun g ↦ (MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ
    { toFun := fun χ ↦ Finsupp.ofSupportFinite (fun x ↦ (χ : G → X → k) g (g⁻¹ • x))
        (((χ.property.2 g).image (g • ·)).subset fun x hx ↦ ⟨g⁻¹ • x, hx, smul_inv_smul g x⟩)
      map_add' := fun _ _ ↦ Finsupp.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ Finsupp.ext fun _ ↦ rfl }

/-- A locally finite character is determined by its function `g ↦ ∑ x, χ g x • (g • x)`. -/
theorem cochain_injective : Function.Injective (cochain k G X) := by
  sorry

/-- The functions `g ↦ ∑ x, χ g x • (g • x)` of the locally finite characters are the
`1`-cocycles of `G` in the permutation module `k[X]`. -/
theorem range_cochain :
    LinearMap.range (cochain k G X) = cocycles₁ (Rep.ofMulAction k G X) := by
  sorry

/-- The locally finite characters of an action of `G` on `X` are the `1`-cocycles of `G` in the
permutation module `k[X]`: `χ` corresponds to `g ↦ ∑ x, χ g x • (g • x)`.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
Remark 2.15, for conjugation. -/
noncomputable def locallyFiniteCharactersEquivCocycles :
    locallyFiniteCharacters k G X ≃ₗ[k] cocycles₁ (Rep.ofMulAction k G X) :=
  (LinearEquiv.ofInjective (cochain k G X) (cochain_injective k G X)).trans
    (LinearEquiv.ofEq _ _ (range_cochain k G X))

/-- The coboundaries of the finitely supported functions correspond to the `1`-coboundaries of `G`
in the permutation module `k[X]`. -/
theorem map_finiteCoboundaries :
    ((finiteCoboundaries k G X).comap (locallyFiniteCharacters k G X).subtype).map
        (cochain k G X) =
      coboundaries₁ (Rep.ofMulAction k G X) := by
  sorry

end MulAction
