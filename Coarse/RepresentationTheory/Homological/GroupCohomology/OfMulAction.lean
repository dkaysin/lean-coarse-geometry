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

For a group `G` acting on a set `Ω`, the locally finite characters of the action are the
`1`-cocycles of `G` in the permutation module `k[Ω]`: a character `χ` corresponds to the cocycle
`h ↦ ∑ b, χ h b • (h • b)`. The coboundaries of finitely supported functions correspond to the
`1`-coboundaries.

## Main definitions

* `MulAction.cochain k G Ω`: the linear map taking a locally finite character `χ` to the function
  `h ↦ ∑ b, χ h b • (h • b)` from `G` to `k[Ω]`.
* `MulAction.locallyFiniteCharactersEquivCocycles k G Ω`: the linear equivalence of the locally
  finite characters with `groupCohomology.cocycles₁ (Rep.ofMulAction k G Ω)`.

## Main statements

* `MulAction.range_cochain`: the functions `MulAction.cochain k G Ω χ` are the `1`-cocycles.
* `MulAction.map_finiteCoboundaries`: the finite coboundaries correspond to the `1`-coboundaries.

## Implementation notes

The coefficient of `b` in `MulAction.cochain k G Ω χ h` is `χ h (h⁻¹ • b)`. The types `k`, `G`
and `Ω` are in one universe, as `Rep.ofMulAction` asks.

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

variable (k G Ω : Type u) [CommRing k] [Group G] [MulAction G Ω]

/-- The linear map taking a locally finite character `χ` to the function
`h ↦ ∑ b, χ h b • (h • b)` from `G` to the permutation module `k[Ω]`. -/
noncomputable def cochain : locallyFiniteCharacters k G Ω →ₗ[k] G → Rep.ofMulAction k G Ω :=
  LinearMap.pi fun h ↦ (MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ
    { toFun := fun χ ↦ Finsupp.ofSupportFinite (fun b ↦ (χ : G → Ω → k) h (h⁻¹ • b))
        (((χ.property.2 h).image (h • ·)).subset fun b hb ↦ ⟨h⁻¹ • b, hb, smul_inv_smul h b⟩)
      map_add' := fun _ _ ↦ Finsupp.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ Finsupp.ext fun _ ↦ rfl }

/-- A locally finite character is determined by its function `h ↦ ∑ b, χ h b • (h • b)`. -/
theorem cochain_injective : Function.Injective (cochain k G Ω) := by
  sorry

/-- The functions `h ↦ ∑ b, χ h b • (h • b)` of the locally finite characters are the
`1`-cocycles of `G` in the permutation module `k[Ω]`. -/
theorem range_cochain :
    LinearMap.range (cochain k G Ω) = cocycles₁ (Rep.ofMulAction k G Ω) := by
  sorry

/-- The locally finite characters of an action of `G` on `Ω` are the `1`-cocycles of `G` in the
permutation module `k[Ω]`: `χ` corresponds to `h ↦ ∑ b, χ h b • (h • b)`.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
Remark 2.15, for conjugation. -/
noncomputable def locallyFiniteCharactersEquivCocycles :
    locallyFiniteCharacters k G Ω ≃ₗ[k] cocycles₁ (Rep.ofMulAction k G Ω) :=
  (LinearEquiv.ofInjective (cochain k G Ω) (cochain_injective k G Ω)).trans
    (LinearEquiv.ofEq _ _ (range_cochain k G Ω))

/-- The coboundaries of the finitely supported functions correspond to the `1`-coboundaries of `G`
in the permutation module `k[Ω]`. -/
theorem map_finiteCoboundaries :
    ((finiteCoboundaries k G Ω).comap (locallyFiniteCharacters k G Ω).subtype).map
        (cochain k G Ω) =
      coboundaries₁ (Rep.ofMulAction k G Ω) := by
  sorry

end MulAction
