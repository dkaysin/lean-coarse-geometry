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
* `groupCohomology.quotientEquivH1 A`: the `1`-cocycles modulo the `1`-coboundaries as `H1 A`.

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

variable {k G X} in
theorem coeff_cochain (χ : locallyFiniteCharacters k G X) (g : G) (x : X) :
    MonoidAlgebra.coeff (cochain k G X χ g : MonoidAlgebra k X) x = (χ : G → X → k) g (g⁻¹ • x) :=
  rfl

/-- A locally finite character is determined by its function `g ↦ ∑ x, χ g x • (g • x)`. -/
theorem cochain_injective : Function.Injective (cochain k G X) := by
  intro χ ψ h
  ext g x
  simpa [coeff_cochain] using
    congrArg (fun c : G → Rep.ofMulAction k G X ↦ MonoidAlgebra.coeff (c g : MonoidAlgebra k X)
      (g • x)) h

/-- The functions `g ↦ ∑ x, χ g x • (g • x)` of the locally finite characters are the
`1`-cocycles of `G` in the permutation module `k[X]`. -/
theorem range_cochain :
    LinearMap.range (cochain k G X) = cocycles₁ (Rep.ofMulAction k G X) := by
  ext c
  rw [LinearMap.mem_range, mem_cocycles₁_iff]
  constructor
  · rintro ⟨χ, rfl⟩ g₂ g₁
    apply MonoidAlgebra.coeff_injective
    ext y
    have e := χ.property.1 g₁ g₂ ((g₂ * g₁)⁻¹ • y)
    simp only [coeff_cochain, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      Representation.coeff_ofMulAction, mul_inv_rev, mul_smul, smul_inv_smul] at e ⊢
    rw [e, add_comm]
  · intro hc
    -- The character of a cocycle: `χ g x` is the coefficient of `g • x` in `c g`.
    have hfin : ∀ g, (Function.support fun x ↦ MonoidAlgebra.coeff (c g : MonoidAlgebra k X)
        (g • x)).Finite := fun g ↦
      (by rw [Finsupp.fun_support_eq]; exact Finset.finite_toSet _ :
        (Function.support (MonoidAlgebra.coeff (c g : MonoidAlgebra k X))).Finite).preimage
        (MulAction.injective g).injOn
    refine ⟨⟨fun g x ↦ MonoidAlgebra.coeff (c g : MonoidAlgebra k X) (g • x),
      fun g₁ g₂ x ↦ ?_, hfin⟩, ?_⟩
    · have e := congrArg (fun a : Rep.ofMulAction k G X ↦
        MonoidAlgebra.coeff (a : MonoidAlgebra k X) ((g₂ * g₁) • x)) (hc g₂ g₁)
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, Representation.coeff_ofMulAction,
        mul_smul, inv_smul_smul] at e
      change MonoidAlgebra.coeff (c (g₂ * g₁) : MonoidAlgebra k X) ((g₂ * g₁) • x) =
        MonoidAlgebra.coeff (c g₁ : MonoidAlgebra k X) (g₁ • x) +
          MonoidAlgebra.coeff (c g₂ : MonoidAlgebra k X) (g₂ • g₁ • x)
      rw [mul_smul, e, add_comm]
    · funext g
      apply MonoidAlgebra.coeff_injective
      ext x
      simp [coeff_cochain]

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
  -- The finite coboundary of `f` goes to the coboundary of `-∑ x, f x • x`.
  have key : ∀ f : X →₀ k, ∀ hf, cochain k G X ⟨coboundary k G X f, hf⟩ =
      (d₀₁ (Rep.ofMulAction k G X)).hom (MonoidAlgebra.ofCoeff (-f)) := by
    intro f hf
    funext g
    apply MonoidAlgebra.coeff_injective
    ext y
    simp [coeff_cochain, d₀₁, Representation.coeff_ofMulAction]
    abel
  ext c
  constructor
  · rintro ⟨⟨χ, hχ⟩, ⟨f, hf⟩, rfl⟩
    obtain rfl : coboundary k G X f = χ := hf
    exact ⟨_, (key f hχ).symm⟩
  · rintro ⟨a, rfl⟩
    have hmem := finiteCoboundaries_le_locallyFiniteCharacters k G X
      ⟨-MonoidAlgebra.coeff a, rfl⟩
    refine ⟨⟨_, hmem⟩, ⟨-MonoidAlgebra.coeff a, rfl⟩, ?_⟩
    exact (key (-MonoidAlgebra.coeff a) hmem).trans (by rw [neg_neg])

/-- The finite coboundaries correspond to the `1`-coboundaries under
`MulAction.locallyFiniteCharactersEquivCocycles`. -/
theorem map_finiteCoboundaries_locallyFiniteCharactersEquivCocycles :
    ((finiteCoboundaries k G X).comap (locallyFiniteCharacters k G X).subtype).map
        (locallyFiniteCharactersEquivCocycles k G X).toLinearMap =
      (coboundaries₁ (Rep.ofMulAction k G X)).comap
        (cocycles₁ (Rep.ofMulAction k G X)).subtype := by
  apply Submodule.map_injective_of_injective (cocycles₁ (Rep.ofMulAction k G X)).injective_subtype
  rw [← Submodule.map_comp, Submodule.map_comap_eq, Submodule.range_subtype]
  have h : (cocycles₁ (Rep.ofMulAction k G X)).subtype ∘ₗ
      (locallyFiniteCharactersEquivCocycles k G X).toLinearMap = cochain k G X := rfl
  rw [h, map_finiteCoboundaries, inf_eq_right.2 (coboundaries₁_le_cocycles₁ _)]

end MulAction

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)

/-- The first group cohomology is the quotient of the `1`-cocycles by the `1`-coboundaries. -/
noncomputable def quotientEquivH1 :
    (cocycles₁ A ⧸ (coboundaries₁ A).comap (cocycles₁ A).subtype) ≃ₗ[k] H1 A :=
  LinearEquiv.ofBijective
    (Submodule.liftQ _ (H1π A).hom fun x hx ↦ (H1π_eq_zero_iff x).2 hx)
    ⟨by
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot _ _ _ fun x hx ↦ (H1π_eq_zero_iff x).1 hx,
    fun y ↦ by
      obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (H1π A)).1 inferInstance y
      exact ⟨Submodule.Quotient.mk x, rfl⟩⟩

end groupCohomology
