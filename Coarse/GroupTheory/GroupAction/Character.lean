/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Hom
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.LinearAlgebra.Isomorphisms

import Mathlib.Tactic.Abel

/-!
# Characters of group actions

A character of an action of a group `G` on a set `Ω` is a function `χ` on `G × Ω` with
`χ (g₂ * g₁) x = χ g₁ x + χ g₂ (g₁ • x)`: an additive function on the morphisms `x ⟶ g • x` of
the action groupoid. This file defines characters, the coboundary `f (g • x) - f x` of a function
`f` on `Ω`, the restriction of a character to the stabiliser of a point, and the functions on `G`
that correspond to the characters of a transitive action.

## Main definitions

* `MulAction.characters k G Ω`: the characters of the action, a submodule of `G → Ω → k`.
* `MulAction.locallyFiniteCharacters k G Ω`: the characters `χ` such that `χ g` has finite support
  for each `g`.
* `MulAction.coboundary k G Ω`: the linear map taking `f : Ω → k` to `fun g x ↦ f (g • x) - f x`.
* `MulAction.finiteCoboundaries k G Ω`: the coboundaries of the finitely supported functions.
* `MulAction.locallyFiniteCoboundaries k G Ω`: the locally finite characters that are
  coboundaries.
* `MulAction.loopRestriction k G Ω u`: the linear map taking a character `χ` to the homomorphism
  `h ↦ χ h u` on the stabiliser of `u`.
* `MulAction.admissible k G Ω u`: the homomorphisms on the stabiliser of `u` that are restrictions
  of locally finite characters.
* `MulAction.heightFunctions k G Ω u`: the functions `F` on `G` with `F 1 = 0` and
  `F (x * h) = F x + κ h` for `h` in the stabiliser of `u`, for some `κ`.
* `MulAction.heightFunction k G Ω u`: the linear map taking a character `χ` to the height
  function `x ↦ χ x u`.

## Main statements

* `MulAction.mem_range_coboundary_iff`: a character is a coboundary if and only if its restriction
  to the loops at every point is zero.
* `MulAction.quotientEquivAdmissible`: for a transitive action, the locally finite characters
  modulo the locally finite coboundaries are the admissible homomorphisms at a point.
* `MulAction.charactersEquivHeightFunctions`: for a transitive action, the characters are the
  height functions at a point.
* `MulAction.mem_locallyFiniteCharacters_iff_heightFunction`: for a transitive action, a character
  is locally finite if and only if its height function changes under left multiplication by each
  element on finitely many cosets of the stabiliser.

## Implementation notes

The sources work with the action groupoid and call an additive function on its morphisms a
character. Here a character is a function `χ : G → Ω → k`, and `χ g x` is its value on the
morphism from `x` to `g • x`. The sources use right actions.

## References

* [C. H. Houghton, *The first cohomology of a group with permutation module
  coefficients*][houghton1978], §2, Theorem 1
* [A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
  Definitions 2.4 and 2.9, Propositions 2.10 and 2.11

## Tags

group action, action groupoid, character, cocycle, potential, stabiliser
-/

@[expose] public section

namespace MulAction

variable (k G Ω : Type*) [CommRing k] [Group G] [MulAction G Ω]

/-! ### Characters -/

/-- The **characters** of an action of `G` on `Ω`: the functions `χ : G → Ω → k` with
`χ (g₂ * g₁) x = χ g₁ x + χ g₂ (g₁ • x)`. The value `χ g x` is the value of an additive function
on the morphism from `x` to `g • x` of the action groupoid.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
Definition 2.4, for conjugation. -/
def characters : Submodule k (G → Ω → k) where
  carrier := {χ | ∀ (g₁ g₂ : G) (x : Ω), χ (g₂ * g₁) x = χ g₁ x + χ g₂ (g₁ • x)}
  add_mem' {χ ψ} hχ hψ g₁ g₂ x := by
    simp only [Pi.add_apply, hχ g₁ g₂ x, hψ g₁ g₂ x]
    abel
  zero_mem' g₁ g₂ x := by simp
  smul_mem' c {χ} hχ g₁ g₂ x := by simp only [Pi.smul_apply, hχ g₁ g₂ x, smul_add]

/-- The **locally finite characters**: the characters `χ` such that `χ g` has finite support for
each `g`.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
Definition 2.4, for conjugation. -/
def locallyFiniteCharacters : Submodule k (G → Ω → k) where
  carrier := {χ | χ ∈ characters k G Ω ∧ ∀ g : G, (Function.support (χ g)).Finite}
  add_mem' {χ ψ} hχ hψ :=
    ⟨add_mem hχ.1 hψ.1, fun g ↦
      ((hχ.2 g).union (hψ.2 g)).subset (Function.support_add (χ g) (ψ g))⟩
  zero_mem' := ⟨zero_mem _, fun g ↦ by simp⟩
  smul_mem' c {χ} hχ :=
    ⟨Submodule.smul_mem _ c hχ.1, fun g ↦
      (hχ.2 g).subset (Function.support_const_smul_subset c (χ g))⟩

theorem locallyFiniteCharacters_le_characters :
    locallyFiniteCharacters k G Ω ≤ characters k G Ω :=
  fun _ hχ ↦ hχ.1

/-! ### Coboundaries -/

/-- The **coboundary** of a function `f` on `Ω` is the function `fun g x ↦ f (g • x) - f x`. A
function whose coboundary is `χ` is a potential of `χ`. -/
def coboundary : (Ω → k) →ₗ[k] G → Ω → k where
  toFun f g x := f (g • x) - f x
  map_add' f₁ f₂ := by
    ext g x
    simp only [Pi.add_apply]
    abel
  map_smul' c f := by
    ext g x
    simp [mul_sub]

variable {k G Ω} in
@[simp]
theorem coboundary_apply (f : Ω → k) (g : G) (x : Ω) :
    coboundary k G Ω f g x = f (g • x) - f x :=
  rfl

/-- The **finite coboundaries**: the coboundaries of the finitely supported functions. -/
noncomputable def finiteCoboundaries : Submodule k (G → Ω → k) :=
  LinearMap.range (coboundary k G Ω ∘ₗ (Finsupp.lcoeFun : (Ω →₀ k) →ₗ[k] Ω → k))

/-- The **locally finite coboundaries**: the locally finite characters that are coboundaries. -/
def locallyFiniteCoboundaries : Submodule k (G → Ω → k) :=
  locallyFiniteCharacters k G Ω ⊓ LinearMap.range (coboundary k G Ω)

/-! ### Loops -/

/-- The **restriction to the loops** at `u` takes a character `χ` to the homomorphism `h ↦ χ h u`
on the stabiliser of `u`.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
Proposition 2.11, for conjugation. -/
def loopRestriction (u : Ω) : characters k G Ω →ₗ[k] Additive (stabilizer G u) →+ k where
  toFun χ := AddMonoidHom.mk' (fun h ↦ (χ : G → Ω → k) (h.toMul : stabilizer G u) u) fun h₂ h₁ ↦ by
    have hu : ((h₁.toMul : stabilizer G u) : G) • u = u := h₁.toMul.property
    have hχ := χ.property (h₁.toMul : stabilizer G u) (h₂.toMul : stabilizer G u) u
    rw [hu] at hχ
    simpa [add_comm] using hχ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k G Ω} in
@[simp]
theorem loopRestriction_apply (u : Ω) (χ : characters k G Ω) (h : Additive (stabilizer G u)) :
    loopRestriction k G Ω u χ h = (χ : G → Ω → k) (h.toMul : stabilizer G u) u :=
  rfl

/-- The **admissible** homomorphisms at `u`: the restrictions of the locally finite characters to
the loops at `u`.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
Definition 2.9, for conjugation. -/
def admissible (u : Ω) : Submodule k (Additive (stabilizer G u) →+ k) :=
  LinearMap.range (loopRestriction k G Ω u ∘ₗ
    Submodule.inclusion (locallyFiniteCharacters_le_characters k G Ω))

variable {k G Ω} in
/-- A character is a coboundary if and only if its restriction to the loops at every point is
zero. -/
theorem mem_range_coboundary_iff (χ : characters k G Ω) :
    (χ : G → Ω → k) ∈ LinearMap.range (coboundary k G Ω) ↔
      ∀ u : Ω, loopRestriction k G Ω u χ = 0 := by
  sorry

/-- For a transitive action, the kernel of the restriction to the loops at a point is the set of
characters that are coboundaries. -/
theorem ker_loopRestriction [IsPretransitive G Ω] (u : Ω) :
    LinearMap.ker (loopRestriction k G Ω u) =
      (LinearMap.range (coboundary k G Ω)).comap (characters k G Ω).subtype := by
  sorry

/-- For a transitive action, a locally finite character restricts to zero on the loops at a point
if and only if it is a coboundary. -/
theorem ker_loopRestriction_comp_inclusion [IsPretransitive G Ω] (u : Ω) :
    LinearMap.ker (loopRestriction k G Ω u ∘ₗ
        Submodule.inclusion (locallyFiniteCharacters_le_characters k G Ω)) =
      (locallyFiniteCoboundaries k G Ω).comap (locallyFiniteCharacters k G Ω).subtype := by
  ext χ
  have h := congrArg (Submodule.inclusion (locallyFiniteCharacters_le_characters k G Ω) χ ∈ ·)
    (ker_loopRestriction k G Ω u)
  simpa [locallyFiniteCoboundaries] using h

/-- For a transitive action, the restriction to the loops at `u` identifies the locally finite
characters modulo the locally finite coboundaries with the admissible homomorphisms at `u`.

[C. H. Houghton, *The first cohomology of a group with permutation module
coefficients*][houghton1978], Theorem 1. -/
noncomputable def quotientEquivAdmissible [IsPretransitive G Ω] (u : Ω) :
    (locallyFiniteCharacters k G Ω ⧸
      (locallyFiniteCoboundaries k G Ω).comap (locallyFiniteCharacters k G Ω).subtype) ≃ₗ[k]
      admissible k G Ω u :=
  (Submodule.quotEquivOfEq _ _ (ker_loopRestriction_comp_inclusion k G Ω u).symm).trans
    (LinearMap.quotKerEquivRange _)

/-! ### Height functions -/

/-- The **height functions** at `u`: the functions `F` on `G` with `F 1 = 0` and
`F (x * h) = F x + κ h` for all `h` in the stabiliser of `u`, for some function `κ`. -/
def heightFunctions (u : Ω) : Submodule k (G → k) where
  carrier := {F | F 1 = 0 ∧
    ∃ κ : stabilizer G u → k, ∀ (x : G) (h : stabilizer G u), F (x * h) = F x + κ h}
  add_mem' := by
    rintro F F' ⟨hF, κ, hκ⟩ ⟨hF', κ', hκ'⟩
    refine ⟨by simp [hF, hF'], κ + κ', fun x h ↦ ?_⟩
    simp only [Pi.add_apply, hκ, hκ']
    abel
  zero_mem' := ⟨rfl, 0, fun _ _ ↦ by simp⟩
  smul_mem' := by
    rintro c F ⟨hF, κ, hκ⟩
    exact ⟨by simp [hF], c • κ, fun x h ↦ by simp [hκ, mul_add]⟩

/-- The **height function** of a character `χ` at `u` is the function `x ↦ χ x u` on `G`. -/
def heightFunction (u : Ω) : characters k G Ω →ₗ[k] heightFunctions k G Ω u where
  toFun χ :=
    ⟨fun x ↦ (χ : G → Ω → k) x u, by simpa using χ.property 1 1 u,
      fun h ↦ (χ : G → Ω → k) h u, fun x h ↦ by
        have hu : (h : G) • u = u := h.property
        change (χ : G → Ω → k) (x * h) u = (χ : G → Ω → k) x u + (χ : G → Ω → k) h u
        rw [χ.property h x u, hu, add_comm]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k G Ω} in
@[simp]
theorem heightFunction_apply (u : Ω) (χ : characters k G Ω) (x : G) :
    (heightFunction k G Ω u χ : G → k) x = (χ : G → Ω → k) x u :=
  rfl

/-- For a transitive action, a character is determined by its height function at a point, and
every height function comes from a character. -/
theorem heightFunction_bijective [IsPretransitive G Ω] (u : Ω) :
    Function.Bijective (heightFunction k G Ω u) := by
  sorry

/-- For a transitive action, the characters are the height functions at a point: `χ` corresponds
to `x ↦ χ x u`. -/
noncomputable def charactersEquivHeightFunctions [IsPretransitive G Ω] (u : Ω) :
    characters k G Ω ≃ₗ[k] heightFunctions k G Ω u :=
  LinearEquiv.ofBijective (heightFunction k G Ω u) (heightFunction_bijective k G Ω u)

variable {k G Ω} in
/-- For a transitive action, a character is locally finite if and only if, for each `g`, its
height function `F` at `u` changes under left multiplication by `g` on finitely many left cosets
of the stabiliser of `u`: the points `x • u` with `F (g * x) ≠ F x` form a finite set. -/
theorem mem_locallyFiniteCharacters_iff_heightFunction [IsPretransitive G Ω] (u : Ω)
    (χ : characters k G Ω) :
    (χ : G → Ω → k) ∈ locallyFiniteCharacters k G Ω ↔
      ∀ g : G, ((fun x : G ↦ x • u) ''
        {x | (heightFunction k G Ω u χ : G → k) (g * x) ≠
          (heightFunction k G Ω u χ : G → k) x}).Finite := by
  sorry

end MulAction
