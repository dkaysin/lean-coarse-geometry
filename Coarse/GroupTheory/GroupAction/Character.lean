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

A character of an action of a group `G` on a set `X` is a function `χ` on `G × X` with
`χ (g₂ * g₁) x = χ g₁ x + χ g₂ (g₁ • x)`: an additive function on the morphisms `x ⟶ g • x` of
the action groupoid. This file defines characters, the coboundary `f (g • x) - f x` of a function
`f` on `X`, the restriction of a character to the stabiliser of a point, and the functions on `G`
that correspond to the characters of a transitive action.

## Main definitions

* `MulAction.characters k G X`: the characters of the action, a submodule of `G → X → k`.
* `MulAction.locallyFiniteCharacters k G X`: the characters `χ` such that `χ g` has finite support
  for each `g`.
* `MulAction.coboundary k G X`: the linear map taking `f : X → k` to `fun g x ↦ f (g • x) - f x`.
* `MulAction.finiteCoboundaries k G X`: the coboundaries of the finitely supported functions.
* `MulAction.locallyFiniteCoboundaries k G X`: the locally finite characters that are
  coboundaries.
* `MulAction.loopRestriction k G X u`: the linear map taking a character `χ` to the homomorphism
  `h ↦ χ h u` on the stabiliser of `u`.
* `MulAction.admissible k G X u`: the homomorphisms on the stabiliser of `u` that are restrictions
  of locally finite characters.
* `MulAction.heightFunctions k G X u`: the functions `F` on `G` with `F 1 = 0` and
  `F (x * h) = F x + κ h` for `h` in the stabiliser of `u`, for some `κ`.
* `MulAction.heightFunction k G X u`: the linear map taking a character `χ` to the height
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
character. Here a character is a function `χ : G → X → k`, and `χ g x` is its value on the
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

variable (k G X : Type*) [CommRing k] [Group G] [MulAction G X]

/-! ### Characters -/

/-- The **characters** of an action of `G` on `X`: the functions `χ : G → X → k` with
`χ (g₂ * g₁) x = χ g₁ x + χ g₂ (g₁ • x)`. The value `χ g x` is the value of an additive function
on the morphism from `x` to `g • x` of the action groupoid.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
Definition 2.4, for conjugation. -/
def characters : Submodule k (G → X → k) where
  carrier := {χ | ∀ (g₁ g₂ : G) (x : X), χ (g₂ * g₁) x = χ g₁ x + χ g₂ (g₁ • x)}
  add_mem' {χ ψ} hχ hψ g₁ g₂ x := by
    simp only [Pi.add_apply, hχ g₁ g₂ x, hψ g₁ g₂ x]
    abel
  zero_mem' g₁ g₂ x := by simp
  smul_mem' c {χ} hχ g₁ g₂ x := by simp only [Pi.smul_apply, hχ g₁ g₂ x, smul_add]

/-- The **locally finite characters**: the characters `χ` such that `χ g` has finite support for
each `g`.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
Definition 2.4, for conjugation. -/
def locallyFiniteCharacters : Submodule k (G → X → k) where
  carrier := {χ | χ ∈ characters k G X ∧ ∀ g : G, (Function.support (χ g)).Finite}
  add_mem' {χ ψ} hχ hψ :=
    ⟨add_mem hχ.1 hψ.1, fun g ↦
      ((hχ.2 g).union (hψ.2 g)).subset (Function.support_add (χ g) (ψ g))⟩
  zero_mem' := ⟨zero_mem _, fun g ↦ by simp⟩
  smul_mem' c {χ} hχ :=
    ⟨Submodule.smul_mem _ c hχ.1, fun g ↦
      (hχ.2 g).subset (Function.support_const_smul_subset c (χ g))⟩

theorem locallyFiniteCharacters_le_characters :
    locallyFiniteCharacters k G X ≤ characters k G X :=
  fun _ hχ ↦ hχ.1

variable {k G X} in
/-- A character is locally finite as soon as `χ g` has finite support for every `g` in a set that
generates `G`. -/
theorem mem_locallyFiniteCharacters_of_closure {χ : G → X → k} (hχ : χ ∈ characters k G X)
    {s : Set G} (hs : Subgroup.closure s = ⊤) (h : ∀ g ∈ s, (Function.support (χ g)).Finite) :
    χ ∈ locallyFiniteCharacters k G X := by
  refine ⟨hχ, fun g ↦ ?_⟩
  have h1 : ∀ x, χ 1 x = 0 := fun x ↦ by simpa using hχ 1 1 x
  have hg : g ∈ Subgroup.closure s := hs ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => simp [Function.support, h1]
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    -- `χ (g₁ * g₂) x = χ g₂ x + χ g₁ (g₂ • x)`.
    refine (ih₂.union (ih₁.preimage (MulAction.injective g₂).injOn)).subset fun x hx ↦ ?_
    by_contra hn
    simp only [Set.mem_union, Function.mem_support, Set.mem_preimage, not_or, not_not] at hn
    exact hx (by rw [hχ g₂ g₁ x, hn.1, hn.2, add_zero])
  | inv g _ ih =>
    -- `χ g⁻¹ x = -χ g (g⁻¹ • x)`.
    refine (ih.preimage (MulAction.injective g⁻¹).injOn).subset fun x hx h0 ↦ hx ?_
    have e := hχ g g⁻¹ (g⁻¹ • x)
    rw [inv_mul_cancel, h1, smul_inv_smul, h0, zero_add] at e
    exact e.symm

variable {k G X} in
/-- The value of a character at `x • u` is the difference of its values at `u`. -/
theorem characters_apply_smul (χ : characters k G X) (g x : G) (u : X) :
    (χ : G → X → k) g (x • u) = (χ : G → X → k) (g * x) u - (χ : G → X → k) x u := by
  rw [χ.property x g u]
  abel

/-! ### Coboundaries -/

/-- The **coboundary** of a function `f` on `X` is the function `fun g x ↦ f (g • x) - f x`. A
function whose coboundary is `χ` is a potential of `χ`. -/
def coboundary : (X → k) →ₗ[k] G → X → k where
  toFun f g x := f (g • x) - f x
  map_add' f₁ f₂ := by
    ext g x
    simp only [Pi.add_apply]
    abel
  map_smul' c f := by
    ext g x
    simp [mul_sub]

variable {k G X} in
@[simp]
theorem coboundary_apply (f : X → k) (g : G) (x : X) :
    coboundary k G X f g x = f (g • x) - f x :=
  rfl

/-- The **finite coboundaries**: the coboundaries of the finitely supported functions. -/
noncomputable def finiteCoboundaries : Submodule k (G → X → k) :=
  LinearMap.range (coboundary k G X ∘ₗ (Finsupp.lcoeFun : (X →₀ k) →ₗ[k] X → k))

variable {k G X} in
/-- A coboundary is a character. -/
theorem coboundary_mem_characters (f : X → k) : coboundary k G X f ∈ characters k G X := by
  intro g₁ g₂ x
  simp only [coboundary_apply, mul_smul]
  abel

/-- The finite coboundaries are locally finite characters. -/
theorem finiteCoboundaries_le_locallyFiniteCharacters :
    finiteCoboundaries k G X ≤ locallyFiniteCharacters k G X := by
  rintro _ ⟨f, rfl⟩
  refine ⟨coboundary_mem_characters _, fun g ↦ ?_⟩
  have hf : (Function.support f).Finite := by
    rw [Finsupp.fun_support_eq]
    exact f.support.finite_toSet
  have h : (Function.support fun x ↦ f (g • x)).Finite :=
    hf.preimage (MulAction.injective g).injOn
  exact (h.union hf).subset (Function.support_sub _ _)

/-- The **locally finite coboundaries**: the locally finite characters that are coboundaries. -/
def locallyFiniteCoboundaries : Submodule k (G → X → k) :=
  locallyFiniteCharacters k G X ⊓ LinearMap.range (coboundary k G X)

/-! ### Loops -/

/-- The **restriction to the loops** at `u` takes a character `χ` to the homomorphism `h ↦ χ h u`
on the stabiliser of `u`.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
Proposition 2.11, for conjugation. -/
def loopRestriction (u : X) : characters k G X →ₗ[k] Additive (stabilizer G u) →+ k where
  toFun χ := AddMonoidHom.mk' (fun h ↦ (χ : G → X → k) (h.toMul : stabilizer G u) u) fun h₂ h₁ ↦ by
    have hu : ((h₁.toMul : stabilizer G u) : G) • u = u := h₁.toMul.property
    have hχ := χ.property (h₁.toMul : stabilizer G u) (h₂.toMul : stabilizer G u) u
    rw [hu] at hχ
    simpa [add_comm] using hχ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k G X} in
@[simp]
theorem loopRestriction_apply (u : X) (χ : characters k G X) (h : Additive (stabilizer G u)) :
    loopRestriction k G X u χ h = (χ : G → X → k) (h.toMul : stabilizer G u) u :=
  rfl

/-- The **admissible** homomorphisms at `u`: the restrictions of the locally finite characters to
the loops at `u`.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
Definition 2.9, for conjugation. -/
def admissible (u : X) : Submodule k (Additive (stabilizer G u) →+ k) :=
  LinearMap.range (loopRestriction k G X u ∘ₗ
    Submodule.inclusion (locallyFiniteCharacters_le_characters k G X))

variable {k G X} in
/-- A character is a coboundary if and only if its restriction to the loops at every point is
zero. -/
theorem mem_range_coboundary_iff (χ : characters k G X) :
    (χ : G → X → k) ∈ LinearMap.range (coboundary k G X) ↔
      ∀ u : X, loopRestriction k G X u χ = 0 := by
  constructor
  · rintro ⟨f, hf⟩ u
    ext h
    simp [← hf, mem_stabilizer_iff.mp h.property]
  · intro hχ
    have hloop : ∀ (z : X) (h : G), h • z = z → (χ : G → X → k) h z = 0 := fun z h hh ↦ by
      simpa using DFunLike.congr_fun (hχ z) (Additive.ofMul (⟨h, hh⟩ : stabilizer G z))
    -- A potential: fix a point `r y` in the orbit of each `y`, and `τ y` with `τ y • r y = y`.
    let r : X → X := fun y ↦ Quotient.out (Quotient.mk (orbitRel G X) y)
    have hr : ∀ y, ∃ g : G, g • r y = y := fun y ↦ by
      obtain ⟨g, hg⟩ := Quotient.mk_out (s := orbitRel G X) y
      refine ⟨g⁻¹, ?_⟩
      simp only [r, ← hg, inv_smul_smul]
    choose τ hτ using hr
    have hrs : ∀ (g : G) (y : X), r (g • y) = r y := fun g y ↦
      congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩)
    refine ⟨fun y ↦ (χ : G → X → k) (τ y) (r y), ?_⟩
    funext g y
    rw [coboundary_apply, hrs]
    conv_rhs => rw [← hτ y, characters_apply_smul]
    congr 1
    have hh : ((τ (g • y))⁻¹ * (g * τ y)) • r y = r y := by
      have h2 := hτ (g • y)
      rw [hrs] at h2
      rw [mul_smul, mul_smul, hτ y, inv_smul_eq_iff, h2]
    have e := χ.property ((τ (g • y))⁻¹ * (g * τ y)) (τ (g • y)) (r y)
    rw [mul_inv_cancel_left, hh, hloop _ _ hh, zero_add] at e
    exact e.symm

/-- For a transitive action, the kernel of the restriction to the loops at a point is the set of
characters that are coboundaries. -/
theorem ker_loopRestriction [IsPretransitive G X] (u : X) :
    LinearMap.ker (loopRestriction k G X u) =
      (LinearMap.range (coboundary k G X)).comap (characters k G X).subtype := by
  ext χ
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_range_coboundary_iff]
  refine ⟨fun hχ v ↦ ?_, fun hχ ↦ hχ u⟩
  obtain ⟨y, rfl⟩ := exists_smul_eq G u v
  ext h
  -- The value on a loop at `y • u` is the value on the conjugate loop at `u`.
  have hh : (h : G) • y • u = y • u := h.property
  have hc : (y⁻¹ * h * y) • u = u := by rw [mul_smul, mul_smul, hh, inv_smul_smul]
  have e0 : (χ : G → X → k) (y⁻¹ * h * y) u = 0 := by
    simpa using DFunLike.congr_fun hχ (Additive.ofMul (⟨_, hc⟩ : stabilizer G u))
  have e1 := χ.property y h u
  have e2 := χ.property (y⁻¹ * h * y) y u
  rw [hc, e0, zero_add] at e2
  simp only [← mul_assoc, mul_inv_cancel, one_mul] at e2
  rw [e2, left_eq_add] at e1
  simpa using e1

/-- For a transitive action, a locally finite character restricts to zero on the loops at a point
if and only if it is a coboundary. -/
theorem ker_loopRestriction_comp_inclusion [IsPretransitive G X] (u : X) :
    LinearMap.ker (loopRestriction k G X u ∘ₗ
        Submodule.inclusion (locallyFiniteCharacters_le_characters k G X)) =
      (locallyFiniteCoboundaries k G X).comap (locallyFiniteCharacters k G X).subtype := by
  ext χ
  have h := congrArg (Submodule.inclusion (locallyFiniteCharacters_le_characters k G X) χ ∈ ·)
    (ker_loopRestriction k G X u)
  simpa [locallyFiniteCoboundaries] using h

/-- For a transitive action, the restriction to the loops at `u` identifies the locally finite
characters modulo the locally finite coboundaries with the admissible homomorphisms at `u`.

[C. H. Houghton, *The first cohomology of a group with permutation module
coefficients*][houghton1978], Theorem 1. -/
noncomputable def quotientEquivAdmissible [IsPretransitive G X] (u : X) :
    (locallyFiniteCharacters k G X ⧸
      (locallyFiniteCoboundaries k G X).comap (locallyFiniteCharacters k G X).subtype) ≃ₗ[k]
      admissible k G X u :=
  (Submodule.quotEquivOfEq _ _ (ker_loopRestriction_comp_inclusion k G X u).symm).trans
    (LinearMap.quotKerEquivRange _)

/-! ### Height functions -/

/-- The **height functions** at `u`: the functions `F` on `G` with `F 1 = 0` and
`F (x * h) = F x + κ h` for all `h` in the stabiliser of `u`, for some function `κ`. -/
def heightFunctions (u : X) : Submodule k (G → k) where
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
def heightFunction (u : X) : characters k G X →ₗ[k] heightFunctions k G X u where
  toFun χ :=
    ⟨fun x ↦ (χ : G → X → k) x u, by simpa using χ.property 1 1 u,
      fun h ↦ (χ : G → X → k) h u, fun x h ↦ by
        have hu : (h : G) • u = u := h.property
        change (χ : G → X → k) (x * h) u = (χ : G → X → k) x u + (χ : G → X → k) h u
        rw [χ.property h x u, hu, add_comm]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k G X} in
@[simp]
theorem heightFunction_apply (u : X) (χ : characters k G X) (x : G) :
    (heightFunction k G X u χ : G → k) x = (χ : G → X → k) x u :=
  rfl

/-- For a transitive action, a character is determined by its height function at a point, and
every height function comes from a character. -/
theorem heightFunction_bijective [IsPretransitive G X] (u : X) :
    Function.Bijective (heightFunction k G X u) := by
  refine ⟨fun χ ψ h ↦ Subtype.ext <| funext fun g ↦ funext fun y ↦ ?_, fun F ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := exists_smul_eq G u y
    have hx : ∀ z, (χ : G → X → k) z u = (ψ : G → X → k) z u := fun z ↦
      congrFun (congrArg Subtype.val h) z
    rw [characters_apply_smul, characters_apply_smul, hx, hx]
  · obtain ⟨hF1, κ, hκ⟩ := F.property
    choose σ hσ using fun y : X ↦ exists_smul_eq G u y
    -- The difference `F (g * x) - F x` depends only on the point `x • u`.
    have key : ∀ (g x : G) (y : X), x • u = y →
        (F : G → k) (g * x) - (F : G → k) x =
          (F : G → k) (g * σ y) - (F : G → k) (σ y) := by
      intro g x y hxy
      have hh : x⁻¹ * σ y ∈ stabilizer G u := by
        rw [mem_stabilizer_iff, mul_smul, hσ, ← hxy, inv_smul_smul]
      have e1 := hκ (g * x) ⟨_, hh⟩
      have e2 := hκ x ⟨_, hh⟩
      simp only [mul_assoc, mul_inv_cancel_left] at e1 e2
      rw [e1, e2]
      abel
    refine ⟨⟨fun g y ↦ (F : G → k) (g * σ y) - (F : G → k) (σ y), ?_⟩, ?_⟩
    · intro g₁ g₂ y
      simp only
      rw [← key g₂ (g₁ * σ y) (g₁ • y) (by rw [mul_smul, hσ]), mul_assoc]
      abel
    · apply Subtype.ext
      funext x
      change (F : G → k) (x * σ u) - (F : G → k) (σ u) = (F : G → k) x
      rw [← key x 1 u (one_smul G u), mul_one, hF1, sub_zero]

/-- For a transitive action, the characters are the height functions at a point: `χ` corresponds
to `x ↦ χ x u`. -/
noncomputable def charactersEquivHeightFunctions [IsPretransitive G X] (u : X) :
    characters k G X ≃ₗ[k] heightFunctions k G X u :=
  LinearEquiv.ofBijective (heightFunction k G X u) (heightFunction_bijective k G X u)

variable {k G X} in
/-- For a transitive action, a character is locally finite if and only if, for each `g`, its
height function `F` at `u` changes under left multiplication by `g` on finitely many left cosets
of the stabiliser of `u`: the points `x • u` with `F (g * x) ≠ F x` form a finite set. -/
theorem mem_locallyFiniteCharacters_iff_heightFunction [IsPretransitive G X] (u : X)
    (χ : characters k G X) :
    (χ : G → X → k) ∈ locallyFiniteCharacters k G X ↔
      ∀ g : G, ((fun x : G ↦ x • u) ''
        {x | (heightFunction k G X u χ : G → k) (g * x) ≠
          (heightFunction k G X u χ : G → k) x}).Finite := by
  have hset : ∀ g : G, (fun x : G ↦ x • u) ''
      {x | (heightFunction k G X u χ : G → k) (g * x) ≠ (heightFunction k G X u χ : G → k) x} =
      Function.support ((χ : G → X → k) g) := by
    intro g
    ext y
    obtain ⟨x, rfl⟩ := exists_smul_eq G u y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Function.mem_support, heightFunction_apply]
    constructor
    · rintro ⟨z, hz, hzy⟩
      rwa [← hzy, characters_apply_smul, sub_ne_zero]
    · intro h
      exact ⟨x, by rwa [characters_apply_smul, sub_ne_zero] at h, rfl⟩
  simp only [hset]
  exact and_iff_right χ.property

end MulAction
