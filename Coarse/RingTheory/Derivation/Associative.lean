/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Quotient.Defs

import Mathlib.Tactic.NoncommRing

/-!
# Derivations of an associative algebra

A derivation of an algebra `A` over a commutative ring `R` is an `R`-linear map `D : A → A` with
`D (a * b) = D a * b + a * D b`. The algebra need not be commutative. The inner derivation of
`c : A` is `a ↦ c * a - a * c`, and the outer derivations are the derivations modulo the inner
ones.

## Main definitions

* `AlgDerivation R A`: the derivations of `A`, as a structure extending `A →ₗ[R] A`, with the
  structure of an `R`-module.
* `AlgDerivation.ad R A`: the linear map taking `c : A` to its inner derivation
  `a ↦ c * a - a * c`.
* `AlgDerivation.innerDerivations R A`: the inner derivations, the range of `AlgDerivation.ad`.
* `AlgDerivation.OuterDerivations R A`: the derivations modulo the inner derivations.

## Implementation notes

Mathlib's `Derivation R A M` asks `A` to be commutative, so it does not apply to the group algebra
of a noncommutative group. `AlgDerivation R A` follows its pattern, and that of `LieDerivation`,
for derivations of `A` with values in `A`: a structure extending a linear map, with its additive
group and module structures pulled back along `AlgDerivation.toLinearMap`.

## Tags

derivation, inner derivation, outer derivation, noncommutative algebra
-/

@[expose] public section

/-- A **derivation** of an `R`-algebra `A`, which need not be commutative: an `R`-linear map
`D : A → A` with `D (a * b) = D a * b + a * D b`. -/
structure AlgDerivation (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    extends A →ₗ[R] A where
  /-- The Leibniz rule. -/
  protected leibniz' (a b : A) : toLinearMap (a * b) = toLinearMap a * b + a * toLinearMap b

namespace AlgDerivation

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

instance : FunLike (AlgDerivation R A) A A where
  coe D := D.toFun
  coe_injective D E h := by
    rcases D with ⟨⟨⟨f, _⟩, _⟩, _⟩
    rcases E with ⟨⟨⟨g, _⟩, _⟩, _⟩
    cases h
    rfl

instance : LinearMapClass (AlgDerivation R A) R A A where
  map_add D := D.map_add'
  map_smulₛₗ D := D.map_smul'

@[simp]
theorem toLinearMap_apply (D : AlgDerivation R A) (a : A) : D.toLinearMap a = D a :=
  rfl

theorem toLinearMap_injective :
    Function.Injective (toLinearMap : AlgDerivation R A → A →ₗ[R] A) :=
  fun _ _ h ↦ DFunLike.coe_injective (congrArg (fun f : A →ₗ[R] A ↦ (f : A → A)) h)

@[ext]
theorem ext {D E : AlgDerivation R A} (h : ∀ a, D a = E a) : D = E :=
  DFunLike.ext _ _ h

theorem leibniz (D : AlgDerivation R A) (a b : A) : D (a * b) = D a * b + a * D b :=
  D.leibniz' a b

/-! ### The module of derivations -/

instance : Zero (AlgDerivation R A) :=
  ⟨⟨0, fun a b ↦ by simp⟩⟩

instance : Add (AlgDerivation R A) :=
  ⟨fun D E ↦ ⟨D.toLinearMap + E.toLinearMap, fun a b ↦ by
    simp only [LinearMap.add_apply, toLinearMap_apply, leibniz, add_mul, mul_add]
    abel⟩⟩

instance : Neg (AlgDerivation R A) :=
  ⟨fun D ↦ ⟨-D.toLinearMap, fun a b ↦ by
    simp only [LinearMap.neg_apply, toLinearMap_apply, leibniz, neg_add, neg_mul, mul_neg]⟩⟩

instance : Sub (AlgDerivation R A) :=
  ⟨fun D E ↦ ⟨D.toLinearMap - E.toLinearMap, fun a b ↦ by
    simp only [LinearMap.sub_apply, toLinearMap_apply, leibniz, sub_mul, mul_sub]
    abel⟩⟩

instance {S : Type*} [Monoid S] [DistribMulAction S A] [SMulCommClass R S A]
    [IsScalarTower S A A] [SMulCommClass S A A] : SMul S (AlgDerivation R A) :=
  ⟨fun c D ↦ ⟨c • D.toLinearMap, fun a b ↦ by
    simp only [LinearMap.smul_apply, toLinearMap_apply, leibniz, smul_add, smul_mul_assoc,
      mul_smul_comm]⟩⟩

@[simp]
theorem coe_zero : ⇑(0 : AlgDerivation R A) = 0 :=
  rfl

@[simp]
theorem coe_add (D E : AlgDerivation R A) : ⇑(D + E) = D + E :=
  rfl

@[simp]
theorem coe_neg (D : AlgDerivation R A) : ⇑(-D) = -D :=
  rfl

@[simp]
theorem coe_sub (D E : AlgDerivation R A) : ⇑(D - E) = D - E :=
  rfl

@[simp]
theorem coe_smul {S : Type*} [Monoid S] [DistribMulAction S A] [SMulCommClass R S A]
    [IsScalarTower S A A] [SMulCommClass S A A] (c : S) (D : AlgDerivation R A) :
    ⇑(c • D) = c • ⇑D :=
  rfl

instance : AddCommGroup (AlgDerivation R A) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module R (AlgDerivation R A) :=
  DFunLike.coe_injective.module R ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-! ### Inner and outer derivations -/

variable (R A)

/-- The **inner derivation** of `c : A` is `a ↦ c * a - a * c`; `AlgDerivation.ad R A` is the
linear map taking `c` to it. -/
def ad : A →ₗ[R] AlgDerivation R A where
  toFun c := ⟨(LinearMap.mul R A - (LinearMap.mul R A).flip) c, fun a b ↦ by
    simp only [LinearMap.sub_apply, LinearMap.mul_apply', LinearMap.flip_apply]
    noncomm_ring⟩
  map_add' c c' := by
    ext a
    simp only [map_add]
    rfl
  map_smul' r c := by
    ext a
    simp only [map_smul]
    rfl

@[simp]
theorem ad_apply (c a : A) : ad R A c a = c * a - a * c :=
  rfl

/-- The **inner derivations** of `A`: the maps `a ↦ c * a - a * c` for `c : A`. -/
def innerDerivations : Submodule R (AlgDerivation R A) :=
  LinearMap.range (ad R A)

/-- The **outer derivations** of `A`: the derivations modulo the inner derivations. -/
abbrev OuterDerivations : Type _ :=
  AlgDerivation R A ⧸ innerDerivations R A

end AlgDerivation
