/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Combinatorics.Quiver.ConjDiagram
public import Coarse.Combinatorics.Quiver.SchreierGraph.Character
public import Coarse.RepresentationTheory.Homological.GroupCohomology.OfMulAction
public import Coarse.RingTheory.Derivation.Associative
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Derivations of group algebras

Let `G` act on itself by conjugation, `g • x = g * x * g⁻¹`, the action of `ConjAct G`. A
derivation `D` of the group algebra `k[G]` has a character `χ_D` of this action: `χ_D g x` is the
coefficient of `x` in `g⁻¹ * D g`. This file states that `D ↦ χ_D` identifies the derivations with
the locally finite characters, the inner derivations with the finite coboundaries, and the outer
derivations with the first cohomology of the conjugation representation. A conjugacy class is an
orbit of the action, and the derivations whose characters vanish outside one class are described
by the characters of the action on the class.

## Main definitions

* `MonoidAlgebra.derivationCharacter k G`: the linear map taking a derivation `D` to `χ_D`.
* `MonoidAlgebra.derivationsEquivLocallyFiniteCharacters k G`: the derivations as the locally
  finite characters of the conjugation action.
* `MonoidAlgebra.quasiInnerDerivations k G`: the derivations whose character is a coboundary.
* `MonoidAlgebra.outerDerivationsEquivH1 k G`: the outer derivations as `H¹(G, k[G])`.
* `MonoidAlgebra.classDerivations k G c`, `MonoidAlgebra.classInnerDerivations k G c`,
  `MonoidAlgebra.classQuasiInnerDerivations k G c`: the derivations of a conjugacy class `c`.
* `MonoidAlgebra.classDerivationsEquivLocallyFiniteCharacters k G u`: the derivations of the class
  of `u` as the locally finite characters of the action on the class.
* `MonoidAlgebra.classDerivationsQuotientEquivAdmissible k G u`: the derivations of the class of
  `u` modulo the quasi-inner ones as the admissible homomorphisms at `u`.
* `MonoidAlgebra.outerDerivationsEquivDirectSum k G`: for a finitely generated group, the outer
  derivations as the direct sum over the conjugacy classes.

## Main statements

* `MonoidAlgebra.map_innerDerivations`: the inner derivations correspond to the finite
  coboundaries.
* `MonoidAlgebra.finrank_classQuasiInnerDerivations_quotient`: for an infinite class whose
  conjugacy diagram has `n` ends, the quasi-inner derivations of the class modulo the inner ones
  have dimension `n - 1`.

## Implementation notes

The sources conjugate on the right and write a character on the morphisms of the conjugation
groupoid. Here conjugation is the left action of `ConjAct G`, as in Mathlib, and a character is a
function `ConjAct G → G → k`. The types `k` and `G` are in one universe, as `Rep.ofMulAction`
asks.

## References

* [A. A. Arutyunov, A. S. Mishchenko, *A smooth version of Johnson's problem on derivations of
  group algebras*][arutyunov2019], Theorem 3
* [A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026], §2

## Tags

group algebra, derivation, outer derivation, conjugacy class, character, group cohomology
-/

@[expose] public section

universe u

namespace MonoidAlgebra

open MulAction groupCohomology Quiver SchreierGraph

variable (k G : Type u) [CommRing k] [Group G]

/-! ### Derivations and characters -/

/-- The **character** of a derivation `D` of `k[G]`: `χ_D g x` is the coefficient of `x` in
`g⁻¹ * D g`, a function on the morphisms of the conjugation action. -/
noncomputable def derivationCharacter : AlgDerivation k k[G] →ₗ[k] ConjAct G → G → k where
  toFun D g x :=
    (single (ConjAct.ofConjAct g)⁻¹ (1 : k) * D (single (ConjAct.ofConjAct g) 1)).coeff x
  map_add' D E := by
    ext g x
    simp [mul_add]
  map_smul' c D := by
    ext g x
    simp

variable {k G} in
/-- The character of `D` at `g` and `x` is the coefficient of `g * x` in `D g`. -/
theorem derivationCharacter_apply (D : AlgDerivation k k[G]) (g : ConjAct G) (x : G) :
    derivationCharacter k G D g x =
      (D (single (ConjAct.ofConjAct g) 1)).coeff (ConjAct.ofConjAct g * x) := by
  simp [derivationCharacter]

variable {k G} in
/-- A derivation on `single g r` is `r` times its value on `single g 1`. -/
private theorem derivation_single (D : AlgDerivation k k[G]) (g : G) (r : k) :
    D (single g r) = r • D (single g 1) := by
  rw [← map_smul, smul_single', mul_one]

/-- A derivation of `k[G]` is determined by its character. -/
theorem derivationCharacter_injective : Function.Injective (derivationCharacter k G) := by
  intro D E h
  have hs (g : G) : D (single g 1) = E (single g 1) := by
    ext y
    simpa [derivationCharacter_apply] using
      congrFun (congrFun h (ConjAct.toConjAct g)) (g⁻¹ * y)
  refine AlgDerivation.ext fun a ↦ ?_
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single g r => rw [derivation_single D, derivation_single E, hs]

variable {k G} in
/-- The character of a derivation is a locally finite character. -/
private theorem derivationCharacter_mem (D : AlgDerivation k k[G]) :
    derivationCharacter k G D ∈ locallyFiniteCharacters k (ConjAct G) G := by
  refine ⟨fun g₁ g₂ x ↦ ?_, fun g ↦ ?_⟩
  · have e : single (ConjAct.ofConjAct g₂ * ConjAct.ofConjAct g₁) (1 : k) =
        single (ConjAct.ofConjAct g₂) 1 * single (ConjAct.ofConjAct g₁) 1 := by simp
    simp only [derivationCharacter_apply, ConjAct.ofConjAct_mul, e, D.leibniz, coeff_add,
      Finsupp.add_apply, coeff_mul_single_apply, coeff_single_mul_apply, ConjAct.smul_def]
    simp [mul_assoc, add_comm]
  · refine ((D (single (ConjAct.ofConjAct g) 1)).coeff.support.finite_toSet.preimage
      (mul_right_injective (ConjAct.ofConjAct g)).injOn).subset fun x hx ↦ ?_
    simpa [derivationCharacter_apply] using hx

variable {k G} in
/-- The element `g * ∑ x, χ g x • x` of `k[G]`, for a locally finite character `χ`. -/
private noncomputable def charElem {χ : ConjAct G → G → k}
    (hχ : χ ∈ locallyFiniteCharacters k (ConjAct G) G) (g : G) : k[G] :=
  ofCoeff (Finsupp.ofSupportFinite (fun y ↦ χ (ConjAct.toConjAct g) (g⁻¹ * y))
    ((hχ.2 _).preimage (mul_right_injective g⁻¹).injOn))

variable {k G} in
/-- The coefficient of `y` in `charElem hχ g` is `χ g (g⁻¹ * y)`. -/
private theorem coeff_charElem {χ : ConjAct G → G → k}
    (hχ : χ ∈ locallyFiniteCharacters k (ConjAct G) G) (g y : G) :
    (charElem hχ g).coeff y = χ (ConjAct.toConjAct g) (g⁻¹ * y) :=
  rfl

variable {k G} in
/-- The character identity, read on the elements `charElem`. -/
private theorem charElem_mul {χ : ConjAct G → G → k}
    (hχ : χ ∈ locallyFiniteCharacters k (ConjAct G) G) (g h : G) :
    charElem hχ (g * h) = charElem hχ g * single h 1 + single g 1 * charElem hχ h := by
  ext y
  have e := hχ.1 (ConjAct.toConjAct h) (ConjAct.toConjAct g) ((g * h)⁻¹ * y)
  rw [← map_mul] at e
  simp only [coeff_add, Finsupp.add_apply, coeff_mul_single_apply, coeff_single_mul_apply,
    coeff_charElem, e, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
  simp [mul_assoc, add_comm]

variable {k G} in
/-- The derivation with a given locally finite character: it maps `single g r` to
`r • charElem hχ g`. -/
private noncomputable def ofCharacter {χ : ConjAct G → G → k}
    (hχ : χ ∈ locallyFiniteCharacters k (ConjAct G) G) : AlgDerivation k k[G] where
  toLinearMap := Finsupp.linearCombination k (charElem hχ) ∘ₗ (coeffLinearEquiv k).toLinearMap
  leibniz' a b := by
    have hL (g : G) (r : k) : (Finsupp.linearCombination k (charElem hχ) ∘ₗ
        (coeffLinearEquiv k).toLinearMap) (single g r) = r • charElem hχ g := by
      simp [coeff_single]
    induction a using induction_linear with
    | zero => simp
    | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']; abel
    | single g r =>
      induction b using induction_linear with
      | zero => simp
      | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']; abel
      | single h t =>
        have hs (x : G) (c : k) : single x c = c • single x (1 : k) := by simp
        rw [single_mul_single, hL, hL, hL, charElem_mul, hs h t, hs g r]
        simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
        module

variable {k G} in
/-- The value of `ofCharacter hχ` on `single g r`. -/
private theorem ofCharacter_single {χ : ConjAct G → G → k}
    (hχ : χ ∈ locallyFiniteCharacters k (ConjAct G) G) (g : G) (r : k) :
    ofCharacter hχ (single g r) = r • charElem hχ g := by
  change (Finsupp.linearCombination k (charElem hχ) ∘ₗ (coeffLinearEquiv k).toLinearMap)
    (single g r) = _
  simp [coeff_single]

variable {k G} in
/-- The character of `ofCharacter hχ` is `χ`. -/
private theorem derivationCharacter_ofCharacter {χ : ConjAct G → G → k}
    (hχ : χ ∈ locallyFiniteCharacters k (ConjAct G) G) :
    derivationCharacter k G (ofCharacter hχ) = χ := by
  ext g x
  simp [derivationCharacter_apply, ofCharacter_single, coeff_charElem]

/-- The characters of the derivations of `k[G]` are the locally finite characters of the
conjugation action. -/
theorem range_derivationCharacter :
    LinearMap.range (derivationCharacter k G) = locallyFiniteCharacters k (ConjAct G) G := by
  refine le_antisymm ?_ fun χ hχ ↦ ⟨ofCharacter hχ, derivationCharacter_ofCharacter hχ⟩
  rintro _ ⟨D, rfl⟩
  exact derivationCharacter_mem D

/-- The derivations of `k[G]` are the locally finite characters of the conjugation action:
`D` corresponds to `χ_D`, where `χ_D g x` is the coefficient of `x` in `g⁻¹ * D g`.

[A. A. Arutyunov, A. S. Mishchenko, *A smooth version of Johnson's problem on derivations of
group algebras*][arutyunov2019], Theorem 3. -/
noncomputable def derivationsEquivLocallyFiniteCharacters :
    AlgDerivation k k[G] ≃ₗ[k] locallyFiniteCharacters k (ConjAct G) G :=
  (LinearEquiv.ofInjective _ (derivationCharacter_injective k G)).trans
    (LinearEquiv.ofEq _ _ (range_derivationCharacter k G))

/-- The character of the inner derivation of `c` is the coboundary of the coefficients of `c`. -/
theorem derivationCharacter_ad (c : k[G]) :
    derivationCharacter k G (AlgDerivation.ad k k[G] c) =
      coboundary k (ConjAct G) G (c.coeff : G → k) := by
  ext g x
  simp [derivationCharacter_apply, ConjAct.smul_def, mul_assoc]

/-- The inner derivations correspond to the finite coboundaries: the inner derivation of
`∑ x, f x • x` has the character `MulAction.coboundary k (ConjAct G) G f`. -/
theorem map_innerDerivations :
    (AlgDerivation.innerDerivations k k[G]).map
        (derivationsEquivLocallyFiniteCharacters k G).toLinearMap =
      (finiteCoboundaries k (ConjAct G) G).comap
        (locallyFiniteCharacters k (ConjAct G) G).subtype := by
  ext χ
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
    finiteCoboundaries, LinearMap.mem_range, AlgDerivation.innerDerivations]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c.coeff, (derivationCharacter_ad k G c).symm⟩
  · rintro ⟨f, hf⟩
    refine ⟨_, ⟨ofCoeff f, rfl⟩, Subtype.ext ?_⟩
    change derivationCharacter k G _ = _
    rw [derivationCharacter_ad, ← hf]
    rfl

/-- The **quasi-inner derivations** of `k[G]`: the derivations whose character is a coboundary,
that is, has a potential.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
Definition 2.6. -/
noncomputable def quasiInnerDerivations : Submodule k (AlgDerivation k k[G]) :=
  (LinearMap.range (coboundary k (ConjAct G) G)).comap (derivationCharacter k G)

/-- An inner derivation is quasi-inner. -/
theorem innerDerivations_le_quasiInnerDerivations :
    AlgDerivation.innerDerivations k k[G] ≤ quasiInnerDerivations k G := by
  rintro _ ⟨c, rfl⟩
  exact ⟨c.coeff, (derivationCharacter_ad k G c).symm⟩

/-- The outer derivations of `k[G]` are the first cohomology of `G` in `k[G]` with the
conjugation action: `D` corresponds to the class of the cocycle `g ↦ D g * g⁻¹`.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
Remark 2.15. -/
noncomputable def outerDerivationsEquivH1 :
    AlgDerivation.OuterDerivations k k[G] ≃ₗ[k] H1 (Rep.ofMulAction k (ConjAct G) G) :=
  (Submodule.Quotient.equiv _ _
      ((derivationsEquivLocallyFiniteCharacters k G).trans
        (locallyFiniteCharactersEquivCocycles k (ConjAct G) G))
      (by
        rw [LinearEquiv.coe_trans, Submodule.map_comp, map_innerDerivations,
          map_finiteCoboundaries_locallyFiniteCharactersEquivCocycles])).trans
    (quotientEquivH1 _)

/-! ### Conjugacy classes -/

/-- The functions on the morphisms of the conjugation action that vanish at the points outside
the conjugacy class `c`. -/
def supportedOnClass (c : ConjClasses G) : Submodule k (ConjAct G → G → k) where
  carrier := {χ | ∀ (g : ConjAct G) (x : G), x ∉ c.carrier → χ g x = 0}
  add_mem' hχ hψ g x hx := by simp [hχ g x hx, hψ g x hx]
  zero_mem' g x _ := rfl
  smul_mem' r χ hχ g x hx := by simp [hχ g x hx]

/-- The **derivations of a conjugacy class** `c`: the derivations of `k[G]` whose character
vanishes at the points outside `c`, that is, with `g⁻¹ * D g` in the span of `c` for every `g`.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026], §2. -/
noncomputable def classDerivations (c : ConjClasses G) : Submodule k (AlgDerivation k k[G]) :=
  (supportedOnClass k G c).comap (derivationCharacter k G)

/-- The **inner derivations of a conjugacy class** `c`: the inner derivations of the elements of
the span of `c`. -/
noncomputable def classInnerDerivations (c : ConjClasses G) :
    Submodule k (AlgDerivation k k[G]) :=
  (Submodule.span k ((fun x ↦ single x (1 : k)) '' c.carrier)).map (AlgDerivation.ad k k[G])

/-- The **quasi-inner derivations of a conjugacy class** `c`: the derivations of `c` that are
quasi-inner. -/
noncomputable def classQuasiInnerDerivations (c : ConjClasses G) :
    Submodule k (AlgDerivation k k[G]) :=
  classDerivations k G c ⊓ quasiInnerDerivations k G

variable {G} in
/-- A conjugacy class is invariant under conjugation. -/
private theorem smul_mem_carrier_iff {c : ConjClasses G} (g : ConjAct G) {x : G} :
    g • x ∈ c.carrier ↔ x ∈ c.carrier := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mem_carrier_iff_mk_eq, ConjAct.smul_def,
    (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨_, rfl⟩)).symm]

variable {k G} in
/-- An element of `k[G]` lies in the span of a class if and only if its coefficients vanish
outside the class. -/
private theorem mem_span_carrier_iff {c : ConjClasses G} {a : k[G]} :
    a ∈ Submodule.span k ((fun x ↦ single x (1 : k)) '' c.carrier) ↔
      ∀ x ∉ c.carrier, a.coeff x = 0 := by
  constructor
  · intro ha
    induction ha using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨y, hy, rfl⟩ := hy
      intro x hx
      simp [coeff_single, show y ≠ x from fun h ↦ hx (h ▸ hy)]
    | zero => simp
    | add _ _ _ _ ha hb => intro x hx; simp [ha x hx, hb x hx]
    | smul r _ _ ha => intro x hx; simp [ha x hx]
  · intro h
    rw [← sum_coeff_single a, Finsupp.sum]
    refine Submodule.sum_mem _ fun y hy ↦ ?_
    rw [show single y (a.coeff y) = a.coeff y • single y (1 : k) by simp]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, ?_, rfl⟩)
    by_contra hn
    exact Finsupp.mem_support_iff.mp hy (h y hn)

variable {k G} in
/-- The inner derivation of an element of the span of a class is a derivation of the class. -/
private theorem ad_mem_classDerivations {c : ConjClasses G} {a : k[G]}
    (ha : a ∈ Submodule.span k ((fun x ↦ single x (1 : k)) '' c.carrier)) :
    AlgDerivation.ad k k[G] a ∈ classDerivations k G c := by
  intro g x hx
  rw [derivationCharacter_ad, coboundary_apply, mem_span_carrier_iff.mp ha x hx,
    mem_span_carrier_iff.mp ha _ ((smul_mem_carrier_iff g).not.mpr hx), sub_zero]

/-- The inner derivations of a class are quasi-inner derivations of the class. -/
theorem classInnerDerivations_le_classQuasiInnerDerivations (c : ConjClasses G) :
    classInnerDerivations k G c ≤ classQuasiInnerDerivations k G c := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨ad_mem_classDerivations ha, innerDerivations_le_quasiInnerDerivations k G ⟨a, rfl⟩⟩

/-- The **character of a derivation of the class** of `u`, restricted to the points of the
class: a function on the morphisms of the conjugation action on the orbit of `u`. -/
noncomputable def classCharacter (u : G) :
    classDerivations k G (ConjClasses.mk u) →ₗ[k] ConjAct G → orbit (ConjAct G) u → k :=
  (LinearMap.pi fun g ↦ (LinearMap.funLeft k k Subtype.val) ∘ₗ LinearMap.proj g) ∘ₗ
    derivationCharacter k G ∘ₗ (classDerivations k G (ConjClasses.mk u)).subtype

variable {k G} in
/-- The character of a derivation of a class, on the class, is its character. -/
private theorem classCharacter_apply {u : G} (D : classDerivations k G (ConjClasses.mk u))
    (g : ConjAct G) (x : orbit (ConjAct G) u) :
    classCharacter k G u D g x = derivationCharacter k G D g x :=
  rfl

variable {G} in
/-- The class of `u` is its orbit under conjugation. -/
private theorem mem_carrier_mk_iff {u x : G} :
    x ∈ (ConjClasses.mk u).carrier ↔ x ∈ orbit (ConjAct G) u := by
  rw [ConjAct.orbit_eq_carrier_conjClasses]

open Classical in
variable {k G} in
/-- The extension by zero of a function on the class of `u`. -/
private noncomputable def extendOrbit {u : G} (f : orbit (ConjAct G) u → k) (x : G) : k :=
  if h : x ∈ orbit (ConjAct G) u then f ⟨x, h⟩ else 0

variable {k G} in
/-- The extension by zero of `f` agrees with `f` on the class. -/
private theorem extendOrbit_coe {u : G} (f : orbit (ConjAct G) u → k)
    (x : orbit (ConjAct G) u) : extendOrbit f x = f x := by
  simp [extendOrbit]

variable {k G} in
/-- The extension by zero of `f` at a point of the class. -/
private theorem extendOrbit_of_mem {u : G} (f : orbit (ConjAct G) u → k) {x : G}
    (hx : x ∈ orbit (ConjAct G) u) : extendOrbit f x = f ⟨x, hx⟩ := by
  simp [extendOrbit, hx]

variable {k G} in
/-- The extension by zero of `f` vanishes outside the class. -/
private theorem extendOrbit_of_notMem {u : G} (f : orbit (ConjAct G) u → k) {x : G}
    (hx : x ∉ orbit (ConjAct G) u) : extendOrbit f x = 0 := by
  simp [extendOrbit, hx]

variable {k G} in
/-- The extension by zero commutes with the coboundary. -/
private theorem extendOrbit_coboundary {u : G} (f : orbit (ConjAct G) u → k) (g : ConjAct G)
    (x : G) :
    extendOrbit (coboundary k (ConjAct G) _ f g) x =
      coboundary k (ConjAct G) G (extendOrbit f) g x := by
  by_cases hx : x ∈ orbit (ConjAct G) u
  · rw [coboundary_apply, extendOrbit_of_mem _ hx, extendOrbit_of_mem _ hx,
      extendOrbit_of_mem _ (mem_orbit_of_mem_orbit g hx), coboundary_apply]
    rfl
  · rw [coboundary_apply, extendOrbit_of_notMem _ hx, extendOrbit_of_notMem _ hx,
      extendOrbit_of_notMem _ fun h ↦ hx (by simpa using mem_orbit_of_mem_orbit g⁻¹ h), sub_zero]

variable {k G} in
/-- The character of a derivation of the class of `u` is the extension by zero of its character
on the class. -/
private theorem derivationCharacter_eq_extendOrbit {u : G}
    (D : classDerivations k G (ConjClasses.mk u)) (g : ConjAct G) (x : G) :
    derivationCharacter k G D g x = extendOrbit (classCharacter k G u D g) x := by
  by_cases hx : x ∈ orbit (ConjAct G) u
  · rw [extendOrbit_of_mem _ hx, classCharacter_apply]
  · rw [extendOrbit_of_notMem _ hx]
    exact D.property g x (mem_carrier_mk_iff.not.mpr hx)

/-- A derivation of a class is determined by its character on the class. -/
theorem classCharacter_injective (u : G) : Function.Injective (classCharacter k G u) := by
  intro D E h
  refine Subtype.ext (derivationCharacter_injective k G (funext fun g ↦ funext fun x ↦ ?_))
  rw [derivationCharacter_eq_extendOrbit, derivationCharacter_eq_extendOrbit, h]

/-- The characters on the class of the derivations of the class of `u` are the locally finite
characters of the conjugation action on the class. -/
theorem range_classCharacter (u : G) :
    LinearMap.range (classCharacter k G u) =
      locallyFiniteCharacters k (ConjAct G) (orbit (ConjAct G) u) := by
  apply le_antisymm
  · rintro _ ⟨D, rfl⟩
    have hD := derivationCharacter_mem (D : AlgDerivation k k[G])
    refine ⟨fun g₁ g₂ x ↦ ?_, fun g ↦ ?_⟩
    · simp only [classCharacter_apply, orbit.coe_smul]
      exact hD.1 g₁ g₂ x
    · exact ((hD.2 g).preimage Subtype.val_injective.injOn).subset fun x hx ↦ hx
  · intro ψ hψ
    -- The extension by zero of `ψ` is the character of a derivation of the class.
    have hχ : (fun g ↦ extendOrbit (ψ g)) ∈ locallyFiniteCharacters k (ConjAct G) G := by
      refine ⟨fun g₁ g₂ x ↦ ?_, fun g ↦ ?_⟩
      · by_cases hx : x ∈ orbit (ConjAct G) u
        · simp only [extendOrbit_of_mem _ hx, extendOrbit_of_mem _ (mem_orbit_of_mem_orbit g₁ hx)]
          exact hψ.1 g₁ g₂ ⟨x, hx⟩
        · have hx' : g₁ • x ∉ orbit (ConjAct G) u := fun h ↦
            hx (by simpa using mem_orbit_of_mem_orbit g₁⁻¹ h)
          simp [extendOrbit_of_notMem _ hx, extendOrbit_of_notMem _ hx']
      · refine ((hψ.2 g).image Subtype.val).subset fun x hx ↦ ?_
        by_cases h : x ∈ orbit (ConjAct G) u
        · refine ⟨⟨x, h⟩, ?_, rfl⟩
          simpa [extendOrbit_of_mem _ h] using hx
        · exact absurd (extendOrbit_of_notMem _ h) hx
    have hD : ofCharacter hχ ∈ classDerivations k G (ConjClasses.mk u) := by
      intro g x hx
      rw [derivationCharacter_ofCharacter]
      exact extendOrbit_of_notMem _ (mem_carrier_mk_iff.not.mp hx)
    refine ⟨⟨_, hD⟩, funext fun g ↦ funext fun x ↦ ?_⟩
    rw [classCharacter_apply, derivationCharacter_ofCharacter]
    exact extendOrbit_coe _ _

/-- The derivations of the class of `u` are the locally finite characters of the conjugation
action on the class: a derivation corresponds to the restriction of its character. -/
noncomputable def classDerivationsEquivLocallyFiniteCharacters (u : G) :
    classDerivations k G (ConjClasses.mk u) ≃ₗ[k]
      locallyFiniteCharacters k (ConjAct G) (orbit (ConjAct G) u) :=
  (LinearEquiv.ofInjective _ (classCharacter_injective k G u)).trans
    (LinearEquiv.ofEq _ _ (range_classCharacter k G u))

/-- The inner derivations of the class of `u` correspond to the finite coboundaries of the action
on the class. -/
theorem map_classInnerDerivations (u : G) :
    ((classInnerDerivations k G (ConjClasses.mk u)).comap
        (classDerivations k G (ConjClasses.mk u)).subtype).map
        (classDerivationsEquivLocallyFiniteCharacters k G u).toLinearMap =
      (finiteCoboundaries k (ConjAct G) (orbit (ConjAct G) u)).comap
        (locallyFiniteCharacters k (ConjAct G) (orbit (ConjAct G) u)).subtype := by
  ext χ
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
    finiteCoboundaries, LinearMap.mem_range]
  constructor
  · rintro ⟨D, ⟨a, ha, hD⟩, rfl⟩
    refine ⟨a.coeff.subtypeDomain (· ∈ orbit (ConjAct G) u), funext fun g ↦ funext fun x ↦ ?_⟩
    change _ = classCharacter k G u D g x
    rw [classCharacter_apply, ← hD, derivationCharacter_ad]
    simp [orbit.coe_smul]
  · rintro ⟨f, hf⟩
    -- The element `∑ x, f x • x` of `k[G]`.
    set a : k[G] := ofCoeff (f.embDomain (Function.Embedding.subtype _))
    have hcoeff (x : orbit (ConjAct G) u) : a.coeff x = f x :=
      Finsupp.embDomain_apply_self (Function.Embedding.subtype _) f x
    have ha : a ∈ Submodule.span k ((fun x ↦ single x (1 : k)) '' (ConjClasses.mk u).carrier) :=
      mem_span_carrier_iff.mpr fun x hx ↦ Finsupp.embDomain_of_notMem_range _ _ _
        fun ⟨y, hy⟩ ↦ hx (mem_carrier_mk_iff.mpr (hy ▸ y.property))
    refine ⟨⟨_, ad_mem_classDerivations ha⟩, ⟨a, ha, rfl⟩,
      Subtype.ext (funext fun g ↦ funext fun x ↦ ?_)⟩
    change classCharacter k G u _ g x = _
    rw [classCharacter_apply, derivationCharacter_ad, ← hf, coboundary_apply, ← orbit.coe_smul,
      hcoeff, hcoeff]
    rfl

/-- The quasi-inner derivations of the class of `u` correspond to the locally finite coboundaries
of the action on the class. -/
theorem map_classQuasiInnerDerivations (u : G) :
    ((classQuasiInnerDerivations k G (ConjClasses.mk u)).comap
        (classDerivations k G (ConjClasses.mk u)).subtype).map
        (classDerivationsEquivLocallyFiniteCharacters k G u).toLinearMap =
      (locallyFiniteCoboundaries k (ConjAct G) (orbit (ConjAct G) u)).comap
        (locallyFiniteCharacters k (ConjAct G) (orbit (ConjAct G) u)).subtype := by
  set e := classDerivationsEquivLocallyFiniteCharacters k G u
  ext χ
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨D, ⟨-, F, hF⟩, rfl⟩
    refine ⟨(e D).property, F ∘ Subtype.val, funext fun g ↦ funext fun x ↦ ?_⟩
    change _ = classCharacter k G u D g x
    rw [classCharacter_apply, ← hF]
    simp [orbit.coe_smul]
  · rintro ⟨-, f, hf⟩
    have hχ : classCharacter k G u (e.symm χ) = coboundary k (ConjAct G) _ f := by
      rw [hf]
      exact congrArg Subtype.val (e.apply_symm_apply χ)
    refine ⟨e.symm χ, ⟨(e.symm χ).property, extendOrbit f, ?_⟩, by simp⟩
    funext g x
    rw [derivationCharacter_eq_extendOrbit, hχ, extendOrbit_coboundary]

/-- The derivations of the class of `u` modulo its inner derivations are the first cohomology of
`G` in the permutation module of the class.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
Remark 2.15. -/
noncomputable def classDerivationsQuotientEquivH1 (u : G) :
    (classDerivations k G (ConjClasses.mk u) ⧸
      (classInnerDerivations k G (ConjClasses.mk u)).comap
        (classDerivations k G (ConjClasses.mk u)).subtype) ≃ₗ[k]
      H1 (Rep.ofMulAction k (ConjAct G) (orbit (ConjAct G) u)) :=
  (Submodule.Quotient.equiv _ _
      ((classDerivationsEquivLocallyFiniteCharacters k G u).trans
        (locallyFiniteCharactersEquivCocycles k (ConjAct G) (orbit (ConjAct G) u)))
      (by
        rw [LinearEquiv.coe_trans, Submodule.map_comp, map_classInnerDerivations,
          map_finiteCoboundaries_locallyFiniteCharactersEquivCocycles])).trans
    (quotientEquivH1 _)

/-- The derivations of the class of `u` modulo its quasi-inner derivations are the admissible
homomorphisms at `u` of the conjugation action on the class: a derivation `D` corresponds to
`h ↦ χ_D h u` on the stabiliser of `u`, which is its centraliser.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
Proposition 2.10. -/
noncomputable def classDerivationsQuotientEquivAdmissible (u : G) :
    (classDerivations k G (ConjClasses.mk u) ⧸
      (classQuasiInnerDerivations k G (ConjClasses.mk u)).comap
        (classDerivations k G (ConjClasses.mk u)).subtype) ≃ₗ[k]
      admissible k (ConjAct G) (orbit (ConjAct G) u) ⟨u, mem_orbit_self u⟩ :=
  (Submodule.Quotient.equiv _ _ (classDerivationsEquivLocallyFiniteCharacters k G u)
      (map_classQuasiInnerDerivations k G u)).trans
    (quotientEquivAdmissible k (ConjAct G) (orbit (ConjAct G) u) ⟨u, mem_orbit_self u⟩)

/-- For a finite family `ι` that generates `G` and an element `u` with an infinite conjugacy class
whose conjugacy diagram has `n` ends, the quasi-inner derivations of the class modulo the inner
derivations of the class form a space of dimension `n - 1`.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026],
Theorem 2.7. -/
theorem finrank_classQuasiInnerDerivations_quotient {k G : Type u} [Field k] [Group G]
    {S : Type*} [Finite S] {ι : S → G} (hι : Subgroup.closure (Set.range ι) = ⊤) (u : G)
    [Infinite (orbit (ConjAct G) u)] {n : ℕ}
    (hn : (toSimpleGraph (V := orbit (ConjAct G) u) (ConjAct.toConjAct ∘ ι) :
      SimpleGraph (ConjDiagram ι u)).numEnds = n) :
    Module.finrank k
      (classQuasiInnerDerivations k G (ConjClasses.mk u) ⧸
        (classInnerDerivations k G (ConjClasses.mk u)).comap
          (classQuasiInnerDerivations k G (ConjClasses.mk u)).subtype) =
      n - 1 := by
  set X := orbit (ConjAct G) u
  set Dc := classDerivations k G (ConjClasses.mk u)
  set Q := classQuasiInnerDerivations k G (ConjClasses.mk u)
  set I := classInnerDerivations k G (ConjClasses.mk u)
  set L := locallyFiniteCharacters k (ConjAct G) X
  set C := locallyFiniteCoboundaries k (ConjAct G) X
  set e := classDerivationsEquivLocallyFiniteCharacters k G u
  have hQ : Q ≤ Dc := inf_le_left
  have hQe := map_classQuasiInnerDerivations k G u
  have hIe := map_classInnerDerivations k G u
  -- The class character identifies `Q` with `C`.
  have hmem (D : Q) : (e (Submodule.inclusion hQ D) : ConjAct G → X → k) ∈ C := by
    have h := Submodule.mem_map_of_mem (f := e.toLinearMap)
      (show Submodule.inclusion hQ D ∈ Q.comap Dc.subtype from D.property)
    rw [hQe] at h
    exact h
  let φ : Q →ₗ[k] C :=
    LinearMap.codRestrict C (L.subtype ∘ₗ e.toLinearMap ∘ₗ Submodule.inclusion hQ) hmem
  have hφ : Function.Bijective φ := by
    refine ⟨fun D D' h ↦ ?_, fun χ ↦ ?_⟩
    · have h₁ := congrArg Subtype.val h
      have h' : e (Submodule.inclusion hQ D) = e (Submodule.inclusion hQ D') := Subtype.ext h₁
      exact Submodule.inclusion_injective hQ (e.injective h')
    · have h : (⟨χ, χ.property.1⟩ : L) ∈ C.comap L.subtype := χ.property
      rw [← hQe] at h
      obtain ⟨D, hD, hDe⟩ := h
      have h₁ := congrArg Subtype.val hDe
      exact ⟨⟨D, hD⟩, Subtype.ext h₁⟩
  set E := LinearEquiv.ofBijective φ hφ
  have hE : (I.comap Q.subtype).map E.toLinearMap =
      (finiteCoboundaries k (ConjAct G) X).comap C.subtype := by
    ext χ
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · rintro ⟨D, hD, rfl⟩
      have h := Submodule.mem_map_of_mem (f := e.toLinearMap)
        (show Submodule.inclusion hQ D ∈ I.comap Dc.subtype from hD)
      rw [hIe] at h
      exact h
    · intro hχ
      have h : (⟨χ, χ.property.1⟩ : L) ∈ (finiteCoboundaries k (ConjAct G) X).comap L.subtype :=
        hχ
      rw [← hIe] at h
      obtain ⟨D, hD, hDe⟩ := h
      have h₁ := congrArg Subtype.val hDe
      exact ⟨⟨D, classInnerDerivations_le_classQuasiInnerDerivations k G _ hD⟩, hD,
        Subtype.ext h₁⟩
  have hι' : Subgroup.closure (Set.range (ConjAct.toConjAct ∘ ι)) = ⊤ := by
    have h := MonoidHom.map_closure (ConjAct.toConjAct : G ≃* ConjAct G).toMonoidHom
      (Set.range ι)
    rw [hι, Subgroup.map_top_of_surjective _ ConjAct.toConjAct.surjective] at h
    rw [Set.range_comp]
    exact h.symm
  rw [(Submodule.Quotient.equiv _ _ E hE).finrank_eq]
  exact finrank_locallyFiniteCoboundaries_quotient k hι' hn

/-- The map from the direct sum, over the conjugacy classes, of the derivations of a class modulo
its inner derivations to the outer derivations, induced by the inclusions. -/
noncomputable def directSumToOuterDerivations [DecidableEq (ConjClasses G)] :
    (DirectSum (ConjClasses G) fun c ↦
      classDerivations k G c ⧸
        (classInnerDerivations k G c).comap (classDerivations k G c).subtype) →ₗ[k]
      AlgDerivation.OuterDerivations k k[G] :=
  DirectSum.toModule k (ConjClasses G) _ fun c ↦
    Submodule.mapQ _ _ (classDerivations k G c).subtype fun _ hD ↦ LinearMap.map_le_range hD

open Classical in
/-- The part of a function on the morphisms of the conjugation action at the points of the class
`c`: its product with the indicator function of `c`. -/
private noncomputable def classPart (c : ConjClasses G) :
    (ConjAct G → G → k) →ₗ[k] ConjAct G → G → k where
  toFun χ g x := if x ∈ c.carrier then χ g x else 0
  map_add' χ ψ := by
    ext g x
    by_cases h : x ∈ c.carrier <;> simp [h]
  map_smul' r χ := by
    ext g x
    by_cases h : x ∈ c.carrier <;> simp [h]

variable {k G} in
/-- The part of `χ` at the points of `c` agrees with `χ` on `c`. -/
private theorem classPart_of_mem {c : ConjClasses G} {x : G} (hx : x ∈ c.carrier)
    (χ : ConjAct G → G → k) (g : ConjAct G) : classPart k G c χ g x = χ g x := by
  simp [classPart, hx]

variable {k G} in
/-- The part of `χ` at the points of `c` vanishes outside `c`. -/
private theorem classPart_of_notMem {c : ConjClasses G} {x : G} (hx : x ∉ c.carrier)
    (χ : ConjAct G → G → k) (g : ConjAct G) : classPart k G c χ g x = 0 := by
  simp [classPart, hx]

variable {k G} in
/-- The part of a locally finite character at the points of a class is a locally finite
character. -/
private theorem classPart_mem {c : ConjClasses G} {χ : ConjAct G → G → k}
    (hχ : χ ∈ locallyFiniteCharacters k (ConjAct G) G) :
    classPart k G c χ ∈ locallyFiniteCharacters k (ConjAct G) G := by
  refine ⟨fun g₁ g₂ x ↦ ?_, fun g ↦ (hχ.2 g).subset fun x hx h0 ↦ hx ?_⟩
  · by_cases hx : x ∈ c.carrier
    · rw [classPart_of_mem hx, classPart_of_mem hx,
        classPart_of_mem ((smul_mem_carrier_iff g₁).mpr hx)]
      exact hχ.1 g₁ g₂ x
    · rw [classPart_of_notMem hx, classPart_of_notMem hx,
        classPart_of_notMem ((smul_mem_carrier_iff g₁).not.mpr hx), add_zero]
  · by_cases hx' : x ∈ c.carrier
    · rw [classPart_of_mem hx', h0]
    · rw [classPart_of_notMem hx']

/-- The projection of the derivations onto the derivations of the class `c`: it keeps the part
of the character at the points of `c`. -/
private noncomputable def classProj (c : ConjClasses G) :
    AlgDerivation k k[G] →ₗ[k] AlgDerivation k k[G] :=
  (derivationsEquivLocallyFiniteCharacters k G).symm.toLinearMap ∘ₗ
    (classPart k G c).restrict (fun _ hχ ↦ classPart_mem hχ) ∘ₗ
      (derivationsEquivLocallyFiniteCharacters k G).toLinearMap

variable {k G} in
/-- The character of the projection of `D` onto `c` is the part of `χ_D` at the points of `c`. -/
private theorem derivationCharacter_classProj (c : ConjClasses G) (D : AlgDerivation k k[G]) :
    derivationCharacter k G (classProj k G c D) = classPart k G c (derivationCharacter k G D) :=
  congrArg Subtype.val ((derivationsEquivLocallyFiniteCharacters k G).apply_symm_apply _)

variable {k G} in
/-- The projection onto `c` is a derivation of `c`. -/
private theorem classProj_mem (c : ConjClasses G) (D : AlgDerivation k k[G]) :
    classProj k G c D ∈ classDerivations k G c := by
  intro g x hx
  rw [derivationCharacter_classProj, classPart_of_notMem hx]

variable {k G} in
/-- The projection onto `c` fixes the derivations of `c`. -/
private theorem classProj_of_mem {c : ConjClasses G} {D : AlgDerivation k k[G]}
    (hD : D ∈ classDerivations k G c) : classProj k G c D = D := by
  refine derivationCharacter_injective k G (funext fun g ↦ funext fun x ↦ ?_)
  rw [derivationCharacter_classProj]
  by_cases hx : x ∈ c.carrier
  · rw [classPart_of_mem hx]
  · rw [classPart_of_notMem hx, hD g x hx]

variable {k G} in
/-- The projection onto `c` kills the derivations of another class. -/
private theorem classProj_of_mem_of_ne {c c' : ConjClasses G} {D : AlgDerivation k k[G]}
    (hD : D ∈ classDerivations k G c') (h : c' ≠ c) : classProj k G c D = 0 := by
  refine derivationCharacter_injective k G (funext fun g ↦ funext fun x ↦ ?_)
  rw [derivationCharacter_classProj, map_zero]
  by_cases hx : x ∈ c.carrier
  · rw [classPart_of_mem hx]
    refine hD g x fun hx' ↦ h ?_
    rw [ConjClasses.mem_carrier_iff_mk_eq] at hx hx'
    rw [← hx, ← hx']
  · rw [classPart_of_notMem hx]
    rfl

variable {k G} in
/-- The map from the direct sum takes the class of `D` in a summand to the class of `D`. -/
private theorem directSumToOuterDerivations_lof [DecidableEq (ConjClasses G)] (c : ConjClasses G)
    (D : classDerivations k G c) :
    directSumToOuterDerivations k G (DirectSum.lof k _ _ c (Submodule.Quotient.mk D)) =
      Submodule.Quotient.mk (D : AlgDerivation k k[G]) := by
  rw [directSumToOuterDerivations, DirectSum.toModule_lof]
  rfl

variable {k G} in
/-- The projection of an inner derivation onto a class is an inner derivation of the class. -/
private theorem classProj_ad (c : ConjClasses G) (a : k[G]) :
    classProj k G c (AlgDerivation.ad k k[G] a) ∈ classInnerDerivations k G c := by
  classical
  -- The part of `a` on the class `c`.
  set a' : k[G] := ofCoeff (a.coeff.filter (· ∈ c.carrier))
  have ha' : a' ∈ Submodule.span k ((fun x ↦ single x (1 : k)) '' c.carrier) :=
    mem_span_carrier_iff.mpr fun x hx ↦ Finsupp.filter_apply_neg _ _ hx
  refine ⟨a', ha', derivationCharacter_injective k G (funext fun g ↦ funext fun x ↦ ?_)⟩
  rw [derivationCharacter_classProj, derivationCharacter_ad, derivationCharacter_ad]
  by_cases hx : x ∈ c.carrier
  · have hgx := (smul_mem_carrier_iff (c := c) g).mpr hx
    rw [classPart_of_mem hx, coboundary_apply, coboundary_apply,
      Finsupp.filter_apply_pos _ _ hx, Finsupp.filter_apply_pos _ _ hgx]
  · have hgx := (smul_mem_carrier_iff (c := c) g).not.mpr hx
    rw [classPart_of_notMem hx, coboundary_apply, Finsupp.filter_apply_neg _ _ hx,
      Finsupp.filter_apply_neg _ _ hgx, sub_zero]

variable {k G} in
/-- A character vanishes on a class as soon as it vanishes there on a generating set. -/
private theorem character_eq_zero {χ : ConjAct G → G → k}
    (hχ : χ ∈ characters k (ConjAct G) G) {S : Set G} (hS : Subgroup.closure S = ⊤)
    {c : ConjClasses G} (h : ∀ s ∈ S, ∀ x ∈ c.carrier, χ (ConjAct.toConjAct s) x = 0)
    (g : ConjAct G) {x : G} (hx : x ∈ c.carrier) : χ g x = 0 := by
  have h1 (y : G) : χ 1 y = 0 := by simpa using hχ 1 1 y
  suffices ∀ g : G, ∀ x ∈ c.carrier, χ (ConjAct.toConjAct g) x = 0 from
    this (ConjAct.ofConjAct g) x hx
  intro g
  have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => exact fun x _ ↦ by rw [map_one, h1]
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    intro x hx
    rw [map_mul, hχ, ih₂ x hx, ih₁ _ ((smul_mem_carrier_iff _).mpr hx), add_zero]
  | inv g _ ih =>
    intro x hx
    have e := hχ (ConjAct.toConjAct g⁻¹) (ConjAct.toConjAct g) x
    rw [← map_mul, mul_inv_cancel, map_one, h1, ih _ ((smul_mem_carrier_iff _).mpr hx),
      add_zero] at e
    exact e.symm

/-- For a finitely generated group, the outer derivations are the direct sum of the derivations
of the conjugacy classes modulo their inner derivations. -/
theorem directSumToOuterDerivations_bijective [DecidableEq (ConjClasses G)] [Group.FG G] :
    Function.Bijective (directSumToOuterDerivations k G) := by
  -- `P c` projects onto the derivations of `c`, and `Ψ c` is the map it induces on quotients.
  let P (c : ConjClasses G) : AlgDerivation k k[G] →ₗ[k] classDerivations k G c :=
    (classProj k G c).codRestrict _ (classProj_mem c)
  let Ψ (c : ConjClasses G) := Submodule.mapQ (AlgDerivation.innerDerivations k k[G])
    ((classInnerDerivations k G c).comap (classDerivations k G c).subtype) (P c)
    (by rintro _ ⟨a, rfl⟩; exact classProj_ad c a)
  have key (c : ConjClasses G) x : Ψ c (directSumToOuterDerivations k G x) = x c := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of c' q =>
      obtain ⟨D, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [← DirectSum.lof_eq_of k, directSumToOuterDerivations_lof, Submodule.mapQ_apply,
        DirectSum.lof_eq_of]
      by_cases h : c' = c
      · subst h
        rw [DirectSum.of_eq_same]
        congr 1
        exact Subtype.ext (classProj_of_mem D.property)
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), Submodule.Quotient.mk_eq_zero]
        have h0 : P c D = 0 := Subtype.ext (classProj_of_mem_of_ne D.property h)
        rw [h0]
        exact zero_mem _
    | add x y hx hy => rw [map_add, map_add, hx, hy, DirectSum.add_apply]
  refine ⟨fun x y hxy ↦ DFinsupp.ext fun c ↦ by rw [← key c x, ← key c y, hxy], fun q ↦ ?_⟩
  obtain ⟨D, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.mp ‹Group.FG G›
  set χ := derivationCharacter k G D
  -- The classes met by the supports of `χ` at the generators.
  have hT : (ConjClasses.mk '' ⋃ s ∈ S, Function.support (χ (ConjAct.toConjAct s))).Finite :=
    (hSf.biUnion fun s _ ↦ (derivationCharacter_mem D).2 _).image _
  have hD : D = ∑ c ∈ hT.toFinset, classProj k G c D := by
    refine derivationCharacter_injective k G (funext fun g ↦ funext fun x ↦ ?_)
    rw [map_sum, Finset.sum_apply, Finset.sum_apply]
    simp only [derivationCharacter_classProj]
    have hx : x ∈ (ConjClasses.mk x).carrier := ConjClasses.mem_carrier_mk
    rw [Finset.sum_eq_single (ConjClasses.mk x), classPart_of_mem hx]
    · intro c _ hc
      refine classPart_of_notMem (fun h ↦ hc ?_) _ _
      exact (ConjClasses.mem_carrier_iff_mk_eq.mp h).symm
    · intro hT'
      rw [classPart_of_mem hx]
      refine character_eq_zero (derivationCharacter_mem D).1 hS (fun s hs y hy ↦ ?_) g hx
      by_contra hne
      refine hT' (hT.mem_toFinset.mpr ⟨y, Set.mem_biUnion hs hne, ?_⟩)
      exact ConjClasses.mem_carrier_iff_mk_eq.mp hy
  refine ⟨∑ c ∈ hT.toFinset, DirectSum.lof k _ _ c (Submodule.Quotient.mk (P c D)), ?_⟩
  rw [map_sum]
  simp only [directSumToOuterDerivations_lof]
  conv_rhs => rw [hD]
  rw [← Submodule.mkQ_apply, map_sum]
  rfl

/-- For a finitely generated group `G`, the outer derivations of `k[G]` are the direct sum, over
the conjugacy classes, of the derivations of a class modulo its inner derivations.

[A. V. Naianzin, A. A. Arutyunov, *Number of ends of conjugacy diagrams*][naianzin2026], the
decomposition before Corollary 2.16. -/
noncomputable def outerDerivationsEquivDirectSum [DecidableEq (ConjClasses G)] [Group.FG G] :
    AlgDerivation.OuterDerivations k k[G] ≃ₗ[k]
      DirectSum (ConjClasses G) fun c ↦
        classDerivations k G c ⧸
          (classInnerDerivations k G c).comap (classDerivations k G c).subtype :=
  (LinearEquiv.ofBijective _ (directSumToOuterDerivations_bijective k G)).symm

end MonoidAlgebra
