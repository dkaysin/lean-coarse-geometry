/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Algebra.MonoidAlgebra.Entry
public import Coarse.Topology.CoarseSpace.Algebra.CoarselyBoundedMod
public import Coarse.Topology.CoarseSpace.Algebra.UniformlyControlledSMul
public import Coarse.Topology.CoarseSpace.Metric.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.Algebra.Group.Subgroup.MulOpposite

/-!
# Translation algebras

The translation algebra of a coarse space `X` over a commutative ring `k` consists of the
endomorphisms of the free module `k[X]` whose support is a controlled set. For a group acting
on `X`, the invariant translation algebra consists of those that commute with the action. On a
connected coarse space, the invariant endomorphisms supported near one orbit are absorbed by
products with invariant endomorphisms.

## Main definitions

* `CoarseSpace.translationAlgebra k X`: the subalgebra of the endomorphisms of `k[X]` with
  controlled support.
* `CoarseSpace.invariantTranslationAlgebra k X H`: for a group `H` acting on `X`, the subalgebra
  of the endomorphisms with controlled support that commute with the permutation representation
  of `H` on `k[X]`.
* `CoarseSpace.orbitLocal k X H`: for a connected coarse space, the submodule of the elements of
  the invariant translation algebra whose nonzero columns are bounded modulo `H`.

## Main statements

* `CoarseSpace.mem_invariantTranslationAlgebra_iff`: an endomorphism lies in the invariant
  translation algebra if and only if its support is controlled and its entries are invariant
  under the group.
* `Metric.mem_translationAlgebra_iff`: on a pseudometric space, an endomorphism has controlled
  support if and only if it has finite propagation.
* `CoarseSpace.lie_diagonal_mem_invariantTranslationAlgebra`: the commutator with the diagonal
  endomorphism of a function that the action changes by constants preserves the invariant
  translation algebra.
* `CoarseSpace.mul_mem_orbitLocal_left`, `CoarseSpace.mul_mem_orbitLocal_right`: the product of
  an element of the invariant translation algebra and an element supported near one orbit is
  supported near one orbit.
* `CoarseSpace.centralizer_invariantTranslationAlgebra`: for a free, uniformly controlled action
  on a connected coarse space, the centralizer of the invariant translation algebra is the image
  of the group algebra under the permutation representation.
* `MonoidAlgebra.lmul_mem_invariantTranslationAlgebra`: left multiplication by an element of a
  group algebra lies in the invariant translation algebra of right multiplication by a subgroup.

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

open CoarseSpace Set MonoidAlgebra

noncomputable section

namespace CoarseSpace

variable (k X : Type*)

section Algebra

variable [CommSemiring k] [CoarseSpace X]

/-- The **translation algebra** of a coarse space `X` over `k`: the endomorphisms of the free
module `k[X]` whose support is controlled.

[J. Roe, *Lectures on Coarse Geometry*][roe2003], Definition 4.2. -/
def translationAlgebra : Subalgebra k (Module.End k k[X]) where
  carrier := {T | IsControlled T.entrySupport}
  mul_mem' hS hT := (hS.comp hT).subset (Module.End.entrySupport_mul_subset _ _)
  add_mem' hS hT := (hS.union hT).subset (Module.End.entrySupport_add_subset _ _)
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact isControlled_id.subset
      ((Module.End.entrySupport_smul_subset c 1).trans Module.End.entrySupport_one_subset)

variable {k X} in
theorem mem_translationAlgebra {T : Module.End k k[X]} :
    T ∈ translationAlgebra k X ↔ IsControlled T.entrySupport := .rfl

/-- The **invariant translation algebra** of a group `H` acting on a coarse space `X`: the
endomorphisms of `k[X]` with controlled support that commute with the permutation representation
of `H`. -/
def invariantTranslationAlgebra (H : Type*) [Group H] [MulAction H X] :
    Subalgebra k (Module.End k k[X]) :=
  translationAlgebra k X ⊓
    Subalgebra.centralizer k (Set.range (Representation.ofMulAction k H X))

variable {k X} in
/-- An endomorphism of `k[X]` lies in the invariant translation algebra of a group `H` if and
only if its support is controlled and its entries are invariant under `H`. -/
theorem mem_invariantTranslationAlgebra_iff {H : Type*} [Group H] [MulAction H X]
    {T : Module.End k k[X]} :
    T ∈ invariantTranslationAlgebra k X H ↔
      T ∈ translationAlgebra k X ∧
        ∀ (h : H) (x y : X), T.entry (h • x) (h • y) = T.entry x y := by
  rw [invariantTranslationAlgebra, Algebra.mem_inf, Subalgebra.mem_centralizer_iff]
  refine and_congr_right fun _ ↦ ⟨fun hc h ↦ ?_, ?_⟩
  · exact (Module.End.commute_ofMulAction_iff T h).mp (hc _ ⟨h, rfl⟩).symm
  · rintro hT _ ⟨h, rfl⟩
    exact ((Module.End.commute_ofMulAction_iff T h).mpr (hT h)).eq.symm

end Algebra

/-- If a function `F` on `X` satisfies `F (h • x) = F x + κ h` for all `h` and `x`, then the
commutator of the diagonal endomorphism of `F` with an element of the invariant translation
algebra lies in the invariant translation algebra. -/
theorem lie_diagonal_mem_invariantTranslationAlgebra {k X H : Type*} [CommRing k] [CoarseSpace X]
    [Group H] [MulAction H X] {F : X → k} {κ : H → k}
    (hF : ∀ (h : H) (x : X), F (h • x) = F x + κ h) {T : Module.End k k[X]}
    (hT : T ∈ invariantTranslationAlgebra k X H) :
    ⁅MonoidAlgebra.diagonal F, T⁆ ∈ invariantTranslationAlgebra k X H := by
  rw [mem_invariantTranslationAlgebra_iff] at hT ⊢
  refine ⟨(mem_translationAlgebra.mp hT.1).subset (Module.End.entrySupport_lie_diagonal_subset F T),
    fun h x y ↦ ?_⟩
  rw [Module.End.entry_lie_diagonal, Module.End.entry_lie_diagonal, hF, hF, hT.2]
  ring

section Commutant

variable {k X} {H : Type*} [CommSemiring k] [Group H] [MulAction H X]

/-- The image of a basis vector under the image of an element of the group algebra. -/
private theorem coeff_asAlgebraHom_ofMulAction_single (a : k[H]) (x : X) :
    ((Representation.ofMulAction k H X).asAlgebraHom a (single x 1)).coeff =
      Finsupp.mapDomain (· • x) a.coeff := by
  induction a using MonoidAlgebra.induction_on with
  | of h => simp [of_apply]
  | add a b ha hb => simp [ha, hb, Finsupp.mapDomain_add]
  | smul r a ha => simp [ha, Finsupp.mapDomain_smul]

/-- The column at `v` of the endomorphism that moves the orbit of `x₀` onto the orbit of `x`: for
`v = h • x₀` it is the basis vector of `h • x`, and it is zero outside the orbit of `x₀`. -/
private def orbitMapColumn (k H : Type*) [CommSemiring k] [Group H] [MulAction H X] (x₀ x v : X) :
    k[X] :=
  open Classical in
  if hv : v ∈ MulAction.orbit H x₀ then single ((MulAction.mem_orbit_iff.mp hv).choose • x) 1
  else 0

private theorem orbitMapColumn_smul [IsCancelSMul H X] (x₀ x : X) (h : H) :
    orbitMapColumn k H x₀ x (h • x₀) = single (h • x) 1 := by
  have hv : h • x₀ ∈ MulAction.orbit H x₀ := MulAction.mem_orbit _ _
  simp only [orbitMapColumn, hv, ↓reduceDIte]
  congr 2
  exact IsCancelSMul.right_cancel _ _ x₀ (MulAction.mem_orbit_iff.mp hv).choose_spec

private theorem orbitMapColumn_of_notMem (x₀ x : X) {v : X} (hv : v ∉ MulAction.orbit H x₀) :
    orbitMapColumn k H x₀ x v = 0 := by
  simp only [orbitMapColumn, hv, ↓reduceDIte]

variable [CoarseSpace X]

/-- The image of the group algebra under the permutation representation commutes with the
invariant translation algebra. -/
theorem asAlgebraHom_ofMulAction_mem_centralizer (a : k[H]) :
    (Representation.ofMulAction k H X).asAlgebraHom a ∈
      Subalgebra.centralizer k (invariantTranslationAlgebra k X H : Set (Module.End k k[X])) := by
  induction a using MonoidAlgebra.induction_on with
  | of h =>
    rw [Representation.asAlgebraHom_of, Subalgebra.mem_centralizer_iff]
    intro T hT
    exact ((Subalgebra.mem_centralizer_iff k).mp hT.2 _ ⟨h, rfl⟩).symm
  | add x y hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul r x hx =>
    rw [map_smul]
    exact Subalgebra.smul_mem _ hx r

/-- The endomorphism that moves the orbit of `x₀` onto the orbit of `x` lies in the invariant
translation algebra. -/
private theorem ofColumns_orbitMapColumn_mem [IsConnectedSpace X] [UniformlyControlledSMul H X]
    [IsCancelSMul H X] (x₀ x : X) :
    Module.End.ofColumns (orbitMapColumn k H x₀ x) ∈ invariantTranslationAlgebra k X H := by
  classical
  rw [mem_invariantTranslationAlgebra_iff]
  constructor
  · refine mem_translationAlgebra.mpr
      ((isControlled_iUnion_preimage_smul (Γ := H)
        (finite_singleton (x, x₀)).isControlled).subset ?_)
    rintro ⟨u, v⟩ huv
    rw [Module.End.mem_entrySupport, Module.End.entry_ofColumns] at huv
    by_cases hv : v ∈ MulAction.orbit H x₀
    · obtain ⟨h, rfl⟩ := MulAction.mem_orbit_iff.mp hv
      rw [orbitMapColumn_smul, coeff_single] at huv
      have hu : h • x = u := by
        by_contra hne
        exact huv (Finsupp.single_eq_of_ne' hne)
      refine mem_iUnion.mpr ⟨h⁻¹, ?_⟩
      simp [← hu]
    · rw [orbitMapColumn_of_notMem _ _ hv] at huv
      exact (huv rfl).elim
  · intro g u v
    rw [Module.End.entry_ofColumns, Module.End.entry_ofColumns]
    by_cases hv : v ∈ MulAction.orbit H x₀
    · obtain ⟨h, rfl⟩ := MulAction.mem_orbit_iff.mp hv
      rw [← mul_smul, orbitMapColumn_smul, orbitMapColumn_smul, coeff_single, coeff_single,
        mul_smul, Finsupp.single_apply, Finsupp.single_apply]
      simp only [smul_left_cancel_iff]
    · have hgv : g • v ∉ MulAction.orbit H x₀ := by
        rintro ⟨h, hh⟩
        refine hv ⟨g⁻¹ * h, ?_⟩
        change (g⁻¹ * h) • x₀ = v
        rw [mul_smul, show h • x₀ = g • v from hh, inv_smul_smul]
      simp [orbitMapColumn_of_notMem _ _ hv, orbitMapColumn_of_notMem _ _ hgv]

end Commutant

section OrbitLocal

variable [CommSemiring k] [CoarseSpace X] [IsConnectedSpace X] (H : Type*) [Group H]
  [MulAction H X]

/-- The elements of the invariant translation algebra of a group `H` acting on a connected coarse
space that are **supported near one orbit**: their nonzero columns are bounded modulo `H`. They
form a submodule, which products with elements of the invariant translation algebra preserve: see
`mul_mem_orbitLocal_left` and `mul_mem_orbitLocal_right`. -/
def orbitLocal : Submodule k (Module.End k k[X]) where
  carrier := {T | T ∈ invariantTranslationAlgebra k X H ∧
    IsCoarselyBoundedMod H T.entrySupport.cod}
  zero_mem' := ⟨zero_mem _, isCoarselyBoundedMod_empty.mono fun _ ⟨_, h⟩ ↦ (h rfl).elim⟩
  add_mem' := by
    rintro S T ⟨hS, hS'⟩ ⟨hT, hT'⟩
    refine ⟨add_mem hS hT, (hS'.union hT').mono ?_⟩
    rintro y ⟨x, hxy⟩
    exact (Module.End.entrySupport_add_subset S T hxy).imp (⟨x, ·⟩) (⟨x, ·⟩)
  smul_mem' := by
    rintro c T ⟨hT, hT'⟩
    exact ⟨Subalgebra.smul_mem _ hT c,
      hT'.mono fun y ⟨x, hxy⟩ ↦ ⟨x, Module.End.entrySupport_smul_subset c T hxy⟩⟩

variable {k X H}

theorem mem_orbitLocal {T : Module.End k k[X]} :
    T ∈ orbitLocal k X H ↔ T ∈ invariantTranslationAlgebra k X H ∧
      IsCoarselyBoundedMod H T.entrySupport.cod := .rfl

/-- The product of an element of the invariant translation algebra and an element supported near
one orbit is supported near one orbit. -/
theorem mul_mem_orbitLocal_left {T J : Module.End k k[X]}
    (hT : T ∈ invariantTranslationAlgebra k X H) (hJ : J ∈ orbitLocal k X H) :
    T * J ∈ orbitLocal k X H := by
  refine ⟨mul_mem hT hJ.1, hJ.2.mono ?_⟩
  rintro z ⟨x, hxz⟩
  obtain ⟨y, -, hyz⟩ := Module.End.entrySupport_mul_subset T J hxz
  exact ⟨y, hyz⟩

/-- The product of an element supported near one orbit and an element of the invariant
translation algebra is supported near one orbit. -/
theorem mul_mem_orbitLocal_right {T J : Module.End k k[X]}
    (hT : T ∈ invariantTranslationAlgebra k X H) (hJ : J ∈ orbitLocal k X H) :
    J * T ∈ orbitLocal k X H := by
  have hT' := mem_invariantTranslationAlgebra_iff.mp hT
  refine ⟨mul_mem hJ.1 hT,
    (hJ.2.image (mem_translationAlgebra.mp hT'.1) fun h x y hxy ↦ ?_).mono ?_⟩
  · exact fun h0 ↦ hxy ((hT'.2 h x y).trans h0)
  · rintro z ⟨x, hxz⟩
    obtain ⟨y, hxy, hyz⟩ := Module.End.entrySupport_mul_subset J T hxz
    exact ⟨y, ⟨x, hxy⟩, hyz⟩

/-- Let a group `H` act freely on a connected coarse space `X` by a uniformly controlled action.
The centralizer of the invariant translation algebra is the image of the group algebra of `H`
under the permutation representation: an endomorphism of `k[X]` commutes with every element of
the invariant translation algebra if and only if it is a finite linear combination of the
endomorphisms by which the elements of `H` act. -/
theorem centralizer_invariantTranslationAlgebra [UniformlyControlledSMul H X] [IsCancelSMul H X] :
    Subalgebra.centralizer k (invariantTranslationAlgebra k X H : Set (Module.End k k[X])) =
      (Representation.ofMulAction k H X).asAlgebraHom.range := by
  refine le_antisymm (fun C hC ↦ ?_) ?_
  swap
  · rintro _ ⟨a, rfl⟩
    exact asAlgebraHom_ofMulAction_mem_centralizer a
  rw [Subalgebra.mem_centralizer_iff] at hC
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · refine ⟨0, ?_⟩
    ext y
    exact isEmptyElim y
  -- the endomorphisms that move the orbit of `x₀` onto the other orbits
  set U : X → Module.End k k[X] :=
    fun x ↦ Module.End.ofColumns (orbitMapColumn k H x₀ x) with hU
  have hUmem (x : X) : U x ∈ invariantTranslationAlgebra k X H :=
    ofColumns_orbitMapColumn_mem x₀ x
  have hUx (x : X) : U x (single x₀ 1) = single x 1 := by
    have := orbitMapColumn_smul (k := k) x₀ x (1 : H)
    rw [one_smul, one_smul] at this
    simp [hU, this]
  -- the image of the basis vector of `x₀` is supported on its orbit
  have hsupp : ((C (single x₀ 1)).coeff.support : Set X) ⊆ Set.range (· • x₀ : H → X) := by
    intro y hy
    by_contra hy'
    have hy0 : (C (single x₀ 1)).coeff y = 0 := by
      have h1 : C (single x₀ 1) = U x₀ (C (single x₀ 1)) := by
        conv_lhs => rw [← hUx x₀]
        exact congrArg (fun S : Module.End k k[X] ↦ S (single x₀ 1)) (hC _ (hUmem x₀)).symm
      rw [h1, Module.End.coeff_apply]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      change (C (single x₀ 1)).coeff v *
        (Module.End.ofColumns (orbitMapColumn k H x₀ x₀)).entry y v = 0
      rw [Module.End.entry_ofColumns]
      by_cases hv : v ∈ MulAction.orbit H x₀
      · obtain ⟨h, rfl⟩ := MulAction.mem_orbit_iff.mp hv
        rw [orbitMapColumn_smul, coeff_single,
          Finsupp.single_eq_of_ne' fun hh : h • x₀ = y ↦ hy' ⟨h, hh⟩, mul_zero]
      · rw [orbitMapColumn_of_notMem _ _ hv, coeff_zero, Finsupp.zero_apply, mul_zero]
    exact (Finsupp.mem_support_iff.mp hy) hy0
  have hinj : Function.Injective (· • x₀ : H → X) := fun a b hab ↦
    IsCancelSMul.right_cancel a b x₀ hab
  -- the element of the group algebra read off the image of the basis vector of `x₀`
  refine ⟨ofCoeff (Finsupp.comapDomain (· • x₀) (C (single x₀ 1)).coeff hinj.injOn), ?_⟩
  set a : k[H] := ofCoeff (Finsupp.comapDomain (· • x₀) (C (single x₀ 1)).coeff hinj.injOn)
  have ha : (Representation.ofMulAction k H X).asAlgebraHom a (single x₀ 1) =
      C (single x₀ 1) := by
    apply coeff_injective
    rw [coeff_asAlgebraHom_ofMulAction_single]
    exact Finsupp.mapDomain_comapDomain _ hinj _ hsupp
  ext x : 2
  have hρ := (Subalgebra.mem_centralizer_iff k).mp
    (asAlgebraHom_ofMulAction_mem_centralizer (X := X) a) _ (hUmem x)
  calc (Representation.ofMulAction k H X).asAlgebraHom a (single x 1)
      = (Representation.ofMulAction k H X).asAlgebraHom a (U x (single x₀ 1)) := by rw [hUx]
    _ = U x ((Representation.ofMulAction k H X).asAlgebraHom a (single x₀ 1)) :=
        congrArg (fun S : Module.End k k[X] ↦ S (single x₀ 1)) hρ.symm
    _ = U x (C (single x₀ 1)) := by rw [ha]
    _ = C (U x (single x₀ 1)) :=
        congrArg (fun S : Module.End k k[X] ↦ S (single x₀ 1)) (hC _ (hUmem x))
    _ = C (single x 1) := by rw [hUx]

end OrbitLocal

end CoarseSpace

/-- On a pseudometric space, an endomorphism of `k[X]` lies in the translation algebra if and
only if it has finite propagation: its entries vanish at pairs of points at distance greater than
some `r`. -/
theorem Metric.mem_translationAlgebra_iff {k X : Type*} [CommSemiring k] [PseudoMetricSpace X]
    {T : Module.End k k[X]} :
    T ∈ translationAlgebra k X ↔ ∃ r : ℝ, ∀ x y : X, r < dist x y → T.entry x y = 0 := by
  rw [mem_translationAlgebra, Metric.isControlled_iff]
  refine exists_congr fun r ↦ ⟨fun h x y hxy ↦ ?_, fun h p hp ↦ ?_⟩
  · by_contra h0
    exact absurd (h (x, y) h0) (not_le.mpr hxy)
  · by_contra hr
    exact hp (h p.1 p.2 (not_le.mp hr))

/-- If every left multiplication of a group `G` is close to the identity, then left
multiplication by an element of the group algebra lies in the invariant translation algebra of
right multiplication by any subgroup. -/
theorem MonoidAlgebra.lmul_mem_invariantTranslationAlgebra {k G : Type*} [CommSemiring k]
    [Group G] [CoarseSpace G] (hG : ∀ g : G, (g * · : G → G) =ᶜ id) (K : Subgroup G) (a : k[G]) :
    Algebra.lmul k k[G] a ∈ invariantTranslationAlgebra k G K.op := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    have hentry (x y : G) : (Algebra.lmul k k[G] (of k G g)).entry x y =
        Finsupp.single (g * y) (1 : k) x := by
      simp [Module.End.entry_def, of_apply, single_mul_single]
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
