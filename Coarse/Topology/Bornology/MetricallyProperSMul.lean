/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Topology.MetricSpace.IsometricSMul
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Metrically proper and cobounded actions

An action of `G` on a space `X` with a bornology is *metrically proper* if every bounded set
meets only finitely many of its translates, and *cobounded* if the translates of some bounded set
cover `X`. These are the hypotheses on the action in the Švarc–Milnor lemma; metric properness is
the bornological analogue of `ProperlyDiscontinuousSMul`, with bounded sets in place of compact
sets.

## Main definitions

* `IsMetricallyProperSMul G X`: for every bounded `s : Set X`, the set of `g : G` with
  `g • s ∩ s` nonempty is finite.
* `IsCoboundedSMul G X`: the translates of some bounded set cover `X`.

## Main statements

* `isMetricallyProperSMul_of_properlyDiscontinuousSMul`: a properly discontinuous action on a
  proper metric space is metrically proper.
* `IsMetricallyProperSMul.subgroup`: the restriction of a metrically proper action to a subgroup
  is metrically proper.
* `isCoboundedSMul_of_compactSpace_quotient`: an isometric action with compact orbit space is
  cobounded.
* `IsCoboundedSMul.of_finiteIndex`: a subgroup of finite index of a group acting isometrically and
  coboundedly acts coboundedly.

## Implementation notes

The definitions are stated for `[Bornology X]`, since they use only bounded sets; for a
pseudometric space this is the bornology of metrically bounded sets. They are classes, as
`ProperlyDiscontinuousSMul` is, and the statements below are instances.

## Tags

metrically proper action, proper action, bornology, geometric group theory
-/

@[expose] public section

open scoped Pointwise

/-- An additive action of `G` on `X` is **metrically proper** if every bounded set `s` meets only
finitely many of its translates: `{g | ((g +ᵥ s) ∩ s).Nonempty}` is finite. -/
class IsMetricallyProperVAdd (G X : Type*) [VAdd G X] [Bornology X] : Prop where
  finite_setOf_vadd_inter_nonempty (G) :
    ∀ s : Set X, Bornology.IsBounded s → {g : G | ((g +ᵥ s) ∩ s).Nonempty}.Finite

/-- An action of `G` on `X` is **metrically proper** if every bounded set `s` meets only finitely
many of its translates: `{g | (g • s ∩ s).Nonempty}` is finite. -/
@[to_additive]
class IsMetricallyProperSMul (G X : Type*) [SMul G X] [Bornology X] : Prop where
  finite_setOf_smul_inter_nonempty (G) :
    ∀ s : Set X, Bornology.IsBounded s → {g : G | (g • s ∩ s).Nonempty}.Finite

/-- An additive action of `G` on `X` is **cobounded** if the translates of some bounded set cover
`X`. -/
class IsCoboundedVAdd (G X : Type*) [VAdd G X] [Bornology X] : Prop where
  exists_isBounded_iUnion_vadd_eq_univ (G X) :
    ∃ s : Set X, Bornology.IsBounded s ∧ ⋃ g : G, g +ᵥ s = Set.univ

/-- An action of `G` on `X` is **cobounded** if the translates of some bounded set cover `X`. -/
@[to_additive]
class IsCoboundedSMul (G X : Type*) [SMul G X] [Bornology X] : Prop where
  exists_isBounded_iUnion_smul_eq_univ (G X) :
    ∃ s : Set X, Bornology.IsBounded s ∧ ⋃ g : G, g • s = Set.univ

/-- For a cobounded action, every point `x₀` lies in a bounded set `s` such that every point lies
in a translate of `s`. -/
@[to_additive /-- For a cobounded additive action, every point `x₀` lies in a bounded set `s` such
that every point lies in a translate of `s`. -/]
theorem IsCoboundedSMul.exists_isBounded_forall_mem_smul (G : Type*) {X : Type*} [SMul G X]
    [Bornology X] [IsCoboundedSMul G X] (x₀ : X) :
    ∃ s : Set X, Bornology.IsBounded s ∧ x₀ ∈ s ∧ ∀ y, ∃ g : G, y ∈ g • s := by
  obtain ⟨s, hs, hcov⟩ := exists_isBounded_iUnion_smul_eq_univ G X
  refine ⟨insert x₀ s, hs.insert x₀, s.mem_insert x₀, fun y ↦ ?_⟩
  obtain ⟨g, hg⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ y)
  exact ⟨g, Set.smul_set_mono (Set.subset_insert x₀ s) hg⟩

/-- A properly discontinuous action on a proper metric space is metrically proper: bounded sets
have compact closures. -/
@[to_additive /-- A properly discontinuous additive action on a proper metric space is metrically
proper. -/]
instance isMetricallyProperSMul_of_properlyDiscontinuousSMul {G X : Type*} [SMul G X]
    [PseudoMetricSpace X] [ProperSpace X] [ProperlyDiscontinuousSMul G X] :
    IsMetricallyProperSMul G X := ⟨fun _s hs ↦
  (ProperlyDiscontinuousSMul.finite_disjoint_inter_image hs.isCompact_closure
    hs.isCompact_closure).subset fun _g ⟨x, hx, hx'⟩ ↦
      ⟨x, Set.smul_set_mono subset_closure hx, subset_closure hx'⟩⟩

/-- The restriction of a metrically proper action to a subgroup is metrically proper. -/
@[to_additive /-- The restriction of a metrically proper additive action to a subgroup is
metrically proper. -/]
instance IsMetricallyProperSMul.subgroup {G X : Type*} [Group G] [MulAction G X] [Bornology X]
    [IsMetricallyProperSMul G X] (H : Subgroup G) : IsMetricallyProperSMul H X :=
  ⟨fun s hs ↦ (finite_setOf_smul_inter_nonempty G s hs).preimage Subtype.val_injective.injOn⟩

/-- The restriction of an isometric action to a subgroup is isometric. -/
@[to_additive /-- The restriction of an isometric additive action to a subgroup is isometric. -/]
instance Subgroup.isIsometricSMul {G X : Type*} [Group G] [PseudoEMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] (H : Subgroup G) : IsIsometricSMul H X :=
  ⟨fun h ↦ isometry_smul X (h : G)⟩

/-- An isometric action on a pseudometric space with compact orbit space is cobounded. -/
@[to_additive /-- An isometric additive action on a pseudometric space with compact orbit space
is cobounded. -/]
instance isCoboundedSMul_of_compactSpace_quotient {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] [CompactSpace (MulAction.orbitRel.Quotient G X)] :
    IsCoboundedSMul G X := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact ⟨∅, Bornology.isBounded_empty, Set.eq_univ_of_forall isEmptyElim⟩
  -- Some closed ball around `x₀` has translates covering `X`.
  obtain ⟨ε, hε⟩ := exists_smul_closedBall_eq_univ G x₀
  exact ⟨Metric.closedBall x₀ ε, Metric.isBounded_closedBall, by
    simpa [← Set.iUnion_smul_set] using hε⟩

/-- If `G` acts isometrically and coboundedly, then so does every subgroup of finite index. -/
@[to_additive /-- If `G` acts isometrically and coboundedly by translations, then so does every
subgroup of finite index. -/]
instance IsCoboundedSMul.of_finiteIndex {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] [IsCoboundedSMul G X] (H : Subgroup G)
    [H.FiniteIndex] : IsCoboundedSMul H X := by
  obtain ⟨s, hs, hcov⟩ := exists_isBounded_iUnion_smul_eq_univ G X
  refine ⟨⋃ q : G ⧸ H, q.out⁻¹ • s, Bornology.isBounded_iUnion.2 fun q ↦ hs.smul _,
    Set.eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨g, hg⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ x)
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
  refine Set.mem_iUnion.2 ⟨k, Set.mem_smul_set.2
    ⟨(k : G)⁻¹ • x, Set.mem_iUnion.2 ⟨(g⁻¹ : G), ?_⟩, ?_⟩⟩
  · rw [hk, mul_inv_rev, inv_inv, mul_smul, Set.smul_mem_smul_set_iff]
    exact hg
  · simp [Subgroup.smul_def]

section CompHom

variable {G H X : Type*} [Group G] [Group H] [MulAction H X] [Bornology X] (f : G →* H)

/-- If `G` acts through a homomorphism `f : G →* H` with finite kernel, and the action of `H` is
metrically proper, then so is the action of `G`. -/
theorem IsMetricallyProperSMul.compHom [IsMetricallyProperSMul H X] [Finite f.ker] :
    letI := MulAction.compHom X f
    IsMetricallyProperSMul G X := by
  let := MulAction.compHom X f
  -- `{g | (g • s ∩ s).Nonempty}` is the preimage under `f` of a finite set, and the fibres of `f`
  -- are cosets of its kernel.
  refine ⟨fun s hs ↦ (finite_setOf_smul_inter_nonempty H s hs).preimage' fun h _ ↦ ?_⟩
  rcases (f ⁻¹' {h}).eq_empty_or_nonempty with he | ⟨g, hg⟩
  · simp [he]
  refine (Set.finite_range fun k : f.ker ↦ g * k).subset fun x hx ↦
    ⟨⟨g⁻¹ * x, by simp_all [MonoidHom.mem_ker]⟩, mul_inv_cancel_left g x⟩

/-- If `G` acts through a surjective homomorphism `f : G →* H`, and the action of `H` is cobounded,
then so is the action of `G`. -/
theorem IsCoboundedSMul.compHom [IsCoboundedSMul H X] (hf : Function.Surjective f) :
    letI := MulAction.compHom X f
    IsCoboundedSMul G X := by
  let := MulAction.compHom X f
  obtain ⟨s, hs, hcov⟩ := exists_isBounded_iUnion_smul_eq_univ H X
  refine ⟨s, hs, Set.eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨h, hh⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ x)
  obtain ⟨g, rfl⟩ := hf h
  exact Set.mem_iUnion.2 ⟨g, hh⟩

end CompHom
