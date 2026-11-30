/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Topology.Bornology.MetricallyProperSMul
public import Coarse.Topology.CoarseSpace.CoarseEquiv.Defs
public import Coarse.Topology.CoarseSpace.Metric.Basic
public import Coarse.Topology.MetricSpace.QuasiIsometry

/-!
# Quasi-isometries and the metric coarse structure

A pseudometric space carries the coarse structure whose controlled sets are the sets of pairs at
bounded distance. This file relates the metric notions with constants to the notions of that
coarse structure: coarse Lipschitz maps are controlled, maps at finite distance are coarsely close,
quasi-isometric embeddings are coarse maps and quasi-isometries are coarse equivalences.

## Main statements

* `Metric.CoarseLipschitzWith.isControlledMap`: a coarse Lipschitz map is controlled.
* `Metric.isCoarselyClose_iff_hasFiniteDist`: two maps into a pseudometric space are coarsely
  close if and only if they have finite distance.
* `Metric.IsQuasiIsometricEmbedding.isCoarseMap`: a quasi-isometric embedding is a coarse map.
* `Metric.IsQuasiIsometry.exists_coarseEquiv`: a quasi-isometry is the map of a coarse
  equivalence.
* `IsCoboundedSMul.exists_isCoarselyBounded_forall_mem_smul`: a cobounded action gives the
  covering hypothesis of `mulOrbitCoarseEquiv`, the coarse Švarc–Milnor lemma.

## Implementation notes

The converses need a hypothesis on the spaces: a controlled map of coarsely geodesic spaces is
coarse Lipschitz, but a controlled map in general is not. They are not proved here.

## Tags

coarse space, controlled map, coarse map, coarse equivalence, quasi-isometry, coarse geometry
-/

@[expose] public section

open CoarseSpace
open scoped NNReal Pointwise

namespace Metric

variable {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] {L C : ℝ≥0} {f : α → β}

/-- A coarse Lipschitz map is a controlled map for the metric coarse structures. -/
theorem CoarseLipschitzWith.isControlledMap (hf : CoarseLipschitzWith L C f) :
    IsControlledMap f := by
  refine isControlledMap_iff.2 fun s hs ↦ ?_
  obtain ⟨r, hr⟩ := Metric.isControlled_iff.1 hs
  refine Metric.isControlled_iff.2 ⟨L * r + C, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  calc dist (f p.1) (f p.2) ≤ L * dist p.1 p.2 + C := hf p.1 p.2
    _ ≤ L * r + C := by gcongr; exact hr p hp

/-- A coarse antilipschitz map is coarsely proper for the metric coarse structures. -/
theorem CoarseAntilipschitzWith.isCoarselyProperMap (hf : CoarseAntilipschitzWith L C f) :
    IsCoarselyProperMap f := by
  intro s hs
  rw [isCoarselyBounded_iff_isBounded] at hs ⊢
  obtain ⟨r, hr⟩ := Metric.isBounded_iff.1 hs
  refine Metric.isBounded_iff.2 ⟨L * r + C, fun x hx y hy ↦ (hf x y).trans ?_⟩
  gcongr
  exact hr hx hy

/-- Two maps into a pseudometric space are coarsely close for the metric coarse structure if and
only if they have finite distance. -/
theorem isCoarselyClose_iff_hasFiniteDist {ι : Type*} {f g : ι → β} :
    IsCoarselyClose f g ↔ HasFiniteDist f g := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ Metric.isControlled_iff.2 ⟨c, ?_⟩⟩
  · obtain ⟨r, hr⟩ := Metric.isControlled_iff.1 h
    exact ⟨r.toNNReal, fun x ↦
      (hr (f x, g x) ⟨(x, x), rfl, rfl⟩).trans (Real.le_coe_toNNReal r)⟩
  · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    obtain rfl : x = y := hxy
    exact hc x

/-- A quasi-isometric embedding is a coarse map for the metric coarse structures. -/
theorem IsQuasiIsometricEmbedding.isCoarseMap (hf : IsQuasiIsometricEmbedding f) :
    IsCoarseMap f :=
  let ⟨_, _, hf⟩ := hf
  ⟨hf.coarseLipschitzWith.isControlledMap, hf.coarseAntilipschitzWith.isCoarselyProperMap⟩

/-- A quasi-isometry is the map of a coarse equivalence for the metric coarse structures. -/
theorem IsQuasiIsometry.exists_coarseEquiv (hf : IsQuasiIsometry f) : ∃ e : α ≃ᶜ β, ⇑e = f := by
  obtain ⟨⟨_, _, hf⟩, g, ⟨_, _, hg⟩, hgf, hfg⟩ := hf
  exact ⟨⟨f, g, hf.coarseLipschitzWith.isControlledMap, hg.coarseLipschitzWith.isControlledMap,
    isCoarselyClose_iff_hasFiniteDist.2 hfg, isCoarselyClose_iff_hasFiniteDist.2 hgf⟩, rfl⟩

/-- For a cobounded action on a pseudometric space, every point `x₀` lies in a coarsely bounded set
`S` such that every point lies in a translate of `S`: the hypotheses `hS`, `hx₀` and `hf` of
`mulOrbitCoarseEquiv`. -/
theorem _root_.IsCoboundedSMul.exists_isCoarselyBounded_forall_mem_smul (G : Type*) [SMul G α]
    [IsCoboundedSMul G α] (x₀ : α) :
    ∃ S : Set α, IsCoarselyBounded S ∧ x₀ ∈ S ∧ ∀ x, ∃ g : G, x ∈ g • S := by
  obtain ⟨S, hS, hx₀, h⟩ := IsCoboundedSMul.exists_isBounded_forall_mem_smul G x₀
  exact ⟨S, isCoarselyBounded_iff_isBounded.2 hS, hx₀, h⟩

end Metric
