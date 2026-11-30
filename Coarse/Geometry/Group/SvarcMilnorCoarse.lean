/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Geometry.Group.SvarcMilnor
public import Coarse.Topology.CoarseSpace.Metric.QuasiIsometry

/-!
# The Švarc–Milnor lemma as a coarse equivalence

For a group acting isometrically, metrically properly and coboundedly on a coarsely geodesic
space, the orbit map from the word metric of a finite generating family is a quasi-isometry, hence
the map of a coarse equivalence for the metric coarse structures. This is the conclusion of the
coarse Švarc–Milnor lemma `mulOrbitCoarseEquiv` for word metrics, under metric hypotheses.

## Main statements

* `Group.Generators.exists_coarseEquiv_smul_const`: the orbit map `g ↦ g • x₀` from the word
  metric of a finite generating family is the map of a coarse equivalence.

## Tags

Švarc–Milnor lemma, coarse equivalence, word metric, group action
-/

@[expose] public section

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- **Švarc–Milnor lemma**, coarse form: for a group acting isometrically, metrically properly and
coboundedly on a coarsely geodesic pseudometric space, the orbit map `g ↦ g • x₀` from the word
metric of a finite generating family is the map of a coarse equivalence. -/
theorem Group.Generators.exists_coarseEquiv_smul_const {ι : Type*} [Finite ι]
    (P : Group.Generators G ι) [Metric.IsCoarselyGeodesicSpace X] [IsMetricallyProperSMul G X]
    [IsCoboundedSMul G X] (x₀ : X) :
    ∃ e : P.WithWordMetric ≃ᶜ X, ⇑e = fun g ↦ g.ofWordMetric • x₀ :=
  (P.isQuasiIsometry_smul_const x₀).exists_coarseEquiv
