/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Geometry.Group.SvarcMilnor
public import Coarse.Topology.MetricSpace.QuasiGeodesic

/-!
# Corollaries of the Švarc–Milnor lemma

The topological form of the Švarc–Milnor lemma, for properly discontinuous cocompact actions on
proper geodesic spaces, and its two consequences for finitely generated groups: subgroups of
finite index and quotients by finite normal subgroups are quasi-isometric to the group.

## Main statements

* `Group.fg_of_properlyDiscontinuousSMul`,
  `Group.Generators.isQuasiIsometry_smul_const_of_properlyDiscontinuousSMul`: the topological
  form, for proper geodesic spaces and properly discontinuous cocompact actions.
* `Subgroup.isQuasiIsometry_subtype`: a subgroup of finite index of a finitely generated group is
  quasi-isometric to the group, by the inclusion.
* `QuotientGroup.isQuasiIsometry_mk`: the quotient of a finitely generated group by a finite normal
  subgroup is quasi-isometric to the group, by the quotient map.

## References

* [C. Löh, *Geometric Group Theory: An Introduction*][loeh2017], Corollaries 5.4.2 and 5.4.7

## Tags

Švarc–Milnor lemma, finite index subgroup, quotient group, quasi-isometry, word metric
-/

@[expose] public section

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- **Švarc–Milnor lemma**, topological form, finite generation: a group acting isometrically,
properly discontinuously and cocompactly on a nonempty proper geodesic pseudometric space is
finitely generated.

[C. Löh, *Geometric Group Theory*][loeh2017], Corollary 5.4.2. -/
theorem Group.fg_of_properlyDiscontinuousSMul [Nonempty X] [ProperSpace X]
    [ProperlyDiscontinuousSMul G X] [CompactSpace (MulAction.orbitRel.Quotient G X)]
    [Metric.IsGeodesicSpace X] : Group.FG G :=
  Group.fg_of_isCoboundedSMul X

/-- **Švarc–Milnor lemma**, topological form, quasi-isometry: for a group acting isometrically,
properly discontinuously and cocompactly on a proper geodesic pseudometric space, every orbit map
`g ↦ g • x₀` is a quasi-isometry for the word metric of any finite generating family.

[C. Löh, *Geometric Group Theory*][loeh2017], Corollary 5.4.2. -/
theorem Group.Generators.isQuasiIsometry_smul_const_of_properlyDiscontinuousSMul {ι : Type*}
    [Finite ι] (P : Generators G ι) [ProperSpace X] [ProperlyDiscontinuousSMul G X]
    [CompactSpace (MulAction.orbitRel.Quotient G X)] [Metric.IsGeodesicSpace X] (x₀ : X) :
    Metric.IsQuasiIsometry fun g : P.WithWordMetric ↦ g.ofWordMetric • x₀ :=
  P.isQuasiIsometry_smul_const x₀

/-- A subgroup of finite index of a group with a finite generating family is quasi-isometric to
the group: the inclusion is a quasi-isometry for the word metrics of any finite generating
families. -/
theorem Subgroup.isQuasiIsometry_subtype (H : Subgroup G) [H.FiniteIndex] {ι κ : Type*}
    [Finite ι] [Finite κ] (P : Group.Generators G ι) (Q : Group.Generators H κ) :
    Metric.IsQuasiIsometry fun h : Q.WithWordMetric ↦
      Group.Generators.WithWordMetric.toWordMetric P (h.ofWordMetric : G) := by
  -- `H` acts on `P.WithWordMetric` by left multiplication; the orbit map of `1` is the inclusion.
  convert Q.isQuasiIsometry_smul_const (1 : P.WithWordMetric) using 2
  exact congrArg (Group.Generators.WithWordMetric.toWordMetric P) (mul_one _).symm

/-- The quotient of a group by a finite normal subgroup is quasi-isometric to the group: the
quotient map is a quasi-isometry for the word metrics of any finite generating families.

[C. Löh, *Geometric Group Theory*][loeh2017], Corollary 5.4.7. -/
theorem QuotientGroup.isQuasiIsometry_mk (N : Subgroup G) [N.Normal] [Finite N] {ι κ : Type*}
    [Finite ι] [Finite κ] (P : Group.Generators G ι) (Q : Group.Generators (G ⧸ N) κ) :
    Metric.IsQuasiIsometry fun g : P.WithWordMetric ↦
      Group.Generators.WithWordMetric.toWordMetric Q (g.ofWordMetric : G ⧸ N) := by
  -- `G` acts on `Q.WithWordMetric` through the quotient map; the orbit map of `1` is the quotient
  -- map.
  let _ : MulAction G Q.WithWordMetric := MulAction.compHom _ (QuotientGroup.mk' N)
  have : IsIsometricSMul G Q.WithWordMetric :=
    ⟨fun g ↦ isometry_smul Q.WithWordMetric (g : G ⧸ N)⟩
  -- The action is metrically proper and cobounded, as the quotient map is surjective with finite
  -- kernel `N`.
  have : Finite (QuotientGroup.mk' N).ker := by rwa [QuotientGroup.ker_mk']
  have := IsMetricallyProperSMul.compHom (X := Q.WithWordMetric) (f := QuotientGroup.mk' N)
    fun _ _ ↦ rfl
  have := IsCoboundedSMul.compHom (X := Q.WithWordMetric) (QuotientGroup.mk'_surjective N)
    fun _ _ ↦ rfl
  convert P.isQuasiIsometry_smul_const (1 : Q.WithWordMetric) using 2
  exact congrArg (Group.Generators.WithWordMetric.toWordMetric Q) (mul_one _).symm
