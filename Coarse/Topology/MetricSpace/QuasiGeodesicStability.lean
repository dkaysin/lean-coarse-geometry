/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Topology.MetricSpace.Hyperbolic
public import Coarse.Topology.MetricSpace.QuasiHyperbolic
public import Mathlib.Data.Nat.Log

/-!
# Stability of quasi-geodesics

In a geodesic space with `δ`-slim triangles, a `(c, b)`-quasi-geodesic stays within a bounded
distance of any geodesic segment with the same endpoints, and conversely: the Hausdorff distance
between its image and the segment is bounded by a constant that depends only on the space, `c` and
`b`. Hence a geodesic space with slim triangles is quasi-hyperbolic, and having slim triangles
passes back along quasi-isometric embeddings of geodesic spaces.

## Main statements

* `Metric.HasSlimTrianglesWith.exists_hausdorffDist_le`: stability of quasi-geodesics.
* `Metric.isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith`: a geodesic space is quasi-hyperbolic
  if and only if it has `δ`-slim triangles for some `δ`.
* `Metric.IsQuasiIsometricEmbedding.exists_hasSlimTrianglesWith`: a geodesic space with a
  quasi-isometric embedding into a geodesic space with slim triangles has slim triangles.

## Implementation notes

The bound is uniform over the quasi-geodesics and geodesics of one space; the books' constant
depends only on `δ`, `c` and `b`.

The proof is that of Bridson–Haefliger, with chains of points in place of rectifiable paths: the
quasi-geodesic is sampled at unit steps of its parameter and is not made continuous first. The
books apply their logarithmic bound to a path that leaves the geodesic, follows the
quasi-geodesic and comes back; here slimness is applied to the two triangles of the corresponding
quadrilateral, and the logarithmic bound only to its side between two points of the
quasi-geodesic.

## References

* [M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*][bridson1999],
  Theorems III.H.1.7 and III.H.1.9
* [C. Löh, *Geometric Group Theory: An Introduction*][loeh2017], Theorems 7.2.10 and 7.2.11,
  Corollary 7.2.13

## Tags

stability of quasi-geodesics, Morse lemma, slim triangles, hyperbolic space, quasi-hyperbolic space
-/

@[expose] public section

open scoped NNReal

namespace Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {δ : ℝ}

/-- `m ^ 2 ≤ 2 * 2 ^ m` for every natural number `m`. -/
private theorem sq_le_two_mul_two_pow (m : ℕ) : m ^ 2 ≤ 2 * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.lt_two_pow_self (n := m)
    have e : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    have e' : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [e, e']
    linarith

/-- If `D ≤ A + δ * k` and, unless `k = 0`, `2 ^ (k - 1) < α * D + β`, then `D` is bounded by a
constant that depends only on `δ`, `A`, `α` and `β`: an exponential outgrows a linear function. -/
private theorem exists_forall_le_of_two_pow_lt {δ A α β : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ D₀ : ℝ, ∀ (D : ℝ) (k : ℕ), D ≤ A + δ * k →
      (k = 0 ∨ (2 : ℝ) ^ (k - 1) < α * D + β) → D ≤ D₀ := by
  have hp : 0 ≤ α * δ := mul_nonneg hα hδ
  have hq : 0 ≤ α * A + β := add_nonneg (mul_nonneg hα hA) hβ
  refine ⟨A + δ * (4 * (α * δ) + 2 * (α * A + β) + 2), fun D k hD hk ↦ ?_⟩
  suffices hk' : (k : ℝ) ≤ 4 * (α * δ) + 2 * (α * A + β) + 2 from hD.trans (by gcongr)
  rcases k with _ | m
  · simp only [Nat.cast_zero]
    linarith
  rcases hk with hk | hk
  · exact absurd hk (Nat.succ_ne_zero m)
  rw [Nat.add_sub_cancel] at hk
  push_cast at hD ⊢
  by_contra hcon
  rw [not_le] at hcon
  -- `m ^ 2 ≤ 2 * 2 ^ m < 2 * (α * D + β)`, and `α * D + β` is at most linear in `m`.
  have hsq : (m : ℝ) * m ≤ 2 * 2 ^ m := by
    have := sq_le_two_mul_two_pow m
    rw [pow_two] at this
    exact_mod_cast this
  have h1 : α * D ≤ α * (A + δ * (m + 1)) := mul_le_mul_of_nonneg_left hD hα
  have hmB : 4 * (α * δ) + 2 * (α * A + β) + 1 < (m : ℝ) := by linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have h3 : (m : ℝ) * (4 * (α * δ) + 2 * (α * A + β) + 1) < m * m :=
    mul_lt_mul_of_pos_left hmB (by linarith)
  nlinarith [mul_nonneg hp (sub_nonneg.2 hm1), mul_nonneg hq (sub_nonneg.2 hm1)]

/-- If `w` is at least as close to `Q` as `p` is, and `w` lies in `Q` or at distance
`2 * infDist p Q + 1` from `p`, then some point `q₁` of `Q` is within `infDist p Q + 1` of `w`,
and every point at least as close to `w` as `q₁` is at distance at least `infDist p Q` from
`p`. -/
private theorem exists_mem_dist_le_and_forall {Q : Set X} (hQ : Q.Nonempty) {p w : X}
    (hw : infDist w Q ≤ infDist p Q) (h : w ∈ Q ∨ dist p w = 2 * infDist p Q + 1) :
    ∃ q₁ ∈ Q, dist w q₁ ≤ infDist p Q + 1 ∧
      ∀ q, dist w q ≤ dist w q₁ → infDist p Q ≤ dist p q := by
  rcases h with h | h
  · refine ⟨w, h, ?_, fun q hq ↦ ?_⟩
    · rw [dist_self]
      linarith [infDist_nonneg (x := p) (s := Q)]
    · rw [dist_self] at hq
      have h1 := infDist_le_dist_of_mem (x := p) h
      have h2 := dist_triangle p q w
      rw [dist_comm q w] at h2
      linarith
  · obtain ⟨q₁, hq₁, hwq₁⟩ := (infDist_lt_iff hQ).1 (lt_of_le_of_lt hw (lt_add_one _))
    refine ⟨q₁, hq₁, hwq₁.le, fun q hq ↦ ?_⟩
    have h2 := dist_triangle p q w
    rw [dist_comm q w] at h2
    linarith

/-- In a geodesic space with `δ`-slim triangles, a geodesic segment joining the ends of a chain
of `n ≤ 2 ^ k` steps of length at most `r` stays within `k * δ + r` of the points of the chain.
This is the logarithmic bound of Bridson–Haefliger, Proposition III.H.1.6, for chains of points
in place of rectifiable paths. -/
private theorem HasSlimTrianglesWith.exists_dist_le_of_chain [IsGeodesicSpace X]
    (h : HasSlimTrianglesWith X δ) (hδ : 0 ≤ δ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    ∀ (n : ℕ) (x : ℕ → X), n ≤ 2 ^ k → (∀ i < n, dist (x i) (x (i + 1)) ≤ r) →
      ∀ ⦃s : Set X⦄, IsGeodesicSegment s (x 0) (x n) → ∀ p ∈ s, ∃ i ≤ n,
        dist p (x i) ≤ k * δ + r := by
  induction k with
  | zero =>
    intro n x hn hx s hs p hp
    refine ⟨0, Nat.zero_le n, ?_⟩
    have hp' := hs.dist_add_dist hp
    have hd : dist (x 0) (x n) ≤ r := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by simpa using hn) with rfl | rfl
      · simpa using hr
      · exact hx 0 one_pos
    rw [Nat.cast_zero, zero_mul, zero_add, dist_comm]
    linarith [dist_nonneg (x := p) (y := x n)]
  | succ k ih =>
    intro n x hn hx s hs p hp
    by_cases hnk : n ≤ 2 ^ k
    · obtain ⟨i, hi, hpi⟩ := ih n x hnk hx hs p hp
      refine ⟨i, hi, hpi.trans ?_⟩
      push_cast
      linarith
    · -- Split the chain in the middle, and use a triangle on `x 0`, `x m` and `x n`.
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hmk : n / 2 ≤ 2 ^ k := by omega
      have hnmk : n - n / 2 ≤ 2 ^ k := by omega
      have e : n / 2 + (n - n / 2) = n := by omega
      obtain ⟨s₁, hs₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment (x 0) (x (n / 2))
      obtain ⟨s₂, hs₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment (x (n / 2)) (x n)
      obtain ⟨q, hq | hq, hpq⟩ := h hs hs₂.symm hs₁.symm p hp
      · obtain ⟨i, hi, hqi⟩ := ih (n - n / 2) (fun i ↦ x (n / 2 + i)) hnmk
          (fun i hi ↦ hx (n / 2 + i) (by omega)) (by simpa [e] using hs₂) q hq
        refine ⟨n / 2 + i, by omega, ?_⟩
        push_cast
        linarith [dist_triangle p q (x (n / 2 + i))]
      · obtain ⟨i, hi, hqi⟩ := ih (n / 2) x hmk (fun i hi ↦ hx i (by omega)) hs₁ q hq
        refine ⟨i, by omega, ?_⟩
        push_cast
        linarith [dist_triangle p q (x i)]

/-- In a geodesic space with `δ`-slim triangles, a geodesic segment joining two points `γ a` and
`γ a'` of a `(c, b)`-quasi-geodesic stays within `k * δ + (c + b)` of the quasi-geodesic, where
`2 ^ k` bounds the number of unit steps from `a` to `a'`. -/
private theorem HasSlimTrianglesWith.exists_mem_image_dist_le [IsGeodesicSpace X]
    (h : HasSlimTrianglesWith X δ) (hδ : 0 ≤ δ) {c b : ℝ≥0} {γ : ℝ → X} {t t' : ℝ} {x y : X}
    (hγ : IsQuasiGeodesicWith c b γ t t' x y) {a a' : ℝ} (ha : a ∈ Set.Icc t t')
    (ha' : a' ∈ Set.Icc t t') {T : Set X} (hT : IsGeodesicSegment T (γ a) (γ a')) {k : ℕ}
    (hk : ⌈|a' - a|⌉₊ ≤ 2 ^ k) :
    ∀ p ∈ T, ∃ q ∈ γ '' Set.Icc t t', dist p q ≤ k * δ + (c + b) := by
  wlog hle : a ≤ a' generalizing a a'
  · exact this ha' ha hT.symm (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  intro p hp
  rw [abs_of_nonneg (sub_nonneg.2 hle)] at hk
  -- Sample `γ` at `a, a + 1, a + 2, …`, capped at `a'`.
  have hn : a' ≤ a + ⌈a' - a⌉₊ := by linarith [Nat.le_ceil (a' - a)]
  have hmem (i : ℕ) : min (a + i) a' ∈ Set.Icc t t' :=
    ⟨le_min (by linarith [ha.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) ha'.1,
      (min_le_right _ _).trans ha'.2⟩
  have hstep (i : ℕ) (_ : i < ⌈a' - a⌉₊) :
      dist (γ (min (a + i) a')) (γ (min (a + ((i + 1 : ℕ) : ℝ)) a')) ≤ c + b := by
    have h1 := abs_min_sub_min_le_max (a + i) a' (a + ((i + 1 : ℕ) : ℝ)) a'
    have h2 : max |a + i - (a + ((i + 1 : ℕ) : ℝ))| |a' - a'| = 1 := by
      push_cast
      simp
    rw [h2] at h1
    calc dist _ _ ≤ c * |min (a + i) a' - min (a + ((i + 1 : ℕ) : ℝ)) a'| + b :=
          hγ.dist_le _ (hmem i) _ (hmem (i + 1))
      _ ≤ c * 1 + b := by gcongr
      _ = c + b := by ring
  obtain ⟨i, -, hi⟩ := h.exists_dist_le_of_chain hδ (r := c + b) (by positivity) k ⌈a' - a⌉₊
    (fun i ↦ γ (min (a + i) a')) hk hstep
    (by simpa [min_eq_left hle, min_eq_right hn] using hT) p hp
  exact ⟨_, ⟨_, hmem i, rfl⟩, hi⟩

/-- In a geodesic space with `δ`-slim triangles, every point of a geodesic segment is within
`D₀` of a `(c, b)`-quasi-geodesic with the same endpoints, where `D₀` is any bound as given by
`exists_forall_le_of_two_pow_lt`. -/
private theorem HasSlimTrianglesWith.infDist_le_of_isQuasiGeodesicWith [IsGeodesicSpace X]
    (h : HasSlimTrianglesWith X δ) (hδ : 0 ≤ δ) {c b : ℝ≥0} {D₀ : ℝ}
    (hD₀ : ∀ (D : ℝ) (k : ℕ), D ≤ 2 * δ + (c + b) + δ * k →
      (k = 0 ∨ (2 : ℝ) ^ (k - 1) < 6 * c * D + (4 * c + c * b + 1)) → D ≤ D₀)
    {γ : ℝ → X} {t t' : ℝ} {s : Set X} {x y : X} (hγ : IsQuasiGeodesicWith c b γ t t' x y)
    (hs : IsGeodesicSegment s x y) : ∀ p ∈ s, infDist p (γ '' Set.Icc t t') ≤ D₀ := by
  have hxQ : x ∈ γ '' Set.Icc t t' := ⟨t, Set.left_mem_Icc.2 hγ.le, hγ.apply_left⟩
  have hyQ : y ∈ γ '' Set.Icc t t' := ⟨t', Set.right_mem_Icc.2 hγ.le, hγ.apply_right⟩
  -- A point `γ' s₀` of the segment farthest from the quasi-geodesic, at distance `D`.
  obtain ⟨p₀, hp₀, hmax⟩ := hs.isCompact.exists_isMaxOn ⟨x, hs.left_mem⟩
    (continuous_infDist_pt (γ '' Set.Icc t t')).continuousOn
  intro p hp
  refine (isMaxOn_iff.1 hmax p hp).trans ?_
  obtain ⟨γ', u, u', hγ', rfl⟩ := hs
  obtain ⟨s₀, hs₀, rfl⟩ := hp₀
  have hle (σ : ℝ) (hσ : σ ∈ Set.Icc u u') :
      infDist (γ' σ) (γ '' Set.Icc t t') ≤ infDist (γ' s₀) (γ '' Set.Icc t t') :=
    isMaxOn_iff.1 hmax _ ⟨σ, hσ, rfl⟩
  set D := infDist (γ' s₀) (γ '' Set.Icc t t') with hD
  have hD0 : 0 ≤ D := infDist_nonneg
  have hc : (0 : ℝ) ≤ c := c.coe_nonneg
  have hb : (0 : ℝ) ≤ b := b.coe_nonneg
  -- The points `γ' sy` and `γ' sz` of the segment at distance `2 * D + 1` from `γ' s₀` on either
  -- side, or the endpoints if these are nearer.
  have hsy_mem : max (s₀ - (2 * D + 1)) u ∈ Set.Icc u u' :=
    ⟨le_max_right _ _, max_le (by linarith [hs₀.2]) hγ'.le⟩
  have hsz_mem : min (s₀ + (2 * D + 1)) u' ∈ Set.Icc u u' :=
    ⟨le_min (by linarith [hs₀.1]) hγ'.le, min_le_right _ _⟩
  have hsy_le : max (s₀ - (2 * D + 1)) u ≤ s₀ := max_le (by linarith) hs₀.1
  have hsz_ge : s₀ ≤ min (s₀ + (2 * D + 1)) u' := le_min (by linarith) hs₀.2
  have hsy_ge : s₀ - (2 * D + 1) ≤ max (s₀ - (2 * D + 1)) u := le_max_left _ _
  have hsz_le : min (s₀ + (2 * D + 1)) u' ≤ s₀ + (2 * D + 1) := min_le_left _ _
  have hy : γ' (max (s₀ - (2 * D + 1)) u) ∈ γ '' Set.Icc t t' ∨
      dist (γ' s₀) (γ' (max (s₀ - (2 * D + 1)) u)) = 2 * D + 1 := by
    rcases le_total (s₀ - (2 * D + 1)) u with hcase | hcase
    · left
      rw [max_eq_right hcase, hγ'.apply_left]
      exact hxQ
    · right
      rw [max_eq_left hcase, hγ'.dist_eq _ hs₀ _ ⟨hcase, by linarith [hs₀.2]⟩, sub_sub_cancel,
        abs_of_nonneg (by linarith)]
  have hz : γ' (min (s₀ + (2 * D + 1)) u') ∈ γ '' Set.Icc t t' ∨
      dist (γ' s₀) (γ' (min (s₀ + (2 * D + 1)) u')) = 2 * D + 1 := by
    rcases le_total u' (s₀ + (2 * D + 1)) with hcase | hcase
    · left
      rw [min_eq_right hcase, hγ'.apply_right]
      exact hyQ
    · right
      rw [min_eq_left hcase, hγ'.dist_eq _ hs₀ _ ⟨by linarith [hs₀.1], hcase⟩, sub_add_cancel_left,
        abs_neg, abs_of_nonneg (by linarith)]
  generalize max (s₀ - (2 * D + 1)) u = sy at hsy_mem hsy_le hsy_ge hy
  generalize min (s₀ + (2 * D + 1)) u' = sz at hsz_mem hsz_ge hsz_le hz
  -- Points `γ a` and `γ a'` of the quasi-geodesic near them.
  obtain ⟨_, ⟨a, ha, rfl⟩, hya, hny⟩ :=
    exists_mem_dist_le_and_forall ⟨x, hxQ⟩ (hle sy hsy_mem) hy
  obtain ⟨_, ⟨a', ha', rfl⟩, hza, hnz⟩ :=
    exists_mem_dist_le_and_forall ⟨x, hxQ⟩ (hle sz hsz_mem) hz
  rw [← hD] at hya hny hza hnz
  -- The quadrilateral `γ' sy`, `γ a`, `γ a'`, `γ' sz`, cut by a diagonal into two triangles.
  obtain ⟨T₁, hT₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment (γ' sy) (γ a)
  obtain ⟨Td, hTd⟩ := IsGeodesicSpace.exists_isGeodesicSegment (γ' sz) (γ a)
  obtain ⟨T₂, hT₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment (γ a) (γ a')
  obtain ⟨T₃, hT₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment (γ a') (γ' sz)
  have hS' : IsGeodesicSegment (γ' '' Set.Icc sy sz) (γ' sy) (γ' sz) :=
    ⟨γ', sy, sz, hγ'.mono hsy_mem.1 (hsy_le.trans hsz_ge) hsz_mem.2, rfl⟩
  obtain ⟨q, hq | hq, hpq⟩ := h hS' hTd hT₁.symm (γ' s₀) ⟨s₀, ⟨hsy_le, hsz_ge⟩, rfl⟩
  · obtain ⟨q', hq' | hq', hqq'⟩ := h hTd hT₂ hT₃ q hq
    · -- `q'` lies between two points of the quasi-geodesic: use the chain between them.
      obtain ⟨q'', hq'', hq'q''⟩ := h.exists_mem_image_dist_le hδ hγ ha ha' hT₂
        (Nat.le_pow_clog one_lt_two _) q' hq'
      refine hD₀ D (Nat.clog 2 ⌈|a' - a|⌉₊) ?_ ?_
      · have h1 := infDist_le_dist_of_mem (x := γ' s₀) hq''
        have h2 := dist_triangle4 (γ' s₀) q q' q''
        linarith
      · rcases Nat.lt_or_ge 1 ⌈|a' - a|⌉₊ with h1 | h1
        · right
          have hlt : (2 : ℝ) ^ (Nat.clog 2 ⌈|a' - a|⌉₊ - 1) < ⌈|a' - a|⌉₊ := by
            exact_mod_cast Nat.pow_pred_clog_lt_self 2 h1
          have hceil : (⌈|a' - a|⌉₊ : ℝ) < |a' - a| + 1 := Nat.ceil_lt_add_one (abs_nonneg _)
          have hqi := hγ.le_dist a' ha' a ha
          have hyz : dist (γ' sz) (γ' sy) ≤ 4 * D + 2 := by
            rw [hγ'.dist_eq _ hsz_mem _ hsy_mem, abs_of_nonneg (by linarith)]
            linarith
          have hdist : dist (γ a') (γ a) ≤ 6 * D + 4 := by
            have h3 := dist_triangle4 (γ a') (γ' sz) (γ' sy) (γ a)
            rw [dist_comm (γ a') (γ' sz)] at h3
            linarith
          nlinarith [mul_le_mul_of_nonneg_left hdist hc]
        · left
          exact Nat.clog_of_right_le_one h1 2
    · -- `q'` lies between `γ a'` and `γ' sz`.
      have hq'z : dist (γ' sz) q' ≤ dist (γ' sz) (γ a') := by
        have h1 := hT₃.dist_add_dist hq'
        rw [dist_comm (γ' sz) q', dist_comm (γ' sz) (γ a')]
        linarith [dist_nonneg (x := γ a') (y := q')]
      have h1 := hnz q' hq'z
      have h2 := dist_triangle (γ' s₀) q q'
      refine hD₀ D 0 ?_ (Or.inl rfl)
      rw [Nat.cast_zero, mul_zero, add_zero]
      linarith
  · -- `q` lies between `γ' sy` and `γ a`.
    have hqy : dist (γ' sy) q ≤ dist (γ' sy) (γ a) := by
      have h1 := hT₁.dist_add_dist hq
      linarith [dist_nonneg (x := q) (y := γ a)]
    have h1 := hny q hqy
    refine hD₀ D 0 ?_ (Or.inl rfl)
    rw [Nat.cast_zero, mul_zero, add_zero]
    linarith

/-- **Stability of quasi-geodesics**: in a geodesic space with `δ`-slim triangles, for all `c` and
`b` there is `R` such that the image of every `(c, b)`-quasi-geodesic is within Hausdorff distance
`R` of every geodesic segment with the same endpoints.

[M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*][bridson1999],
Theorem III.H.1.7; [C. Löh, *Geometric Group Theory*][loeh2017], Theorem 7.2.11. -/
theorem HasSlimTrianglesWith.exists_hausdorffDist_le [IsGeodesicSpace X]
    (h : HasSlimTrianglesWith X δ) (c b : ℝ≥0) :
    ∃ R, ∀ ⦃γ : ℝ → X⦄ ⦃t t' : ℝ⦄ ⦃s : Set X⦄ ⦃x y : X⦄, IsQuasiGeodesicWith c b γ t t' x y →
      IsGeodesicSegment s x y → hausdorffDist (γ '' Set.Icc t t') s ≤ R := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun γ t t' s x y _ _ ↦ (IsEmpty.false x).elim⟩
  -- Slimness of a degenerate triangle gives `0 ≤ δ`.
  have hδ : 0 ≤ δ := by
    obtain ⟨T, hT⟩ := IsGeodesicSpace.exists_isGeodesicSegment x₀ x₀
    obtain ⟨q, -, hq⟩ := h hT hT hT x₀ hT.left_mem
    exact dist_nonneg.trans hq
  have hc : (0 : ℝ) ≤ c := c.coe_nonneg
  have hb : (0 : ℝ) ≤ b := b.coe_nonneg
  obtain ⟨D₀, hD₀⟩ := exists_forall_le_of_two_pow_lt (δ := δ) (A := 2 * δ + (c + b))
    (α := 6 * c) (β := 4 * c + c * b + 1) hδ (by positivity) (by positivity) (by positivity)
  -- Every point of the segment is within `D₁` of a point of the quasi-geodesic.
  set D₁ := max D₀ 0 + 1 with hD₁
  have hD₁0 : 0 ≤ D₁ := by positivity
  refine ⟨D₁ + 1 + c * (c * (2 * D₁ + 2) + c * b) + b, fun γ t t' s x y hγ hs ↦ ?_⟩
  have hR : D₁ ≤ D₁ + 1 + c * (c * (2 * D₁ + 2) + c * b) + b := by
    have : 0 ≤ c * (c * (2 * D₁ + 2) + c * b) := by positivity
    linarith
  have hxQ : x ∈ γ '' Set.Icc t t' := ⟨t, Set.left_mem_Icc.2 hγ.le, hγ.apply_left⟩
  have hnear : ∀ p ∈ s, ∃ q ∈ γ '' Set.Icc t t', dist p q ≤ D₁ := fun p hp ↦ by
    have h1 := h.infDist_le_of_isQuasiGeodesicWith hδ hD₀ hγ hs p hp
    obtain ⟨q, hq, hpq⟩ := (infDist_lt_iff ⟨x, hxQ⟩).1
      (lt_of_le_of_lt (h1.trans (le_max_left D₀ 0)) (lt_add_one _))
    exact ⟨q, hq, hpq.le⟩
  refine hausdorffDist_le_of_mem_dist (hD₁0.trans hR) ?_ fun p hp ↦ ?_
  swap
  · obtain ⟨q, hq, hpq⟩ := hnear p hp
    exact ⟨q, hq, hpq.trans hR⟩
  -- Every point `γ m` of the quasi-geodesic is near the segment. The parameters of the points of
  -- the segment within `D₁` of `γ '' [t, m]`, respectively of `γ '' [m, t']`, form two closed
  -- sets that cover `[u, u']`; the first contains `u` and the second `u'`.
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨γ', u, u', hγ', rfl⟩ := hs
  have hcl (Q : Set X) : IsClosed (Set.Icc u u' ∩ (fun σ ↦ infDist (γ' σ) Q) ⁻¹' Set.Iic D₁) :=
    ((continuous_infDist_pt Q).comp_continuousOn hγ'.continuousOn).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hcov : Set.Icc u u' ⊆
      (Set.Icc u u' ∩ (fun σ ↦ infDist (γ' σ) (γ '' Set.Icc t m)) ⁻¹' Set.Iic D₁) ∪
      (Set.Icc u u' ∩ (fun σ ↦ infDist (γ' σ) (γ '' Set.Icc m t')) ⁻¹' Set.Iic D₁) :=
    fun σ hσ ↦ by
      obtain ⟨_, ⟨a, ha, rfl⟩, hσa⟩ := hnear (γ' σ) ⟨σ, hσ, rfl⟩
      rcases le_total a m with ham | ham
      · exact Or.inl ⟨hσ, (infDist_le_dist_of_mem (s := γ '' Set.Icc t m)
          ⟨a, ⟨ha.1, ham⟩, rfl⟩).trans hσa⟩
      · exact Or.inr ⟨hσ, (infDist_le_dist_of_mem (s := γ '' Set.Icc m t')
          ⟨a, ⟨ham, ha.2⟩, rfl⟩).trans hσa⟩
  have hl : (Set.Icc u u' ∩
      (Set.Icc u u' ∩ (fun σ ↦ infDist (γ' σ) (γ '' Set.Icc t m)) ⁻¹' Set.Iic D₁)).Nonempty :=
    ⟨u, Set.left_mem_Icc.2 hγ'.le, Set.left_mem_Icc.2 hγ'.le, by
      have : γ' u ∈ γ '' Set.Icc t m :=
        ⟨t, ⟨le_rfl, hm.1⟩, hγ.apply_left.trans hγ'.apply_left.symm⟩
      simpa [infDist_zero_of_mem this] using hD₁0⟩
  have hr : (Set.Icc u u' ∩
      (Set.Icc u u' ∩ (fun σ ↦ infDist (γ' σ) (γ '' Set.Icc m t')) ⁻¹' Set.Iic D₁)).Nonempty :=
    ⟨u', Set.right_mem_Icc.2 hγ'.le, Set.right_mem_Icc.2 hγ'.le, by
      have : γ' u' ∈ γ '' Set.Icc m t' :=
        ⟨t', ⟨hm.2, le_rfl⟩, hγ.apply_right.trans hγ'.apply_right.symm⟩
      simpa [infDist_zero_of_mem this] using hD₁0⟩
  -- As `[u, u']` is connected, some `γ' σ` is near `γ a₁` and `γ a₂` with `a₁ ≤ m ≤ a₂`.
  obtain ⟨σ, hσ, ⟨-, hσ₁⟩, -, hσ₂⟩ :=
    isPreconnected_closed_iff.1 isPreconnected_Icc _ _ (hcl _) (hcl _) hcov hl hr
  rw [Set.mem_preimage, Set.mem_Iic] at hσ₁ hσ₂
  obtain ⟨_, ⟨a₁, ha₁, rfl⟩, hσa₁⟩ := (infDist_lt_iff (s := γ '' Set.Icc t m)
    ⟨γ m, m, ⟨hm.1, le_rfl⟩, rfl⟩).1 (lt_of_le_of_lt hσ₁ (lt_add_one D₁))
  obtain ⟨_, ⟨a₂, ha₂, rfl⟩, hσa₂⟩ := (infDist_lt_iff (s := γ '' Set.Icc m t')
    ⟨γ m, m, ⟨le_rfl, hm.2⟩, rfl⟩).1 (lt_of_le_of_lt hσ₂ (lt_add_one D₁))
  refine ⟨γ' σ, ⟨σ, hσ, rfl⟩, ?_⟩
  -- The parameters `a₁` and `a₂` are close, so `γ m` is close to `γ a₁`.
  have h12 := hγ.le_dist a₁ ⟨ha₁.1, ha₁.2.trans hm.2⟩ a₂ ⟨hm.1.trans ha₂.1, ha₂.2⟩
  have hd12 : dist (γ a₁) (γ a₂) ≤ 2 * D₁ + 2 := by
    have h3 := dist_triangle (γ a₁) (γ' σ) (γ a₂)
    rw [dist_comm (γ a₁) (γ' σ)] at h3
    linarith
  have hm1 := hγ.dist_le m hm a₁ ⟨ha₁.1, ha₁.2.trans hm.2⟩
  have habs : |m - a₁| ≤ |a₁ - a₂| := by
    rw [abs_of_nonneg (sub_nonneg.2 ha₁.2), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (ha₁.2.trans ha₂.1))]
    linarith [ha₂.1]
  have h4 : (c : ℝ) * |m - a₁| ≤ c * (c * (2 * D₁ + 2) + c * b) := by
    gcongr
    calc |m - a₁| ≤ |a₁ - a₂| := habs
      _ ≤ c * dist (γ a₁) (γ a₂) + c * b := h12
      _ ≤ c * (2 * D₁ + 2) + c * b := by gcongr
  have h5 := dist_triangle (γ m) (γ a₁) (γ' σ)
  rw [dist_comm (γ a₁) (γ' σ)] at h5
  linarith

/-- A geodesic space is quasi-hyperbolic if and only if it has `δ`-slim triangles for some `δ`.

[C. Löh, *Geometric Group Theory*][loeh2017], Theorem 7.2.10. -/
theorem isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith [IsGeodesicSpace X] :
    IsQuasiHyperbolic X ↔ ∃ δ, HasSlimTrianglesWith X δ := by
  refine ⟨fun h ↦ ?_, fun ⟨δ, h⟩ ↦ { exists_hasSlimQuasiGeodesicTrianglesWith := fun c b ↦ ?_ }⟩
  · -- A geodesic triangle is a `(1, 0)`-quasi-geodesic triangle.
    obtain ⟨δ, hδ⟩ := h.exists_hasSlimQuasiGeodesicTrianglesWith 1 0
    have hseg {s : Set X} {x y : X} (hs : IsGeodesicSegment s x y) :
        IsQuasiGeodesicSegmentWith 1 0 s x y :=
      let ⟨γ, t, t', hγ, hs⟩ := hs
      ⟨γ, t, t', hγ.isQuasiGeodesicWith, hs⟩
    exact ⟨δ, fun x y z s₁ s₂ s₃ h₁ h₂ h₃ ↦ hδ (hseg h₁) (hseg h₂) (hseg h₃)⟩
  -- A quasi-geodesic side is within Hausdorff distance `R` of a geodesic side with the same
  -- endpoints, and the two sets are bounded.
  obtain ⟨R, hR⟩ := h.exists_hausdorffDist_le c b
  have hnear ⦃s g : Set X⦄ ⦃x y : X⦄ (hs : IsQuasiGeodesicSegmentWith c b s x y)
      (hg : IsGeodesicSegment g x y) :
      hausdorffDist s g < R + 1 ∧ hausdorffEDist s g ≠ ⊤ := by
    obtain ⟨γ, t, t', hγ, rfl⟩ := hs
    refine ⟨(hR hγ hg).trans_lt (lt_add_one R), hausdorffEDist_ne_top_of_nonempty_of_bounded
      ⟨x, t, Set.left_mem_Icc.2 hγ.le, hγ.apply_left⟩ ⟨x, hg.left_mem⟩
      ((isBounded_closedBall (x := x) (r := c * (t' - t) + b)).subset ?_)
      hg.isCompact.isBounded⟩
    rintro _ ⟨σ, hσ, rfl⟩
    have h1 := hγ.dist_le σ hσ t (Set.left_mem_Icc.2 hγ.le)
    rw [hγ.apply_left, abs_of_nonneg (sub_nonneg.2 hσ.1)] at h1
    rw [mem_closedBall]
    exact h1.trans (by gcongr; exact hσ.2)
  -- A point of the first quasi-geodesic side is near the geodesic side with the same endpoints,
  -- which is `δ`-slim, and a point of another geodesic side is near a quasi-geodesic side.
  refine ⟨2 * (R + 1) + δ, fun x y z s₁ s₂ s₃ h₁ h₂ h₃ p hp ↦ ?_⟩
  obtain ⟨g₁, hg₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  obtain ⟨g₂, hg₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment y z
  obtain ⟨g₃, hg₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment z x
  obtain ⟨q₁, hq₁, hpq₁⟩ :=
    exists_dist_lt_of_hausdorffDist_lt hp (hnear h₁ hg₁).1 (hnear h₁ hg₁).2
  obtain ⟨q₂, hq₂, hq₁₂⟩ := h hg₁ hg₂ hg₃ q₁ hq₁
  obtain ⟨q, hq, hq₂q⟩ : ∃ q ∈ s₂ ∪ s₃, dist q q₂ < R + 1 := by
    rcases hq₂ with hq₂ | hq₂
    · obtain ⟨q, hq, hd⟩ :=
        exists_dist_lt_of_hausdorffDist_lt' hq₂ (hnear h₂ hg₂).1 (hnear h₂ hg₂).2
      exact ⟨q, Or.inl hq, hd⟩
    · obtain ⟨q, hq, hd⟩ :=
        exists_dist_lt_of_hausdorffDist_lt' hq₂ (hnear h₃ hg₃).1 (hnear h₃ hg₃).2
      exact ⟨q, Or.inr hq, hd⟩
  refine ⟨q, hq, ?_⟩
  linarith [dist_triangle4 p q₁ q₂ q, dist_comm q q₂]

/-- A geodesic space with a quasi-isometric embedding into a geodesic space with `δ`-slim triangles
has `δ'`-slim triangles for some `δ'`.

[M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*][bridson1999],
Theorem III.H.1.9; [C. Löh, *Geometric Group Theory*][loeh2017], Corollary 7.2.13. -/
theorem IsQuasiIsometricEmbedding.exists_hasSlimTrianglesWith {f : X → Y}
    (hf : IsQuasiIsometricEmbedding f) [IsGeodesicSpace X] [IsGeodesicSpace Y]
    (h : HasSlimTrianglesWith Y δ) : ∃ δ', HasSlimTrianglesWith X δ' :=
  have : IsQuasiHyperbolic Y := isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith.2 ⟨δ, h⟩
  isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith.1 hf.isQuasiHyperbolic

end Metric
