/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

public import Coarse.Combinatorics.SimpleGraph.Ends.NumEnds
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.LinearAlgebra.Quotient.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Almost constant functions and the number of ends

A function on the vertices of a graph is almost constant if it changes across only finitely many
edges. On a connected locally finite graph with `n` ends, the almost constant functions modulo the
finitely supported functions form a space of dimension `n`.

## Main definitions

* `SimpleGraph.almostConst G k`: the functions `V → k` that change across finitely many edges.

## Main statements

* `SimpleGraph.finrank_almostConst_quotient`: almost constant functions modulo finitely supported
  ones form a space whose dimension is the number of ends.

## Implementation notes

The finitely supported functions are the range of `Finsupp.lcoeFun`. The quotient is Geoghegan's
cohomology of the end in degree `0`.

## References

* [R. Geoghegan, *Topological Methods in Group Theory*][geoghegan2008], Sections 12.2 and 13.4

## Tags

almost constant function, almost invariant set, ends of a graph, cohomology of the end
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

variable (k : Type*) [Field k]

/-- The **almost constant** functions on the vertices of a graph: the functions `V → k` that take
different values at the two ends of only finitely many edges. -/
def almostConst : Submodule k (V → k) where
  carrier := {f | {p : V × V | G.Adj p.1 p.2 ∧ f p.1 ≠ f p.2}.Finite}
  add_mem' {f g} hf hg := (hf.union hg).subset fun p ⟨hp, hfg⟩ ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at h
    exact hfg (by simp [h.1 hp, h.2 hp])
  zero_mem' := by simp
  smul_mem' c {f} hf := hf.subset fun p ⟨hp, hcf⟩ ↦ ⟨hp, fun h ↦ hcf (by simp [h])⟩

/-- In a locally finite graph, finitely many edges have an endpoint in a given finite set. -/
private lemma finite_adj_endpoint_mem [G.LocallyFinite] {K : Set V} (hK : K.Finite) :
    {p : V × V | G.Adj p.1 p.2 ∧ (p.1 ∈ K ∨ p.2 ∈ K)}.Finite := by
  refine ((hK.biUnion fun u _ ↦ (Set.finite_singleton u).prod (G.neighborSet u).toFinite).union
    (hK.biUnion fun u _ ↦ ((G.neighborSet u).toFinite).prod (Set.finite_singleton u))).subset ?_
  rintro ⟨u, v⟩ ⟨huv, hu | hv⟩
  · exact Or.inl (Set.mem_biUnion hu ⟨rfl, huv⟩)
  · exact Or.inr (Set.mem_biUnion hv ⟨huv.symm, rfl⟩)

/-- The indicator function of a component of the complement of a finite set is almost
constant. -/
private lemma indicator_mem_almostConst [G.LocallyFinite] {K : Set V} (hK : K.Finite)
    (C : G.ComponentCompl K) : (C : Set V).indicator (fun _ ↦ (1 : k)) ∈ G.almostConst k := by
  refine (G.finite_adj_endpoint_mem hK).subset ?_
  rintro ⟨u, v⟩ ⟨huv, hne⟩
  refine ⟨huv, ?_⟩
  by_contra! h
  have hiff : u ∈ C ↔ v ∈ C :=
    ⟨fun hu ↦ ComponentCompl.mem_of_adj u v hu h.2 huv,
      fun hv ↦ ComponentCompl.mem_of_adj v u hv h.1 huv.symm⟩
  classical exact hne (by simp only [Set.indicator_apply, SetLike.mem_coe, hiff])

/-- An almost constant function is constant, up to finitely many vertices, on each infinite
component of the complement of a finite set that realises the number of ends. -/
private lemma exists_eventually_eq [G.LocallyFinite] [Fact G.Preconnected] {n : ℕ}
    {K₀ : Finset V}
    (hK₀ : ENat.card {C : G.ComponentCompl (K₀ : Set V) // (C : Set V).Infinite} = n)
    (hle : ∀ L : Finset V,
      ENat.card {C : G.ComponentCompl (L : Set V) // (C : Set V).Infinite} ≤ n)
    {f : V → k} (hf : f ∈ G.almostConst k) (C : G.ComponentCompl (K₀ : Set V))
    (hC : (C : Set V).Infinite) :
    ∃ c : k, {v | v ∈ C ∧ f v ≠ c}.Finite := by
  classical
  -- `L` adds to `K₀` the endpoints of the edges across which `f` changes
  have hE : {p : V × V | G.Adj p.1 p.2 ∧ f p.1 ≠ f p.2}.Finite := hf
  let L : Finset V := K₀ ∪ (hE.image Prod.fst).toFinset ∪ (hE.image Prod.snd).toFinset
  have hKL : (K₀ : Set V) ⊆ L := fun v hv ↦ by simp [L, Finset.mem_coe.1 hv]
  have hconst : ∀ ⦃u v⦄, G.Adj u v → u ∉ (L : Set V) → f u = f v := by
    intro u v huv hu
    by_contra hne
    exact hu (by simp only [L, Finset.coe_union, Set.Finite.coe_toFinset]
                 exact Or.inl (Or.inr ⟨(u, v), ⟨huv, hne⟩, rfl⟩))
  -- `f` is constant on each component of the complement of `L`
  let g := ComponentCompl.lift (G := G) (K := (L : Set V)) (fun v _ ↦ f v)
    fun v _ hv _ hvw ↦ hconst hvw hv
  have hcomp : ∀ D : G.ComponentCompl (L : Set V), ∀ u ∈ D, ∀ v ∈ D, f u = f v := by
    rintro D u ⟨hu, rfl⟩ v ⟨hv, hD⟩
    calc f u = g (G.componentComplMk hu) := rfl
      _ = g (G.componentComplMk hv) := by rw [hD]
      _ = f v := rfl
  -- Each infinite component of the complement of `K₀` contains exactly one infinite component
  -- of the complement of `L`
  let φ : {D : G.ComponentCompl (L : Set V) // (D : Set V).Infinite} →
      {C : G.ComponentCompl (K₀ : Set V) // (C : Set V).Infinite} :=
    fun D ↦ ⟨D.val.hom hKL, D.val.hom_infinite hKL D.property⟩
  have hsurj : φ.Surjective := fun C ↦
    let ⟨D, hD, hDC⟩ := G.exists_infinite_hom_eq hKL C.val C.property
    ⟨⟨D, hD⟩, Subtype.ext hDC⟩
  have hcard := hle L
  rw [ENat.card_eq_coe_natCard, ← hK₀, ENat.card_eq_coe_natCard, Nat.cast_le] at hcard
  have hinj := (hsurj.bijective_of_nat_card_le hcard).1
  obtain ⟨D₀, hD₀⟩ := hsurj ⟨C, hC⟩
  obtain ⟨d₀, hd₀⟩ := D₀.val.nonempty
  -- Off `L`, the vertices of `C` where `f` differs from `f d₀` lie in finite components
  refine ⟨f d₀, (L.finite_toSet.union (Set.finite_iUnion fun D : G.ComponentCompl (L : Set V) ↦
    Set.finite_iUnion fun hD : (D : Set V).Finite ↦ hD)).subset ?_⟩
  rintro v ⟨hvC, hv⟩
  by_cases hvL : v ∈ (L : Set V)
  · exact Or.inl hvL
  refine Or.inr (Set.mem_iUnion₂.2 ⟨G.componentComplMk hvL, ?_, G.componentComplMk_mem hvL⟩)
  by_contra hinf
  have hD : (⟨G.componentComplMk hvL, hinf⟩ : {D : G.ComponentCompl (L : Set V) //
      (D : Set V).Infinite}) = D₀ := hinj <| by
    rw [hD₀]
    exact Subtype.ext ((ComponentCompl.hom_eq_iff_not_disjoint _ hKL _).2
      (Set.not_disjoint_iff.2 ⟨v, G.componentComplMk_mem hvL, hvC⟩))
  have hvD₀ : v ∈ D₀.val := by rw [← hD]; exact G.componentComplMk_mem hvL
  exact hv (hcomp D₀.val v hvD₀ d₀ hd₀)

/-- On a connected locally finite graph with `n` ends, the almost constant functions modulo the
finitely supported functions form a space of dimension `n`. This quotient is Geoghegan's
cohomology of the end in degree `0`.

[R. Geoghegan, *Topological Methods in Group Theory*][geoghegan2008], Proposition 13.4.11. -/
theorem finrank_almostConst_quotient [G.LocallyFinite] (hG : G.Connected) {n : ℕ}
    (hn : G.numEnds = n) :
    Module.finrank k (G.almostConst k ⧸
      (LinearMap.range (Finsupp.lcoeFun : (V →₀ k) →ₗ[k] V → k)).comap
        (G.almostConst k).subtype) = n := by
  classical
  have : Fact G.Preconnected := ⟨hG.preconnected⟩
  -- The supremum defining `numEnds` is attained at some finite set `K₀`
  have hle : ∀ L : Finset V,
      ENat.card {C : G.ComponentCompl (L : Set V) // (C : Set V).Infinite} ≤ n := fun L ↦
    hn ▸ le_iSup (fun K : Finset V ↦
      ENat.card {C : G.ComponentCompl (K : Set V) // (C : Set V).Infinite}) L
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : Finset V,
      ENat.card {C : G.ComponentCompl (K₀ : Set V) // (C : Set V).Infinite} = n := by
    by_contra! h
    cases n with
    | zero => exact h ∅ (nonpos_iff_eq_zero.1 (by simpa using hle ∅))
    | succ m =>
      have hm : G.numEnds ≤ m := iSup_le fun K ↦
        Order.le_of_lt_add_one (by simpa using (hle K).lt_of_ne (h K))
      rw [hn, Nat.cast_le] at hm
      omega
  set ι := {C : G.ComponentCompl (K₀ : Set V) // (C : Set V).Infinite}
  have : Fintype ι := Fintype.ofFinite ι
  have hι : Fintype.card ι = n := by
    rw [ENat.card_eq_coe_natCard, Nat.cast_inj, Nat.card_eq_fintype_card] at hK₀
    exact hK₀
  -- `ψ c` takes the value `c C` on each infinite component `C` of the complement of `K₀`
  let ψ : (ι → k) →ₗ[k] G.almostConst k := LinearMap.codRestrict (G.almostConst k)
    (Fintype.linearCombination k fun C : ι ↦ (C.val : Set V).indicator fun _ ↦ (1 : k))
    fun c ↦ by
      rw [Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ fun C _ ↦
        Submodule.smul_mem _ _ (G.indicator_mem_almostConst k K₀.finite_toSet C.val)
  have hψ : ∀ c (C : ι) v, v ∈ C.val → (ψ c : V → k) v = c C := by
    intro c C v hv
    simp only [ψ, LinearMap.codRestrict_apply, Fintype.linearCombination_apply,
      Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single C]
    · simp [Set.indicator_of_mem (show v ∈ (C.val : Set V) from hv)]
    · intro D _ hDC
      rw [Set.indicator_of_notMem, smul_zero]
      exact Set.disjoint_right.1
        (ComponentCompl.pairwise_disjoint fun h ↦ hDC (Subtype.ext h)) hv
    · simp
  -- `ψ` followed by the quotient map is bijective
  let Φ := (Submodule.mkQ ((LinearMap.range (Finsupp.lcoeFun : (V →₀ k) →ₗ[k] V → k)).comap
    (G.almostConst k).subtype)).comp ψ
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun c hc ↦ ?_
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap] at hc
    obtain ⟨g, hg⟩ := hc
    funext C
    by_contra hne
    refine C.property (g.support.finite_toSet.subset fun v hv ↦ ?_)
    rw [Finset.mem_coe, Finsupp.mem_support_iff, ← Finsupp.lcoeFun_apply (R := k), hg]
    exact (hψ c C v hv).trans_ne hne
  have hsurj : Function.Surjective Φ := by
    intro x
    obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    choose c hc using fun C : ι ↦ G.exists_eventually_eq k hK₀ hle hf C.val C.property
    refine ⟨c, ?_⟩
    have hfin : (Function.support fun v ↦ (ψ c : V → k) v - f v).Finite := by
      refine (K₀.finite_toSet.union ((Set.finite_iUnion fun D : G.ComponentCompl (K₀ : Set V) ↦
        Set.finite_iUnion fun hD : (D : Set V).Finite ↦ hD).union
        (Set.finite_iUnion fun C : ι ↦ hc C))).subset fun v hv ↦ ?_
      by_cases hvK : v ∈ (K₀ : Set V)
      · exact Or.inl hvK
      by_cases hD : (G.componentComplMk hvK : Set V).Finite
      · exact Or.inr (Or.inl (Set.mem_iUnion₂.2 ⟨_, hD, G.componentComplMk_mem hvK⟩))
      refine Or.inr (Or.inr (Set.mem_iUnion.2 ⟨⟨_, hD⟩, G.componentComplMk_mem hvK, ?_⟩))
      rw [← hψ c ⟨_, hD⟩ v (G.componentComplMk_mem hvK)]
      exact fun h ↦ hv (sub_eq_zero.2 h.symm)
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap]
    exact ⟨Finsupp.ofSupportFinite _ hfin, by
      rw [Finsupp.lcoeFun_apply, Finsupp.ofSupportFinite_coe]; rfl⟩
  rw [← (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).finrank_eq,
    Module.finrank_fintype_fun_eq_card, hι]

end SimpleGraph
