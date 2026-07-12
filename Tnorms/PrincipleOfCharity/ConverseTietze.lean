/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.Util.Mathlib
import Tnorms.Basic.Defs
import Tnorms.Util.Seq

/-!
TODOs:
  * General proof cleanup
  * File docstring
  * Can we resolve the universe issues surrounding TietzeExtension
-/

universe u v

variable {M : Type v} [UniformSpace M]
variable {X : Type u} [MetricSpace X] [WeaklyLocallyCompactSpace X]


lemma isClosed_seq_of_tendsto {X : Type*} [TopologicalSpace X] [T2Space X] {x : ℕ → X} {y : X}
    (h : Filter.Tendsto x Filter.atTop (nhds y)) : IsClosed (insert y (Set.range x)) := by
  refine IsCompact.isClosed ?_
  exact Filter.Tendsto.isCompact_insert_range h


lemma exists_subseq_of_infinite_indices {X : Type*} (x : ℕ → X) {A : Set ℕ}
    (h : A.Infinite) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ x '' A = Set.range (x ∘ φ) := by
  have hA : Infinite A := Set.infinite_coe_iff.mpr h
  use Subtype.val ∘ (Nat.Subtype.orderIsoOfNat A)
  constructor
  · refine StrictMono.comp ?_ ?_
    · exact Subtype.strictMono_coe _
    · refine Monotone.strictMono_of_injective ?_ ?_
      · exact OrderIso.monotone _
      · exact Equiv.injective (Nat.Subtype.orderIsoOfNat A).toEquiv
  · ext y
    simp
    constructor
    · intro  ⟨a, ha, haxy⟩
      obtain ⟨n, hn⟩ := (OrderIso.surjective (Nat.Subtype.orderIsoOfNat A)) ⟨a, ha⟩
      use n
      simp [hn, haxy]
    · grind

lemma continuousOn_seq_of_tendsto {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [T2Space X] {s : Set X} {g : s → M} {x : ℕ → s} {y : s} {p : ℕ → M} {q : M}
    (hxt : Filter.Tendsto x Filter.atTop (nhds y)) (hx : ∀ n, x n ≠ y)
    (hpt : Filter.Tendsto p Filter.atTop (nhds q))
    (hgx : ∀ n, g (x n)  = p n) (hgy : g y = q) :
    ContinuousOn g ({y} ∪ Set.range x) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  by_cases! hqt : q ∈ t
  · let A := {i : ℕ | p i ∈ t}
    use {y} ∪ (x '' A)
    constructor
    · by_cases! hA : A.Finite
      · refine Set.Finite.isClosed ?_
        exact Set.Finite.union (Set.finite_singleton y) <| Set.Finite.image x hA
      · obtain ⟨φ, hφ, hxA⟩ := exists_subseq_of_infinite_indices x hA
        rw [hxA]
        have hxt' := Filter.Tendsto.comp hxt <| StrictMono.tendsto_atTop hφ
        exact isClosed_seq_of_tendsto hxt'
    · grind
  · have hyt : y ∉ g⁻¹' t := by grind
    obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, p n ∉ t := by
      rw [tendsto_atTop_nhds] at hpt
      exact hpt tᶜ hqt IsClosed.isOpen_compl
    use x '' {i : ℕ | x i ∈ g⁻¹' t}
    constructor
    · refine Set.Finite.isClosed ?_
      refine Set.Finite.subset (Set.toFinite (x '' {i | i < N})) ?_
      grind
    · ext z
      simp
      intro hz
      rcases hz with hz | hz
      · simp at hyt
        subst hz
        simp [hyt, hx]
      · grind

lemma exists_open_containing_seq_with_compact_closure {x : ℕ → X} {y : X}
    (h : Filter.Tendsto x Filter.atTop (nhds y)) :
    ∃ U, y ∈ U ∧ Set.range x ⊆ U ∧ IsOpen U ∧ IsCompact (closure U) := by
  suffices ∃ K, IsCompact K ∧ ({y} ∪ Set.range x) ⊆ K by
    obtain ⟨K, hK, hxyK⟩ := this
    obtain ⟨U, hU, hKU, _, hcU⟩ := exists_open_between_and_isCompact_closure hK
        isOpen_univ (Set.subset_univ K)
    use U
    grind
  obtain ⟨K', hK', hKy'⟩ := exists_compact_mem_nhds y
  rw [Filter.tendsto_def] at h
  specialize h K' hKy'
  simp at h
  obtain ⟨N, hN⟩ := h
  let f : Fin N → Set X := fun ⟨n, hn⟩ ↦ Classical.choose (exists_compact_mem_nhds (x n))
  use K' ∪ (⋃ n : Fin N, f n)
  constructor
  · refine IsCompact.union hK' ?_
    refine isCompact_iUnion ?_
    intro n
    exact (Classical.choose_spec (exists_compact_mem_nhds (x n.1))).1
  · rw [Set.union_subset_iff]
    constructor
    · simp [mem_of_mem_nhds hKy']
    intro z
    simp
    intro n hn
    subst hn
    by_cases! hn : n < N
    · right
      use ⟨n, hn⟩
      have hf := Classical.choose_spec (exists_compact_mem_nhds (x n))
      simp [f, mem_of_mem_nhds hf.2]
    · left
      exact hN n hn

lemma exists_match_fun_of_exists_accPt_tietze [TietzeExtension.{u, v} M]
    (h : ∃ x, AccPt x (⊤ : Filter X)) :
    ∃ x y : ℕ → X, (∀ U ∈ uniformity X, ∃ N : ℕ, ∀ n ≥ N, (x n, y n) ∈ U) ∧
    ∀ q : M, ∀ p : ℕ → M, Filter.Tendsto p Filter.atTop (nhds q) → ∃ f : X → M,
    UniformContinuous f ∧ (∀ n, f (x n) = p n) ∧ (∀ n, f (y n) = q) := by
  obtain ⟨y, hy⟩ := h
  rw [← Filter.principal_univ, accPt_principal_iff_clusterPt,
    ← mem_closure_iff_clusterPt, mem_closure_iff_seq_limit] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hx
  obtain ⟨φ, hφ, hda⟩ := refine_seq_uniformity x y hxy hx
  have hxy' : Filter.Tendsto (x ∘ φ) Filter.atTop (nhds y) :=
    Filter.Tendsto.comp hxy <| StrictMono.tendsto_atTop hφ
  use x ∘ φ; use (fun n ↦ y)
  constructor
  · intro U hU
    simp [Filter.tendsto_iff_forall_eventually_mem] at hxy'
    obtain ⟨V, hV, hVs, hVU⟩ := comp_symm_mem_uniformity_sets hU
    specialize hxy' (UniformSpace.ball y V) <| UniformSpace.ball_mem_nhds y hV
    obtain ⟨N, hN⟩ := hxy'
    use N
    intro n hn
    specialize hN n hn
    simp [UniformSpace.ball_eq_of_symmetry] at hN
    grind [refl_mem_uniformity, SetRel.mem_comp]
  · intro q p hpt
    obtain ⟨U, hyU, hxU, hU, hcU⟩ := exists_open_containing_seq_with_compact_closure hxy'
    let D := {y} ∪ Set.range (x ∘ φ) ∪ Uᶜ
    have hcxy : IsClosed ({y} ∪ Set.range (x ∘ φ)) := isClosed_seq_of_tendsto hxy'
    have hcmb : IsClosed Uᶜ := by
      rw [isClosed_compl_iff]
      exact hU
    have hD : IsClosed D := IsClosed.union hcxy hcmb
    classical let g : D → M := fun a ↦ if a = y then q else
      if hn : ∃ n, a = x (φ n) then p (Classical.choose hn) else q
    have hgy : g ⟨y, by grind⟩ = q := by simp [g]
    have hgx : ∀ n, g ⟨x (φ n), by grind⟩ = p n := by
      intro n
      specialize hx (φ n)
      have hn : ∃ m, x (φ n) = (⟨x (φ m), by grind⟩ : D) := by use n
      simp [g, hx, hn]
      suffices n = Classical.choose hn by
        rw [← this]
      have hn' := Classical.choose_spec hn
      simp at hn'
      apply_fun (fun z ↦ dist z y) at hn'
      exact StrictAnti.injective hda hn'
    have hg : Continuous g := by
      let y' : D := ⟨y, by grind⟩
      let x' : ℕ → D := fun n ↦ ⟨x (φ n), by simp [D]⟩
      let B' := Uᶜ
      let i : B' → D := fun ⟨b, hb⟩ ↦ ⟨b, by
        simp [B'] at hb
        simp [D]
        right; exact hb⟩
      have hxy'' : Filter.Tendsto x' Filter.atTop (nhds y') := by
        rw [tendsto_subtype_rng]
        exact hxy'
      have hu : (Set.univ : Set D) = {y'} ∪ Set.range x' ∪ Set.range i := by
        ext ⟨z, hz⟩
        simp [D] at hz
        simp [y', x', i, B']
        exact hz
      rw [← continuousOn_univ, hu, continuousOn_union_iff_of_isClosed]
      constructor
      · exact continuousOn_seq_of_tendsto hxy'' (by grind) hpt hgx hgy
      · suffices Set.EqOn g (fun w ↦ q) (Set.range i) by
          rw [continuousOn_congr this]
          exact continuousOn_const
        intro z
        simp [g, i, B']
        grind
      · have hsv := IsClosed.isClosedEmbedding_subtypeVal hD
        rw [Topology.IsClosedEmbedding.isClosed_iff_image_isClosed hsv]
        suffices Subtype.val '' ({y'} ∪ Set.range x') = {y} ∪ Set.range (x ∘ φ) by
          rw [this]
          exact hcxy
        ext z
        simp [y', x']
        grind
      · have hsv := IsClosed.isClosedEmbedding_subtypeVal hD
        rw [Topology.IsClosedEmbedding.isClosed_iff_image_isClosed hsv]
        suffices Subtype.val '' Set.range i = Uᶜ by
          rw [this]
          exact hcmb
        ext z
        simp [B', i, D]
        intro hdz
        right
        exact hdz
    obtain ⟨f, hfg⟩ := ContinuousMap.exists_restrict_eq hD ⟨g, hg⟩
    use f
    constructor
    · suffices Filter.Tendsto ⇑f (Filter.cocompact X) (nhds q) by
        exact Continuous.uniformContinuous_of_tendsto_cocompact f.2 this
      rw [Filter.tendsto_iff_forall_eventually_mem]
      intro s hs
      rw [Filter.Eventually, Filter.mem_cocompact]
      use closure U
      constructor
      · exact hcU
      · intro z
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
        intro hz
        suffices z ∉ U by
          have hzd : z ∈ D := by grind
          rw [← ContinuousMap.restrict_apply_mk _ _ _ hzd, hfg]
          simp [g]
          grind [mem_of_mem_nhds]
        exact notMem_of_notMem_closure hz
    constructor
    · intro n
      suffices (x ∘ φ) n ∈ D by
        rw [← ContinuousMap.restrict_apply_mk _ _ _ this, hfg]
        simp [hgx]
      simp [D]
    · have hy : y ∈ D := by grind
      rw [← ContinuousMap.restrict_apply_mk _ _ _ hy, hfg]
      simp [hgy]
