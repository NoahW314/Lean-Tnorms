/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.PrincipleOfCharity.Luk
import Tnorms.PrincipleOfCharity.ConverseTietze
import Tnorms.PrincipleOfCharity.ConverseUnitInterval

/-!
TODOs:
  * General proof cleanup
  * File docstring
-/

variable {M : Type*} [CompleteLinearOrder M] [DenselyOrdered M] [UniformSpace M] [Tnorm M]
  [IsFuzzyLogic M]
variable {X : Type*} [UniformSpace X]


omit [DenselyOrdered M] in
theorem charitableOn_of_discreteUniformity [DiscreteUniformity X] : IsCharitableOn X M := by
  intro f _ p hp
  use SetRel.id
  simp [DiscreteUniformity.eq_principal_setRelId, PC_Imp]
  intro q x y
  split_ifs
  · rename_i hxy
    simp_all [LImp_self]
    grind
  · rename_i hxy
    grind

lemma notCharitableOn_of_noZeroDivisors_seq [Nontrivial M]
    (hM : NoZeroDivisors M) (x y : ℕ → X) (hxy : ∀ U ∈ uniformity X, ∃ N : ℕ, ∀ n ≥ N, (x n, y n) ∈ U)
    (hf : ∀ q : M, ∀ p : ℕ → M, Filter.Tendsto p Filter.atTop (nhds q) → ∃ f : X → M,
    UniformContinuous f ∧ (∀ n, f (x n) = p n) ∧ (∀ n, f (y n) = q)) : ¬ IsCharitableOn X M := by
  obtain ⟨p, hap, hp, hpt⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' M)
  obtain ⟨f, hf, hfx, hfy⟩ := hf 0 p hpt
  unfold IsCharitableOn
  push Not
  use f
  constructor
  · exact hf
  simp [PrincipleOfCharityAlmostTrue, PC_Imp]
  obtain ⟨r, hr0, hr1⟩ := exists_between (zero_lt_one' M)
  use r
  simp only [hr1, true_and]
  intro U hU
  obtain ⟨n, hn⟩ := hxy U hU
  specialize hn n (by rfl)
  use x n; use y n
  simp only [hn, ↓reduceIte, hfx n, hfy n, LImp_lt_iff_lt_mul, pos_iff_ne_zero', ne_eq, mul_eq_zero,
    not_or]
  specialize hp n
  rw [Set.mem_Ioo] at hp
  simp_rw [← ne_eq, ← pos_iff_ne_zero', hp.1, hr0, true_and]


lemma notCharitableOn_of_nontrivialIdempotent_seq [Nontrivial M]
    (hM : ¬ NoNontrivialIdempotents M) (x y : ℕ → X)
    (hxy : ∀ U ∈ uniformity X, ∃ N : ℕ, ∀ n ≥ N, (x n, y n) ∈ U)
    (hf : ∀ q : M, ∀ p : ℕ → M, Filter.Tendsto p Filter.atTop (nhds q) → ∃ f : X → M,
    UniformContinuous f ∧ (∀ n, f (x n) = p n) ∧ (∀ n, f (y n) = q)) : ¬ IsCharitableOn X M := by
  simp [noNontrivialIdempotents_iff] at hM
  obtain ⟨q, hq, hq0, hq1⟩ := hM
  rw [← ne_eq, ← pos_iff_ne_zero'] at hq0
  obtain ⟨p, hap, hp, hpt⟩ := exists_seq_strictMono_tendsto' hq0
  obtain ⟨f, hf, hfx, hfy⟩ := hf q p hpt
  simp [IsCharitableOn, PrincipleOfCharityAlmostTrue, PC_Imp]
  use f
  simp [hf]
  use q
  constructor
  · grind [le_one q]
  intro U hU
  obtain ⟨V, hV, hVs, hVU⟩ := comp_symm_mem_uniformity_sets hU
  obtain ⟨n, hn⟩ := hxy V hV
  specialize hn n (by rfl)
  use y n; use x n
  apply SetRel.symm at hn
  have hn' : (y n, x n) ∈ U := by grind [refl_mem_uniformity, SetRel.mem_comp]
  simp [hn', LImp_lt_iff_lt_mul, hfy n, hq, hfx n]
  specialize hp n
  rw [Set.mem_Ioo] at hp
  exact hp.2

omit [DenselyOrdered M] in
lemma notCharitableOn_of_nonArchimedean_seq [Nontrivial M]
    (hM : NoNontrivialIdempotents M) (harch : ¬MulArchimedeanDualWithZero M) (x y : ℕ → X)
    (hxy : ∀ U ∈ uniformity X, ∃ N : ℕ, ∀ n ≥ N, (x n, y n) ∈ U)
    (hf : ∀ q : M, ∀ p : ℕ → M, Filter.Tendsto p Filter.atTop (nhds q) → ∃ f : X → M,
    UniformContinuous f ∧ (∀ n, f (x n) = p n) ∧ (∀ n, f (y n) = q)) : ¬ IsCharitableOn X M := by
  rw [mulArchimedeanDualWithZero_iff] at harch
  push Not at harch
  obtain ⟨r, p, hr0, hp1, hpr⟩ := harch
  let A := Set.range (fun n : ℕ ↦ p ^ n)
  let q := sInf A
  have hqA : q ∉ A := by
    contrapose! hM
    rw [noNontrivialIdempotents_iff]
    push Not
    use q
    simp [A] at hM
    obtain ⟨n, hn⟩ := hM
    constructor
    · refine le_antisymm (mul_le_left q q) ?_
      conv => rhs; rw [← hn, ← pow_add]
      exact sInf_le (by simp [A])
    · constructor
      · refine ne_of_gt ?_
        refine lt_of_lt_of_le hr0 ?_
        rw [← hn]
        exact hpr n
      · refine ne_of_lt ?_
        refine lt_of_le_of_lt ?_ hp1
        refine sInf_le ?_
        simp [A]
        use 1
        simp
  have hqp : ∀ n, q < p ^ n := by
    contrapose! hqA
    obtain ⟨n, hn⟩ := hqA
    simp only [Set.mem_range, A]
    use n
    exact le_antisymm hn <| sInf_le (by simp [A])
  have hqp' : Filter.Tendsto (fun n ↦ p ^ n) Filter.atTop (nhds q) := by
    simp [tendsto_order]
    constructor
    · intro q' hqq'
      use 0
      intro n _
      refine lt_of_lt_of_le hqq' ?_
      exact sInf_le (by simp [A])
    · intro q' hqq'
      rw [sInf_lt_iff] at hqq'
      obtain ⟨p', hpA, hpq⟩ := hqq'
      simp [A] at hpA
      obtain ⟨n, hn⟩ := hpA
      use n
      intro k hnk
      refine lt_of_le_of_lt ?_ hpq
      rw [← hn]
      exact pow_right_anti₀ (nonneg p) (le_one p) hnk
  obtain ⟨f, hf, hfx, hfy⟩ := hf q (fun n ↦ p ^ n) hqp'
  simp [IsCharitableOn]
  use f
  simp [hf, PrincipleOfCharityAlmostTrue, PC_Imp]
  use p
  constructor
  · exact hp1
  intro U hU
  obtain ⟨n, hn⟩ := hxy U hU
  specialize hn n (by rfl)
  use x n; use y n
  simp [hn, LImp_lt_iff_lt_mul, hfx n, hfy n, ← pow_succ']
  exact hqp (n + 1)

theorem charitable_iff_nilpotent_of_match_fun
    (h : ∃ x y : ℕ → X, (∀ U ∈ uniformity X, ∃ N : ℕ, ∀ n ≥ N, (x n, y n) ∈ U) ∧
    ∀ q : M, ∀ p : ℕ → M, Filter.Tendsto p Filter.atTop (nhds q) → ∃ f : X → M,
    UniformContinuous f ∧ (∀ n, f (x n) = p n) ∧ (∀ n, f (y n) = q)) :
    IsCharitableOn X M ↔ Nilpotent M := by
  by_cases! hM : Subsingleton M
  · simp [charitableOn_of_subsingleton]
    exact inferInstance
  constructor
  · obtain ⟨x, y, hxy, hf⟩ := h
    contrapose!
    intro hN
    by_cases! hnzd : NoZeroDivisors M
    · exact notCharitableOn_of_noZeroDivisors_seq hnzd x y hxy hf
    by_cases! hntid : ¬ NoNontrivialIdempotents M
    · exact notCharitableOn_of_nontrivialIdempotent_seq hntid x y hxy hf
    have hm : ¬MulArchimedeanDualWithZero M := by
      contrapose! hN
      exact nilpt_of_noZeroDivisors M hnzd
    exact notCharitableOn_of_nonArchimedean_seq hntid hm x y hxy hf
  · intro hn
    exact charitableOn_of_nilpotent



variable {X : Type*} [MetricSpace X]

open Classical in
lemma exists_match_fun_of_no_accPt_tietze {M : Type*} [UniformSpace M]
    (hd : ¬ DiscreteUniformity X) (h : ∀ x, ¬ AccPt x (⊤ : Filter X)) :
    ∃ x y : ℕ → X, (∀ U ∈ uniformity X, ∃ N : ℕ, ∀ n ≥ N, (x n, y n) ∈ U) ∧
    ∀ q : M, ∀ p : ℕ → M, Filter.Tendsto p Filter.atTop (nhds q) → ∃ f : X → M,
    UniformContinuous f ∧ (∀ n, f (x n) = p n) ∧ (∀ n, f (y n) = q) := by
  obtain ⟨x, y, ht, hd, hxi⟩ := exists_inj_djsoint_seqs_dist_tendsto_zero hd h
  use x, y
  constructor
  · simp [Filter.tendsto_iff_forall_eventually_mem] at ht
    intro U hU
    rw [Metric.mem_uniformity_dist] at hU
    obtain ⟨ε, hε, hU⟩ := hU
    specialize ht (Metric.ball 0 ε) <| Metric.ball_mem_nhds 0 hε
    obtain ⟨N, hN⟩ := ht
    use N
    intro n hn
    specialize hN n hn
    simp at hN
    exact hU hN
  · intro q p hpq
    let f : X → M := (fun z ↦ if hn : ∃ n, z = x n then p (Classical.choose hn) else q)
    use f
    constructor
    · have hf : Filter.Tendsto f (Filter.cocompact X) (nhds q) := by
        intro U hU
        simp [Filter.mem_cocompact]
        simp [Filter.tendsto_iff_forall_eventually_mem] at hpq
        specialize hpq U hU
        obtain ⟨N, hN⟩ := hpq
        use {x n | n < N}
        constructor
        · refine Set.Finite.isCompact ?_
          refine Set.Finite.image _ ?_
          simp
          refine Set.finite_iff_bddAbove.mpr ?_
          rw [bddAbove_def]
          use N
          intro y
          exact fun a ↦ Nat.le_of_succ_le a
        · intro z hz
          by_cases! hn : ∃ n, z = x n
          · grind
          · grind [mem_of_mem_nhds]
      refine Continuous.uniformContinuous_of_tendsto_cocompact ?_ hf
      rw [continuous_iff_continuousAt]
      intro x
      exact continuousAt_of_not_accPt_top (h x)
    · constructor
      · intro n
        simp [f]
        have hn : ∃ m, x n = x m := by use n
        suffices n = Classical.choose hn by rw [← this]
        have hm := Classical.choose_spec hn
        exact hxi hm
      · intro n
        simp [f]
        intro m
        rw [Set.disjoint_range_iff] at hd
        grind

theorem charitable_iff_nilpotent_of_noAccPt (hd : ¬ DiscreteUniformity X)
    (hX : ∀ x : X, ¬ AccPt x ⊤) :
    IsCharitableOn X M ↔ Nilpotent M :=
  charitable_iff_nilpotent_of_match_fun <| exists_match_fun_of_no_accPt_tietze hd hX



theorem charitable_iff_nilpotent_of_unitInterval (hd : ¬ DiscreteUniformity X)
    (e : M ≃ᵤ unitInterval) : IsCharitableOn X M ↔ Nilpotent M := by
  by_cases! hX : ∃ x : X, AccPt x ⊤
  · exact charitable_iff_nilpotent_of_match_fun <| exists_match_fun_of_uniformEquiv_unitInterval e hX
  · exact charitable_iff_nilpotent_of_noAccPt hd hX

universe u v

variable {M : Type v} [CompleteLinearOrder M] [DenselyOrdered M] [UniformSpace M]
  [Tnorm M] [IsFuzzyLogic M] [TietzeExtension.{u, v} M]
variable {X : Type u} [MetricSpace X] [WeaklyLocallyCompactSpace X]

theorem charitable_iff_nilpotent_of_tietzeExtension (hd : ¬ DiscreteUniformity X) :
    IsCharitableOn X M ↔ Nilpotent M := by
  by_cases! hX : ∃ x : X, AccPt x ⊤
  · exact charitable_iff_nilpotent_of_match_fun <| exists_match_fun_of_exists_accPt_tietze hX
  · exact charitable_iff_nilpotent_of_match_fun <| exists_match_fun_of_no_accPt_tietze hd hX
