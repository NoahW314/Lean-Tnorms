/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.Util.Mathlib
import Tnorms.Basic.ContinuousMul
import Tnorms.Basic.Algebra

/-!
TODOs:
  * General proof cleanup
  * File docstring
  * Weaken typeclass assumptions?
-/

lemma eq_one_of_anti_of_tendsto_one {M : Type*} [LinearOrder M] [TopologicalSpace M]
    [CommMonoid M] [OneTop M] [OrderTopology M]
    {x : ℕ → M} (hax : Antitone x) (h : Filter.Tendsto x Filter.atTop (nhds 1)) :
    x = 1 := by
  ext n
  rw [Pi.one_apply]
  exact le_antisymm (le_one (x n)) <| Antitone.le_of_tendsto hax h n

theorem right_cont_one {M : Type*} [LinearOrder M] [TopologicalSpace M] [CommMonoid M]
    [OneTop M] [OrderTopology M] (q : M) (x y : ℕ → M) (hax : Antitone x)
    (hxt : Filter.Tendsto x Filter.atTop (nhds 1)) (hyt : Filter.Tendsto y Filter.atTop (nhds q)) :
    Filter.Tendsto (fun n ↦ (x n) * (y n)) Filter.atTop (nhds q) := by
  simp [eq_one_of_anti_of_tendsto_one hax hxt, hyt]

theorem right_cont_one' {M : Type*} [LinearOrder M] [TopologicalSpace M] [CommMonoid M]
    [OneTop M] [OrderTopology M] (q : M) (x y : ℕ → M) (hax : Antitone x)
    (hxt : Filter.Tendsto x Filter.atTop (nhds 1)) (hyt : Filter.Tendsto y Filter.atTop (nhds q)) :
    Filter.Tendsto (fun n ↦ (y n) * (x n)) Filter.atTop (nhds q) := by
  simp [eq_one_of_anti_of_tendsto_one hax hxt, hyt]

theorem cont_zero {M : Type*} [PartialOrder M] [TopologicalSpace M] [CommMonoidWithZero M]
    [OrderTopology M] [IsOrderedMonoid M] [OneTop M]
    (q : M) (x y : ℕ → M) (hxt : Filter.Tendsto x Filter.atTop (nhds 0))
    (hyt : Filter.Tendsto y Filter.atTop (nhds q)) :
    Filter.Tendsto (fun n ↦ (x n) * (y n)) Filter.atTop (nhds 0) := by
  simp only [tendsto_order, Filter.eventually_atTop, gt_iff_lt] at hxt hyt ⊢
  obtain ⟨hx1, hx2⟩ := hxt
  obtain ⟨hy1, hy2⟩ := hyt
  constructor
  · intro a ha
    grind [nonneg a]
  · intro a ha
    obtain ⟨n, hn⟩ := hx2 a ha
    use n
    intro m hnm
    specialize hn m hnm
    exact lt_of_le_of_lt (mul_le_left _ _) hn

theorem cont_zero' {M : Type*} [PartialOrder M] [TopologicalSpace M] [CommMonoidWithZero M]
    [OrderTopology M] [IsOrderedMonoid M] [OneTop M]
    (q : M) (x y : ℕ → M) (hxt : Filter.Tendsto x Filter.atTop (nhds 0))
    (hyt : Filter.Tendsto y Filter.atTop (nhds q)) :
    Filter.Tendsto (fun n ↦ (y n) * (x n)) Filter.atTop (nhds 0) := by
  suffices (fun n ↦ (y n) * (x n)) = (fun n ↦ (x n) * (y n)) by
    rw [this]
    exact cont_zero _ _ _ hxt hyt
  grind


lemma nonempty_pow_gt {M : Type*} [CommMonoid M] [PartialOrder M] [OneTop M]
    (p q : M) (hq : q ≠ 1) : {n | p ^ n > q}.Nonempty := by
  use 0
  simp
  exact lt_of_le_of_ne (le_one q) hq

lemma bddAbove_pow_gt {M : Type*} [PartialOrder M] [CommMonoidWithZero M] [IsOrderedMonoid M]
    [MulArchimedeanDualWithZero M] [OneTop M]
    (p q : M) (hp : p ≠ 1) (hq : q ≠ 0) : BddAbove {n | p ^ n > q} := by
  obtain ⟨n, hn⟩ := MulArchimedeanDualWithZero.arch (lt_of_le_of_ne' (nonneg q) hq)
    (lt_of_le_of_ne (le_one p) hp)
  rw [bddAbove_def]
  use n
  simp only [gt_iff_lt, Set.mem_setOf_eq]
  intro k hk
  by_contra! hnk
  have hpnk : p ^ k ≤ p ^n := pow_le_pow_right_of_le_one' (le_one p) (le_of_lt hnk)
  grind


lemma pow_sSup_gt_gt {M : Type*} [ConditionallyCompleteLinearOrder M] [CommMonoidWithZero M]
    [IsOrderedMonoid M] [OneTop M] [MulArchimedeanDualWithZero M]
    (p : M) (hp : p ≠ 0) (hp1 : p ≠ 1) (z : ℕ → M) (m : ℕ) (hz : ∀ n, z n ≠ 1) :
    (z m) ^ (sSup {n | (z m) ^ n > p}) > p := by
  suffices (sSup {n | (z m) ^ n > p}) ∈ {n | (z m) ^ n > p} by simp_all
  exact Nat.sSup_mem (nonempty_pow_gt _ _ hp1) (bddAbove_pow_gt _ _ (hz m) hp)

lemma pow_sSup_gt_le {M : Type*} [ConditionallyCompleteLinearOrder M] [CommMonoidWithZero M]
    [IsOrderedMonoid M] [OneTop M] [MulArchimedeanDualWithZero M]
    (p : M) (hp : p ≠ 0) (z : ℕ → M) (m : ℕ) (hz : ∀ n, z n ≠ 1) :
    (z m) ^ (sSup {n | (z m) ^ n > p} + 1) ≤ p := by
  suffices (sSup {n | (z m) ^ n > p}) + 1 ∉ {n | (z m) ^ n > p} by simp_all
  exact notMem_of_csSup_lt (lt_add_one (sSup {n | (z m) ^ n > p})) (bddAbove_pow_gt _ _ (hz m) hp)


theorem mul_lim_le_lim_mul {M : Type*} [LinearOrder M] [CommMonoid M] [TopologicalSpace M]
    [OrderTopology M] [IsOrderedMonoid M]
    {p q a : M} {x y : ℕ → M} (hax : Antitone x) (hay : Antitone y)
    (hx : Filter.Tendsto x Filter.atTop (nhds p)) (hy : Filter.Tendsto y Filter.atTop (nhds q))
    (hmul : Filter.Tendsto (fun n ↦ (x n) * (y n)) Filter.atTop (nhds a)) : p * q ≤ a := by
  by_contra! h
  simp only [tendsto_order, Filter.eventually_atTop, gt_iff_lt] at hmul
  apply And.right at hmul
  obtain ⟨n, hn⟩ := hmul _ h
  specialize hn n (by rfl)
  have hn' := mul_le_mul' (Antitone.le_of_tendsto hax hx n) (Antitone.le_of_tendsto hay hy n)
  grind





theorem rightCont_of_leftCont_arch (M : Type*) [CompleteLinearOrder M]
    [TopologicalSpace M] [DenselyOrdered M] [Tnorm M]
    [IsFuzzyLogic M] [MulArchimedeanDualWithZero M] : RightContinuousMul M := by
  by_cases! hnt : ¬Nontrivial M
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine RightContinuousMul.mk ?_
    intro x y p q hx hy
    simp [Filter.eq_top_of_neBot (nhds _)]

  refine RightContinuousMul.mk ?_
  intro x y p q hax hay hx hy
  by_cases! hp0 : p = 0
  · subst hp0
    rw [zero_mul]
    exact cont_zero _ _ _ hx hy
  by_cases! hp1 : p = 1
  · subst hp1
    rw [one_mul]
    exact right_cont_one _ _ _ hax hx hy
  by_cases! hq0 : q = 0
  · subst hq0
    rw [mul_zero]
    exact cont_zero' _ _ _ hy hx
  by_cases! hq1 : q = 1
  · subst hq1
    rw [mul_one]
    exact right_cont_one' _ _ _ hay hy hx

  by_contra! h
  obtain ⟨z, hmz, hz01, hz⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' M)
  let u : ℕ → ℕ := fun n ↦ sSup {m | (z n) ^ m > p}
  let v : ℕ → ℕ := fun n ↦ sSup {m | (z n) ^ m > q}
  let a := ⨅ n, (x n) * (y n)

  have haz : ∀ n, a * (z n) ^ 2 ≤ (z n) ^ (u n + v n + 2) := by
    intro n
    rw [pow_add, pow_add]
    refine mul_le_mul_left ?_ _
    have ha := tendsto_atTop_iInf (Antitone.mul' hax hay)
    simp only [tendsto_order, Filter.eventually_atTop, gt_iff_lt] at hx hy
    obtain ⟨i, hi⟩ := hx.2 (z n ^ u n) (pow_sSup_gt_gt _ hp0 hp1 _ n (by grind))
    obtain ⟨j, hj⟩ := hy.2 (z n ^ v n) (pow_sSup_gt_gt _ hq0 hq1 _ n (by grind))
    specialize hi (i ⊔ j) (by grind)
    specialize hj (i ⊔ j) (by grind)
    refine le_trans (iInf_le _ (i ⊔ j)) ?_
    exact mul_le_mul' (le_of_lt hi) (le_of_lt hj)
  have hapq : p * q < a := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [le_iInf_iff]
      intro i
      exact mul_le_mul' (Antitone.le_of_tendsto hax hx i) (Antitone.le_of_tendsto hay hy i)
    · contrapose! h
      rw [h]
      exact tendsto_atTop_iInf (Antitone.mul' hax hay)
  have hz2 : Monotone (fun n ↦ (z n) ^ 2) := by
    simp_rw [pow_two]
    exact Monotone.mul' (StrictMono.monotone hmz) (StrictMono.monotone hmz)
  have haz2 : Filter.Tendsto (fun n ↦ a * (z n) ^ 2) Filter.atTop (nhds a) := by
    nth_rw 2 [← mul_one a]
    refine left_cont (fun n ↦ a) (fun n ↦ (z n) ^ 2) a 1 monotone_const hz2 tendsto_const_nhds ?_
    simp_rw [pow_two]
    rw [show (1 : M) = 1 * 1 by norm_num]
    exact left_cont z z 1 1 (StrictMono.monotone hmz) (StrictMono.monotone hmz) hz hz
  have hn : ∃ n, p * q < a * (z n) ^ 2 := by
    simp only [tendsto_order, Filter.eventually_atTop, gt_iff_lt] at haz2
    apply And.left at haz2
    obtain ⟨m, hm⟩ := haz2 (p * q) hapq
    specialize hm m (by rfl)
    use m
  have hzpq : ∀ n, (z n) ^ (u n + v n + 2) ≤ p * q := by
    intro n
    rw [show u n + v n + 2 = (u n + 1) + (v n + 1) by ring, pow_add]
    exact mul_le_mul' (pow_sSup_gt_le p hp0 z n (by grind)) (pow_sSup_gt_le q hq0 z n (by grind))
  grind

instance cont_of_leftCont_arch {M : Type*} [CompleteLinearOrder M]
    [TopologicalSpace M] [DenselyOrdered M] [Tnorm M]
    [IsFuzzyLogic M] [MulArchimedeanDualWithZero M] : ContinuousMul M := by
  have := rightCont_of_leftCont_arch M
  infer_instance
