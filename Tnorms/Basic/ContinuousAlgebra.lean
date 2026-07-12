/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.Basic.ContinuousMul
import Tnorms.Basic.Algebra
import Tnorms.Util.Mathlib

/-!
TODOs:
  * Move typeclass defs to Defs file
  * Prove things about the typeclass in an organized way
  * General proof cleanup
  * File docstring
  * Weaken assumptions on typeclasses
-/

@[mk_iff]
class Strict (M : Type*) [TopologicalSpace M] [CommMonoidWithZero M] [PartialOrder M] : Prop
  extends ContinuousMul M, StrictlyMonotone M

class Nilpotent (M : Type*) [TopologicalSpace M] [CommMonoidWithZero M] [PartialOrder M] : Prop
    extends ContinuousMul M where
  nilpt : ∀ p : M, p ≠ 1 → IsNilpotent p

instance instNilptOfSubsingleton {M : Type*} [TopologicalSpace M]
    [CommMonoidWithZero M] [PartialOrder M] [Subsingleton M] : Nilpotent M where
  nilpt := by simp

lemma nilpt_el_of_nilpt (M : Type*) [TopologicalSpace M] [CommMonoidWithZero M] [PartialOrder M]
    [ZeroLEOneClass M] [Nontrivial M] [DenselyOrdered M] [Nilpotent M] : ¬ IsReduced M := by
  simp only [isReduced_iff, not_forall]
  obtain ⟨x, hx⟩ := exists_between (zero_lt_one' M)
  use x
  simp only [exists_prop]
  grind [Nilpotent.nilpt]

-- Proposition 2.6
lemma idempt_iff_exists_pow_seq_tendsto {M : Type*} [PartialOrder M] [CommMonoidWithZero M]
    [IsOrderedMonoid M] [OneTop M] [TopologicalSpace M] [OrderTopology M]
    [T2Space M] [RightContinuousMul M] (a : M) :
    IsIdempotentElem a ↔ ∃ p : M, Filter.Tendsto (p ^ ·) Filter.atTop (nhds a) := by
  constructor
  · intro ha
    use a
    simp only [tendsto_order, Filter.eventually_atTop, gt_iff_lt]
    constructor
    all_goals intro b hab; use 1; grind [IsIdempotentElem.pow_eq]
  · intro ⟨p, hp⟩
    suffices Filter.Tendsto ((p ^ ·) * (p ^ ·)) Filter.atTop (nhds a) ∧
        Filter.Tendsto ((p ^ ·) * (p ^ ·)) Filter.atTop (nhds (a * a)) by
      exact tendsto_nhds_unique this.2 this.1
    constructor
    · simp only [tendsto_order, Filter.eventually_atTop, gt_iff_lt, Pi.mul_apply] at ⊢ hp
      obtain ⟨hp1, hp2⟩ := hp
      constructor
      · intro b hba
        obtain ⟨n, hp1⟩ := hp1 b hba
        use n
        intro m hnm
        rw [← pow_add]
        grind
      · intro b hab
        obtain ⟨n, hp2⟩ := hp2 b hab
        use n
        intro m hnm
        rw [← pow_add]
        grind
    · have := pow_right_anti₀ (nonneg p) (le_one p)
      exact right_cont (p ^ ·) (p ^ ·) a a this this hp hp

lemma exists_pow_tendsto {M : Type*} [TopologicalSpace M] [ConditionallyCompleteLinearOrder M]
    [OrderTopology M] [CommMonoidWithZero M] [IsOrderedMonoid M]
    {p : M} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ q : M, Filter.Tendsto (p ^ ·) Filter.atTop (nhds q) := by
  use ⨅ n, p ^ n
  refine tendsto_atTop_ciInf (pow_right_anti₀ hp0 hp1) ?_
  rw [bddBelow_def]
  use 0
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  intro n
  by_cases! hn : n = 0
  · rw [hn, pow_zero]
    exact le_trans hp0 hp1
  · rw [← zero_pow hn]
    exact pow_le_pow_left' hp0 n

-- Proposition 2.15 (ii)
instance {M : Type*} [CompleteLinearOrder M] [TopologicalSpace M] [Tnorm M] [RightContinuousMul M]
    [ConditionalCancellative M] : MulArchimedeanDualWithZero M := by
  rw [arch_iff_lim_prop]
  intro p hp0 hp1
  have hap : Antitone (p ^ ·) := pow_right_anti₀ (le_of_lt hp0) (le_of_lt hp1)
  suffices ∃ q : M, Filter.Tendsto (p ^ ·) Filter.atTop (nhds q) by
    obtain ⟨q, hq⟩ := this
    suffices q = 0 by
      rw [← this]
      exact hq
    suffices IsIdempotentElem q by
      rw [IsIdempotentElem] at this
      nth_rw 3 [← mul_one q] at this
      suffices hq1 : q < 1 by
        apply ne_of_lt at hq1
        contrapose! hq1
        rw [← mul_one q] at hq1
        exact ConditionalCancellative.cancel_of_mul_ne_zero hq1 this
      refine lt_of_le_of_lt ?_ hp1
      rw [← pow_one p]
      exact Antitone.le_of_tendsto hap hq 1
    rw [idempt_iff_exists_pow_seq_tendsto]
    use p
  use (⨅ n, p ^ n)
  refine tendsto_atTop_ciInf hap ?_
  rw [bddBelow_def]
  use 0
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  intro n
  exact nonneg (p ^ n)


-- Proposition 2.15 (i)
instance {M : Type*} [CompleteLinearOrder M] [TopologicalSpace M] [Tnorm M] [RightContinuousMul M]
    [NoNontrivialIdempotents M] : MulArchimedeanDualWithZero M := by
  rw [arch_iff_lim_prop]
  intro p hp0 hp1
  obtain ⟨q, hq⟩ := exists_pow_tendsto (le_of_lt hp0) (le_of_lt hp1)
  suffices q = 0 by
    rw [← this]
    exact hq
  suffices IsIdempotentElem q by
    have hntq := NoNontrivialIdempotents.no_idem q this
    suffices q < 1 by grind
    refine lt_of_le_of_lt ?_ hp1
    rw [← pow_one p]
    exact Antitone.le_of_tendsto (pow_right_anti₀ (le_of_lt hp0) (le_of_lt hp1)) hq 1
  rw [idempt_iff_exists_pow_seq_tendsto q]
  use p

-- Proposition 2.15 (iv)
-- variable {M : Type*} [TopologicalSpace M] [CommMonoidWithZero M]
--   [ConditionallyCompleteLinearOrder M] [OrderTopology M] [OneTop M] [IsOrderedMonoid M]
--   [Strict M]
-- #synth MulArchimedeanDualWithZero M


instance {M : Type*} [PartialOrder M] [CommMonoidWithZero M] [TopologicalSpace M]
  [Nilpotent M] : MulArchimedeanDualWithZero M := arch_of_all_nilpt_els Nilpotent.nilpt

-- variable {M : Type*}  [PartialOrder M] [CommMonoidWithZero M] [IsOrderedMonoid M]
--     [TopologicalSpace M] [Nilpotent M] [OneTop M]
-- #synth NoNontrivialIdempotents M

variable (M : Type*) [LinearOrder M] [CommMonoidWithZero M] [TopologicalSpace M]
    [ContinuousMul M] [MulArchimedeanDualWithZero M] [IsOrderedMonoid M] [OneTop M]

theorem nilpt_of_noZeroDivisors (h : ¬ NoZeroDivisors M) : Nilpotent M := by
  rw [← isReduced_iff_noZeroDivisors, isReduced_iff] at h
  push Not at h
  obtain ⟨a, ha, ha0⟩ := h
  rw [← pos_iff_ne_zero'] at ha0
  refine Nilpotent.mk ?_
  intro p hp
  have hp : p < 1 := lt_of_le_of_ne (le_one p) hp
  obtain ⟨m, ha⟩ := ha
  obtain ⟨n, hap⟩ := MulArchimedeanDualWithZero.arch ha0 hp
  use n * m
  rw [← le_zero_iff_zero]
  grind [pow_mul, pow_le_pow_left']

variable [OrderTopology M] [PreconnectedSpace M] [Nontrivial M]

theorem nilpt_tfae : [Nilpotent M, ¬ IsReduced M, ¬ NoZeroDivisors M, ¬ Strict M].TFAE := by
  tfae_have 2 → 3 := by simp [isReduced_iff_noZeroDivisors]
  tfae_have 3 → 2 := by simp [isReduced_iff_noZeroDivisors]
  tfae_have 3 → 1 := by
    exact nilpt_of_noZeroDivisors M
  tfae_have 2 → 4 := by
    contrapose!
    exact fun a ↦ isReduced_of_noZeroDivisors
  tfae_have 1 → 2 := by
    intro _
    have : DenselyOrdered M := denselyOrdered_of_preconnectedSpace
    exact nilpt_el_of_nilpt M
  tfae_have 4 → 3 := by
    intro h
    simp [strict_iff, mulPosStrictMono_iff] at h
    specialize h (by assumption)
    obtain ⟨u, hu0, ⟨v, w, hvw, h⟩⟩ := h
    have hz := intermediate_value_univ v 1 (continuous_const_mul w)
    have hvz : v ∈ Set.Icc (w * v) (w * 1) := by
      simp only [mul_one, Set.mem_Icc]
      constructor
      · exact mul_le_right _ _
      · exact le_of_lt hvw
    apply hz at hvz
    rw [Set.mem_range] at hvz
    obtain ⟨z, hz⟩ := hvz
    have huwz : ∀ (n : ℕ), n ≥ 0 → u * w * (z ^ n) = u * w := by
      simp only [ge_iff_le, zero_le, forall_const]
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have huvw : u * w = u * v := by
          rw [mul_comm u w, mul_comm u v]
          exact le_antisymm h <| mul_le_mul_left (le_of_lt hvw) u
        rw [pow_succ, ← mul_assoc, ih, mul_assoc, hz, huvw]
    rw [noZeroDivisors_iff]
    push Not
    use u, w
    constructor; swap; constructor
    · exact ne_of_gt hu0
    · exact ne_of_gt <| lt_of_le_of_lt (nonneg v) hvw
    suffices Filter.Tendsto (fun n : ℕ ↦ u * w * (z ^ n)) Filter.atTop (nhds (u * w)) ∧
        Filter.Tendsto (fun n : ℕ ↦ u * w * (z ^ n)) Filter.atTop (nhds 0) by
      exact tendsto_nhds_unique this.1 this.2
    constructor
    · exact tendsto_atTop_of_eventually_const huwz
    · have huwt : Filter.Tendsto (fun n : ℕ ↦ u * w) Filter.atTop (nhds (u * w)) :=
        tendsto_const_nhds
      have hzt : Filter.Tendsto (z ^ ·) Filter.atTop (nhds 0) := by
        by_cases! hz0 : z ≤ 0
        · rw [le_zero_iff_zero] at hz0
          rw [hz0]
          have h0n : ∀ n ≥ 1, (0 : M) ^ n = 0 := by
            intro n hn
            exact zero_pow (by positivity)
          exact tendsto_atTop_of_eventually_const h0n
        have hz1 : z < 1 := by
          refine lt_of_le_of_ne (le_one z) ?_
          contrapose! hz
          rw [hz, mul_one]
          exact ne_of_gt hvw
        exact arch_iff_lim_prop.mp (by assumption) hz0 hz1
      rw [show 0 = u * w * 0 by exact Eq.symm (mul_zero _)]
      refine right_cont _ _ _ _ antitone_const ?_ huwt hzt
      exact pow_right_anti₀ (nonneg z) (le_one z)
  tfae_finish

theorem nilpt_iff : Nilpotent M ↔ ¬ Strict M := by
  refine (nilpt_tfae M) (Nilpotent M) ?_ (¬ Strict M) ?_ <;> simp


theorem nilpt_or_strict_of_cont_arch : Nilpotent M ∨ Strict M := by
  grind [nilpt_iff]



variable {M : Type*} [LinearOrder M] [CommMonoidWithZero M] [TopologicalSpace M]
    [ContinuousMul M] [MulArchimedeanDualWithZero M] [IsOrderedMonoid M] [OneTop M]
    [OrderTopology M] [PreconnectedSpace M]

lemma mul_lt_right (p q : M) (hp1 : p ≠ 1) (hq0 : q ≠ 0) : p * q < q := by
  by_cases! hnt : ¬Nontrivial M
  · rw [not_nontrivial_iff_subsingleton] at hnt
    grind [Subsingleton.eq_one p]
  cases nilpt_or_strict_of_cont_arch M
  · refine lt_of_le_of_ne (mul_le_right p q) ?_
    by_contra!
    have hp : ∀ n, (p ^ n) * q = q := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_add, pow_one, mul_assoc, this, ih]
    have hp' := Nilpotent.nilpt p hp1
    obtain ⟨n, hn⟩ := hp'
    specialize hp n
    rw [hn, zero_mul] at hp
    symm at hp
    contradiction
  · exact mul_lt_of_lt_one_left (lt_of_le_of_ne' (nonneg q) hq0) <| (lt_of_le_of_ne (le_one p) hp1)

lemma mul_lt_left (p q : M) (hp0 : p ≠ 0) (hq1 : q ≠ 1) : p * q < p := by
  rw [mul_comm]
  exact mul_lt_right q p hq1 hp0

theorem npow_right_strictAnti (p : M) (n m : ℕ) (hp1 : p ≠ 1) (hpn : p ^ n ≠ 0)
    (h : n < m) : p ^ m < p ^ n := by
  obtain ⟨k, hk0, hk⟩ := exists_pos_add_of_lt h
  rw [← hk, pow_add]
  refine mul_lt_left _ _ hpn ?_
  have hp1 := lt_of_le_of_ne (le_one p) hp1
  refine ne_of_lt ?_
  refine lt_of_le_of_lt ?_ hp1
  nth_rw 2 [← npow_one p]
  exact pow_right_anti₀ (nonneg p) (le_one p) hk0

theorem npow_right_inj (p : M) (n m : ℕ) (hp1 : p ≠ 1) (hpn : p ^ n ≠ 0)
    (h : p ^ n = p ^ m) : n = m := by
  contrapose! h
  wlog hnm : n < m generalizing n m
  · symm at h
    contrapose! h
    rw [h] at hpn
    contrapose! h
    push Not at hnm
    symm
    exact this m n hpn h (lt_of_le_of_ne hnm h)
  · symm
    refine ne_of_lt ?_
    exact npow_right_strictAnti p n m hp1 hpn hnm
