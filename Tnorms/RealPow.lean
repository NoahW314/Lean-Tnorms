/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.RatPow

/-!
TODOs:
  * General proof cleanup
  * File docstring
  * Weaken typeclass assumptions?
-/

namespace RealPow

open RatPow ENNReal

variable {M : Type*} [CommMonoidWithZero M] [CompleteLinearOrder M]


instance instRealPow : Pow M ℝ≥0∞ where
  pow := fun p x ↦ sInf ((p ^ ·) '' {s : ℚ | ENNReal.ofReal s ≤ x})

lemma rpow_def (p : M) (x : ℝ≥0∞) : p ^ x = sInf ((p ^ ·) '' {s : ℚ | ENNReal.ofReal s ≤ x}) := rfl

theorem rpow_right_anti (p : M) : Antitone (fun (x : ℝ≥0∞) ↦ p ^ x) := by
  intro x y hxy
  simp only [rpow_def, le_sInf_iff, Set.mem_image, Set.mem_setOf_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  grind [sInf_le]


@[simp]
lemma rpow_top [IsOrderedMonoid M] [OneTop M] [MulArchimedeanDualWithZero M]
    (p : M) (hp : p ≠ 1) : p ^ (⊤ : ℝ≥0∞) = 0 := by
  simp only [rpow_def, le_top, Set.setOf_true, Set.image_univ, zero_eq_bot, sInf_eq_bot,
    Set.mem_range, exists_exists_eq_and]
  intro q hq
  suffices ∃ n : ℕ, p ^ n < q by
    obtain ⟨n, hn⟩ := this
    use n
    rw [qpow_eq_npow]
    exact hn
  rw [← zero_eq_bot] at hq
  rw [one_eq_top, ← lt_top_iff_ne_top, ← one_eq_top] at hp
  exact MulArchimedeanDualWithZero.arch hq hp

@[simp]
lemma one_rpow [OneTop M] (r : ℝ≥0∞) : (1 : M) ^ r = 1 := by
  simp only [rpow_def, one_qpow]
  rw [Set.Nonempty.image_const]
  · exact sInf_singleton
  · use 0
    simp

variable {M : Type*} [CompleteLinearOrder M] [TopologicalSpace M] [DenselyOrdered M] [Tnorm M]
  [ContinuousMul M] [IsFuzzyLogic M]

@[simp]
theorem rpow_eq_qpow (p : M) (r : ℚ) : p ^ (ENNReal.ofReal r) = p ^ r := by
  rw [rpow_def]
  refine le_antisymm (by grind [sInf_le]) ?_
  refine le_sInf ?_
  simp only [Set.mem_image, Set.mem_setOf_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  intro a har
  rw [ENNReal.ofReal_le_ofReal_iff', Rat.cast_le, Rat.cast_nonpos] at har
  rcases har with har | ha
  · exact qpow_right_anti p har
  · by_cases! hp : p = 1
    · simp [hp]
    rw [(qpow_eq_one_iff_nonpos _ _ hp).mpr ha]
    exact le_one _

@[simp]
lemma rpow_zero (p : M) : p ^ (0 : ℝ≥0∞) = 1 := by
  rw [← npow_zero p, ← qpow_eq_npow, ← rpow_eq_qpow]
  simp only [CharP.cast_eq_zero, Rat.cast_zero, ofReal_zero]

@[simp]
lemma rpow_one (p : M) : p ^ (1 : ℝ≥0∞) = p := by
  nth_rw 2 [← npow_one p]
  rw [← qpow_eq_npow]
  simp only [Nat.cast_one, ← rpow_eq_qpow, Rat.cast_one, ofReal_one]



lemma rpow_eq_one_iff_nonpos (p : M) (x : ℝ≥0∞) (hp1 : p ≠ 1) : p ^ x = 1 ↔ x ≤ 0 := by
  simp only [rpow_def, one_eq_top, sInf_eq_top, Set.mem_image, Set.mem_setOf_eq,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  simp only [← one_eq_top, qpow_eq_one_iff_nonpos p _ hp1]
  constructor
  · contrapose!
    intro h
    rw [ENNReal.lt_iff_exists_rat_btwn] at h
    obtain ⟨r, hr0, hr0', hrx⟩ := h
    use r
    constructor
    · rw [ENNReal.ofNNReal_toNNReal] at hrx
      exact le_of_lt hrx
    · simpa using hr0'
  · rw [nonpos_iff_eq_zero]
    intro hx a hax
    subst hx
    simpa using hax

lemma rpow_ne_zero_of_lt_sSup (p : M) (hp0 : p ≠ 0) (x : ℝ≥0∞) (hx : x < sSup {y | p ^ y ≠ 0}) :
    p ^ x ≠ 0 := by
  contrapose! hx
  refine csSup_le ?_ ?_
  · use 1
    simp [hp0]
  · simp only [ne_eq, Set.mem_setOf_eq]
    intro y
    contrapose!
    intro hy
    rw [← le_zero_iff_zero, ← hx]
    exact rpow_right_anti p (le_of_lt hy)

variable [MulArchimedeanDualWithZero M]

theorem rpow_right_injOn (p : M) (hpnt : IsNontrivial p) :
    Set.InjOn (p ^ ·) (Set.Icc 0 (sSup {x : ℝ≥0∞ | p ^ x ≠ 0})) := by
  intro x hx y hy hxy
  simp_all only [ne_eq, Set.mem_Icc]
  wlog hle : x ≤ y
  · symm at hxy
    symm
    exact this p hpnt hy hx hxy (by grind)
  · refine le_antisymm hle ?_
    contrapose! hxy
    obtain ⟨r, hr0, hrx, hry⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hxy
    obtain ⟨s, hs0, hsx, hsr⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hrx
    symm
    refine ne_of_lt ?_
    refine lt_of_le_of_lt (rpow_right_anti p (le_of_lt hry)) ?_
    refine lt_of_lt_of_le ?_ (rpow_right_anti p (le_of_lt hsx))
    simp [ENNReal.ofNNReal_toNNReal] at hsx hsr ⊢ hrx hry
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg, Rat.cast_lt] at hsr
    · refine qpow_strictAnti _ _ _ ?_ hsr
      constructor
      · rw [← rpow_eq_qpow]
        exact rpow_ne_zero_of_lt_sSup p hpnt.1 (ENNReal.ofReal r) (by grind)
      · rw [ne_eq, qpow_eq_one_iff_nonpos _ _ hpnt.2]
        grind
    · simp [hs0]

theorem rpow_right_strictAntiOn (p : M) (hpnt : IsNontrivial p) :
    StrictAntiOn (fun (r : ℝ≥0∞) ↦ p ^ r) (Set.Icc 0 (sSup {x : ℝ≥0∞ | p ^ x ≠ 0})) := by
  refine AntitoneOn.strictAntiOn_of_injOn ?_ <| (rpow_right_injOn p hpnt)
  exact Antitone.antitoneOn (rpow_right_anti p) _

theorem rpow_right_strictAntiOn' (p : M) (hpnt : IsNontrivial p) :
    StrictAntiOn (fun (r : ℝ≥0∞) ↦ p ^ r) ((p ^ ·)⁻¹' ({q : M | q ≠ ⊥})) := by
  simp only [← zero_eq_bot]
  suffices (p ^ ·)⁻¹' ({q : M | q ≠ 0}) ⊆ Set.Icc 0 (sSup {x : ℝ≥0∞ | p ^ x ≠ 0}) by
    exact StrictAntiOn.mono (rpow_right_strictAntiOn p hpnt) this
  intro x
  simp only [ne_eq, Set.preimage_setOf_eq, Set.mem_setOf_eq, Set.mem_Icc, zero_le, true_and]
  intro hx
  refine le_sSup ?_
  grind


theorem rpow_right_seqContinuous (p : M) (hp0 : p ≠ 0) :
    SeqContinuous (fun (r : ℝ≥0∞) ↦ p ^ r) := by
  by_cases! hpnt : ¬IsNontrivial p
  · simp_all [Continuous.seqContinuous continuous_const]
  intro x r hxt
  simp only [tendsto_order, Filter.eventually_atTop, gt_iff_lt, Function.comp_apply] at hxt ⊢
  constructor
  · intro q hq
    suffices ∃ s : ℝ≥0∞, r < s ∧ q < p ^ s by
      obtain ⟨s, hsr, hs⟩ := this
      obtain ⟨N, hN⟩ := hxt.2 s hsr
      use N
      intro n hn
      exact lt_of_lt_of_le hs <| rpow_right_anti p <| le_of_lt <| hN n hn
    obtain ⟨s, hs, hsr⟩ := qpow_between p _ _ hpnt hq
    use ENNReal.ofReal s
    simp only [rpow_eq_qpow, hs, and_true]
    contrapose! hsr
    rw [← rpow_eq_qpow]
    exact rpow_right_anti p hsr
  · intro q hq
    suffices ∃ s : ℝ≥0∞, s < r ∧ p ^ s < q by
      obtain ⟨s, hsr, hs⟩ := this
      obtain ⟨N, hN⟩ := hxt.1 s hsr
      use N
      intro n hn
      exact lt_of_lt_of_le' hs <| rpow_right_anti p <| le_of_lt <| hN n hn
    obtain ⟨s, hsr, hs⟩ := qpow_between p _ _ hpnt hq
    use ENNReal.ofReal s
    simp only [rpow_eq_qpow, hs, and_true]
    contrapose! hsr
    rw [← rpow_eq_qpow]
    exact rpow_right_anti p hsr

theorem rpow_right_continuous (p : M) (hp0 : p ≠ 0) :
    Continuous (fun (r : ℝ≥0∞) ↦ p ^ r) :=
  SeqContinuous.continuous <| rpow_right_seqContinuous p hp0

theorem rpow_right_surjective (p : M) (hpnt : IsNontrivial p) :
    Function.Surjective (fun r : ℝ≥0∞ ↦ p ^ r) := by
  have hs : Set.Icc (p ^ (⊤ : ℝ≥0∞)) (p ^ (⊥ : ℝ≥0∞)) = Set.univ := by
    simp only [rpow_top _ hpnt.2, bot_eq_zero', rpow_zero]
    grind [nonneg, le_one]
  rw [← Set.range_eq_univ, ← Set.univ_subset_iff, ← hs]
  exact intermediate_value_univ ⊤ ⊥ (rpow_right_continuous _ hpnt.1)

lemma rpow_add (p : M) (r s : ℝ≥0∞) (hp0 : p ≠ 0) : p ^ (r + s) = p ^ r * p ^ s := by
  obtain ⟨u, hu0, hu⟩ := ENNReal.exists_seq_rat_tendsto r
  obtain ⟨v, hv0, hv⟩ := ENNReal.exists_seq_rat_tendsto s
  have huv : Filter.Tendsto (fun x ↦ ENNReal.ofReal ((u + v) x)) Filter.atTop (nhds (r + s)) := by
    apply Filter.Tendsto.add hu at hv
    refine Filter.Tendsto.congr ?_ hv
    intro n
    simp only [Pi.add_apply, Rat.cast_add]
    rw [ENNReal.ofReal_add]
    · exact_mod_cast hu0 n
    · exact_mod_cast hv0 n
  apply rpow_right_seqContinuous p hp0 at hu
  apply rpow_right_seqContinuous p hp0 at hv
  apply rpow_right_seqContinuous p hp0 at huv
  apply Filter.Tendsto.mul hu at hv
  simp only at hv huv
  refine tendsto_nhds_unique huv ?_
  refine Filter.Tendsto.congr ?_ hv
  intro n
  simp only [Function.comp_apply, rpow_eq_qpow, ge_iff_le, hu0, hv0, ← qpow_add, Pi.add_apply]

end RealPow
