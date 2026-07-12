/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.Basic.Defs

section LeftRightContinuousMul

/-!
Lemmas needed to prove that Left + Right Continuous Mul gives a Continuous Mul

TODO:
  * Pick better names for some of these things
  * General proof cleanup
  * File docstring
  * Can we weaken assumptions?
-/

lemma exists_index_eq_sInf_of_lt_limit {M : Type*} [TopologicalSpace M]
    [ConditionallyCompleteLinearOrder M] [OrderTopology M]
    {x : ℕ → M} {p : M}
    (hx : Filter.Tendsto x Filter.atTop (nhds p)) (n : ℕ)
    (hs : sInf (x '' Set.Ici n) < p) :
    ∃ k ∈ Set.Ici n, x k = sInf (x '' Set.Ici n) := by
  let q := sInf (x '' Set.Ici n)
  by_cases! hpq : ∃ r, q < r ∧ r < p
  · obtain ⟨r, hqr, hrp⟩ := hpq
    have hx₀ := hx
    rw [tendsto_order] at hx
    obtain ⟨hx, hx'⟩ := hx
    have hx'' := hx r hrp
    simp at hx''
    obtain ⟨m, hm⟩ := hx''
    have hnm : n < m := by
      contrapose! hm
      apply exists_lt_of_csInf_lt at hqr
      · grind
      · simp
    suffices sInf (x '' Set.Ici n) = sInf (x '' Set.Ico n m) by
      rw [this]
      suffices sInf (x '' Set.Ico n m) ∈ x '' Set.Ico n m by grind
      refine Set.Nonempty.csInf_mem ?_ ?_
      · simp [hnm]
      · exact Set.Finite.image _ (Set.finite_Ico _ _)
    refine csInf_eq_csInf_of_forall_exists_le ?_ ?_
    · simp
      suffices ¬ (∀ b : ℕ, n ≤ b → r < x b) by grind
      by_contra! hn
      suffices r ≤ q by grind
      rw [le_csInf_iff]
      · grind
      · exact BddBelow.mono (by simp) (Filter.Tendsto.bddBelow_range hx₀)
      · simp
    · simp
      grind
  · contrapose! hs
    refine le_csInf ?_ ?_
    · simp
    . simp
      intro k hnk
      specialize hs k
      have hxk : sInf (x '' Set.Ici n) ≤ x k := by
        refine csInf_le ?_ ?_
        · exact BddBelow.mono (by simp) (Filter.Tendsto.bddBelow_range hx)
        · grind
      grind

lemma aux_mono_of_conv {M : Type*} [TopologicalSpace M] [ConditionallyCompleteLinearOrder M]
    [OrderTopology M] {x : ℕ → M} {p : M} (hx : Filter.Tendsto x Filter.atTop (nhds p)) :
    Monotone (fun n ↦ sInf (x '' Set.Ici n)) ∧
    (∀ n : ℕ, ((fun n ↦ sInf (x '' Set.Ici n)) n) ≤ (x n)) ∧
    Filter.Tendsto (fun n ↦ sInf (x '' Set.Ici n)) Filter.atTop (nhds p) := by
  constructor; swap; constructor; rotate_right
  · intro n k hnk
    refine csInf_le_csInf ?_ (by simp) ?_
    · exact BddBelow.mono (by simp) (Filter.Tendsto.bddBelow_range hx)
    · refine Set.image_mono ?_
      grind
  · intro n
    refine csInf_le ?_ ?_
    · exact BddBelow.mono (by simp) (Filter.Tendsto.bddBelow_range hx)
    · grind
  · have hx₀ := hx
    rw [tendsto_order]
    rw [tendsto_order] at hx
    obtain ⟨hx, hx'⟩ := hx
    constructor
    · intro q hqp
      specialize hx q hqp
      simp; simp at hx
      obtain ⟨k, hx⟩ := hx
      use k
      intro m hmk
      by_cases! hap : (fun n ↦ sInf (x '' Set.Ici n)) m ≥ p
      · grind
      · obtain ⟨l, hl, hla⟩ := exists_index_eq_sInf_of_lt_limit hx₀ m hap
        grind
    · intro q hpq
      simp at *
      specialize hx' q hpq
      obtain ⟨k, hk⟩ := hx'
      use k
      intro m hkm
      specialize hk m hkm
      refine csInf_lt_of_lt ?_ (by grind) hk
      exact BddBelow.mono (by simp) (Filter.Tendsto.bddBelow_range hx₀)

lemma mono_of_conv' {M : Type*} [TopologicalSpace M] [ConditionallyCompleteLinearOrder M]
    [OrderTopology M] {x : ℕ → M} {p q : M} (hxq : ∀ n, q < x n)
    (hx : Filter.Tendsto x Filter.atTop (nhds p)) :
    ∃ a : ℕ → M, Monotone a ∧ (∀ n : ℕ, a n ≤ x n) ∧ (∀ n, q ≤ a n) ∧
    Filter.Tendsto a Filter.atTop (nhds p) := by
  use (fun n ↦ sInf (x '' Set.Ici n))
  simp only [aux_mono_of_conv hx, implies_true, and_true, true_and]
  intro n
  exact le_csInf (by simp) (by grind)

lemma mono_of_conv {M : Type*} [TopologicalSpace M] [ConditionallyCompleteLinearOrder M]
    [OrderTopology M] {x : ℕ → M} {p : M} (hx : Filter.Tendsto x Filter.atTop (nhds p)) :
    ∃ a : ℕ → M, Monotone a ∧ (∀ n : ℕ, (a n) ≤ (x n)) ∧
    Filter.Tendsto a Filter.atTop (nhds p) := by
  use (fun n ↦ sInf (x '' Set.Ici n))
  exact aux_mono_of_conv hx

lemma exists_index_eq_sSup_of_limit_lt {M : Type*} [TopologicalSpace M]
    [ConditionallyCompleteLinearOrder M] [OrderTopology M]
    {x : ℕ → M} {p : M}
    (hx : Filter.Tendsto x Filter.atTop (nhds p)) (n : ℕ)
    (hs : p < sSup (x '' Set.Ici n)) :
    ∃ k ∈ Set.Ici n, x k = sSup (x '' Set.Ici n) := by
  let q := sSup (x '' Set.Ici n)
  by_cases! hpq : ∃ r, q > r ∧ r > p
  · obtain ⟨r, hqr, hrp⟩ := hpq
    have hx₀ := hx
    rw [tendsto_order] at hx
    obtain ⟨hx, hx'⟩ := hx
    have hx'' := hx' r hrp
    simp at hx''
    obtain ⟨m, hm⟩ := hx''
    have hnm : n < m := by
      contrapose! hm
      apply exists_lt_of_lt_csSup at hqr
      · grind
      · simp
    suffices sSup (x '' Set.Ici n) = sSup (x '' Set.Ico n m) by
      rw [this]
      suffices sSup (x '' Set.Ico n m) ∈ x '' Set.Ico n m by grind
      refine Set.Nonempty.csSup_mem ?_ ?_
      · simp [hnm]
      · exact Set.Finite.image _ (Set.finite_Ico _ _)
    refine csSup_eq_csSup_of_forall_exists_le ?_ ?_
    · simp
      suffices ¬ (∀ b : ℕ, n ≤ b → r > x b) by grind
      by_contra! hn
      suffices q ≤ r by grind
      rw [csSup_le_iff]
      · grind
      · exact BddAbove.mono (by simp) (Filter.Tendsto.bddAbove_range hx₀)
      · simp
    · simp
      grind
  · contrapose! hs
    refine csSup_le ?_ ?_
    · simp
    . simp
      intro k hnk
      specialize hs k
      have hxk : x k ≤ sSup (x '' Set.Ici n)  := by
        refine le_csSup ?_ ?_
        · exact BddAbove.mono (by simp) (Filter.Tendsto.bddAbove_range hx)
        · grind
      grind

lemma anti_of_conv {M : Type*} [TopologicalSpace M] [ConditionallyCompleteLinearOrder M]
    [OrderTopology M] {x : ℕ → M} {p : M} (hx : Filter.Tendsto x Filter.atTop (nhds p)) :
    ∃ a : ℕ → M, Antitone a ∧ (∀ n : ℕ, (x n) ≤ (a n)) ∧
    Filter.Tendsto a Filter.atTop (nhds p) := by
  let a : ℕ → M := fun n => sSup (x '' Set.Ici n)
  use a
  constructor; swap; constructor; rotate_right
  · intro n k hnk
    refine csSup_le_csSup ?_ ?_ ?_
    · exact BddAbove.mono (by simp) (Filter.Tendsto.bddAbove_range hx)
    · simp
    · refine Set.image_mono ?_
      grind
  · intro n
    refine le_csSup ?_ ?_
    · exact BddAbove.mono (by simp) (Filter.Tendsto.bddAbove_range hx)
    · grind
  · have hx₀ := hx
    rw [tendsto_order]
    rw [tendsto_order] at hx
    obtain ⟨hx, hx'⟩ := hx
    constructor
    · intro q hpq
      simp at *
      specialize hx q hpq
      obtain ⟨k, hk⟩ := hx
      use k
      intro m hkm
      specialize hk m hkm
      refine lt_csSup_of_lt ?_ (by grind) hk
      exact BddAbove.mono (by simp) (Filter.Tendsto.bddAbove_range hx₀)
    · intro q hqp
      specialize hx' q hqp
      simp; simp at hx'
      obtain ⟨k, hx⟩ := hx'
      use k
      intro m hmk
      by_cases! hap : a m > p
      · obtain ⟨l, hl, hla⟩ := exists_index_eq_sSup_of_limit_lt hx₀ m hap
        grind
      · grind



instance {M : Type*} [CommMonoid M] [TopologicalSpace M] [FirstCountableTopology M]
    [ConditionallyCompleteLinearOrder M] [OrderTopology M] [IsOrderedMonoid M]
    [LeftContinuousMul M] [RightContinuousMul M] : ContinuousMul M where
  continuous_mul := by
    refine SeqContinuous.continuous ?_
    intro z (p, q) hz
    rw [Prod.tendsto_iff] at hz
    obtain ⟨hx, hy⟩ := hz

    let ⟨a, ha⟩ := mono_of_conv hx; let ⟨b, hb⟩ := anti_of_conv hx
    let ⟨c, hc⟩ := mono_of_conv hy; let ⟨d, hd⟩ := anti_of_conv hy

    let hbel := left_cont a c p q ha.1 hc.1 ha.2.2 hc.2.2
    let habo := right_cont b d p q hb.1 hd.1 hb.2.2 hd.2.2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hbel habo

    · intro n
      simp only [Function.comp_apply]
      exact mul_le_mul' (ha.2.1 n) (hc.2.1 n)
    · intro n
      simp only [Function.comp_apply]
      exact mul_le_mul' (hb.2.1 n) (hd.2.1 n)


end LeftRightContinuousMul

section ContinuousMul

/- Under the right hypotheses the multiplication only needs to be continuous in
  one variable
-/

theorem cont_both_vars {M : Type*} [TopologicalSpace M] [ConditionallyCompleteLinearOrder M]
    [CommMonoid M] [IsOrderedMonoid M] [OrderTopology M] [FirstCountableTopology M] :
    Continuous (fun p : M × M ↦ p.1 * p.2) ↔
    (∀ p : M, Continuous (fun q : M => p * q)) ∧ (∀ p : M, Continuous (fun q : M => q * p)) := by
  constructor
  · intro h
    constructor
    · intro p
      rw [continuous_iff_seqContinuous] at h ⊢
      intro y q hy
      have hf : Filter.Tendsto (fun n ↦ (p, y n)) Filter.atTop (nhds (p, q)) := by
        simp only [Prod.tendsto_iff, tendsto_const_nhds_iff, hy, and_self]
      exact h hf
    · intro p
      rw [continuous_iff_seqContinuous] at h ⊢
      intro y q hy
      unfold SeqContinuous at h
      have hf : Filter.Tendsto (fun n ↦ (y n, p)) Filter.atTop (nhds (q, p)) := by
        simp [Prod.tendsto_iff, hy]
      exact h hf

  · intro ⟨h₁, h₂⟩
    rw [continuous_iff_seqContinuous]
    intro z ⟨p, q⟩ hz
    rw [Prod.tendsto_iff] at hz
    obtain ⟨hx, hy⟩ := hz
    simp only [tendsto_order, Function.comp_apply, Filter.eventually_atTop, gt_iff_lt]

    let ha := mono_of_conv hx
    let hb := anti_of_conv hx
    let hc := mono_of_conv hy
    let hd := anti_of_conv hy
    obtain ⟨a, hao, haz, hat⟩ := ha
    obtain ⟨b, hbo, hbz, hbt⟩ := hb
    obtain ⟨c, hco, hcz, hct⟩ := hc
    obtain ⟨d, hdo, hdz, hdt⟩ := hd

    simp_rw [continuous_iff_seqContinuous] at h₁ h₂
    specialize h₁ p
    constructor
    · intro r hr
      have hc := h₁ hct
      simp only [tendsto_order, Function.comp_apply, Filter.eventually_atTop, gt_iff_lt] at hc
      obtain ⟨N, hc⟩ := hc.1 r hr
      have ha := h₂ (c N) hat
      simp only [tendsto_order, Function.comp_apply, Filter.eventually_atTop, gt_iff_lt] at ha
      obtain ⟨M, ha⟩ := ha.1 r (by grind)
      use N ⊔ M
      intro n hn
      refine lt_of_lt_of_le (ha n (by grind)) ?_
      exact mul_le_mul' (haz n) <| le_trans (hco (le_of_max_le_left hn)) (hcz n)
    · intro r hr
      have hd := h₁ hdt
      simp only [tendsto_order, Function.comp_apply, Filter.eventually_atTop, gt_iff_lt] at hd
      obtain ⟨N, hd⟩ := hd.2 r hr
      have hb := h₂ (d N) hbt
      simp only [tendsto_order, Function.comp_apply, Filter.eventually_atTop, gt_iff_lt] at hb
      obtain ⟨M, hb⟩ := hb.2 r (by grind)
      use N ⊔ M
      intro n hn
      refine lt_of_le_of_lt ?_ (hb n (by grind))
      exact mul_le_mul' (hbz n) <| le_trans (hdz n) (hdo (le_of_max_le_left hn))


theorem cont_one_var {M : Type*} [TopologicalSpace M] [ConditionallyCompleteLinearOrder M]
    [CommMonoid M] [IsOrderedMonoid M] [OrderTopology M] [FirstCountableTopology M] :
    Continuous (fun p : M × M ↦ p.1 * p.2) ↔
    (∀ p : M, Continuous (fun q : M => p * q)) := by
  simp [cont_both_vars, mul_comm]

end ContinuousMul
