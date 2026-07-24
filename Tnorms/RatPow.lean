/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.Util.IsTopOne
import Tnorms.Util.ContinuousSup
import Tnorms.Basic.ContinuousAlgebra
import Tnorms.Util.Mathlib

/-!
TODOs:
  * General proof cleanup
  * File docstring
  * Weaken typeclass assumptions?
-/

namespace RatPow

section Ipow

variable {M : Type*} [CommMonoidWithZero M] [CompleteLinearOrder M]

abbrev ipow (p : M) (n : ℕ) : M := sSup {y | y ^ n ≤ p}


lemma ipow_left_mono (n : ℕ) : Monotone (fun (p : M) ↦ ipow p n) := by
  intro p q hpq
  simp only [ipow, sSup_le_iff, Set.mem_setOf_eq]
  intro r hr
  apply le_trans' hpq at hr
  exact le_sSup (by grind)

lemma ipow_right_mono [IsOrderedMonoid M] [OneTop M] (p : M) : Monotone (ipow p ·) := by
  intro n m hnm
  simp only [sSup_le_iff, Set.mem_setOf_eq]
  intro q hq
  have hqy : q ∈ {y | y ^ m ≤ p} := by
    rw [Set.mem_setOf_eq]
    exact le_trans (pow_le_pow_right_of_le_one' (le_one q) hnm) hq
  exact le_sSup hqy

lemma one_ipow [OneTop M] (n : ℕ) : ipow (1 : M) n = 1 := by simp [ipow, one_eq_top]

lemma ipow_one (p : M) : ipow p 1 = p := by
  simp only [ipow, pow_one]
  exact sSup_eq_of_forall_le_of_forall_lt_exists_gt (by grind) (by grind)

-- note that ipow 0 n is the sup of the nilpotent elements
lemma ipow_zero [IsOrderedMonoid M] [OneTop M] (p : M) :
    ipow p 0 = if p = 1 then 1 else 0 := by
  unfold ipow
  simp only [pow_zero]
  split_ifs
  · rename_i hp
    simp [hp, one_eq_top]
  · rename_i hp
    rw [one_eq_top] at hp
    simp [one_eq_top, hp, zero_eq_bot]




variable {M : Type*} [CompleteLinearOrder M] [TopologicalSpace M]
    [DenselyOrdered M] [Tnorm M] [ContinuousMul M] [IsFuzzyLogic M]


theorem ipow_pow {n : ℕ} (p : M) (h : n ≠ 0) : (ipow p n) ^ n = p := by
  simp only [ipow]
  have hpc : Continuous (fun x : M ↦ x ^ n) := continuous_pow n
  have hbp : (⊥ : M) ^ n = ⊥ := by simp [← zero_eq_bot, zero_pow h]
  have hs := is_sSupHom_of_continuous_mono hpc (pow_left_mono n) hbp {y : M | y ^ n ≤ p}
  rw [← hs]
  refine le_antisymm (sSup_le (by grind)) ?_
  refine le_sSup ?_
  have hiv := intermediate_value_univ 0 1 hpc
  simp only [zero_pow h, one_pow] at hiv
  have hp : p ∈ Set.Icc (0 : M) 1 := by simp [nonneg, le_one]
  apply hiv at hp
  simp only [Set.mem_range] at hp
  grind

lemma le_ipow_iff {n : ℕ} (p q : M) (hn : n ≠ 0) : q ≤ ipow p n ↔ q ^ n ≤ p := by
  constructor
  · intro h
    apply pow_left_mono n at h
    simp only [ipow_pow p hn] at h
    exact h
  · intro h
    have hq : q ∈ {y | y ^ n ≤ p} := by grind
    exact le_sSup hq

lemma ipow_eq_one_iff (p : M) (n : ℕ) : ipow p n = 1 ↔ p = 1 := by
  by_cases! hM : ¬Nontrivial M
  · rw [not_nontrivial_iff_subsingleton] at hM
    simp [eq_iff_true_of_subsingleton]

  constructor
  · intro h
    by_cases! hn : n = 0
    · rw [hn, ipow_zero] at h
      simp only [ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not] at h
      grind
    refine le_antisymm (le_one p) ?_
    rw [← show (1 : M) ^ n = 1 by norm_num, ← le_ipow_iff _ _ hn, h]
  · intro hp
    simp [hp, one_ipow]

theorem ipow_mul (p : M) (n m : ℕ) (hm : m ≠ 0) : ipow p (n * m) = ipow (ipow p m) n := by
  by_cases! hn : n = 0
  · simp [hn, ipow_zero, ipow_eq_one_iff p m]

  refine le_antisymm ?_ ?_
  · rw [le_ipow_iff _ _ hn, le_ipow_iff _ _ hm, ← pow_mul, ipow_pow _ (Nat.mul_ne_zero hn hm)]
  · rw [le_ipow_iff _ _ (Nat.mul_ne_zero hn hm), pow_mul, ipow_pow _ hn, ipow_pow _ hm]


lemma ipow_tendsto_one [MulArchimedeanDualWithZero M] (p : M) (hp : p ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ ipow p (n + 1)) Filter.atTop (nhds 1) := by
  have hm : Monotone (fun n : ℕ ↦ ipow p (n + 1)) := by
    intro n m hnm
    simp only
    exact ipow_right_mono _ (by grind)
  apply tendsto_atTop_iSup at hm
  suffices ⨆ n, ipow p (n + 1) ≥ 1 by
    rw [show ⨆ n, ipow p (n + 1) = 1 by exact le_antisymm (le_one _) this] at hm
    exact hm
  rw [ge_iff_le, ← forall_lt_imp_le_iff_le_of_dense]
  intro q hq
  rw [← pos_iff_ne_zero'] at hp
  obtain ⟨n, hn⟩ := MulArchimedeanDualWithZero.arch hp hq
  refine le_iSup_of_le n ?_
  rw [le_ipow_iff _ _ (by grind)]
  exact le_trans (pow_right_anti₀ (nonneg q) (le_one q) (by grind)) (le_of_lt hn)



end Ipow





section Qpow

variable {M : Type*} [CommMonoidWithZero M] [CompleteLinearOrder M]


instance instRatPow : Pow M ℚ where
  pow := fun p r ↦ (ipow p r.den) ^ (r.num).toNat

lemma qpow_def (p : M) (r : ℚ) : p ^ r = (ipow p r.den) ^ (r.num).toNat := by
  conv => lhs; rw [HPow.hPow, instHPow, Pow.pow, instRatPow]

@[simp]
lemma qpow_eq_npow (p : M) (n : ℕ) : p ^ (n : ℚ) = p ^ n := by simp [ipow_one, qpow_def]

@[simp]
lemma qpow_eq_ipow (p : M) (n : ℕ) (hn : n ≠ 0) : p ^ (1 / n : ℚ) = ipow p n := by
  simp [hn, Int.sign_natCast_of_ne_zero, qpow_def]

@[simp]
lemma one_qpow [OneTop M] (r : ℚ) : (1 : M) ^ r = 1 := by simp [one_ipow, qpow_def]


lemma nonpos_qpow (p : M) (r : ℚ) (hr : r ≤ 0) : p ^ r = 1 := by
  simp [qpow_def, Int.toNat_of_nonpos (Rat.num_nonpos.mpr hr)]

@[simp]
lemma qpow_zero (p : M) : p ^ (0 : ℚ) = 1 := nonpos_qpow p 0 (by rfl)

variable {M : Type*} [CompleteLinearOrder M] [TopologicalSpace M] [DenselyOrdered M] [Tnorm M]
  [ContinuousMul M] [IsFuzzyLogic M]

lemma qpow_eq_one_iff_nonpos (p : M) (r : ℚ) (hp1 : p ≠ 1) : p ^ r = 1 ↔ r ≤ 0 := by
  constructor
  · intro hr
    rw [qpow_def] at hr
    rw [← Rat.num_nonpos, ← Int.toNat_eq_zero]
    by_contra! hrn
    suffices ipow p r.den = 1 by
      rw [ipow_eq_one_iff] at this
      contradiction
    contrapose! hr
    have hri : ipow p r.den < 1 := lt_of_le_of_ne (le_one _) hr
    refine ne_of_lt ?_
    refine lt_of_le_of_lt ?_ hri
    exact pow_le_of_le_one (nonneg _) (le_one _) hrn
  · intro hr
    exact nonpos_qpow p r hr


lemma pos_of_nontrivial_qpow (p : M) (r : ℚ) (h : IsNontrivial (p ^ r)) : r.num > 0 := by
  contrapose! h
  rw [Rat.num_nonpos] at h
  unfold IsNontrivial; push Not; intro h2
  by_cases! hp1 : p = 1
  · simp [hp1]
  rw [← qpow_eq_one_iff_nonpos p _ hp1] at h
  exact h



theorem qpow_well_defined {n m : ℕ} {r : ℚ} {p : M} (hn : n ≠ 0) (h : r.num * n = r.den * m) :
    p ^ r = (ipow p n) ^ m := by
  simp only [qpow_def]
  suffices ∃ k, m = k * r.num.toNat ∧ n = k * r.den by
    obtain ⟨k, hmk, hnk⟩ := this
    rw [hmk, hnk, pow_mul, ipow_mul _ _ _ r.den_nz, ipow_pow _ (by grind)]
  nth_rw 2 [mul_comm] at h
  rw [← Rat.mkRat_eq_iff r.den_nz hn, Rat.mkRat_self] at h
  symm at h
  apply Rat.mkRat_num_den hn at h
  obtain ⟨k, hk0, hmk, hnk⟩ := h
  use k
  simp only [hnk, mul_comm, and_true]
  rw [mul_comm]
  apply_fun Int.toNat at hmk
  simp only [Int.toNat_natCast, Nat.cast_nonneg, Int.toNat_mul'] at hmk
  exact hmk

lemma qpow_mkRat {a b : ℕ} (hb : b ≠ 0) (p : M) : p ^ (mkRat a b) = (ipow p b) ^ a := by
  refine qpow_well_defined hb ?_
  simp only [Rat.num_mkRat, hb, ↓reduceIte, Int.natAbs_natCast, Rat.den_mkRat, Int.natCast_ediv]
  rw [← Int.mul_ediv_assoc', Int.mul_ediv_assoc, mul_comm]
  · exact Rat.normalize.dvd_num rfl
  · rw [Nat.gcd_comm]
    exact Rat.normalize.dvd_num rfl

theorem qpow_add (p : M) (r s : ℚ) (hr : r ≥ 0) (hs : s ≥ 0) : p ^ (r + s) = p ^ r * p ^ s := by
  rw [ge_iff_le, ← Rat.num_nonneg] at hr hs
  have hrn : 0 ≤ r.num * ↑s.den := mul_nonneg hr (Nat.cast_nonneg _)
  have hsn : 0 ≤ s.num * ↑r.den := mul_nonneg hs (Nat.cast_nonneg _)
  have hrs : r.num * ↑s.den + s.num * ↑r.den = ↑((r.num * ↑s.den + s.num * ↑r.den).toNat) := by
    grind
  rw [Rat.add_def', hrs, qpow_mkRat (mul_ne_zero r.den_nz s.den_nz),
    Int.toNat_add hrn hsn, pow_add]
  congr 1
  · symm
    exact qpow_well_defined (mul_ne_zero r.den_nz s.den_nz) (by grind)
  · symm
    exact qpow_well_defined (mul_ne_zero r.den_nz s.den_nz) (by grind)


theorem qpow_right_anti (p : M) : Antitone (fun r : ℚ ↦ p ^ r) := by
  intro r s hrs
  simp only
  by_cases! hp1 : p = 1
  · rw [hp1, one_qpow ,one_qpow]
  by_cases! hr : r < 0
  · rw [nonpos_qpow p r (le_of_lt hr)]
    exact le_one _
  obtain ⟨t, ht⟩ := exists_add_of_le hrs
  rw [ht, qpow_add _ _ _ hr (by grind)]
  exact mul_le_left _ _



variable [MulArchimedeanDualWithZero M]

theorem qpow_right_inj (p : M) (r s : ℚ) (hpr :  IsNontrivial (p ^ r)) (h : p ^ r = p ^ s) :
    r = s := by
  have hr : r > 0 := by
    rw [gt_iff_lt, ← Rat.num_pos]
    exact pos_of_nontrivial_qpow p r hpr
  have hs : s.num ≥ 0 := by
    rw [ge_iff_le, Rat.num_nonneg]
    refine le_of_lt ?_
    rw [← Rat.num_pos]
    rw [h] at hpr
    exact pos_of_nontrivial_qpow p s hpr
  have hrsd := mul_ne_zero r.den_nz s.den_nz
  have hrs : r.num * (r.den * s.den) = r.den * (r.num.toNat * s.den) := by
    grind [Int.toNat_of_nonneg (Rat.num_nonneg.mpr (le_of_lt hr))]
  have hrs' : s.num * (r.den * s.den) = s.den * (s.num.toNat * r.den) := by
    grind [Int.toNat_of_nonneg hs]
  rw [qpow_well_defined hrsd hrs, qpow_well_defined hrsd hrs'] at h
  have h1 : ipow p (r.den * s.den) ≠ 1 := by
    rw [ne_eq, ipow_eq_one_iff]
    contrapose! hpr
    simp only [hpr, one_qpow, IsNontrivial, ne_eq, not_true_eq_false, and_false,
      not_false_eq_true]
  have h0 : ipow p (r.den * s.den) ^ (r.num.toNat * s.den) ≠ 0 := by
    rw [← qpow_well_defined hrsd hrs]
    exact hpr.1
  apply npow_right_inj _ _ _ h1 h0 at h
  rw [Rat.eq_iff_mul_eq_mul]
  rw [← Int.toNat_of_nonneg (Rat.num_nonneg.mpr (le_of_lt hr)),
    ← Int.toNat_of_nonneg hs]
  exact_mod_cast h

theorem qpow_strictAnti (p : M) (r s : ℚ) (hr : IsNontrivial (p ^ r))
    (hrs : s < r) : p ^ r < p ^ s := by
  refine lt_of_le_of_ne ?_ ?_
  · exact qpow_right_anti p (le_of_lt hrs)
  contrapose! hrs
  apply qpow_right_inj _ _ _ hr at hrs
  exact le_of_eq hrs


lemma qpow_denseRange (p : M) (hpnt : IsNontrivial p) : DenseRange (fun r : ℚ ↦ p ^ r) := by
  by_cases! hM : ¬Nontrivial M
  · rw [not_nontrivial_iff_subsingleton] at hM
    exact Function.Surjective.denseRange <| Function.surjective_to_subsingleton _
  rw [denseRange_iff_closure_range, ← Set.compl_empty_iff]
  by_contra!
  have hc : IsClosed (closure (Set.range fun r : ℚ ↦ p ^ r)) := isClosed_closure
  rw [← isOpen_compl_iff] at hc
  obtain ⟨a, b, hab, ho, hac, hbc⟩ := IsOpen.exists_Ioo_subset_mem_closure hc this
    (by
      simp only [Set.mem_compl_iff, mem_closure_iff_seq_limit, Set.mem_range, not_exists, not_and,
        not_forall, not_not]
      use (fun n ↦ p ^ (n : ℚ))
      simp only [exists_prop]
      constructor
      · grind
      · simp only [qpow_eq_npow]
        exact npow_tendsto_bot _ hpnt.2
      ) (by
      simp only [Set.mem_compl_iff, not_not]
      apply subset_closure
      simp only [Set.mem_range]
      use 0
      rw [qpow_zero, one_eq_top])
  simp only [Set.mem_compl_iff, not_not] at hac hbc
  clear hc this
  have hc : ∀ n : ℕ, (p ^ (1 / (n + 1 : ℚ))) * b ∈ closure (Set.range fun r : ℚ ↦ p ^ r) := by
    intro n
    let S : Subsemigroup M := ⟨Set.range (fun r : ℚ ↦ p ^ r), by
      simp only [Set.mem_range, forall_exists_index]
      intro q q' r hpr r' hpr'
      by_cases! hr0 : r < 0
      · apply le_of_lt at hr0
        rw [(qpow_eq_one_iff_nonpos _ _ hpnt.2).mpr hr0] at hpr
        use r'
        grind
      by_cases! hr0' : r' < 0
      · apply le_of_lt at hr0'
        rw [(qpow_eq_one_iff_nonpos _ _ hpnt.2).mpr hr0'] at hpr'
        use r
        grind
      use (r + r')
      rw [qpow_add _ _ _ hr0 hr0', hpr, hpr']⟩
    rw [show (Set.range fun r : ℚ ↦ p ^ r) = ↑S by rfl,
      ← Subsemigroup.coe_topologicalClosure]
    refine mul_mem ?_ ?_
    · simp only [← SetLike.mem_coe, Subsemigroup.coe_topologicalClosure,
        Subsemigroup.coe_set_mk, S]
      apply subset_closure
      grind
    · simp [← SetLike.mem_coe, Subsemigroup.coe_topologicalClosure, S, hbc]
  have hoo : ∃ n : ℕ, (p ^ (1 / (n + 1 : ℚ))) * b ∈ Set.Ioo a b := by
    have hip := ipow_tendsto_one p hpnt.1
    apply Filter.Tendsto.mul_const b at hip
    simp only [one_mul, tendsto_order, Filter.eventually_atTop, gt_iff_lt] at hip
    obtain ⟨r, hr⟩ := hip.1 a hab
    specialize hr ⌈r⌉₊ <| Nat.le_ceil r
    use ⌈r⌉₊
    have hb : b ≠ 0 := by grind [nonneg a, pos_iff_ne_zero']
    have hp : ipow p (⌈r⌉₊ + 1) ≠ 1 := by
      rw [ne_eq, ipow_eq_one_iff]
      exact hpnt.2
    norm_cast
    rw [qpow_eq_ipow _ _ (by grind)]
    grind [mul_lt_right _ _ hp hb]
  grind

lemma qpow_between (p q q' : M) (hpnt : IsNontrivial p) (h : q < q') : ∃ s : ℚ, q < p ^ s ∧ p ^ s < q' := by
  have hd := qpow_denseRange p hpnt
  have hM := nontrivial_of_lt q q' h
  rw [DenseRange, dense_iff_exists_between] at hd
  obtain ⟨p', hp', hqp, hqp'⟩ := hd q q' h
  grind

end Qpow
