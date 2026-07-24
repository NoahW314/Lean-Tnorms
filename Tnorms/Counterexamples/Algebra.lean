/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.Examples



inductive CE where
  | bot
  | off1
  | off2
  | main (n : ℕ)

abbrev CEMul : CE → CE → CE
  | a, .main 0 => a
  | .main 0, a => a
  | .main a, .main b => .main (a + b)
  | _, _ => .bot

instance : Mul CE := ⟨CEMul⟩

@[simp, grind =]
lemma CE.mul_def (a b : CE) : a * b = CEMul a b := rfl

instance : CommMonoidWithZero CE where
  one := .main 0
  zero := .bot
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c
    all_goals try rfl
    all_goals rename_i n; cases n
    all_goals try rfl
    all_goals rename_i n m; cases n
    all_goals try rfl
    rename_i n k; cases n
    · rfl
    · simp [CEMul]
      ring
  mul_comm a b := by
    cases a <;> cases b
    all_goals try rfl
    all_goals rename_i n; cases n
    all_goals try rfl
    · rename_i n
      cases n <;> rfl
    · rename_i n m
      cases n
      · rfl
      · rename_i n
        simp [CEMul]
        ring
  one_mul a := by
    cases a <;> try rfl
    rename_i a
    cases a <;> rfl
  mul_one a := by
    cases a <;> try rfl
  zero_mul a := by
    cases a <;> try rfl
    rename_i a
    cases a <;> rfl
  mul_zero a := by
    cases a <;> try rfl
    rename_i a
    cases a <;> rfl

abbrev Le : CE → CE → Prop
  | .bot, _ => True
  | .off1, .off1 => True
  | .off1, .main 0 => True
  | .off1, _ => False
  | .off2, .off2 => True
  | .off2, .off1 => True
  | .off2, .main 0 => True
  | .off2, _ => False
  | .main n, .main m => n ≥ m
  | .main _, _ => False

open Classical in
noncomputable
instance : PartialOrder CE where
  le := Le
  le_refl a := by grind
  le_trans a b c hab hbc := by grind
  le_antisymm a b hab hba := by grind

@[simp, grind =]
lemma CE.le_def (a b : CE) : (a ≤ b) = (Le a b) := rfl

instance : BoundedOrder CE where
  top := .main 0
  le_top a := by grind
  bot := .bot
  bot_le := by grind

open Classical in
noncomputable
instance : SupSet CE where
  sSup s := if s = ∅ then .bot else
            if s = {.bot} then .bot else
            if s = {.off1} then .off1 else
            if s = {.off2} then .off2 else
            if s = {.bot, .off1} then .off1 else
            if s = {.bot, .off2} then .off2 else
            if s = {.off1, .off2} then .off1 else
            if s = {.bot, .off2, .off1} then .off1 else
            if .off1 ∈ s then .main 0 else
            if .off2 ∈ s then .main 0 else .main (sInf {n : ℕ | .main n ∈ s})

lemma not_subset_bot_off_off (s : Set CE) (h : s ≠ ∅)
    (h1 : s ≠ {CE.bot}) (h2 : s ≠ {CE.off1}) (h3 : s ≠ {CE.off2})
    (h12 : s ≠ {CE.bot, CE.off1}) (h13 : s ≠ {CE.bot, CE.off2})
    (h23 : s ≠ {CE.off1, CE.off2}) (h123 : s ≠ {CE.bot, CE.off2, CE.off1}) :
    ¬ s ⊆ {CE.bot, CE.off2, CE.off1} := by
  simp only [Set.subset_insert_iff, Set.subset_singleton_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    and_imp, reduceCtorEq, not_false_eq_true, and_true, not_or, not_forall, not_and]
  constructor
  · grind
  · intro hb
    constructor
    · grind
    · grind

set_option linter.flexible false in
open Classical in
noncomputable
instance : CompleteLattice CE := by
  refine completeLatticeOfSup _ ?_
  intro s
  unfold IsLUB IsLeast upperBounds lowerBounds sSup instSupSetCE
  simp only
  split_ifs
  all_goals rename_i hs; simp [hs, Le]
  · grind
  · constructor
    · grind
    · intro a h
      suffices .off1 ≤ a ∧ ∃ n, .main n ≤ a by grind
      constructor
      · exact h hs
      · have hs' : ¬ s ⊆ {CE.bot, CE.off2, CE.off1} := by
          rename_i h' h1 h2 h3 h12 h13 h23 h123
          exact not_subset_bot_off_off s h' h1 h2 h3 h12 h13 h23 h123
        obtain ⟨n, hn⟩ : ∃ n, .main n ∈ s := by
          contrapose! hs'
          intro b hb
          cases b with
          | bot => simp
          | off1 => simp
          | off2 => simp
          | main n =>
            specialize hs' n
            contradiction
        use n
        exact h hn
  · constructor
    · grind
    · intro a h
      suffices .off2 ≤ a ∧ ∃ n, .main n ≤ a by grind
      constructor
      · exact h hs
      · have hs' : ¬ s ⊆ {CE.bot, CE.off2, CE.off1} := by
          rename_i h' h1 h2 h3 h12 h13 h23 h123 hs'
          exact not_subset_bot_off_off s h' h1 h2 h3 h12 h13 h23 h123
        obtain ⟨n, hn⟩ : ∃ n, .main n ∈ s := by
          contrapose! hs'
          intro b hb
          cases b with
          | bot => simp
          | off1 => simp
          | off2 => simp
          | main n =>
            specialize hs' n
            contradiction
        use n
        exact h hn
  · constructor
    · intro a ha
      by_cases! hab : a = .bot
      · subst hab
        simp
      · obtain ⟨n, hn⟩ : ∃ n, a = .main n := by
          contrapose! hab
          cases a with
          | bot => rfl
          | off1 => contradiction
          | off2 => contradiction
          | main n =>
            specialize hab n
            contradiction
        subst hn
        simp
        refine Nat.sInf_le ?_
        simp [ha]
    · intro a h
      obtain ⟨n, hn⟩ : ∃ n, .main n ∈ s := by
        obtain ⟨b, hb⟩ : ∃ b, b ∈ s := by grind
        cases b with
        | bot =>
          clear h
          rename_i _ hs' _ _ _ _ _ _ hos
          contrapose! hs'
          ext b
          cases b with
          | bot => simp [hb]
          | off1 => simp [hos]
          | off2 => simp [hs]
          | main n => simp [hs' n]
        | off1 => contradiction
        | off2 => contradiction
        | main n => use n
      cases a with
      | bot =>
        specialize h hn
        simp at h
      | off1 =>
        specialize h hn
        simp at h
      | off2 =>
        specialize h hn
        simp at h
      | main m =>
        refine le_csInf (α := ℕ) ?_ ?_
        · use n
          simp [hn]
        · intro b hb
          rw [Set.mem_setOf_eq] at hb
          exact h hb

noncomputable
instance : TopologicalSpace CE := Preorder.topology _

instance : OrderTopology CE := ⟨rfl⟩

instance : IsOrderedMonoid CE where
  mul_le_mul_left a b hab c := by
    cases a <;> cases b <;> cases c
    all_goals grind

instance : NoNontrivialIdempotents CE where
  no_idem a ha := by grind [IsIdempotentElem]

lemma main_succ_eq_Ioo (n : ℕ) :
    {CE.main (n + 1)} = Set.Ioo (CE.main (n + 2)) (CE.main n) := by
  ext x
  cases x <;> simp [lt_iff_le_and_ne]
  lia

lemma main_zero_eq_Ioi_main_one : {CE.main 0} = Set.Ioi (CE.main 1) := by
  ext x
  cases x <;> simp [lt_iff_le_and_ne]
  lia

lemma off1_eq_Ioo : {CE.off1} = Set.Ioo CE.off2 (CE.main 0) := by
  ext x
  cases x <;> simp only [Set.mem_singleton_iff, reduceCtorEq, Set.mem_Ioo, lt_iff_le_and_ne,
    CE.le_def, Le, ge_iff_le, ne_eq, not_false_eq_true, and_true, zero_le, CE.main.injEq, true_and,
    false_iff, not_and, Decidable.not_not]
  rename_i n
  cases n with
  | zero => simp
  | succ n => simp

lemma off2_eq_Ioo : {CE.off2} = Set.Ioo CE.bot CE.off1 := by
  ext x
  cases x <;> simp [lt_iff_le_and_ne]

lemma bot_eq_Iio_off : {CE.bot} = Set.Iio CE.off2 := by
  ext x
  cases x <;> simp [lt_iff_le_and_ne]

lemma isOpen_bot : IsOpen {CE.bot} := by
  rw [bot_eq_Iio_off]
  exact isOpen_Iio' _

lemma isOpen_off1 : IsOpen {CE.off1} := by
  rw [off1_eq_Ioo]
  exact isOpen_Ioo' _ _

lemma isOpen_off2 : IsOpen {CE.off2} := by
  rw [off2_eq_Ioo]
  exact isOpen_Ioo' _ _

lemma isOpen_main (n : ℕ) : IsOpen {CE.main n} := by
  cases n with
  | zero =>
    rw [main_zero_eq_Ioi_main_one]
    exact isOpen_Ioi' _
  | succ n =>
    rw [main_succ_eq_Ioo]
    exact isOpen_Ioo' _ _

instance : DiscreteTopology CE := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro a
  cases a with
  | bot => exact isOpen_bot
  | off1 => exact isOpen_off1
  | off2 => exact isOpen_off2
  | main n => exact isOpen_main n

@[simp]
lemma main_one_pow (n : ℕ) : (CE.main 1) ^ n = CE.main n := by
  induction n with
  | zero =>
    simp
    rfl
  | succ n ih =>
    rw [pow_succ, ih]
    cases n with
    | zero => rfl
    | succ n => rfl

-- the `InfConvergenceClass` in `exists_pow_tendsto` is necessary
example : ∀ q : CE, ¬ Filter.Tendsto ((CE.main 1) ^ ·) Filter.atTop (nhds q) := by
  intro q
  cases q with
  | bot =>
    have hs := isOpen_bot
    rw [isOpen_singleton_iff_nhds_eq_pure] at hs
    simp only [main_one_pow, hs, Filter.tendsto_pure, reduceCtorEq, Filter.eventually_atTop,
      imp_false, not_le, not_exists, not_forall, not_lt]
    intro n
    use n
  | off1 =>
    have hs := isOpen_off1
    rw [isOpen_singleton_iff_nhds_eq_pure] at hs
    simp only [main_one_pow, hs, Filter.tendsto_pure, reduceCtorEq, Filter.eventually_atTop,
      imp_false, not_le, not_exists, not_forall, not_lt]
    intro n
    use n
  | off2 =>
    have hs := isOpen_off2
    rw [isOpen_singleton_iff_nhds_eq_pure] at hs
    simp only [main_one_pow, hs, Filter.tendsto_pure, reduceCtorEq, Filter.eventually_atTop,
      imp_false, not_le, not_exists, not_forall, not_lt]
    intro n
    use n
  | main n =>
    have hs := isOpen_main n
    rw [isOpen_singleton_iff_nhds_eq_pure] at hs
    simp only [main_one_pow, hs, Filter.tendsto_pure, CE.main.injEq, Filter.eventually_atTop,
      not_exists, not_forall]
    intro m
    use (max n m) + 1
    grind


-- Shows that CE is not `MulArchimedeanDualWithZero` and thus that the `InfConvergenceClass`
--    in the instance which uses `exists_pow_tendsto` is needed.

#synth ConditionallyCompletePartialOrderInf CE
#synth OrderTopology CE
#synth IsOrderedMonoid CE
#synth RightContinuousMul CE
#synth T2Space CE
#synth IsTopOneClass CE
#synth OrderTop CE
#synth NoNontrivialIdempotents CE

theorem CE_not_arch : ¬ MulArchimedeanDualWithZero CE := by
  rw [mulArchimedeanDualWithZero_iff]
  push Not
  use .off1, .main 1
  simp [lt_iff_le_and_ne, CE.le_def, Le, Top.top]
