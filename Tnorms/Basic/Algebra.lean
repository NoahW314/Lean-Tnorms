/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.Util.ZeroOne

/-!
The goal of this file is to define some properties that T-norms might possess and prove
  relationships between these properties.  See (Triangular Norms I, Sec 6) for an outline
  of what we want to prove.

TODO:
  * General proof cleanup
  * File docstring
  * Use the mathlib standard typeclasses and not our abbrevs
  * Place the new typeclasses under the defs file
  * Generate additive version when applicable
  * Weaken LinearOrder (and other) typeclass assumptions when possible
  * Redefine ConditionalCancellative to work with noncommutative things?
    Or make it explicitly commutative by adding a left and right property to the def
  * Prove more relations between things here.
    * Prove that ConditionalCancellative + NoZeroDivisors ↔ IsCancelMulZero (under MulZeroClass M)
    * In general, just start with a single typeclass and think about all the implications.
      Be more structured

-/

abbrev StrictlyMonotone := MulPosStrictMono
abbrev Cancellative := IsCancelMulZero


instance [LinearOrder M] [Nontrivial M] [DenselyOrdered M] : Infinite M where
  not_finite fin := by
    expose_names
    have : LocallyFiniteOrder M := (Fintype.ofFinite M).toLocallyFiniteOrder
    rw [LocallyFiniteOrder.denselyOrdered_iff_subsingleton,
      ← not_nontrivial_iff_subsingleton] at inst_2
    contradiction

section NontrivialZeroOne

variable [Zero M] [One M]

instance [NontrivialZeroOne M] : Nontrivial M where
  exists_pair_ne := by
    obtain ⟨a, ha0, ha1⟩ := NontrivialZeroOne.exists_ne (M := M)
    use a, 0

instance [Infinite M] : NontrivialZeroOne M where
  exists_ne := by
    classical obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset {(0 : M), (1 : M)}
    simp at ha
    use a

theorem nontrivialZeroOne_of_card_ge_three [Fintype M] (h : 2 < Fintype.card M) :
    NontrivialZeroOne M := by
  rw [Fintype.two_lt_card_iff] at h
  refine NontrivialZeroOne.mk ?_
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h
  by_cases! ha : a ≠ 0 ∧ a ≠ 1
  · use a
  by_cases! hb : b ≠ 0 ∧ b ≠ 1
  · use b
  use c
  grind


-- section NotCancel

-- variable {M : Type*} [Mul M] [Zero M]

-- instance [ConditionalCancellative M] [NoZeroDivisors M] : IsCancelMulZero M where
--   mul_left_cancel_of_ne_zero := by
--     intro a ha b c h
--     simp only at h
--     by_cases! hbc : b = 0 ∧ c = 0
--     · rw [hbc.1, hbc.2]
--     refine ConditionalCancellative.cancel_of_mul_ne_zero ?_ h
--     contrapose! ha
--     rw [ha] at h
--     apply NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero at h
--     apply NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero at ha
--     tauto
--   mul_right_cancel_of_ne_zero := by
--     sorry

-- variable {M : Type*}

-- instance [MulZeroClass M] [IsCancelMulZero M] : NoZeroDivisors M := inferInstance

-- instance [MulZeroClass M] [IsCancelMulZero M] : ConditionalCancellative M where
--   cancel_of_mul_ne_zero := by
--     intro a b c hac h

instance [Nontrivial M] [SubsingletonZeroOne M] : NeZero (1 : M) where
  out := by
    rename_i hn hs
    contrapose! hn
    rw [subsingleton_iff]
    intro a b
    have ha := SubsingletonZeroOne.allEq_zero_or_one a
    have hb := SubsingletonZeroOne.allEq_zero_or_one b
    grind


instance [PartialOrder M] [TopologicalSpace M] [OrderTopology M] [Mul M] [SubsingletonZeroOne M]
    [ZeroLEOneClass M] : ContinuousMul M := by
  by_cases! hS : Subsingleton M
  · infer_instance
  suffices DiscreteTopology M by infer_instance
  rw [discreteTopology_iff_isOpen_singleton]
  intro a
  rcases SubsingletonZeroOne.allEq_zero_or_one a with h | h
  · subst h
    have h : {(0 : M)} = Set.Iio 1 := by
      ext x
      constructor
      · grind [zero_lt_one]
      · simp only [Set.mem_Iio, Set.mem_singleton_iff]
        intro hx
        exact eq_zero_of_ne_one hx.ne
    exact h ▸ isOpen_Iio' _
  · subst h
    have h : {(1 : M)} = Set.Ioi 0 := by
      ext x
      constructor
      · grind [zero_lt_one]
      · simp only [Set.mem_Ioi, Set.mem_singleton_iff]
        intro hx
        exact eq_one_of_ne_zero hx.ne'
    exact h ▸ isOpen_Ioi' _

end NontrivialZeroOne

-- end NotCancel

@[mk_iff]
class MulArchimedeanDualWithZero (M : Type*) [CommMonoidWithZero M] [PartialOrder M] where
  arch : ∀ {x y : M}, 0 < x → y < 1 → ∃ n : ℕ, y ^ n < x

-- lemma archimedean_iff {M : Type*} [CommMonoidWithZero M] [PartialOrder M] :
--     MulArchimedeanDualWithZero M ↔ ∀ {x y : M}, 0 < x → y < 1 → ∃ n : ℕ, y ^ n < x := by
--   constructor
--   · exact fun a x y a_1 a_2 ↦ MulArchimedeanDualWithZero.arch a_1 a_2
--   · exact fun a ↦ { arch := a}

instance [LinearOrder M] [Mul M] [Zero M] [IsBotZeroClass M] [PosMulStrictMono M] :
    IsLeftCancelMulZero M where
  mul_left_cancel_of_ne_zero := by
    intro p hp q r hqr
    rw [← pos_iff_ne_zero] at hp
    wlog h : q ≤ r
    · push Not at h
      exact (this hp hqr.symm h.le).symm
    · refine eq_of_le_of_not_lt h ?_
      contrapose! hqr
      exact ne_of_lt <| mul_lt_mul_of_pos_left hqr hp

instance [LinearOrder M] [Mul M] [Zero M] [MulPosStrictMono M] [IsBotZeroClass M] :
    IsRightCancelMulZero M where
  mul_right_cancel_of_ne_zero := by
    intro p hp q r hqr
    rw [← pos_iff_ne_zero] at hp
    wlog h : q ≤ r
    · push Not at h
      exact (this hp hqr.symm h.le).symm
    · refine eq_of_le_of_not_lt h ?_
      contrapose! hqr
      exact ne_of_lt <| mul_lt_mul_of_pos_right hqr hp

theorem MulPosStrictMon.toInfinite [PartialOrder M] [MulZeroOneClass M]
    [MulLeftMono M] [PosMulStrictMono M]
    [IsTopOneClass M] [NontrivialZeroOne M] :
    Infinite M where
  not_finite fin := by
    obtain ⟨a, ha0, ha⟩ := exists_covBy_of_wellFoundedLT (isBot_zero.not_isMax (α := M))
    have ha1 : a < 1 := by
      obtain ⟨b, hb⟩ := NontrivialZeroOne.exists_ne (M := M)
      rw [lt_one_iff_ne_one]
      contrapose! ha
      use b
      rwa [ha, pos_iff_ne_zero, lt_one_iff_ne_one]
    have ha02 : 0 < a * a := mul_pos ha0 ha0
    have ha2 : a * a < a := by
      conv_rhs => rw [← mul_one a]
      exact mul_lt_mul_of_pos_left ha1 ha0
    exact ha ha02 ha2

variable [Mul M] [Zero M] [Preorder M]

instance [Subsingleton M] : PosMulMono M where
  mul_le_mul_of_nonneg_left := by simp [nontriviality]

instance [Subsingleton M] : MulPosMono M where
  mul_le_mul_of_nonneg_right := by simp [nontriviality]

instance [Subsingleton M] : PosMulStrictMono M where
  mul_lt_mul_of_pos_left := by simp [nontriviality]

instance [Subsingleton M] : MulPosStrictMono M where
  mul_lt_mul_of_pos_right := by simp [nontriviality]

instance [Subsingleton M] : ConditionalCancellative M where
  right_cancel_of_mul_ne_zero := by simp
  left_cancel_of_mul_ne_zero := by simp

variable {M : Type*} [Preorder M] [MulZeroOneClass M] [SubsingletonZeroOne M]

instance : PosMulMono M where
  mul_le_mul_of_nonneg_left := by
    intro a ha b c h
    by_cases! ha0 : a = 0
    · simp [ha0]
    simp [eq_one_of_ne_zero ha0, h]

instance : MulPosMono M where
  mul_le_mul_of_nonneg_right := by
    intro a ha b c h
    by_cases! ha0 : a = 0
    · simp [ha0]
    simp [eq_one_of_ne_zero ha0, h]

instance : PosMulStrictMono M where
  mul_lt_mul_of_pos_left := by
    intro a ha b c h
    by_cases! ha0 : a = 0
    · grind
    simp [eq_one_of_ne_zero ha0, h]

instance : MulPosStrictMono M where
  mul_lt_mul_of_pos_right := by
    intro a ha b c h
    by_cases! ha0 : a = 0
    · grind
    simp [eq_one_of_ne_zero ha0, h]

instance : IsCancelMulZero M where
  mul_left_cancel_of_ne_zero := by
    intro a ha
    apply eq_one_of_ne_zero at ha
    exact ha ▸ isRegular_one.left
  mul_right_cancel_of_ne_zero := by
    intro a ha
    apply eq_one_of_ne_zero at ha
    exact ha ▸ isRegular_one.right

end Cancel


section Archimedean

lemma npow_tendsto_bot [TopologicalSpace M] [PartialOrder M] [OrderBot M]
    [OrderTopology M] [MonoidWithZero M] [PosMulMono M] [MulLeftMono M] [IsTopOneClass M]
    [MulArchimedeanDualWithZero M]
    (p : M) (hp : p ≠ 1) :
    Filter.Tendsto (fun n : ℕ ↦ p ^ n) Filter.atTop (nhds ⊥) := by
  simp only [tendsto_order, not_lt_bot, Filter.eventually_atTop, IsEmpty.forall_iff, implies_true,
    gt_iff_lt, true_and]
  intro q hq
  apply lt_of_le_of_ne (le_one p) at hp
  rw [← zero_eq_bot] at hq
  obtain ⟨n, hn⟩ := MulArchimedeanDualWithZero.arch hq hp
  use n
  intro k hk
  exact lt_of_le_of_lt (pow_right_anti₀ zero_le le_one hk) hn

-- Theorem 2.12
theorem arch_iff_lim_prop [PartialOrder M] [CommMonoidWithZero M] [TopologicalSpace M]
    [OrderTopology M] [IsOrderedMonoid M] [IsBotZeroClass M] :
    MulArchimedeanDualWithZero M ↔ ∀ {p : M}, p < 1 →
    Filter.Tendsto (p ^ ·) Filter.atTop (nhds 0) := by
  refine ⟨fun _ p hp1 ↦ ?_, fun h ↦ MulArchimedeanDualWithZero.mk ?_⟩
  · simp only [tendsto_order, not_lt_zero, Filter.eventually_atTop, IsEmpty.forall_iff,
      implies_true, gt_iff_lt, true_and]
    intro q hq
    obtain ⟨n, hn⟩ := MulArchimedeanDualWithZero.arch hq hp1
    use n
    intro m hnm
    refine lt_of_le_of_lt ?_ hn
    exact pow_le_pow_right_of_le_one' (le_of_lt hp1) hnm
  · intro x y hx hy
    specialize h hy
    simp only [tendsto_order, Filter.eventually_atTop, gt_iff_lt] at h
    obtain ⟨n, hn⟩ := h.2 x hx
    use n
    grind

-- Proposition 2.15 (v)
lemma arch_of_all_nilpt_els [PartialOrder M] [MonoidWithZero M]
    (h : ∀ p : M, p ≠ 1 → IsNilpotent p) : MulArchimedeanDualWithZero M where
  arch := by
    intro x y hx hy
    obtain ⟨n, hn⟩ := h y (ne_of_lt hy)
    grind

theorem isReduced_iff_noZeroDivisors_of_arch [SemilatticeInf M]
    [MonoidWithZero M] [MulLeftMono M] [MulRightMono M] [IsTopOneClass M]
    [MulArchimedeanDualWithZero M] :
    IsReduced M ↔ NoZeroDivisors M := by
  refine ⟨fun h ↦ NoZeroDivisors.mk ?_, fun h ↦ isReduced_of_noZeroDivisors⟩
  intro p q hpq
  suffices p ⊓ q = 0 by
    rw [isReduced_iff] at h
    contrapose! h
    obtain ⟨hp, hq⟩ := h
    use p
    constructor
    · have hp1 : p < 1 := by
        rw [lt_one_iff_ne_one]
        contrapose! hpq
        rwa [hpq, one_mul]
      have hq0 : 0 < q := by rwa [pos_iff_ne_zero]
      obtain ⟨n, hn⟩ := MulArchimedeanDualWithZero.arch hq0 hp1
      use n
      rw [← le_zero_iff, ← this]
      refine le_inf ?_ ?_
      · conv_rhs => rw [← pow_one p]
        have hn : n ≠ 0 := by
          contrapose! hn
          simp [hn, pow_zero]
        exact pow_right_anti₀ zero_le le_one (by lia)
      · exact hn.le
    · exact hp
  rw [isReduced_iff] at h
  refine h _ ?_
  use 2
  rw [pow_two, ← le_zero_iff, ← hpq]
  exact mul_le_mul' inf_le_left inf_le_right


instance [Preorder M] [MonoidWithZero M] [SubsingletonZeroOne M] :
    MulArchimedeanDualWithZero M where
  arch := by
    intro x y hx0 hy1
    use 1
    simp [eq_zero_of_ne_one hy1.ne, hx0]

end Archimedean


-- Example 2.10 (ii)
instance {M : Type*} [CommMonoidWithZero M] [Cancellative M] : ConditionalCancellative M where
  cancel_of_mul_ne_zero := by
    intro p q r hpr hp
    refine mul_left_cancel₀ ?_ hp
    contrapose! hpr
    rw [hpr, zero_mul]

-- Proposition 2.11 (i)
instance {M : Type*} [PartialOrder M] [CommMonoidWithZero M] [IsOrderedMonoid M]
    [Cancellative M] : StrictlyMonotone M where
  mul_lt_mul_of_pos_right := by
    intro p hp q r hqr
    refine lt_of_le_of_ne (mul_le_mul_left (le_of_lt hqr) p) ?_
    apply ne_of_gt at hp
    apply ne_of_lt at hqr
    contrapose! hqr
    exact mul_right_cancel₀ hp hqr



instance {M : Type*} [Preorder M] [CommMonoidWithZero M] [StrictlyMonotone M] :
    PosMulStrictMono M := by
  rw [posMulStrictMono_iff_mulPosStrictMono]
  infer_instance

instance {M : Type*} [LinearOrder M] [CommMonoidWithZero M] [IsOrderedMonoid M]
    [ZeroLEOneClass M] [StrictlyMonotone M] : IsLeftCancelMulZero M where
  mul_left_cancel_of_ne_zero := by
    intro p hp
    rw [← pos_iff_ne_zero'] at hp
    intro q r hqr
    simp only at hqr
    wlog h : q ≤ r
    · push Not at h
      specialize this hp hqr.symm (le_of_lt h)
      rw [this]
    · refine eq_of_le_of_not_lt h ?_
      contrapose! hqr
      exact ne_of_lt <| mul_lt_mul_of_pos_left hqr hp

instance {M : Type*} [LinearOrder M] [CommMonoidWithZero M] [IsOrderedMonoid M]
    [ZeroLEOneClass M] [StrictlyMonotone M] : Cancellative M := by
  rw [Cancellative, isCancelMulZero_iff]
  constructor
  · infer_instance
  · exact IsLeftCancelMulZero.to_isRightCancelMulZero


class NoNontrivialIdempotents (M : Type*) [CommMonoidWithZero M] where
  no_idem : ∀ p : M, p * p = p → ¬ IsNontrivial p

lemma noNontrivialIdempotents_iff {M : Type*} [CommMonoidWithZero M] :
    NoNontrivialIdempotents M ↔ ∀ p : M, p * p = p → ¬ IsNontrivial p := by
  constructor
  · exact fun a p b ↦ NoNontrivialIdempotents.no_idem p b
  · exact fun a ↦ { no_idem := a }

-- Proposition 2.5
theorem isReduced_iff_noZeroDivisors {M : Type*} [CommMonoidWithZero M]
    [LinearOrder M] [IsOrderedMonoid M] [ZeroLEOneClass M] :
    IsReduced M ↔ NoZeroDivisors M := by
  constructor
  · rw [noZeroDivisors_iff, isReduced_iff]
    intro h p q hpq
    suffices p ⊓ q = 0 by grind
    refine h _ ?_
    use 2
    rw [pow_two, ← le_zero_iff_zero, ← hpq]
    exact mul_le_mul' (min_le_left _ _) (min_le_right _ _)
  · intro h
    exact isReduced_of_noZeroDivisors

-- Proposition 2.11 (ii)
instance {M : Type*} [CommMonoidWithZero M] [Cancellative M] : NoNontrivialIdempotents M where
  no_idem := by
    simp only [not_and_or, not_not, ← IsIdempotentElem.iff_eq_zero_or_one,
      IsIdempotentElem, imp_self, implies_true]


instance {M : Type*} [PartialOrder M] [CommMonoidWithZero M] [IsOrderedMonoid M]
    [MulArchimedeanDualWithZero M] [OneTop M] :
    NoNontrivialIdempotents M where
  no_idem := by
    simp only [not_and, not_not]
    intro p hp h0
    rw [← pos_iff_ne_zero'] at h0
    by_contra!
    have h1 : p < 1 := lt_of_le_of_ne (le_one p) this
    have := MulArchimedeanDualWithZero.arch h0 h1
    rw [← IsIdempotentElem] at hp
    obtain ⟨n, hn⟩ := this
    cases n with
    | zero =>
      rw [pow_zero] at hn
      grind
    | succ n =>
      rw [IsIdempotentElem.pow_succ_eq _ hp] at hn
      grind




-- Theorem 2.12
theorem arch_iff_lim_prop {M : Type*} [PartialOrder M] [CommMonoidWithZero M] [TopologicalSpace M]
    [OrderTopology M] [IsOrderedMonoid M] [ZeroLEOneClass M] :
    MulArchimedeanDualWithZero M ↔ ∀ {p : M}, 0 < p → p < 1 →
    Filter.Tendsto (p ^ ·) Filter.atTop (nhds 0) := by
  constructor
  · intro _ p hp0 hp1
    simp only [tendsto_order, Filter.eventually_atTop, gt_iff_lt]
    constructor
    · intro q hq
      use 1
      intro n hn
      refine lt_of_lt_of_le hq ?_
      rw [← zero_pow ((pos_iff_ne_zero' n).mp hn)]
      exact pow_le_pow_left' (le_of_lt hp0) n
    · intro q hq
      obtain ⟨n, hn⟩ := MulArchimedeanDualWithZero.arch hq hp1
      use n
      intro m hnm
      suffices p ^ m ≤ p ^ n by exact lt_of_le_of_lt this hn
      exact pow_le_pow_right_of_le_one' (le_of_lt hp1) hnm
  · intro h
    refine MulArchimedeanDualWithZero.mk ?_
    intro x y hx hy
    by_cases! hy₀ : y = 0
    · use 1
      grind [pow_one]
    · rw [← pos_iff_ne_zero'] at hy₀
      specialize h hy₀ hy
      simp only [tendsto_order, Filter.eventually_atTop, gt_iff_lt] at h
      obtain ⟨n, hn⟩ := h.2 x hx
      use n
      grind




-- Proposition 2.15 (v)
lemma arch_of_all_nilpt_els {M : Type*} [PartialOrder M] [CommMonoidWithZero M]
    (h : ∀ p : M, p ≠ 1 → IsNilpotent p) : MulArchimedeanDualWithZero M := by
  refine MulArchimedeanDualWithZero.mk ?_
  intro x y hx hy
  specialize h y (ne_of_lt hy)
  obtain ⟨n, hn⟩ := h
  grind
