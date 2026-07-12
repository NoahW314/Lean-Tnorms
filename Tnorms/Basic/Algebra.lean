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

class ConditionalCancellative (M : Type*) [Mul M] [Zero M] where
  cancel_of_mul_ne_zero : ∀ {p q r : M}, p * r ≠ 0 → p * q = p * r → q = r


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

--     sorry

-- end NotCancel

@[mk_iff]
class MulArchimedeanDualWithZero (M : Type*) [CommMonoidWithZero M] [PartialOrder M] where
  arch : ∀ {x y : M}, 0 < x → y < 1 → ∃ n : ℕ, y ^ n < x

-- lemma archimedean_iff {M : Type*} [CommMonoidWithZero M] [PartialOrder M] :
--     MulArchimedeanDualWithZero M ↔ ∀ {x y : M}, 0 < x → y < 1 → ∃ n : ℕ, y ^ n < x := by
--   constructor
--   · exact fun a x y a_1 a_2 ↦ MulArchimedeanDualWithZero.arch a_1 a_2
--   · exact fun a ↦ { arch := a}

lemma npow_tendsto_bot {M : Type*} [TopologicalSpace M] [PartialOrder M] [OrderBot M]
    [OrderTopology M] [CommMonoidWithZero M] [IsOrderedMonoid M] [OneTop M]
    [MulArchimedeanDualWithZero M]
    (p : M) (hp : p ≠ 1) :
    Filter.Tendsto (fun n : ℕ ↦ p ^ n) Filter.atTop (nhds ⊥) := by
  simp [tendsto_order]
  intro q hq
  apply lt_of_le_of_ne (le_one p) at hp
  rw [← zero_eq_bot] at hq
  obtain ⟨n, hn⟩ := MulArchimedeanDualWithZero.arch hq hp
  use n
  intro k hk
  refine lt_of_le_of_lt ?_ hn
  exact pow_right_anti₀ (nonneg p) (le_one p) hk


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
