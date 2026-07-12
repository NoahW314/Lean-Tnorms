/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib

/-!
TODOs:
  * Use IsZeroBotClass
  * Make IsOneTopClass and API and relate it to ZeroLEOneClass, IsZeroBotClass, IsOneBotClass
  * Move IsNontrivial to Basic.Defs?
  * File docstring
-/

abbrev IsNontrivial {M : Type*} [Zero M] [One M] (p : M) := p ≠ 0 ∧ p ≠ 1


class OneTop (M : Type*) [LE M] [One M] where
  le_one : ∀ {p : M},  p ≤ 1
lemma le_one {M : Type*} [LE M] [One M] [OneTop M] (p : M) : p ≤ 1 := OneTop.le_one
lemma mul_le_left {M : Type*} [PartialOrder M] [CommMonoid M] [IsOrderedMonoid M] [OneTop M]
    (p q : M) : p * q ≤ p := by
  nth_rw 2 [← mul_one p]
  exact mul_le_mul_right (le_one q) p
lemma mul_le_right {M : Type*} [PartialOrder M] [CommMonoid M] [IsOrderedMonoid M] [OneTop M]
    (p q : M) : p * q ≤ q := by
  nth_rw 2 [← one_mul q]
  exact mul_le_mul_left (le_one p) q

instance {M : Type*} [LE M] [One M] [OneTop M] [Zero M] : ZeroLEOneClass M where
  zero_le_one := le_one 0
lemma one_eq_top {M : Type*} [PartialOrder M] [One M] [OrderTop M] [OneTop M] : (1 : M) = ⊤ := by
  rw [eq_top_iff]
  exact le_one _
@[reducible]
def OneTop.toOrderTop {M : Type*} [LE M] [One M] [OneTop M] : OrderTop M where
  top := 1
  le_top := by intro a; exact le_one


lemma nonneg {M : Type*} [PartialOrder M] [CommMonoidWithZero M] [IsOrderedMonoid M]
    [ZeroLEOneClass M] (p : M) : 0 ≤ p := by
  have := mul_le_mul_left zero_le_one p
  simp_all
lemma le_zero_iff_zero {M : Type*} [PartialOrder M] [CommMonoidWithZero M] [IsOrderedMonoid M]
    [ZeroLEOneClass M] (p : M) : p ≤ 0 ↔ p = 0 := by
  constructor
  · intro hp
    exact antisymm hp (nonneg p)
  · grind
lemma pos_iff_ne_zero' {M : Type*} [PartialOrder M] [CommMonoidWithZero M] [IsOrderedMonoid M]
    [ZeroLEOneClass M]
    (p : M) : 0 < p ↔ p ≠ 0 := by
  constructor
  · intro hp
    exact ne_of_gt hp
  · intro hp
    refine lt_of_le_of_ne' (nonneg p) hp


lemma zero_eq_bot {M : Type*} [PartialOrder M] [CommMonoidWithZero M] [IsOrderedMonoid M]
    [OrderBot M] [OneTop M] : (0 : M) = ⊥ := by
  rw [eq_bot_iff]
  exact nonneg _
