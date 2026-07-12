/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.Basic.Defs
import Tnorms.Examples

/-!
TODOs:
  * Put nilpotent minimum in the ordering when it is added
  * Is PartialOrder the strongest order typeclass we can put on here?
    In particular, can we do some lattice type operations?
-/

namespace Tnorm

variable {M : Type*} [CompleteLinearOrder M] [TopologicalSpace M]

instance : PartialOrder (Tnorm M) where
  le := fun T₁ T₂ ↦ T₁.mul ≤ T₂.mul
  le_refl := by simp
  le_trans := by grind
  le_antisymm := by
    intro T₁ T₂ h h'
    ext a b
    exact le_antisymm (h a b) (h' a b)

variable [OrderTopology M]

instance : OrderTop (Tnorm M) where
  top := minTnorm (M := M)
  le_top := by
    intro T a b
    simp [show (minTnorm M).mul a b = min a b by rfl]
    constructor
    · exact mul_le_left _ _
    · exact mul_le_right _ _

noncomputable
instance : OrderBot (Tnorm M) where
  bot := drasticTnorm M
  bot_le := by
    intro T p q
    have hmul : (drasticTnorm M).mul p q =
        if p = ⊤ then q else if q = ⊤
        then p else ⊥ := by rfl
    rw [hmul]
    split_ifs with hp hq
    · simp [hp, ← one_eq_top, Mul.mul_eq_hMul]
    · simp [hq, ← one_eq_top, Mul.mul_eq_hMul]
    · exact bot_le

theorem top_eq_min : (⊤ : Tnorm M) = minTnorm M := by rfl
theorem bot_eq_drastic : (⊥ : Tnorm M) = drasticTnorm M := by rfl

open unitInterval

theorem prod_lt_min : prodTnorm < minTnorm I := by
  rw [← top_eq_min, lt_top_iff_ne_top]
  by_contra h
  let p : I := ⟨1 / 2, by norm_num⟩
  have hpm : p * p = (minTnorm I).mul p p := by
    rw [top_eq_min] at h
    rw [← h]
    rfl
  have h2 : 1 / (2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
  conv_lhs at hpm => unfold p HMul.hMul instHMul Mul.mul; simp only [Set.Icc.instMul, h2]
  conv_rhs at hpm => simp only [HMul.hMul, Mul.mul, min_self, Subtype.mk.injEq, p]
  simp at hpm

theorem luk_lt_prod : lukTnorm < prodTnorm := by
  refine lt_of_le_of_ne ?_ ?_
  · intro ⟨p, hp⟩ ⟨q, hq⟩
    simp at hp hq
    simp [Mul.mul]
    constructor
    · nlinarith
    · nlinarith
  · suffices @Nilpotent I _ lukMonoid _ ∧ ¬ Nilpotent I by
      by_contra! h
      obtain ⟨nl, ni⟩ := this
      have h2 : lukMonoid = prodTnorm.toCommMonoidWithZero := by
        rw [← h]
        rfl
      rw [h2] at nl
      contradiction
    constructor
    · infer_instance
    · by_contra h
      let p : I := ⟨1/2, by norm_num⟩
      have hp : IsNilpotent p := h.nilpt p (by grind)
      simp [IsNilpotent] at hp
      grind [coe_ne_zero]

theorem drastic_lt_luk : drasticTnorm I < lukTnorm := by
  rw [← bot_eq_drastic, bot_lt_iff_ne_bot]
  by_contra h
  let p : I := ⟨3 / 4, by norm_num⟩
  have hp1 : p ≠ 1 := by
    unfold p
    rw [show (1 : I) = ⟨(1 : ℝ), by norm_num⟩ by rfl, ne_eq, Subtype.mk_eq_mk]
    norm_num
  rw [bot_eq_drastic] at h
  have hdl : (drasticTnorm I).mul p p = lukTnorm.mul p p := by rw [h]
  have hdp : (drasticTnorm I).mul p p = 0 := by
    simp [Mul.mul, ← one_eq_top, hp1, zero_eq_bot]
  have hlp : lukTnorm.mul p p = ⟨1/2, by norm_num⟩ := by
    simp [Mul.mul, p]
    norm_num
  grind [coe_ne_zero]


end Tnorm
