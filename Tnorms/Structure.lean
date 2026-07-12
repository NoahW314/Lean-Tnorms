/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.Basic.ContinuousAlgebra
import Tnorms.Examples
import Tnorms.PseudoInverse
import Tnorms.RealPow
import Tnorms.LeftContinuousArchimedean

/-!
TODOs:
  * General proof cleanup
  * File docstring
  * Weaken typeclasses?
-/

open RealPow ENNReal

variable {M N : Type*}
  [CommMonoidWithZero M] [CompleteLinearOrder M]
  [CommMonoidWithZero N] [CompleteLinearOrder N]

noncomputable
abbrev pow_map (p : M) (q : N) (a : ENNReal) :
  M → N := ((fun (r : ENNReal) ↦ q ^ r) ∘ (fun r ↦ a * r)) ∘
  (fun (r : ENNReal) ↦ p ^ r)⁻¹ᵃ

variable {M N : Type*}
  [TopologicalSpace M] [CompleteLinearOrder M] [DenselyOrdered M] [Tnorm M] [IsFuzzyLogic M]
    [MulArchimedeanDualWithZero M]
  [TopologicalSpace N] [CompleteLinearOrder N] [DenselyOrdered N] [Tnorm N] [IsFuzzyLogic N]
    [MulArchimedeanDualWithZero N]


theorem pow_map_bij {p : M} {q : N} {a : ENNReal}
    (hpnt : IsNontrivial p) (hqnt : IsNontrivial q) (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (h : a⁻¹ * ((fun (r : ℝ≥0∞) ↦ q ^ r)⁻¹ᵃ ⊥) = (fun (r : ℝ≥0∞) ↦ p ^ r)⁻¹ᵃ ⊥) :
    Function.Bijective (pow_map p q a) := by
  have ha : Function.Bijective (fun r ↦ a * r) := by
    simp [← IsUnit.isUnit_iff_mulLeft_bijective, ENNReal.isUnit_iff, ha0, hat]
  let f : ℝ≥0∞ ≃o ℝ≥0∞ := ⟨⟨fun r ↦ a * r, fun r ↦ a⁻¹ * r, by
    intro r
    simp [ENNReal.inv_mul_cancel_left ha0 hat], by
    intro r
    simp [ENNReal.mul_inv_cancel_left ha0 hat]⟩, by
    simp only [Equiv.coe_fn_mk]
    exact ENNReal.mul_le_mul_iff_right ha0 hat⟩
  constructor
  · refine comp_pseudoInvAnti_injective ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Antitone.comp_monotone (rpow_right_anti q) mul_right_mono
    · refine StrictAntiOn.comp_strictMonoOn (rpow_right_strictAntiOn' q hqnt) ?_ ?_
      · exact StrictMono.strictMonoOn (ENNReal.mul_right_strictMono ha0 hat) _
      · intro x
        simp
    · exact Function.Surjective.comp (rpow_right_surjective _ hqnt)
        (Function.Bijective.surjective ha)
    · rw [show (fun r ↦ a * r) = f by rfl, pseudoInvAnti_comp]
      simp [f, h]
    · exact rpow_right_anti p
    · exact rpow_right_continuous p hpnt.1
    · simp [one_eq_top]
    · rw [rpow_top _ hpnt.2, zero_eq_bot]
  · refine comp_pseudoInvAnti_surjective ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Antitone.comp_monotone (rpow_right_anti q) mul_right_mono
    · exact Continuous.comp (rpow_right_continuous q hqnt.1) (ENNReal.continuous_const_mul hat)
    · simp [one_eq_top]
    · simp [ENNReal.mul_top ha0, rpow_top _ hqnt.2, zero_eq_bot]
    · rw [show (fun r ↦ a * r) = f by rfl, pseudoInvAnti_comp]
      simp [f, h]
    · exact rpow_right_anti p
    · exact rpow_right_strictAntiOn' p hpnt

lemma rpow_pseudoInvAnti_strictAnti {p : M}  (hpnt : IsNontrivial p) :
    StrictAnti (fun (r : ℝ≥0∞) ↦ p ^ r)⁻¹ᵃ := by
  refine pseudoInvAnti_strictAnti ?_ ?_ (rpow_right_continuous _ hpnt.1) (rpow_right_anti _)
  · simp [rpow_top p hpnt.2, zero_eq_bot]
  · simp [one_eq_top]

-- TODO: should this be moved
omit [DenselyOrdered N] [MulArchimedeanDualWithZero N] [IsFuzzyLogic N]
lemma lt_rpow_mul_pseudoInvAnti {p x : M} {q : N} {a : ENNReal}
    (hpnt : IsNontrivial p) (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (h : a⁻¹ * ((fun (r : ℝ≥0∞) ↦ q ^ r)⁻¹ᵃ ⊥) = (fun (r : ℝ≥0∞) ↦ p ^ r)⁻¹ᵃ ⊥)
    (hx : ⊥ < x) : ⊥ < q ^ (a * (fun (r : ℝ≥0∞) ↦ p ^ r)⁻¹ᵃ x) := by
  refine lt_of_lt_pseudoInvAnti (rpow_right_anti q) ?_
  contrapose! hx
  rw [← ENNReal.inv_mul_le_iff ha0 hat, h] at hx
  contrapose! hx
  exact rpow_pseudoInvAnti_strictAnti hpnt hx

def rpow_addChar (p : M) (hp0 : p ≠ 0) : AddChar ℝ≥0∞ M where
  toFun := fun r ↦ p ^ r
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [RealPow.rpow_add _ _ _ hp0]

noncomputable
def pow_iso {p : M} {q : N} {a : ENNReal}
  (hpnt : IsNontrivial p) (hqnt : IsNontrivial q) (ha0 : a ≠ 0) (hat : a ≠ ⊤)
  (h : a⁻¹ * ((fun (r : ℝ≥0∞) ↦ q ^ r)⁻¹ᵃ ⊥) = (fun (r : ℝ≥0∞) ↦ p ^ r)⁻¹ᵃ ⊥) :
  M ≃*o N := ⟨⟨Equiv.ofBijective (pow_map p q a) (pow_map_bij hpnt hqnt ha0 hat h),
    by
    simp only [Equiv.toFun_as_coe, Equiv.ofBijective_apply, Function.comp_apply]
    intro x y
    by_cases! hxy : x * y = ⊥
    · rw [hxy, ← h, ENNReal.mul_inv_cancel_left ha0 hat,
        self_pseudoInvAnti_apply (rpow_right_anti _) (rpow_right_surjective _ hqnt)]
      rw [← RealPow.rpow_add _ _ _ hqnt.1, ← mul_add]
      suffices a * (fun r ↦ p ^ r)⁻¹ᵃ ⊥ ≤ a * ((fun r ↦ p ^ r)⁻¹ᵃ x + (fun r ↦ p ^ r)⁻¹ᵃ y) by
        apply rpow_right_anti q at this
        simp only at this
        rw [← h, ENNReal.mul_inv_cancel_left ha0 hat,
          self_pseudoInvAnti_apply (rpow_right_anti _) (rpow_right_surjective _ hqnt)] at this
        grind
      refine mul_right_mono ?_
      rw [show (fun r : ℝ≥0∞ ↦ p ^ r) = (rpow_addChar p hpnt.1) by rfl, ← hxy]
      exact pseudoInvAnti_mul_le_add _ (rpow_right_surjective _ hpnt) (rpow_right_anti _) x y
    rw [show (fun r : ℝ≥0∞ ↦ p ^ r) = (rpow_addChar p hpnt.1) by rfl]
    rw [← pseudoInvAnti_add_eq_mul (rpow_addChar p hpnt.1) (rpow_right_surjective _ hpnt) (rpow_right_anti _)
      (rpow_right_strictAntiOn' _ hpnt)]
    · rw [mul_add, RealPow.rpow_add _ _ _ hqnt.1]
    · simp [rpow_addChar, rpow_top _ hpnt.2, zero_eq_bot]
    · exact hxy
    ⟩,
    by
    simp only [Equiv.toFun_as_coe, Equiv.ofBijective_apply, Function.comp_apply]
    intro x y
    constructor
    · contrapose!
      intro hxy
      by_cases! hyb : y = ⊥
      · subst hyb
        rw [← h, ENNReal.mul_inv_cancel_left ha0 hat,
          self_pseudoInvAnti_apply (rpow_right_anti q) (rpow_right_surjective _ hqnt)]
        exact lt_rpow_mul_pseudoInvAnti hpnt ha0 hat h hxy
      refine rpow_right_strictAntiOn' _ hqnt ?_ ?_ ?_
      · simp only [ne_eq, Set.preimage_setOf_eq, Set.mem_setOf_eq]
        rw [eq_bot_iff]
        push Not
        exact lt_rpow_mul_pseudoInvAnti hpnt ha0 hat h (by grind)
      · simp only [ne_eq, Set.preimage_setOf_eq, Set.mem_setOf_eq]
        rw [eq_bot_iff]
        push Not
        exact lt_rpow_mul_pseudoInvAnti hpnt ha0 hat h (by grind)
      · refine ENNReal.mul_lt_mul_right ha0 hat ?_
        exact rpow_pseudoInvAnti_strictAnti hpnt hxy
    · intro hxy
      refine rpow_right_anti _ ?_
      rw [ENNReal.mul_le_mul_iff_right ha0 hat]
      exact pseudoInvAnti_anti _ hxy
    ⟩

lemma rpow_pseudoInvAnti_bot_ne_zero {p : M} (hp : p ≠ 0) : (fun r : ℝ≥0∞ ↦ p ^ r)⁻¹ᵃ ⊥ ≠ 0 := by
  rw [← bot_eq_zero, ne_eq, eq_bot_iff]
  push Not
  rw [pseudoInvAnti, lt_sSup_iff]
  rw [← pos_iff_ne_zero', zero_eq_bot] at hp
  use 1
  simp [hp]

lemma rpow_pseudoInvAnti_bot_ne_top [Nilpotent M] {p : M} (hp1 : p ≠ 1) :
    (fun r : ℝ≥0∞ ↦ p ^ r)⁻¹ᵃ ⊥ ≠ ⊤ := by
  rw [ne_eq, eq_top_iff, pseudoInvAnti]
  push Not
  obtain ⟨n, hn⟩ := Nilpotent.nilpt p hp1
  refine lt_of_le_of_lt ?_ (ENNReal.natCast_lt_top n)
  refine sSup_le ?_
  simp only [gt_iff_lt, Set.mem_setOf_eq]
  intro x hnx
  contrapose! hnx
  rw [← zero_eq_bot, ← hn, ← RatPow.qpow_eq_npow, ← rpow_eq_qpow]
  exact rpow_right_anti p <| by simp [le_of_lt hnx]

-- TODO: since I can't weaken typeclasses here (?), anything which only feeds into here can
--  assume any of these things indiscriminately.  In particular, check if RatPow and RealPow
--  are used elsewhere.  If not, then their current level of generalization is fine.
theorem iso_luk_of_nilpt (M : Type*) [TopologicalSpace M] [CompleteLinearOrder M]
    [DenselyOrdered M] [Tnorm M] [IsFuzzyLogic M] [Nilpotent M] [Nontrivial M] :
    Nonempty (@OrderMonoidIso M unitInterval _ _ _ Tnorm.lukMul) := by
  obtain ⟨q, hq⟩ := exists_between (zero_lt_one' unitInterval)
  obtain ⟨p, hp⟩ := exists_between (zero_lt_one' M)
  have hpnt : IsNontrivial p := by grind
  have hqnt : IsNontrivial q := by grind
  let a : ℝ≥0∞ :=
    ((fun r : ℝ≥0∞ ↦ (@instRealPow unitInterval Tnorm.lukMonoid _).pow q r)⁻¹ᵃ ⊥) *
    ((fun r ↦ p ^ r)⁻¹ᵃ ⊥)⁻¹
  have ha0 : a ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, ENNReal.inv_eq_zero, not_or, a]
    constructor
    · exact @rpow_pseudoInvAnti_bot_ne_zero unitInterval _ _ _ Tnorm.lukTnorm _ _ _ hqnt.1
    · exact rpow_pseudoInvAnti_bot_ne_top hpnt.2
  have hat : a ≠ ⊤ := by
    simp only [ne_eq, mul_eq_top, inv_eq_top, hpnt.1, not_false_eq_true,
      rpow_pseudoInvAnti_bot_ne_zero, and_false, ENNReal.inv_eq_zero, hpnt.2,
      rpow_pseudoInvAnti_bot_ne_top, and_true, false_or, a]
    exact @rpow_pseudoInvAnti_bot_ne_top unitInterval _ _ _ Tnorm.lukTnorm _ _ _ _ hqnt.2
  have h : a⁻¹ * ((fun r : ℝ≥0∞ ↦ (@instRealPow unitInterval Tnorm.lukMonoid _).pow q r)⁻¹ᵃ ⊥) =
      (fun r ↦ p ^ r)⁻¹ᵃ ⊥ := by
    simp [a]
    rw [ENNReal.mul_inv, inv_inv, mul_comm, ENNReal.mul_inv_cancel_left]
    · exact @rpow_pseudoInvAnti_bot_ne_zero unitInterval _ _ _ Tnorm.lukTnorm _ _ _ hqnt.1
    · exact @rpow_pseudoInvAnti_bot_ne_top unitInterval _ _ _ Tnorm.lukTnorm _ _ _ _ hqnt.2
    · simp_rw [ne_eq, ENNReal.inv_eq_top, ← ne_eq]
      left
      exact @rpow_pseudoInvAnti_bot_ne_zero unitInterval _ _ _ Tnorm.lukTnorm _ _ _ hqnt.1
    · simp_rw [ne_eq, ENNReal.inv_eq_zero, ← ne_eq]
      right
      exact rpow_pseudoInvAnti_bot_ne_top hpnt.2
  use @pow_iso M unitInterval _ _ _ _ _ _ _ _ _ Tnorm.lukTnorm _ _ _ _ _ hpnt hqnt ha0 hat h
  simp
