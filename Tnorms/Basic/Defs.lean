/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.Util.ZeroOne

/-!
General TODOs:
  * Clean up the proofs
  * Add a docstring to the top of each file
  * Fix naming convention
    * Spelling of Continuous in identifiers should be 'continuous'
    * Spelling of UniformContinuous is ...
    * Spelling of PrincipleOfCharity (should it really be pocat?)
  * Use IsZeroBotClass and make an IsOneTopClass (and IsZeroTopClass?)
  * Think again about whether to assume DenselyOrdered or PreconnectedSpace
  * Fix the files in the Other folder so that they compile and prove stuff
  * Weaken typeclasses when possible
    I'm okay with assuming some things indiscriminately:
    * Completeness
    * CommMonoidWithZero, IsOrderedMonoid
    * OrderTopology
    * IsZeroBotClass, IsOneTopClass, Nontrivial
    But I'd like to try and weaken these in particular:
    * LinearOrder (does a PartialOrder or a Lattice suffice?)
    * FirstCountableTopology
    * DenselyOrdered, PreconnectedSpace
    In general, I just want to be sure that the typeclasses stated are needed.
    If possible, I would like to provide counterexamples to some major results to show that
      no assumptions can be weakened.
    Perhaps we even make a file / folder of formalized counterexamples to important theorems
-/

section Tnorm

-- This could be "weakened" to a ConditionallyCompleteLinearOrder, but in this
--   case, those are equivalently, since we have a top (1) and a bottom (0)
@[ext]
class Tnorm (M : Type*) [CompleteLinearOrder M] [TopologicalSpace M] extends CommMonoidWithZero M,
  IsOrderedMonoid M, OneTop M, OrderTopology M

variable {M : Type*} [CompleteLinearOrder M] [TopologicalSpace M]

@[ext]
lemma ext_mul {T₁ T₂ : Tnorm M} (h : ∀ a b : M, T₁.mul a b = T₂.mul a b) : T₁ = T₂ := by
  have h1 : T₁.one = T₂.one := by
    have ht : T₁.one = ⊤ :=
      @one_eq_top M _ T₁.toOne _ T₁.toOneTop
    have ht' : T₂.one = ⊤ := one_eq_top
    rw [ht, ht']
  have hm : T₁.mul = T₂.mul := by
    ext a b
    exact h a b
  ext1
  · exact hm
  · exact h1
  · ext n a
    rw [@npow_eq_pow M T₁.toMonoid, @npow_eq_pow M T₂.toMonoid]
    induction n with
    | zero =>
      rw [@pow_zero, @pow_zero]
      exact h1
    | succ n ih =>
      simp [@pow_succ, @pow_succ, HMul.hMul, hm]
      grind
  · have ht : T₁.zero = ⊥ :=
      @zero_eq_bot M _ T₁.toCommMonoidWithZero T₁.toIsOrderedMonoid _ T₁.toOneTop
    have ht' : T₂.zero = ⊥ := zero_eq_bot
    rw [ht, ht']

end Tnorm



section LeftRightContinuousMul

-- Basics of Left and Right Continuous Multiplication

class LeftContinuousMul (M : Type*) [Mul M] [Preorder M]
  [TopologicalSpace M] where
  left_cont : ∀ x y : ℕ → M, ∀ p q : M, Monotone x → Monotone y →
    Filter.Tendsto x Filter.atTop (nhds p)
    → Filter.Tendsto y Filter.atTop (nhds q)
    → Filter.Tendsto (fun n => (x n) * (y n)) Filter.atTop (nhds (p * q))
class RightContinuousMul (M : Type*) [Mul M] [Preorder M]
  [TopologicalSpace M] where
  right_cont : ∀ x y : ℕ → M, ∀ p q : M, Antitone x → Antitone y →
    Filter.Tendsto x Filter.atTop (nhds p)
    → Filter.Tendsto y Filter.atTop (nhds q)
    → Filter.Tendsto (fun n => (x n) * (y n)) Filter.atTop (nhds (p * q))

lemma left_cont {M : Type*} [Mul M] [Preorder M]
    [TopologicalSpace M] [LeftContinuousMul M] : ∀ x y : ℕ → M, ∀ p q : M,
    Monotone x → Monotone y →
    Filter.Tendsto x Filter.atTop (nhds p)
    → Filter.Tendsto y Filter.atTop (nhds q)
    → Filter.Tendsto (fun n => (x n) * (y n)) Filter.atTop (nhds (p * q)) := by
  exact fun x y p q a a_1 a_2 a_3 ↦ LeftContinuousMul.left_cont x y p q a a_1 a_2 a_3
lemma right_cont {M : Type*} [Mul M] [Preorder M]
    [TopologicalSpace M] [RightContinuousMul M] : ∀ x y : ℕ → M, ∀ p q : M,
    Antitone x → Antitone y →
    Filter.Tendsto x Filter.atTop (nhds p)
    → Filter.Tendsto y Filter.atTop (nhds q)
    → Filter.Tendsto (fun n => (x n) * (y n)) Filter.atTop (nhds (p * q)) := by
  exact fun x y p q a a_1 a_2 a_3 ↦ RightContinuousMul.right_cont x y p q a a_1 a_2 a_3


instance {M : Type*} [CommMonoid M] [PartialOrder M]
  [TopologicalSpace M] [ContinuousMul M] : LeftContinuousMul M where
  left_cont := by
    intro x y p q _ _
    exact Filter.Tendsto.mul
instance {M : Type*} [CommMonoid M] [PartialOrder M]
  [TopologicalSpace M] [ContinuousMul M] : RightContinuousMul M where
  right_cont := by
    intro x y p q _ _
    exact Filter.Tendsto.mul


end LeftRightContinuousMul



section FuzzyLogic


class IsFuzzyLogic (M : Type*) [CompleteLinearOrder M] [TopologicalSpace M] [Tnorm M] extends
  LeftContinuousMul M, FirstCountableTopology M

variable {M : Type*} [CompleteLinearOrder M] [TopologicalSpace M] [Tnorm M] [IsFuzzyLogic M]

def LImp : M → M → M := fun p q => sSup {r : M | p * r ≤ q}

infixl:60 " ⇒ " => LImp

omit [IsFuzzyLogic M] in
lemma LImp_def {p q : M} : p ⇒ q = sSup {r : M | p * r ≤ q} := by
  simp [LImp]

omit [IsFuzzyLogic M] in
@[simp]
lemma zero_LImp (p : M) : (0 : M) ⇒ p = (1 : M) := by
  simp [LImp_def, nonneg, one_eq_top]

omit [IsFuzzyLogic M] in
lemma LImp_self (p : M) : p ⇒ p = 1 := by
  simp [LImp_def, mul_le_left, one_eq_top]

lemma mul_LImp (p q : M) : p * (p ⇒ q) ≤ q := by
  simp only [LImp_def]
  have hre : {r | p * r ≤ q}.Nonempty := by
    use 0
    simp [nonneg]
  have hrbd : BddAbove {r | p * r ≤ q} := by
    rw [bddAbove_def]
    use 1
    grind [le_one]
  obtain ⟨u, hum, hut, hus⟩ := exists_seq_tendsto_sSup hre hrbd
  simp only [Set.mem_setOf_eq] at hus
  have ht := left_cont (fun n ↦ p) u p (p ⇒ q) monotone_const hum tendsto_const_nhds hut
  simp only [LImp_def, tendsto_order, Filter.eventually_atTop, gt_iff_lt] at ht
  apply And.left at ht
  contrapose! ht
  use q
  simp only [ht, true_and]
  intro n
  use n
  grind

lemma le_LImp_iff_mul_le (p q r : M) : r ≤ p ⇒ q ↔ r * p ≤ q := by
  constructor
  · intro h
    rw [mul_comm]
    refine le_trans (mul_le_mul_right h p) (mul_LImp p q)
  · intro h
    rw [LImp_def]
    exact le_sSup (by grind)

lemma LImp_lt_iff_lt_mul (p q r : M) : p ⇒ q < r ↔ q < r * p := by
  contrapose!
  exact le_LImp_iff_mul_le _ _ _

lemma map_LImp (M N : Type*)
    [CompleteLinearOrder M] [CompleteLinearOrder N]
    [TopologicalSpace M] [TopologicalSpace N]
    [Tnorm M] [Tnorm N]
    [IsFuzzyLogic M] [IsFuzzyLogic N]
    (e : M ≃*o N) (p q : M) :
    e (p ⇒ q) = (e p ⇒ e q) := by
  simp only [LImp_def, map_sSup]
  congr
  ext x
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · intro ⟨y, hpq, hy⟩
    rw [← hy, ← map_mul, map_le_map_iff]
    exact hpq
  · intro h
    use e.symm x
    simp only [OrderMonoidIso.apply_symm_apply, and_true]
    rw [← map_inv_le_iff, show EquivLike.inv e (e p * x) = e.symm (e p * x) by rfl,
      map_mul, OrderMonoidIso.symm_apply_apply] at h
    exact h


end FuzzyLogic
