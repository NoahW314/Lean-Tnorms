import Mathlib
import Tnorms.Util.ZeroOne



section Tnorm

-- This could be "weakened" to a ConditionallyCompleteLinearOrder, but in this
--   case, those are equivalently, since we have a top (1) and a bottom (0)
variable (M : Type*) [CommMonoidWithZero M] [CompleteLinearOrder M] [TopologicalSpace M]

class Tnorm extends IsOrderedMonoid M, OneTop M, OrderTopology M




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


variable (M : Type*) [CommMonoidWithZero M] [CompleteLinearOrder M]
  [TopologicalSpace M]

class FuzzyLogic extends LeftContinuousMul M, FirstCountableTopology M, Tnorm M

variable {M : Type*} [CommMonoidWithZero M] [CompleteLinearOrder M]
  [TopologicalSpace M] [FuzzyLogic M]

def LImp : M → M → M := fun p q => sSup {r : M | p * r ≤ q}

infixl:60 " ⇒ " => LImp

omit [TopologicalSpace M] in
lemma LImp_def {p q : M} : p ⇒ q = sSup {r : M | p * r ≤ q} := by
  simp [LImp]

@[simp]
lemma zero_LImp (p : M) : (0 : M) ⇒ p = (1 : M) := by
  simp [LImp_def, nonneg, one_eq_top]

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
  simp only [LImp_def, tendsto_order, Filter.eventually_atTop, ge_iff_le, gt_iff_lt] at ht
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
    [CommMonoidWithZero M] [CommMonoidWithZero N]
    [CompleteLinearOrder M] [CompleteLinearOrder N]
    [TopologicalSpace M] [TopologicalSpace N]
    [FuzzyLogic M] [FuzzyLogic N] (e : M ≃*o N) (p q : M) :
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
