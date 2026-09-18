/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.Examples

/-!
I hope to give a counterexample in this file showing that the `LinearOrder` hypothesis in
  `continuousMul_iff_leftRightContinuousMul` can't be weakened.  So far I know that the lemmas used
  to prove the result do not hold without `LinearOrder` (take the `Bool × Bool` example below).
  Moreover, any counterexample needs at least 5 elements (I think I've tried all the examples
  possible on 4 elements and ≤ 3 elements must be linearly ordered).
-/

def Square := Bool × Bool

noncomputable
instance : CompleteLattice Square := inferInstanceAs (CompleteLattice (Bool × Bool))

instance : CommMonoidWithZero Square := inferInstanceAs (CommMonoidWithZero (Bool × Bool))

-- this isn't necessary, but it shows that adding it will not fix the theorem
instance : IsTopOneClass Square := inferInstanceAs (IsTopOneClass (Bool × Bool))

instance : IsOrderedMonoid Square := inferInstanceAs (IsOrderedMonoid (Bool × Bool))

instance : Finite Square := inferInstanceAs (Finite (Bool × Bool))

noncomputable
instance : TopologicalSpace Square := Preorder.topology Square

instance : OrderTopology Square := ⟨rfl⟩

#synth FirstCountableTopology Square


def Square.mk (a b : Bool) : Square := (a, b)

-- def Square.toBool (x : Square) : Bool × Bool := x

lemma Square.eq (x : Square) : ∃ a b : Bool, x = Square.mk a b := by
  use x.1, x.2
  rfl

@[simp, grind =]
lemma Square.mk_inj {a b c d : Bool} : Square.mk a b = Square.mk c d ↔ (a, b) = (c, d) := by
  unfold Square.mk
  rfl

@[simp, grind =]
lemma Square.mk_mul {a b c d : Bool} :
    Square.mk a b * Square.mk c d = Square.mk (a * c) (b * d) := rfl

@[simp, grind =]
lemma Square.mk_lt_mk {a b c d : Bool} : Square.mk a b < Square.mk c d ↔ (a, b) < (c, d) := by rfl

-- These are the typeclasses needed for `continuousMul_iff_leftRightContinuousMul`.
--  We can see that Square satisfies all of these except the `LinearOrder` part.
-- [TopologicalSpace M] [ConditionallyCompleteLinearOrder M]
-- [CommMonoid M] [IsOrderedMonoid M] [OrderTopology M] [FirstCountableTopology M]

open TopologicalSpace

theorem continuousMul_iff {α : Type*} [Mul α] [TopologicalSpace α] :
    ContinuousMul α ↔ Continuous (fun a : α × α ↦ a.1 * a.2) :=
  ⟨fun _ ↦ continuous_mul, ContinuousMul.mk⟩

-- lemma Set.Iio_true_true : Set.Iio (Square.mk true true) = Set.univ := by sorry

-- lemma Set.Iio_true_false : Set.Iio (Square.mk true false) = {Square.mk false false} := by sorry

-- lemma Set.Iio_false_true : Set.Iio (Square.mk false true) = {Square.mk false false} := by sorry

-- lemma Set.Iio_false_false : Set.Iio (Square.mk false false) = ∅ := by sorry

-- lemma Set.Ioi_true_true : Set.Iio (Square.mk true true) = Set.univ := by sorry

-- lemma Set.Ioi_true_false : Set.Iio (Square.mk true false) = {Square.mk false false} := by sorry

-- lemma Set.Ioi_false_true : Set.Iio (Square.mk false true) = {Square.mk false false} := by sorry

-- lemma Set.Ioi_false_false : Set.Iio (Square.mk false false) = ∅ := by sorry

-- theorem nhds_true_false : nhds (Square.mk true false) =
--     Filter.principal {Square.mk true false, Square.mk false true} := by
--   simp [nhds_generateFrom]

--   -- intro s hs x hx
--   -- rcases x with ⟨x, y⟩
--   -- rcases hx with hx | hx <;> cases x <;> cases y
--   -- · sorry
--   -- · sorry
--   -- · sorry
--   -- · sorry
--   -- · sorry
--   -- · sorry
--   -- · sorry
--   · sorry

-- theorem nhds_false_true : nhds (Square.mk false true) =
--     Filter.principal {Square.mk true false, Square.mk false true} := by
--   rw [nhds_generateFrom]
--   sorry


lemma Set.Iio_true_false : Set.Iio (Square.mk true false) = {Square.mk false false} := by
  ext x
  rcases Square.eq x with ⟨a, b, h⟩
  subst h
  cases a <;> cases b <;> simp

theorem isOpen_false_false : IsOpen {Square.mk false false} := Set.Iio_true_false ▸ isOpen_Iio' _

theorem square_not_continuousMul : ¬ ContinuousMul Square := by
  rw [continuousMul_iff, continuous_iff_seqContinuous, SeqContinuous]
  push Not
  use (fun n : ℕ ↦ (Square.mk true false, Square.mk true false)),
    (Square.mk true false, Square.mk false true)
  constructor
  · simp only [Prod.tendsto_iff, tendsto_order, Filter.eventually_atTop, gt_iff_lt]
    constructorm* _ ∧ _
    · intro x hx
      use 0
      intro _ _
      exact hx
    · intro x hx
      use 0
      intro _ _
      exact hx
    · intro x hx
      use 0
      intro _ _
      rcases Square.eq x with ⟨a, b, h⟩
      subst h
      contrapose! hx
      cases a <;> cases b <;> simp_all
    · intro x hx
      use 0
      intro _ _
      rcases Square.eq x with ⟨a, b, h⟩
      subst h
      contrapose! hx
      cases a <;> cases b <;> simp_all
  · have : ∀ n : ℕ, ∃ m, n ≤ m := fun n ↦ ⟨n, le_refl n⟩
    simp [(isOpen_singleton_iff_nhds_eq_pure _).mp isOpen_false_false, this]
