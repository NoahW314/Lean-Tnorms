/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/


import Mathlib
import Tnorms.Basic.ContinuousAlgebra

/-!
In this file, we define the following basic T-norms:
  * the product T-norm
  * some trivial T-norms
  * the Minimum (or Godel) T-norm
  * the Łukasiewicz T-norm
  * the drastic T-norm
We also prove when various properties hold.  Each of the t-norms (except the product t-norm) is
  defined on an arbitrary type (with appropriate typeclasses) instead of just the unit interval.
  The trivial t-norms are defined in case we want a concrete counterexample for something.

TODO:
  * This is a slow file, and anything that imports this will probably only need one or two examples,
    so we should make this file into a folder with a file for each example.  This should help with
    build speed.
-/

section ProdTnorm

abbrev ProdTnorm := unitInterval

@[implicit_reducible]
def prodTnorm : Tnorm unitInterval where

noncomputable
instance instProdFuzzyLogic : @IsFuzzyLogic unitInterval _ _ prodTnorm :=
  @IsFuzzyLogic.mk unitInterval _ _ prodTnorm _ _

#synth PosMulStrictMono unitInterval
#synth IsCancelMulZero unitInterval
#synth ConditionalCancellative unitInterval
#synth MulArchimedeanDualWithZero unitInterval
#synth NoNontrivialIdempotents unitInterval
#synth NoZeroDivisors unitInterval
#synth IsReduced unitInterval
#synth ContinuousMul unitInterval
#synth Strict unitInterval
example : ¬ Nilpotent unitInterval := by
  rw [nilpt_iff, not_not]
  infer_instance

end ProdTnorm


-- T-norm on a single element
section TrivialTnorm

instance : OrderTopology PUnit where
  topology_eq_generate_intervals := by
    ext s
    simp

instance : IsOrderedMonoid PUnit where
  mul_le_mul_left := by simp

instance : IsTopOneClass PUnit where
  isTop_one := by simp

instance : Tnorm PUnit where

#synth IsFuzzyLogic PUnit
#synth PosMulStrictMono PUnit
#synth IsCancelMulZero PUnit
#synth ConditionalCancellative PUnit
#synth MulArchimedeanDualWithZero PUnit
#synth NoNontrivialIdempotents PUnit
#synth NoZeroDivisors PUnit
#synth IsReduced PUnit
#synth ContinuousMul PUnit
#synth Strict PUnit
#synth Nilpotent PUnit
#synth SubsingletonZeroOne PUnit

abbrev TrivialTnorm := PUnit

end TrivialTnorm


-- T-norm on two elements
section TrivialZeroOneTnorm

instance : SubsingletonZeroOne Bool where
  allEq_zero_or_one := by grind [Bool.zero_eq_false, Bool.one_eq_true]

instance : IsOrderedMonoid Bool where
  mul_le_mul_left := by simp [Bool.mul_eq_and]

instance : IsTopOneClass Bool where
  isTop_one := by simp [Bool.one_eq_true]

instance : OrderTopology Bool := by
  have : LocallyFiniteOrder Bool := Fintype.toLocallyFiniteOrder
  exact OrderTopology.of_linearLocallyFinite

instance : Tnorm Bool where

#synth IsFuzzyLogic Bool
#synth PosMulStrictMono Bool
#synth IsCancelMulZero Bool
#synth ConditionalCancellative Bool
#synth MulArchimedeanDualWithZero Bool
#synth NoNontrivialIdempotents Bool
#synth NoZeroDivisors Bool
#synth IsReduced Bool
#synth ContinuousMul Bool
#synth Strict Bool
#synth Nilpotent Bool
#synth SubsingletonZeroOne Bool

abbrev TrivialZeroOneTnorm := Bool

end TrivialZeroOneTnorm


namespace MinTnorm

variable (M : Type*)

@[reducible]
def minMul [Min M] : Mul M where
  mul := min

@[reducible]
def minMonoid [SemilatticeInf M] [BoundedOrder M] :
    CommMonoidWithZero M where
  toMul := minMul M
  mul_assoc := inf_assoc
  mul_comm := inf_comm
  one := ⊤
  one_mul := top_inf_eq
  mul_one := inf_top_eq
  zero := ⊥
  zero_mul := bot_inf_eq
  mul_zero := inf_bot_eq

local instance minMul_continuousMul [LinearOrder M] [TopologicalSpace M] [OrderClosedTopology M] :
  @ContinuousMul M _ (minMul M) := @ContinuousMul.mk M _ (minMul M) continuous_min

local instance [SemilatticeInf M] [BoundedOrder M] : @IsTopOneClass M _ (minMonoid M).toOne := by
  refine @IsTopOneClass.mk M _ (minMonoid M).toOne ?_
  intro a
  exact le_top

@[reducible]
def minTnorm [CompleteLinearOrder M] [TopologicalSpace M] [OrderTopology M] : Tnorm M where
  toCommMonoidWithZero := minMonoid M
  toIsTopOneClass := inferInstance
  mul_le_mul_left := fun _ _ h _ ↦ inf_le_inf_right _ h

instance minTnorm_isFuzzyLogic [CompleteLinearOrder M] [TopologicalSpace M] [OrderTopology M]
    [FirstCountableTopology M] : @IsFuzzyLogic M _ _ (minTnorm M) :=
  @IsFuzzyLogic.mk M _ _ (minTnorm M) _ _

section SemilatticeInf

variable {M} [SemilatticeInf M] [BoundedOrder M]

local instance : CommMonoidWithZero M := minMonoid M

@[simp, grind =]
lemma minMul_mul {a b : M} : a * b = a ⊓ b := rfl

@[simp, grind =]
lemma minMonoid_zero : (0 : M) = ⊥ := rfl

@[simp, grind =]
lemma minMonoid_one : (1 : M) = ⊤ := rfl

@[simp, grind =]
lemma minMonoid_pow {a : M} {n : ℕ} (hn : n ≠ 0) : a ^ n = a := by
  induction n with
  | zero => simp at hn
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp at ih
      simp [pow_succ, ih]

theorem isIdempotentElem (a : M) : IsIdempotentElem a := by simp [IsIdempotentElem]

instance : IsReduced M where
  eq_zero x := IsIdempotentElem.eq_zero_of_isNilpotent (isIdempotentElem x)

theorem nontrivialZeroOne_iff_nontrivialIdempotents :
    NontrivialZeroOne M ↔ ¬ NoNontrivialIdempotents M := by
  simp [nontrivialZeroOne_iff, noNontrivialIdempotents_iff, isIdempotentElem]

theorem nontrivialZeroOne_iff_not_posMulStrictMono :
    NontrivialZeroOne M ↔ ¬ PosMulStrictMono M := by
  constructor
  · simp only [nontrivialZeroOne_iff, minMonoid_zero, ne_eq, minMonoid_one, posMulStrictMono_iff,
      minMul_mul, not_forall, forall_exists_index, and_imp]
    intro a ha0 ha1
    use a, by rwa [bot_lt_iff_ne_bot], a, ⊤
    constructor
    · simp
    · rwa [lt_top_iff_ne_top]
  · contrapose!
    rw [← subsingletonZeroOne_iff_not_nontrivialZeroOne]
    intro h
    infer_instance

theorem nontrivialZeroOne_iff_not_isCancelMulZero :
    NontrivialZeroOne M ↔ ¬ IsCancelMulZero M := by
  contrapose!
  constructor
  · rw [← subsingletonZeroOne_iff_not_nontrivialZeroOne]
    intro h
    infer_instance
  · rw [nontrivialZeroOne_iff_nontrivialIdempotents, not_not]
    intro h
    infer_instance

theorem nontrivialZeroOne_iff_not_conditionalCancellative :
    NontrivialZeroOne M ↔ ¬ ConditionalCancellative M := by
  contrapose!
  constructor
  · rw [← subsingletonZeroOne_iff_not_nontrivialZeroOne]
    intro h
    infer_instance
  · rw [nontrivialZeroOne_iff_nontrivialIdempotents, not_not]
    intro h
    infer_instance

theorem not_arch_of_infinite [Infinite M] : ¬ MulArchimedeanDualWithZero M := by
  have : NontrivialZeroOne M := inferInstance
  obtain ⟨x, hx0, hx1⟩ := this.exists_ne
  classical obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset ({0, 1, x})
  simp only [minMonoid_zero, minMonoid_one, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  obtain ⟨hy0, hy1, hyx⟩ := hy
  simp only [mulArchimedeanDualWithZero_iff, minMonoid_zero, minMonoid_one, not_forall, not_exists]
  wlog hxy : ¬y < x
  · push Not at hxy
    rename_i hnzo
    specialize this hnzo y hy0 hy1 x hx0 hx1
    rw [eq_comm] at hyx
    exact this hyx <| Std.not_gt_of_lt hxy
  · use x, y, by rwa [bot_lt_iff_ne_bot], by rwa [lt_top_iff_ne_top]
    intro n
    cases n with
    | zero => simp
    | succ n => simp [hxy]

variable [TopologicalSpace M]

-- these are clearly equivalent
instance [h : ContinuousInf M] : ContinuousMul M where
  continuous_mul := by simp [continuous_inf]

variable [ContinuousInf M]

theorem nilpt_iff_subsingletonZeroOne : Nilpotent M ↔ SubsingletonZeroOne M := by
  constructor
  · rw [subsingletonZeroOne_iff_not_nontrivialZeroOne]
    intro h
    have hr : IsReduced M := inferInstance
    contrapose! hr
    exact not_isReduced_of_nilpotent M
  · intro _
    infer_instance

theorem strict_iff_subsingletonZeroOne : Strict M ↔ SubsingletonZeroOne M := by
  have : ContinuousMul M := inferInstance
  simp [strict_iff, this, subsingletonZeroOne_iff_not_nontrivialZeroOne,
    nontrivialZeroOne_iff_not_posMulStrictMono]

end SemilatticeInf

section LinearOrder

variable [LinearOrder M] [BoundedOrder M]

local instance : CommMonoidWithZero M := minMonoid M

local instance : NoZeroDivisors M where
  eq_zero_or_eq_zero_of_mul_eq_zero := by simp

end LinearOrder

end MinTnorm


-- the Łukasiewicz T-norm

namespace LukTnorm

variable (R : Type*) [Ring R]

section SemilatticeSup

variable [SemilatticeSup R] [IsOrderedRing R]

@[implicit_reducible]
def lukMul : Mul (Set.Icc (0 : R) 1) where mul p q :=
  ⟨(max 0 (p.1 + q - 1)), by simp; grind [add_le_add]⟩

@[simp, grind =]
lemma lukMul_mul (a b : Set.Icc (0 : R) 1) :
  @HMul.hMul _ _ _ (@instHMul _ (lukMul R)) a b =
  ⟨(max 0 (a.1 + b - 1)), by simp; grind [add_le_add]⟩ := rfl

instance [TopologicalSpace R] [IsTopologicalAddGroup R] [ContinuousSup R] :
  @ContinuousMul (Set.Icc (0 : R) 1) _ (lukMul R) :=
  @ContinuousMul.mk _ _ (lukMul R) <| Continuous.subtype_mk (by fun_prop) _

instance : IsBotZeroClass (Set.Icc (0 : R) 1) where
  isBot_zero a := a.2.1

instance : IsTopOneClass (Set.Icc (0 : R) 1) where
  isTop_one a := a.2.2

end SemilatticeSup

section LinearOrder

variable [LinearOrder R] [IsOrderedRing R]

@[implicit_reducible]
def lukSemigroup : Semigroup (Set.Icc (0 : R) 1) where
  mul p q := ⟨(max 0 (p.1 + q - 1)), by grind⟩
  mul_assoc := by
    intro ⟨a, ha0, ha1⟩ ⟨b, hb0, hb1⟩ ⟨c, hc0, hc1⟩
    simp [sup_eq_sup_iff_left]
    grind

@[implicit_reducible]
def lukMonoid : CommMonoidWithZero (Set.Icc (0 : R) 1) where
  toMul := lukMul R
  npow := @npowRecAuto _ (lukSemigroup R) _
  mul_assoc := @mul_assoc _ (lukSemigroup R)
  mul_comm := by
    simp
    grind
  one_mul := by
    simp
    grind
  mul_one := by
    simp
    grind
  zero_mul := by
    intro a
    rw [lukMul_mul, ← Subtype.coe_inj, Subtype.coe_mk, Set.Icc.coe_zero]
    grind
  mul_zero := by
    intro a
    rw [lukMul_mul, ← Subtype.coe_inj, Subtype.coe_mk, Set.Icc.coe_zero]
    grind

local instance : MonoidWithZero (Set.Icc (0 : R) 1) := (lukMonoid R).toMonoidWithZero

local instance : CommMonoidWithZero (Set.Icc (0 : R) 1) := lukMonoid R

instance : IsOrderedMonoid (Set.Icc (0 : R) 1) where
  mul_le_mul_left := by
    simp [HMul.hMul, Mul.mul]
    grind

lemma luk_pow_le_max (q : Set.Icc (0 : R) 1) (n : ℕ) (hn : n > 1) :
    ((lukMonoid R).npow n q : Set.Icc (0 : R) 1) ≤ max 0 (n * (q.1 - 1) + 1) := by
  induction n with
  | zero => grind
  | succ n ih =>
    have hn0 : n ≠ 0 := by grind
    by_cases! hn1 : n = 1
    · subst hn1
      simp only [Nat.reduceAdd, @npow_eq_pow _ (lukMonoid R).toMonoid,
        @pow_two _ (lukMonoid R).toMonoid, Nat.cast_ofNat, two_mul, le_sup_iff]
      simp only [HMul.hMul, Mul.mul, sup_le_iff, le_refl, tsub_le_iff_right, zero_add, true_and]
      grind
    specialize ih (by grind)
    rw [@npow_eq_pow _ (lukMonoid R).toMonoid] at ih
    push_cast
    rw [@npow_eq_pow _ (lukMonoid R).toMonoid, @pow_succ _ (lukMonoid R).toMonoid, add_mul, one_mul]
    conv => lhs; simp only [HMul.hMul, Mul.mul]
    grind

lemma luk_isNilpotent [Archimedean R] (p : Set.Icc (0 : R) 1) (hp : p ≠ 1) :
    @IsNilpotent (Set.Icc (0 : R) 1) (lukMonoid R).toZero (lukMonoid R).toPow p := by
  rw [← lt_one_iff_ne_one, ← Subtype.coe_lt_coe, Set.Icc.coe_one] at hp
  have hp : 0 < 1 - p.1 := by grind
  obtain ⟨n, hn⟩ := Archimedean.arch (1 : R) hp
  simp only [nsmul_eq_mul] at hn
  use (n + 2)
  suffices (n + 2) * (p.1 - 1) + 1 ≤ 0 by
    have hp := luk_pow_le_max R p (n + 2) (by grind)
    simp only [npow_eq_pow, Nat.cast_add, Nat.cast_ofNat, this, sup_of_le_left] at hp
    exact le_antisymm hp zero_le
  have hn2 : 1 ≤ (n + 2) * (1 - p.1) := by
    rw [add_mul]
    refine le_trans hn ?_
    rw [le_add_iff_nonneg_right]
    exact mul_nonneg zero_le_two hp.le
  rwa [← neg_le_neg_iff, neg_mul_eq_mul_neg, neg_sub, le_neg_iff_add_nonpos_right] at hn2

instance instLukNilpotent [TopologicalSpace R] [IsTopologicalAddGroup R] [ContinuousSup R]
    [Archimedean R] :
    Nilpotent (Set.Icc (0 : R) 1) where
  toContinuousMul := inferInstance
  nilpt p hp := luk_isNilpotent R p hp

instance : @NoNontrivialIdempotents (Set.Icc (0 : R) 1) (lukMul R) _ _ := by
  rw [noNontrivialIdempotents_iff]
  intro ⟨x, hx⟩
  unfold IsIdempotentElem
  simp only [lukMul_mul, Subtype.mk.injEq, not_and, ne_eq, Decidable.not_not]
  intro h
  have := Std.max_eq_or (a := 0) (b := x + x - 1)
  rw [h] at this
  rcases this with this | this
  · simp [this]
  · have hx1 : x = 1 := by grind
    simp [hx1]

instance [Archimedean R] : MulArchimedeanDualWithZero (Set.Icc (0 : R) 1) := by
  rw [mulArchimedeanDualWithZero_iff]
  intro a b ha0 hb1
  obtain ⟨n, hn⟩ := luk_isNilpotent R b hb1.ne
  use n
  rwa [hn]

instance [DenselyOrdered R] [Nontrivial R] : NontrivialZeroOne (Set.Icc (0 : R) 1) where
  exists_ne := by
    obtain ⟨a, ha0, ha1⟩ := exists_between (zero_lt_one' R)
    use ⟨a, by grind⟩
    simp [← Subtype.coe_inj, ha0.ne', ha1.ne]

theorem luk_not_strict [TopologicalSpace R] [IsTopologicalAddGroup R]
    [Archimedean R] [ContinuousSup R] [OrderTopology R] [Nontrivial R]
    [PreconnectedSpace (Set.Icc (0 : R) 1)] :
    ¬ @Strict (Set.Icc (0 : R) 1) _ (lukMul R) _ _ := by
  have : DenselyOrdered (Set.Icc (0 : R) 1) := denselyOrdered_of_preconnectedSpace
  have : Nontrivial (Set.Icc (0 : R) 1) := by
    refine Nontrivial.mk ?_
    use 0, 1
    rw [ne_eq, ← Subtype.coe_inj, Set.Icc.coe_zero, Set.Icc.coe_one]
    exact zero_ne_one' R
  rw [← nilpt_iff]
  infer_instance

/-
PosMulStrictMono
IsCancelMulZero
ConditionalCancellative
NoZeroDivisors
IsReduced
-/

end LinearOrder

section CompleteLinearOrder

variable [CompleteLinearOrder R] [IsOrderedRing R] [TopologicalSpace R] [OrderTopology R]

#synth @MulArchimedeanDualWithZero (Set.Icc (0 : R) 1) _ (lukMonoid R).toMonoidWithZero

@[implicit_reducible]
def lukTnorm : Tnorm (Set.Icc (0 : R) 1)  where
  toCommMonoidWithZero := lukMonoid R
  toIsTopOneClass := inferInstance
  toOrderTopology := inferInstance
  toIsOrderedMonoid := inferInstance

variable [FirstCountableTopology R]

noncomputable instance instLukFuzzyLogic : @IsFuzzyLogic (Set.Icc (0 : R) 1) _ _ (lukTnorm R) := by
  refine @IsFuzzyLogic.mk _ _ _ (lukTnorm R) ?_ _
  exact @instLeftContinuousMulOfContinuousMul _ (lukMul R) _ _ _

local instance : MonoidWithZero (Set.Icc (0 : R) 1) := (lukMonoid R).toMonoidWithZero

local instance : Tnorm (Set.Icc (0 : R) 1) := lukTnorm R

lemma luk_LImp_eq_min (p q : (Set.Icc (0 : R) 1)) :
    p ⇒ q = ⟨min 1 (1 - p.1 + q), by grind⟩ := by
  refine le_antisymm ?_ ?_
  · simp [LImp_def, ← Subtype.coe_le_coe]
    grind
  · rw [le_LImp_iff_mul_le]
    simp [← Subtype.coe_le_coe]
    grind

end CompleteLinearOrder

end LukTnorm


-- the drastic T-norm

namespace DrasticTnorm

variable (M : Type*)

@[implicit_reducible]
def drasticMul [Bot M] [Top M] [DecidableEq M] : Mul M where
  mul := fun p q ↦ if p = ⊤ then q else if q = ⊤ then p else ⊥

local instance [Bot M] [Top M] [DecidableEq M] : Mul M := drasticMul M

@[simp, grind =]
lemma drasticMul_mul [Bot M] [Top M] [DecidableEq M] (a b : M) :
  a * b = if a = ⊤ then b else if b = ⊤ then a else ⊥ := rfl

section PartialOrder

variable [PartialOrder M] [BoundedOrder M] [DecidableEq M]

@[implicit_reducible]
def drasticMonoid : CommMonoidWithZero M where
  toMul := drasticMul M
  zero := ⊥
  one := ⊤
  mul_assoc a b c := by
    by_cases! h : (⊤ : M) = ⊥
    · rw [subsingleton_iff_top_eq_bot] at h
      exact Subsingleton.allEq _ _
    grind
  mul_comm := by grind
  one_mul := by simp [OfNat.ofNat]
  mul_one := by simp [OfNat.ofNat]
  zero_mul a := by
    simp only [OfNat.ofNat, Zero.zero, drasticMul_mul, ite_self, ite_eq_right_iff]
    intro h
    exact eq_bot_of_top_eq_bot h.symm a
  mul_zero a := by
    simp only [OfNat.ofNat, Zero.zero, drasticMul_mul, ite_eq_left_iff, ite_eq_right_iff]
    intro ha h
    exact eq_bot_of_top_eq_bot h.symm a

local instance : CommMonoidWithZero M := drasticMonoid M

instance : IsBotZeroClass M where
  isBot_zero a := by simp [OfNat.ofNat, Zero.zero]

instance : IsTopOneClass M where
  isTop_one a := by simp [OfNat.ofNat, One.one]

instance : IsOrderedMonoid M where
  mul_le_mul_left := by grind [bot_le]

theorem posMulStrictMono_iff_subsingletonZeroOne :
    PosMulStrictMono M ↔ SubsingletonZeroOne M := by
  constructor
  · simp only [posMulStrictMono_iff, drasticMul_mul, subsingletonZeroOne_iff_not_nontrivialZeroOne]
    contrapose!
    intro h
    obtain ⟨a, ha0, ha1⟩ := h.exists_ne
    use a
    constructor
    · rwa [zero_lt_iff]
    use ⊥, a
    constructor
    · rwa [bot_lt_iff_ne_bot, bot_eq_zero]
    simp [ha1, bot_eq_zero, top_eq_one]
  · intro h
    infer_instance

theorem isCancelMulZero_iff_subsingletonZeroOne :
    IsCancelMulZero M ↔ SubsingletonZeroOne M := by
  constructor
  · rw [subsingletonZeroOne_iff_not_nontrivialZeroOne, isCancelMulZero_iff]
    contrapose!
    intro h hc
    obtain ⟨a, ha0, ha1⟩ := h.exists_ne
    simp only [isRightCancelMulZero_iff, ne_eq, isRightRegular_iff_isRegular, not_forall]
    use a, ha0
    suffices ¬ IsLeftRegular a by simpa using this
    rw [IsLeftRegular, Function.Injective]
    push Not
    use a, 0
    simp [top_eq_one, ha1, ha0]
  · intro h
    infer_instance

instance : ConditionalCancellative M where
  right_cancel_of_mul_ne_zero := by
    intro a b c
    by_cases! h : (⊤ : M) = ⊥
    · intro _ _
      rw [subsingleton_iff_top_eq_bot] at h
      exact Subsingleton.allEq _ _
    grind [← bot_eq_zero]
  left_cancel_of_mul_ne_zero := by
    intro a b c
    by_cases! h : (⊤ : M) = ⊥
    · intro _ _
      rw [subsingleton_iff_top_eq_bot] at h
      exact Subsingleton.allEq _ _
    grind [← bot_eq_zero]

lemma sq_eq_bot (a : M) (ha : a ≠ ⊤) : a ^ 2 = 0 := by simp [pow_two, ha, bot_eq_zero]

instance : MulArchimedeanDualWithZero M where
  arch := by
    intro a b ha0 hb1
    use 2
    rwa [sq_eq_bot M b hb1.ne]

instance : NoNontrivialIdempotents M where
  no_idem p hp := by
    simp [IsIdempotentElem] at hp
    simp only [not_and, ne_eq, Decidable.not_not]
    contrapose!
    rwa [eq_comm]

theorem noZeroDivisors_iff_subsingletonZeroOne :
    NoZeroDivisors M ↔ SubsingletonZeroOne M := by
  constructor
  · rw [subsingletonZeroOne_iff, noZeroDivisors_iff]
    contrapose!
    intro ⟨a, ha0, ha1⟩
    use a, a
    simp [ha0, ha1, top_eq_one, bot_eq_zero]
  · intro h
    infer_instance

theorem isReduced_iff_subsingletonZeroOne :
    IsReduced M ↔ SubsingletonZeroOne M := by
  constructor
  · rw [subsingletonZeroOne_iff, isReduced_iff]
    contrapose!
    intro ⟨a, ha0, ha1⟩
    use a
    unfold IsNilpotent
    constructor
    · use 2
      exact sq_eq_bot M a ha1
    · exact ha0
  · intro h
    infer_instance

variable [TopologicalSpace M] [OrderTopology M]

theorem continuousMul_of_isOpen_top (ht : IsOpen {(⊤ : M)}) : ContinuousMul M := by
  by_cases hS : Subsingleton M
  · infer_instance
  rw [← subsingleton_iff_top_eq_bot] at hS
  refine ContinuousMul.mk ?_
  rw [OrderTopology.continuous_iff]
  intro x
  constructor
  · by_cases! hx : x = ⊤
    · simp [hx]
    have h : (fun p : M × M ↦ p.1 * p.2) ⁻¹' Set.Ioi x = {⊤} ×ˢ Set.Ioi x ∪ Set.Ioi x ×ˢ {⊤} := by
      grind [not_lt_bot]
    rw [h]
    refine IsOpen.union ?_ ?_
    · exact IsOpen.prod ht (isOpen_Ioi' _)
    · exact IsOpen.prod (isOpen_Ioi' _) ht
  · by_cases! hx : x = ⊤
    · have h : (fun p : M × M ↦ p.1 * p.2) ⁻¹' Set.Iio x =
          Set.univ ×ˢ Set.Iio ⊤ ∪ Set.Iio ⊤ ×ˢ Set.univ := by
        grind [lt_top_iff_ne_top]
      rw [h]
      refine IsOpen.union ?_ ?_
      · exact IsOpen.prod isOpen_univ (isOpen_Iio' _)
      · exact IsOpen.prod (isOpen_Iio' _) isOpen_univ
    by_cases! hx : x = ⊥
    · simp [hx]
    suffices (fun p : M × M ↦ p.1 * p.2) ⁻¹' Set.Iio x =
        (Set.Iio (⊤ : M) ×ˢ Set.Iio (⊤ : M) ∪ Set.univ ×ˢ Set.Iio x ∪ Set.Iio x ×ˢ Set.univ) by
      rw [this]
      refine IsOpen.union ?_ ?_
      · refine IsOpen.union ?_ ?_
        · exact IsOpen.prod (isOpen_Iio' _) (isOpen_Iio' _)
        · exact IsOpen.prod isOpen_univ (isOpen_Iio' _)
      · exact IsOpen.prod (isOpen_Iio' _) isOpen_univ
    grind [lt_top_iff_ne_top, bot_lt_iff_ne_bot]

theorem nilpotent_of_isOpen_top (ht : IsOpen {(⊤ : M)}) : Nilpotent M := by
  have : ContinuousMul M := continuousMul_of_isOpen_top M ht
  refine Nilpotent.mk ?_
  intro p hp
  unfold IsNilpotent
  use 2
  exact sq_eq_bot M p hp

theorem strict_iff_subsingletonZeroOne : Strict M ↔ SubsingletonZeroOne M := by
  constructor
  · rw [subsingletonZeroOne_iff_not_nontrivialZeroOne, strict_iff, posMulStrictMono_iff]
    contrapose!
    intro h hcm
    obtain ⟨a, ha0, ha1⟩ := h.exists_ne
    use a
    constructor
    · rwa [← bot_eq_zero, bot_lt_iff_ne_bot]
    use 0, a
    constructor
    · rwa [← bot_eq_zero, bot_lt_iff_ne_bot]
    simp [ha1, bot_eq_zero, top_eq_one]
  · intro h
    infer_instance

end PartialOrder

@[implicit_reducible]
def drasticTnorm [CompleteLinearOrder M] [TopologicalSpace M] [OrderTopology M] :
    Tnorm M where
  toCommMonoidWithZero := drasticMonoid M
  toIsTopOneClass := inferInstance
  toIsOrderedMonoid := inferInstance

end DrasticTnorm



-- Half product Tnorm
-- this is just what I call it and it is not a Tnorm under the usual definition
--   since it's an operation on [0.5,1] not [0,1]

section HalfProdTnorm

def HalfProdTnorm := Set.Icc (1 / 2 : ℝ) 1

noncomputable
instance : CompleteLinearOrder HalfProdTnorm := by
  have hf : Fact (1 / 2 ≤ (1 : ℝ)) := by grind only [fact_iff]
  exact instCompleteLinearOrderElemIccOfFactLe
instance : OrderTopology HalfProdTnorm := by
  unfold HalfProdTnorm
  exact orderTopology_of_ordConnected

noncomputable
def halfProd (p q : HalfProdTnorm) : HalfProdTnorm := ⟨(p * q ⊔ 1 / 2), by
  simp only [HalfProdTnorm, Set.mem_Icc, le_sup_right, sup_le_iff, true_and] at ⊢ p q
  constructor
  · have h := mul_le_mul_of_nonneg p.2.2 q.2.2 (by grind) (by grind)
    rw [mul_one] at h
    exact h
  · grind
  ⟩

noncomputable instance instHalfProdMul : Mul HalfProdTnorm where mul := halfProd
noncomputable instance instHalfProdZero : Zero HalfProdTnorm := ⟨1 / 2, by grind [= HalfProdTnorm]⟩
noncomputable instance instHalfProdOne : One HalfProdTnorm := ⟨1, by grind [= HalfProdTnorm]⟩

@[grind =] lemma halfProd_zero : (0 : HalfProdTnorm) = (1 / 2 : ℝ) := rfl
@[grind =] lemma halfProd_one : (1 : HalfProdTnorm) = (1 : ℝ) := rfl
@[grind =] lemma halfProd_mul {p q : HalfProdTnorm} : (p * q).1 = (p.1 * q.1 ⊔ 1 / 2) := rfl

noncomputable
def lukHalfProdEquiv : @OrderMonoidIso unitInterval HalfProdTnorm _ _ (LukTnorm.lukMul ℝ) _ := by
  refine @OrderMonoidIso.mk unitInterval HalfProdTnorm _ _ (LukTnorm.lukMul ℝ) _ ?_ ?_
  · refine @MulEquiv.mk unitInterval HalfProdTnorm (LukTnorm.lukMul ℝ) _ ?_ ?_
    · refine Equiv.mk ?_ ?_ ?_ ?_
      · use fun ⟨p, hp⟩ ↦ ⟨2 ^ (p - 1), by
          grind [Real.rpow_le_rpow_left_iff, Real.rpow_neg_one 2, Real.rpow_zero 2,
            = HalfProdTnorm]⟩
      · use fun ⟨p, hp⟩ ↦ ⟨(Real.logb 2 p) + 1, by
          simp only [HalfProdTnorm, one_div, Set.mem_Icc, add_le_iff_nonpos_left] at hp ⊢
          constructor
          · suffices -1 ≤ Real.logb 2 p by grind
            grind [Real.le_logb_iff_rpow_le, Real.rpow_neg_one 2]
          · grind [Real.logb_nonpos]⟩
      · intro ⟨p, hp⟩
        simp
      · intro ⟨p, hp⟩
        simp only [add_sub_cancel_right, Subtype.mk.injEq]
        rw [Real.rpow_logb (by grind) (by grind) (by grind [= HalfProdTnorm])]
    · simp only [Std.max_eq_if, tsub_le_iff_right, zero_add, ← Subtype.val_inj, halfProd_mul,
        one_div, Subtype.forall, Set.mem_Icc, and_imp]
      intro p hp0 hp1 q hq0 hq1
      split_ifs
      · rename_i h1 h2
        refine le_antisymm ?_ ?_
        · rw [zero_sub, Real.rpow_neg_one 2]
          exact h2
        · rw [← Real.rpow_add zero_lt_two, Real.rpow_le_rpow_left_iff one_lt_two]
          grind
      · norm_num
      · rw [← Real.rpow_add zero_lt_two]
        ring_nf
      · rename_i h1 h2
        refine le_antisymm ?_ ?_
        · push Not at h2
          rw [← Real.rpow_add zero_lt_two] at h2
          grind
        · rw [← Real.rpow_neg_one 2, Real.rpow_le_rpow_left_iff one_lt_two]
          grind
  · simp

end HalfProdTnorm
