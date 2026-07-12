import Mathlib
import Tnorms.Basic.Defs
import Tnorms.Basic.Algebra
import Tnorms.Basic.ContinuousAlgebra
import Tnorms.Util.Mathlib

/-!
define some basic T-norms:
  * the product T-norm
  * the Minimum (or Godel) T-norm
  * the Łukasiewicz T-norm
  * the drastic T-norm
  * the nilpotent minimum T-norm (TODO)

TODOs:
  * Improve file docstring
  * Add the nilpotent minimum
  * Delete comments once we are sure this is the right approach (I think we are sure now.)
-/

-- TODO: remove this namespace?
namespace Tnorm



section ProdTnorm

-- TODO: move this
instance instOneTop_unitInterval : OneTop unitInterval where
  le_one := by
    intro p
    rw [← Subtype.coe_le_coe]
    exact p.2.2

alias ProdTnorm := unitInterval

-- noncomputable instance instProdTnorm : Tnorm unitInterval := by solve_by_elim
@[reducible]
def prodTnorm : Tnorm unitInterval where

noncomputable
instance instProdFuzzyLogic : @IsFuzzyLogic unitInterval _ _ prodTnorm :=
  @IsFuzzyLogic.mk unitInterval _ _ prodTnorm _ _

end ProdTnorm



section MinTnorm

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

instance minMul_continuousMul [LinearOrder M] [TopologicalSpace M] [OrderClosedTopology M] :
  @ContinuousMul M _ (minMul M) := @ContinuousMul.mk M _ (minMul M) continuous_min

instance [SemilatticeInf M] [BoundedOrder M] : @OneTop M _ (minMonoid M).toOne := by
  refine @OneTop.mk M _ (minMonoid M).toOne ?_
  intro a
  exact le_top

@[reducible]
def minTnorm [CompleteLinearOrder M] [TopologicalSpace M] [OrderTopology M] : Tnorm M where
  toCommMonoidWithZero := minMonoid M
  toOneTop := inferInstance
  mul_le_mul_left := fun _ _ h _ ↦ inf_le_inf_right _ h

instance minTnorm_isFuzzyLogic [CompleteLinearOrder M] [TopologicalSpace M] [OrderTopology M]
    [FirstCountableTopology M] : @IsFuzzyLogic M _ _ (minTnorm M) :=
  @IsFuzzyLogic.mk M _ _ (minTnorm M) _ _

end MinTnorm


-- the Łukasiewicz T-norm

section LukTnorm

open unitInterval

-- def LukTnorm := unitInterval

-- noncomputable
-- instance : CompleteLinearOrder LukTnorm := instCompleteLinearOrderElemIccOfFactLe
-- instance : OrderTopology LukTnorm := by
--   unfold LukTnorm
--   exact orderTopology_of_ordConnected

-- instance instLukDenselyOrdered : DenselyOrdered LukTnorm := by
--   unfold LukTnorm
--   exact Set.instDenselyOrdered

-- abbrev luk (p q : unitInterval) : unitInterval := ⟨(max 0 (p.1 + q - 1)), by grind⟩

@[reducible]
def lukMul : Mul I where mul p q := ⟨(max 0 (p.1 + q - 1)), by grind⟩

-- instance instLukMul : Mul LukTnorm where mul := luk
-- instance instLukOne : One LukTnorm where one := (1 : unitInterval)
-- instance instLukZero : Zero LukTnorm where zero := (0 : unitInterval)

-- instance instLukNeZeroOne : NeZero (1 : LukTnorm) where
--   out := by simp [LukTnorm]

-- instance instLukOneTop : OneTop LukTnorm where
--   le_one := by simp [show (1 : LukTnorm) = (⊤ : LukTnorm) by rfl]

instance : @ContinuousMul I _ lukMul :=
  @ContinuousMul.mk _ _ lukMul <| Continuous.subtype_mk (by fun_prop) _

@[reducible]
def lukSemigroup : Semigroup I where
  mul p q := ⟨(max 0 (p.1 + q - 1)), by grind⟩
  mul_assoc := by
    simp [HMul.hMul, Mul.mul]
    grind

@[reducible]
def lukMonoid : CommMonoidWithZero I where
  toMul := lukMul
  npow := @npowRecAuto I lukSemigroup _
  mul_assoc := @mul_assoc I lukSemigroup
  mul_comm := by
    simp [HMul.hMul]
    grind
  one_mul := by
    simp [HMul.hMul, Mul.mul]
    grind
  mul_one := by
    simp [HMul.hMul, Mul.mul]
    grind
  zero_mul := by
    simp [HMul.hMul, Mul.mul]
    grind
  mul_zero := by
    simp [HMul.hMul, Mul.mul]
    grind

@[reducible]
def lukTnorm : Tnorm I where
  toCommMonoidWithZero := lukMonoid
  toOneTop := inferInstance
  mul_le_mul_left := by
    simp [HMul.hMul, Mul.mul]
    grind

noncomputable instance instLukFuzzyLogic : @IsFuzzyLogic I _ _ lukTnorm := by
  refine @IsFuzzyLogic.mk I _ _ lukTnorm ?_ _
  exact @instLeftContinuousMulOfContinuousMul I lukMonoid.toCommMonoid _ _ _

lemma luk_pow_le_max (q : I) (n : ℕ) (hn : n > 1) :
    (lukMonoid.npow n q : I) ≤ max 0 (n * (q.1 - 1) + 1) := by
  induction n with
  | zero => grind
  | succ n ih =>
    have hn0 : n ≠ 0 := by grind
    by_cases! hn1 : n = 1
    · subst hn1
      simp only [Nat.reduceAdd, @npow_eq_pow I lukMonoid.toMonoid, @pow_two I lukMonoid.toMonoid,
        Nat.cast_ofNat, two_mul, le_sup_iff]
      simp only [HMul.hMul, Mul.mul, sup_le_iff, le_refl, tsub_le_iff_right, zero_add, true_and]
      grind
    specialize ih (by grind)
    rw [@npow_eq_pow I lukMonoid.toMonoid] at ih
    push_cast
    rw [@npow_eq_pow I lukMonoid.toMonoid, @pow_succ I lukMonoid.toMonoid, add_mul, one_mul]
    conv => lhs; simp only [HMul.hMul, Mul.mul]
    grind

local instance : CommMonoidWithZero I := lukMonoid

instance instLukNilpotent : Nilpotent I where
  nilpt p hp := by
    rw [← unitInterval.lt_one_iff_ne_one, ← unitInterval.coe_lt_one] at hp
    have hp : 0 < 1 - p.1 := by grind
    obtain ⟨n, hn⟩ := Archimedean.arch (1 : ℝ) hp
    simp only [nsmul_eq_mul] at hn
    use (n + 2)
    have hp := luk_pow_le_max p (n + 2) (by grind)
    suffices (n + 2) * (p.1 - 1) + 1 ≤ 0 by
      simp [this] at hp
      exact le_antisymm hp (by unit_interval)
    grind

local instance : Tnorm I := lukTnorm

lemma luk_LImp_eq_min (p q : I) :
    p ⇒ q = ⟨min 1 (1 - p.1 + q), by grind⟩ := by
  refine le_antisymm ?_ ?_
  · simp [LImp_def, HMul.hMul, Mul.mul, ← Subtype.coe_le_coe]
    grind
  · rw [le_LImp_iff_mul_le]
    simp [HMul.hMul, Mul.mul, ← Subtype.coe_le_coe]
    grind

end LukTnorm



-- the drastic T-norm

section DrasticTnorm

variable {M : Type*}

@[reducible]
def drasticMul [Bot M] [Top M] [DecidableEq M] : Mul M where
  mul := fun p q ↦ if p = ⊤ then q else if q = ⊤ then p else ⊥

@[reducible]
def drasticMonoid [PartialOrder M] [BoundedOrder M] [DecidableEq M] : CommMonoidWithZero M where
  toMul := drasticMul
  zero := ⊥
  one := ⊤
  mul_assoc a b c := by
    by_cases! h : (⊤ : M) = ⊥
    · rw [subsingleton_iff_top_eq_bot] at h
      exact Subsingleton.allEq _ _
    simp [HMul.hMul, Mul.mul]
    grind
  mul_comm := by
    simp [HMul.hMul, Mul.mul]
    grind
  one_mul := by simp [HMul.hMul, Mul.mul, OfNat.ofNat]
  mul_one := by simp [HMul.hMul, Mul.mul, OfNat.ofNat]
  zero_mul a := by
    simp [HMul.hMul, Mul.mul, OfNat.ofNat, Zero.zero]
    intro h
    exact eq_bot_of_top_eq_bot h.symm a
  mul_zero a := by
    simp [HMul.hMul, Mul.mul, OfNat.ofNat, Zero.zero]
    intro ha h
    exact eq_bot_of_top_eq_bot h.symm a

@[reducible]
def drasticTnorm (M : Type*) [CompleteLinearOrder M] [TopologicalSpace M] [OrderTopology M] :
    Tnorm M where
  toCommMonoidWithZero := drasticMonoid
  le_one := by
    intro a
    exact StrictMono.maximal_preimage_top (fun ⦃a b⦄ a_1 ↦ a_1) rfl a
  mul_le_mul_left _ _ _ _ := by
    simp [HMul.hMul, Mul.mul]
    grind [bot_le]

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
def lukHalfProdEquiv : @OrderMonoidIso unitInterval HalfProdTnorm _ _ lukMul _ := by
  refine @OrderMonoidIso.mk unitInterval HalfProdTnorm _ _ lukMul _ ?_ ?_
  · refine @MulEquiv.mk unitInterval HalfProdTnorm lukMul _ ?_ ?_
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
