import Mathlib
import Tnorms.Basic.Defs
import Tnorms.Basic.Algebra
import Tnorms.Basic.ContinuousAlgebra
import Tnorms.Util.Mathlib

/-
define some basic T-norms:
  * the product T-norm
  * the Minimum (or Godel) T-norm
  * the Łukasiewicz T-norm
  * the drastic T-norm
  * the nilpotent minimum T-norm
-/

namespace Tnorm



section ProdTnorm

instance instOneTop_unitInterval : OneTop unitInterval where
  le_one := by
    intro p
    rw [← Subtype.coe_le_coe]
    exact p.2.2

-- product T-norm

abbrev ProdTnorm := unitInterval

instance instProdTnorm : Tnorm ProdTnorm := by solve_by_elim
instance instProdFuzzyLogic : FuzzyLogic ProdTnorm := by solve_by_elim

end ProdTnorm


-- minimum T-norm

section MinTnorm

local instance instMinMul {M : Type*} [Min M] : Mul M where mul := min
lemma Min.mul_eq_min {M : Type*} [Min M] (a b : M) : a * b = min a b := rfl

local instance Min.instTopOne {M : Type*} [Top M] : One M where one := ⊤
lemma Min.one_eq_top {M : Type*} [Top M] : (1 : M) = (⊤ : M) := rfl

local instance Min.instBotZero {M : Type*} [Bot M] : Zero M where zero := ⊥
lemma Min.zero_eq_bot {M : Type*} [Bot M] : (0 : M) = (⊥ : M) := rfl

local instance instMinContinuousMul {M : Type*} [CompleteLinearOrder M] [TopologicalSpace M]
    [OrderTopology M] : ContinuousMul M where
  continuous_mul := by
    simp_rw [Min.mul_eq_min]
    exact continuous_min

local instance instMinCommMonoidWithZero {M : Type*} [CompleteLinearOrder M] :
    CommMonoidWithZero M where
  mul := min
  mul_assoc := by simp [min_assoc, Min.mul_eq_min]
  mul_comm := by simp [min_comm, Min.mul_eq_min]
  one_mul := by simp [Min.mul_eq_min, Min.one_eq_top]
  mul_one := by simp [Min.mul_eq_min, Min.one_eq_top]
  zero_mul := by simp [Min.mul_eq_min, Min.zero_eq_bot]
  mul_zero := by simp [Min.mul_eq_min, Min.zero_eq_bot]

def MinTnorm (M : Type*) [CompleteLinearOrder M] [TopologicalSpace M] [OrderTopology M] :
    Tnorm M where
  le_one := by
    intro p
    exact StrictMono.maximal_preimage_top (fun ⦃a b⦄ a_1 ↦ a_1) rfl p
  mul_le_mul_left := by
    intro a b hab c
    simp only [Min.mul_eq_min, inf_le_inf_right _ hab]

def MinFuzzyLogic (M : Type*) [CompleteLinearOrder M] [TopologicalSpace M] [OrderTopology M]
  [FirstCountableTopology M] : FuzzyLogic M :=
  { toLeftContinuousMul := instLeftContinuousMulOfContinuousMul, toTnorm := MinTnorm M}

end MinTnorm


-- the Łukasiewicz T-norm

section LukTnorm

def LukTnorm := unitInterval

noncomputable
instance : CompleteLinearOrder LukTnorm := instCompleteLinearOrderElemIccOfFactLe
instance : OrderTopology LukTnorm := by
  unfold LukTnorm
  exact orderTopology_of_ordConnected

instance instLukDenselyOrdered : DenselyOrdered LukTnorm := by
  unfold LukTnorm
  exact Set.instDenselyOrdered

abbrev luk (p q : unitInterval) : unitInterval := ⟨(max 0 (p.1 + q - 1)), by grind⟩



instance instLukMul : Mul LukTnorm where mul := luk
instance instLukOne : One LukTnorm where one := (1 : unitInterval)
instance instLukZero : Zero LukTnorm where zero := (0 : unitInterval)


instance instLukNeZeroOne : NeZero (1 : LukTnorm) where
  out := by simp [LukTnorm]

instance instLukContinuousMul : ContinuousMul LukTnorm where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ ?_
    refine Continuous.max continuous_const ?_
    refine Continuous.add ?_ continuous_const
    exact Continuous.add (Continuous.fst' continuous_subtype_val)
      (Continuous.snd' continuous_subtype_val)

instance instLukCommMonoidWithZero : CommMonoidWithZero LukTnorm where
  mul_assoc := by
    simp only [HMul.hMul, Mul.mul, Subtype.mk.injEq, Subtype.forall]
    grind [= LukTnorm.eq_def]
  mul_comm := by
    simp only [HMul.hMul, Mul.mul, Subtype.mk.injEq, Subtype.forall]
    grind [= LukTnorm.eq_def]
  one_mul := by
    simp only [HMul.hMul, Mul.mul, Subtype.forall, Subtype.mk.injEq, Set.Icc.coe_one]
    grind [= LukTnorm.eq_def]
  mul_one := by
    simp only [HMul.hMul, Mul.mul, Subtype.forall, Subtype.mk.injEq, Set.Icc.coe_one]
    grind [= LukTnorm.eq_def]
  zero_mul := by
    simp only [HMul.hMul, Mul.mul, luk, Set.Icc.coe_zero, Subtype.forall]
    grind [= LukTnorm.eq_def]
  mul_zero := by
    simp only [HMul.hMul, Mul.mul, luk, Set.Icc.coe_zero, Subtype.forall]
    grind [= LukTnorm.eq_def]


instance instLukTnorm : Tnorm LukTnorm where
  mul_le_mul_left := by
    simp only [HMul.hMul, Mul.mul, Subtype.mk_le_mk, le_sup_iff, sup_le_iff, le_refl,
      tsub_le_iff_right, zero_add, true_and, sub_nonneg, sub_add_cancel, add_le_add_iff_right,
      Subtype.coe_le_coe, Subtype.forall]
    grind
  le_one := by simp [show (1 : LukTnorm) = (⊤ : LukTnorm) by rfl]

instance instLukFuzzyLogic : FuzzyLogic LukTnorm := by solve_by_elim

lemma luk_pow_le_max (q : LukTnorm) (n : ℕ) (hn : n > 1) : (q ^ n : LukTnorm) ≤ max 0 (n * (q.1 - 1) + 1) := by
  induction n with
  | zero => grind
  | succ n ih =>
    have hn0 : n ≠ 0 := by grind
    by_cases! hn1 : n = 1
    · subst hn1
      simp only [Nat.reduceAdd, pow_two, Nat.cast_ofNat, two_mul, le_sup_iff]
      simp only [HMul.hMul, Mul.mul, sup_le_iff, le_refl, tsub_le_iff_right, zero_add, true_and]
      grind
    specialize ih (by grind)
    push_cast
    rw [pow_succ, add_mul, one_mul]
    conv => lhs; simp only [HMul.hMul, Mul.mul]
    have hqnt : 0 ≤ q.1 ∧ q.1 ≤ 1 := q.2
    grind


instance instLukNilpotent : Nilpotent LukTnorm where
  nilpt := by
    intro p hp
    rw [← unitInterval.lt_one_iff_ne_one, ← unitInterval.coe_lt_one] at hp
    have hp : 0 < 1 - p.1 := by grind
    obtain ⟨n, hn⟩ := Archimedean.arch (1 : ℝ) hp
    simp only [nsmul_eq_mul] at hn
    use (n + 2)
    have hp := luk_pow_le_max p (n + 2) (by grind)
    suffices (n + 2) * (p.1 - 1) + 1 ≤ 0 by
      simp [this] at hp
      refine le_antisymm hp ?_
      exact (p ^ (n + 2)).2.1
    grind



lemma luk_LImp_eq_min (p q : LukTnorm) :
    p ⇒ q = ⟨min 1 (1 - p.1 + q), by grind [= LukTnorm.eq_def]⟩ := by
  refine le_antisymm ?_ ?_
  · simp [LImp_def, HMul.hMul, Mul.mul, luk, ← Subtype.coe_le_coe]
    grind [= LukTnorm.eq_def]
  · rw [le_LImp_iff_mul_le]
    simp [HMul.hMul, Mul.mul, luk, ← Subtype.coe_le_coe]
    grind [= LukTnorm.eq_def]


end LukTnorm



-- the drastic T-norm

section DrasticTnorm

variable {M : Type*}

local instance instDrasticMul [Zero M] [One M] [DecidableEq M] : Mul M where
  mul := fun p q ↦ if p = 1 then q else if q = 1 then p else 0
lemma Drastic.mul_eq [Zero M] [One M] [DecidableEq M] (p q : M) :
    p * q = if p = 1 then q else if q = 1 then p else 0 := rfl

local instance Drastic.instTopOne {M : Type*} [Top M] : One M where one := ⊤
lemma Drastic.one_eq_top {M : Type*} [Top M] : (1 : M) = (⊤ : M) := rfl

local instance Drastic.instBotZero {M : Type*} [Bot M] : Zero M where zero := ⊥
lemma Drastic.zero_eq_bot {M : Type*} [Bot M] : (0 : M) = (⊥ : M) := rfl


local instance instDrasticCommMonoidWithZero {M : Type*} [CompleteLinearOrder M] :
    CommMonoidWithZero M where
  mul_assoc := by simp [Drastic.mul_eq, Drastic.one_eq_top, Drastic.zero_eq_bot]; grind
  mul_comm := by simp [Drastic.mul_eq]; grind
  one_mul := by simp [Drastic.mul_eq]
  mul_one := by simp [Drastic.mul_eq]
  zero_mul := by simp [Drastic.mul_eq, Drastic.zero_eq_bot, Drastic.one_eq_top]; grind
  mul_zero := by simp [Drastic.mul_eq, Drastic.zero_eq_bot, Drastic.one_eq_top]; grind

def DrasticTnorm (M : Type*) [CompleteLinearOrder M] [TopologicalSpace M] [OrderTopology M] :
    Tnorm M where
  le_one := by
    intro p
    exact StrictMono.maximal_preimage_top (fun ⦃a b⦄ a_1 ↦ a_1) rfl p
  mul_le_mul_left := by
    intro a b hab c
    simp [Drastic.mul_eq, Drastic.zero_eq_bot, Drastic.one_eq_top]; split_ifs <;> grind [bot_le]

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
noncomputable instance instHalfProdZero : Zero HalfProdTnorm where
  zero := ⟨1 / 2, by grind [= HalfProdTnorm]⟩
noncomputable instance instHalfProdOne : One HalfProdTnorm where
  one := ⟨1, by grind [= HalfProdTnorm]⟩

@[grind =] lemma halfProd_zero : (0 : HalfProdTnorm) = (1 / 2 : ℝ) := rfl
@[grind =] lemma halfProd_one : (1 : HalfProdTnorm) = (1 : ℝ) := rfl
@[grind =] lemma halfProd_mul {p q : HalfProdTnorm} : (p * q).1 = (p.1 * q.1 ⊔ 1 / 2) := rfl

instance : Std.LawfulOrderLeftLeaningMax ℝ :=
  Std.LawfulOrderLeftLeaningMax.mk (by grind) (by grind)


noncomputable
def lukHalfProdEquiv : LukTnorm ≃*o HalfProdTnorm where
  toFun := fun ⟨p, hp⟩ ↦ ⟨2 ^ (p - 1), by
    grind [Real.rpow_le_rpow_left_iff, Real.rpow_neg_one 2, Real.rpow_zero 2,
      = HalfProdTnorm, = LukTnorm]⟩
  invFun := fun ⟨p, hp⟩ ↦ ⟨(Real.logb 2 p) + 1, by
    simp only [HalfProdTnorm, one_div, Set.mem_Icc, LukTnorm, add_le_iff_nonpos_left] at hp ⊢
    constructor
    · suffices -1 ≤ Real.logb 2 p by grind
      grind [Real.le_logb_iff_rpow_le, Real.rpow_neg_one 2]
    · grind [Real.logb_nonpos]⟩
  left_inv := by
    intro ⟨p, hp⟩
    simp
  right_inv := by
    intro ⟨p, hp⟩
    simp only [add_sub_cancel_right, Subtype.mk.injEq]
    rw [Real.rpow_logb (by grind) (by grind) (by grind [= HalfProdTnorm])]
  map_mul' := by
    simp only [LukTnorm, Std.max_eq_if, tsub_le_iff_right, zero_add, ← Subtype.val_inj,
      halfProd_mul, one_div, Subtype.forall, Set.mem_Icc, and_imp]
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
      · push_neg at h2
        rw [← Real.rpow_add zero_lt_two] at h2
        grind
      · rw [← Real.rpow_neg_one 2, Real.rpow_le_rpow_left_iff one_lt_two]
        grind
  map_le_map_iff' := by simp

end HalfProdTnorm
