import Mathlib

/-!
Translation from Birkhoff:

m-lattice is MulSupDistrib (+ lattice)
integral is IsTopOneClass
-/

/-- Typeclass that says that multiplication distributes over sups -/
class MulSupDistrib (α : Type*) [SemilatticeSup α] [Mul α] where
  mul_sup : ∀ a b c : α, a * (b ⊔ c) = a * b ⊔ a * c
  sup_mul : ∀ a b c : α, (a ⊔ b) * c = a * c ⊔ b * c

/-- Right residual is ⇨ and left residual is / -/
class IsResiduated (α : Type*) [Lattice α] [Mul α] extends HImp α, Div α where
  himp_right_residual' : ∀ a b c : α, c ≤ a ⇨ b ↔ c * b ≤ a -- same under MulLeftMono/MulRightMono
  himp_right_residual : ∀ a b : α, (a ⇨ b) * b ≤ a ∧ ∀ c : α, c * b ≤ a → c ≤ a ⇨ b
  div_left_residual : ∀ a b : α, b * (a / b) ≤ a ∧ ∀ c : α, b * c ≤ a → c ≤ a / b

variable {α : Type*}

section SemilatticeSup

variable [SemilatticeSup α]

theorem mul_sup' [Mul α] [MulSupDistrib α] (a b c : α) : a * (b ⊔ c) = a * b ⊔ a * c :=
  MulSupDistrib.mul_sup a b c

theorem sup_mul' [Mul α] [MulSupDistrib α] (a b c : α) : (a ⊔ b) * c = a * c ⊔ b * c :=
  MulSupDistrib.sup_mul a b c

theorem MulSupDistrib.toMulLeftMono [Mul α] [MulSupDistrib α] : MulLeftMono α where
  elim a b c h := by
    simp only at h ⊢
    rw [← left_eq_sup] at h ⊢
    conv_lhs => rw [h, mul_sup]

theorem MulSupDistrib.toMulRightMono [Mul α] [MulSupDistrib α] : MulRightMono α where
  elim a b c h := by
    simp only at h ⊢
    rw [Function.swap_def]
    simp only [← right_eq_sup] at h ⊢
    conv_lhs => rw [h, sup_mul]

end SemilatticeSup

section Lattice

variable [Lattice α]

theorem sup_mul_inf_le [CommMagma α] [MulSupDistrib α] (a b : α) : (a ⊔ b) * (a ⊓ b) ≤ a * b := by
  rw [sup_mul', sup_le_iff]
  constructor
  · have : MulLeftMono α := MulSupDistrib.toMulLeftMono
    exact mul_le_mul_right inf_le_right a
  · have : MulRightMono α := MulSupDistrib.toMulRightMono
    rw [mul_comm]
    exact mul_le_mul_left inf_le_left b

theorem inf_eq_mul [CommMonoid α] [MulSupDistrib α] {a b : α} (h : a ⊔ b = 1) : a ⊓ b = a * b := by
  refine le_antisymm ?_ ?_
  · rw [← one_mul (a ⊓ b), ← h]
    exact sup_mul_inf_le a b
  · refine le_inf ?_ ?_
    · conv_rhs => rw [← mul_one a, ← h]
      have : MulLeftMono α := MulSupDistrib.toMulLeftMono
      exact mul_le_mul_right le_sup_right a
    · conv_rhs => rw [← one_mul b, ← h]
      have : MulRightMono α := MulSupDistrib.toMulRightMono
      exact mul_le_mul_left le_sup_left b

end Lattice

-- variable {α : Type*}

-- instance [Mul α] [LinearOrder α] [MulRightMono α] [MulLeftMono α] : MulSupDistrib α where
--   mul_sup := mul_max
--   sup_mul := max_mul

-- instance [Group α] [Lattice α] [MulRightMono α] [MulLeftMono α] : MulSupDistrib α where
--   mul_sup a b c := mul_sup b c a
--   sup_mul := sup_mul

-- open Pointwise

-- instance [NonUnitalNonAssocSemiring α] : MulSupDistrib (AddSubmonoid α) where
--   mul_sup _ _ _ := AddSubmonoid.mul_sup
--   sup_mul _ _ _ := AddSubmonoid.sup_mul


-- instance [Semiring α] {β : Type*} [Semiring β] [Module α β] [IsScalarTower α β β] :
--     MulSupDistrib (Submodule α β) where
--   mul_sup := Submodule.mul_sup
--   sup_mul := Submodule.sup_mul

-- variable {R : Type*} [CommRing R]

-- #synth CommMagma (Ideal R)
