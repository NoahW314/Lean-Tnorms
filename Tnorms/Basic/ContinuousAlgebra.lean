/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.Basic.ContinuousMul
import Tnorms.Basic.Algebra
import Tnorms.Util.Mathlib

/-!
TODOs:
  * Move typeclass defs to Defs file
  * Prove things about the typeclass in an organized way
  * General proof cleanup
  * File docstring
  * Weaken assumptions on typeclasses
-/

variable {M : Type*}

section Nilpotent

variable [TopologicalSpace M]

instance [MonoidWithZero M] [SubsingletonZeroOne M] [ContinuousMul M] : Nilpotent M where
  nilpt p hp := by simp [eq_zero_of_ne_one hp]

lemma not_isReduced_of_nilpotent [MonoidWithZero M] [Nilpotent M]
    (h : ∃ a : M, a ≠ 0 ∧ a ≠ 1) : ¬ IsReduced M := by
  simp only [isReduced_iff, not_forall]
  obtain ⟨x, hx⟩ := h
  use x
  simp only [exists_prop]
  grind [Nilpotent.nilpt]

end Nilpotent

section Strict


end Strict

-- Proposition 2.6
lemma idempt_iff_exists_pow_seq_tendsto {M : Type*} [Preorder M] [CommMonoidWithZero M]
    [IsOrderedMonoid M] [IsTopOneClass M] [TopologicalSpace M] [T2Space M] [RightContinuousMul M]
    (a : M) :
    IsIdempotentElem a ↔ ∃ p : M, Filter.Tendsto (p ^ ·) Filter.atTop (nhds a) := by
  constructor
  · intro ha
    use a
    have h : Filter.EventuallyEq Filter.atTop (a ^ ·) (fun _ ↦ a) := by
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      use 1
      grind [IsIdempotentElem.pow_eq]
    rw [Filter.tendsto_congr' h]
    exact tendsto_const_nhds
  · intro ⟨p, hp⟩
    suffices Filter.Tendsto ((p ^ ·) * (p ^ ·)) Filter.atTop (nhds a) ∧
        Filter.Tendsto ((p ^ ·) * (p ^ ·)) Filter.atTop (nhds (a * a)) by
      exact tendsto_nhds_unique this.2 this.1
    constructor
    · have hp2 : (p ^ ·) * (p ^ ·) = (fun n ↦ p ^ n) ∘ (fun n ↦ 2 * n) := by
        ext n
        simp [two_mul, pow_add]
      rw [hp2]
      refine Filter.Tendsto.comp hp <| Filter.tendsto_atTop_atTop_of_monotone ?_ ?_
      · grind [Monotone]
      · intro b
        use b
        grind
    · have := pow_right_anti₀ zero_le (le_one (a := p))
      exact right_cont (p ^ ·) (p ^ ·) a a this this hp hp

-- lemma sSup_mem_powSet [CompleteLattice M] [CommMonoidWithZero M]
--     [IsOrderedMonoid M] [IsBotZeroClass M] {p : M} (hp1 : p ≤ 1)
--     (s : Set (({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n, 0} : Set M))) :
--     sSup (Subtype.val '' s) ∈ {p ^ n | n : ℕ} ∪ {⨅ n, p ^ n, 0} := by
--   by_cases! hs : Subtype.val '' s = ∅
--   · simp [hs, bot_eq_zero]
--   by_cases! hs' : Subtype.val '' s ⊆ ({⨅ n, p ^ n, 0} : Set M)
--   · rw [hs.subset_pair_iff_eq] at hs'
--     rcases hs' with hs' | hs' | hs' <;> simp [hs']
--   have hs'' : sSup (Subtype.val '' s) = sSup (Subtype.val '' s \ ({⨅ n, p ^ n, 0} : Set M)) := by
--     refine le_antisymm ?_ <| sSup_le_sSup Set.sdiff_subset
--     refine sSup_le_sSup_of_isCofinalFor ?_
--     intro x hx
--     by_cases! hx' : x ∈ ({⨅ n, p ^ n, 0} : Set M)
--     · obtain ⟨n, hn⟩ : ∃ n, p ^ n ∈ Subtype.val '' s \ ({⨅ n, p ^ n, 0} : Set M) := by grind
--       use p ^ n
--       constructor
--       · exact hn
--       · simp at hx'
--         rcases hx' with hx' | hx'
--         · exact hx' ▸ iInf_le _ _
--         · exact hx' ▸ zero_le
--     · use x
--       simp [hx, hx']
--   simp [hs'']
--   right; right
--   use sInf {n : ℕ | p ^ n ∈ Subtype.val '' s \ ({⨅ n, p ^ n, 0} : Set M)}
--   rw [eq_comm, sSup_eq_of_forall_le_of_forall_lt_exists_gt]
--   · simp
--     intro q hq hqs hq' hq0
--     simp [hq', hq0] at hq
--     obtain ⟨n, hn⟩ := hq
--     subst hn
--     refine pow_right_anti₀ zero_le hp1 <| Nat.sInf_le ?_
--     simp [hqs, hq', hq0]
--   · simp
--     intro q hq
--     obtain ⟨n, hn⟩ : ∃ n, p ^ n ∈ Subtype.val '' s \ ({⨅ n, p ^ n, 0} : Set M) := by grind
--     have hnne : {n : ℕ | p ^ n ∈ Subtype.val '' s \ ({⨅ n, p ^ n, 0} : Set M)}.Nonempty := by
--       use n
--       exact hn
--     use p ^ sInf {n : ℕ | p ^ n ∈ Subtype.val '' s \ ({⨅ n, p ^ n, 0} : Set M)}
--     have hn' := Nat.sInf_mem hnne
--     constructorm* _ ∧ _
--     · use (by
--         right; right
--         use sInf {n : ℕ | p ^ n ∈ Subtype.val '' s \ ({⨅ n, p ^ n, 0} : Set M)})
--       grind
--     · grind
--     · grind
--     · simp [hq]

variable [CommMonoidWithZero M]

open ContDiff

lemma pow_choose [CompleteLattice M] [IsOrderedMonoid M] (p : M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (q : ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n} : Set M))
    (hq : q ≠ ⨅ n, p ^ n) :
    ∃ n, q = p ^ n ∧ q ≠ p ^ (n + 1) := by
  obtain ⟨q', hq'⟩ := q
  contrapose! hq
  simp at hq' hq ⊢
  rcases hq' with hq' | hq'
  · exact hq'
  · obtain ⟨n, hn⟩ := hq'
    refine le_antisymm ?_ <| hn ▸ iInf_le _ n
    symm at hn
    refine le_iInf ?_
    intro i
    by_cases! hin : i ≤ n
    · exact hn ▸ pow_right_anti₀ hp0 hp1 hin
    refine le_of_eq ?_
    induction i with
    | zero => simp at hin
    | succ i ih =>
      by_cases! hin' : n = i
      · subst hin'
        specialize hq n
        grind
      · specialize hq i
        grind

open Classical in
noncomputable
def elog [CompleteLattice M] [IsOrderedMonoid M] (p : M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
  ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n} : Set M) → ℕ∞ᵒᵈ :=
  fun q ↦ if hq : q = ⨅ n, p ^ n then ⊥ else (Classical.choose (pow_choose p hp0 hp1 q hq) : ℕ)

def epow [InfSet M] (p : M) : ℕ∞ᵒᵈ → ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n} : Set M)
  | none => ⟨⨅ i, p ^ i, by simp⟩
  | (n : ℕ) => ⟨p ^ n, by simp⟩

lemma bot_mem_elog_range [CompleteLattice M] [IsOrderedMonoid M] (p : M)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ⊥ ∈ Set.range (elog p hp0 hp1) := by
  simp
  use ⨅ n, p ^ n, by simp
  simp [elog]

lemma elog_epow [CompleteLattice M] [IsOrderedMonoid M] (p : M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : ℕ∞ᵒᵈ) (hx : x ∈ Set.range (elog p hp0 hp1)) :
    elog p hp0 hp1 (epow p x) = x := by
  sorry

lemma epow_elog [CompleteLattice M] [IsOrderedMonoid M] (p : M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n} : Set M)) :
    epow p (elog p hp0 hp1 x) = x := by
  sorry

instance {R : Type*} [AddMonoidWithOne R] [CharZero R] : CharZero Rᵒᵈ := inferInstanceAs <| CharZero R

instance {R : Type*} {p : ℕ} [AddMonoidWithOne R] [CharP R p] : CharP Rᵒᵈ p := inferInstanceAs <| CharP R p

-- lemma elog_injective [CompleteLattice M] [IsOrderedMonoid M] (p : M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
--     Function.Injective (elog p hp0 hp1) := by
--   intro ⟨q, hq⟩ ⟨r, hr⟩ h
--   simp [elog] at h
--   split_ifs at h with hq' hr' hr'
--   · grind
--   · symm at h
--     simp [← toDual_natCast, OrderDual.toDual_eq_bot] at h
--   · simp [← toDual_natCast, OrderDual.toDual_eq_bot] at h
--   · rw [← Subtype.coe_inj, (Classical.choose_spec (pow_choose p hp0 hp1 ⟨q, hq⟩ hq')).1,
--       (Classical.choose_spec (pow_choose p hp0 hp1 ⟨r, hr⟩ hr')).1, Nat.cast_inj.mp h]

lemma elog_le_elog_iff [CompleteLattice M] [IsOrderedMonoid M]
    (p : M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n} : Set M)) :
    elog p hp0 hp1 a ≤ elog p hp0 hp1 b ↔ a ≤ b := by
  simp [elog]
  split_ifs with ha hb hb
  · grind
  · simp [← Subtype.coe_le_coe, ha]
    obtain ⟨b', hb'⟩ := b
    simp at hb
    simp [hb] at hb'
    obtain ⟨n, hn⟩ := hb'
    simp [← hn]
    exact iInf_le _ n
  · obtain ⟨a', ha'⟩ := a
    simp at ha
    simp [ha] at ha'
    obtain ⟨n, hn⟩ := ha'
    simp [← toDual_natCast, ← Subtype.coe_le_coe, hb]
    subst hn
    contrapose! ha
    exact le_antisymm (le_iInf ha) <| iInf_le _ n
  · obtain ⟨a', ha'⟩ := a
    obtain ⟨b', hb'⟩ := b
    rw [← Subtype.coe_le_coe, ← toDual_natCast]
    nth_rw 2 [← toDual_natCast]
    rw [OrderDual.toDual_le_toDual, Nat.cast_le]
    conv_rhs => rw! [(Classical.choose_spec (pow_choose p hp0 hp1 _ ha)).1,
      (Classical.choose_spec (pow_choose p hp0 hp1 _ hb)).1]
    constructor
    · intro h
      exact pow_right_anti₀ hp0 hp1 h
    · contrapose!
      intro h
      refine not_le_of_gt ?_
      refine lt_of_le_of_lt ?_ <| lt_of_le_of_ne
        (pow_right_anti₀ hp0 hp1 (Nat.le_succ (Classical.choose (pow_choose p hp0 hp1 _ ha)))) ?_
      · exact pow_right_anti₀ hp0 hp1 (Nat.add_one_le_of_lt h)
      · have hac := Classical.choose_spec (pow_choose p hp0 hp1 _ ha)
        exact hac.1 ▸ hac.2.symm

-- lemma codRestrict_elog_bijective [CompleteLattice M] [IsOrderedMonoid M]
--     (p : M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
--     Function.Bijective
--     (Set.codRestrict (elog p hp0 hp1) (Set.range (elog p hp0 hp1)) (by simp)) := by
--   constructor
--   · rw [Set.injective_codRestrict]
--     exact elog_injective p hp0 hp1
--   · exact Set.codRestrict_range_surjective (elog p hp0 hp1)

noncomputable
def elogEquiv [CompleteLattice M] [IsOrderedMonoid M] (p : M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
  ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n} : Set M) ≃o (Set.range (elog p hp0 hp1)) where
  toFun := Set.codRestrict (elog p hp0 hp1) (Set.range (elog p hp0 hp1)) (by simp)
  invFun := fun x ↦ epow p x
  left_inv x := by simp [epow_elog]
  right_inv x := by simp [← Subtype.coe_inj, elog_epow]
  map_rel_iff' := by
    intro a b
    simp [← Subtype.coe_le_coe, elog_le_elog_iff p hp0 hp1]

@[implicit_reducible]
noncomputable
def ccloRange [CompleteLattice M] [IsOrderedMonoid M] (p : M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ConditionallyCompleteLinearOrder (Set.range (elog p hp0 hp1)) := by
  have : Inhabited (Set.range (elog p hp0 hp1)) := ⟨⊥, bot_mem_elog_range p hp0 hp1⟩
  refine subsetConditionallyCompleteLinearOrder _ ?_ ?_
  · intro s hs _
    simp [elog]
    have hss : sSup (Subtype.val '' s) ∈ Subtype.val '' s := csInf_mem (by simp [hs])
    simp at hss
    obtain ⟨⟨q, hq, hes⟩, hss⟩ := hss
    use q, hq
    grind [elog]
  · intro s hs _
    simp [elog]
    by_cases! h : sInf (Subtype.val '' s) = ⊥
    · use ⨅ n, p ^ n, by simp
      simp [h]
    · have hsi : sInf (Subtype.val '' s) ∈ Subtype.val '' s := by
        have : Nonempty (Subtype.val '' s) := by
          rw [Set.nonempty_coe_sort]
          simp [hs]
        refine ENat.sSup_mem_of_nonempty_of_lt_top ?_
        rwa [lt_top_iff_ne_top]
      simp [elog] at hsi
      obtain ⟨⟨q, hq, hq'⟩, hqs⟩ := hsi
      use q, hq

@[implicit_reducible]
noncomputable
def OrderIso.conditionallyCompleteLinearOrder {α β : Type*} [ConditionallyCompleteLinearOrder β]
  [PartialOrder α] (e : α ≃o β) : ConditionallyCompleteLinearOrder α where
  sup a b := e.symm (e a ⊔ e b)
  inf a b := e.symm (e a ⊓ e b)
  le_sup_left a b := by grw [le_symm_apply, le_sup_left (a := e a)]
  le_sup_right a b := by grw [le_symm_apply, le_sup_right (b := e b)]
  sup_le a b c hab hbc := by
    rw [← e.le_iff_le] at hab hbc
    grw [symm_apply_le, sup_le hab hbc]
  inf_le_left a b := by grw [symm_apply_le, inf_le_left]
  inf_le_right a b := by grw [symm_apply_le, inf_le_right]
  le_inf a b c hab hbc := by
    rw [← e.le_iff_le] at hab hbc
    grw [le_symm_apply, le_inf hab hbc]
  sSup s := e.symm (sSup (e '' s))
  sInf s := e.symm (sInf (e '' s))
  isLUB_csSup s hsne hsbdd := by
    conv_lhs => rw [← show e.symm '' e '' s = s by simp]
    refine e.symm.leftOrdContinuous (by simp [hsne]) ?_
    exact isLUB_csSup (by simp [hsne]) (by simp [hsbdd])
  isGLB_csInf s hsne hsbdd := by
    conv_lhs => rw [← show e.symm '' e '' s = s by simp]
    refine e.symm.rightOrdContinuous (by simp [hsne]) ?_
    exact isGLB_csInf (by simp [hsne]) (by simp [hsbdd])
  le_total a b := by
    rw [← e.le_iff_le, ← e.le_iff_le]
    exact le_total _ _
  toDecidableLE := Classical.decRel LE.le
  csSup_of_not_bddAbove s hs := by simp [csSup_of_not_bddAbove, hs]
  csInf_of_not_bddBelow s hs := by simp [csInf_of_not_bddBelow, hs]

-- lemma epow_elog [InfSet M] (p : M) (a : ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n, 0} : Set M)) :
--     epow p (elog p a) = a := by
--   obtain ⟨a, ha⟩ := a
--   unfold elog
--   split_ifs with hq hi
--   · simp [epow]
--     rw [Subtype.coe_mk] at hq
--     conv_rhs => rw! [Classical.choose_spec hq]
--     rfl
--   · simp [epow, ← hi]
--   · simp [epow]
--     grind

-- lemma epow_elog_image [InfSet M] (p : M)
--     (s : Set ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n, 0} : Set M)) :
--     epow p '' elog p '' s = s := by
--   sorry

-- lemma epow_sSup_elog [CompleteLattice M] (p : M)
--     (s : Set ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n, 0} : Set M)) :
--     epow p (sSup (elog p '' s)) = sSup (Subtype.val '' s) := by
--   sorry

-- lemma epow_sup_elog [CompleteLattice M] (p : M)
--     (a b : ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n, 0} : Set M)) :
--     epow p (elog p a ⊔ elog p b) = (Subtype.val a) ⊔ (Subtype.val b) := by
--   sorry

-- lemma epow_leftOrdContinuous [CompleteLattice M] (p : M) : LeftOrdContinuous (epow p) := by
--   intro s x hs h
--   by_cases! hst : ⊤ ∈ s
--   · sorry

--   rw [isLUB_iff_sSup_eq] at h
--   subst h
--   simp [isLUB_iff_le_iff, upperBounds]
--   intro a ha
--   constructor
--   · intro hea b hb
--     exact le_trans (epow_mono p <| le_sSup_of_le hb (by rfl)) hea
--   · intro h

--     sorry

@[implicit_reducible]
noncomputable
def instCCLOPowSubtype [CompleteLattice M] [IsOrderedMonoid M]
    (p : M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ConditionallyCompleteLinearOrder ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n} : Set M) :=
  @OrderIso.conditionallyCompleteLinearOrder _ _ (ccloRange p hp0 hp1) _ (elogEquiv p hp0 hp1)

@[implicit_reducible]
noncomputable
def instLOPowSubtype' [CompleteLattice M] [IsOrderedMonoid M]
    (p : M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    LinearOrder ({p ^ n | n : ℕ} : Set M) := by
  let :=  instCCLOPowSubtype p hp0 hp1
  refine LinearOrder.lift' (fun x : ({p ^ n | n : ℕ} : Set M) ↦
    (⟨x.1, by simp⟩ : ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n} : Set M))) ?_
  grind [Function.Injective]

variable [TopologicalSpace M]

-- @[implicit_reducible]
-- noncomputable
-- def CCLOPowSubtype [CompleteLattice M]
--     [IsOrderedMonoid M] [IsBotZeroClass M] {p : M} (hp1 : p ≤ 1) :
--     CompleteLinearOrder ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n, 0} : Set M) where
--   sup a b := ⟨a ⊔ b, by sorry⟩
--   inf a b := ⟨a ⊓ b, by sorry⟩
--   le_sup_left := by simp
--   le_sup_right := by simp
--   sup_le a b c hac hbc := by
--     simp_rw [← epow_sup_elog, Subtype.coe_eta]
--     rw [← epow_elog p c]
--     exact epow_mono p <| sup_le (elog_mono p hac) (elog_mono p hbc)
--   inf_le_left := by simp
--   inf_le_right := by simp
--   le_inf := by
--     sorry
--   sSup s := ⟨sSup s, by
--     rw [← epow_sSup_elog]
--     exact Subtype.coe_prop _
--   ⟩
--   sInf s := ⟨sInf s, by sorry⟩
--   isLUB_csSup s hsne hsbdd := by
--     simp_rw [← epow_sSup_elog, Subtype.coe_eta]
--     nth_rw 1 [← epow_elog_image p s]
--     refine epow_leftOrdContinuous p ?_ ?_
--     · sorry
--     · sorry
--   isGLB_csInf := by
--     sorry
--   le_total := by
--     sorry
--   toDecidableLE := Classical.decRel LE.le
--   csSup_of_not_bddAbove s h := by
--     suffices BddAbove s by contradiction
--     sorry
--   csInf_of_not_bddBelow s hs := by
--     suffices BddBelow s by contradiction
--     sorry

theorem orderTopologyPowSubtype' [CompleteLattice M] [IsOrderedMonoid M] [OrderTopology M]
    (p : M) :
    OrderTopology ({p ^ n | n : ℕ}) := sorry

open Classical in
noncomputable
abbrev extendToWithBot [InfSet M] (p : M) : ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n} : Set M) →
  WithBot ({p ^ n | n : ℕ}) :=
  fun ⟨q, hq⟩ ↦ if hqi : q = ⨅ n, p ^ n then none else some ⟨q, by simp_all⟩

abbrev withBotExtend [InfSet M] (p : M) : WithBot ({p ^ n | n : ℕ}) →
  ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n} : Set M)
  | none => ⟨⨅ n, p ^ n, by simp⟩
  | some q => ⟨q, by simp⟩

omit [TopologicalSpace M] in
lemma withBotExtend_extendToWithBot [InfSet M] (p : M) (q : M)
    (hq : q ∈ ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n} : Set M)) :
    withBotExtend p (extendToWithBot p ⟨q, hq⟩) = ⟨q, hq⟩ := by
  simp [withBotExtend, extendToWithBot]
  split_ifs with h
  · simp [h]
  · simp

omit [TopologicalSpace M] in
lemma extendToWithBot_withBotExtend [InfSet M] (p : M) (hp : ∀ n, p ^ n ≠ ⨅ i, p ^ i)
    (q : WithBot ({p ^ n | n : ℕ})) :
    (extendToWithBot p (withBotExtend p q)) = q := by
  simp [extendToWithBot]
  split_ifs with h
  · grind
  · cases q
    · simp at h
    · rfl

omit [TopologicalSpace M] in
lemma extendToWithBot_preimage_Ioi_bot [CompleteLattice M] (p : M) :
    (extendToWithBot p)⁻¹' (Set.Ioi ⊥) = Subtype.val ⁻¹' (Set.Ioi (⨅ n : ℕ, p ^ n)) := by
  ext ⟨x, n, hx⟩
  · simp [extendToWithBot, bot_lt_iff_ne_bot, WithBot.none_eq_bot]
    exact hx ▸ iInf_le _ _
  · rename_i hx
    subst hx
    simp [extendToWithBot, WithBot.none_eq_bot]

omit [TopologicalSpace M] in
lemma extendToWithBot_preimage_Ioi [CompleteLattice M] (p : M) (hp : ∀ n, p ^ n ≠ ⨅ i, p ^ i)
    (a : {p ^ n | n : ℕ}) :
    (extendToWithBot p)⁻¹' (Set.Ioi a) = Subtype.val ⁻¹' (Set.Ioi a.1) := by
  ext ⟨x, n, hx⟩
  · simp [← hx, extendToWithBot, hp n, WithBot.some_eq_coe, ← Subtype.coe_lt_coe]
  · rename_i hx
    subst hx
    obtain ⟨a, n, hn⟩ := a
    simp [extendToWithBot, WithBot.none_eq_bot, ← hn]
    exact not_lt_of_ge <| iInf_le _ _

omit [TopologicalSpace M] in
lemma extendToWithBot_preimage_Iio [CompleteLattice M] (p : M) (hp : ∀ n, p ^ n ≠ ⨅ i, p ^ i)
    (a : {p ^ n | n : ℕ}) :
    (extendToWithBot p)⁻¹' (Set.Iio a) = Subtype.val ⁻¹' (Set.Iio a.1) := by
  ext ⟨x, n, hx⟩
  · simp [← hx, extendToWithBot, hp n, WithBot.some_eq_coe, ← Subtype.coe_lt_coe]
  · rename_i hx
    subst hx
    obtain ⟨a, n, hn⟩ := a
    simp [extendToWithBot, WithBot.none_eq_bot, ← hn]
    exact lt_of_le_of_ne (iInf_le _ _) (hp n).symm

omit [TopologicalSpace M] in
lemma withBotExtend_preimage_Ioi_lt [CompleteLattice M] (p a : M) (ha : a < ⨅ n, p ^ n) :
    (Subtype.val ∘ withBotExtend p) ⁻¹' (Set.Ioi a) = Set.univ := by
  ext x
  cases x with
  | bot => simp [ha]
  | coe x =>
    obtain ⟨x, n, hx⟩ := x
    simp [← hx]
    exact lt_of_lt_of_le ha <| iInf_le _ _

omit [TopologicalSpace M] in
lemma withBotExtend_preimage_Ioi_inf [CompleteLattice M] [IsOrderedMonoid M] (p : M)
    (hp : ∀ n, p ^ n ≠ ⨅ i, p ^ i) :
    (Subtype.val ∘ withBotExtend p) ⁻¹' (Set.Ioi (⨅ n, p ^ n)) = Set.Ioi ⊥ := by
  ext x
  cases x with
  | bot => simp
  | coe x =>
    obtain ⟨x, m, hx⟩ := x
    subst hx
    simp
    exact lt_of_le_of_ne (iInf_le _ _) (hp m).symm

omit [TopologicalSpace M] in
lemma withBotExtend_preimage_Ioi_between [CompleteLattice M] [IsOrderedMonoid M] (p a : M)
    (n : ℕ) (hap : a < p ^ n) (hap' : ¬ a < p ^ (n + 1))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Subtype.val ∘ withBotExtend p) ⁻¹' (Set.Ioi a) =
    Set.Ioi (WithBot.some (⟨p ^ (n + 1), by simp⟩ : ({p ^ i | i : ℕ} : Set M))) := by
  ext x
  cases x with
  | bot =>
    simp
    contrapose! hap'
    exact lt_of_lt_of_le hap' <| iInf_le _ _
  | coe x =>
    obtain ⟨x, k, hx⟩ := x
    subst hx
    simp
    constructor
    · intro hk
      have hnk : k ≤ n + 1 := by
        contrapose! hap'
        exact lt_of_lt_of_le hk <| pow_right_anti₀ hp0 hp1 hap'.le
      refine lt_of_le_of_ne ?_ ?_
      · exact pow_right_anti₀ hp0 hp1 hnk
      · contrapose! hap'
        order
    · intro hk
      have hnk : k ≤ n := by
        contrapose! hap'
        rw [← Nat.add_one_le_iff] at hap'
        apply pow_right_anti₀ hp0 hp1 at hap'
        simp only at hap'
        order
      exact lt_of_lt_of_le hap <| pow_right_anti₀ hp0 hp1 hnk

omit [TopologicalSpace M] in
lemma withBotExtend_preimage_Ioi_incomp [CompleteLattice M] [IsOrderedMonoid M] (p a : M)
    (hage : ∀ n, ¬ a < p ^ n) :
    (Subtype.val ∘ withBotExtend p) ⁻¹' (Set.Ioi a) = ∅ := by
  ext x
  cases x with
  | bot =>
    simp
    contrapose! hage
    use 0
    exact lt_of_lt_of_le hage <| iInf_le _ _
  | coe x =>
    obtain ⟨x, m, hx⟩ := x
    subst hx
    simp
    grind

omit [TopologicalSpace M] in
lemma withBotExtend_preimage_Iio_lt [CompleteLattice M] [IsOrderedMonoid M] (p a : M)
    (ha : ∀ n, p ^ n < a) :
    (Subtype.val ∘ withBotExtend p) ⁻¹' (Set.Iio a) = Set.univ := by
  ext x
  cases x with
  | bot =>
    simp
    exact lt_of_le_of_lt (iInf_le _ _) (ha 0)
  | coe x =>
    obtain ⟨x, n, hx⟩ := x
    simp [← hx]
    exact ha n

omit [TopologicalSpace M] in
lemma withBotExtend_preimage_Iio_not_lt [CompleteLattice M] [IsOrderedMonoid M] (p a : M)
    (ha : ∀ n, ¬ p ^ n < a) (ha' : ¬ ⨅ n, p ^ n < a) :
    (Subtype.val ∘ withBotExtend p) ⁻¹' (Set.Iio a) = ∅ := by
  ext x
  cases x with
  | bot => simp [ha']
  | coe x =>
    obtain ⟨x, n, hx⟩ := x
    subst hx
    simp
    exact ha n

lemma not_iInf_lt_of_forall_not_lt [CompleteLattice M] [IsOrderedMonoid M] [IsModularLattice M]
    (p a : M) (ha : ∀ n, ¬ p ^ n < a) : ¬ ⨅ n, p ^ n < a := by
  by_contra! h
  obtain ⟨n, hn⟩ : ∃ n, p ^ n < p := by
    sorry
  let b := sSup {q : M | q ≤ a ∧ q ≤ p ∧ ¬ q ≤ p ^ n}
  have : ¬ (p ^ n ⊔ b) ⊓ p ≤ p ^ n ⊔ (b ⊓ p) := by
    have hap : (p ^ n ⊔ b) ⊓ p = p := by
      simp
      sorry
    have hap' : p ^ n ⊔ (b ⊓ p) = p ^ n := by
      simp
      suffices ∀ q : M, q ≤ b → q ≤ p → q ≤ p ^ n by
        exact this _ inf_le_left inf_le_right


      -- suffices b ⊓ p = b ⊓ p ^ n by
      --   exact this ▸ inf_le_right
      -- suffices IsGLB {b, p} (b ⊓ p ^ n) by
      --   exact IsGLB.unique isGLB_pair this
      -- simp [isGLB_iff_le_iff]
      -- intro c hcb
      -- constructor
      -- · intro hcp
      --   exact le_trans hcp hn.le
      -- · intro hcp

      --   sorry
      sorry
    order
  apply this
  exact sup_inf_le_assoc_of_le b hn.le

omit [TopologicalSpace M] in
lemma withBotExtend_preimage_Iio_not_lt' [CompleteLattice M] [IsOrderedMonoid M] (p a : M)
    (ha : ∀ n, ¬ p ^ n < a) (ha' : ⨅ n, p ^ n < a) :
    (Subtype.val ∘ withBotExtend p) ⁻¹' (Set.Iio a) = {⊥} := by
  ext x
  cases x with
  | bot =>
    simp [ha']
  | coe x =>
    obtain ⟨x, n, hx⟩ := x
    subst hx
    simp
    exact ha n

omit [TopologicalSpace M] in
lemma withBotExtend_preimage_Iio_between [CompleteLattice M] [IsOrderedMonoid M] (p a : M) (n : ℕ)
    (hpa : p ^ (n + 1) < a) (hpan : ¬ p ^ n < a) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Subtype.val ∘ withBotExtend p) ⁻¹' (Set.Iio a) =
    Set.Iio (WithBot.some (⟨p ^ n, by simp⟩ : ({p ^ i | i : ℕ} : Set M))) := by
  ext x
  cases x with
  | bot =>
    simp
    exact lt_of_le_of_lt (iInf_le _ _) hpa
  | coe x =>
    obtain ⟨x, m, hx⟩ := x
    subst hx
    simp
    constructor
    · intro h
      refine lt_of_le_of_ne ?_ (by lia)
      refine pow_right_anti₀ hp0 hp1 ?_
      contrapose! hpan
      exact lt_of_le_of_lt (pow_right_anti₀ hp0 hp1 hpan.le) h
    · intro h
      refine lt_of_le_of_lt ?_ hpa
      refine pow_right_anti₀ hp0 hp1 ?_
      rw [Nat.add_one_le_iff]
      contrapose! h
      exact not_lt_of_ge <| pow_right_anti₀ hp0 hp1 h

open Classical in
noncomputable
def infWithBotHomeo [CompleteLattice M] [IsOrderedMonoid M] [OrderTopology M] (p : M)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : ∀ n : ℕ, p ^ n ≠ ⨅ n, p ^ n) :
    @Homeomorph ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n} : Set M) (WithBot ({p ^ n | n : ℕ})) _
    (@TopologicalSpace.instWithBotOfOrderTopology _ _ _ (orderTopologyPowSubtype' p)) := by
  let := (@TopologicalSpace.instWithBotOfOrderTopology _ _ _ (orderTopologyPowSubtype' p))
  refine @Homeomorph.mk _ _ _ this ?_ ?_ ?_
  · refine Equiv.mk ?_ ?_ ?_ ?_
    · use extendToWithBot p
    · use withBotExtend p
    · intro ⟨q, hq⟩
      exact withBotExtend_extendToWithBot p q hq
    · exact extendToWithBot_withBotExtend p hp
  · simp [OrderTopology.continuous_iff]
    intro a
    cases a with
    | bot =>
      simp [extendToWithBot_preimage_Ioi_bot]
      exact continuous_subtype_val.isOpen_preimage _ <| isOpen_Ioi' _
    | coe a =>
      rw [extendToWithBot_preimage_Ioi p hp a, extendToWithBot_preimage_Iio p hp a]
      constructor
      · exact continuous_subtype_val.isOpen_preimage _ <| isOpen_Ioi' _
      · exact continuous_subtype_val.isOpen_preimage _ <| isOpen_Iio' _
  · simp [Topology.IsEmbedding.subtypeVal.continuous_iff, OrderTopology.continuous_iff]
    intro a
    constructor
    · by_cases! hage : ∀ n, ¬ a < p ^ n
      · rw [withBotExtend_preimage_Ioi_incomp p a hage]
        exact isOpen_empty
      by_cases! ha : a < ⨅ n, p ^ n
      · rw [withBotExtend_preimage_Ioi_lt p a ha]
        exact isOpen_univ
      by_cases! ha' : a = ⨅ n, p ^ n
      · subst ha'
        rw [withBotExtend_preimage_Ioi_inf p hp]
        exact isOpen_Ioi' _
      · obtain ⟨n, hap, hap'⟩ : ∃ n, a < p ^ n ∧ ¬ a < p ^ (n + 1) := by
          simp [lt_iff_le_and_ne, ha'] at ha
          contrapose! ha
          obtain ⟨n, hn⟩ := hage
          intro i
          refine le_of_lt ?_
          by_cases! hi : i ≤ n
          · exact lt_of_lt_of_le hn <| pow_right_anti₀ hp0 hp1 hi
          · induction i with
            | zero => simp at hi
            | succ i ih =>
              by_cases! hni : n = i
              · exact hni ▸ (ha n hn)
              · specialize ha i
                grind
        rw [withBotExtend_preimage_Ioi_between p a n hap hap' hp0 hp1]
        exact isOpen_Ioi' _
    · by_cases! ha : ∀ n, p ^ n < a
      · rw [withBotExtend_preimage_Iio_lt p a ha]
        exact isOpen_univ
      by_cases! ha' : ∀ n, ¬ p ^ n < a
      · rw [withBotExtend_preimage_Iio_not_lt p a ha']
        exact isOpen_empty
      · obtain ⟨n, hpa, hpan⟩ : ∃ n, p ^ (n + 1) < a ∧ ¬ p ^ n < a := by
          let n := Nat.find ha'
          have hn0 : n ≠ 0 := by
            contrapose! ha
            have hn := Nat.find_spec ha'
            unfold n at ha
            rw [ha] at hn
            intro n
            exact lt_of_le_of_lt (pow_right_anti₀ hp0 hp1 zero_le) hn
          use n - 1
          constructor
          · rw [show n - 1 + 1 = n by lia]
            exact Nat.find_spec ha'
          · exact Nat.find_min ha' (by lia)
        rw [withBotExtend_preimage_Iio_between p a n hpa hpan]
        exact isOpen_Iio' _


theorem orderTopologyPowSubtype [CompleteLattice M] [IsOrderedMonoid M] [OrderTopology M]
    (p : M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    OrderTopology ({p ^ n | n : ℕ} ∪ {⨅ n, p ^ n} : Set M)
    := by
    sorry
    -- where
  -- topology_eq_generate_intervals := by
  --   rw [TopologicalSpace.ext_iff_nhds]
  --   intro ⟨q, hq⟩
  --   rw [TopologicalSpace.nhds_generateFrom, nhds_subtype, nhds_eq_order]
  --   ext s
  --   simp only [Set.mem_Iio, Set.mem_Ioi, Filter.comap_inf, Filter.comap_iInf,
  --     Filter.comap_principal, Filter.mem_inf_iff, Filter.mem_biInf_principal, Subtype.exists,
  --     Set.union_singleton, Set.mem_insert_iff, Set.mem_setOf_eq]
  --   constructor
  --   · sorry
  --   · intro ⟨I, hIf, hIs, hI⟩
  --     use s ∪ ⋂ i ∈ { i : I | Classical.choose (hIs i.1 i.2).2 < q}, i
  --     constructor
  --     · use (fun i : I ↦ Classical.choose (hIs i.1 i.2).2) ''
  --         { i : I | Classical.choose (hIs i.1 i.2).2 < q}
  --       constructorm* _ ∧ _
  --       · sorry
  --       · simp
  --         grind
  --       · simp
  --         sorry
  --     · use s ∪ ⋂ i ∈ { i : I | Classical.choose (hIs i.1 i.2).2 > q}, i
  --       constructor
  --       · sorry
  --       · rw [← Set.union_inter_distrib_left, eq_comm, Set.union_eq_left]
  --         refine subset_trans ?_ hI
  --         rw [← Set.biInter_union]
  --         simp
  --         intro i hi j
  --         simp

  --         sorry
    -- ext s
    -- unfold IsOpen TopologicalSpace.IsOpen instTopologicalSpaceSubtype TopologicalSpace.induced
    --   Preorder.topology TopologicalSpace.generateFrom
    -- simp
    -- constructor
    -- · intro h
    --   obtain ⟨t, ht, hst⟩ := h
    --   subst hst
    --   rw [isOpen_iff_generate_intervals] at ht
    --   sorry
    -- · intro h

    --   sorry


inductive CE where
  | bot
  | off1
  | off2
  | main (n : ℕ)

abbrev CEMul : CE → CE → CE
  | a, .main 0 => a
  | .main 0, a => a
  | .main a, .main b => .main (a + b)
  | _, _ => .bot

instance : Mul CE := ⟨CEMul⟩

@[simp, grind =]
lemma CE.mul_def (a b : CE) : a * b = CEMul a b := rfl

instance : CommMonoidWithZero CE where
  one := .main 0
  zero := .bot
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c
    all_goals try rfl
    all_goals rename_i n; cases n
    all_goals try rfl
    all_goals rename_i n m; cases n
    all_goals try rfl
    rename_i n k; cases n
    · rfl
    · simp [CEMul]
      ring
  mul_comm a b := by
    cases a <;> cases b
    all_goals try rfl
    all_goals rename_i n; cases n
    all_goals try rfl
    · rename_i n
      cases n <;> rfl
    · rename_i n m
      cases n
      · rfl
      · rename_i n
        simp [CEMul]
        ring
  one_mul a := by
    cases a <;> try rfl
    rename_i a
    cases a <;> rfl
  mul_one a := by
    cases a <;> try rfl
  zero_mul a := by
    cases a <;> try rfl
    rename_i a
    cases a <;> rfl
  mul_zero a := by
    cases a <;> try rfl
    rename_i a
    cases a <;> rfl

abbrev Le : CE → CE → Prop
  | .bot, _ => True
  | .off1, .off1 => True
  | .off1, .main 0 => True
  | .off1, _ => False
  | .off2, .off2 => True
  | .off2, .off1 => True
  | .off2, .main 0 => True
  | .off2, _ => False
  | .main n, .main m => n ≥ m
  | .main _, _ => False

open Classical in
noncomputable
instance : PartialOrder CE where
  le := Le
  le_refl a := by grind
  le_trans a b c hab hbc := by grind
  le_antisymm a b hab hba := by grind
  -- sup | .bot, a => a
  --     | .off2, .bot => .off2
  --     | .off2, .off2 => .off2
  --     | .off2, .off1 => .off1
  --     | .off2, .main n => .main 0
  --     | .off1, .bot => .off1
  --     | .off1, .off1 => .off1
  --     | .off1, .off2 => .off1
  --     | .off1, .main n => .main 0
  --     | .main n, .off1 => .main 0
  --     | .main n, .off2 => .main 0
  --     | .main n, .bot => .main n
  --     | .main n, .main m => .main (n ⊓ m)
  -- le_sup_left a b := by grind
  -- le_sup_right a b := by grind
  -- sup_le a b := by grind
  -- inf | .bot, a => .bot
  --     | .off2, .bot => .bot
  --     | .off2, .off2 => .off2
  --     | .off2, .off1 => .off2
  --     | .off2, .main 0 => .off2
  --     | .off2, .main n => .bot
  --     | .off1, .bot => .bot
  --     | .off1, .off1 => .off1
  --     | .off1, .off2 => .off2
  --     | .off1, .main 0 => .off1
  --     | .off1, .main n => .bot
  --     | .main 0, .off1 => .off1
  --     | .main 0, .off2 => .off2
  --     | .main n, .off1 => .bot
  --     | .main n, .off2 => .bot
  --     | .main n, .bot => .bot
  --     | .main n, .main m => .main (n ⊔ m)
  -- inf_le_left a b := by grind
  -- inf_le_right a b := by grind
  -- le_inf a b := by grind

@[simp, grind =]
lemma CE.le_def (a b : CE) : (a ≤ b) = (Le a b) := rfl

instance : BoundedOrder CE where
  top := .main 0
  le_top a := by grind
  bot := .bot
  bot_le := by grind

open Classical in
noncomputable
instance : SupSet CE where
  sSup s := if s = ∅ then .bot else
            if s = {.bot} then .bot else
            if s = {.off1} then .off1 else
            if s = {.off2} then .off2 else
            if s = {.bot, .off1} then .off1 else
            if s = {.bot, .off2} then .off2 else
            if s = {.off1, .off2} then .off1 else
            if s = {.bot, .off2, .off1} then .off1 else
            if .off1 ∈ s then .main 0 else
            if .off2 ∈ s then .main 0 else .main (sInf {n : ℕ | .main n ∈ s})

lemma not_subset_bot_off_off (s : Set CE) (h : s ≠ ∅)
    (h1 : s ≠ {CE.bot}) (h2 : s ≠ {CE.off1}) (h3 : s ≠ {CE.off2})
    (h12 : s ≠ {CE.bot, CE.off1}) (h13 : s ≠ {CE.bot, CE.off2})
    (h23 : s ≠ {CE.off1, CE.off2}) (h123 : s ≠ {CE.bot, CE.off2, CE.off1}) :
    ¬ s ⊆ {CE.bot, CE.off2, CE.off1} := by
  simp [Set.subset_insert_iff]
  constructor
  · grind
  · intro hb
    constructor
    · grind
    · grind

open Classical in
noncomputable
instance : CompleteLattice CE := by
  refine completeLatticeOfSup _ ?_
  intro s
  unfold IsLUB IsLeast upperBounds lowerBounds sSup instSupSetCE
  simp only
  split_ifs
  all_goals rename_i hs; simp [hs, Le]
  · grind
  · constructor
    · grind
    · intro a h
      suffices .off1 ≤ a ∧ ∃ n, .main n ≤ a by grind
      constructor
      · exact h hs
      · have hs' : ¬ s ⊆ {CE.bot, CE.off2, CE.off1} := by
          rename_i h' h1 h2 h3 h12 h13 h23 h123
          exact not_subset_bot_off_off s h' h1 h2 h3 h12 h13 h23 h123
        obtain ⟨n, hn⟩ : ∃ n, .main n ∈ s := by
          contrapose! hs'
          intro b hb
          cases b with
          | bot => simp
          | off1 => simp
          | off2 => simp
          | main n =>
            specialize hs' n
            contradiction
        use n
        exact h hn
  · constructor
    · grind
    · intro a h
      suffices .off2 ≤ a ∧ ∃ n, .main n ≤ a by grind
      constructor
      · exact h hs
      · have hs' : ¬ s ⊆ {CE.bot, CE.off2, CE.off1} := by
          rename_i h' h1 h2 h3 h12 h13 h23 h123 hs'
          exact not_subset_bot_off_off s h' h1 h2 h3 h12 h13 h23 h123
        obtain ⟨n, hn⟩ : ∃ n, .main n ∈ s := by
          contrapose! hs'
          intro b hb
          cases b with
          | bot => simp
          | off1 => simp
          | off2 => simp
          | main n =>
            specialize hs' n
            contradiction
        use n
        exact h hn
  · constructor
    · intro a ha
      by_cases! hab : a = .bot
      · subst hab
        simp
      · obtain ⟨n, hn⟩ : ∃ n, a = .main n := by
          contrapose! hab
          cases a with
          | bot => rfl
          | off1 => contradiction
          | off2 => contradiction
          | main n =>
            specialize hab n
            contradiction
        subst hn
        simp
        refine Nat.sInf_le ?_
        simp [ha]
    · intro a h
      obtain ⟨n, hn⟩ : ∃ n, .main n ∈ s := by
        obtain ⟨b, hb⟩ : ∃ b, b ∈ s := by grind
        cases b with
        | bot =>
          clear h
          rename_i _ hs' _ _ _ _ _ _ hos
          contrapose! hs'
          ext b
          cases b with
          | bot => simp [hb]
          | off1 => simp [hos]
          | off2 => simp [hs]
          | main n => simp [hs' n]
        | off1 => contradiction
        | off2 => contradiction
        | main n => use n
      cases a with
      | bot =>
        specialize h hn
        simp at h
      | off1 =>
        specialize h hn
        simp at h
      | off2 =>
        specialize h hn
        simp at h
      | main m =>
        simp
        refine le_csInf (α := ℕ) ?_ ?_
        · use n
          simp [hn]
        · intro b hb
          simp at hb
          exact h hb

noncomputable
instance : TopologicalSpace CE := Preorder.topology _

instance : OrderTopology CE := ⟨rfl⟩

instance : IsOrderedMonoid CE where
  mul_le_mul_left a b hab c := by
    cases a <;> cases b <;> cases c
    all_goals grind

lemma exists_pow_tendsto {M : Type*} [TopologicalSpace M] [CompleteLattice M]
    [OrderTopology M] [CommMonoidWithZero M] [IsOrderedMonoid M]
    {p : M} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ q : M, Filter.Tendsto (p ^ ·) Filter.atTop (nhds q) := by
  sorry
  -- use ⨅ n, p ^ n
  -- let P := {p ^ n | n : ℕ} ∪ {⨅ n, p ^ n}
  -- let hP := instCCLOPowSubtype p hp0 hp1
  -- have hPO := orderTopologyPowSubtype p hp0 hp1
  -- have hpn : ∀ n, p ^ n ∈ P := by simp [P]
  -- have hp' : ⨅ n, p ^ n ∈ P := by simp [P]
  -- suffices Filter.Tendsto (fun n ↦ (⟨p ^ n, hpn n⟩ : P)) Filter.atTop (nhds (⨅ n, ⟨p ^ n, hpn n⟩)) by
  --   have hp'' : ⨅ n, (⟨p ^ n, hpn n⟩ : P) = ⟨⨅ n, p ^ n, hp'⟩ := by
  --     unfold iInf
  --     conv_lhs => unfold sInf ConditionallyCompleteLattice.toConditionallyCompletePartialOrder
  --     unfold ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderInf
  --     unfold ConditionallyCompletePartialOrderInf.toInfSet hP instCCLOPowSubtype
  --     unfold OrderIso.conditionallyCompleteLinearOrder ConditionallyCompleteLattice.toInfSet
  --     dsimp
  --     rw [(elogEquiv p hp0 hp1).symm_apply_eq, ← Subtype.coe_inj]
  --     simp [elogEquiv, apply_dite]
  --     split_ifs
  --     · conv_rhs => simp [elog, iInf]
  --       rw [sInf_eq_bot]
  --       simp [elog]
  --       intro a ha
  --       cases a
  --       · simp at ha
  --       · rename_i a
  --         by_cases! hap : ∀ b : ℕ, b > a → p ^ b = p ^ a
  --         · suffices p ^ a = ⨅ n, p ^ n by
  --             use a
  --             simpa only [this, ↓reduceDIte]
  --           refine le_antisymm ?_ ?_
  --           · refine le_iInf ?_
  --             intro i
  --             by_cases! hi : i ≤ a
  --             · exact pow_right_anti₀ hp0 hp1 hi
  --             · rw [hap i hi]
  --           · exact iInf_le _ a
  --         obtain ⟨b, hb, hbp⟩ := hap
  --         use b
  --         split_ifs with hbi
  --         · exact ha
  --         · have := Classical.choose_spec (pow_choose p hp0 hp1 ⟨p ^ b, hpn b⟩ hbi)
  --           rw! [Subtype.coe_mk] at this
  --           contrapose! this
  --           conv_rhs at this => rw [← toDual_natCast]
  --           rw [OrderDual.toDual_le_toDual, Nat.cast_le] at this
  --           have hb' := pow_right_anti₀ hp0 hp1 hb.le
  --           apply pow_right_anti₀ hp0 hp1 at this
  --           order
  --     · simp [elog, iInf]
  --   simpa [hp'', tendsto_subtype_rng] using this
  -- have hpa : Antitone (fun n ↦ (⟨p ^ n, hpn n⟩ : P)) := pow_right_anti₀ hp0 hp1
  -- refine @tendsto_atTop_ciInf P ℕ _ _
  --   hP.toConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderInf
  --   hP.toLinearOrder.infConvergenceClass _ hpa ?_
  -- rw [bddBelow_def]
  -- use ⟨⨅ n, p ^ n, hp'⟩
  -- simp
  -- exact iInf_le _

-- upstream
lemma isOpen_Ioo' {α : Type*} [TopologicalSpace α] [Preorder α] [OrderTopology α] (a b : α) :
    IsOpen (Set.Ioo a b) := by
  rw [← Set.Iio_inter_Ioi]
  exact IsOpen.inter (isOpen_Iio' b) (isOpen_Ioi' a)

lemma main_succ_eq_Ioo (n : ℕ) :
    {CE.main (n + 1)} = Set.Ioo (CE.main (n + 2)) (CE.main n) := by
  ext x
  cases x <;> simp [lt_iff_le_and_ne]
  lia

lemma main_zero_eq_Ioi_main_one : {CE.main 0} = Set.Ioi (CE.main 1) := by
  ext x
  cases x <;> simp [lt_iff_le_and_ne]
  lia

lemma off1_eq_Ioo : {CE.off1} = Set.Ioo CE.off2 (CE.main 0) := by
  ext x
  cases x <;> simp [lt_iff_le_and_ne, Le]
  rename_i n
  cases n with
  | zero => simp
  | succ n => simp

lemma off2_eq_Ioo : {CE.off2} = Set.Ioo CE.bot CE.off1 := by
  ext x
  cases x <;> simp [lt_iff_le_and_ne]

lemma bot_eq_Iio_off : {CE.bot} = Set.Iio CE.off2 := by
  ext x
  cases x <;> simp [lt_iff_le_and_ne]

lemma isOpen_bot : IsOpen {CE.bot} := by
  rw [bot_eq_Iio_off]
  exact isOpen_Iio' _

lemma isOpen_off1 : IsOpen {CE.off1} := by
  rw [off1_eq_Ioo]
  exact isOpen_Ioo' _ _

lemma isOpen_off2 : IsOpen {CE.off2} := by
  rw [off2_eq_Ioo]
  exact isOpen_Ioo' _ _

lemma isOpen_main (n : ℕ) : IsOpen {CE.main n} := by
  cases n with
  | zero =>
    rw [main_zero_eq_Ioi_main_one]
    exact isOpen_Ioi' _
  | succ n =>
    rw [main_succ_eq_Ioo]
    exact isOpen_Ioo' _ _

@[simp]
lemma main_one_pow (n : ℕ) : (CE.main 1) ^ n = CE.main n := by
  induction n with
  | zero =>
    simp
    rfl
  | succ n ih =>
    rw [pow_succ, ih]
    cases n with
    | zero => rfl
    | succ n => rfl

example : False := by
  suffices ∀ q : CE, ¬ Filter.Tendsto ((CE.main 1) ^ ·) Filter.atTop (nhds q) by
    contrapose! this
    refine exists_pow_tendsto (p := CE.main 1) ?_ le_top
    have h0 : (0 : CE) = (⊥ : CE) := by
      unfold Bot.bot CompleteLattice.toCompletePartialOrder OrderBot.toBot
        CompletePartialOrder.toOrderBot instCompleteLatticeCE completeLatticeOfSup
        BoundedOrder.toOrderBot CompleteLattice.toBoundedOrder sSup instSupSetCE
      simp
      rfl
    rw [h0]
    exact bot_le
  intro q
  cases q with
  | bot =>
    have hs := isOpen_bot
    rw [isOpen_singleton_iff_nhds_eq_pure] at hs
    simp [hs, Filter.tendsto_pure]
    intro n
    use n
  | off1 =>
    have hs := isOpen_off1
    rw [isOpen_singleton_iff_nhds_eq_pure] at hs
    simp [hs, Filter.tendsto_pure]
    intro n
    use n
  | off2 =>
    have hs := isOpen_off2
    rw [isOpen_singleton_iff_nhds_eq_pure] at hs
    simp [hs, Filter.tendsto_pure]
    intro n
    use n
  | main n =>
    have hs := isOpen_main n
    rw [isOpen_singleton_iff_nhds_eq_pure] at hs
    simp [hs, Filter.tendsto_pure]
    intro m
    use (max n m) + 1
    grind

-- Proposition 2.15 (ii)
instance {M : Type*} [CompleteLinearOrder M] [TopologicalSpace M] [Tnorm M] [RightContinuousMul M]
    [ConditionalCancellative M] : MulArchimedeanDualWithZero M := by
  rw [arch_iff_lim_prop]
  intro p hp0 hp1
  have hap : Antitone (p ^ ·) := pow_right_anti₀ (le_of_lt hp0) (le_of_lt hp1)
  suffices ∃ q : M, Filter.Tendsto (p ^ ·) Filter.atTop (nhds q) by
    obtain ⟨q, hq⟩ := this
    suffices q = 0 by
      rw [← this]
      exact hq
    suffices IsIdempotentElem q by
      rw [IsIdempotentElem] at this
      nth_rw 3 [← mul_one q] at this
      suffices hq1 : q < 1 by
        apply ne_of_lt at hq1
        contrapose! hq1
        rw [← mul_one q] at hq1
        exact ConditionalCancellative.cancel_of_mul_ne_zero hq1 this
      refine lt_of_le_of_lt ?_ hp1
      rw [← pow_one p]
      exact Antitone.le_of_tendsto hap hq 1
    rw [idempt_iff_exists_pow_seq_tendsto]
    use p
  use (⨅ n, p ^ n)
  refine tendsto_atTop_ciInf hap ?_
  rw [bddBelow_def]
  use 0
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  intro n
  exact nonneg (p ^ n)


-- Proposition 2.15 (i)
instance {M : Type*} [CompleteLinearOrder M] [TopologicalSpace M] [Tnorm M] [RightContinuousMul M]
    [NoNontrivialIdempotents M] : MulArchimedeanDualWithZero M := by
  rw [arch_iff_lim_prop]
  intro p hp0 hp1
  obtain ⟨q, hq⟩ := exists_pow_tendsto (le_of_lt hp0) (le_of_lt hp1)
  suffices q = 0 by
    rw [← this]
    exact hq
  suffices IsIdempotentElem q by
    have hntq := NoNontrivialIdempotents.no_idem q this
    suffices q < 1 by grind
    refine lt_of_le_of_lt ?_ hp1
    rw [← pow_one p]
    exact Antitone.le_of_tendsto (pow_right_anti₀ (le_of_lt hp0) (le_of_lt hp1)) hq 1
  rw [idempt_iff_exists_pow_seq_tendsto q]
  use p

-- Proposition 2.15 (iv)
-- variable {M : Type*} [TopologicalSpace M] [CommMonoidWithZero M]
--   [ConditionallyCompleteLinearOrder M] [OrderTopology M] [OneTop M] [IsOrderedMonoid M]
--   [Strict M]
-- #synth MulArchimedeanDualWithZero M


instance {M : Type*} [PartialOrder M] [CommMonoidWithZero M] [TopologicalSpace M]
  [Nilpotent M] : MulArchimedeanDualWithZero M := arch_of_all_nilpt_els Nilpotent.nilpt

-- variable {M : Type*}  [PartialOrder M] [CommMonoidWithZero M] [IsOrderedMonoid M]
--     [TopologicalSpace M] [Nilpotent M] [OneTop M]
-- #synth NoNontrivialIdempotents M

variable (M : Type*) [LinearOrder M] [CommMonoidWithZero M] [TopologicalSpace M]
    [ContinuousMul M] [MulArchimedeanDualWithZero M] [IsOrderedMonoid M] [OneTop M]

theorem nilpt_of_noZeroDivisors (h : ¬ NoZeroDivisors M) : Nilpotent M := by
  rw [← isReduced_iff_noZeroDivisors, isReduced_iff] at h
  push Not at h
  obtain ⟨a, ha, ha0⟩ := h
  rw [← pos_iff_ne_zero'] at ha0
  refine Nilpotent.mk ?_
  intro p hp
  have hp : p < 1 := lt_of_le_of_ne (le_one p) hp
  obtain ⟨m, ha⟩ := ha
  obtain ⟨n, hap⟩ := MulArchimedeanDualWithZero.arch ha0 hp
  use n * m
  rw [← le_zero_iff_zero]
  grind [pow_mul, pow_le_pow_left']

variable [OrderTopology M] [PreconnectedSpace M] [Nontrivial M]

theorem nilpt_tfae : [Nilpotent M, ¬ IsReduced M, ¬ NoZeroDivisors M, ¬ Strict M].TFAE := by
  tfae_have 2 → 3 := by simp [isReduced_iff_noZeroDivisors]
  tfae_have 3 → 2 := by simp [isReduced_iff_noZeroDivisors]
  tfae_have 3 → 1 := by
    exact nilpt_of_noZeroDivisors M
  tfae_have 2 → 4 := by
    contrapose!
    exact fun a ↦ isReduced_of_noZeroDivisors
  tfae_have 1 → 2 := by
    intro _
    have : DenselyOrdered M := denselyOrdered_of_preconnectedSpace
    exact nilpt_el_of_nilpt M
  tfae_have 4 → 3 := by
    intro h
    simp [strict_iff, mulPosStrictMono_iff] at h
    specialize h (by assumption)
    obtain ⟨u, hu0, ⟨v, w, hvw, h⟩⟩ := h
    have hz := intermediate_value_univ v 1 (continuous_const_mul w)
    have hvz : v ∈ Set.Icc (w * v) (w * 1) := by
      simp only [mul_one, Set.mem_Icc]
      constructor
      · exact mul_le_right _ _
      · exact le_of_lt hvw
    apply hz at hvz
    rw [Set.mem_range] at hvz
    obtain ⟨z, hz⟩ := hvz
    have huwz : ∀ (n : ℕ), n ≥ 0 → u * w * (z ^ n) = u * w := by
      simp only [ge_iff_le, zero_le, forall_const]
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have huvw : u * w = u * v := by
          rw [mul_comm u w, mul_comm u v]
          exact le_antisymm h <| mul_le_mul_left (le_of_lt hvw) u
        rw [pow_succ, ← mul_assoc, ih, mul_assoc, hz, huvw]
    rw [noZeroDivisors_iff]
    push Not
    use u, w
    constructor; swap; constructor
    · exact ne_of_gt hu0
    · exact ne_of_gt <| lt_of_le_of_lt (nonneg v) hvw
    suffices Filter.Tendsto (fun n : ℕ ↦ u * w * (z ^ n)) Filter.atTop (nhds (u * w)) ∧
        Filter.Tendsto (fun n : ℕ ↦ u * w * (z ^ n)) Filter.atTop (nhds 0) by
      exact tendsto_nhds_unique this.1 this.2
    constructor
    · exact tendsto_atTop_of_eventually_const huwz
    · have huwt : Filter.Tendsto (fun n : ℕ ↦ u * w) Filter.atTop (nhds (u * w)) :=
        tendsto_const_nhds
      have hzt : Filter.Tendsto (z ^ ·) Filter.atTop (nhds 0) := by
        by_cases! hz0 : z ≤ 0
        · rw [le_zero_iff_zero] at hz0
          rw [hz0]
          have h0n : ∀ n ≥ 1, (0 : M) ^ n = 0 := by
            intro n hn
            exact zero_pow (by positivity)
          exact tendsto_atTop_of_eventually_const h0n
        have hz1 : z < 1 := by
          refine lt_of_le_of_ne (le_one z) ?_
          contrapose! hz
          rw [hz, mul_one]
          exact ne_of_gt hvw
        exact arch_iff_lim_prop.mp (by assumption) hz0 hz1
      rw [show 0 = u * w * 0 by exact Eq.symm (mul_zero _)]
      refine right_cont _ _ _ _ antitone_const ?_ huwt hzt
      exact pow_right_anti₀ (nonneg z) (le_one z)
  tfae_finish

theorem nilpt_iff : Nilpotent M ↔ ¬ Strict M := by
  refine (nilpt_tfae M) (Nilpotent M) ?_ (¬ Strict M) ?_ <;> simp


theorem nilpt_or_strict_of_cont_arch : Nilpotent M ∨ Strict M := by
  grind [nilpt_iff]



variable {M : Type*} [LinearOrder M] [CommMonoidWithZero M] [TopologicalSpace M]
    [ContinuousMul M] [MulArchimedeanDualWithZero M] [IsOrderedMonoid M] [OneTop M]
    [OrderTopology M] [PreconnectedSpace M]

lemma mul_lt_right (p q : M) (hp1 : p ≠ 1) (hq0 : q ≠ 0) : p * q < q := by
  by_cases! hnt : ¬Nontrivial M
  · rw [not_nontrivial_iff_subsingleton] at hnt
    grind [Subsingleton.eq_one p]
  cases nilpt_or_strict_of_cont_arch M
  · refine lt_of_le_of_ne (mul_le_right p q) ?_
    by_contra!
    have hp : ∀ n, (p ^ n) * q = q := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_add, pow_one, mul_assoc, this, ih]
    have hp' := Nilpotent.nilpt p hp1
    obtain ⟨n, hn⟩ := hp'
    specialize hp n
    rw [hn, zero_mul] at hp
    symm at hp
    contradiction
  · exact mul_lt_of_lt_one_left (lt_of_le_of_ne' (nonneg q) hq0) <| (lt_of_le_of_ne (le_one p) hp1)

lemma mul_lt_left (p q : M) (hp0 : p ≠ 0) (hq1 : q ≠ 1) : p * q < p := by
  rw [mul_comm]
  exact mul_lt_right q p hq1 hp0

theorem npow_right_strictAnti (p : M) (n m : ℕ) (hp1 : p ≠ 1) (hpn : p ^ n ≠ 0)
    (h : n < m) : p ^ m < p ^ n := by
  obtain ⟨k, hk0, hk⟩ := exists_pos_add_of_lt h
  rw [← hk, pow_add]
  refine mul_lt_left _ _ hpn ?_
  have hp1 := lt_of_le_of_ne (le_one p) hp1
  refine ne_of_lt ?_
  refine lt_of_le_of_lt ?_ hp1
  nth_rw 2 [← npow_one p]
  exact pow_right_anti₀ (nonneg p) (le_one p) hk0

theorem npow_right_inj (p : M) (n m : ℕ) (hp1 : p ≠ 1) (hpn : p ^ n ≠ 0)
    (h : p ^ n = p ^ m) : n = m := by
  contrapose! h
  wlog hnm : n < m generalizing n m
  · symm at h
    contrapose! h
    rw [h] at hpn
    contrapose! h
    push Not at hnm
    symm
    exact this m n hpn h (lt_of_le_of_ne hnm h)
  · symm
    refine ne_of_lt ?_
    exact npow_right_strictAnti p n m hp1 hpn hnm
