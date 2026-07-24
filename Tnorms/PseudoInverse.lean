/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.Util.ContinuousSup
import Tnorms.Util.IsTopOne
import Tnorms.Util.Mathlib

/-!
TODOs:
  * General proof cleanup
  * File docstring
  * Weaken typeclass assumptions?
-/

variable {α β : Type*} [CompleteLinearOrder α] [CompleteLinearOrder β]

def pseudoInvAnti (f : α → β) : β → α := fun b ↦ sSup {a : α | f a > b}
def pseudoInvMono (f : α → β) : β → α := fun b ↦ sSup {a : α | f a < b}

postfix:max "⁻¹ᵐ" => pseudoInvMono
postfix:max "⁻¹ᵃ" => pseudoInvAnti

lemma pseudoInvAnti_anti (f : α → β) : Antitone f⁻¹ᵃ := by
  intro b b' hbb'
  rw [pseudoInvAnti, pseudoInvAnti]
  exact sSup_le_sSup (by grind)

lemma pseudoInvAnti_strictAnti [TopologicalSpace α] [PreconnectedSpace α]
    [DenselyOrdered β] [TopologicalSpace β] [OrderTopology β]
    {f : α → β} (hft : f ⊤ = ⊥) (hfb : f ⊥ = ⊤) (h : Continuous f)
    (h' : Antitone f) : StrictAnti f⁻¹ᵃ := by
  intro b b' hbb'
  simp only [pseudoInvAnti, gt_iff_lt, lt_sSup_iff, Set.mem_setOf_eq]
  obtain ⟨c, hcb, hcb'⟩ := exists_between hbb'
  have hfd := intermediate_value_univ ⊤ ⊥ h
  have hc : c ∈ Set.range f := by grind
  have hb' : b' ∈ Set.range f := by grind
  rw [Set.mem_range] at hc hb'
  obtain ⟨a, ha⟩ := hc
  obtain ⟨a', ha'⟩ := hb'
  use a
  simp only [ha, hcb, true_and]
  have haa' : a' < a := by
    refine lt_of_le_of_ne ?_ ?_
    · contrapose! hcb'
      rw [← ha, ← ha']
      exact h' (le_of_lt hcb')
    · contrapose! hcb'
      subst hcb'
      rw [← ha', ha]
  refine lt_of_le_of_lt ?_ haa'
  refine sSup_le ?_
  simp only [Set.mem_setOf_eq]
  intro x hx
  contrapose! hx
  rw [← ha']
  exact h' (le_of_lt hx)


lemma lt_of_lt_pseudoInvAnti {f : α → β} (hf : Antitone f) {a : α} {b : β} (h : a < f⁻¹ᵃ b) :
    b < f a := by
  rw [pseudoInvAnti, lt_sSup_iff] at h
  obtain ⟨x, hx, hax⟩ := h
  specialize hf (le_of_lt hax)
  grind

lemma le_of_lt_pseudoInvAnti {f : α → β} {a : α} {b : β} (h : f⁻¹ᵃ b < a) :
    f a ≤ b := by
  simp only [pseudoInvAnti, gt_iff_lt] at h
  apply notMem_of_sSup_lt at h
  grind

lemma pseudoInvAnti_lowerSemicontinuous [TopologicalSpace α] [TopologicalSpace β] [OrderTopology α]
    [OrderTopology β] [DenselyOrdered α] {f : α → β} (hf : Antitone f) :
    LowerSemicontinuous f⁻¹ᵃ := by
  intro b a hab
  simp only [gt_iff_lt, eventually_nhds_iff]
  obtain ⟨x, hax, hxb⟩ := exists_between hab
  use Set.Iio <| f x
  simp only [Set.mem_Iio, isOpen_Iio, true_and]
  constructor
  · grind [pseudoInvAnti, lt_sSup_iff]
  · exact lt_of_lt_pseudoInvAnti hf hxb

lemma pseudoInvAnti_comp_self_eq [DenselyOrdered α] {f : α → β} (hf : Antitone f)
    (h : StrictAntiOn f (f⁻¹' ({b : β | b ≠ ⊥}))) (a : α) (ha : f a ≠ ⊥) : f⁻¹ᵃ (f a) = a := by
  refine sSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_
  · intro a'
    simp only [gt_iff_lt, Set.mem_setOf_eq]
    contrapose!
    intro ha
    specialize hf (le_of_lt ha)
    exact hf
  · simp only [gt_iff_lt, Set.mem_setOf_eq]
    intro w hw
    obtain ⟨x, hwx, hxa⟩ := exists_between hw
    use x
    constructor
    · refine h ?_ ?_ hxa
      · simp only [ne_eq, Set.preimage_setOf_eq, Set.mem_setOf_eq]
        specialize hf (le_of_lt hxa)
        grind
      · simp only [ne_eq, Set.preimage_setOf_eq, Set.mem_setOf_eq, ha, not_false_eq_true]
    · exact hwx

lemma pseudoInvAnti_upperSemicontinuous [TopologicalSpace α] [TopologicalSpace β] [OrderTopology α]
    [OrderTopology β] [DenselyOrdered α] {f : α → β} (hf : Antitone f)
    (h : StrictAntiOn f (f⁻¹' ({b : β | b ≠ ⊥}))) : UpperSemicontinuous f⁻¹ᵃ := by
  intro b a hab
  simp only [eventually_nhds_iff]
  by_cases! hb : b = ⊥
  · subst hb
    use Set.univ
    simp only [Set.mem_univ, forall_const, isOpen_univ, and_self, and_true]
    intro b
    refine lt_of_le_of_lt ?_ hab
    exact pseudoInvAnti_anti _ bot_le
  obtain ⟨x, hbx, hax⟩ := exists_between hab
  use Set.Ioi <| f x
  simp only [Set.mem_Ioi, isOpen_Ioi, true_and]
  constructor
  · intro y hy
    refine lt_of_le_of_ne ?_ ?_
    · refine sSup_le ?_
      simp only [gt_iff_lt, Set.mem_setOf_eq]
      intro a' hay'
      contrapose! hay'
      have haa' := hf (le_of_lt hay')
      specialize hf (le_of_lt hax)
      grind
    · contrapose! hy
      rw [← hy] at hax
      refine le_of_lt ?_
      exact lt_of_lt_pseudoInvAnti hf hax
  · refine lt_of_le_of_ne ?_ ?_
    · contrapose! hbx
      exact le_sSup (by grind)
    · contrapose! hbx
      subst hbx
      rw [pseudoInvAnti_comp_self_eq hf h x hb]


lemma pseudoInvAnti_continuous [TopologicalSpace α] [TopologicalSpace β] [OrderTopology α]
    [OrderTopology β] [DenselyOrdered α] {f : α → β} (hf : Antitone f)
    (h : StrictAntiOn f (f⁻¹' ({b : β | b ≠ ⊥}))) : Continuous f⁻¹ᵃ := by
  rw [continuous_iff_lower_upperSemicontinuous]
  constructor
  · exact pseudoInvAnti_lowerSemicontinuous hf
  · exact pseudoInvAnti_upperSemicontinuous hf h

lemma pseudoInvAnti_pseudoInvAnti [TopologicalSpace α] [OrderTopology α] [PreconnectedSpace α]
    [TopologicalSpace β] [OrderTopology β] [DenselyOrdered β]
    {f : α → β} (ha : Antitone f) (h : Continuous f) (hb : f ⊤ = ⊥) : (f⁻¹ᵃ)⁻¹ᵃ = f := by
  ext a
  simp only [pseudoInvAnti, gt_iff_lt]
  refine sSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_
  · simp only [Set.mem_setOf_eq]
    intro b has
    contrapose! has
    refine sSup_le ?_
    intro a' ha'
    simp only [Set.mem_setOf_eq] at ha'
    have haa' : f a < f a' := by grind
    contrapose! haa'
    exact ha (le_of_lt haa')
  · intro b hab
    simp only [lt_sSup_iff, Set.mem_setOf_eq]
    obtain ⟨b', hbb', hab'⟩ := exists_between hab
    obtain ⟨b'', hbb'', hab''⟩ := exists_between hab'
    have hf := intermediate_value_univ ⊤ a h
    have hb'' : b'' ∈ Set.range f := by grind
    rw [Set.mem_range] at hb''
    obtain ⟨a', ha'⟩ := hb''
    subst ha'
    use b'
    simp only [hbb', and_true]
    use a'
    simp only [hbb'', true_and]
    contrapose! hab''
    exact ha hab''

lemma pseudoInvAnti_top_eq_bot {f : α → β} : f⁻¹ᵃ ⊤ = ⊥ := by simp [pseudoInvAnti]

lemma self_comp_pseudoInvAnti [DenselyOrdered β] {f : α → β} (h : Antitone f) (hs : Function.Surjective f) :
    f ∘ f⁻¹ᵃ = id := by
  ext b
  simp only [Function.comp_apply, pseudoInvAnti, gt_iff_lt, id_eq]
  refine le_antisymm ?_ ?_
  · by_contra!
    obtain ⟨b', hbb', hfb'⟩ := exists_between this
    obtain ⟨a', hab'⟩ := hs b'
    subst hab'
    suffices a' > sSup {a | b < f a} by
      apply notMem_of_sSup_lt at this
      grind
    contrapose! hfb'
    exact h hfb'
  · obtain ⟨a, hab⟩ := hs b
    rw [← hab]
    apply h
    refine sSup_le ?_
    simp only [Set.mem_setOf_eq]
    intro a' ha'
    contrapose! ha'
    exact h (le_of_lt ha')

lemma self_pseudoInvAnti_apply [DenselyOrdered β] {f : α → β} (h : Antitone f) (hs : Function.Surjective f)
    (b : β) : f (f⁻¹ᵃ b) = b := by
  nth_rw 2 [show b = id b by rfl]
  rw [← self_comp_pseudoInvAnti h hs]
  rfl

lemma pseudoInvAnti_comp {γ : Type*} [CompleteLinearOrder γ] {f : α ≃o β} {g : β → γ} :
    (g ∘ f)⁻¹ᵃ = f.symm ∘ g⁻¹ᵃ := by
  ext c
  simp only [pseudoInvAnti, Function.comp_apply, gt_iff_lt, map_sSup]
  congr 1
  ext a
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · intro hac
    use f a
    simp [hac]
  · intro ⟨b, hbc, haf⟩
    rw [OrderIso.symm_apply_eq] at haf
    rw [← haf]
    exact hbc



theorem comp_pseudoInvAnti_surjective {γ : Type*} [CompleteLinearOrder γ]
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    [OrderTopology α] [OrderTopology β] [OrderTopology γ]
    [DenselyOrdered α] [DenselyOrdered β] [DenselyOrdered γ]
    {f : α → β} {g : α → γ}
    (hf : Antitone f) (hfc : Continuous f) (hfb : f ⊥ = ⊤) (hft : f ⊤ = ⊥)
    (hfg : f⁻¹ᵃ ⊥ =  g⁻¹ᵃ ⊥)
    (hg : Antitone g) (hag : StrictAntiOn g (g⁻¹' ({c : γ | c ≠ ⊥}))) :
    Function.Surjective (f ∘ g⁻¹ᵃ) := by
  suffices Set.Icc ((f ∘ g⁻¹ᵃ) ⊥) ((f ∘ g⁻¹ᵃ) ⊤) = Set.univ by
    rw [← Set.range_eq_univ, ← Set.univ_subset_iff, ← this]
    exact intermediate_value_univ ⊥ ⊤ <| Continuous.comp hfc (pseudoInvAnti_continuous hg hag)
  suffices Function.Surjective f by
    simp [← hfg, self_pseudoInvAnti_apply hf this, pseudoInvAnti_top_eq_bot, hfb]
  have hs : Set.Icc (f ⊤) (f ⊥) = Set.univ := by simp [hfb, hft]
  rw [← Set.range_eq_univ, ← Set.univ_subset_iff, ← hs]
  exact intermediate_value_univ ⊤ ⊥ hfc


theorem comp_pseudoInvAnti_injective_of_strict {γ : Type*} [CompleteLinearOrder γ]
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    [OrderTopology α] [OrderTopology β] [OrderTopology γ]
    [DenselyOrdered α] [DenselyOrdered γ]
    {f : α → β} {g : α → γ}
    (hf : StrictAnti f)
    (hg : Antitone g) (hgc : Continuous g) (hgb : g ⊥ = ⊤) (hgt : g ⊤ = ⊥) :
    Function.Injective (f ∘ g⁻¹ᵃ) := by
  refine StrictMono.injective ?_
  exact StrictAnti.comp hf (pseudoInvAnti_strictAnti hgt hgb hgc hg)


theorem comp_pseudoInvAnti_injective {γ : Type*} [CompleteLinearOrder γ]
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    [OrderTopology α] [OrderTopology β] [OrderTopology γ]
    [DenselyOrdered α] [DenselyOrdered β] [DenselyOrdered γ]
    {f : α → β} {g : α → γ}
    (hfa : Antitone f) (hf : StrictAntiOn f (f⁻¹' ({b : β | b ≠ ⊥})))
    (hfs : Function.Surjective f)
    (hfg : f⁻¹ᵃ ⊥ =  g⁻¹ᵃ ⊥)
    (hg : Antitone g) (hgc : Continuous g) (hgb : g ⊥ = ⊤) (hgt : g ⊤ = ⊥) :
    Function.Injective (f ∘ g⁻¹ᵃ) := by
  refine StrictMono.injective ?_
  intro c c' hcc
  simp only [Function.comp_apply]
  by_cases! hc' : c' = ⊥
  · grind [not_lt_bot]
  have hfgc' : g⁻¹ᵃ c' < f⁻¹ᵃ ⊥ := by
    rw [hfg]
    exact pseudoInvAnti_strictAnti hgt hgb hgc hg (by grind)
  by_cases! hc : c = ⊥
  · rw [hc, ← hfg, self_pseudoInvAnti_apply hfa hfs]
    exact lt_of_lt_pseudoInvAnti hfa hfgc'

  apply pseudoInvAnti_strictAnti hgt hgb hgc hg at hcc
  refine hf ?_ ?_ hcc
  · simp only [ne_eq, Set.preimage_setOf_eq, Set.mem_setOf_eq]
    apply lt_of_lt_pseudoInvAnti hfa at hfgc'
    grind
  · simp only [ne_eq, Set.preimage_setOf_eq, Set.mem_setOf_eq]
    suffices g⁻¹ᵃ c < f⁻¹ᵃ ⊥ by
      apply lt_of_lt_pseudoInvAnti hfa at this
      grind
    rw [hfg]
    exact pseudoInvAnti_strictAnti hgt hgb hgc hg (by grind)


lemma pseudoInvAnti_comp_le {f : α → β} (hf : Antitone f) (a : α) : f⁻¹ᵃ (f a) ≤ a := by
  refine sSup_le ?_
  simp
  intro a' ha
  contrapose! ha
  exact hf (le_of_lt ha)

lemma comp_pseudoInvAnti_mul [AddMonoid α] [CommMonoidWithZero β] [DenselyOrdered β]
    (f : AddChar α β) (hfs : Function.Surjective f)
    (hfa : Antitone f) (b b' : β) :
    f ((f⁻¹ᵃ b) + (f⁻¹ᵃ b')) = b * b' := by
  simp [AddChar.map_add_eq_mul, self_pseudoInvAnti_apply hfa hfs]

lemma pseudoInvAnti_mul_le_add [AddMonoid α] [CommMonoidWithZero β] [DenselyOrdered β]
    (f : AddChar α β) (hfs : Function.Surjective f) (hfa : Antitone f) (b b' : β) :
    f⁻¹ᵃ (b * b') ≤ (f⁻¹ᵃ b) + (f⁻¹ᵃ b') := by
  rw [← comp_pseudoInvAnti_mul f hfs hfa]
  exact pseudoInvAnti_comp_le hfa _

lemma pseudoInvAnti_add_le_mul [CommMonoidWithZero β]
    [IsOrderedMonoid β] [TopologicalSpace β] [OrderTopology β] [DenselyOrdered β]
    [OneTop β]
    (f : AddChar ENNReal β) (hfs : Function.Surjective f)
    (hfa : Antitone f) (haf : StrictAntiOn f (f⁻¹' ({b : β | b ≠ ⊥}))) (hft : f ⊤ = ⊥)
    (b b' : β) (hbb' : b * b' ≠ ⊥) :
    (f⁻¹ᵃ b) + (f⁻¹ᵃ b') ≤ f⁻¹ᵃ (b * b') := by
  by_cases! hbt : b = ⊤
  · subst hbt
    rw [pseudoInvAnti_top_eq_bot, ← one_eq_top, one_mul, bot_eq_zero, zero_add]
  by_cases! hbt' : b' = ⊤
  · subst hbt'
    rw [pseudoInvAnti_top_eq_bot, ← one_eq_top, mul_one, bot_eq_zero, add_zero]

  simp only [pseudoInvAnti, gt_iff_lt]
  rw [← is_sSupHom_of_continuous_mono' (continuous_add_const (sSup {a' | b' < f a'})) add_left_mono]
  · simp only [sSup_le_iff, Set.mem_image, Set.mem_setOf_eq, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    intro a hf
    rw [← is_sSupHom_of_continuous_mono' (continuous_const_add a) add_right_mono]
    · refine sSup_le_sSup ?_
      simp [AddChar.map_add_eq_mul]
      intro a' hf'
      refine lt_of_le_of_ne (mul_le_mul' (le_of_lt hf) (le_of_lt hf')) ?_
      contrapose! haf
      unfold StrictAntiOn
      push Not
      have hat' : a' < ⊤ := by
        contrapose! hf'
        rw [top_le_iff] at hf'
        simp [hf', hft]
      use (a + a')
      constructor
      · simp [AddChar.map_add_eq_mul, ← haf]
        exact hbb'

      · obtain ⟨c, hbc, hac⟩ := exists_between hf
        obtain ⟨a'', hab''⟩ := hfs c
        subst hab''
        use (a'' + a')
        constructor; rotate_left; constructor; rotate_right
        · simp [AddChar.map_add_eq_mul]
          suffices b * b' = f a'' * (f a') by
            rw [← this]
            exact hbb'
          refine le_antisymm (mul_le_mul' (le_of_lt hbc) (by grind)) ?_
          rw [haf]
          exact mul_le_mul_left (le_of_lt hac) _
        · rw [lt_top_iff_ne_top] at hat'
          rw [ENNReal.add_lt_add_iff_right hat']
          contrapose! hac
          exact hfa hac
        · rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ← haf]
          exact mul_le_mul' (le_of_lt hbc) (le_of_lt hf')
    · use ⊥
      simp only [bot_eq_zero', Set.mem_setOf_eq, AddChar.map_zero_eq_one]
      grind [one_eq_top]
  · use ⊥
    simp only [bot_eq_zero', Set.mem_setOf_eq, AddChar.map_zero_eq_one]
    grind [one_eq_top]

theorem pseudoInvAnti_add_eq_mul [CommMonoidWithZero β]
    [IsOrderedMonoid β] [TopologicalSpace β] [OrderTopology β] [DenselyOrdered β]
    [OneTop β]
    (f : AddChar ENNReal β) (hfs : Function.Surjective f)
    (hfa : Antitone f) (haf : StrictAntiOn f (f⁻¹' ({b : β | b ≠ ⊥}))) (hft : f ⊤ = ⊥)
    (b b' : β) (hbb' : b * b' ≠ ⊥) :
    (f⁻¹ᵃ b) + (f⁻¹ᵃ b') = f⁻¹ᵃ (b * b') :=
  le_antisymm (pseudoInvAnti_add_le_mul f hfs hfa haf hft b b' hbb')
  (pseudoInvAnti_mul_le_add f hfs hfa b b')
