import Mathlib
import Tnorms.PrincipleOfCharity.Defs
import Tnorms.Examples
import Tnorms.Structure
import Tnorms.Util.Mathlib

variable {X : Type*} [UniformSpace X]


-- Theorem 2
theorem pocat_iff_uni_cont (f : X → Tnorm.LukTnorm) :
  UniformContinuous f ↔ PrincipleOfCharityAlmostTrue f := by
  constructor
  · intro h p hp
    rw [uniformContinuous_def] at h
    specialize h {(q, r) | p * q ≤ r} ?_
    · rw [Metric.mem_uniformity_dist]
      simp only [gt_iff_lt, HMul.hMul, Mul.mul, Tnorm.luk, Set.mem_setOf_eq, Subtype.forall,
        Subtype.mk_le_mk, sup_le_iff, tsub_le_iff_right]
      use (1 - p)
      simp only [sub_pos, unitInterval.coe_lt_one, hp, true_and]
      intro q hq r hr hqr
      constructor
      · exact hr.1
      simp only [dist] at hqr
      grind
    use {x | (f x.1, f x.2) ∈ {(q, r) | p * q ≤ r}}
    simp only [h, le_sInf_iff, Set.mem_range, Prod.exists, Function.uncurry_apply_pair,
      forall_exists_index, true_and, PC_Imp]
    intro q x y hq
    subst hq
    simp only [Set.mem_setOf_eq, mul_one, mul_zero, zero_LImp]
    split_ifs
    · rename_i hxy
      rw [le_LImp_iff_mul_le]
      exact hxy
    · exact le_of_lt hp
  · intro h U hU
    rw [Metric.mem_uniformity_dist] at hU
    obtain ⟨δ, hd, hU⟩ := hU

    unfold PrincipleOfCharityAlmostTrue PrincipleOfCharity at h
    simp only [Filter.mem_map]
    specialize h ⟨0 ⊔ (1 - δ / 2), by grind [= Tnorm.LukTnorm.eq_def]⟩ ?_
    · rw [Subtype.mk_lt_mk, show (1 : Tnorm.LukTnorm) = (1 : ℝ) by
        simp only [Set.Icc.coe_eq_one]]
      grind
    obtain ⟨V, hV, h⟩ := h
    obtain ⟨W, hW, hWs, hWV⟩ := comp_symm_mem_uniformity_sets hV
    simp only [le_sInf_iff, Set.mem_range, Prod.exists, Function.uncurry_apply_pair, PC_Imp,
      mul_one, mul_zero, zero_LImp, forall_exists_index, Subtype.forall,
      Subtype.mk_le_mk] at h
    refine Filter.mem_of_superset hW ?_
    intro (x, y) hxy
    simp only [Set.mem_preimage]
    refine hU ?_
    have h' := h
    apply comp_self_subset hWV at hW
    specialize h (f x ⇒ f y).1 (f x ⇒ f y).2 x y
    specialize h' (f y ⇒ f x).1 (f y ⇒ f x).2 y x
    simp only [hW hxy, ↓reduceIte, Tnorm.luk_LImp_eq_min, forall_const, hW (SetRel.symm W hxy)] at h h'
    simp only [dist]
    grind


theorem luk_isCharitableOn (X : Type*) [UniformSpace X] : IsCharitableOn X Tnorm.LukTnorm := by
  intro f h
  exact (pocat_iff_uni_cont f).mp h

theorem charitableOn_of_iso_luk {M : Type*} [CommMonoidWithZero M]
    [CompleteLinearOrder M] [UniformSpace M] [FuzzyLogic M]
    (e : M ≃*o Tnorm.LukTnorm) : IsCharitableOn X M := by
  rw [charitableOn_iff_charitableOn e]
  exact luk_isCharitableOn X


-- Corollary 9
-- This requires a major structure theorem about T-norms
theorem charitableOn_of_nilpotent {M : Type*} [UniformSpace M] [CommMonoidWithZero M]
    [CompleteLinearOrder M] [DenselyOrdered M] [FuzzyLogic M] [Nilpotent M] :
    IsCharitableOn X M := by
  by_cases! hm : Subsingleton M
  · exact charitableOn_of_subsingleton
  obtain ⟨e⟩ := iso_luk_of_nilpt M
  exact charitableOn_of_iso_luk e
