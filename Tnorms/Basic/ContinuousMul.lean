/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.Basic.Defs

/-!
Here we prove that multiplication on a t-norm is continuous if and only if it is left adn right
  continuous. The `ConditionallyCompleteLinearOrder` assumption can't be weakened.  See the
  counterexample in the Counterexamples folder.

TODO:
  * We should be able to dualize things better after #41558 is merged
-/

section LeftRightContinuousMul

theorem sInf_le_sInf_of_forall_exists_le {α : Type*} [CompleteSemilatticeInf α]
    {s t : Set α} (ht : ∀ y ∈ t, ∃ x ∈ s, x ≤ y) :
    sInf s ≤ sInf t := by
  refine le_sInf (α := α) ?_
  intro y hy
  obtain ⟨x, hx, hxy⟩ := ht y hy
  refine le_trans ?_ hxy
  exact sInf_le hx

theorem sInf_eq_sInf_of_forall_exists_le {α : Type*} [CompleteSemilatticeInf α]
    {s t : Set α} (hs : ∀ x ∈ s, ∃ y ∈ t, y ≤ x) (ht : ∀ y ∈ t, ∃ x ∈ s, x ≤ y) :
    sInf s = sInf t :=
  le_antisymm (sInf_le_sInf_of_forall_exists_le ht) (sInf_le_sInf_of_forall_exists_le hs)

private lemma aux_mono_sInf {M : Type*} [CompleteSemilatticeInf M] (x : ℕ → M) :
    Monotone (fun n ↦ sInf (x '' Set.Ici n)) := by
  intro n k hnk
  exact sInf_le_sInf <| Set.image_mono <| by grind

variable {M : Type*} [TopologicalSpace M] [CompleteLattice M]
  [OrderClosedTopology M]
  [SupConvergenceClass M]

private lemma aux_tendsto_sInf_of_tendsto' {x : ℕ → M} {p : M}
    (hx : Filter.Tendsto x Filter.atTop (nhds p)) :
    Filter.Tendsto (fun n ↦ sInf (x '' Set.Ici n)) Filter.atTop (nhds p) := by
  refine tendsto_atTop_isLUB (aux_mono_sInf x) ?_
  rw [isLUB_iff_sSup_eq, sSup_range]
  refine le_antisymm ?_ ?_
  · refine iSup_le ?_

    sorry
  · rw [le_iSup_iff]
    intro q hq
    rw [Filter.Tendsto, Filter.le_def] at hx
    simp at hx

    sorry

lemma mono_of_tendsto'' {x : ℕ → M} {p : M} (hx : Filter.Tendsto x Filter.atTop (nhds p)) :
    ∃ a : ℕ → M,  Filter.Tendsto a Filter.atTop (nhds p) ∧
      (∀ n : ℕ, a n ≤ a (n + 1) ∧ a n ≤ x n) := by
  suffices ∃ᶠ (n : ℕ) in Filter.atTop, x n ≤ x (n + 1) ∧ x n ≤ x n by
    rw [Filter.frequently_iff_seq_forall] at this

    sorry
  -- rw [← Filter.frequently_iff_seq_forall]
  sorry
  -- by_cases! h : ∃ᶠ (n : ℕ) in Filter.atTop, x n ≤ p
  -- · use (fun n : ℕ ↦ sInf (x '' { m : ℕ | n ≤ m ∧ x m ≤ p}))
  --   sorry
  -- · sorry

variable {M : Type*} [TopologicalSpace M] [ConditionallyCompleteLinearOrder M] [OrderTopology M]

private lemma aux_sInf_eq_sInf {x : ℕ → M} {p r : M}
    (hx : Filter.Tendsto x Filter.atTop (nhds p)) (n m : ℕ)
    (hr : sInf (x '' Set.Ici n) < r)
    (h : ∀ k, m ≤ k → r < x k) :
    sInf (x '' Set.Ici n) = sInf (x '' Set.Ico n m) := by
  refine csInf_eq_csInf_of_forall_exists_le ?_ ?_
  · simp only [Set.mem_image, Set.mem_Ici, Set.mem_Ico, exists_exists_and_eq_and,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    contrapose! hr
    rw [le_csInf_iff]
    · grind
    · exact BddBelow.mono (by simp) (Filter.Tendsto.bddBelow_range hx)
    · simp
  · simp
    grind

private lemma exists_index_eq_sInf_of_lt_limit {x : ℕ → M} {p : M}
    (hx : Filter.Tendsto x Filter.atTop (nhds p)) (n : ℕ)
    (hs : sInf (x '' Set.Ici n) < p) :
    ∃ k ∈ Set.Ici n, x k = sInf (x '' Set.Ici n) := by
  by_cases! hpq : ∃ r, sInf (x '' Set.Ici n) < r ∧ r < p
  · obtain ⟨r, hqr, hrp⟩ := hpq
    have hx₀ := hx
    rw [tendsto_order] at hx
    obtain ⟨hx, hx'⟩ := hx
    have hx'' := hx r hrp
    rw [Filter.eventually_atTop] at hx''
    obtain ⟨m, hm⟩ := hx''
    have hnm : n < m := by
      contrapose! hm
      apply exists_lt_of_csInf_lt at hqr
      · grind
      · simp
    rw [aux_sInf_eq_sInf hx₀ n m hqr hm]
    suffices sInf (x '' Set.Ico n m) ∈ x '' Set.Ico n m by grind
    refine Set.Nonempty.csInf_mem ?_ ?_
    · simp [hnm]
    · exact Set.Finite.image _ (Set.finite_Ico _ _)
  · contrapose! hs
    refine le_csInf (by simp) ?_
    simp only [Set.mem_image, Set.mem_Ici, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro k hnk
    specialize hs k
    have hxk : sInf (x '' Set.Ici n) ≤ x k := by
      refine csInf_le ?_ (by grind)
      exact BddBelow.mono (by simp) (Filter.Tendsto.bddBelow_range hx)
    grind

private lemma aux_mono_of_tendsto {x : ℕ → M} {p : M}
    (hx : Filter.Tendsto x Filter.atTop (nhds p)) :
    Monotone (fun n ↦ sInf (x '' Set.Ici n)) := by
  intro n k hnk
  refine csInf_le_csInf ?_ (by simp) <| Set.image_mono <| by grind
  exact BddBelow.mono (by simp) (Filter.Tendsto.bddBelow_range hx)

private lemma aux_le_of_tendsto {x : ℕ → M} {p : M} (hx : Filter.Tendsto x Filter.atTop (nhds p))
    (n : ℕ) :
    sInf (x '' Set.Ici n) ≤ x n := by
  refine csInf_le ?_ (by grind)
  exact BddBelow.mono (by simp) (Filter.Tendsto.bddBelow_range hx)

private lemma aux_tendsto_sInf_of_tendsto {x : ℕ → M} {p : M}
    (hx : Filter.Tendsto x Filter.atTop (nhds p)) :
    Filter.Tendsto (fun n ↦ sInf (x '' Set.Ici n)) Filter.atTop (nhds p) := by
  have hx₀ := hx
  simp only [tendsto_order, Filter.eventually_atTop, gt_iff_lt] at hx ⊢
  obtain ⟨hx, hx'⟩ := hx
  constructor
  · intro q hqp
    specialize hx q hqp
    obtain ⟨k, hx⟩ := hx
    use k
    intro m hmk
    by_cases! hap : sInf (x '' Set.Ici m) ≥ p
    · grind
    · obtain ⟨l, hl, hla⟩ := exists_index_eq_sInf_of_lt_limit hx₀ m hap
      grind
  · intro q hpq
    specialize hx' q hpq
    obtain ⟨k, hk⟩ := hx'
    use k
    intro m hkm
    specialize hk m hkm
    refine csInf_lt_of_lt ?_ (by grind) hk
    exact BddBelow.mono (by simp) (Filter.Tendsto.bddBelow_range hx₀)

lemma mono_of_tendsto {x : ℕ → M} {p : M} (hx : Filter.Tendsto x Filter.atTop (nhds p)) :
    ∃ a : ℕ → M, Monotone a ∧ (∀ n : ℕ, (a n) ≤ (x n)) ∧
    Filter.Tendsto a Filter.atTop (nhds p) := by
  use (fun n ↦ sInf (x '' Set.Ici n))
  constructorm* _ ∧ _
  · exact aux_mono_of_tendsto hx
  · exact aux_le_of_tendsto hx
  · exact aux_tendsto_sInf_of_tendsto hx

lemma mono_of_tendsto' {x : ℕ → M} {p q : M} (hxq : ∀ n, q < x n)
    (hx : Filter.Tendsto x Filter.atTop (nhds p)) :
    ∃ a : ℕ → M, Monotone a ∧ (∀ n : ℕ, a n ≤ x n) ∧ (∀ n, q ≤ a n) ∧
    Filter.Tendsto a Filter.atTop (nhds p) := by
  use (fun n ↦ sInf (x '' Set.Ici n))
  constructorm* _ ∧ _
  · exact aux_mono_of_tendsto hx
  · exact aux_le_of_tendsto hx
  · intro n
    exact le_csInf (by simp) (by grind)
  · exact aux_tendsto_sInf_of_tendsto hx

private lemma aux_sSup_eq_sSup {x : ℕ → M} {p r : M}
    (hx : Filter.Tendsto x Filter.atTop (nhds p)) (n m : ℕ)
    (hr : sSup (x '' Set.Ici n) > r)
    (h : ∀ k, m ≤ k → r > x k) :
    sSup (x '' Set.Ici n) = sSup (x '' Set.Ico n m) := by
  refine csSup_eq_csSup_of_forall_exists_le ?_ ?_
  · simp only [Set.mem_image, Set.mem_Ici, Set.mem_Ico, exists_exists_and_eq_and,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    contrapose! hr
    rw [csSup_le_iff]
    · grind
    · exact BddAbove.mono (by simp) (Filter.Tendsto.bddAbove_range hx)
    · simp
  · simp
    grind

private lemma exists_index_eq_sSup_of_limit_lt
    {x : ℕ → M} {p : M}
    (hx : Filter.Tendsto x Filter.atTop (nhds p)) (n : ℕ)
    (hs : p < sSup (x '' Set.Ici n)) :
    ∃ k ∈ Set.Ici n, x k = sSup (x '' Set.Ici n) := by
  let q := sSup (x '' Set.Ici n)
  by_cases! hpq : ∃ r, q > r ∧ r > p
  · obtain ⟨r, hqr, hrp⟩ := hpq
    have hx₀ := hx
    rw [tendsto_order] at hx
    obtain ⟨hx, hx'⟩ := hx
    have hx'' := hx' r hrp
    rw [Filter.eventually_atTop] at hx''
    obtain ⟨m, hm⟩ := hx''
    have hnm : n < m := by
      contrapose! hm
      apply exists_lt_of_lt_csSup at hqr
      · grind
      · simp
    rw [aux_sSup_eq_sSup hx₀ n m hqr hm]
    suffices sSup (x '' Set.Ico n m) ∈ x '' Set.Ico n m by grind
    refine Set.Nonempty.csSup_mem ?_ ?_
    · simp [hnm]
    · exact Set.Finite.image _ (Set.finite_Ico _ _)
  · contrapose! hs
    refine csSup_le (by simp) ?_
    simp only [Set.mem_image, Set.mem_Ici, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro k hnk
    specialize hs k
    have hxk : x k ≤ sSup (x '' Set.Ici n)  := by
      refine le_csSup ?_ (by grind)
      exact BddAbove.mono (by simp) (Filter.Tendsto.bddAbove_range hx)
    grind

private lemma aux_anti_of_tendsto {x : ℕ → M} {p : M}
    (hx : Filter.Tendsto x Filter.atTop (nhds p)) :
    Antitone (fun n ↦ sSup (x '' Set.Ici n)) := by
  intro n k hnk
  refine csSup_le_csSup ?_ (by simp) <| Set.image_mono <| by grind
  exact BddAbove.mono (by simp) (Filter.Tendsto.bddAbove_range hx)

private lemma aux_ge_of_tendsto {x : ℕ → M} {p : M} (hx : Filter.Tendsto x Filter.atTop (nhds p))
    (n : ℕ) :
    x n ≤ sSup (x '' Set.Ici n) := by
  refine le_csSup ?_ (by grind)
  exact BddAbove.mono (by simp) (Filter.Tendsto.bddAbove_range hx)

private lemma aux_tendsto_sSup_of_tendsto {x : ℕ → M} {p : M}
    (hx : Filter.Tendsto x Filter.atTop (nhds p)) :
    Filter.Tendsto (fun n ↦ sSup (x '' Set.Ici n)) Filter.atTop (nhds p) := by
  have hx₀ := hx
  simp only [tendsto_order, Filter.eventually_atTop, gt_iff_lt] at hx ⊢
  obtain ⟨hx, hx'⟩ := hx
  constructor
  · intro q hqp
    specialize hx q hqp
    obtain ⟨k, hk⟩ := hx
    use k
    intro m hmk
    specialize hk m hmk
    refine lt_csSup_of_lt ?_ (by grind) hk
    exact BddAbove.mono (by simp) (Filter.Tendsto.bddAbove_range hx₀)
  · intro q hpq
    specialize hx' q hpq
    obtain ⟨k, hk⟩ := hx'
    use k
    intro m hkm
    by_cases! hap : sSup (x '' Set.Ici m) ≤ p
    · grind
    · obtain ⟨l, hl, hla⟩ := exists_index_eq_sSup_of_limit_lt hx₀ m hap
      grind

lemma anti_of_tendsto {x : ℕ → M} {p : M} (hx : Filter.Tendsto x Filter.atTop (nhds p)) :
    ∃ a : ℕ → M, Antitone a ∧ (∀ n : ℕ, (x n) ≤ (a n)) ∧
    Filter.Tendsto a Filter.atTop (nhds p) := by
  use (fun n => sSup (x '' Set.Ici n))
  constructorm* _ ∧ _
  · exact aux_anti_of_tendsto hx
  · exact aux_ge_of_tendsto hx
  · exact aux_tendsto_sSup_of_tendsto hx

/-
What I want from a definition of LeftContinuousMul (I actually don't care about RightContinuousMul):

1. ContinuousMul => LeftContinuousMul
2. LeftContinuousMul + Arch + other stuff => ContinuousMul
3. the new and old LeftContinuousMul are equivalent under FirstCountable + LinearOrder +
  OrderTopology

An issue with the residuated lattice version is that (1) only holds in a linear order with the
  order topology.
I think (3) holds for residuated lattices
-/

instance [CommMonoid M] [FirstCountableTopology M] [IsOrderedMonoid M]
    [LeftContinuousMul M] [RightContinuousMul M] : ContinuousMul M where
  continuous_mul := by
    refine SeqContinuous.continuous ?_
    intro z (p, q) hz
    rw [Prod.tendsto_iff] at hz
    obtain ⟨hx, hy⟩ := hz
    let ⟨a, ha⟩ := mono_of_tendsto hx
    let ⟨b, hb⟩ := anti_of_tendsto hx
    let ⟨c, hc⟩ := mono_of_tendsto hy
    let ⟨d, hd⟩ := anti_of_tendsto hy
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (monotone_continuous_mul _ a c p q ha.1 hc.1 ha.2.2 hc.2.2)
      (antitone_continuous_mul _ b d p q hb.1 hd.1 hb.2.2 hd.2.2)
    · intro n
      simp only [Function.comp_apply]
      exact mul_le_mul' (ha.2.1 n) (hc.2.1 n)
    · intro n
      simp only [Function.comp_apply]
      exact mul_le_mul' (hb.2.1 n) (hd.2.1 n)


end LeftRightContinuousMul

lemma tendsto_iff_isGLB {ι M : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι] [Preorder M]
    [TopologicalSpace M] [OrderClosedTopology M] [InfConvergenceClass M]
    {f : ι → M} (hf : Antitone f) {y : M} :
    Filter.Tendsto f Filter.atTop (nhds y) ↔ IsGLB (Set.range f) y :=
  ⟨isGLB_of_tendsto_atTop hf, tendsto_atTop_isGLB hf⟩

lemma tendsto_iff_isLUB {ι M : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι] [Preorder M]
    [TopologicalSpace M] [OrderClosedTopology M] [SupConvergenceClass M]
    {f : ι → M} (hf : Monotone f) {y : M} :
    Filter.Tendsto f Filter.atTop (nhds y) ↔ IsLUB (Set.range f) y :=
  ⟨isLUB_of_tendsto_atTop hf, tendsto_atTop_isLUB hf⟩

open Function

/-- A quantale is a semigroup distributing over a complete lattice. -/
class IsDualQuantale (α : Type*) [Semigroup α] [CompleteLattice α] where
  /-- Multiplication is distributive over meet in a dual quantale -/
  protected mul_sInf_distrib (x : α) (s : Set α) (hs : s.Nonempty) : x * sInf s = ⨅ y ∈ s, x * y
  /-- Multiplication is distributive over meet in a dual quantale -/
  protected sInf_mul_distrib (s : Set α) (y : α) (hs : s.Nonempty) : sInf s * y = ⨅ x ∈ s, x * y

section

variable {α : Type*} {ι : Type*} {x y z : α} {s : Set α} {f : ι → α}
variable [Semigroup α] [CompleteLattice α] [IsDualQuantale α]

theorem mul_sInf_distrib (hs : s.Nonempty) : x * sInf s = ⨅ y ∈ s, x * y :=
  IsDualQuantale.mul_sInf_distrib _ _ hs

theorem sInf_mul_distrib (hs : s.Nonempty) : sInf s * x = ⨅ y ∈ s, y * x :=
  IsDualQuantale.sInf_mul_distrib _ _ hs

end

namespace DualQuantale

variable {α : Type*} {ι : Type*} {x y z : α} {s : Set α} {f : ι → α}
variable [Semigroup α] [CompleteLattice α] [IsDualQuantale α] [Nonempty ι]

theorem mul_iInf_distrib : x * ⨅ i, f i = ⨅ i, x * f i := by
  rw [iInf, mul_sInf_distrib, iInf_range]
  exact Set.range_nonempty _

theorem iInf_mul_distrib : (⨅ i, f i) * x = ⨅ i, f i * x := by
  rw [iInf, sInf_mul_distrib, iInf_range]
  exact Set.range_nonempty _

theorem mul_inf_distrib : x * (y ⊓ z) = (x * y) ⊓ (x * z) := by
  rw [← iInf_pair, ← sInf_pair, mul_sInf_distrib]
  exact Set.insert_nonempty _ _

theorem inf_mul_distrib : (x ⊓ y) * z = (x * z) ⊓ (y * z) := by
  rw [← (@iInf_pair _ _ _ (fun _? => _? * z) _ _), ← sInf_pair, sInf_mul_distrib]
  exact Set.insert_nonempty _ _

instance : MulLeftMono α where
  elim := by
    intro _ _ _; simp only; intro
    rwa [← left_eq_inf, ← mul_inf_distrib, inf_of_le_left]

instance : MulRightMono α where
  elim := by
    intro _ _ _; simp only; intro
    rwa [← left_eq_inf, ← inf_mul_distrib, inf_of_le_left]

end DualQuantale

lemma sSup_mul_sSup_eq_sSup_mul {ι M : Type*} [CompleteLattice M] [Semigroup M] [IsQuantale M]
    [SemilatticeSup ι] {x y : ι → M} (hx : Monotone x) (hy : Monotone y) :
    (⨆ i, x i) * ⨆ i, y i = ⨆ i, x i * y i := by
  simp_rw [Quantale.mul_iSup_distrib, Quantale.iSup_mul_distrib]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, iSup_le_iff]
    intro i j
    trans x (i ⊔ j) * y (i ⊔ j)
    · exact mul_le_mul' (hx le_sup_right) <| hy le_sup_left
    · exact le_iSup (fun k : ι ↦ x k * y k) _
  · refine sSup_le ?_
    simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    exact fun i ↦ le_iSup_of_le i <| le_iSup_of_le i (by rfl)

lemma sInf_mul_sInf_eq_sInf_mul {ι M : Type*} [CompleteLattice M] [Semigroup M]
    [SemilatticeSup ι] [Nonempty ι] [IsDualQuantale M]
    {x y : ι → M} (hx : Antitone x) (hy : Antitone y) :
    (⨅ i, x i) * ⨅ i, y i = ⨅ i, x i * y i := by
  simp_rw [DualQuantale.mul_iInf_distrib, DualQuantale.iInf_mul_distrib]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    exact fun i ↦ iInf_le_of_le i <| iInf_le_of_le i (by rfl)
  · refine le_sInf ?_
    simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, le_iInf_iff]
    intro i j
    trans x (i ⊔ j) * y (i ⊔ j)
    · exact iInf_le (fun k : ι ↦ x k * y k) _
    · exact mul_le_mul' (hx le_sup_right) <| hy le_sup_left

variable {α : Type*} [TopologicalSpace α]
  [PartialOrder α]
  [OrderClosedTopology α]

open Set Filter TopologicalSpace Topology Function


-- these might be good counterexamples
variable {α : Type*} [TopologicalSpace α] [PartialOrder α]

instance [DiscreteTopology α] : OrderClosedTopology α where
  isClosed_le' := isClosed_discrete _

instance [IndiscreteTopology α] : InfConvergenceClass α where
  tendsto_coe_atBot_isGLB _ _ _ := by
    rw [IndiscreteTopology.nhds_eq]
    exact Filter.tendsto_top

instance [IndiscreteTopology α] : SupConvergenceClass α where
  tendsto_coe_atTop_isLUB _ _ _ := by
    rw [IndiscreteTopology.nhds_eq]
    exact Filter.tendsto_top


-- this is roughly the property we need in a typeclass for a product of linear orders
theorem hasd {α β γ δ : Type*}
    [CompleteLinearOrder α] [CompleteLinearOrder β]
    [TopologicalSpace α] [TopologicalSpace β]
    [OrderTopology α] [OrderTopology β]
    [CompleteLinearOrder γ] [CompleteLinearOrder δ]
    [TopologicalSpace γ] [TopologicalSpace δ]
    [OrderTopology γ] [OrderTopology δ]
    {f : α → β} {g : γ → δ}
    (hf : LeftOrdContinuous f) (hg : LeftOrdContinuous g) :
    LeftOrdContinuous (Prod.map f g) := by
  intro s (a, c) hs hac
  rw [isLUB_iff_sSup_eq] at hac ⊢
  rw [Prod.map_apply, Prod.ext_iff]
  constructor
  · simp only [Prod.ext_iff, Prod.fst_sSup] at hac
    apply And.left at hac
    apply_fun f at hac
    rw [hf.map_sSup'] at hac
    · rw [Prod.fst_sSup, ← Set.image_comp, Prod.map_fst', Set.image_comp, hac]
    · simp [hs]
  · simp only [Prod.ext_iff, Prod.snd_sSup] at hac
    apply And.right at hac
    apply_fun g at hac
    rw [hg.map_sSup'] at hac
    · rw [Prod.snd_sSup, ← Set.image_comp, Prod.map_snd', Set.image_comp, hac]
    · simp [hs]


section ContinuousMul

variable {M : Type*} [TopologicalSpace M]
    [CompleteLinearOrder M]
    [CommMonoidWithZero M] [IsOrderedMonoid M]
    [OrderTopology M]
    [FirstCountableTopology M]
    [IsBotZeroClass M] -- this is not necessary, but we include it to use the Quantale stuff

instance [SeparatelyContinuousMul M] : IsQuantale M where
  mul_sSup_distrib x s := by
    by_cases! hs : s = ∅
    · simp [hs, bot_eq_zero]
    exact (Continuous.leftOrdContinuous (by fun_prop) mul_right_mono).map_sSup hs
  sSup_mul_distrib s x := by
    by_cases! hs : s = ∅
    · simp [hs, bot_eq_zero]
    simp_rw [mul_comm]
    exact (Continuous.leftOrdContinuous (by fun_prop) mul_right_mono).map_sSup hs

instance [SeparatelyContinuousMul M] : IsDualQuantale M where
  mul_sInf_distrib x s := (Continuous.rightOrdContinuous (by fun_prop) mul_right_mono).map_sInf
  sInf_mul_distrib s x hs := by
    simp_rw [mul_comm]
    exact (Continuous.rightOrdContinuous (by fun_prop) mul_right_mono).map_sInf hs


theorem continuousMul_iff_separatelyContinuousMul :
    ContinuousMul M ↔ SeparatelyContinuousMul M := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ ContinuousMul.mk ?_⟩
  rw [continuous_iff_seqContinuous]
  intro z ⟨p, q⟩ hz
  rw [Prod.tendsto_iff] at hz
  obtain ⟨hx, hy⟩ := hz
  obtain ⟨a, hao, haz, hat⟩ := mono_of_tendsto hx
  obtain ⟨b, hbo, hbz, hbt⟩ := anti_of_tendsto hx
  obtain ⟨c, hco, hcz, hct⟩ := mono_of_tendsto hy
  obtain ⟨d, hdo, hdz, hdt⟩ := anti_of_tendsto hy
  suffices Filter.Tendsto (fun n ↦ (a n) * (c n)) Filter.atTop (nhds (p * q)) ∧
      Filter.Tendsto (fun n ↦ (b n) * (d n)) Filter.atTop (nhds (p * q)) by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le this.1 this.2 ?_ ?_
    · exact fun n ↦ mul_le_mul' (haz n) (hcz n)
    · exact fun n ↦ mul_le_mul' (hbz n) (hdz n)
  constructor
  · simp only [tendsto_iff_isLUB hao, isLUB_iff_sSup_eq, sSup_range, tendsto_iff_isLUB hco,
      tendsto_iff_isLUB (Monotone.mul' hao hco), ← sSup_mul_sSup_eq_sSup_mul hao hco] at hat hct ⊢
    rw [hat, hct]
  · simp only [tendsto_iff_isGLB hbo, isGLB_iff_sInf_eq, sInf_range, tendsto_iff_isGLB hdo,
      tendsto_iff_isGLB (Antitone.mul' hbo hdo), ← sInf_mul_sInf_eq_sInf_mul hbo hdo] at hbt hdt ⊢
    rw [hbt, hdt]

omit [IsBotZeroClass M] in
theorem continuousMul_iff_leftRightContinuousMul :
    ContinuousMul M ↔ LeftContinuousMul M ∧ RightContinuousMul M :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ inferInstance⟩

end ContinuousMul
