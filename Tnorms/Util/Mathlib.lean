import Mathlib

/-
In Topology/Order/ExtendFrom, the hypothesis a ≠ b can be removed from some of the
  lemmas since ContinuousOn f (Set.Icc a b) holds trivialy if a = b
-/

lemma continuous_of_indiscreteTopology {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [IndiscreteTopology β] (f : α → β) : Continuous f := by
  refine Continuous.mk ?_
  intro s hs
  rw [IndiscreteTopology.isOpen_iff] at hs
  rcases hs <;> simp_all

lemma uniformContinuous_of_subsingleton_domain {α β : Type*} [UniformSpace α] [UniformSpace β]
    [Subsingleton α] (f : α → β) : UniformContinuous f :=
  CompactSpace.uniformContinuous_of_continuous continuous_of_discreteTopology

lemma uniformContinuous_of_subsingleton_range {α β : Type*} [UniformSpace α] [UniformSpace β]
    [Subsingleton β] (f : α → β) : UniformContinuous f := by
  intro U hU
  by_cases! ha : IsEmpty α
  · simp [Filter.filter_eq_bot_of_isEmpty (uniformity α)]
  by_cases! hb : IsEmpty β
  · have he : IsEmpty (α → β) := instIsEmptyForallOfNonempty
    rw [isEmpty_iff] at he
    specialize he f
    contradiction
  by_cases! hun : U.Nonempty
  · apply Set.Nonempty.eq_univ at hun
    simp [hun]
  · simp [hun] at hU

lemma Int.toNat_mul' {a b : ℤ} (hb : 0 ≤ b) : (a * b).toNat = a.toNat * b.toNat := by
  by_cases! ha : 0 ≤ a
  · exact Int.toNat_mul ha hb
  · simp only [Int.toNat_of_nonpos (le_of_lt ha), zero_mul, Int.toNat_eq_zero]
    exact Int.mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) hb

lemma DiscreteUniformity.of_subsingleton {α : Type*} [Subsingleton α] [UniformSpace α] :
    DiscreteUniformity α := by
  rw [discreteUniformity_iff_eq_bot]
  exact Subsingleton.allEq _ _

-- there might be a better way to do this
lemma comp_self_subset {α : Type*} [UniformSpace α] {U V : Set (α × α)}
    (hVU : SetRel.comp V V ⊆ U) (hV : V ∈ uniformity α) : V ⊆ U := by
  intro x hx
  refine hVU ?_
  rw [SetRel.mem_comp]
  use x.1
  simp [hx, refl_mem_uniformity hV]


instance {M : Type*} [LinearOrder M] [TopologicalSpace M] [OrderTopology M]
    [PreconnectedSpace M] : DenselyOrdered M where
  dense := by
    intro p q hpq
    suffices (Set.Iio q ∩ Set.Ioi p).Nonempty by
      rw [Set.inter_nonempty_iff_exists_left] at this
      grind
    exact nonempty_inter (isOpen_Iio' _) (isOpen_Ioi' _) (by grind) (by use p; grind) (by use q; grind)

theorem Antitone.continuous_of_surjective {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [DenselyOrdered β] {f : α → β} (h_anti : Antitone f) (h_surj : Function.Surjective f) :
    Continuous f := by
  have h_mono := Antitone.dual_right h_anti
  have h_surj' := Function.Surjective.comp (Equiv.surjective OrderDual.toDual) h_surj
  apply Monotone.continuous_of_surjective h_mono at h_surj'
  exact (continuous_congr (congrFun rfl)).mp h_surj'

namespace Set

instance instContinuousMul {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] [TopologicalSpace R] [ContinuousMul R] :
    ContinuousMul (Icc (0 : R) 1) := Topology.IsInducing.continuousMul
  ({ toFun := (↑), map_mul' := fun _ _ => rfl } : MulHom (Icc (0 : R) 1) R)
  (by simp [Topology.IsInducing.subtypeVal])

end Set

-- Do these really belong in Mathlib?

lemma notMem_of_sSup_lt {α : Type*} [CompleteLattice α] {x : α} {s : Set α} (h : sSup s < x) : x ∉ s :=
  notMem_of_csSup_lt h <| OrderTop.bddAbove s


private noncomputable
def φ {P : ℕ → ℕ → Prop} (hn : ∀ N, ∃ m > N, ∀ n ≤ N, P m n) : ℕ → ℕ :=
  fun n ↦ match n with
    | Nat.zero => 0
    | N + 1 => Classical.choose (hn (φ hn N))

variable {X : Type*} [MetricSpace X]
lemma refine_seq_uniformity (x : ℕ → X) (y : X)
    (hx : Filter.Tendsto x Filter.atTop (nhds y))
    (hxy : ∀ n, x n ≠ y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (fun n ↦ dist (x (φ n)) y) := by
  have hn : ∀ N, ∃ m > N, ∀ n ≤ N, dist (x m) y < dist (x n) y := by
    intro N
    rw [tendsto_iff_dist_tendsto_zero, tendsto_order] at hx
    apply And.right at hx
    let ε : ℝ := sInf {dist (x n) y | n ≤ N}
    have he : ε > 0 := by
      rw [gt_iff_lt, Set.Finite.lt_csInf_iff]
      · simp
        grind
      · let f : ℕ → ℝ := fun n ↦ dist (x n) y
        refine Set.Finite.of_surjOn f ?_ <| Set.finite_le_nat N
        intro d
        grind
      · use dist (x 0) y
        grind
    specialize hx ε he
    simp at hx
    obtain ⟨m, hm⟩ := hx
    specialize hm (max m (N + 1)) (by grind)
    use max m (N + 1)
    constructor
    · grind
    intro n hn
    refine lt_of_lt_of_le hm ?_
    refine csInf_le ?_ ?_
    · rw [bddBelow_def]
      use 0
      grind [dist_nonneg]
    · grind
  use φ hn
  constructor
  · refine strictMono_nat_of_lt_succ ?_
    intro m
    simp [φ]
    exact (Classical.choose_spec (hn (φ hn m))).1
  · refine strictAnti_nat_of_succ_lt ?_
    intro m
    simp [φ]
    have hm := (Classical.choose_spec (hn (φ hn m))).2
    exact hm (φ hn m) (by rfl)

lemma IsOpen.exists_Ioo_subset_mem_closure {α : Type*} [TopologicalSpace α] [Nontrivial α]
    [CompleteLinearOrder α] [OrderTopology α] [DenselyOrdered α] {s : Set α} (hs : IsOpen s)
    (h : s.Nonempty) (hsb : ⊥ ∉ s) (hst : ⊤ ∉ s) :
    ∃ a b, a < b ∧ Set.Ioo a b ⊆ s ∧ a ∉ s ∧ b ∉ s := by
  obtain ⟨a, b, hab, habs⟩ := IsOpen.exists_Ioo_subset hs h
  obtain ⟨z, haz, hzb⟩ := exists_between hab
  use sInf {x | Set.Ioo x z ⊆ s}
  use sSup {y | Set.Ioo z y ⊆ s}
  have hsis : sInf {x | Set.Ioo x z ⊆ s} < sSup {y | Set.Ioo z y ⊆ s} :=
    lt_of_le_of_lt (sInf_le (by grind)) <| lt_of_lt_of_le hab <| le_sSup <| by grind
  simp only [hsis, true_and]
  constructor; swap; constructor
  · by_cases! hsib : sInf {x | Set.Ioo x z ⊆ s} = ⊥
    · rw [hsib]
      exact hsb
    by_contra!
    have hss : Set.Ioo (sInf {x | Set.Ioo x z ⊆ s}) z ⊆ s := by
      intro w
      simp only [Set.mem_Ioo, sInf_lt_iff, Set.mem_setOf_eq, and_imp, forall_exists_index]
      grind
    have hm : s ∈ nhds (sInf {x | Set.Ioo x z ⊆ s}) := by
      rw [mem_nhds_iff]
      use s
    rw [mem_nhds_iff_exists_Ioo_subset' (by use ⊥; grind) (by grind)] at hm
    obtain ⟨l, u, hm, hlus⟩ := hm
    have hm' := hm
    simp at hm'
    apply And.left at hm'
    apply notMem_of_lt_csInf' at hm'
    grind
  · by_cases! hsit : sSup {y | Set.Ioo z y ⊆ s} = ⊤
    · rw [hsit]
      exact hst
    by_contra!
    have hss : Set.Ioo z (sSup {y | Set.Ioo z y ⊆ s}) ⊆ s := by
      intro w
      simp only [Set.mem_Ioo, lt_sSup_iff, Set.mem_setOf_eq, and_imp, forall_exists_index]
      grind
    have hm : s ∈ nhds (sSup {y | Set.Ioo z y ⊆ s}) := by
      rw [mem_nhds_iff]
      use s
    rw [mem_nhds_iff_exists_Ioo_subset' (by grind) (by use ⊤; grind)] at hm
    obtain ⟨l, u, hm, hlus⟩ := hm
    have hm' := hm
    simp at hm'
    apply And.right at hm'
    apply notMem_of_csSup_lt at hm'
    specialize hm' <| OrderTop.bddAbove {y | Set.Ioo z y ⊆ s}
    grind
  · intro a
    simp only [Set.mem_Ioo, and_imp]
    intro hai has
    rw [lt_sSup_iff] at has
    rw [sInf_lt_iff] at hai
    grind

open ENNReal

theorem ENNReal.exists_seq_rat_tendsto (x : ℝ≥0∞) :
    ∃ u : ℕ → ℚ, (∀ n : ℕ, 0 ≤ u n) ∧ Filter.Tendsto (fun x ↦ ENNReal.ofReal (u x)) Filter.atTop (nhds x) := by
  by_cases! hx : x = ⊤
  · subst hx
    use fun n ↦ n
    simp only [Nat.cast_nonneg, implies_true, Rat.cast_natCast, ofReal_natCast, true_and]
    refine tendsto_nhds_top ?_
    simp only [Nat.cast_lt, Filter.eventually_atTop, ge_iff_le]
    intro n
    use n + 1
    grind
  by_cases! hx0 : x = 0
  · use fun n ↦ 0
    simp [hx0]
  obtain ⟨u, _, _, hut⟩ := Real.exists_seq_rat_strictMono_tendsto (ENNReal.toReal x)
  have hut' := hut
  simp [tendsto_order] at hut'
  apply And.left at hut'
  obtain ⟨n, hn⟩ := hut' 0 (by exact ENNReal.toReal_pos hx0 hx)

  use u ∘ (fun k ↦ k + n)
  constructor
  · simp only [Function.comp_apply]
    intro k
    specialize hn (k + n) (by grind)
    rw [Rat.cast_pos] at hn
    exact le_of_lt hn
  · rw [← ENNReal.ofReal_toReal hx]
    refine ENNReal.tendsto_ofReal ?_
    rw [← Filter.tendsto_add_atTop_iff_nat n] at hut
    exact hut
