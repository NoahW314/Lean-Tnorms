import Mathlib
import Tnorms.PrincipleOfCharity.Defs
import Tnorms.Basic.ContinuousMul
import Tnorms.Util.Mathlib


private lemma aux_converge_ge {M : Type*} [UniformSpace M] [CommMonoidWithZero M] [CompleteLinearOrder M]
    [CompactSpace M] [PreconnectedSpace M] [FuzzyLogic M]
    (p q r : ℕ → M) {p₀ q₀ : M} (hq : Monotone q) (hr : Monotone r)
    (hrt : Filter.Tendsto r Filter.atTop (nhds 1))
    (h : ∀ n, (r n) * (q n) ≤ (p n) ∧ (p n) ≤ (q n))
    (hpt : Filter.Tendsto p Filter.atTop (nhds p₀))
    (hqt : Filter.Tendsto q Filter.atTop (nhds q₀)) :
    q₀ ≤ p₀ := by
  have ht := left_cont r q 1 q₀ hr hq hrt hqt
  rw [one_mul] at ht
  exact le_of_tendsto_of_tendsto' ht hpt (by grind)

private lemma aux_try_converge_eq {M : Type*} [UniformSpace M] [CommMonoidWithZero M] [CompleteLinearOrder M]
    [CompactSpace M] [PreconnectedSpace M] [FuzzyLogic M] {U : Set (M × M)}
    (hU : U ∈ uniformity M) (p q : ℕ → M) {p₀ : M} (h : ∀ n, (p n, q n) ∉ U)
    (hpt : Filter.Tendsto p Filter.atTop (nhds p₀))
    (hqt : Filter.Tendsto q Filter.atTop (nhds p₀)) :
    False := by
  obtain ⟨V, hV, hov, hsv, hVU⟩ := comp_open_symm_mem_uniformity_sets hU
  have hpq : Filter.Tendsto (fun n ↦ (p n, q n)) Filter.atTop (nhds (p₀, p₀)) :=
    Filter.Tendsto.prodMk_nhds hpt hqt
  have hvn : V ∈ nhds (p₀, p₀) := by
    apply nhds_le_uniformity
    exact hV
  specialize hpq hvn
  simp only [Filter.mem_map, Filter.mem_atTop_sets, ge_iff_le, Set.mem_preimage] at hpq
  obtain ⟨n, hn⟩ := hpq
  specialize hn n (by rfl)
  specialize h n
  suffices (p n, q n) ∈ U by contradiction
  exact (comp_self_subset hVU hV) hn

private lemma aux_refine_convergent {M : Type*} [UniformSpace M] [CommMonoidWithZero M] [CompleteLinearOrder M]
    [CompactSpace M] [PreconnectedSpace M] [FuzzyLogic M] {U : Set (M × M)}
    (hU : U ∈ uniformity M) (p q r : ℕ → M) {p₀ q₀ : M} (hr : Monotone r)
    (hrt : Filter.Tendsto r Filter.atTop (nhds 1))
    (h : ∀ n, (p n, q n) ∉ U ∧ (r n) * (q n) ≤ (p n) ∧ (p n) ≤ (q n))
    (hpt : Filter.Tendsto p Filter.atTop (nhds p₀))
    (hqt : Filter.Tendsto q Filter.atTop (nhds q₀)) :
    False := by
  suffices p₀ = q₀ by
    rw [this] at hpt
    exact aux_try_converge_eq hU p q (by grind) hpt hqt
  suffices ¬ p₀ < q₀ by
    have := le_of_tendsto_of_tendsto' hpt hqt (by grind)
    grind
  by_contra! hpq
  obtain ⟨z, hpz, hqz⟩ := exists_between hpq
  have hpt' := hpt; have hqt' := hqt
  simp only [Filter.tendsto_iff_forall_eventually_mem, Filter.eventually_atTop, ge_iff_le] at hpt'
  specialize hpt' (Set.Iio z) <| IsOpen.mem_nhds isOpen_Iio (by grind)
  obtain ⟨N₁, hN₁⟩ := hpt'
  simp only [Filter.tendsto_iff_forall_eventually_mem, Filter.eventually_atTop, ge_iff_le] at hqt'
  specialize hqt' (Set.Ioi z) <| IsOpen.mem_nhds isOpen_Ioi (by grind)
  obtain ⟨N₂, hN₂⟩ := hqt'
  let N := N₁ ⊔ N₂
  let φ : ℕ →  ℕ := fun n ↦ n + N
  have hφ : StrictMono φ := by intro n; grind
  suffices q₀ ≤ p₀ by grind
  have hz : ∀ n, z < (q ∘ φ) n := by grind
  obtain ⟨q', hq'm, hqq', hzq', hq't⟩ := mono_of_conv' hz (Filter.Tendsto.comp hqt <| StrictMono.tendsto_atTop hφ)
  refine aux_converge_ge (p ∘ φ) q' (r ∘ φ) hq'm (Monotone.comp hr <| StrictMono.monotone hφ)
    (Filter.Tendsto.comp hrt <| StrictMono.tendsto_atTop hφ) ?_
    (Filter.Tendsto.comp hpt <| StrictMono.tendsto_atTop hφ) hq't
  intro n
  constructor
  · exact le_trans (mul_le_mul_right (by grind) _) (h (φ n)).2.1
  · grind


private lemma aux_refine_sequences {M : Type*} [UniformSpace M] [CommMonoidWithZero M]
    [CompleteLinearOrder M] [CompactSpace M] [PreconnectedSpace M] [FuzzyLogic M]
    {U : Set (M × M)} (hU : U ∈ uniformity M) (p q r : ℕ → M) (hr : Monotone r)
    (hrt : Filter.Tendsto r Filter.atTop (nhds 1))
    (h : ∀ n, (p n, q n) ∉ U ∧ (r n) * (q n) ≤ (p n) ∧ (p n) ≤ (q n)) :
    False := by
  obtain ⟨p₀, φ, hφ, hp⟩ := CompactSpace.tendsto_subseq p
  obtain ⟨q₀, ψ, hψ, hq⟩ := CompactSpace.tendsto_subseq (q ∘ φ)
  exact aux_refine_convergent hU ((p ∘ φ) ∘ ψ) ((q ∘ φ) ∘ ψ) (r ∘ φ ∘ ψ)
    (Monotone.comp hr (Monotone.comp (StrictMono.monotone hφ) (StrictMono.monotone hψ)))
    (Filter.Tendsto.comp hrt <| StrictMono.tendsto_atTop <| StrictMono.comp hφ hψ) (by grind)
    (Filter.Tendsto.comp hp <| StrictMono.tendsto_atTop hψ) hq

private lemma aux_refine_prod_to_two  {M : Type*} [UniformSpace M] [CommMonoidWithZero M]
    [CompleteLinearOrder M] [CompactSpace M] [PreconnectedSpace M] [FuzzyLogic M] [Nontrivial M]
    {U : Set (M × M)} (hU : U ∈ uniformity M) (p q : M → M)
    (h : ∀ r < 1, (p r, q r) ∉ U ∧ r * (q r) ≤ (p r) ∧ (p r) ≤ (q r)) :
    False := by
  obtain ⟨r, hrm, hr, hrt⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' M)
  exact aux_refine_sequences hU (p ∘ r) (q ∘ r) r (StrictMono.monotone hrm) hrt (by grind)

private lemma aux_refine_uniformContinuous {M : Type*} [UniformSpace M] [CommMonoidWithZero M]
    [CompleteLinearOrder M] [CompactSpace M] [PreconnectedSpace M] [FuzzyLogic M] [Nontrivial M]
    {U : Set (M × M)} (hU : U ∈ uniformity M)
    (h : ∀ r < 1, ∃ p : M × M, (p.1, p.2) ∉ U ∧ r * p.2 ≤ p.1 ∧ p.1 ≤ p.2) :
    False := by
  let z : M → M × M := fun r ↦ if hr : r = 1 then (1, 1) else
    Classical.choose <| h r (lt_of_le_of_ne (le_one r) hr)
  refine aux_refine_prod_to_two hU (fun r ↦ (z r).1) (fun r ↦ (z r).2) ?_
  simp only [Prod.mk.eta]
  intro r hr
  simp only [Prod.mk.eta, ne_of_lt hr, ↓reduceDIte, z]
  exact Classical.choose_spec <| h r hr




-- Theorem 6
theorem uniformContinuous_of_pocat {X M : Type*} [UniformSpace X] [UniformSpace M]
    [CommMonoidWithZero M] [CompleteLinearOrder M] [PreconnectedSpace M] [CompactSpace M]
    [FuzzyLogic M] (f : X → M) (h : PrincipleOfCharityAlmostTrue f) :
    UniformContinuous f := by
  by_cases! hm : Subsingleton M
  · exact uniformContinuous_of_subsingleton_range f
  intro U hU
  simp only [Filter.mem_map]
  obtain ⟨V, hV, hVs, hVU⟩ := comp_symm_mem_uniformity_sets hU
  by_contra!
  refine aux_refine_uniformContinuous hV ?_
  intro r hr
  obtain ⟨W, hW, hr⟩ := h r hr
  obtain ⟨W', hW', hW's, hWW'⟩ := comp_symm_mem_uniformity_sets hW
  have hWU : ¬W' ⊆ (fun x ↦ (f x.1, f x.2))⁻¹' U := by
    contrapose! this
    exact Filter.mem_of_superset hW' this
  rw [Set.not_subset] at hWU
  obtain ⟨z, hzW', hzU⟩ := hWU
  simp only [Set.mem_preimage] at hzU
  by_cases! hxyle : f z.1 ≤ f z.2
  · use (f z.1, f z.2)
    simp only [hxyle, and_true]
    constructor
    · contrapose! hzU
      exact (comp_self_subset hVU hV) hzU
    · simp only [PrincipleOfCharity, le_sInf_iff, Set.mem_range, Prod.exists,
        Function.uncurry_apply_pair, PC_Imp, mul_one, mul_zero, zero_LImp, forall_exists_index] at hr
      specialize hr (f z.2 ⇒ f z.1) z.2 z.1
      simp only [(comp_self_subset hWW' hW') (SetRel.symm W' hzW'), ↓reduceIte, le_LImp_iff_mul_le, forall_const] at hr
      exact hr
  · use (f z.2, f z.1)
    constructor; rotate_right; constructor
    · simp only [PrincipleOfCharity, le_sInf_iff, Set.mem_range, Prod.exists,
        Function.uncurry_apply_pair, PC_Imp, mul_one, mul_zero, zero_LImp, forall_exists_index] at hr
      specialize hr (f z.1 ⇒ f z.2) z.1 z.2
      simp only [(comp_self_subset hWW' hW') hzW', ↓reduceIte, forall_const, le_LImp_iff_mul_le] at hr
      exact hr
    · exact le_of_lt hxyle
    · contrapose! hzU
      exact (comp_self_subset hVU hV) (SetRel.symm V hzU)
