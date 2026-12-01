import FiniteExpansionWeakDominatedJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

variable {α H E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasFTaylorSeries_integral_of_weak_dominated_jets
    (μ : Measure α) (N : ℕ) {s : Set H} (hs : IsOpen s) (hc : Convex ℝ s)
    (F : H → α → E) (L : H → FormalMultilinearSeries ℝ H E)
    (hF : ∀ a, ContDiffOn ℝ (N+1) (fun x => F x a) s)
    (hL : ∀ n ≤ N, ∀ x ∈ s, ∀ v,
      L x n v=∫ a, iteratedFDeriv ℝ n (fun y => F y a) x v ∂μ)
    (hA : ∀ n ≤ N, ∀ x ∈ s, ∀ v,
      Integrable (fun a => iteratedFDeriv ℝ n (fun y => F y a) x v) μ)
    (bound : ℕ → α → ℝ)
    (hi : ∀ n ≤ N+1, Integrable (bound n) μ)
    (hb : ∀ n ≤ N+1, ∀ᵐ a ∂μ, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ n (fun y => F y a) x‖ ≤ bound n a) :
    HasFTaylorSeriesUpToOn N (fun x => ∫ a, F x a ∂μ) L s := by
  apply hasFTaylorSeriesUpToOn_of_weak_integral_estimates μ N hs _ L
    (fun x a n => iteratedFDeriv ℝ n (fun y => F y a) x)
    ?_ hL hA ?_ ?_
  · intro x hx
    simpa only [ContinuousMultilinearMap.curry0_apply,iteratedFDeriv_zero_apply] using
      hL 0 (Nat.zero_le N) x hx (0 : Fin 0 → H)
  · intro n hn x hx
    refine ⟨bound (n+2),hi (n+2) (by omega),?_⟩
    have hadd : Tendsto (fun h : H => x+h) (𝓝 0) (𝓝 x) := by
      have hh : Continuous (fun h : H => x+h) := continuous_const.add continuous_id
      simpa only [add_zero] using hh.tendsto (0:H)
    filter_upwards [hadd.eventually (hs.mem_nhds hx)] with h hh
    filter_upwards [hb (n+2) (by omega)] with a ha
    have hf : ContDiffOn ℝ (n+2) (fun y => F y a) s :=
      (hF a).of_le (by exact_mod_cast (show n+2 ≤ N+1 by omega))
    have hh' := norm_iteratedJet_remainder_le n hs hc hf
      ((norm_nonneg _).trans (ha x hx)) ha hx hh
    simpa only [add_sub_cancel_left] using hh'
  · intro n hn x hx
    refine ⟨bound (n+1),hi (n+1) (by omega),?_⟩
    filter_upwards [hs.mem_nhds hx] with y hy
    filter_upwards [hb (n+1) (by omega)] with a ha
    have hf : ContDiffOn ℝ (n+1) (fun z => F z a) s :=
      (hF a).of_le (by exact_mod_cast (show n+1 ≤ N+1 by omega))
    exact norm_iteratedJet_sub_le n hs hc hf ha hx hy


/-- Exact differentiation under the integral, evaluated in arbitrary fixed
directions. The multilinear integral is constructed internally and is
identified with the actual Frechet derivative by Taylor-series uniqueness. -/
theorem iteratedFDeriv_integral_of_directional_dominated_jets
    (μ : Measure α) (N : ℕ) {s : Set H} (hs : IsOpen s) (hc : Convex ℝ s)
    (F : H → α → E)
    (hF : ∀ a, ContDiffOn ℝ (N+1) (fun x => F x a) s)
    (hA : ∀ n ≤ N, ∀ x ∈ s, ∀ v,
      Integrable (fun a => iteratedFDeriv ℝ n (fun y => F y a) x v) μ)
    (bound : ℕ → α → ℝ)
    (hi : ∀ n ≤ N+1, Integrable (bound n) μ)
    (hb : ∀ n ≤ N+1, ∀ᵐ a ∂μ, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ n (fun y => F y a) x‖ ≤ bound n a)
    {n : ℕ} (hn : n ≤ N) {x : H} (hx : x ∈ s) (v : Fin n → H) :
    iteratedFDeriv ℝ n (fun y => ∫ a, F y a ∂μ) x v=
      ∫ a, iteratedFDeriv ℝ n (fun y => F y a) x v ∂μ := by
  classical
  let L : H → FormalMultilinearSeries ℝ H E := fun y k =>
    if h : k ≤ N ∧ y ∈ s then
      weakIntegralMultilinear μ k (fun a => iteratedFDeriv ℝ k (fun z => F z a) y)
        (hA k h.1 y h.2) (bound k) (hi k (h.1.trans (Nat.le_succ N)))
        ((hb k (h.1.trans (Nat.le_succ N))).mono (fun _ ha => ha y h.2))
    else 0
  have hL : ∀ k ≤ N, ∀ y ∈ s, ∀ w,
      L y k w=∫ a, iteratedFDeriv ℝ k (fun z => F z a) y w ∂μ := by
    intro k hk y hy w
    simp only [L,dif_pos (And.intro hk hy),weakIntegralMultilinear_apply]
  have ht := hasFTaylorSeries_integral_of_weak_dominated_jets μ N hs hc F L
    hF hL hA bound hi hb
  have he := ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hn) hs.uniqueDiffOn hx
  rw [iteratedFDerivWithin_of_isOpen n hs hx] at he
  rw [←he]
  exact hL n hn x hx v

end RadialPower

#print axioms RadialPower.hasFTaylorSeries_integral_of_weak_dominated_jets
#print axioms RadialPower.iteratedFDeriv_integral_of_directional_dominated_jets
