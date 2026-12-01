import FiniteExpansionJetTaylorBounds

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

/-- Actual Banach-valued integrals are C^N on an open convex domain when
their true jets through N+1 have uniform integrable norm bounds. Only
fixed-direction sections must be integrable. This avoids an invalid
operator-valued strong-measurability assumption for BCF evaluations. -/
theorem contDiffOn_integral_of_weak_dominated_jets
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
    ContDiffOn ℝ N (fun x => ∫ a, F x a ∂μ) s := by
  apply contDiffOn_of_weak_integral_estimates μ N hs _ L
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

/-- Direct form: construct all weak multilinear integral jets internally.
The caller supplies the actual pointwise derivatives and scalar domination,
not a candidate Taylor series or an asserted integral derivative. -/
theorem contDiffOn_integral_of_directional_dominated_jets
    (μ : Measure α) (N : ℕ) {s : Set H} (hs : IsOpen s) (hc : Convex ℝ s)
    (F : H → α → E)
    (hF : ∀ a, ContDiffOn ℝ (N+1) (fun x => F x a) s)
    (hA : ∀ n ≤ N, ∀ x ∈ s, ∀ v,
      Integrable (fun a => iteratedFDeriv ℝ n (fun y => F y a) x v) μ)
    (bound : ℕ → α → ℝ)
    (hi : ∀ n ≤ N+1, Integrable (bound n) μ)
    (hb : ∀ n ≤ N+1, ∀ᵐ a ∂μ, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ n (fun y => F y a) x‖ ≤ bound n a) :
    ContDiffOn ℝ N (fun x => ∫ a, F x a ∂μ) s := by
  classical
  let L : H → FormalMultilinearSeries ℝ H E := fun x n =>
    if h : n ≤ N ∧ x ∈ s then
      weakIntegralMultilinear μ n (fun a => iteratedFDeriv ℝ n (fun y => F y a) x)
        (hA n h.1 x h.2) (bound n) (hi n (h.1.trans (Nat.le_succ N)))
        ((hb n (h.1.trans (Nat.le_succ N))).mono (fun _ ha => ha x h.2))
    else 0
  apply contDiffOn_integral_of_weak_dominated_jets μ N hs hc F L hF ?_ hA bound hi hb
  intro n hn x hx v
  simp only [L,dif_pos (And.intro hn hx),weakIntegralMultilinear_apply]

end RadialPower

#print axioms RadialPower.contDiffOn_integral_of_weak_dominated_jets
#print axioms RadialPower.contDiffOn_integral_of_directional_dominated_jets
