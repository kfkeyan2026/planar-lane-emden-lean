import FiniteExpansionWeakMultilinearTaylor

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

/-- Weak integrals of the true pointwise jets form a genuine Taylor series.
The hypotheses concern integrable scalar envelopes and integrability after
fixing directions, not measurability into an operator-norm space. -/
theorem hasFTaylorSeriesUpToOn_of_weak_integral_estimates
    (μ : Measure α) (N : ℕ) {s : Set H} (hs : IsOpen s)
    (f : H → E) (L : H → FormalMultilinearSeries ℝ H E)
    (A : H → α → FormalMultilinearSeries ℝ H E)
    (hzero : ∀ x ∈ s, (L x 0).curry0=f x)
    (hL : ∀ n ≤ N, ∀ x ∈ s, ∀ v, L x n v=∫ a, A x a n v ∂μ)
    (hA : ∀ n ≤ N, ∀ x ∈ s, ∀ v, Integrable (fun a => A x a n v) μ)
    (hquad : ∀ n < N, ∀ x ∈ s, ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᶠ h in 𝓝 (0:H), ∀ᵐ a ∂μ,
        ‖A (x+h) a n-A x a n-(A x a (n+1)).curryLeft h‖ ≤ bound a*‖h‖^2)
    (hlip : ∀ n ≤ N, ∀ x ∈ s, ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᶠ y in 𝓝 x, ∀ᵐ a ∂μ,
        ‖A y a n-A x a n‖ ≤ bound a*‖y-x‖) :
    HasFTaylorSeriesUpToOn N f L s := by
  constructor
  · exact hzero
  · intro n hn x hx
    have hn' : n < N := by exact_mod_cast hn
    obtain ⟨bound,hi,hb⟩ := hquad n hn' x hx
    apply HasFDerivAt.hasFDerivWithinAt
    apply hasFDerivAt_weakMultilinear_of_quadratic μ n (fun y => L y n)
      (fun y a => A y a n) ((L x (n+1)).curryLeft)
      (fun a => (A x a (n+1)).curryLeft)
      (Filter.eventually_of_mem (hs.mem_nhds hx) (fun y hy => hL n hn'.le y hy))
      (Filter.eventually_of_mem (hs.mem_nhds hx) (fun y hy => hA n hn'.le y hy))
      ?_ ?_ hi hb
    · intro h v
      simpa only [ContinuousMultilinearMap.curryLeft_apply] using
        hL (n+1) (by omega) x hx (Fin.cons h v)
    · intro h v
      simpa only [ContinuousMultilinearMap.curryLeft_apply] using
        hA (n+1) (by omega) x hx (Fin.cons h v)
  · intro n hn x hx
    have hn' : n ≤ N := by exact_mod_cast hn
    obtain ⟨bound,hi,hb⟩ := hlip n hn' x hx
    exact (weakMultilinear_continuousAt_of_dominated_difference μ n
      (fun y => L y n) (fun y a => A y a n)
      (Filter.eventually_of_mem (hs.mem_nhds hx) (fun y hy => hL n hn' y hy))
      (Filter.eventually_of_mem (hs.mem_nhds hx) (fun y hy => hA n hn' y hy)) hi hb).continuousWithinAt

theorem contDiffOn_of_weak_integral_estimates
    (μ : Measure α) (N : ℕ) {s : Set H} (hs : IsOpen s)
    (f : H → E) (L : H → FormalMultilinearSeries ℝ H E)
    (A : H → α → FormalMultilinearSeries ℝ H E)
    (hzero : ∀ x ∈ s, (L x 0).curry0=f x)
    (hL : ∀ n ≤ N, ∀ x ∈ s, ∀ v, L x n v=∫ a, A x a n v ∂μ)
    (hA : ∀ n ≤ N, ∀ x ∈ s, ∀ v, Integrable (fun a => A x a n v) μ)
    (hquad : ∀ n < N, ∀ x ∈ s, ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᶠ h in 𝓝 (0:H), ∀ᵐ a ∂μ,
        ‖A (x+h) a n-A x a n-(A x a (n+1)).curryLeft h‖ ≤ bound a*‖h‖^2)
    (hlip : ∀ n ≤ N, ∀ x ∈ s, ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᶠ y in 𝓝 x, ∀ᵐ a ∂μ,
        ‖A y a n-A x a n‖ ≤ bound a*‖y-x‖) :
    ContDiffOn ℝ N f s := by
  exact (hasFTaylorSeriesUpToOn_of_weak_integral_estimates μ N hs f L A
    hzero hL hA hquad hlip).contDiffOn

end RadialPower

#print axioms RadialPower.hasFTaylorSeriesUpToOn_of_weak_integral_estimates
#print axioms RadialPower.contDiffOn_of_weak_integral_estimates
