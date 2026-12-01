import TransportTestingBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace RadialPower.Matching
open ReducedEquations ProjectedLinear Residual RadialShooting
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem cutoff_testing_weight_hasDerivAt {n : ℕ}
    {L : (Fin n → E) → ℝ} {L' : (Fin n → E) →L[ℝ] ℝ} {ξ : Fin n → E}
    (hL : HasFDerivAt L L' ξ) {χ : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hcut : ∀ r, 2*ρ ≤ r → χ r = 0) (i : Fin n) (j : Fin 2)
    (v : Fin n → E) (x W : E) (hW : ‖x-ξ i‖ < 3*ρ → W = v i) :
    HasDerivAt (fun t : ℝ => translationTestingWeight χ
      (Real.exp (-L (ξ+t • v))) ((ξ+t • v) i) j (x+t • W))
      ((L' v)*scaledTestingDilation χ (Real.exp (-L ξ)) (ξ i) j x) 0 := by
  by_cases hx : ‖x-ξ i‖ < 3*ρ
  · rw [hW hx]
    exact translated_testing_weight_hasDerivAt hL χ i j v x
  · have hx2 : 2*ρ < ‖x-ξ i‖ := by have hx3 := not_lt.mp hx; linarith
    have hc : Continuous (fun t : ℝ => ‖x+t • W-(ξ+t • v) i‖) := by fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝 0, 2*ρ < ‖x+t • W-(ξ+t • v) i‖ :=
      hc.continuousAt.eventually (eventually_gt_nhds (by simpa using hx2))
    have hzero : (L' v)*scaledTestingDilation χ (Real.exp (-L ξ)) (ξ i) j x = 0 := by
      simp only [scaledTestingDilation, hcut _ hx2.le, zero_mul, mul_zero]
    rw [hzero]
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [he] with t ht
    simp only [translationTestingWeight, hcut _ ht.le, zero_mul]

def configurationTransportVelocity {n : ℕ} (ζ : ℝ → ℝ) (ξ v : Fin n → E) (x : E) : E :=
  ∑ i, ζ ‖x-ξ i‖ • v i

/-- The literal disjoint transport cutoffs equal a core translation wherever
that core multiplier can be nonzero. No flow or derivative estimate is assumed. -/
theorem configurationTransportVelocity_on_core {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {ξ : Fin n → E} (hsep : ∀ i k, i ≠ k →
      Disjoint (ball (ξ i) (4*ρ)) (ball (ξ k) (4*ρ)))
    {ζ : ℝ → ℝ} (hone : ∀ r, 0 ≤ r → r ≤ 13*ρ/4 → ζ r = 1)
    (hcut : ∀ r, 7*ρ/2 ≤ r → ζ r = 0)
    (v : Fin n → E) (i : Fin n) {x : E} (hx : ‖x-ξ i‖ < 3*ρ) :
    configurationTransportVelocity ζ ξ v x = v i := by
  classical
  have hxi : x ∈ ball (ξ i) (4*ρ) := by rw [mem_ball, dist_eq_norm]; linarith
  have hz : ζ ‖x-ξ i‖ = 1 := hone _ (norm_nonneg _) (by linarith)
  unfold configurationTransportVelocity
  rw [Finset.sum_eq_single i]
  · rw [hz, one_smul]
  · intro k _hk hki
    have hnot : x ∉ ball (ξ k) (4*ρ) :=
      fun hxk => Set.disjoint_left.mp (hsep i k hki.symm) hxi hxk
    have hdist : 4*ρ ≤ ‖x-ξ k‖ := by
      simpa only [mem_ball, dist_eq_norm, not_lt] using hnot
    rw [hcut _ (by linarith), zero_smul]
  · simp

end RadialPower.Matching
