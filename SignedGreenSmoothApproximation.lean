import SignedGreenMollifierFourJets
import SignedGreenMollifierFirstDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ContDiff Convolution

namespace RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

def mollified (N : E → ℝ) (ε : ℝ) (x : E) : ℝ :=
  ∫ y : E, N (x-y)*scaledKernel (unitMollifierBump.normed volume) ε y

theorem mollified_contDiff {N : E → ℝ} (hN : Continuous N) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (mollified N ε) := by
  have hi : LocallyIntegrable N volume := hN.locallyIntegrable
  have hh := (scaledKernel_hasCompactSupport (unitMollifierBump.normed volume) hε
    unitMollifierBump.hasCompactSupport_normed).contDiff_convolution_left (n := ⊤)
      (ContinuousLinearMap.mul ℝ ℝ)
      (scaledKernel_contDiff _ unitMollifierBump.contDiff_normed) hi
  change ContDiff ℝ ∞ (fun x : E => ∫ y : E,
    scaledKernel (unitMollifierBump.normed volume) ε y * N (x-y)) at hh
  have he : (fun x : E => ∫ y : E,
      scaledKernel (unitMollifierBump.normed volume) ε y * N (x-y)) = mollified N ε := by
    funext x
    simp only [mollified,mul_comm]
  rw [he] at hh
  exact hh

private theorem approximation_ball_subset {R ε : ℝ} (hε : ε ≤ 1)
    {x y : E} (hx : ‖x‖ ≤ R) (hy : y ∈ closedBall x ε) :
    y ∈ closedBall (0 : E) (R+1) := by
  rw [mem_closedBall_zero_iff]
  have hdist := mem_closedBall_iff_norm.mp hy
  calc
    ‖y‖ = ‖y-x+x‖ := by rw [sub_add_cancel]
    _ ≤ ‖y-x‖+‖x‖ := norm_add_le _ _
    _ ≤ R+1 := by linarith

/-- Both the actual function and its actual first derivative are approximated
uniformly on a fixed ball, with the genuine Holder smoothing rates. -/
theorem mollified_C1_error {N : E → ℝ} (hN : ContDiff ℝ 1 N)
    {R ε H α : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hh : ∀ y ∈ closedBall (0 : E) (R+1), ∀ z ∈ closedBall (0 : E) (R+1),
      ‖fderiv ℝ N y-fderiv ℝ N z‖ ≤ H*‖y-z‖^α)
    {x : E} (hx : ‖x‖ ≤ R) :
    |mollified N ε x-N x| ≤ H*ε^α*ε ∧
      ‖fderiv ℝ (mollified N ε) x-fderiv ℝ N x‖ ≤ H*ε^α := by
  have hl : ∀ y ∈ closedBall x ε, ∀ z ∈ closedBall x ε,
      ‖fderiv ℝ N y-fderiv ℝ N z‖ ≤ H*‖y-z‖^α :=
    fun y hy z hz => hh y (approximation_ball_subset hε1 hx hy)
      z (approximation_ball_subset hε1 hx hz)
  refine ⟨?_,mollifier_first_derivative_error hN hε hH hα x hl⟩
  simpa only [mollified,mul_comm] using mollifier_value_error hN hε hH hα x hl

theorem mollified_four_jets :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : E → ℝ), ContDiff ℝ 1 N →
      ∀ R ε B H α : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ B → 0 ≤ H → 0 ≤ α → α ≤ 1 →
      (∀ y, |N y| ≤ B) →
      (∀ y ∈ closedBall (0 : E) (R+1), ∀ z ∈ closedBall (0 : E) (R+1),
        ‖fderiv ℝ N y-fderiv ℝ N z‖ ≤ H*‖y-z‖^α) →
      ∀ x : E, ‖x‖ ≤ R → ∀ j : ℕ, j ≤ 4 →
      ‖iteratedFDeriv ℝ j (mollified N ε) x‖ ≤ C*(B+H)*ε^α*ε⁻¹^3 := by
  obtain ⟨C,hC,hCb⟩ := mollifier_four_jet_bound
  refine ⟨C,hC,fun N hN R ε B H α hε hε1 hB hH hα hα1 hNb hh x hx j hj => ?_⟩
  exact hCb N hN ε B H α hε hε1 hB hH hα hα1 hNb x
    (fun y hy z hz => hh y (approximation_ball_subset hε1 hx hy)
      z (approximation_ball_subset hε1 hx hz)) j hj

end RadialPower.SignedGreen
