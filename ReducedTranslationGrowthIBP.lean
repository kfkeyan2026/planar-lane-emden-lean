import ReducedTestingDerivativeMoment
import ReducedActualCorrectionIBP

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A true disk IBP estimate for a linearly growing error plus a uniform
remainder. Both derivative integrals are derived from the literal weight. -/
theorem translation_weight_linear_growth_uniform {χ : ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1)
    (hB : ∀ s,|χ s| ≤ 1) (hcut : ∀ s,2*ρ ≤ s → χ s=0) :
    ∃ C : ℝ,0 < C ∧ ∀ δ:ℝ,0 < δ → δ ≤ 1 → ∀ ξ:E,∀ l i:Fin 2,
      ∀ a b:ℝ,0 ≤ a → 0 ≤ b → ∀ w:E→ℝ,
      (∀ x∈closedBall ξ (3*ρ),ContDiffAt ℝ 1 w x) →
      (∀ x∈ball ξ (3*ρ),|w x| ≤ a*‖x-ξ‖+b) →
      |∫ x in ball ξ (3*ρ),translationTestingWeight χ δ ξ l x*coordinatePartial w i x| ≤
        C*(a+b/δ) := by
  obtain ⟨A,hA,hfirst⟩ := translationTestingWeight_derivative_firstMoment_uniform hχ hnear hB hcut
  obtain ⟨B,hBb,hzero⟩ := translationTestingWeight_derivative_L1_uniform hχ hnear hB hcut
  refine ⟨A+B,add_pos hA hBb,?_⟩
  intro δ hδ hδ1 ξ l i a b ha hb w hw hg
  let Q := translationTestingWeight χ δ ξ l
  have hQ : ∀ x∈closedBall ξ (3*ρ),ContDiffAt ℝ 1 Q x :=
    fun _ _ => (translationTestingWeight_contDiff hχ hnear δ ξ l).contDiffAt
  have hboundary (θ:ℝ) : Q (physicalCircle ξ (3*ρ) θ)=0 := by
    have hd := physicalCircle_radius ξ (show 0 ≤ 3*ρ by positivity) θ
    simp only [Q,translationTestingWeight,hd,hcut (3*ρ) (by linarith),zero_mul]
  have hibp := disk_weight_integration_by_parts (by positivity : 0 < 3*ρ) hQ hw hboundary i
  simp only [integral_closedBall_eq_ball_real] at hibp
  change |∫ x in ball ξ (3*ρ),Q x*coordinatePartial w i x| ≤ _
  rw [hibp,abs_neg]
  obtain ⟨hfirstI,hfirstB⟩ := hfirst δ hδ hδ1 ξ l i
  obtain ⟨hzeroI,hzeroB⟩ := hzero δ hδ hδ1 ξ l i
  have hwc : ContinuousOn w (closedBall ξ (3*ρ)) :=
    fun x hx => (hw x hx).continuousAt.continuousWithinAt
  have hI : IntegrableOn (fun x => coordinatePartial Q i x*w x) (ball ξ (3*ρ)) :=
    (((coordinatePartial_continuousOn hQ i).mul hwc).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  calc
    _ ≤ ∫ x in ball ξ (3*ρ),|coordinatePartial Q i x*w x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in ball ξ (3*ρ),a*(‖x-ξ‖ * |coordinatePartial Q i x|)+b*|coordinatePartial Q i x| := by
      apply integral_mono_ae hI.abs ((hfirstI.integrableOn.const_mul a).add (hzeroI.abs.integrableOn.const_mul b))
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [abs_mul]
      dsimp only [Pi.add_apply]
      have hh := mul_le_mul_of_nonneg_left (hg x hx) (abs_nonneg (coordinatePartial Q i x))
      change |coordinatePartial Q i x| * |w x| ≤ a*(‖x-ξ‖ * |coordinatePartial Q i x|)+b*|coordinatePartial Q i x|
      nlinarith
    _ = a*(∫ x in ball ξ (3*ρ),‖x-ξ‖ * |coordinatePartial Q i x|)+
        b*(∫ x in ball ξ (3*ρ),|coordinatePartial Q i x|) := by
      rw [integral_add (hfirstI.integrableOn.const_mul a) (hzeroI.abs.integrableOn.const_mul b)]
      simp only [integral_const_mul,Q]
    _ ≤ a*A+b*(B/δ) := add_le_add
      (mul_le_mul_of_nonneg_left (hfirstB _) ha) (mul_le_mul_of_nonneg_left (hzeroB _) hb)
    _ ≤ (A+B)*(a+b/δ) := by
      have h₁ := mul_nonneg hBb.le ha
      have h₂ := mul_nonneg hA.le (div_nonneg hb hδ.le)
      simp only [div_eq_mul_inv] at h₂ ⊢
      nlinarith

end RadialPower.ReducedEquations
