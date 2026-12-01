import GreenQuotientPotentialNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal
namespace PlanarPDE.CommonConcentration
open GreenQuotient

/-- The actual positive logarithmic kernel has a uniform bound away from its
pole, including when the separation exceeds the kernel radius. -/
theorem logKernel_le_away {D ρ : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    {z : Plane} (hz : ρ ≤ ‖z‖) :
    logKernel D z ≤ max (Real.log (D/ρ)) 0 / (2*Real.pi) := by
  rw [logKernel_eq_positive_part hD]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply max_le_max_right
  apply Real.log_le_log (div_pos hD (hρ.trans_le hz))
  exact div_le_div_of_nonneg_left hD.le hρ hz

/-- Two concentric balls give the genuine separation used in the local
near/far source decomposition. -/
theorem separated_small_ball_kernel_bound {D ρ : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    {c x y : Plane} (hx : x ∈ ball c ρ) (hy : y ∉ ball c (2*ρ)) :
    logKernel D (x-y) ≤ max (Real.log (D/ρ)) 0 / (2*Real.pi) := by
  apply logKernel_le_away hD hρ
  have hxy := dist_triangle y x c
  have hyc : 2*ρ ≤ dist y c := le_of_not_gt hy
  have hxc : dist x c < ρ := hx
  rw [dist_comm y x,dist_eq_norm x y] at hxy
  linarith

/-- Actual integral decomposition: the far contribution is controlled by
the source mass, while the near part retains its literal convolution. -/
theorem logarithmic_potential_split_le {Ω A : Set Plane}
    (hΩ : MeasurableSet Ω) (hA : MeasurableSet A)
    {D ρ : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    {f : Plane → ℝ} (hf : IntegrableOn f Ω) (hf0 : ∀ y ∈ Ω, 0 ≤ f y)
    {x : Plane} (hfar : ∀ y ∈ Ω \ A, ρ ≤ ‖x-y‖)
    (hk : IntegrableOn (fun y => f y*logKernel D (x-y)) Ω) :
    (∫ y in Ω, f y*logKernel D (x-y)) ≤
      (∫ y, (Ω ∩ A).indicator f y*logKernel D (x-y)) +
        (max (Real.log (D/ρ)) 0 / (2*Real.pi)) * (∫ y in Ω, f y) := by
  let b := max (Real.log (D/ρ)) 0 / (2*Real.pi)
  have hb : 0 ≤ b := div_nonneg (le_max_right _ _) (by positivity)
  have hnear : (∫ y, (Ω ∩ A).indicator f y*logKernel D (x-y)) =
      ∫ y in Ω ∩ A, f y*logKernel D (x-y) := by
    rw [← integral_indicator (hΩ.inter hA)]
    congr 1
    ext y
    by_cases hy : y ∈ Ω ∩ A
    · simp only [indicator_of_mem hy]
    · simp only [indicator_of_notMem hy,zero_mul]
  have hfarle : (∫ y in Ω \ A, f y*logKernel D (x-y)) ≤ b*(∫ y in Ω, f y) := by
    calc
      _ ≤ ∫ y in Ω \ A, b*f y := by
        apply setIntegral_mono_on (hk.mono_set sdiff_subset)
          ((hf.mono_set sdiff_subset).const_mul b) (hΩ.diff hA)
        intro y hy
        exact (mul_le_mul_of_nonneg_left (logKernel_le_away hD hρ (hfar y hy))
          (hf0 y hy.1)).trans_eq (mul_comm _ _)
      _ = b*(∫ y in Ω \ A, f y) := integral_const_mul _ _
      _ ≤ b*(∫ y in Ω, f y) := by
        apply mul_le_mul_of_nonneg_left _ hb
        apply setIntegral_mono_set hf
        · filter_upwards [ae_restrict_mem hΩ] with y hy
          exact hf0 y hy
        · exact Eventually.of_forall (fun _ hy => hy.1)
  rw [hnear,← integral_inter_add_sdiff hA hk]
  linarith [hfarle]

end PlanarPDE.CommonConcentration
