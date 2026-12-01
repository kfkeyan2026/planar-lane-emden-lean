import ProjectionHalfPlaneTestCutoff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem halfPlaneCutoff_integral_tendsto {f : E → ℝ}
    (hf : Integrable f (volume.restrict UpperHalfPlane)) :
    Tendsto (fun n : ℕ => ∫ x in UpperHalfPlane, halfPlaneCutoff n x * f x)
      atTop (𝓝 (∫ x in UpperHalfPlane, f x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
  · intro n
    exact (halfPlaneCutoff_contDiff n).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · exact hf.norm
  · intro n
    exact Eventually.of_forall fun x => by
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (halfPlaneCutoff_mem_Icc n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (halfPlaneCutoff_mem_Icc n x).2
  · filter_upwards [ae_restrict_mem upperHalfPlane_measurable] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [halfPlaneCutoff_eventually_one hx] with n hn
    rw [hn,one_mul]

theorem halfPlaneCutoff_normal_error_tendsto {f ψ : E → ℝ}
    (hf : LocallyIntegrable f (volume.restrict UpperHalfPlane))
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ UpperHalfPlane, |ψ x| ≤ C*x 1) :
    Tendsto (fun n : ℕ => ∫ x in UpperHalfPlane,
      f x * (fderiv ℝ (halfPlaneCutoff n) x (EuclideanSpace.single 1 1) * ψ x))
      atTop (𝓝 0) := by
  obtain ⟨K,hK,hder⟩ := transition_deriv_bound
  let bound : E → ℝ := fun x => (2*K*C)*‖(tsupport ψ).indicator f x‖
  have hfi : Integrable ((tsupport ψ).indicator f) (volume.restrict UpperHalfPlane) :=
    (integrable_indicator_iff hcψ.measurableSet).mpr (hf.integrableOn_isCompact hcψ)
  have hi : Integrable bound (volume.restrict UpperHalfPlane) := hfi.norm.const_mul _
  have hD (n : ℕ) : Continuous (fun x : E =>
      fderiv ℝ (halfPlaneCutoff n) x (EuclideanSpace.single 1 1)) :=
    ((halfPlaneCutoff_contDiff n).continuous_fderiv (by simp)).clm_apply continuous_const
  have ht := tendsto_integral_of_dominated_convergence bound
    (μ := volume.restrict UpperHalfPlane)
    (F := fun n x => f x * (fderiv ℝ (halfPlaneCutoff n) x (EuclideanSpace.single 1 1) * ψ x))
    (f := fun _ => (0 : ℝ))
    (fun n => hf.aestronglyMeasurable.mul ((hD n).mul hψ.continuous).aestronglyMeasurable)
    hi
  have hb : ∀ n, ∀ᵐ x ∂volume.restrict UpperHalfPlane,
      ‖f x * (fderiv ℝ (halfPlaneCutoff n) x (EuclideanSpace.single 1 1) * ψ x)‖ ≤ bound x := by
    intro n
    filter_upwards [ae_restrict_mem upperHalfPlane_measurable] with x hx
    by_cases hs : x ∈ tsupport ψ
    · dsimp [bound]
      rw [indicator_of_mem hs,abs_mul]
      exact (mul_le_mul_of_nonneg_left
        (halfPlaneCutoff_normal_product_bound hK hC hder hbound n hx) (abs_nonneg (f x))).trans_eq (mul_comm _ _)
    · rw [image_eq_zero_of_notMem_tsupport hs,mul_zero,mul_zero,norm_zero]
      dsimp [bound]
      positivity
  have hl : ∀ᵐ x ∂volume.restrict UpperHalfPlane,
      Tendsto (fun n : ℕ => f x * (fderiv ℝ (halfPlaneCutoff n) x (EuclideanSpace.single 1 1) * ψ x))
        atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem upperHalfPlane_measurable] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [halfPlaneCutoff_deriv_eventually_zero hx] with n hn
    simp only [hn,zero_apply,zero_mul,mul_zero]
  simpa only [integral_zero] using ht hb hl

end RadialPower.ProjectionBoundaryRegularity
