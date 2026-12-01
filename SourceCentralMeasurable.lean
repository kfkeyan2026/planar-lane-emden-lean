import SourceCentralJets
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Local pointwise differentiability preserves measurability of a parameter
derivative, using scalar difference quotients. -/
theorem aestronglyMeasurable_deriv_of_local {F : α → ℝ → ℝ} {a : ℝ}
    (hm : ∀ᶠ t in 𝓝 a, AEStronglyMeasurable (fun r => F r t) μ)
    (hd : ∀ r, DifferentiableAt ℝ (F r) a) :
    AEStronglyMeasurable (fun r => deriv (F r) a) μ := by
  classical
  have hma : AEStronglyMeasurable (fun r => F r a) μ := hm.self_of_nhds
  let Q : ℝ → α → ℝ := fun h =>
    if hh : AEStronglyMeasurable (fun r => F r (a+h)) μ
      then fun r => h⁻¹ • (F r (a+h)-F r a) else fun _ => 0
  have hQ (h : ℝ) : AEStronglyMeasurable (Q h) μ := by
    dsimp only [Q]
    split_ifs with hh
    · exact (hh.sub hma).const_smul (h⁻¹ : ℝ)
    · exact aestronglyMeasurable_const
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ)) hQ
  apply Eventually.of_forall
  intro r
  have hh : ∀ᶠ h in 𝓝 (0:ℝ), AEStronglyMeasurable (fun r => F r (a+h)) μ := by
    exact (show Tendsto (fun h : ℝ => a+h) (𝓝 0) (𝓝 a) by
      simpa using (tendsto_const_nhds.add tendsto_id :
        Tendsto (fun h : ℝ => a+h) (𝓝 0) (𝓝 (a+0)))).eventually hm
  apply ((hd r).hasDerivAt.tendsto_slope_zero).congr'
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with h hh
  simp only [Q,dif_pos hh]

theorem aestronglyMeasurable_iteratedDeriv_two_of_local {F : α → ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) {a : ℝ} (ha : a ∈ U)
    (hm : ∀ t ∈ U, AEStronglyMeasurable (fun r => F r t) μ)
    (hc : ∀ t ∈ U, ∀ r, ContDiffAt ℝ 2 (F r) t) :
    AEStronglyMeasurable (fun r => iteratedDeriv 2 (F r) a) μ := by
  have hm1 (t : ℝ) (ht : t ∈ U) :
      AEStronglyMeasurable (fun r => deriv (F r) t) μ := by
    apply aestronglyMeasurable_deriv_of_local
    · filter_upwards [hU.mem_nhds ht] with x hx
      exact hm x hx
    · intro r
      exact (hc t ht r).differentiableAt (by norm_num)
  have hh : AEStronglyMeasurable (fun r => deriv (deriv (F r)) a) μ := by
    apply aestronglyMeasurable_deriv_of_local
    · filter_upwards [hU.mem_nhds ha] with t ht
      exact hm1 t ht
    · intro r
      have hd : ContDiffAt ℝ 1 (deriv (F r)) a :=
        ((hc a ha r).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      exact hd.differentiableAt (by norm_num)
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hh

end RadialPower

#print axioms RadialPower.aestronglyMeasurable_deriv_of_local
#print axioms RadialPower.aestronglyMeasurable_iteratedDeriv_two_of_local
