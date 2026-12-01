import LinearPlaneHilbertIntegrable
import LinearHilbertFourierMultiplier
import LinearPlaneFourierRotation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology FourierTransform
namespace RadialPower.ProjectedLinear
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- Genuine Fubini for the explicit Euclidean plane Fourier kernel. -/
theorem actualPlaneFourier_eq_iterated {f : ℝ × ℝ → ℂ} (hf : Integrable f μ)
    (ξ : ℝ × ℝ) :
    actualPlaneFourier f ξ = ∫ a : ℝ,
      Complex.exp (((-2*Real.pi*a*ξ.1 : ℝ) : ℂ)*Complex.I)*
        𝓕 (fun t : ℝ => f (a,t)) ξ.2 := by
  have hi := actualPlaneFourier_integrable hf ξ
  unfold actualPlaneFourier
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [] with a
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- For compact C1 data with actual zero mass on each slice, the planar
slice operator has the correct Fourier multiplier and is genuinely L1. -/
theorem sliceHilbert_actualPlaneFourier {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hz : ∀ a : ℝ, (∫ t : ℝ, f (a,t)) = 0) (ξ : ℝ × ℝ) :
    Integrable (sliceHilbert f) μ ∧
      actualPlaneFourier (fun z => (sliceHilbert f z : ℂ)) ξ =
        (if ξ.2 ≤ 0 then -Complex.I else Complex.I)*
          actualPlaneFourier (fun z => (f z : ℂ)) ξ := by
  have hi := sliceHilbert_zero_mean_integrable hf hfc hz
  refine ⟨hi,?_⟩
  have hif : Integrable f μ := hf.continuous.integrable_of_hasCompactSupport hfc
  rw [actualPlaneFourier_eq_iterated (f := fun z => (sliceHilbert f z : ℂ)) hi.ofReal,
    actualPlaneFourier_eq_iterated (f := fun z => (f z : ℂ)) hif.ofReal,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with a
  have he := (hilbertTransform_fourier_multiplier
    (hf.comp (contDiff_const.prodMk contDiff_id)) (compactSupport_real_slice hfc a) (hz a) ξ.2).2
  simp only [Function.comp_def,id_eq] at he
  change _ * 𝓕 (fun t : ℝ => (hilbertTransform (fun t : ℝ => f (a,t)) t : ℂ)) ξ.2 = _
  rw [he]
  ring

end RadialPower.ProjectedLinear
