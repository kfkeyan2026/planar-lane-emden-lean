import LinearCoreLogPlane
import LinearTestingWeightIntegrals

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace RadialPower.ProjectedLinear
open Residual
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine logarithmic integrability of the literal translation test
weight, uniformly in every positive scale, center and component. -/
theorem translationTestingWeight_log_integrable_bound {χ:ℝ→ℝ}
    (hχ:Continuous χ) {B:ℝ} (hB:∀r,|χ r|≤B) :
    ∃C:ℝ,0<C ∧ ∀δ:ℝ,0<δ→∀ξ:E,∀j:Fin 2,
      Integrable (fun x:E=>|Real.log (‖x-ξ‖/δ)| *|translationTestingWeight χ δ ξ j x|) ∧
      (∫x:E,|Real.log (‖x-ξ‖/δ)| *|translationTestingWeight χ δ ξ j x|)≤C ∧
      ∀r:ℝ,(∫x in ball ξ r,|Real.log (‖x-ξ‖/δ)| *|translationTestingWeight χ δ ξ j x|)≤C := by
  have hB0:0≤B := (abs_nonneg _).trans (hB 0)
  refine ⟨256*B*coreLogMass 3+1,by nlinarith [core_log_mass_nonneg 3],?_⟩
  intro δ hδ ξ j
  let F:=fun x:E=>|Real.log (‖x-ξ‖/δ)| *|translationTestingWeight χ δ ξ j x|
  let W:=fun x:E=>(1/δ^2)*coreLogDensity 3 (‖x-ξ‖/δ)
  have hi:Integrable W := core_log_physical_integrable (by norm_num) hδ ξ
  have hm:Measurable F :=
    (Real.measurable_log.comp ((continuous_id.sub continuous_const).norm.div_const δ).measurable).abs.mul
      (translationTestingWeight_continuous hχ δ ξ j).measurable.abs
  have hb:∀x:E,F x≤(256*B)*W x := by
    intro x
    have hh:=translationTestingWeight_bound hB (σ:=1) (by norm_num) hδ ξ x j
    have he:scaledBubbleWeight 1 δ ξ x=(1/δ^2)*(1+‖x-ξ‖/δ)^(-(3:ℝ)) := by
      rw [Real.rpow_neg (by positivity : 0≤1+‖x-ξ‖/δ)]
      dsimp [scaledBubbleWeight]
      norm_num only [show (2:ℝ)+1=3 by norm_num]
      ring
    rw [he] at hh
    have hn:0≤(256*B)*((1/δ^2)*(1+‖x-ξ‖/δ)^(-(3:ℝ))) := by positivity
    calc
      _ ≤ |Real.log (‖x-ξ‖/δ)| *((256*B)*((1/δ^2)*(1+‖x-ξ‖/δ)^(-(3:ℝ)))) :=
        mul_le_mul_of_nonneg_left hh (abs_nonneg _)
      _ ≤ (1+|Real.log (‖x-ξ‖/δ)|)*((256*B)*((1/δ^2)*(1+‖x-ξ‖/δ)^(-(3:ℝ)))) :=
        mul_le_mul_of_nonneg_right (by linarith) hn
      _ = _ := by dsimp [W,coreLogDensity]; ring
  have hF:Integrable F := (hi.const_mul (256*B)).mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [F]; positivity)]
      exact hb x))
  have hbI:(∫x:E,F x)≤256*B*coreLogMass 3 := by
    have hh:=integral_mono_ae hF (hi.const_mul (256*B)) (ae_of_all _ hb)
    simpa only [integral_const_mul,W,core_log_physical_integral 3 hδ ξ] using hh
  refine ⟨hF,by linarith,?_⟩
  intro r
  exact (setIntegral_le_integral hF (ae_of_all _ (fun x=>by dsimp [F]; positivity))).trans (by linarith)

end RadialPower.ProjectedLinear
