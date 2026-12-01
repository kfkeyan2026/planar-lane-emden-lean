import PaperGroundStateSecondVariation
import NonlinearPhysicalSecondDerivative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateIndex

/-- Differentiating a dominated scalar integral twice. All derivatives are
actual derivatives of the integrand on one fixed parameter neighbourhood. -/
theorem integral_second_variation
    {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (F D Q:ℝ→X→ℝ) {R:ℝ} (hR:0<R)
    (hF:∀t∈ball (0:ℝ) R,AEStronglyMeasurable (F t) μ)
    (hD:∀t∈ball (0:ℝ) R,AEStronglyMeasurable (D t) μ)
    (hQ:AEStronglyMeasurable (Q 0) μ)
    (hFi:∀t∈ball (0:ℝ) R,Integrable (F t) μ)
    (b₁ b₂:X→ℝ) (hb₁:Integrable b₁ μ) (hb₂:Integrable b₂ μ)
    (hbound₁:∀ᵐx∂μ,∀t∈ball (0:ℝ) R,‖D t x‖≤b₁ x)
    (hbound₂:∀ᵐx∂μ,∀t∈ball (0:ℝ) R,‖Q t x‖≤b₂ x)
    (hd₁:∀ᵐx∂μ,∀t∈ball (0:ℝ) R,HasDerivAt (fun t=>F t x) (D t x) t)
    (hd₂:∀ᵐx∂μ,∀t∈ball (0:ℝ) R,HasDerivAt (fun t=>D t x) (Q t x) t) :
    (∀ᶠt in 𝓝 (0:ℝ),HasDerivAt (fun t=>∫x,F t x∂μ) (∫x,D t x∂μ) t) ∧
      HasDerivAt (fun t=>∫x,D t x∂μ) (∫x,Q 0 x∂μ) 0 := by
  have h0: (0:ℝ)∈ball (0:ℝ) R:=mem_ball_self hR
  have hdi:Integrable (D 0) μ:=hb₁.mono' (hD 0 h0)
    (hbound₁.mono fun x hx=>hx 0 h0)
  have hsecond:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds (0:ℝ) hR)
    (eventually_nhds_iff.mpr ⟨ball 0 R,hD,isOpen_ball,h0⟩)
    hdi hQ hbound₂ hb₂ hd₂
  refine ⟨?_,hsecond.2⟩
  filter_upwards [ball_mem_nhds (0:ℝ) hR] with t ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_ball.mem_nhds ht)
    (eventually_nhds_iff.mpr ⟨ball 0 R,hF,isOpen_ball,ht⟩)
    (hFi t ht) (hD t ht) hbound₁ hb₁ hd₁).2

end PlanarArxiv.GroundStateIndex
