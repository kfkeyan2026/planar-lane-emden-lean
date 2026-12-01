import PaperIdentificationSourceErrorEnvelope

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse RadialPower
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual source accuracy in the supremum and absolute logarithmic
moment norms follows from the small centered radial error. The radial
source is integrated on the full plane, including its exterior tail. -/
theorem core_source_error_norm {m γ r:ℝ}
    (hγ:0≤γ) (hγ1:γ≤1) (hm:2 < m-γ) (hr:0<r) :
    ∃K>0,∀p δ C E H B:ℝ,1<p→0<δ→0≤C→0≤E→0≤H→0≤B→
      ∀a b h:Plane→ℝ,Continuous a → ContinuousOn b (closedBall (0:Plane) (r/δ))→
      (∀z,|truncatedMeanSlope p (r/δ) a b z|≤C*(1+‖z‖)^(-m))→
      (∀z,|h z|≤H*min (δ*‖z‖) 1)→
      (∀z∈ball (0:Plane) (r/δ),|b z-a z-h z|≤E*δ^γ*ell z)→
      (∀z,|powerSource p (a z)|≤B*(1+‖z‖)^(-m))→
      let F:=fun z=>(ball (0:Plane) (r/δ)).indicator (fun z=>powerSource p (b z)) z-powerSource p (a z)
      Integrable F ∧ Integrable (fun z=>(1+|Real.log ‖z‖|)*|F z|) ∧
      (∀z,|F z|≤K*(C*(E+H)+B*r^(-γ))*δ^γ) ∧
      (∫z,(1+|Real.log ‖z‖|)*|F z|)≤K*(C*(E+H)+B*r^(-γ))*δ^γ := by
  obtain ⟨K,hK,hbound⟩:=log_envelope_source_norm hm
  refine ⟨K,hK,?_⟩
  intro p δ C E H B hp hδ hC hE hH hB a b h ha hb hc hh he hg
  have hp0:0<p:=by linarith
  have hbpow:ContinuousOn (fun z=>powerSource p (b z)) (ball (0:Plane) (r/δ)):=
    ((powerSource_continuous hp0).comp_continuousOn hb).mono ball_subset_closedBall
  have hbp:AEStronglyMeasurable ((ball (0:Plane) (r/δ)).indicator (fun z=>powerSource p (b z))) volume:=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
      (hbpow.aestronglyMeasurable measurableSet_ball)
  have hF:AEStronglyMeasurable
      (fun z=>(ball (0:Plane) (r/δ)).indicator (fun z=>powerSource p (b z)) z-powerSource p (a z)) volume:=
    hbp.sub ((powerSource_continuous hp0).comp ha).aestronglyMeasurable
  have hd:=actual_core_source_error_envelope hp hγ hγ1 hr hδ hC hE hH hB a b h hc hh he hg
  have hout:=hbound ((C*(E+H)+B*r^(-γ))*δ^γ) (by positivity) _ hF hd
  simpa only [mul_assoc] using hout

end PlanarArxiv.Multicore
