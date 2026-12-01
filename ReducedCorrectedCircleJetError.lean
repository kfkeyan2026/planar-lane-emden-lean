import ReducedJointSumCircle

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal corrected field inherits genuine circle C1 and the sum
of the background and correction errors. Spatial differentiability and
gradient addition are derived from the two actual physical joint germs. -/
theorem actual_corrected_circle_jet_error {X:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ξ:X→E) (R:ℝ) (PU PV φ ψ:X→E→ℝ) (t:X) (θ:ℝ)
    (hξ:ContDiffAt ℝ 1 ξ t)
    (hB:ContDiffAt ℝ 1 (physicalFullField PU PV) (t,ξ t+R • circleNormal θ))
    (hC:ContDiffAt ℝ 1 (physicalFullField φ ψ) (t,ξ t+R • circleNormal θ))
    (p:ℝ) (L:ForceCircleJet) (DL:X→L[ℝ]ForceCircleJet) (δB δC:ℝ) :
    let B:X×ℝ→ForceCircleJet:=fun z=>actualForceCircleJet ξ R PU PV z.1 z.2
    let C:X×ℝ→ForceCircleJet:=fun z=>actualForceCircleJet ξ R φ ψ z.1 z.2
    let F:X×ℝ→ForceCircleJet:=fun z=>actualForceCircleJet ξ R
      (fun s x=>PU s x+φ s x) (fun s x=>PV s x+ψ s x) z.1 z.2
    ‖p • B (t,θ)-L‖≤δB →
    ‖p • movingParameterDerivative B (t,θ)-DL‖≤δB →
    ‖p • C (t,θ)‖+‖p • movingParameterDerivative C (t,θ)‖≤δC →
    ContDiffAt ℝ 1 F (t,θ) ∧
      HasFDerivAt (fun s=>F (s,θ)) (movingParameterDerivative F (t,θ)) t ∧
      F (t,θ)=B (t,θ)+C (t,θ) ∧
      movingParameterDerivative F (t,θ)=
        movingParameterDerivative B (t,θ)+movingParameterDerivative C (t,θ) ∧
      ‖p • F (t,θ)-L‖≤δB+δC ∧
      ‖p • movingParameterDerivative F (t,θ)-DL‖≤δB+δC := by
  intro B C F hb hd hc
  have hsum:=actualForceCircleJet_sum_of_physical_joint ξ R PU PV φ ψ t θ hξ hB hC
  change ContDiffAt ℝ 1 F (t,θ) ∧ HasFDerivAt (fun s=>F (s,θ))
    (movingParameterDerivative B (t,θ)+movingParameterDerivative C (t,θ)) t at hsum
  have hline:HasFDerivAt (fun s:X=>(s,θ)) (ContinuousLinearMap.inl ℝ X ℝ) t:=by
    simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inl ℝ X ℝ).hasFDerivAt (x:=t)).add_const ((0:X),θ)
  have hdFull:DifferentiableAt ℝ F (t,θ):=hsum.1.differentiableAt (by norm_num)
  have hDF:HasFDerivAt (fun s=>F (s,θ)) (movingParameterDerivative F (t,θ)) t:=by
    simpa only [Function.comp_def,movingParameterDerivative] using hdFull.hasFDerivAt.comp t hline
  have heD:=hDF.unique hsum.2
  have hbs:=(physical_joint_implies_spatial_germ PU PV (t,ξ t+R • circleNormal θ) hB).self_of_nhds
  have hcs:=(physical_joint_implies_spatial_germ φ ψ (t,ξ t+R • circleNormal θ) hC).self_of_nhds
  have he:F (t,θ)=B (t,θ)+C (t,θ):=
    actualForceCircleJet_add ξ R PU PV φ ψ t θ hbs.1 hbs.2 hcs.1 hcs.2
  have hcv:‖p • C (t,θ)‖≤δC:=by linarith [norm_nonneg (p • movingParameterDerivative C (t,θ))]
  have hcd:‖p • movingParameterDerivative C (t,θ)‖≤δC:=by linarith [norm_nonneg (p • C (t,θ))]
  refine ⟨hsum.1,hDF,he,heD,?_,?_⟩
  · calc
      ‖p • F (t,θ)-L‖ = ‖(p • B (t,θ)-L)+p • C (t,θ)‖ := by rw [he,smul_add]; congr 1; abel
      _ ≤ ‖p • B (t,θ)-L‖+‖p • C (t,θ)‖ := norm_add_le _ _
      _ ≤ δB+δC := add_le_add hb hcv
  · calc
      ‖p • movingParameterDerivative F (t,θ)-DL‖ =
          ‖(p • movingParameterDerivative B (t,θ)-DL)+p • movingParameterDerivative C (t,θ)‖ := by
        rw [heD,smul_add]
        congr 1
        abel
      _ ≤ ‖p • movingParameterDerivative B (t,θ)-DL‖+
          ‖p • movingParameterDerivative C (t,θ)‖ := norm_add_le _ _
      _ ≤ δB+δC := add_le_add hd hcd

end RadialPower.ReducedEquations
