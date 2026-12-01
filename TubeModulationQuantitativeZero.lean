import TubeModulationContraction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric
namespace RadialPower.TubeModulation

/-- The original scaled modulation radius M*d, including d=0, is obtained
from a genuine derivative error and the actual residual at the base center. -/
theorem scaled_modulation_zero_of_derivative_error
    {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (F:X→X) (L:X≃L[ℝ]X) {p d M B C₀ C₁ e:ℝ}
    (hp:0≤p) (hd:0≤d) (hM:0≤M) (hB:0≤B) (hC₁:0≤C₁)
    (hL:‖L.symm.toContinuousLinearMap‖≤B)
    (hbase:‖F 0‖≤C₀*d) (hsize:2*B*C₀≤M)
    (hbudget:B*(e+C₁*p*(1+M)*d)≤1/2)
    (hF:∀x,‖x‖≤M*d→DifferentiableAt ℝ F x)
    (hD:∀x,‖x‖≤M*d→‖fderiv ℝ F x-L.toContinuousLinearMap‖≤e+C₁*p*(d+‖x‖)) :
    ∃x:X,‖x‖≤M*d ∧F x=0 ∧‖x‖≤2*B*C₀*d ∧
      ∀y:X,‖y‖≤M*d→F y=0→y=x := by
  have hbase':‖L.symm (F 0)‖≤B*C₀*d:=by
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖*‖F 0‖:=L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ B*(C₀*d):=mul_le_mul hL hbase (norm_nonneg _) hB
      _ = _:=by ring
  have hnorm:∀x∈closedBall (0:X) (M*d),
      ‖ContinuousLinearMap.id ℝ X-L.symm.toContinuousLinearMap.comp (fderiv ℝ F x)‖≤(1/2:ℝ):=by
    intro x hx
    have hxr:‖x‖≤M*d:=by simpa only [mem_closedBall,dist_zero_right] using hx
    have hid:ContinuousLinearMap.id ℝ X-L.symm.toContinuousLinearMap.comp (fderiv ℝ F x)=
        -(L.symm.toContinuousLinearMap.comp (fderiv ℝ F x-L.toContinuousLinearMap)):=by
      ext y
      change y-L.symm (fderiv ℝ F x y)= -(L.symm (fderiv ℝ F x y-L y))
      rw [map_sub,L.symm_apply_apply]
      abel
    rw [hid,norm_neg]
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖*‖fderiv ℝ F x-L.toContinuousLinearMap‖:=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B*(e+C₁*p*(d+‖x‖)):=mul_le_mul hL (hD x hxr) (norm_nonneg _) hB
      _ ≤ B*(e+C₁*p*(1+M)*d):=by
        apply mul_le_mul_of_nonneg_left _ hB
        have hh:=mul_le_mul_of_nonneg_left (add_le_add_left hxr d) (mul_nonneg hC₁ hp)
        nlinarith
      _ ≤ _:=hbudget
  obtain ⟨x,hxr,hFx,hquant,hunique⟩:=exists_unique_zero_of_small_normalized_derivative F L
    (mul_nonneg hM hd) (fun x hx=>hF x (by simpa only [mem_closedBall,dist_zero_right] using hx))
    (by have hh:=mul_le_mul_of_nonneg_right hsize hd; linarith) hnorm
  refine ⟨x,hxr,hFx,?_,hunique⟩
  nlinarith

end RadialPower.TubeModulation
