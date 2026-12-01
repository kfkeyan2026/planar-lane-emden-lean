import TubeModulationUniformBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric
namespace RadialPower.TubeModulation

/-- A fixed positive scaled neighbourhood works even when the discrepancy
is zero. The displacement bound still shrinks with the actual discrepancy. -/
theorem modulation_zero_unique_positive_radius
    {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (F:X→X) (L:X≃L[ℝ]X) {p d M r₀ B C₀ C₁ e:ℝ}
    (hp:0<p) (hd:0≤d) (hM:0<M) (hr:0<r₀)
    (hB:0≤B) (hC₀:0≤C₀) (hC₁:0≤C₁)
    (hdsmall:d≤r₀/p) (hL:‖L.symm.toContinuousLinearMap‖≤B)
    (hbase:‖F 0‖≤C₀*d) (hsize:2*B*C₀≤M)
    (hbudget:B*(e+C₁*(1+M)*r₀)≤1/2)
    (hF:∀x,‖x‖≤M*r₀/p→DifferentiableAt ℝ F x)
    (hD:∀x,‖x‖≤M*r₀/p→
      ‖fderiv ℝ F x-L.toContinuousLinearMap‖≤e+C₁*p*(d+‖x‖)) :
    0<M*r₀/p ∧ ∃x:X,‖x‖≤M*d ∧ F x=0 ∧ ‖x‖≤2*B*C₀*d ∧
      ∀y:X,‖y‖≤M*r₀/p→F y=0→y=x := by
  have hpd:p*d≤r₀:=by nlinarith [(le_div_iff₀ hp).mp hdsmall]
  have hbase':‖L.symm (F 0)‖≤B*C₀*d:=by
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖*‖F 0‖:=L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ B*(C₀*d):=mul_le_mul hL hbase (norm_nonneg _) hB
      _ = _:=by ring
  have hbr:‖L.symm (F 0)‖≤(M*r₀/p)/2:=by
    have hh:=mul_le_mul_of_nonneg_left hdsmall (show 0≤B*C₀ by positivity)
    have hh':=mul_le_mul_of_nonneg_right hsize (show 0≤r₀/p by positivity)
    calc
      _ ≤ B*C₀*d:=hbase'
      _ ≤ B*C₀*(r₀/p):=hh
      _ ≤ (M*(r₀/p))/2:=by nlinarith
      _ = (M*r₀/p)/2:=by ring
  have hnorm:∀x∈closedBall (0:X) (M*r₀/p),
      ‖ContinuousLinearMap.id ℝ X-L.symm.toContinuousLinearMap.comp (fderiv ℝ F x)‖≤(1/2:ℝ):=by
    intro x hx
    have hxr:‖x‖≤M*r₀/p:=by simpa only [mem_closedBall,dist_zero_right] using hx
    have hpx:p*‖x‖≤M*r₀:=by nlinarith [(le_div_iff₀ hp).mp hxr]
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
      _ ≤ B*(e+C₁*(1+M)*r₀):=by
        apply mul_le_mul_of_nonneg_left _ hB
        have hh:=mul_le_mul_of_nonneg_left (add_le_add hpd hpx) hC₁
        nlinarith
      _ ≤ _:=hbudget
  have hR:0<M*r₀/p:=by positivity
  obtain ⟨x,_hxr,hFx,hquant,hunique⟩:=exists_unique_zero_of_small_normalized_derivative F L
    hR.le (fun x hx=>hF x (by simpa only [mem_closedBall,dist_zero_right] using hx)) hbr hnorm
  have hsmall:‖x‖≤2*B*C₀*d:=by nlinarith
  refine ⟨hR,x,?_,hFx,hsmall,hunique⟩
  exact hsmall.trans (by nlinarith [mul_le_mul_of_nonneg_right hsize hd])

end RadialPower.TubeModulation
