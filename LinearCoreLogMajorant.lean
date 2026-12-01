import LinearCoreLogPlane

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem core_log_majorant_tail {m:ℝ} (hm : 2 < m) :
    ∃C:ℝ,0<C ∧ ∀δ:ℝ,0<δ→∀ξ:E,∀ρ A:ℝ,0≤A→∀q:E→ℝ,
      ContinuousOn q (ball ξ ρ) →
      (∀x∈ball ξ ρ,0≤q x ∧ q x≤A*((1/δ^2)*(1+‖x-ξ‖/δ)^(-m))) →
      IntegrableOn (fun x=>(1+|Real.log (‖x-ξ‖/δ)|)*q x) (ball ξ ρ) ∧
      ∀R:ℝ,1≤R→
      (∫x in ball ξ ρ \ ball ξ (R*δ),(1+|Real.log (‖x-ξ‖/δ)|)*q x)≤
        A*C*R^(2-m)*(1+Real.log R) := by
  obtain ⟨C,hC,hT⟩:=core_log_physical_tail hm
  refine ⟨C,hC,?_⟩
  intro δ hδ ξ ρ A hA q hq hbound
  let W:=fun x:E=>(1/δ^2)*coreLogDensity m (‖x-ξ‖/δ)
  let g:=fun x:E=>(1+|Real.log (‖x-ξ‖/δ)|)*q x
  have hi:Integrable W := core_log_physical_integrable hm hδ ξ
  have hmLog:Measurable (fun x:E=>1+|Real.log (‖x-ξ‖/δ)|) :=
    measurable_const.add (Real.measurable_log.comp
      ((continuous_id.sub continuous_const).norm.div_const δ).measurable).abs
  have hg:AEStronglyMeasurable g (volume.restrict (ball ξ ρ)) :=
    hmLog.aestronglyMeasurable.mul (hq.aestronglyMeasurable measurableSet_ball)
  have hgb:∀x∈ball ξ ρ,0≤g x ∧ g x≤A*W x := by
    intro x hx
    refine ⟨mul_nonneg (by positivity) (hbound x hx).1,?_⟩
    calc
      _ ≤ (1+|Real.log (‖x-ξ‖/δ)|)*(A*((1/δ^2)*(1+‖x-ξ‖/δ)^(-m))) :=
        mul_le_mul_of_nonneg_left (hbound x hx).2 (by positivity)
      _ = _ := by dsimp [W,coreLogDensity]; ring
  have hgi:IntegrableOn g (ball ξ ρ) := by
    apply (hi.const_mul A).integrableOn.mono' hg
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hgb x hx).1]
    exact (hgb x hx).2
  refine ⟨hgi,?_⟩
  intro R hR
  let S:=ball ξ ρ \ ball ξ (R*δ)
  let T:={x:E|R*δ≤‖x-ξ‖}
  have hS:MeasurableSet S := measurableSet_ball.diff measurableSet_ball
  have hST:S⊆T := by
    intro x hx
    simpa only [T,mem_ofPred_eq,mem_ball,dist_eq_norm,not_lt] using hx.2
  have hWS:IntegrableOn W S := hi.integrableOn
  have hgS:IntegrableOn g S := hgi.mono_set sdiff_subset
  have hcomp:(∫x in S,g x)≤A*(∫x in S,W x) := by
    rw [←integral_const_mul]
    apply integral_mono_ae hgS (hWS.const_mul A)
    filter_upwards [ae_restrict_mem hS] with x hx
    exact (hgb x hx.1).2
  have hWT:(∫x in S,W x)≤∫x in T,W x :=
    setIntegral_mono_set hi.integrableOn (ae_of_all _ (fun x=>by
      dsimp [W]; exact mul_nonneg (by positivity)
        (core_log_density_nonneg m (div_nonneg (norm_nonneg _) hδ.le))))
      (ae_of_all _ hST)
  calc
    _ ≤ A*(∫x in S,W x) := hcomp
    _ ≤ A*(∫x in T,W x) := mul_le_mul_of_nonneg_left hWT hA
    _ ≤ A*(C*R^(2-m)*(1+Real.log R)) := mul_le_mul_of_nonneg_left (hT δ hδ ξ R hR).2 hA
    _ = _ := by ring

end RadialPower.ProjectedLinear
