import KnownEntireActualLogAsymptotics

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.KnownEntire
open RadialPower.ReversePohozaev

theorem tendsto_atBot_of_log_correction {u : Plane → ℝ} {a c : ℝ}
    (ha : 0<a) (hu : Tendsto (fun x : Plane=>u x+a*Real.log (1+‖x‖))
      (cocompact Plane) (𝓝 c)) : Tendsto u (cocompact Plane) atBot := by
  have ht : Tendsto (fun x : Plane=>1+‖x‖) (cocompact Plane) atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_norm_cocompact_atTop
  have hl := (Real.tendsto_log_atTop.comp ht).const_mul_atTop ha
  refine tendsto_atBot.2 fun M=>?_ 
  filter_upwards [hu.eventually (gt_mem_nhds (by linarith : c<c+1)),
    hl.eventually_ge_atTop (c+1-M)] with x hx hy
  change c+1-M≤a*Real.log (1+‖x‖) at hy
  linarith

theorem actual_entire_pair_negative_infinity_and_maximum {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv : ∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hiu : Integrable (fun x=>Real.exp (u x)))
    (hiv : Integrable (fun x=>Real.exp (v x))) :
    Tendsto u (cocompact Plane) atBot ∧ Tendsto v (cocompact Plane) atBot ∧
      (∃x₀:Plane,IsMaxOn u univ x₀) ∧ (∃y₀:Plane,IsMaxOn v univ y₀) := by
  obtain ⟨cu,cv,hcu,hcv⟩ := actual_finite_mass_entire_pair_log_asymptotics hu hv hpu hpv hiu hiv
  obtain ⟨hma,hmb⟩ := actual_entire_exponential_masses_gt_two hu hv hpu hpv hiu hiv
  have htu := tendsto_atBot_of_log_correction (by linarith : 0<(∫y,Real.exp (v y))/(2*Real.pi)) hcu
  have htv := tendsto_atBot_of_log_correction (by linarith : 0<(∫y,Real.exp (u y))/(2*Real.pi)) hcv
  refine ⟨htu,htv,?_,?_⟩
  · obtain ⟨x,hx,hm⟩ := hu.continuous.continuousOn.exists_isMaxOn' isClosed_univ (mem_univ (0:Plane))
      ((htu.eventually_le_atBot (u 0)).filter_mono inf_le_left)
    exact ⟨x,hm⟩
  · obtain ⟨x,hx,hm⟩ := hv.continuous.continuousOn.exists_isMaxOn' isClosed_univ (mem_univ (0:Plane))
      ((htv.eventually_le_atBot (v 0)).filter_mono inf_le_left)
    exact ⟨x,hm⟩

end PlanarPDE.KnownEntire
