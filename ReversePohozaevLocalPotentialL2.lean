import ReversePohozaevPositiveLocalPotential
import PDEEnergyKernelInterface

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.ReversePohozaev
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem center_log_kernel_square_integrable :
    IntegrableOn (fun y:E=>(Real.log 4-Real.log ‖(0:E)-y‖)^2) (ball 0 2) := by
  have hi := (PlanarPDE.logarithmic_ball_translated (D:=4) (s:=2)
    (by norm_num) (by norm_num) (0:E)).1.mono_set
      (ball_subset_ball (by norm_num : (2:ℝ)≤4))
  have hi2 : IntegrableOn (fun y:E=>(Real.log (4/‖(0:E)-y‖))^2) (ball 0 2) := by
    simpa only [Real.rpow_two] using hi
  apply hi2.congr
  filter_upwards [(volume.restrict (ball (0:E) 2)).ae_ne (0:E)] with y hy
  rw [Real.log_div (by norm_num) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hy)))]

/-- A fixed-radius positive logarithmic potential at its center is
bounded by one plus the genuine local squared-source integral. -/
theorem positive_local_potential_center_l2_bound :
    ∃C:ℝ,0<C ∧ ∀f:E→ℝ,Continuous f →
      positiveLocalLogPotential f 2 0 ≤ C*(1+∫y in ball (0:E) 2,(f y)^2) := by
  let k := fun y:E=>Real.log 4-Real.log ‖(0:E)-y‖
  let K := ∫y in ball (0:E) 2,(k y)^2
  have hk : IntegrableOn (fun y=>(k y)^2) (ball (0:E) 2) :=
    center_log_kernel_square_integrable
  have hK : 0≤K := integral_nonneg (fun y=>sq_nonneg (k y))
  let C := (2*Real.pi)⁻¹*(K+1)
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro f hf
  have hfi : IntegrableOn f (ball (0:E) 2) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:E) 2)).mono_set ball_subset_closedBall
  have hfi2 : IntegrableOn (fun y=>(f y)^2) (ball (0:E) 2) :=
    ((hf.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E) 2)).mono_set ball_subset_closedBall
  have hlog := continuous_source_local_log_integrable hf 2 (0:E)
  have hfk : IntegrableOn (fun y=>f y*k y) (ball (0:E) 2) := by
    have hh := (hfi.mul_const (Real.log 4)).sub hlog
    change IntegrableOn (fun y=>f y*Real.log 4-f y*Real.log ‖(0:E)-y‖) (ball 0 2) at hh
    simpa only [k,mul_sub] using hh
  have hib : (∫y in ball (0:E) 2,f y*k y) ≤
      (∫y in ball (0:E) 2,(f y)^2)+K := by
    rw [←integral_add hfi2 hk]
    apply integral_mono_ae hfk (hfi2.add hk)
    exact ae_of_all _ fun y=>by
      change f y*k y≤(f y)^2+(k y)^2
      nlinarith [sq_nonneg (f y-k y),sq_nonneg (f y),sq_nonneg (k y)]
  have hJ : 0≤∫y in ball (0:E) 2,(f y)^2 := integral_nonneg (fun y=>sq_nonneg (f y))
  have hp : positiveLocalLogPotential f 2 0 =
      (2*Real.pi)⁻¹*(∫y in ball (0:E) 2,f y*k y) := by
    simp only [positiveLocalLogPotential,k,show (2:ℝ)*2=4 by norm_num]
  rw [hp]
  calc
    _ ≤ (2*Real.pi)⁻¹*((∫y in ball (0:E) 2,(f y)^2)+K) :=
      mul_le_mul_of_nonneg_left hib (by positivity)
    _ ≤ C*(1+∫y in ball (0:E) 2,(f y)^2) := by
      dsimp only [C]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith

end RadialPower.ReversePohozaev
