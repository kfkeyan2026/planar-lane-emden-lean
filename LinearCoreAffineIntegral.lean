import LinearCoreLogMoment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem affine_core_mem_iff {δ:ℝ} (hd:0<δ) (ξ y:E) (ρ:ℝ) :
    ξ+δ•y∈ball ξ ρ ↔ y∈ball (0:E) (ρ/δ) := by
  simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero,norm_smul,
    Real.norm_eq_abs,abs_of_pos hd]
  rw [lt_div_iff₀ hd,mul_comm]

theorem plane_core_integral_affine (F:E→ℝ) {δ:ℝ} (hd:0<δ) (ξ:E) (ρ:ℝ) :
    (∫x in ball ξ ρ,F x)=δ^2*(∫y in ball (0:E) (ρ/δ),F (ξ+δ•y)) := by
  classical
  rw [←integral_indicator measurableSet_ball,
    LinearInverse.plane_integral_affine_scale _ hd ξ,←integral_indicator measurableSet_ball]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by
    by_cases hy:y∈ball (0:E) (ρ/δ)
    · simp only [indicator_of_mem hy,indicator_of_mem ((affine_core_mem_iff hd ξ y ρ).mpr hy)]
    · simp only [indicator_of_notMem hy,indicator_of_notMem (mt (affine_core_mem_iff hd ξ y ρ).mp hy)])

theorem plane_core_integrable_affine_iff (F:E→ℝ) {δ:ℝ} (hd:0<δ) (ξ:E) (ρ:ℝ) :
    IntegrableOn F (ball ξ ρ) ↔ IntegrableOn (fun y=>F (ξ+δ•y)) (ball (0:E) (ρ/δ)) := by
  classical
  have he:(fun y:E=>(ball ξ ρ).indicator F (ξ+δ•y))=
      (ball (0:E) (ρ/δ)).indicator (fun y=>F (ξ+δ•y)) := by
    funext y
    by_cases hy:y∈ball (0:E) (ρ/δ)
    · simp only [indicator_of_mem hy,indicator_of_mem ((affine_core_mem_iff hd ξ y ρ).mpr hy)]
    · simp only [indicator_of_notMem hy,indicator_of_notMem (mt (affine_core_mem_iff hd ξ y ρ).mp hy)]
  rw [←integrable_indicator_iff measurableSet_ball,←integrable_indicator_iff measurableSet_ball,←he]
  constructor
  · intro hh
    exact (integrable_comp_smul_iff (volume:Measure E) _ hd.ne').mpr (hh.comp_add_left ξ)
  · intro hh
    have ht := (integrable_comp_smul_iff (volume:Measure E)
      (fun x:E=>(ball ξ ρ).indicator F (ξ+x)) hd.ne').mp hh
    simpa only [add_neg_cancel_left] using ht.comp_add_left (-ξ)

theorem core_log_moment_affine (q w:E→ℝ) {δ:ℝ} (hd:0<δ) (ξ:E) (ρ:ℝ) :
    (∫x in ball ξ ρ,Real.log (‖x-ξ‖/δ)*q x*w x)=
      ∫y in ball (0:E) (ρ/δ),Real.log ‖y‖*(δ^2*q (ξ+δ•y))*w (ξ+δ•y) := by
  rw [plane_core_integral_affine _ hd ξ ρ,←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by
    dsimp only
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hd,mul_div_cancel_left₀ _ hd.ne']
    ring)

end RadialPower.ProjectedLinear
