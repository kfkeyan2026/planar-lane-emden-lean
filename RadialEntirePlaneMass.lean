import DiskPolarIntegral
import RadialPlanarNondegeneracy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set MeasureTheory PlanarRadial RadialShooting
noncomputable section

namespace RadialShooting

abbrev MassPlane := RadialLaplacian.Plane

theorem entire_plane_radial_integral (f : ℝ → ℝ) :
    (∫ x : MassPlane, f ‖x‖) = 2*Real.pi*(∫ r in Ioi 0,r*f r) := by
  rw [integral_fun_norm_addHaar (volume : Measure MassPlane)]
  have hdim : Module.finrank ℝ MassPlane=2 := by simp [MassPlane,RadialLaplacian.Plane]
  rw [hdim,PlanarPDE.disk_ball_area (by norm_num : (0:ℝ)≤1)]
  norm_num only [Nat.reduceSub,pow_one,one_pow,mul_one,nsmul_eq_mul,smul_eq_mul]
  ring

theorem entire_plane_radial_integrable_iff (f : ℝ → ℝ) :
    Integrable (fun x : MassPlane => f ‖x‖) ↔ IntegrableOn (fun r => r*f r) (Ioi 0) := by
  have hh := integrable_fun_norm_addHaar (volume : Measure MassPlane) (f:=f)
  have hdim : Module.finrank ℝ MassPlane=2 := by simp [MassPlane,RadialLaplacian.Plane]
  simpa only [hdim,Nat.reduceSub,pow_one,smul_eq_mul] using hh

theorem entire_radial_ray_integral {f : MassPlane → ℝ} (hf : EntireRadial f)
    {e : MassPlane} (he : ‖e‖=1) :
    (∫ x, f x)=2*Real.pi*(∫ r in Ioi 0,r*rayProfile f e r) := by
  calc
    (∫ x, f x)=(∫ x : MassPlane, rayProfile f e ‖x‖) :=
      integral_congr_ae (.of_forall (fun x => entire_radial_eq_ray hf he x))
    _ = _ := entire_plane_radial_integral _

theorem entire_radial_ray_integrable_iff {f : MassPlane → ℝ} (hf : EntireRadial f)
    {e : MassPlane} (he : ‖e‖=1) :
    Integrable f ↔ IntegrableOn (fun r => r*rayProfile f e r) (Ioi 0) :=
  (integrable_congr (.of_forall (fun x => entire_radial_eq_ray hf he x))).trans
    (entire_plane_radial_integrable_iff _)

theorem entire_radial_exp_integral {f : MassPlane → ℝ} (hf : EntireRadial f)
    {e : MassPlane} (he : ‖e‖=1) :
    (∫ x, Real.exp (f x))=2*Real.pi*(∫ r in Ioi 0,r*Real.exp (rayProfile f e r)) := by
  exact entire_radial_ray_integral (fun x y h => congrArg Real.exp (hf x y h)) he

theorem entire_radial_exp_integrable_iff {f : MassPlane → ℝ} (hf : EntireRadial f)
    {e : MassPlane} (he : ‖e‖=1) :
    Integrable (fun x => Real.exp (f x)) ↔
      IntegrableOn (fun r => r*Real.exp (rayProfile f e r)) (Ioi 0) := by
  exact entire_radial_ray_integrable_iff (fun x y h => congrArg Real.exp (hf x y h)) he

end RadialShooting

#print axioms RadialShooting.entire_plane_radial_integral
#print axioms RadialShooting.entire_plane_radial_integrable_iff
#print axioms RadialShooting.entire_radial_ray_integral
#print axioms RadialShooting.entire_radial_ray_integrable_iff
#print axioms RadialShooting.entire_radial_exp_integral
#print axioms RadialShooting.entire_radial_exp_integrable_iff
