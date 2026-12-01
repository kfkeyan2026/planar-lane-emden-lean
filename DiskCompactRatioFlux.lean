import DiskCompactRatioPhysical
import DiskAllPositiveOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
namespace RadialPower.DiskCompactRatio
open ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem centered_physical_ray_derivative {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (A q L : ℝ) {e : E} (he : ‖e‖=1) :
    HasDerivAt (rayProfile (fun x : E => (A/q)*(q+w (Real.exp L*‖x‖))) e)
      ((A/q)*Real.exp L*dw (Real.exp L)) 1 := by
  have hd := (((h.derivative (Real.exp L*1) (by positivity)).comp 1
    ((hasDerivAt_id 1).const_mul (Real.exp L))).const_add q).const_mul (A/q)
  have hd' : HasDerivAt (fun r : ℝ=>(A/q)*(q+w (Real.exp L*r)))
      ((A/q)*Real.exp L*dw (Real.exp L)) 1 := by
    simpa only [Function.comp_def,mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using hd
  apply hd'.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (show (0:ℝ)<1 by norm_num)] with r hr
  simp only [rayProfile,norm_smul,Real.norm_eq_abs,he,mul_one,abs_of_pos hr]

/-- Literal radial source integrals of the physical solution equal the exact
finite-profile masses, via actual boundary derivatives. -/
theorem centered_matching_source_fluxes {p q s L : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hs : -q < s) (a : PowerSolution p q s)
    (hmatchU : q+tailC a-massA a*L=0)
    (hmatchV : p+tailD a-massB a*L=0)
    (S : PlanarPDE.Solution PlanarPDE.unitDisk p q)
    (hu : S.u=(fun x:E=>(amplitudeU p q L/q)*(q+a.u (Real.exp L*‖x‖))))
    (hv : S.v=(fun x:E=>(amplitudeV p q L/p)*(p+a.v (Real.exp L*‖x‖))))
    {e : E} (he : ‖e‖=1) :
    radialMass (fun r=>(rayProfile S.v e r)^p) 1=amplitudeU p q L*massA a/q ∧
    radialMass (fun r=>(rayProfile S.u e r)^q) 1=amplitudeV p q L*massB a/p := by
  have hp0 : 0<p := zero_lt_one.trans hp
  have hq0 : 0<q := zero_lt_one.trans hq
  have hb := centered_matching_exact_boundary hp0 hq0 hs a hmatchU hmatchV
  have hr := PlanarPDE.DiskAllPositive.actual_disk_radial S hp hq
  have hdu : HasDerivAt (rayProfile S.u e) (-(amplitudeU p q L*massA a/q)) 1 := by
    rw [hu]
    convert centered_physical_ray_derivative a.equation_u (amplitudeU p q L) q L he using 1
    rw [a.equation_u.slope_eq_deriv (Real.exp_pos L).le,hb.2.2.2.2.1]
    field_simp
  have hdv : HasDerivAt (rayProfile S.v e) (-(amplitudeV p q L*massB a/p)) 1 := by
    rw [hv]
    convert centered_physical_ray_derivative a.equation_v (amplitudeV p q L) p L he using 1
    rw [a.equation_v.slope_eq_deriv (Real.exp_pos L).le,hb.2.2.2.2.2]
    field_simp
  have hu1 := (S.disk_boundary_flux_u hp0.le hr.1 hr.2 he).derivWithin (uniqueDiffWithinAt_Iic 1)
  have hu2 := hdu.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 1)
  have hv1 := (S.disk_boundary_flux_v hq0.le hr.1 hr.2 he).derivWithin (uniqueDiffWithinAt_Iic 1)
  have hv2 := hdv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 1)
  exact ⟨by linarith,by linarith⟩

end RadialPower.DiskCompactRatio
