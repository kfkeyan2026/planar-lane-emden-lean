import EndpointRadialShooting
import RadialUnboundedMass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ENNReal
noncomputable section

namespace EndpointRadial

theorem Solution.companion_mass_infinite {tau : ℝ} (sol : Solution tau)
    (htau : 0 < tau) (hB : massB sol ≤ 2) :
    extendedRadialMass sol.w = ⊤ := by
  have hfin : massB sol ≠ ⊤ := ne_of_lt (hB.trans_lt (by norm_num))
  have hiB := (massB_ne_top_iff sol htau).mp hfin
  have hreal : (∫ r in Ioi 0,r*(tau*Real.exp (sol.z r))) ≤ 2 := by
    rw [massB_eq_integral sol htau hiB] at hB
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ)≤2)).mp (by simpa using hB)
  by_contra hn
  have hiA := (extended_radial_mass_ne_top_iff sol.equation_w.continuous).mp hn
  have hiU : IntegrableOn (fun r => r*Real.exp ((sol.asShooting htau).u r)) (Ioi 0) := by
    simpa only [Solution.asShooting,Real.exp_add,Real.exp_log htau] using hiB
  have hm := (sol.asShooting htau).finite_mass_identity hiU hiA
  have hh : 2 < ∫ r in Ioi 0,r*(tau*Real.exp (sol.z r)) := by
    simpa only [Solution.asShooting,Real.exp_add,Real.exp_log htau] using hm.2.1
  linarith

theorem Solution.small_mass_log_integrable {tau : ℝ} (sol : Solution tau)
    (htau : 0 < tau) (hB : massB sol ≤ 2) :
    IntegrableOn (fun r => r*(1+|Real.log r|)*Real.exp (sol.z r)) (Ioi 0) := by
  have hnot : ¬IntegrableOn (fun r => r*Real.exp (sol.w r)) (Ioi 0) := by
    intro hi
    have hn := (extended_radial_mass_ne_top_iff sol.equation_w.continuous).mpr hi
    exact hn (sol.companion_mass_infinite htau hB)
  obtain ⟨R,hR,hflux⟩ := radial_mass_unbounded (f:=fun r => Real.exp (sol.w r))
    (Real.continuous_exp.comp_continuousOn sol.equation_w.continuous)
    (fun r _ => (Real.exp_pos _).le) hnot 2
  have hz : RegularEquation (fun r => -sol.z r) (fun r => -sol.dz r)
      (fun r => Real.exp (sol.w r)) := by
    simpa only [neg_neg] using sol.equation_z.neg
  rw [←hz.flux hR.le] at hflux
  have hi : IntegrableOn
      (fun r => radialSourceWeight r*radialLogWeight r*Real.exp (sol.z r)) (Ioi 0) := by
    simpa only [neg_neg] using hz.exp_neg_weighted_integrable_of_flux
      (fun r _ => (Real.exp_pos _).le) hR hflux
  have hi' : IntegrableOn (fun r => radialSourceWeight r*Real.exp (sol.z r)) (Ioi 0) := by
    apply hi.mono' (((radialSourceWeight_continuous.continuousOn.mul
      (Real.continuous_exp.comp_continuousOn sol.equation_z.continuous)).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change ‖radialSourceWeight r*Real.exp (sol.z r)‖ ≤
      radialSourceWeight r*radialLogWeight r*Real.exp (sol.z r)
    rw [Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (radialSourceWeight_nonneg hr.le) (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact le_mul_of_one_le_right (radialSourceWeight_nonneg hr.le) (radialLogWeight_ge_one hr.le)
  apply hi'.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [radialSourceWeight_eq hr.le]

end EndpointRadial

#print axioms EndpointRadial.Solution.companion_mass_infinite
#print axioms EndpointRadial.Solution.small_mass_log_integrable
