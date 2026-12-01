import LargeRatioCorrectorTailMomentBounds
import LargeRatioCorrectorActualProfileTail

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

/-- The literal actual mass, logarithmic mass and energy mass have
uniform remainders, with all integrability and profile tails internal. -/
theorem prescribed_ratio_actual_tail_moments :
    ∃D C:ℝ,0<D ∧ 0<C ∧ ∀κ:ℝ,1≤κ →
      let sol := globalSolution (massRatioParameter globalSolution κ)
      let d := ∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (sol.u r)
      let c := ∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (sol.v r)
      let EV := ∫r in Ioi (0:ℝ),r*(Real.exp (sol.v r)*sol.v r)
      |d|≤D ∧
      |2*(1+κ)-κ*Real.exp d/2|≤C ∧
      |c-κ^2*Real.exp d/4|≤C ∧
      |EV-(d*κ*Real.exp d/2-(2+2/κ)*κ^2*Real.exp d/4)|≤C := by
  obtain ⟨D,hD,htail⟩ := prescribed_ratio_v_uniform_log_tail
  obtain ⟨C,hC,hbound⟩ := logarithmic_tail_moment_bounds hD.le (by norm_num : (0:ℝ)≤64)
  refine ⟨D,C,hD,hC,?_⟩
  intro κ hκ sol d c EV
  have hκ0 : 0<κ := zero_lt_one.trans_le hκ
  have hm : FiniteMass sol := (massRatioParameter_spec globalSolution hκ0).1
  have hb : 2<2*(1+1/κ) := by
    have hh : 0<1/κ := by positivity
    linarith
  have hb4 : 2*(1+1/κ)≤4 := by
    have hh : 1/κ≤1 := (div_le_one hκ0).mpr hκ
    linarith
  have hj : IntegrableOn (fun r => r*Real.log r*Real.exp (sol.v r)) (Ioi 0) := by
    have hi : IntegrableOn (fun r => radialSourceWeight r*‖Real.exp (sol.v r)‖) (Ioi 0) := by
      simpa only [pow_zero,mul_one,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
        Solution.complexPotentialDataV] using (sol.complexPotentialDataV hm).base_moment_integrable 0
    have hc : AEStronglyMeasurable (fun r => Real.exp (sol.v r)) (volume.restrict (Ioi 0)) :=
      ((Real.continuous_exp.comp_continuousOn sol.equation_v.continuous).mono
        Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    simpa only [smul_eq_mul] using (radial_source_moments_integrable hc hi).2
  have hh := hbound sol.v (2*(1+1/κ)) d hb hb4 (htail κ hκ).1
    (fun r hr => (sol.decrease_and_tendsto.2.2.1 r hr.le).2) hm.2 hj
    (actual_profile_energy_moments_integrable sol hm).2 (htail κ hκ).2
  have hmass := (massRatioParameter_masses globalSolution hκ0).1
  change (∫r in Ioi (0:ℝ),r*Real.exp (sol.v r))=2*(1+κ) at hmass
  rw [hmass] at hh
  refine ⟨(htail κ hκ).1,?_,?_,?_⟩
  · convert! hh.1 using 1
    congr 1
    field_simp
    ring
  · convert! hh.2.1 using 1
    congr 1
    field_simp
    ring
  · have hlast : |EV-(d*Real.exp d/(2*(1+1/κ)-2)-
        2*(1+1/κ)*Real.exp d/(2*(1+1/κ)-2)^2)|≤C := hh.2.2
    convert! hlast using 1
    congr 1
    field_simp
    ring

end RadialShooting.LargeRatioCorrector
