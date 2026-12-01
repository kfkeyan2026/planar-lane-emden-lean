import RadialEntirePlaneMass
import RadialKernelBounded

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
namespace RadialPower.ProjectedLinear

private theorem radial_dilation_mass_zero {w dw : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0)) (hdw : ContinuousOn dw (Ici 0))
    (hder : ∀r≥0,HasDerivAt w (dw r) r)
    (hanti : AntitoneOn w (Ici 0))
    (hi : IntegrableOn (fun r=>r*Real.exp (w r)) (Ioi 0))
    (hbound : ∃C : ℝ,∀r≥0,|2+r*dw r|≤C) :
    IntegrableOn (fun r=>r*Real.exp (w r)*(2+r*dw r)) (Ioi 0) ∧
      (∫r in Ioi 0,r*Real.exp (w r)*(2+r*dw r))=0 := by
  obtain ⟨C,hC⟩ := hbound
  have hc : ContinuousOn (fun r=>2+r*dw r) (Ici 0) :=
    continuousOn_const.add (continuousOn_id.mul hdw)
  have hbi : IntegrableOn (fun r=>r*Real.exp (w r)*(2+r*dw r)) (Ioi 0) :=
    hi.mul_bdd ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      simpa only [Real.norm_eq_abs] using hC r hr.le)
  refine ⟨hbi,?_⟩
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hbi tendsto_id
  have hdec : Tendsto (fun r=>r^2*Real.exp (w r)) atTop (𝓝 0) :=
    radial_density_decay (Real.continuous_exp.comp_continuousOn hw)
      (fun r _=>(Real.exp_pos _).le)
      (fun x hx y hy hxy=>Real.exp_le_exp.mpr (hanti hx hy hxy)) hi
  have hprim (R : ℝ) (hR : 0≤R) :
      (∫r in 0..R,r*Real.exp (w r)*(2+r*dw r))=R^2*Real.exp (w R) := by
    have hp : ContinuousOn (fun r=>r^2*Real.exp (w r)) (Icc 0 R) :=
      ((continuousOn_id.pow 2).mul (Real.continuous_exp.comp_continuousOn hw)).mono
        (fun r hr=>hr.1)
    have hpd (r : ℝ) (hr : r∈Ioo 0 R) :
        HasDerivAt (fun t=>t^2*Real.exp (w t)) (r*Real.exp (w r)*(2+r*dw r)) r := by
      convert! (((hasDerivAt_id r).pow 2).mul (hder r hr.1.le).exp) using 1
      simp only [Pi.pow_apply,id_eq,pow_one,Nat.reduceSub,mul_one]
      ring
    have hci : ContinuousOn (fun r=>r*Real.exp (w r)*(2+r*dw r)) (Icc 0 R) :=
      ((continuousOn_id.mul (Real.continuous_exp.comp_continuousOn hw)).mul hc).mono
        (fun r hr=>hr.1)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hp hpd
      (hci.intervalIntegrable_of_Icc hR)
    simpa only [zero_pow (by norm_num : 2≠0),zero_mul,sub_zero] using hh
  have hzero : Tendsto (fun R : ℝ=>∫r in 0..R,r*Real.exp (w r)*(2+r*dw r)) atTop (𝓝 0) :=
    hdec.congr' (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
      exact (hprim R hR).symm)
  exact tendsto_nhds_unique hlim hzero

/-- Genuine radial dilation-source integrals vanish for the actual finite-mass
entire solution. Integrability is established before evaluating the integrals. -/
theorem actual_zero_dilation_masses {s : ℝ} (sol : Solution s) (hi : FiniteMass sol) :
    (IntegrableOn (fun r=>r*Real.exp (sol.u r)*(2+r*sol.du r)) (Ioi 0) ∧
      (∫r in Ioi 0,r*Real.exp (sol.u r)*(2+r*sol.du r))=0) ∧
    (IntegrableOn (fun r=>r*Real.exp (sol.v r)*(2+r*sol.dv r)) (Ioi 0) ∧
      (∫r in Ioi 0,r*Real.exp (sol.v r)*(2+r*sol.dv r))=0) := by
  obtain ⟨C,hC⟩ := dilation_bounded sol hi
  have hbU : ∃C : ℝ,∀r≥0,|2+r*sol.du r|≤C := ⟨C,fun r hr=>by
    simpa only [←(dilation_values sol hr).1] using (hC r hr).1⟩
  have hbV : ∃C : ℝ,∀r≥0,|2+r*sol.dv r|≤C := ⟨C,fun r hr=>by
    simpa only [←(dilation_values sol hr).2] using (hC r hr).2⟩
  exact ⟨radial_dilation_mass_zero sol.equation_u.continuous sol.equation_u.continuous_slope
    sol.equation_u.derivative sol.decrease_and_tendsto.1.antitoneOn hi.1 hbU,
    radial_dilation_mass_zero sol.equation_v.continuous sol.equation_v.continuous_slope
    sol.equation_v.derivative sol.decrease_and_tendsto.2.1.antitoneOn hi.2 hbV⟩

theorem actual_plane_zero_dilation_masses {s : ℝ} (sol : Solution s) (hi : FiniteMass sol) :
    (Integrable (fun x : MassPlane=>Real.exp (sol.u ‖x‖)*(2+‖x‖*sol.du ‖x‖)) ∧
      (∫x : MassPlane,Real.exp (sol.u ‖x‖)*(2+‖x‖*sol.du ‖x‖))=0) ∧
    (Integrable (fun x : MassPlane=>Real.exp (sol.v ‖x‖)*(2+‖x‖*sol.dv ‖x‖)) ∧
      (∫x : MassPlane,Real.exp (sol.v ‖x‖)*(2+‖x‖*sol.dv ‖x‖))=0) := by
  have hh := actual_zero_dilation_masses sol hi
  constructor
  · constructor
    · exact (entire_plane_radial_integrable_iff _).mpr (by simpa only [mul_assoc] using hh.1.1)
    · rw [entire_plane_radial_integral (fun r=>Real.exp (sol.u r)*(2+r*sol.du r))]
      simp only [←mul_assoc,hh.1.2,mul_zero]
  · constructor
    · exact (entire_plane_radial_integrable_iff _).mpr (by simpa only [mul_assoc] using hh.2.1)
    · rw [entire_plane_radial_integral (fun r=>Real.exp (sol.v r)*(2+r*sol.dv r))]
      simp only [←mul_assoc,hh.2.2,mul_zero]

end RadialPower.ProjectedLinear
