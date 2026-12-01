import KnownEntireNormalization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory RadialShooting PlanarRadial
open scoped Topology
namespace PlanarPDE.KnownEntire

/-- The original radial slopes about the actual center are the normalized
two-dimensional source masses in every unit direction. -/
theorem actual_centered_ray_masses {u v:Plane→ℝ}
    (hu:ContDiff ℝ 2 u) (hv:ContDiff ℝ 2 v)
    (hpu:∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv:∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hiu:Integrable (fun x=>Real.exp (u x)))
    (hiv:Integrable (fun x=>Real.exp (v x))) (c:Plane)
    (hrad:∀x y,‖x-c‖=‖y-c‖ → u x=u y ∧ v x=v y)
    {e:Plane} (he:‖e‖=1) :
    IntegrableOn (fun r:ℝ=>r*Real.exp (v (c+r • e))) (Ioi 0) ∧
    IntegrableOn (fun r:ℝ=>r*Real.exp (u (c+r • e))) (Ioi 0) ∧
    (∫r in Ioi 0,r*Real.exp (v (c+r • e)))=(∫x,Real.exp (v x))/(2*Real.pi) ∧
    (∫r in Ioi 0,r*Real.exp (u (c+r • e)))=(∫x,Real.exp (u x))/(2*Real.pi) := by
  let A:=centeredEntire hu hv hpu hpv c hrad
  have hm := centeredEntire_mass hu hv hpu hpv c hrad hiu hiv
  have hIu := (entire_radial_exp_integrable_iff A.radial_u he).mp hm.1.1
  have hIv := (entire_radial_exp_integrable_iff A.radial_v he).mp hm.1.2
  change IntegrableOn (fun r:ℝ=>r*Real.exp (u (c+r • e))) (Ioi 0) at hIu
  change IntegrableOn (fun r:ℝ=>r*Real.exp (v (c+r • e))) (Ioi 0) at hIv
  refine ⟨hIv,hIu,?_,?_⟩
  · have hh := entire_radial_exp_integral A.radial_v he
    have hmass : A.massA=(∫r in Ioi 0,r*Real.exp (v (c+r • e))) := by
      unfold PlanarEntireSolution.massA
      rw [hh]
      change (1/(2*Real.pi))*(2*Real.pi*(∫r in Ioi 0,r*Real.exp (v (c+r • e))))=_
      field_simp
    exact hmass.symm.trans hm.2.1
  · have hh := entire_radial_exp_integral A.radial_u he
    have hmass : A.massB=(∫r in Ioi 0,r*Real.exp (u (c+r • e))) := by
      unfold PlanarEntireSolution.massB
      rw [hh]
      change (1/(2*Real.pi))*(2*Real.pi*(∫r in Ioi 0,r*Real.exp (u (c+r • e))))=_
      field_simp
    exact hmass.symm.trans hm.2.2

theorem actual_centered_mass_conditions {u v:Plane→ℝ}
    (hu:ContDiff ℝ 2 u) (hv:ContDiff ℝ 2 v)
    (hpu:∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv:∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hiu:Integrable (fun x=>Real.exp (u x)))
    (hiv:Integrable (fun x=>Real.exp (v x))) (c:Plane)
    (hrad:∀x y,‖x-c‖=‖y-c‖ → u x=u y ∧ v x=v y) :
    2<(∫x,Real.exp (v x))/(2*Real.pi) ∧ 2<(∫x,Real.exp (u x))/(2*Real.pi) ∧
    ((∫x,Real.exp (v x))/(2*Real.pi))*((∫x,Real.exp (u x))/(2*Real.pi))=
      2*(((∫x,Real.exp (v x))/(2*Real.pi))+((∫x,Real.exp (u x))/(2*Real.pi))) := by
  obtain ⟨s,hs,_,t,_,_,ha,hb,_⟩ := actual_centered_normalization hu hv hpu hpv hiu hiv c hrad
  simpa only [ha,hb] using shooting_masses_identity globalSolution hs

end PlanarPDE.KnownEntire
