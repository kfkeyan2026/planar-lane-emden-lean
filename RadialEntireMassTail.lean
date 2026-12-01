import RadialEntireMassInterval
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace RadialShooting

/-- A positive outward flux above 2 supplies the actual integrable power tail. -/
theorem RegularEquation.exp_neg_integrable_of_flux {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (hf : ∀ t > 0, 0 ≤ f t)
    {R : ℝ} (hR : 0 < R) (hflux : 2 < R*dw R) :
    IntegrableOn (fun r => r*Real.exp (-w r)) (Ioi 0) := by
  let m := R*dw R
  let A := Real.exp (-w R+m*Real.log R)
  have hc : ContinuousOn (fun r => r*Real.exp (-w r)) (Ici 0) :=
    continuousOn_id.mul (Real.continuous_exp.comp_continuousOn h.continuous.neg)
  have ho : (fun r => r*Real.exp (-w r)) =O[atTop] (fun r : ℝ => r^(1-m)) := by
    apply Asymptotics.IsBigO.of_bound A
    filter_upwards [eventually_ge_atTop R] with r hr
    have hr0 : 0 < r := hR.trans_le hr
    have hlog := h.log_lower hf hR hr
    have he : Real.exp (-w r) ≤ A*r^(-m) := by
      calc
        _ ≤ Real.exp (-w R-m*Real.log (r/R)) := Real.exp_le_exp.mpr (by dsimp [m]; linarith)
        _ = A*r^(-m) := by
          dsimp [A]
          rw [Real.rpow_def_of_pos hr0,Real.log_div hr0.ne' hR.ne',←Real.exp_add]
          congr 1
          ring
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos hr0 (Real.exp_pos _)),
      Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
    calc
      _ ≤ r*(A*r^(-m)) := mul_le_mul_of_nonneg_left he hr0.le
      _ = A*r^(1-m) := by
        rw [sub_eq_add_neg,Real.rpow_add hr0,Real.rpow_one]
        ring
  have hi := hc.locallyIntegrableOn measurableSet_Ici |>.integrableOn_of_isBigO_atTop ho
    (integrableAtFilter_rpow_atTop_iff.mpr (by dsimp [m]; linarith))
  exact hi.mono_set Ioi_subset_Ici_self

theorem Solution.finite_mass_of_fluxes {s R : ℝ} (sol : Solution s) (hR : 0 < R)
    (hu : 2 < radialMass (fun r => Real.exp (sol.v r)) R)
    (hv : 2 < radialMass (fun r => Real.exp (sol.u r)) R) : FiniteMass sol := by
  have hfu := sol.negative_equation_u.flux hR.le
  have hfv := sol.negative_equation_v.flux hR.le
  rw [←hfu] at hu
  rw [←hfv] at hv
  have hiu := sol.negative_equation_u.exp_neg_integrable_of_flux
    (fun r _ => (Real.exp_pos _).le) hR hu
  have hiv := sol.negative_equation_v.exp_neg_integrable_of_flux
    (fun r _ => (Real.exp_pos _).le) hR hv
  change IntegrableOn (fun r => r*Real.exp (sol.u r)) (Ioi 0) ∧
    IntegrableOn (fun r => r*Real.exp (sol.v r)) (Ioi 0)
  simpa only [neg_neg] using And.intro hiu hiv

theorem Solution.finite_mass_iff_fluxes {s : ℝ} (sol : Solution s) :
    FiniteMass sol ↔ ∃ R > 0,
      2 < radialMass (fun r => Real.exp (sol.v r)) R ∧
      2 < radialMass (fun r => Real.exp (sol.u r)) R := by
  constructor
  · intro hfin
    have hmass := sol.finite_mass_identity hfin.1 hfin.2
    have hu : Tendsto (radialMass (fun r => Real.exp (sol.v r))) atTop
        (𝓝 (∫ r in Ioi 0,r*Real.exp (sol.v r))) := by
      change Tendsto (fun R => ∫ r in 0..R,r*Real.exp (sol.v r)) atTop _
      simpa only [id_eq] using intervalIntegral_tendsto_integral_Ioi 0 hfin.2 tendsto_id
    have hv : Tendsto (radialMass (fun r => Real.exp (sol.u r))) atTop
        (𝓝 (∫ r in Ioi 0,r*Real.exp (sol.u r))) := by
      change Tendsto (fun R => ∫ r in 0..R,r*Real.exp (sol.u r)) atTop _
      simpa only [id_eq] using intervalIntegral_tendsto_integral_Ioi 0 hfin.1 tendsto_id
    have he : ∀ᶠ R in atTop, 0<R ∧
        2 < radialMass (fun r => Real.exp (sol.v r)) R ∧
        2 < radialMass (fun r => Real.exp (sol.u r)) R :=
      (eventually_gt_atTop (0:ℝ)).and ((hu.eventually (eventually_gt_nhds hmass.1)).and
        (hv.eventually (eventually_gt_nhds hmass.2.1)))
    exact he.exists
  · rintro ⟨R,hR,hu,hv⟩
    exact sol.finite_mass_of_fluxes hR hu hv

end RadialShooting

#print axioms RadialShooting.RegularEquation.exp_neg_integrable_of_flux
#print axioms RadialShooting.Solution.finite_mass_of_fluxes
#print axioms RadialShooting.Solution.finite_mass_iff_fluxes
