import RadialUniformFlux
import IndividualPeaksPhysicalFlux

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set RadialShooting
namespace RadialPower.IndividualPeaks
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Positivity of the actual endpoint source integrals and the proved
shooting order give a common flux lower bound beyond any positive radius. -/
theorem entire_flux_lower_after_radius (family : ∀s,RadialShooting.Solution s)
    (l u r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃c : ℝ,0 < c ∧ ∀s∈Icc l u,∀r : ℝ,r₀ ≤ r →
      c ≤ -r*(family s).du r ∧ c ≤ -r*(family s).dv r := by
  let a := -r₀*(family u).du r₀
  let b := -r₀*(family l).dv r₀
  have ha : 0 < a := by
    have hh := ((family u).fluxes.1 r₀ hr₀).2.2.1
    rwa [←(family u).equation_u.slope_eq_deriv hr₀.le] at hh
  have hb : 0 < b := by
    have hh := ((family l).fluxes.1 r₀ hr₀).2.2.2
    rwa [←(family l).equation_v.slope_eq_deriv hr₀.le] at hh
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro s hs r hr
  have hmA := radialMass_mono_on
    (Real.continuous_exp.comp_continuousOn (family u).equation_v.continuous)
    (Real.continuous_exp.comp_continuousOn (family s).equation_v.continuous)
    hr₀.le (fun t ht=>Real.exp_le_exp.mpr (solution_family_order_le family hs.2 ht.1).2)
  have hmB := radialMass_mono_on
    (Real.continuous_exp.comp_continuousOn (family l).equation_u.continuous)
    (Real.continuous_exp.comp_continuousOn (family s).equation_u.continuous)
    hr₀.le (fun t ht=>Real.exp_le_exp.mpr (solution_family_order_le family hs.1 ht.1).1)
  have hfluxU (s t : ℝ) (ht : 0 ≤ t) :
      -t*(family s).du t=PlanarRadial.radialMass (fun v=>Real.exp ((family s).v v)) t := by
    simpa only [neg_mul,mul_neg,PlanarRadial.radialMass] using (family s).negative_equation_u.flux ht
  have hfluxV (s t : ℝ) (ht : 0 ≤ t) :
      -t*(family s).dv t=PlanarRadial.radialMass (fun v=>Real.exp ((family s).u v)) t := by
    simpa only [neg_mul,mul_neg,PlanarRadial.radialMass] using (family s).negative_equation_v.flux ht
  simp only [Function.comp_def] at hmA hmB
  rw [←hfluxU u r₀ hr₀.le,←hfluxU s r₀ hr₀.le] at hmA
  rw [←hfluxV l r₀ hr₀.le,←hfluxV s r₀ hr₀.le] at hmB
  have hu := (family s).negative_equation_u.flux_monotone
    (fun t _=>(Real.exp_pos ((family s).v t)).le) hr₀.le (hr₀.le.trans hr) hr
  have hv := (family s).negative_equation_v.flux_monotone
    (fun t _=>(Real.exp_pos ((family s).u t)).le) hr₀.le (hr₀.le.trans hr) hr
  constructor
  · have hh : a ≤ -r*(family s).du r := by dsimp [a]; nlinarith only [hmA,hu]
    exact (min_le_left a b).trans hh
  · have hh : b ≤ -r*(family s).dv r := by dsimp [b]; nlinarith only [hmB,hv]
    exact (min_le_right a b).trans hh

theorem radial_displacement_derivative {w dw : ℝ→ℝ}
    (hd : ∀r≥0,HasDerivAt w (dw r) r) (hd0 : dw 0=0) (y : Plane) :
    fderiv ℝ (fun z : Plane=>w ‖z‖) y y=‖y‖*dw ‖y‖ := by
  rw [(radial_hasFDerivAt hd hd0 y).fderiv]
  by_cases h0 : y=0
  · simp [h0,radialDerivative]
  · simp only [radialDerivative,smul_apply,smul_eq_mul,innerSL_apply_apply,
      real_inner_self_eq_norm_sq]
    field_simp

/-- Genuine plane gradients of the canonical entire profiles have uniformly
negative displacement derivative on every annulus separated from zero. -/
theorem entire_plane_radial_bound (l u r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃c : ℝ,0 < c ∧ ∀s∈Icc l u,∀y : Plane,r₀ ≤ ‖y‖ →
      fderiv ℝ (fun z : Plane=>(globalSolution s).u ‖z‖) y y ≤ -c ∧
      fderiv ℝ (fun z : Plane=>(globalSolution s).v ‖z‖) y y ≤ -c := by
  obtain ⟨c,hc,h⟩ := entire_flux_lower_after_radius globalSolution l u r₀ hr₀
  refine ⟨c,hc,?_⟩
  intro s hs y hy
  have hh := h s hs ‖y‖ hy
  rw [radial_displacement_derivative (globalSolution s).equation_u.derivative
    (globalSolution s).initial_du y,
    radial_displacement_derivative (globalSolution s).equation_v.derivative
    (globalSolution s).initial_dv y]
  constructor <;> nlinarith only [hh.1,hh.2]

end RadialPower.IndividualPeaks
