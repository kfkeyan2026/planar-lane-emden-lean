import RadialShootingVariation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

lemma RegularEquation.neg {w dw f : ℝ → ℝ} (h : RegularEquation w dw f) :
    RegularEquation (fun r => -w r) (fun r => -dw r) (fun r => -f r) where
  continuous := h.continuous.neg
  continuous_slope := h.continuous_slope.neg
  continuous_source := h.continuous_source.neg
  derivative := fun r hr => (h.derivative r hr).neg
  equation := by
    intro r hr
    convert! (h.equation r hr).neg using 1
    ring

lemma RegularEquation.strictMonoOn_of_source_pos {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (hf : ∀ r > 0, 0 < f r) : StrictMonoOn w (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) h.continuous
  intro r hr
  rw [interior_Ici] at hr
  rw [← h.slope_eq_deriv (le_of_lt hr)]
  exact h.slope_pos hr (fun t ht => hf t ht.1)

lemma RegularEquation.flux_strictMonoOn {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (hf : ∀ r > 0, 0 < f r) :
    StrictMonoOn (fun r => r*dw r) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (continuousOn_id.mul h.continuous_slope)
  intro r hr
  rw [interior_Ici] at hr
  change 0 < deriv (fun t => t*dw t) r
  rw [(h.flux_derivative hr).deriv]
  exact mul_pos hr (hf r hr)

theorem RegularEquation.tendsto_atTop_of_source_pos {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (hf : ∀ r > 0, 0 < f r) : Tendsto w atTop atTop := by
  have hd : 0 < dw 1 := h.slope_pos (by norm_num) (fun t ht => hf t ht.1)
  have hlim : Tendsto (fun r => w 1 + dw 1*Real.log r) atTop atTop :=
    tendsto_atTop_add_const_left atTop (w 1) (Real.tendsto_log_atTop.const_mul_atTop hd)
  apply tendsto_atTop_mono' atTop _ hlim
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  simpa only [one_mul, div_one] using h.log_lower (fun t ht => (hf t ht).le) (by norm_num) hr

lemma Solution.negative_equation_u {s : ℝ} (sol : Solution s) :
    RegularEquation (fun r => -sol.u r) (fun r => -sol.du r) (fun r => Real.exp (sol.v r)) := by
  simpa only [neg_neg] using sol.equation_u.neg

lemma Solution.negative_equation_v {s : ℝ} (sol : Solution s) :
    RegularEquation (fun r => -sol.v r) (fun r => -sol.dv r) (fun r => Real.exp (sol.u r)) := by
  simpa only [neg_neg] using sol.equation_v.neg

/-- The actual Liouville sources give positive, strictly increasing outward fluxes. -/
theorem Solution.fluxes {s : ℝ} (sol : Solution s) :
    (∀ r > 0,
      -r*deriv sol.u r = radialMass (fun t => Real.exp (sol.v t)) r ∧
      -r*deriv sol.v r = radialMass (fun t => Real.exp (sol.u t)) r ∧
      0 < -r*deriv sol.u r ∧ 0 < -r*deriv sol.v r) ∧
    StrictMonoOn (fun r => -r*deriv sol.u r) (Ici 0) ∧
    StrictMonoOn (fun r => -r*deriv sol.v r) (Ici 0) := by
  have hu := sol.negative_equation_u
  have hv := sol.negative_equation_v
  have heu (r : ℝ) (hr : 0 ≤ r) : r*(-sol.du r) = -r*deriv sol.u r := by
    rw [sol.equation_u.slope_eq_deriv hr]
    ring
  have hev (r : ℝ) (hr : 0 ≤ r) : r*(-sol.dv r) = -r*deriv sol.v r := by
    rw [sol.equation_v.slope_eq_deriv hr]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have hfu := hu.flux hr.le
    have hfv := hv.flux hr.le
    rw [heu r hr.le] at hfu
    rw [hev r hr.le] at hfv
    refine ⟨hfu, hfv, ?_, ?_⟩
    · rw [← heu r hr.le]
      exact mul_pos hr (hu.slope_pos hr (fun t _ => Real.exp_pos _))
    · rw [← hev r hr.le]
      exact mul_pos hr (hv.slope_pos hr (fun t _ => Real.exp_pos _))
  · intro a ha b hb hab
    simpa only [heu a ha, heu b hb] using
      hu.flux_strictMonoOn (fun r _ => Real.exp_pos _) ha hb hab
  · intro a ha b hb hab
    simpa only [hev a ha, hev b hb] using
      hv.flux_strictMonoOn (fun r _ => Real.exp_pos _) ha hb hab

/-- Monotonicity, central upper bounds, and divergence to minus infinity are
derived from the actual ODE, with no finite-mass premise. -/
theorem Solution.decrease_and_tendsto {s : ℝ} (sol : Solution s) :
    StrictAntiOn sol.u (Ici 0) ∧ StrictAntiOn sol.v (Ici 0) ∧
    (∀ r ≥ 0, sol.u r ≤ s ∧ sol.v r ≤ 0) ∧
    Tendsto sol.u atTop atBot ∧ Tendsto sol.v atTop atBot := by
  have hu := sol.negative_equation_u
  have hv := sol.negative_equation_v
  have hmu := hu.strictMonoOn_of_source_pos (fun r _ => Real.exp_pos _)
  have hmv := hv.strictMonoOn_of_source_pos (fun r _ => Real.exp_pos _)
  have hau : StrictAntiOn sol.u (Ici 0) := by
    intro a ha b hb hab
    have hh := hmu ha hb hab
    dsimp at hh
    linarith
  have hav : StrictAntiOn sol.v (Ici 0) := by
    intro a ha b hb hab
    have hh := hmv ha hb hab
    dsimp at hh
    linarith
  refine ⟨hau, hav, ?_, ?_, ?_⟩
  · intro r hr
    have hlu := hau.antitoneOn (by simp) hr hr
    have hlv := hav.antitoneOn (by simp) hr hr
    simpa only [sol.initial_u, sol.initial_v] using And.intro hlu hlv
  · exact tendsto_neg_atTop_iff.mp (hu.tendsto_atTop_of_source_pos (fun r _ => Real.exp_pos _))
  · exact tendsto_neg_atTop_iff.mp (hv.tendsto_atTop_of_source_pos (fun r _ => Real.exp_pos _))

end RadialShooting

#print axioms RadialShooting.Solution.fluxes
#print axioms RadialShooting.Solution.decrease_and_tendsto
