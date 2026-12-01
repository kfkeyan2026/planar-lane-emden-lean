import RadialShootingBasic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

/-- The derivative-data interface implies precisely the classical radial ODE. -/
theorem RegularEquation.classical_equation {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) {r : ℝ} (hr : 0 < r) :
    deriv (deriv w) r + deriv w r/r = f r := by
  have heq : deriv w =ᶠ[𝓝 r] dw := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (h.slope_eq_deriv (le_of_lt ht)).symm
  have hd := (h.equation r hr).congr_of_eventuallyEq heq
  rw [hd.deriv, h.slope_eq_deriv hr.le]
  ring

/-- Conversely, genuine C² functions satisfying the classical radial equation
give the derivative-data interface used in the integral proofs. -/
theorem regularEquation_of_classical {w f : ℝ → ℝ}
    (hs : ∀ r ≥ 0, ContDiffAt ℝ 2 w r) (hf : ContinuousOn f (Ici 0))
    (hode : ∀ r > 0, deriv (deriv w) r + deriv w r/r = f r) :
    RegularEquation w (deriv w) f where
  continuous := fun r hr => (hs r hr).continuousAt.continuousWithinAt
  continuous_slope := fun r hr =>
    ((hs r hr).derivWithin (by norm_num : (0:ℕ∞ω)+1 ≤ 2)).continuousAt.continuousWithinAt
  continuous_source := hf
  derivative := fun r hr => ((hs r hr).differentiableAt (by norm_num)).hasDerivAt
  equation := by
    intro r hr
    have hd := (((hs r hr.le).derivWithin
      (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by norm_num)).hasDerivAt
    convert! hd using 1
    linarith [hode r hr]

/-- Construct the actual shooting solution interface directly from the C² ODE
and initial conditions printed in the manuscript. No ordering conclusion is input. -/
def Solution.ofClassical {s : ℝ} (U V : ℝ → ℝ)
    (hU : ∀ r ≥ 0, ContDiffAt ℝ 2 U r) (hV : ∀ r ≥ 0, ContDiffAt ℝ 2 V r)
    (hUE : ∀ r > 0, deriv (deriv U) r + deriv U r/r + Real.exp (V r) = 0)
    (hVE : ∀ r > 0, deriv (deriv V) r + deriv V r/r + Real.exp (U r) = 0)
    (hU0 : U 0 = s) (hV0 : V 0 = 0)
    (hdU0 : deriv U 0 = 0) (hdV0 : deriv V 0 = 0) : Solution s where
  u := U
  v := V
  du := deriv U
  dv := deriv V
  equation_u := regularEquation_of_classical hU
    ((Real.continuous_exp.comp_continuousOn
      (fun r hr => (hV r hr).continuousAt.continuousWithinAt)).neg)
    (fun r hr => by linarith [hUE r hr])
  equation_v := regularEquation_of_classical hV
    ((Real.continuous_exp.comp_continuousOn
      (fun r hr => (hU r hr).continuousAt.continuousWithinAt)).neg)
    (fun r hr => by linarith [hVE r hr])
  initial_u := hU0
  initial_v := hV0
  initial_du := hdU0
  initial_dv := hdV0

end RadialShooting

#print axioms RadialShooting.RegularEquation.classical_equation
#print axioms RadialShooting.regularEquation_of_classical
#print axioms RadialShooting.Solution.ofClassical
