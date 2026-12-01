import FiniteExpansionFirstCorrector

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

/-- The actual radial equation under logarithmic radius. No derivative of
the transformed function is supplied as an assumption. -/
theorem regular_equation_logarithmic_derivatives {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (t : ℝ) :
    HasDerivAt (fun x => w (Real.exp x)) (Real.exp t * dw (Real.exp t)) t ∧
    HasDerivAt (fun x => Real.exp x * dw (Real.exp x))
      (Real.exp (2*t) * f (Real.exp t)) t := by
  have he := Real.exp_pos t
  constructor
  · convert! (h.derivative (Real.exp t) he.le).comp t (Real.hasDerivAt_exp t) using 1
    ring
  · have hd := (h.equation (Real.exp t) he).comp t (Real.hasDerivAt_exp t)
    convert! (Real.hasDerivAt_exp t).mul hd using 1
    simp only [Function.comp_apply]
    rw [show 2*t=t+t by ring,Real.exp_add]
    field_simp
    ring

/-- Both genuine first corrector equations in logarithmic radius. -/
theorem actual_first_corrector_logarithmic_equations {s : ℝ}
    (sol : Solution s) (hs : FiniteMass sol) (κ t : ℝ) :
    let L := firstCorrector sol hs κ
    HasDerivAt (fun x => L.X (Real.exp x)) (Real.exp t*L.dX (Real.exp t)) t ∧
    HasDerivAt (fun x => L.Y (Real.exp x)) (Real.exp t*L.dY (Real.exp t)) t ∧
    HasDerivAt (fun x => Real.exp x*L.dX (Real.exp x))
      (-Real.exp (sol.v (Real.exp t)+2*t)*(L.Y (Real.exp t)-(sol.v (Real.exp t))^2/2)) t ∧
    HasDerivAt (fun x => Real.exp x*L.dY (Real.exp x))
      (-Real.exp (sol.u (Real.exp t)+2*t)*(L.X (Real.exp t)-(sol.u (Real.exp t))^2/(2*κ))) t := by
  let L := firstCorrector sol hs κ
  have hX := regular_equation_logarithmic_derivatives L.equation_X t
  have hY := regular_equation_logarithmic_derivatives L.equation_Y t
  refine ⟨hX.1,hY.1,?_,?_⟩
  · convert hX.2 using 1
    dsimp [correctorForcingX]
    rw [Real.exp_add]
    ring
  · convert hY.2 using 1
    dsimp [correctorForcingY]
    rw [Real.exp_add]
    ring

end RadialShooting.LargeRatioCorrector
