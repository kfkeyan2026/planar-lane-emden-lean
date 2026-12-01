import FiniteExpansionCorrectorForcing
import RadialForcedLinearUniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

def correctorForcingX {s : ℝ} (sol : Solution s) (r : ℝ) : ℝ :=
  Real.exp (sol.v r)*sol.v r^2/2

def correctorForcingY {s : ℝ} (sol : Solution s) (kappa r : ℝ) : ℝ :=
  Real.exp (sol.u r)*sol.u r^2/(2*kappa)

theorem correctorForcingX_continuous {s : ℝ} (sol : Solution s) :
    ContinuousOn (correctorForcingX sol) (Ici 0) :=
  ((Real.continuous_exp.comp_continuousOn sol.equation_v.continuous).mul
    (sol.equation_v.continuous.pow 2)).div_const 2

theorem correctorForcingY_continuous {s : ℝ} (sol : Solution s) (kappa : ℝ) :
    ContinuousOn (correctorForcingY sol kappa) (Ici 0) :=
  ((Real.continuous_exp.comp_continuousOn sol.equation_u.continuous).mul
    (sol.equation_u.continuous.pow 2)).div_const (2*kappa)

/-- The first-correction IVP is constructed on the entire half-line from
the actual finite-mass Liouville solution. No parameter derivative is assumed. -/
theorem first_corrector_exists {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) (kappa : ℝ) :
    Nonempty (ForcedLinearSolution sol (correctorForcingX sol) (correctorForcingY sol kappa)) :=
  forced_linear_solution_exists sol hs _ _ (correctorForcingX_continuous sol)
    (correctorForcingY_continuous sol kappa) (sol.corrector_forcing_integrable hs kappa).1
    (sol.corrector_forcing_integrable hs kappa).2

def firstCorrector {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) (kappa : ℝ) :
    ForcedLinearSolution sol (correctorForcingX sol) (correctorForcingY sol kappa) :=
  Classical.choice (first_corrector_exists sol hs kappa)

theorem firstCorrector_equations {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) (kappa : ℝ) :
    let L := firstCorrector sol hs kappa
    (∀ r ≥ 0, HasDerivAt L.X (L.dX r) r ∧ HasDerivAt L.Y (L.dY r) r) ∧
    (∀ r > 0,
      HasDerivAt L.dX (-Real.exp (sol.v r)*(L.Y r-sol.v r^2/2)-L.dX r/r) r ∧
      HasDerivAt L.dY (-Real.exp (sol.u r)*(L.X r-sol.u r^2/(2*kappa))-L.dY r/r) r) ∧
    L.X 0=0 ∧ L.Y 0=0 ∧ L.dX 0=0 ∧ L.dY 0=0 := by
  let L := firstCorrector sol hs kappa
  refine ⟨fun r hr => ⟨L.equation_X.derivative r hr,L.equation_Y.derivative r hr⟩,?_,
    L.initial_X,L.initial_Y,L.initial_dX,L.initial_dY⟩
  intro r hr
  constructor
  · convert L.equation_X.equation r hr using 1
    dsimp [correctorForcingX]
    ring
  · convert L.equation_Y.equation r hr using 1
    dsimp [correctorForcingY]
    ring

theorem firstCorrector_unique {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) (kappa : ℝ)
    (L : ForcedLinearSolution sol (correctorForcingX sol) (correctorForcingY sol kappa)) :
    ∀ r ≥ 0, L.X r=(firstCorrector sol hs kappa).X r ∧
      L.Y r=(firstCorrector sol hs kappa).Y r ∧
      L.dX r=(firstCorrector sol hs kappa).dX r ∧
      L.dY r=(firstCorrector sol hs kappa).dY r := by
  intro r hr
  have hv := forced_linear_solution_unique L (firstCorrector sol hs kappa) r hr
  have hd := forced_linear_solution_unique_slopes L (firstCorrector sol hs kappa) r hr
  exact ⟨hv.1,hv.2,hd.1,hd.2⟩

end RadialShooting

#print axioms RadialShooting.firstCorrector
#print axioms RadialShooting.firstCorrector_equations
#print axioms RadialShooting.firstCorrector_unique
