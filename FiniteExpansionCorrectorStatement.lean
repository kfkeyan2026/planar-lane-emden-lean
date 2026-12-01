import FiniteExpansionCorrectorPlanar
import FiniteExpansionSameIntervalCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- The original corrector is a genuine C2 plane solution with zero IVP data,
unique among all regular radial solutions of that inhomogeneous IVP. -/
def FirstCorrectorClassicalStatement {s : ℝ} (sol : RadialShooting.Solution s)
    (hs : FiniteMass sol) (κ : ℝ) : Prop :=
  let L := firstCorrector sol hs κ
  (ContDiff ℝ 2 (fun x : RadialLaplacian.Plane => L.X ‖x‖) ∧
    ContDiff ℝ 2 (fun x : RadialLaplacian.Plane => L.Y ‖x‖) ∧
    (∀ x : RadialLaplacian.Plane,
      -Laplacian.laplacian (fun y : RadialLaplacian.Plane => L.X ‖y‖) x=
        Real.exp (sol.v ‖x‖)*(L.Y ‖x‖-sol.v ‖x‖^2/2) ∧
      -Laplacian.laplacian (fun y : RadialLaplacian.Plane => L.Y ‖y‖) x=
        Real.exp (sol.u ‖x‖)*(L.X ‖x‖-sol.u ‖x‖^2/(2*κ))) ∧
    L.X 0=0 ∧ L.Y 0=0 ∧ deriv L.X 0=0 ∧ deriv L.Y 0=0) ∧
    (∀ M : ForcedLinearSolution sol (correctorForcingX sol) (correctorForcingY sol κ),
      ∀ r ≥ 0, M.X r=L.X r ∧ M.Y r=L.Y r ∧ M.dX r=L.dX r ∧ M.dY r=L.dY r)

theorem firstCorrector_classical_statement {s : ℝ} (sol : RadialShooting.Solution s)
    (hs : FiniteMass sol) (κ : ℝ) : FirstCorrectorClassicalStatement sol hs κ :=
  ⟨firstCorrector_planar_equations sol hs κ,firstCorrector_unique sol hs κ⟩

/-- Literal original correction integrals, together with integrability.
The first two entries are exactly a^(1), b^(1); the final two are their
logarithmic moments. -/
def FirstCorrectorMomentStatement (family : ∀ s, RadialShooting.Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) (κ : ℝ) : Prop :=
  let sol := family s
  let L := firstCorrector sol hs κ
  correctorMomentFamily family κ s=
    ((∫ r in Ioi 0,r*(Real.exp (sol.v r)*(L.Y r-sol.v r^2/2)),
      ∫ r in Ioi 0,r*(Real.exp (sol.u r)*(L.X r-sol.u r^2/(2*κ)))),
     (∫ r in Ioi 0,r*Real.log r*(Real.exp (sol.v r)*(L.Y r-sol.v r^2/2)),
      ∫ r in Ioi 0,r*Real.log r*(Real.exp (sol.u r)*(L.X r-sol.u r^2/(2*κ))))) ∧
  IntegrableOn (fun r => r*(Real.exp (sol.v r)*(L.Y r-sol.v r^2/2))) (Ioi 0) ∧
  IntegrableOn (fun r => r*Real.log r*(Real.exp (sol.v r)*(L.Y r-sol.v r^2/2))) (Ioi 0) ∧
  IntegrableOn (fun r => r*(Real.exp (sol.u r)*(L.X r-sol.u r^2/(2*κ)))) (Ioi 0) ∧
  IntegrableOn (fun r => r*Real.log r*(Real.exp (sol.u r)*(L.X r-sol.u r^2/(2*κ)))) (Ioi 0)

theorem firstCorrector_moment_statement (family : ∀ s, RadialShooting.Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) (κ : ℝ) :
    FirstCorrectorMomentStatement family hs κ := by
  refine ⟨?_,firstCorrector_mass_integrable (family s) hs κ⟩
  simp only [correctorMomentFamily,dif_pos hs,Solution.correctorMomentTuple]

end RadialPower

#print axioms RadialPower.firstCorrector_classical_statement
#print axioms RadialPower.firstCorrector_moment_statement
