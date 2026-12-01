import FiniteExpansionCorrectorStatement
import RadialEntireMassZero

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
namespace RadialPower.BoundedGap

/-- The actual first corrector at the symmetric parameter. -/
def scalarFirstCorrector :=
  firstCorrector (globalSolution 0) (zero_mem_finite_mass_parameters globalSolution) 1

theorem scalar_base_profiles {r : ℝ} (hr : 0 ≤ r) :
    (globalSolution 0).u r=equalProfile r ∧ (globalSolution 0).v r=equalProfile r :=
  solution_unique (globalSolution 0) equalSolution r hr

/-- Swapping the two actual corrector components gives the same IVP,
so equality follows from genuine regular-ODE uniqueness. -/
theorem scalar_firstCorrector_symmetric (r : ℝ) (hr : 0 ≤ r) :
    scalarFirstCorrector.X r=scalarFirstCorrector.Y r ∧
    scalarFirstCorrector.dX r=scalarFirstCorrector.dY r := by
  let L:=scalarFirstCorrector
  let S : ForcedLinearSolution (globalSolution 0)
      (correctorForcingX (globalSolution 0)) (correctorForcingY (globalSolution 0) 1) := {
    X:=L.Y
    Y:=L.X
    dX:=L.dY
    dY:=L.dX
    equation_X:=L.equation_Y.replace_source
      ((correctorForcingX_continuous _).sub
        ((Real.continuous_exp.comp_continuousOn (globalSolution 0).equation_v.continuous).mul
          L.equation_X.continuous)) (by
        intro t ht
        have he:=scalar_base_profiles ht
        dsimp only [correctorForcingX,correctorForcingY]
        rw [he.1,he.2]
        norm_num)
    equation_Y:=L.equation_X.replace_source
      ((correctorForcingY_continuous _ 1).sub
        ((Real.continuous_exp.comp_continuousOn (globalSolution 0).equation_u.continuous).mul
          L.equation_Y.continuous)) (by
        intro t ht
        have he:=scalar_base_profiles ht
        dsimp only [correctorForcingX,correctorForcingY]
        rw [he.1,he.2]
        norm_num)
    initial_X:=L.initial_Y
    initial_Y:=L.initial_X
    initial_dX:=L.initial_dY
    initial_dY:=L.initial_dX }
  exact ⟨(forced_linear_solution_unique L S r hr).1,
    (forced_linear_solution_unique_slopes L S r hr).1⟩

theorem scalar_firstCorrector_equation (r : ℝ) (hr : 0 < r) :
    HasDerivAt scalarFirstCorrector.dX
      (Real.exp (equalProfile r)*(equalProfile r^2/2-scalarFirstCorrector.X r)-
        scalarFirstCorrector.dX r/r) r := by
  have hd:=scalarFirstCorrector.equation_X.equation r hr
  have he:=scalar_base_profiles hr.le
  have hs:=scalar_firstCorrector_symmetric r hr.le
  convert hd using 1
  dsimp only [correctorForcingX]
  rw [he.2,←hs.1]
  ring

theorem scalar_firstCorrector_log_bound :
    ∃ C : ℝ,0 < C ∧ ∀r ≥ 0,|scalarFirstCorrector.X r| ≤ C*radialLogWeight r := by
  obtain ⟨C,hC,hb⟩:=firstCorrector_log_growth (globalSolution 0)
    (zero_mem_finite_mass_parameters globalSolution) 1
  exact ⟨C,hC,fun r hr=>(le_add_of_nonneg_right (abs_nonneg _)).trans (hb r hr)⟩

/-- The actual mass integral controls the actual radial flux at infinity. -/
theorem scalar_firstCorrector_flux_limit :
    Tendsto (fun r=>r*scalarFirstCorrector.dX r) atTop
      (𝓝 (-(correctorMomentFamily globalSolution 1 0).1.1)) := by
  let sol:=globalSolution 0
  let L:=scalarFirstCorrector
  let f:=fun r=>Real.exp (sol.v r)*(L.Y r-sol.v r^2/2)
  have hi:IntegrableOn (fun r=>r*f r) (Ioi 0):=
    (firstCorrector_mass_integrable sol (zero_mem_finite_mass_parameters globalSolution) 1).1
  have hm:(correctorMomentFamily globalSolution 1 0).1.1=∫r in Ioi 0,r*f r:=
    congrArg (fun z:(ℝ×ℝ)×(ℝ×ℝ)=>z.1.1)
      (firstCorrector_moment_statement globalSolution
        (zero_mem_finite_mass_parameters globalSolution) 1).1
  rw [hm]
  apply (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).neg.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  have hf:=L.equation_X.flux hr
  symm
  change r*L.dX r=-(∫t in 0..r,t*f t)
  rw [hf,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp [f,sol,correctorForcingX]
  ring

theorem scalar_firstCorrector_masses_eq :
    (correctorMomentFamily globalSolution 1 0).1.1=
      (correctorMomentFamily globalSolution 1 0).1.2 := by
  have hm:=(firstCorrector_moment_statement globalSolution
    (zero_mem_finite_mass_parameters globalSolution) 1).1
  rw [hm]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have he:=scalar_base_profiles hr.le
  have hs:=scalar_firstCorrector_symmetric r hr.le
  change r*(Real.exp ((globalSolution 0).v r)*
    (scalarFirstCorrector.Y r-(globalSolution 0).v r^2/2))=
    r*(Real.exp ((globalSolution 0).u r)*
    (scalarFirstCorrector.X r-(globalSolution 0).u r^2/(2*1)))
  rw [he.1,he.2,hs.1]
  norm_num

end RadialPower.BoundedGap
