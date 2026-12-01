import TubeModulationTestingDerivative
import TubeModulationTestingDensityL1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Matching
open ReducedEquations ProjectedLinear RadialShooting
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The L1 estimate applies to the true ordinary coordinate derivative
of the literal moving tests, including points at the current center. -/
theorem testing_weight_coordinate_derivative_L1 {χ:ℝ→ℝ} {ρ:ℝ}
    (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχb:∀s,|χ s| ≤ 1) (hcut:∀s,2*ρ ≤ s → χ s=0) :
    ∃C:ℝ,0 < C ∧∀n:ℕ,
      ∀L:(Fin n→E)→ℝ,∀L':(Fin n→E)→L[ℝ]ℝ,∀ξ:Fin n→E,
      HasFDerivAt L L' ξ →0 ≤ L ξ →∀i j:Fin n,∀l h:Fin 2,
      let Qdot:=fun x:E=>deriv (fun t:ℝ=>translationTestingWeight χ
        (Real.exp (-L (ξ+t • configurationCoordinateDirection i l)))
        ((ξ+t • configurationCoordinateDirection i l) j) h x) 0
      (∀x,HasDerivAt (fun t:ℝ=>translationTestingWeight χ
        (Real.exp (-L (ξ+t • configurationCoordinateDirection i l)))
        ((ξ+t • configurationCoordinateDirection i l) j) h x) (Qdot x) 0) ∧
      Integrable Qdot ∧∀A:Set E,(∫x in A,|Qdot x|) ≤
        C*(|L' (configurationCoordinateDirection i l)|+
          (if i=j then (Real.exp (-L ξ))⁻¹ else 0)) := by
  classical
  obtain ⟨C,hC,hbound⟩:=ordinary_testing_density_L1 hχ hnear hχb hcut
  refine ⟨C,hC,?_⟩
  intro n L L' ξ hL hL0 i j l h Qdot
  have hderiv:=fun x=>testing_weight_coordinate_hasDerivAt hL hχ hnear i j l h x
  refine ⟨fun x=>(hderiv x).differentiableAt.hasDerivAt,?_⟩
  have he:Qdot=(fun x=>L' (configurationCoordinateDirection i l)*
      scaledTestingDilation χ (Real.exp (-L ξ)) (ξ j) h x-
      (if i=j then coordinatePartial (translationTestingWeight χ (Real.exp (-L ξ)) (ξ j) h) l x else 0)):=by
    funext x
    exact (hderiv x).deriv
  rw [he]
  have hb:=hbound (Real.exp (-L ξ)) (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL0)) (ξ j)
    (L' (configurationCoordinateDirection i l)) h l (decide (i=j))
  simpa only [decide_eq_true_eq] using hb

end RadialPower.Matching
