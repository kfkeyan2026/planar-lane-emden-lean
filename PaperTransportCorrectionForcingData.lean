import TransportCorrectionForcingData
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import TransportCorrectionForcingBounds
import PaperTransportCorrectionMomentBound

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching PlanarArxiv.Construction.TransportData Residual ProjectedLinear ProjectionCell
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The verified transport-data clauses give pointwise bounds for the
literal derivatives entering the correction equation. Finiteness of the
weighted testing supremum follows from its actual continuous representative. -/
theorem transport_data_forcing_pointwise {n : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {p κ : ℝ} {hp : 1<p} {hq : 1<κ*p}
    {z : (Fin n → E) → Fin n → ℝ×ℝ}
    {RU RV : (Fin n → E) → Fin n → E → ℝ}
    {ζ χ : ℝ → ℝ} {ξ v : Fin n → E} {m σ η C : ℝ}
    (hdata : Estimates hΩ hb hgraph p κ hp hq z RU RV ζ ξ v χ m σ η C) :
    let w := residualWeight σ (fun j => Real.exp (-physicalMatchingL p κ z j ξ)) ξ
    let ε := (Real.exp (-(p*concentrationRate κ)))^η
    (∀x∈Ω,
      |deriv (projectionU hΩ hb hgraph p κ hp hq z RU ζ ξ v x) 0|+
      |deriv (projectionV hΩ hb hgraph p κ hp hq z RV ζ ξ v x) 0| ≤ C/p) ∧
    (∀x∈Ω,
      |deriv (residualU hΩ hb hgraph p κ hp hq z RU RV ζ ξ v x) 0|+
      |deriv (residualV hΩ hb hgraph p κ hp hq z RU RV ζ ξ v x) 0| ≤ (C*ε/p)*w x) ∧
    (∀j x,x∈Ω → |actualTestingTransportDerivative χ ζ p κ z ξ v j x| ≤ C*w x) := by
  intro w ε
  have hw (x : E) : 1≤w x :=
    (residualWeight_bounds σ _ ξ (fun _ => Real.exp_pos _) x).1
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have h1 : BddAbove ((fun x =>
        |deriv (projectionU hΩ hb hgraph p κ hp hq z RU ζ ξ v x) 0|/1) '' Ω) := by
      simpa only [div_one] using hdata.projection_bound.1
    have h2 : BddAbove ((fun x =>
        |deriv (projectionV hΩ hb hgraph p κ hp hq z RV ζ ξ v x) 0|/1) '' Ω) := by
      simpa only [div_one] using hdata.projection_bound.2.1
    have hh := pair_abs_le_starGauge_mul h1 h2 hx (by norm_num : (0:ℝ)<1)
    calc
      _ ≤ starGauge Ω (fun _=>1)
          (fun y=>deriv (projectionU hΩ hb hgraph p κ hp hq z RU ζ ξ v y) 0)+
          starGauge Ω (fun _=>1)
          (fun y=>deriv (projectionV hΩ hb hgraph p κ hp hq z RV ζ ξ v y) 0) := by
            simpa only [mul_one] using hh
      _ ≤ C/p := hdata.projection_bound.2.2
  · intro x hx
    exact (pair_abs_le_starGauge_mul hdata.residual_bound.1 hdata.residual_bound.2.1
      hx (zero_lt_one.trans_le (hw x))).trans
      (mul_le_mul_of_nonneg_right hdata.residual_bound.2.2 (zero_le_one.trans (hw x)))
  · intro j x hx
    obtain ⟨D,hD,_hi,hder,hbound⟩ := hdata.testing j.1 j.2
    have heq : actualTestingTransportDerivative χ ζ p κ z ξ v j = D := by
      funext y
      exact (hder y).deriv
    rw [heq]
    have hpoint := (continuous_datum_starGauge hb hD.continuousOn (fun x _ => hw x)).2.2 x hx
    have hI : 0 ≤ ∫y in Ω,|D y| := integral_nonneg (fun _ => abs_nonneg _)
    have hstar : starGauge Ω w D≤C := by linarith only [hbound,hI]
    exact hpoint.trans (mul_le_mul_of_nonneg_right hstar (zero_le_one.trans (hw x)))

end PlanarArxiv.Construction
