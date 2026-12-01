import PaperActualLinearBackground
import ReducedRescaledTestingWeight
import ReducedTestingWeightDerivative
import ReducedForceMultiplier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The physical matching scale is uniformly small on any fixed inner ball.
The threshold precedes every actual background and every center. -/
theorem actual_matching_scale_inner_ball {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hρ : 0 < ρ)
    {R : ℝ} (hR : 0 < R) :
    ∃ P : ℝ,0 < P ∧ ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      P ≤ d.p → ∀ i:Fin N,
      Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ+(d.z i).1))*R ≤ ρ := by
  let c₀ : ℝ := k₀/(2*(1+k₁))
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; have : 0 < k₁ := hk₀.trans_le hk; positivity
  let P : ℝ := (|H|+|Real.log (ρ/R)|+1)/c₀+1
  refine ⟨P,by dsimp only [P]; positivity,?_⟩
  intro d hdp i
  have hpc : |H|+|Real.log (ρ/R)|+1 ≤ d.p*c₀ :=
    (div_le_iff₀ hc₀).mp (by dsimp only [P] at hdp; linarith)
  have hp0 : 0 ≤ d.p := by linarith [d.hp]
  have hpr := mul_le_mul_of_nonneg_left
    (ProjectionCell.concentrationRate_compact_bounds hk₀ d.hκ).2.1 hp0
  change d.p*c₀ ≤ d.p*ProjectionCell.concentrationRate d.κ at hpr
  have hz := (abs_le.mp (d.hz i).1).1
  have he : -(d.p*ProjectionCell.concentrationRate d.κ+(d.z i).1) ≤ Real.log (ρ/R) := by
    linarith [le_abs_self H,neg_abs_le (Real.log (ρ/R))]
  have hh := Real.exp_le_exp.mpr he
  rw [Real.exp_log (div_pos hρ hR)] at hh
  exact (le_div_iff₀ hR).mp hh

end PlanarArxiv.Construction
