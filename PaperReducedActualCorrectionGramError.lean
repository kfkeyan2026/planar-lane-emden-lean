import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import ReducedTestingWeightDerivativeL1
import PaperReducedActualCorrectionIBP

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine correction contribution O(epsilon^eta/delta) for the same
actual nonlinear branch, with common constants before all backgrounds.
Both the cutoff derivative integral and the small-scale condition are
proved internally. -/
theorem actual_correction_translation_error_uniform {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} {χ : ℝ → ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hρ : 0 < ρ) (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠ r in 𝓝 (0:ℝ),χ r=1) (hB : ∀ s,|χ s| ≤ 1)
    (hcut : ∀ s,2*ρ ≤ s → χ s=0) :
    ∃ P A : ℝ,0 < P ∧ 0 < A ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      (∀ i,ball (d.ξ i) (4*ρ)⊆Ω) → ∀ η C : ℝ,0 ≤ C →
      ∀ a : ActualNonlinearCorrection d χ η C,∀ i:Fin N,∀ l j:Fin 2,
      |∫ x in ball (d.ξ i) (3*ρ),d.testingWeight χ (i,l) x*
        coordinatePartial (fun y => a.φ y+a.ψ y) j x| ≤
        A*C*(Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ)))^η/
          Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ+(d.z i).1)) := by
  obtain ⟨A,hA,hder⟩ := translationTestingWeight_derivative_L1_uniform hχ hnear hB hcut
  let c₀ : ℝ := k₀/(2*(1+k₁))
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; have : 0 < k₁ := hk₀.trans_le hk; positivity
  let P : ℝ := (|H|+1)/c₀+1
  have hP : 0 < P := by dsimp only [P]; positivity
  refine ⟨P,A,hP,hA,?_⟩
  intro d hdp hinside η C hC a i l j
  let δ : ℝ := Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ+(d.z i).1))
  have hδ : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hpc : |H|+1 ≤ d.p*c₀ := (div_le_iff₀ hc₀).mp (by dsimp only [P] at hdp; linarith)
    have hp0 : 0 ≤ d.p := by linarith [d.hp]
    have hpr := mul_le_mul_of_nonneg_left
      (ProjectionCell.concentrationRate_compact_bounds hk₀ d.hκ).2.1 hp0
    have hz := (abs_le.mp (d.hz i).1).1
    change d.p*c₀ ≤ d.p*ProjectionCell.concentrationRate d.κ at hpr
    linarith [le_abs_self H]
  have hi := (hder δ hδ hδ1 (d.ξ i) l j).2 (ball (d.ξ i) (3*ρ))
  have hcoef : 0 ≤ C*(Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ)))^η :=
    mul_nonneg hC (Real.rpow_nonneg (Real.exp_pos _).le _)
  calc
    _ ≤ (C*(Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ)))^η)*
        (∫ x in ball (d.ξ i) (3*ρ),|coordinatePartial (d.testingWeight χ (i,l)) j x|) :=
      actual_correction_translation_ibp_bound hρ hχ hnear hcut hinside a i l j
    _ ≤ (C*(Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ)))^η)*(A/δ) :=
      mul_le_mul_of_nonneg_left hi hcoef
    _ = _ := by dsimp only [δ]; ring

end PlanarArxiv.Construction
