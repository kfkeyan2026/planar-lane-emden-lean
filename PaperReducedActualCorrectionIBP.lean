import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import ReducedMultiplierIntegrationByParts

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

theorem integral_closedBall_eq_ball_real (f : E → ℝ) (ξ : E) (R : ℝ) :
    (∫ x in closedBall ξ R,f x)=∫ x in ball ξ R,f x := by
  apply setIntegral_congr_set
  rw [ae_eq_set]
  constructor
  · rw [closedBall_sdiff_ball]
    exact Measure.addHaar_sphere volume ξ R
  · rw [sdiff_eq_empty.mpr ball_subset_closedBall,measure_empty]

/-- The actual correction contribution to the translation Gram matrix is
controlled using only its proven supremum smallness. No parameter
derivative of the correction and no small gradient is supplied. -/
theorem actual_correction_translation_ibp_bound {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)}
    {d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
    {χ : ℝ → ℝ} {η C : ℝ} (hρ : 0 < ρ) (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠ r in 𝓝 (0:ℝ),χ r=1) (hcut : ∀ s,2*ρ ≤ s → χ s=0)
    (hinside : ∀ i,ball (d.ξ i) (4*ρ)⊆Ω)
    (a : ActualNonlinearCorrection d χ η C) (i : Fin N) (l j : Fin 2) :
    |∫ x in ball (d.ξ i) (3*ρ),d.testingWeight χ (i,l) x*
      coordinatePartial (fun y => a.φ y+a.ψ y) j x| ≤
      (C*(Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ)))^η)*
        (∫ x in ball (d.ξ i) (3*ρ),|coordinatePartial (d.testingWeight χ (i,l)) j x|) := by
  have hsub : closedBall (d.ξ i) (3*ρ)⊆Ω :=
    (closedBall_subset_ball (by linarith : 3*ρ < 4*ρ)).trans (hinside i)
  have hw x (hx : x∈closedBall (d.ξ i) (3*ρ)) :
      ContDiffAt ℝ 1 (fun y => a.φ y+a.ψ y) x :=
    (((a.hφ.add a.hψ).mono subset_closure) x (hsub hx)).contDiffAt (hΩ.mem_nhds (hsub hx))
  have hφ := continuous_datum_starGauge hb a.hφ.continuousOn (fun _ _ => le_rfl : ∀ x∈Ω,1 ≤ (fun _ : E => (1:ℝ)) x)
  have hψ := continuous_datum_starGauge hb a.hψ.continuousOn (fun _ _ => le_rfl : ∀ x∈Ω,1 ≤ (fun _ : E => (1:ℝ)) x)
  have hwM x (hx : x∈closedBall (d.ξ i) (3*ρ)) :
      |a.φ x+a.ψ x| ≤ C*(Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ)))^η := by
    have hp := hφ.2.2 x (hsub hx)
    have hq := hψ.2.2 x (hsub hx)
    simp only [mul_one] at hp hq
    exact (abs_add_le _ _).trans ((add_le_add hp hq).trans a.small)
  have hh := translation_weight_correction_bound
    (δ := Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ+(d.z i).1)))
    hρ hχ hnear hcut (d.ξ i) l j hw hwM
  simpa only [integral_closedBall_eq_ball_real,ActualLinearBackground.testingWeight] using hh

end PlanarArxiv.Construction
