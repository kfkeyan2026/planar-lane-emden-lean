import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import ReducedForceMultiplier
import PaperNonlinearCorrectedClassical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem integral_closedBall_eq_ball (f : E → E) (ξ : E) (R : ℝ) :
    (∫ x in closedBall ξ R,f x)=∫ x in ball ξ R,f x := by
  apply setIntegral_congr_set
  rw [ae_eq_set]
  constructor
  · rw [closedBall_sdiff_ball]
    exact Measure.addHaar_sphere volume ξ R
  · rw [sdiff_eq_empty.mpr ball_subset_closedBall,measure_empty]

/-- The force-multiplier identity for the actual nonlinear correction on
the original matching branch. Its C2 regularity and both classical PDEs
are derived from the actual correction record, not supplied as hypotheses. -/
theorem actual_nonlinear_force_multiplier {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)}
    {d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
    {χ : ℝ → ℝ} {η C : ℝ} (hρ : 0 < ρ) (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠ r in 𝓝 (0:ℝ),χ r=1) (hcut : ∀ s,2*ρ ≤ s → χ s=0)
    (hinside : ∀ i,ball (d.ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ i j,i≠j → Disjoint (ball (d.ξ i) (4*ρ)) (ball (d.ξ j) (4*ρ)))
    (a : ActualNonlinearCorrection d χ η C) (i : Fin N) :
    nonlinearForce d.p (d.κ*d.p) (fun x => d.sumU x+a.φ x)
      (fun x => d.sumV x+a.ψ x) (d.ξ i) (3*ρ)=
      -(∑ l : Fin 2,a.c (i,l) • ∫ x in ball (d.ξ i) (3*ρ),
        d.testingWeight χ (i,l) x •
          (DeGiorgi.smoothGradField (fun y => d.sumU y+a.φ y) x+
            DeGiorgi.smoothGradField (fun y => d.sumV y+a.ψ y) x)) := by
  obtain ⟨hu,hv,hpde⟩ := actual_nonlinear_correction_classical hχ hnear a
  have hsub : closedBall (d.ξ i) (3*ρ)⊆Ω :=
    (closedBall_subset_ball (by linarith : 3*ρ < 4*ρ)).trans (hinside i)
  have hu2 x (hx : x∈closedBall (d.ξ i) (3*ρ)) :
      ContDiffAt ℝ 2 (fun y => d.sumU y+a.φ y) x :=
    (hu x (hsub hx)).contDiffAt (hΩ.mem_nhds (hsub hx))
  have hv2 x (hx : x∈closedBall (d.ξ i) (3*ρ)) :
      ContDiffAt ℝ 2 (fun y => d.sumV y+a.ψ y) x :=
    (hv x (hsub hx)).contDiffAt (hΩ.mem_nhds (hsub hx))
  have hh := local_force_multiplier (by linarith [d.hp]) (by linarith [d.hq])
    hρ hχ.continuous hcut hsep
    (fun j => Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ+(d.z j).1))) a.c i hu2 hv2
    (fun x hx => (hpde x (hsub hx)).1) (fun x hx => (hpde x (hsub hx)).2)
  rw [hh]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  exact integral_closedBall_eq_ball _ _ _

end PlanarArxiv.Construction
