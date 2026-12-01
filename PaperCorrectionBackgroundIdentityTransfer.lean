import CorrectionBackgroundIdentityTransfer
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperNonlinearActualCorrection
import SharpPrescribedClosedCongruence
import PaperSharpEquationBridge
import ProjectionPoissonAETransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option warningAsError true

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction

open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell
  Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
    {k₀ k₁ m : ℝ}
    {ρ₁ H₁ Cg₁ Cr₁ ρ₂ H₂ Cg₂ Cr₂ : ℝ}
    {K₁ K₂ : Set (Fin N → E)}
    {d1 : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ₁ H₁ Cg₁ Cr₁ m K₁}
    {d2 : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ₂ H₂ Cg₂ Cr₂ m K₂}

/-- The transparent testing formula depends only on the identified physical data. -/
theorem testingWeight_transfer_background
    (hp : d1.p = d2.p) (hk : d1.κ = d2.κ)
    (hx : d1.ξ = d2.ξ) (hz : d1.z = d2.z)
    (χ : ℝ → ℝ) (j : Fin N × Fin 2) (x : E) :
    d1.testingWeight χ j x = d2.testingWeight χ j x := by
  dsimp only [ActualLinearBackground.testingWeight]
  rw [hp, hk, hx, hz]

/-- Transfer the literal correction between two given actual backgrounds. -/
theorem actual_correction_transfer_background
    (hp : d1.p = d2.p) (hk : d1.κ = d2.κ)
    (hx : d1.ξ = d2.ξ) (hz : d1.z = d2.z)
    (hU : EqOn d1.sumU d2.sumU (closure Ω))
    (hV : EqOn d1.sumV d2.sumV (closure Ω))
    (χ : ℝ → ℝ) (η C : ℝ)
    (a1 : ActualNonlinearCorrection d1 χ η C) :
    ∃ a2 : ActualNonlinearCorrection d2 χ η C,
      a2.φ = a1.φ ∧ a2.ψ = a1.ψ ∧ a2.c = a1.c := by
  have hw (j : Fin N × Fin 2) (x : E) :
      d1.testingWeight χ j x = d2.testingWeight χ j x :=
    testingWeight_transfer_background hp hk hx hz χ j x
  have huClosed :
      EqOn (fun x => d1.sumU x + a1.φ x)
        (fun x => d2.sumU x + a1.φ x) (closure Ω) := by
    intro x hxΩ
    exact congrArg (fun t : ℝ => t + a1.φ x) (hU hxΩ)
  have hvClosed :
      EqOn (fun x => d1.sumV x + a1.ψ x)
        (fun x => d2.sumV x + a1.ψ x) (closure Ω) := by
    intro x hxΩ
    exact congrArg (fun t : ℝ => t + a1.ψ x) (hV hxΩ)
  have huAE :
      (fun x => d1.sumU x + a1.φ x) =ᵐ[volume.restrict Ω]
        (fun x => d2.sumU x + a1.φ x) := by
    filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hxΩ
    exact huClosed (subset_closure hxΩ)
  have hvAE :
      (fun x => d1.sumV x + a1.ψ x) =ᵐ[volume.restrict Ω]
        (fun x => d2.sumV x + a1.ψ x) := by
    filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hxΩ
    exact hvClosed (subset_closure hxΩ)
  have hsum (x : E) :
      (∑ j, a1.c j * d1.testingWeight χ j x) =
        ∑ j, a1.c j * d2.testingWeight χ j x := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hw j x]
  let a2 : ActualNonlinearCorrection d2 χ η C :=
    { φ := a1.φ
      ψ := a1.ψ
      c := a1.c
      hφ := a1.hφ
      hψ := a1.hψ
      hφzero := a1.hφzero
      hψzero := a1.hψzero
      horth := by
        intro j
        calc
          (∫ x in Ω, d2.testingWeight χ j x * (a1.φ x + a1.ψ x)) =
              (∫ x in Ω, d1.testingWeight χ j x * (a1.φ x + a1.ψ x)) := by
            apply integral_congr_ae
            filter_upwards with x
            rw [hw j x]
          _ = 0 := a1.horth j
      small := by
        simpa only [hp, hk] using a1.small
      multiplierSmall := by
        simpa only [hp, hk] using a1.multiplierSmall
      poissonU := by
        apply isH01Poisson_source_congr hΩ (a1.poissonU.congr_ae huAE)
        intro x hxΩ
        dsimp only
        rw [hV (subset_closure hxΩ), hp, hsum x]
      poissonV := by
        apply isH01Poisson_source_congr hΩ (a1.poissonV.congr_ae hvAE)
        intro x hxΩ
        dsimp only
        rw [hU (subset_closure hxΩ), hk, hp, hsum x]
      correctedU_C1 :=
        a1.correctedU_C1.congr (fun x hxΩ => (huClosed hxΩ).symm)
      correctedV_C1 :=
        a1.correctedV_C1.congr (fun x hxΩ => (hvClosed hxΩ).symm)
      correctedU_zero := by
        intro x hxΩ
        calc
          d2.sumU x + a1.φ x =
              d1.sumU x + a1.φ x :=
            (huClosed (frontier_subset_closure hxΩ)).symm
          _ = 0 := a1.correctedU_zero hxΩ
      correctedV_zero := by
        intro x hxΩ
        calc
          d2.sumV x + a1.ψ x =
              d1.sumV x + a1.ψ x :=
            (hvClosed (frontier_subset_closure hxΩ)).symm
          _ = 0 := a1.correctedV_zero hxΩ }
  exact ⟨a2, rfl, rfl, rfl⟩

/-- Transfer sharp equations with the same representatives, multipliers and moments. -/
theorem sharp_solution_transfer_background
    (hp : d1.p = d2.p) (hk : d1.κ = d2.κ)
    (hx : d1.ξ = d2.ξ) (hz : d1.z = d2.z)
    (hU : EqOn d1.sumU d2.sumU (closure Ω))
    (hV : EqOn d1.sumV d2.sumV (closure Ω))
    (z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
    (χ : ℝ → ℝ) (f g u v : E → ℝ)
    (c r : Fin N × Fin 2 → ℝ)
    (hs : d1.SharpSolution z χ f g u v c r) :
    d2.SharpSolution z χ f g u v c r := by
  have ha : EqOn (d1.sharpPotentialU z) (d2.sharpPotentialU z)
      (closure Ω) := by
    intro x hxΩ
    dsimp only [ActualLinearBackground.sharpPotentialU]
    rw [hp, hV hxΩ]
  have hb' : EqOn (d1.sharpPotentialV z) (d2.sharpPotentialV z)
      (closure Ω) := by
    intro x hxΩ
    dsimp only [ActualLinearBackground.sharpPotentialV]
    rw [hp, hk, hU hxΩ]
  have hq : ∀ j, EqOn (d1.testingWeight χ j) (d2.testingWeight χ j)
      (closure Ω) := by
    intro j x _
    exact testingWeight_transfer_background hp hk hx hz χ j x
  exact ContinuousPrescribedCoupledSolution.congr_closed hΩ hs ha hb' hq
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

end PlanarArxiv.Construction
