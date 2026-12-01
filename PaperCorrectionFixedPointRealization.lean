import CorrectionFixedPointRealization
import PaperNonlinearClosedBackground
import PaperNonlinearActualCorrection
import PaperNonlinearActualCorrection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set
open scoped BigOperators BoundedContinuousFunction

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse ProjectedLinear ProjectionWeak Residual ProjectionCell
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Realize the already selected closed-domain fixed point as an actual
correction with exactly the same two components and multipliers. Spatial
regularity and zero boundary values follow from its original Poisson system. -/
theorem actual_fixed_point_correction_realization {N : ℕ} {Ω : Set Plane}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg Cr m η C : ℝ} {K : Set (Fin N → Plane)}
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ : ℝ → ℝ} (hχ : Continuous χ)
    (z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) (c : Fin N × Fin 2 → ℝ)
    (hsmall : ‖z.1‖+‖z.2‖ ≤ C*(Real.exp (-(d.p*concentrationRate d.κ)))^η)
    (hc : (∑ i,|c i|) ≤ C*(Real.exp (-(d.p*concentrationRate d.κ)))^η/d.p)
    (hs : let F := -d.closedResidual+
        closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c) :
    ∃ w : ActualNonlinearCorrection d χ η C,
      w.φ=closedDatumExtension z.1 ∧ w.ψ=closedDatumExtension z.2 ∧ w.c=c := by
  have hid := actual_closed_nonlinear_forcing_identity d z
  obtain ⟨hU,hV,hUc,hVc,hU0,hV0⟩ := actual_corrected_projected_poisson
    hΩ hb hgraph d hχ hs hid.1 hid.2
  have hBU : ContDiffOn ℝ 1 d.sumU (closure Ω) :=
    ContDiffOn.sum (fun i _ => (d.hspec i).2.2.1.of_le (by norm_num))
  have hBV : ContDiffOn ℝ 1 d.sumV (closure Ω) :=
    ContDiffOn.sum (fun i _ => (d.hspec i).2.2.2.1.of_le (by norm_num))
  have hφ : ContDiffOn ℝ 1 (closedDatumExtension z.1) (closure Ω) := by
    convert hUc.sub hBU using 1
    funext x
    change closedDatumExtension z.1 x=(d.sumU x+closedDatumExtension z.1 x)-d.sumU x
    ring
  have hψ : ContDiffOn ℝ 1 (closedDatumExtension z.2) (closure Ω) := by
    convert hVc.sub hBV using 1
    funext x
    change closedDatumExtension z.2 x=(d.sumV x+closedDatumExtension z.2 x)-d.sumV x
    ring
  have hBU0 : EqOn d.sumU (fun _ => 0) (frontier Ω) := by
    intro x hx
    exact Finset.sum_eq_zero (fun i _ => (d.hspec i).2.2.2.2.1 hx)
  have hBV0 : EqOn d.sumV (fun _ => 0) (frontier Ω) := by
    intro x hx
    exact Finset.sum_eq_zero (fun i _ => (d.hspec i).2.2.2.2.2 hx)
  refine ⟨{
    φ := closedDatumExtension z.1
    ψ := closedDatumExtension z.2
    c := c
    hφ := hφ
    hψ := hψ
    hφzero := ?_
    hψzero := ?_
    horth := hs.horth
    small := ?_
    multiplierSmall := hc
    poissonU := hU
    poissonV := hV
    correctedU_C1 := hUc
    correctedV_C1 := hVc
    correctedU_zero := hU0
    correctedV_zero := hV0},rfl,rfl,rfl⟩
  · intro x hx
    have hh := hU0 hx
    change d.sumU x+closedDatumExtension z.1 x=0 at hh
    simpa only [hBU0 hx,zero_add] using hh
  · intro x hx
    have hh := hV0 hx
    change d.sumV x+closedDatumExtension z.2 x=0 at hh
    simpa only [hBV0 hx,zero_add] using hh
  · rw [closedDatum_starGauge_one hb,closedDatum_starGauge_one hb]
    exact hsmall

end PlanarArxiv.Construction
