import CorrectionDifferentialActualDerivatives
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import CorrectionOriginalDerivatives
import PaperTransportCorrectionDifferentialData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear Residual Residual.Spatial Matching LinearInverse NonlinearFixedPoint Geometric
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Estimates stated directly for the genuine parameter derivatives of the
same ambient correction family, including an entire fixed open annulus. -/
def ActualCoordinateEstimates {N : ℕ} {Ω : Set E}
    (Z : (Fin N → E) → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ))
    (ζ : ℝ → ℝ) (ξ : Fin N → E) (i : Fin N) (k : Fin 2) (ρ B Bc : ℝ) : Prop :=
  starGauge Ω (fun _ => 1) (actualCoordinateTransportU Z ζ ξ i k)+
    starGauge Ω (fun _ => 1) (actualCoordinateTransportV Z ζ ξ i k) ≤ B ∧
  (∑j,|actualCoordinateMultiplierDerivative Z ξ i k j|) ≤ Bc ∧
  (∀x∈Ω,|actualCoordinateTransportU Z ζ ξ i k x|+|actualCoordinateTransportV Z ζ ξ i k x| ≤ B) ∧
  ∀j:Fin N,∀x:E,|‖x-ξ j‖-3*ρ| < ρ/8 →
    ContDiffAt ℝ 1 (actualCoordinateTransportU Z ζ ξ i k) x ∧
    ContDiffAt ℝ 1 (actualCoordinateTransportV Z ζ ξ i k) x ∧
    |actualCoordinateTransportU Z ζ ξ i k x|+‖fderiv ℝ (actualCoordinateTransportU Z ζ ξ i k) x‖+
    |actualCoordinateTransportV Z ζ ξ i k x|+‖fderiv ℝ (actualCoordinateTransportV Z ζ ξ i k) x‖ ≤ B

theorem differential_data_actual_derivative_identities {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} {d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
    {χ ζ : ℝ → ℝ} {η Ca : ℝ} {a : ActualNonlinearCorrection d χ η Ca} {i : Fin N} {k : Fin 2}
    (D : ActualTransportDifferentialData d χ a i k)
    (Za : (Fin N → E) → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ))
    (hZa : ContDiffAt ℝ 1 Za d.ξ)
    (hw : D.w = fun t => (Za (d.ξ+t • configurationCoordinateDirection i k)).1)
    (hdw : D.dw = (fderiv ℝ Za d.ξ (configurationCoordinateDirection i k)).1)
    (hdc : D.dc = (fderiv ℝ Za d.ξ (configurationCoordinateDirection i k)).2) :
    actualCoordinateMultiplierDerivative Za d.ξ i k = D.dc ∧
    EqOn (actualCoordinateTransportU Za ζ d.ξ i k) (D.transportedU ζ) Ω ∧
    EqOn (actualCoordinateTransportV Za ζ d.ξ i k) (D.transportedV ζ) Ω := by
  have hφ : a.φ=closedDatumExtension (Za d.ξ).1.1 := by
    simpa only [hw,zero_smul,add_zero] using D.hφ
  have hψ : a.ψ=closedDatumExtension (Za d.ξ).1.2 := by
    simpa only [hw,zero_smul,add_zero] using D.hψ
  have hU : ContDiffOn ℝ 1 (closedDatumExtension (Za d.ξ).1.1) Ω := by
    rw [← hφ]
    exact a.hφ.mono subset_closure
  have hV : ContDiffOn ℝ 1 (closedDatumExtension (Za d.ξ).1.2) Ω := by
    rw [← hψ]
    exact a.hψ.mono subset_closure
  obtain ⟨hc,hu,hv⟩ := actual_coordinate_derivative_identities hΩ Za d.ξ hZa hU hV ζ i k
  refine ⟨hc.trans hdc.symm,?_,?_⟩
  · intro x hx
    change actualCoordinateTransportU Za ζ d.ξ i k x =
      closedDatumExtension D.dw.1 x+ζ ‖x-d.ξ i‖*classicalPartial a.φ k x
    rw [hdw,hφ]
    exact hu hx
  · intro x hx
    change actualCoordinateTransportV Za ζ d.ξ i k x =
      closedDatumExtension D.dw.2 x+ζ ‖x-d.ξ i‖*classicalPartial a.ψ k x
    rw [hdw,hψ]
    exact hv hx

/-- Every quantitative conclusion is transferred to the literal deriv
functions. Local equality on the open physical domain suffices for C1. -/
theorem differential_data_actual_coordinate_estimates {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} {d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
    {χ ζ : ℝ → ℝ} {η Ca : ℝ} {a : ActualNonlinearCorrection d χ η Ca} {i : Fin N} {k : Fin 2}
    (D : ActualTransportDifferentialData d χ a i k) (hρ : 0 < ρ)
    (hinside : ∀j,ball (d.ξ j) (4*ρ)⊆Ω)
    (hsep : ∀i j,i≠j → Disjoint (ball (d.ξ i) (4*ρ)) (ball (d.ξ j) (4*ρ)))
    (Za : (Fin N → E) → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ))
    (hZa : ContDiffAt ℝ 1 Za d.ξ)
    (hw : D.w = fun t => (Za (d.ξ+t • configurationCoordinateDirection i k)).1)
    (hdw : D.dw = (fderiv ℝ Za d.ξ (configurationCoordinateDirection i k)).1)
    (hdc : D.dc = (fderiv ℝ Za d.ξ (configurationCoordinateDirection i k)).2)
    (B Bc : ℝ)
    (hbound : starGauge Ω (fun _ => 1) (D.transportedU ζ)+starGauge Ω (fun _ => 1) (D.transportedV ζ) ≤ B ∧
      (∑j,|D.dc j|) ≤ Bc ∧ (∀x∈Ω,|D.transportedU ζ x|+|D.transportedV ζ x| ≤ B) ∧
      ∀j:Fin N,∀x:E,|‖x-d.ξ j‖-3*ρ| < ρ/8 →
        ContDiffAt ℝ 1 (D.transportedU ζ) x ∧ ContDiffAt ℝ 1 (D.transportedV ζ) x ∧
          |D.transportedU ζ x|+‖fderiv ℝ (D.transportedU ζ) x‖+
          |D.transportedV ζ x|+‖fderiv ℝ (D.transportedV ζ) x‖ ≤ B) :
    ActualCoordinateEstimates Za ζ d.ξ i k ρ B Bc := by
  obtain ⟨hc,hu,hv⟩ := differential_data_actual_derivative_identities D Za hZa hw hdw hdc (ζ := ζ)
  obtain ⟨hs,hp,ha⟩ := transport_bounds_transfer_eqOn hΩ hρ d.ξ hinside hsep
    _ _ _ _ hu hv B hbound.1 hbound.2.2.1 hbound.2.2.2
  exact ⟨hs,by simpa only [hc] using hbound.2.1,hp,ha⟩

end PlanarArxiv.Construction
