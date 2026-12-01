import TransportCorrectionWeakCommutator
import TransportCorrectionActualSourcePoisson

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators
namespace RadialPower.TransportCorrection
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  ProjectionBoundaryRegularity NonlinearFixedPoint SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same original nonlinear correction has a genuine weak transport
equation. Its interior C2 regularity and its source regularity are obtained
from the original PDE, rather than supplied as hypotheses. -/
theorem actual_nonlinear_radial_transport_poisson {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} {d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
    {χ ζ : ℝ → ℝ} {η C : ℝ} (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hp : 2<d.p) (hq : 2<d.κ*d.p)
    (a : ActualNonlinearCorrection d χ η C) (hρ : 0<ρ)
    (hinside : ∀i,ball (d.ξ i) (4*ρ) ⊆ Ω) (hζ : ContDiff ℝ ∞ ζ)
    (hone : ∀r,0 ≤ r → r ≤ 13*ρ/4 → ζ r=1)
    (hcut : ∀r,7*ρ/2 ≤ r → ζ r=0) (i : Fin N) (k : Fin 2) :
    let SU := fun x:E => -d.residualU x+
      ((max (d.sumV x+a.ψ x) 0)^d.p-(max (d.sumV x) 0)^d.p)+∑j,a.c j*d.testingWeight χ j x
    let SV := fun x:E => -d.residualV x+
      ((max (d.sumU x+a.φ x) 0)^(d.κ*d.p)-(max (d.sumU x) 0)^(d.κ*d.p))+∑j,a.c j*d.testingWeight χ j x
    let ζi := fun x:E => ζ ‖x-d.ξ i‖
    IsH01Poisson Ω (fun x => ζi x*classicalPartial SU k x-transportCommutator ζi a.φ k x)
      (fun x => ζi x*classicalPartial a.φ k x) ∧
    IsH01Poisson Ω (fun x => ζi x*classicalPartial SV k x-transportCommutator ζi a.ψ k x)
      (fun x => ζi x*classicalPartial a.ψ k x) := by
  intro SU SV ζi
  obtain ⟨hu,hv⟩ := actual_nonlinear_correction_interior_C2 (hχ.of_le (by norm_num)) hnear a
  obtain ⟨hFU,hFV,_⟩ := actual_nonlinear_correction_source_C2 hχ hnear hp hq a
  obtain ⟨hPU,hPV⟩ := actual_nonlinear_correction_source_poisson a
  exact ⟨actual_radial_transport_isH01Poisson hΩ hb hρ (d.ξ i) (hinside i)
      hu (hFU.of_le (by norm_num)) hPU hζ hone hcut k,
    actual_radial_transport_isH01Poisson hΩ hb hρ (d.ξ i) (hinside i)
      hv (hFV.of_le (by norm_num)) hPV hζ hone hcut k⟩

end RadialPower.TransportCorrection

