import TransportSourceFirstJet
import PaperTransportActualResidualIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak LinearInverse
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Nearby actual projection equations transfer the same first jets of cells
and projected sums to the literal Laplacian residual along two evaluation
curves. No differentiability or derivative identity of the residual is assumed. -/
theorem actual_projected_residual_same_curve_jet {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : ℝ→Fin n→Plane) (z : ℝ→Fin n→ℝ×ℝ)
    (RU RV : ℝ→Fin n→Plane→ℝ) (X Y : ℝ→Plane) (t₀ : ℝ)
    (hXY : X t₀=Y t₀)
    (hnearX : ∀ᶠt in 𝓝 t₀,X t∈Ω ∧
      ActualProjectionSpec hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t))
    (hnearY : ∀ᶠt in 𝓝 t₀,Y t∈Ω ∧
      ActualProjectionSpec hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t))
    (hcellUX : ∀j,HasDerivAt (fun t=>matchedCellU p κ hp hq (ξ t) (z t) j (X t))
      (deriv (fun t=>matchedCellU p κ hp hq (ξ t) (z t) j (Y t)) t₀) t₀)
    (hcellVX : ∀j,HasDerivAt (fun t=>matchedCellV p κ hp hq (ξ t) (z t) j (X t))
      (deriv (fun t=>matchedCellV p κ hp hq (ξ t) (z t) j (Y t)) t₀) t₀)
    (hcellUY : ∀j,DifferentiableAt ℝ (fun t=>matchedCellU p κ hp hq (ξ t) (z t) j (Y t)) t₀)
    (hcellVY : ∀j,DifferentiableAt ℝ (fun t=>matchedCellV p κ hp hq (ξ t) (z t) j (Y t)) t₀)
    (hsumUX : HasDerivAt (fun t=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) j (X t))
      (deriv (fun t=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) j (Y t)) t₀) t₀)
    (hsumVX : HasDerivAt (fun t=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) j (X t))
      (deriv (fun t=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) j (Y t)) t₀) t₀)
    (hsumUY : DifferentiableAt ℝ (fun t=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) j (Y t)) t₀)
    (hsumVY : DifferentiableAt ℝ (fun t=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) j (Y t)) t₀) :
    HasDerivAt (fun t=>projectedResidualU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t) (X t))
      (deriv (fun t=>projectedResidualU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t) (Y t)) t₀) t₀ ∧
    HasDerivAt (fun t=>projectedResidualV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t) (X t))
      (deriv (fun t=>projectedResidualV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t) (Y t)) t₀) t₀ := by
  have hU:=finite_source_residual_same_first_jet hp hcellVX hsumVX hcellVY hsumVY
    (fun j=>by rw [hXY]) (by rw [hXY])
  have hV:=finite_source_residual_same_first_jet hq hcellUX hsumUX hcellUY hsumUY
    (fun j=>by rw [hXY]) (by rw [hXY])
  have hid:=actual_projected_residual_derivative_identity hΩ hb hgraph p κ hp hq ξ z RU RV Y t₀ hnearY
  rw [←hid.1] at hU
  rw [←hid.2] at hV
  constructor
  · apply hU.congr_of_eventuallyEq
    filter_upwards [hnearX] with t ht
    exact (projected_residual_source_identity hΩ hb hgraph p κ hp hq
      (ξ t) (z t) (RU t) (RV t)
      (fun j=>⟨(ht.2 j).1,(ht.2 j).2.1,(ht.2 j).2.2.1,(ht.2 j).2.2.2.1⟩) (X t) ht.1).1
  · apply hV.congr_of_eventuallyEq
    filter_upwards [hnearX] with t ht
    exact (projected_residual_source_identity hΩ hb hgraph p κ hp hq
      (ξ t) (z t) (RU t) (RV t)
      (fun j=>⟨(ht.2 j).1,(ht.2 j).2.1,(ht.2 j).2.2.1,(ht.2 j).2.2.2.1⟩) (X t) ht.1).2.1

end PlanarArxiv.Construction
