import TransportGlobalSourceAssembly
import PaperTransportActualResidualIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak LinearInverse
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- This assembly concerns the actual Laplacian residual and original
weighted supremum. The remaining inputs are the three separately proved
local/far/exterior source estimates and the genuine curve derivatives. -/
theorem actual_transported_residual_star_from_estimates {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    {p κ ρ σ ε m η A B D : ℝ} (hp : 1 < p) (hq : 1 < κ*p)
    (hρ : 0 < ρ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hηm : η ≤ m-2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ξ : ℝ → Fin n → Plane) (z : ℝ → Fin n → ℝ×ℝ)
    (RU RV : ℝ → Fin n → Plane → ℝ) (X : Plane → ℝ → Plane)
    (δ : Fin n → ℝ) (hδ : ∀ i,0 < δ i)
    (hsep : ∀ i j,i ≠ j → Disjoint (ball (ξ 0 i) (4*ρ)) (ball (ξ 0 j) (4*ρ)))
    (hnear : ∀ x ∈ Ω,∀ᶠ t in 𝓝 (0:ℝ),X x t ∈ Ω ∧
      ActualProjectionSpec hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t)) :
    let u := fun j x t => matchedCellU p κ hp hq (ξ t) (z t) j (X x t)
    let v := fun j x t => matchedCellV p κ hp hq (ξ t) (z t) j (X x t)
    let U := fun x t => ∑ j,matchedProjectionU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) j (X x t)
    let V := fun x t => ∑ j,matchedProjectionV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) j (X x t)
    (∀ x ∈ Ω,∀ i,DifferentiableAt ℝ (u i x) 0) →
    (∀ x ∈ Ω,∀ i,DifferentiableAt ℝ (v i x) 0) →
    (∀ x ∈ Ω,DifferentiableAt ℝ (U x) 0) →
    (∀ x ∈ Ω,DifferentiableAt ℝ (V x) 0) →
    (∀ x ∈ Ω,∀ i,x ∈ ball (ξ 0 i) (3*ρ) →
      (|deriv (fun t => (V x t)^p-(max (v i x t) 0)^p) 0|+
        |deriv (fun t => (U x t)^(κ*p)-(max (u i x t) 0)^(κ*p)) 0|)/
        scaledBubbleWeight σ (δ i) (ξ 0 i) x ≤ A*ε^η/p) →
    (∀ x ∈ Ω,∀ i,ρ ≤ ‖x-ξ 0 i‖ →
      |deriv (fun t => (max (v i x t) 0)^p) 0|+
        |deriv (fun t => (max (u i x t) 0)^(κ*p)) 0| ≤ B*ε^(m-2)/p) →
    (∀ x ∈ Ω,(∀ i,ρ ≤ ‖x-ξ 0 i‖) →
      |deriv (fun t => (V x t)^p) 0|+|deriv (fun t => (U x t)^(κ*p)) 0| ≤ D*ε^η/p) →
    let w := residualWeight σ δ (ξ 0)
    let f := fun x => deriv (fun t => projectedResidualU hΩ hb hgraph p κ hp hq
      (ξ t) (z t) (RU t) (RV t) (X x t)) 0
    let g := fun x => deriv (fun t => projectedResidualV hΩ hb hgraph p κ hp hq
      (ξ t) (z t) (RU t) (RV t) (X x t)) 0
    BddAbove ((fun x => |f x|/w x) '' Ω) ∧
    BddAbove ((fun x => |g x|/w x) '' Ω) ∧
    starGauge Ω w f+starGauge Ω w g ≤ 2*(A+(n:ℝ)*B+D)*ε^η/p := by
  dsimp only
  intro hu hv hU hV hcore hfar hext
  have hh := global_transported_source_star_bound hp hq hρ hε hε1 hηm hA hB hD
    (ξ 0) δ hδ hsep
    (fun j x t => matchedCellU p κ hp hq (ξ t) (z t) j (X x t))
    (fun j x t => matchedCellV p κ hp hq (ξ t) (z t) j (X x t))
    (fun x t => ∑ j,matchedProjectionU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) j (X x t))
    (fun x t => ∑ j,matchedProjectionV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) j (X x t))
    hu hv hU hV hcore hfar hext
  dsimp only at hh
  have hfu := Set.image_congr (fun x hx => congrArg
    (fun a : ℝ => |a|/residualWeight σ δ (ξ 0) x)
    (actual_projected_residual_derivative_identity hΩ hb hgraph p κ hp hq ξ z RU RV (X x) 0
      (hnear x hx)).1)
  have hgv := Set.image_congr (fun x hx => congrArg
    (fun a : ℝ => |a|/residualWeight σ δ (ξ 0) x)
    (actual_projected_residual_derivative_identity hΩ hb hgraph p κ hp hq ξ z RU RV (X x) 0
      (hnear x hx)).2)
  unfold starGauge at hh ⊢
  rw [hfu,hgv]
  exact hh

end PlanarArxiv.Construction
