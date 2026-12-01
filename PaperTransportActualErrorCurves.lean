import PaperConstructionErrors
import PaperTransportGeometricCurveSum
import TransportGeometricCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Matching Matching.C1Algebra MatchingGreen ProjectionCell ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Literal U/V geometric errors along arbitrary differentiable matching
data curves with bounded value and velocity. The actual radial coefficients
and all centered Green transport estimates are derived internally. -/
theorem uniform_actual_error_curves {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u E M ρ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hE : 0≤E) (hM : 0≤M)
    {K : Set (Fin n → Plane)} (hK : IsCompact K) (hρ : 0<ρ)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃ P C : ℝ, 1<P ∧ 0<C ∧ ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
    ∀ ξ ∈ K, ∀ z : ℝ → Fin n → ℝ×ℝ, DifferentiableAt ℝ z 0 →
    (∀ j, |(z 0 j).1|≤E ∧ |(z 0 j).2|≤E) → ‖deriv z 0‖≤M →
    ∀ v : Fin n → Plane, ‖v‖≤1 → ∀ i : Fin n, ∀ x ∈ ball (ξ i) (3*ρ),
      BoundAt (fun t : ℝ => actualErrorU hΩ hb hgraph p κ (ξ+t • v) (z t) i (x+t • v i))
        0 (C*‖x-ξ i‖) ∧
      BoundAt (fun t : ℝ => actualErrorV hΩ hb hgraph p κ (ξ+t • v) (z t) i (x+t • v i))
        0 (C*‖x-ξ i‖) := by
  obtain ⟨P,D,hP,hD,hcoeff⟩ := uniform_actual_geometric_coefficient_curves hJ hk₀ hk hE hM
  obtain ⟨B,hB,hkernel⟩ := canonical_centered_kernel_curves hΩ hb hgraph hK hρ hinside hsep
  let C := 1+(n:ℝ)*(4*Real.pi*D*B)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ hp hκ ξ hξ z hz hzval hzvel v hv i x hx
  have hc := hcoeff p κ (p*concentrationRate κ) hp hκ n z hz hzval hzvel
  have hkern (j : Fin n) := hkernel ξ hξ i j x hx (v i) (v j)
    ((norm_le_pi_norm v i).trans hv) ((norm_le_pi_norm v j).trans hv)
  have hu := geometricError_curve_bound hΩ hb hgraph
    (fun t j => amplitudeU p (κ*p) (p*concentrationRate κ+(z t j).1))
    (fun t j => (shiftedCoefficient p κ (z t j).2).1.1) ξ v i x
    (hc i i).1 (fun j => (hc i j).2.2.1) hkern
  have hv' := geometricError_curve_bound hΩ hb hgraph
    (fun t j => amplitudeV p (κ*p) (p*concentrationRate κ+(z t j).1))
    (fun t j => (shiftedCoefficient p κ (z t j).2).1.2) ξ v i x
    (hc i i).2.1 (fun j => (hc i j).2.2.2) hkern
  have hle : (n:ℝ)*(4*Real.pi*D*B)*‖x-ξ i‖ ≤ C*‖x-ξ i‖ := by
    dsimp [C]
    nlinarith [norm_nonneg (x-ξ i)]
  exact ⟨hu.mono hle,hv'.mono hle⟩

end PlanarArxiv.Construction
