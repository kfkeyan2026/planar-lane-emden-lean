import CorrectionCoordinateDerivatives
import CorrectionCircleNeighborhood
import CorrectionQuantitativeTransportBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

namespace RadialPower.TransportCorrection

open ProjectedLinear Residual Residual.Spatial Matching LinearInverse
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction

local notation "E" => EuclideanSpace ℝ (Fin 2)

def actualCoordinateTransportU {N : ℕ} {Ω : Set E}
    (Z : (Fin N → E) →
      ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ))
    (ζ : ℝ → ℝ) (ξ : Fin N → E) (i : Fin N) (k : Fin 2) : E → ℝ :=
  fun x => deriv
    (fun t : ℝ =>
      closedDatumExtension (Z (ξ + t • configurationCoordinateDirection i k)).1.1
        (x + t • configurationTransportVelocity ζ ξ
          (configurationCoordinateDirection i k) x)) 0

def actualCoordinateTransportV {N : ℕ} {Ω : Set E}
    (Z : (Fin N → E) →
      ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ))
    (ζ : ℝ → ℝ) (ξ : Fin N → E) (i : Fin N) (k : Fin 2) : E → ℝ :=
  fun x => deriv
    (fun t : ℝ =>
      closedDatumExtension (Z (ξ + t • configurationCoordinateDirection i k)).1.2
        (x + t • configurationTransportVelocity ζ ξ
          (configurationCoordinateDirection i k) x)) 0

def actualCoordinateMultiplierDerivative {N : ℕ} {Ω : Set E}
    (Z : (Fin N → E) →
      ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ))
    (ξ : Fin N → E) (i : Fin N) (k : Fin 2) : Fin N × Fin 2 → ℝ :=
  deriv (fun t : ℝ => (Z (ξ + t • configurationCoordinateDirection i k)).2) 0

theorem actual_coordinate_derivative_identities {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω)
    (Z : (Fin N → E) →
      ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ))
    (ξ : Fin N → E) (hZ : ContDiffAt ℝ 1 Z ξ)
    (hU : ContDiffOn ℝ 1 (closedDatumExtension (Z ξ).1.1) Ω)
    (hV : ContDiffOn ℝ 1 (closedDatumExtension (Z ξ).1.2) Ω)
    (ζ : ℝ → ℝ) (i : Fin N) (k : Fin 2) :
    let DZ := fderiv ℝ Z ξ (configurationCoordinateDirection i k)
    actualCoordinateMultiplierDerivative Z ξ i k = DZ.2 ∧
      EqOn (actualCoordinateTransportU Z ζ ξ i k)
        (fun x => closedDatumExtension DZ.1.1 x +
          ζ ‖x - ξ i‖ * classicalPartial (closedDatumExtension (Z ξ).1.1) k x) Ω ∧
      EqOn (actualCoordinateTransportV Z ζ ξ i k)
        (fun x => closedDatumExtension DZ.1.2 x +
          ζ ‖x - ξ i‖ * classicalPartial (closedDatumExtension (Z ξ).1.2) k x) Ω := by
  obtain ⟨hMultiplier, hTransport⟩ :=
    ambient_correction_coordinate_derivatives hΩ Z ξ hZ hU hV ζ i k
  refine ⟨?_, ?_, ?_⟩
  · simpa only [actualCoordinateMultiplierDerivative] using hMultiplier.deriv
  · intro x hx
    simpa only [actualCoordinateTransportU] using (hTransport x hx).1.deriv
  · intro x hx
    simpa only [actualCoordinateTransportV] using (hTransport x hx).2.deriv

theorem transport_bounds_transfer_eqOn {N : ℕ} {Ω : Set E} {ρ : ℝ}
    (hΩ : IsOpen Ω) (hρ : 0 < ρ) (ξ : Fin N → E)
    (hinside : ∀ i, ball (ξ i) (4 * ρ) ⊆ Ω)
    (hsep : ∀ i j, i ≠ j →
      Disjoint (ball (ξ i) (4 * ρ)) (ball (ξ j) (4 * ρ)))
    (u v f g : E → ℝ) (hu : EqOn u f Ω) (hv : EqOn v g Ω)
    (M : ℝ)
    (hSup : starGauge Ω (fun _ => 1) f + starGauge Ω (fun _ => 1) g ≤ M)
    (hPoint : ∀ x ∈ Ω, |f x| + |g x| ≤ M)
    (hCircle : ∀ j : Fin N, ∀ x : E, |‖x - ξ j‖ - 3 * ρ| < ρ / 8 →
      ContDiffAt ℝ 1 f x ∧ ContDiffAt ℝ 1 g x ∧
        |f x| + ‖fderiv ℝ f x‖ + |g x| + ‖fderiv ℝ g x‖ ≤ M) :
    starGauge Ω (fun _ => 1) u + starGauge Ω (fun _ => 1) v ≤ M ∧
      (∀ x ∈ Ω, |u x| + |v x| ≤ M) ∧
      ∀ j : Fin N, ∀ x : E, |‖x - ξ j‖ - 3 * ρ| < ρ / 8 →
        ContDiffAt ℝ 1 u x ∧ ContDiffAt ℝ 1 v x ∧
          |u x| + ‖fderiv ℝ u x‖ + |v x| + ‖fderiv ℝ v x‖ ≤ M := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearInverse.starGauge_eq_of_eqOn hu,
      LinearInverse.starGauge_eq_of_eqOn hv]
    exact hSup
  · intro x hx
    rw [hu hx, hv hx]
    exact hPoint x hx
  · intro j x hx
    obtain ⟨hball, _⟩ :=
      integration_circle_neighborhood_geometry hρ ξ hinside hsep j hx
    have hxΩ : x ∈ Ω := hball (mem_ball_self (by positivity))
    have huNear : u =ᶠ[𝓝 x] f := by
      filter_upwards [hΩ.mem_nhds hxΩ] with y hy
      exact hu hy
    have hvNear : v =ᶠ[𝓝 x] g := by
      filter_upwards [hΩ.mem_nhds hxΩ] with y hy
      exact hv hy
    obtain ⟨hf, hg, hbound⟩ := hCircle j x hx
    refine ⟨hf.congr_of_eventuallyEq huNear,
      hg.congr_of_eventuallyEq hvNear, ?_⟩
    rw [hu hxΩ, hv hxΩ, huNear.fderiv_eq, hvNear.fderiv_eq]
    exact hbound

end RadialPower.TransportCorrection
