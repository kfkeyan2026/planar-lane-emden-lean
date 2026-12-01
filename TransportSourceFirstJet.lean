import TransportResidualDerivative

set_option autoImplicit false

noncomputable section
open scoped Topology BigOperators

namespace RadialPower.Residual

theorem finite_source_residual_same_first_jet {n : ℕ} {p t₀ : ℝ}
    (hp : 1 < p) {u w : Fin n → ℝ → ℝ} {v z : ℝ → ℝ}
    (hu : ∀j,HasDerivAt (u j) (deriv (w j) t₀) t₀)
    (hv : HasDerivAt v (deriv z t₀) t₀)
    (hw : ∀j,DifferentiableAt ℝ (w j) t₀)
    (hz : DifferentiableAt ℝ z t₀)
    (huw : ∀j,u j t₀=w j t₀) (hvz : v t₀=z t₀) :
    HasDerivAt (fun t=>(∑j,(max (u j t) 0)^p)-(v t)^p)
      (deriv (fun t=>(∑j,(max (w j t) 0)^p)-(z t)^p) t₀) t₀ := by
  have hwd := finite_source_residual_hasDerivAt hp
    (fun j => (hw j).hasDerivAt) hz.hasDerivAt
  rw [hwd.deriv]
  simpa only [huw, hvz] using finite_source_residual_hasDerivAt hp hu hv

end RadialPower.Residual
