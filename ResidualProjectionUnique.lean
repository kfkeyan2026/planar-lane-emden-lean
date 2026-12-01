import ResidualProjectionPositiveActual

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace RadialPower.Residual
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The same actual Poisson data determine the continuous projection at every
point of the closed domain, independently of any chosen construction. -/
theorem classical_poisson_unique_on_closure {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {f P Q : Plane → ℝ}
    (hP : IsH01Poisson Ω f P) (hQ : IsH01Poisson Ω f Q)
    (hcP : ContinuousOn P (closure Ω)) (hcQ : ContinuousOn Q (closure Ω)) :
    EqOn P Q (closure Ω) := by
  exact continuous_weak_representatives_unique_on_closure hΩ hcP hcQ
    (hP.ae_unique hΩ hΩb hQ) Filter.EventuallyEq.rfl

end RadialPower.Residual
