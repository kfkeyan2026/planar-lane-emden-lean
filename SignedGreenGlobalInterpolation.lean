import SignedGreenLocalInterpolation
import SignedGreenCompactInterpolation
set_option autoImplicit false
noncomputable section
open Set
namespace RadialPower.SignedGreen
open ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual original C4 domain supplies every chart and every local bound.
The global constants precede all functions and approximation parameters. -/
theorem original_domain_uniform_interpolation {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ C τ : ℝ, 0 < C ∧ 0 < τ ∧
      ∀ (f : E → ℝ) (A H : ℝ), 0 ≤ A → 0 ≤ H →
        ActualC2HolderBound β (closure Ω) f H →
        (∀ y ∈ closure Ω, |f y| ≤ A) →
        ∀ t : ℝ, 0 < t → t ≤ τ → ∀ y ∈ closure Ω,
          ‖fderivWithin ℝ f (closure Ω) y‖ ≤ C*(A/t+H*(2*t)^β*t) := by
  obtain ⟨C,τ,hC,hτ,hbound⟩ := SignedGreenCompactInterpolation.uniformize_of_isCompact
    hΩb.isCompact_closure (fun f y => ‖fderivWithin ℝ f (closure Ω) y‖)
    (fun f A H => ActualC2HolderBound β (closure Ω) f H ∧ ∀ y ∈ closure Ω, |f y| ≤ A) β
    (by
      intro x hx
      obtain ⟨U,C,τ,hC,hτ,hU,hxU,hb⟩ := original_domain_local_interpolation hΩ hΩb hgraph hβ hβ1 hx
      exact ⟨U,C,τ,hC,hτ,hU,hxU,fun f A H hA hH hP => hb f A H hA hH hP.1 hP.2⟩)
  exact ⟨C,τ,hC,hτ,fun f A H hA hH hf hv => hbound f A H hA hH ⟨hf,hv⟩⟩

end RadialPower.SignedGreen
