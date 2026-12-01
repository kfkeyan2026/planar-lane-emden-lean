import TransportCorrectionMomentIBP
import TransportCorrectionTestingSupport
import TransportCorrectionCommutatorBound

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.TransportCorrection
open ProjectedLinear Residual.Spatial
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- For the original multiplier and transport cutoff, the ordinary
differentiated constraint becomes the retained transported constraint.
All compact support and divergence cancellation facts are proved internally. -/
theorem actual_testing_transport_moment_identity {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ) (ξ : Fin N → E)
    (hinside : ∀j,ball (ξ j) (4*ρ) ⊆ Ω)
    (hsep : ∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {χ ζ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠr in 𝓝 (0:ℝ),χ r=1) (hχcut : ∀r,2*ρ ≤ r → χ r=0)
    (hζ : ContDiff ℝ 2 ζ) (hζone : ∀r,0 ≤ r → r ≤ 13*ρ/4 → ζ r=1)
    (hζcut : ∀r,7*ρ/2 ≤ r → ζ r=0)
    (δ : Fin N → ℝ) (i j : Fin N) (k h : Fin 2)
    {u Qp up : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hQp : IntegrableOn (fun x => Qp x*u x) Ω)
    (hup : IntegrableOn (fun x => translationTestingWeight χ (δ j) (ξ j) h x*up x) Ω)
    (hmoment : (∫x in Ω,Qp x*u x+translationTestingWeight χ (δ j) (ξ j) h x*up x)=0) :
    (∫x in Ω,translationTestingWeight χ (δ j) (ξ j) h x *
      (up x+ζ ‖x-ξ i‖*classicalPartial u k x)) =
      -(∫x in Ω,(Qp x+ζ ‖x-ξ i‖ *
        classicalPartial (translationTestingWeight χ (δ j) (ξ j) h) k x)*u x) := by
  obtain ⟨hc,hs⟩ := actual_testing_compact_inside hρ ξ hinside hχcut δ j h
  have hζrad : ContDiff ℝ 1 (fun x:E => ζ ‖x-ξ i‖) :=
    ((transport_radial_cutoff_contDiff hρ hζ hζone).comp
      (contDiff_id.sub contDiff_const)).of_le (by norm_num)
  have he := differentiated_moment_transport_identity hΩ
    (translationTestingWeight_contDiff hχ hnear (δ j) (ξ j) h) hc hs hζrad hu hQp hup hmoment k
  convert he using 1
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [transport_cutoff_fderiv_mul_testing_eq_zero hρ hsep hζone hζcut hχcut δ i j k h x,
      add_zero]

end RadialPower.TransportCorrection
