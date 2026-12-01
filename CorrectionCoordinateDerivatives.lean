import TransportCorrectionOperatorIdentities

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.TransportCorrection
open ProjectedLinear Residual.Spatial Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual ambient same-branch C1 representative has genuine coordinate
transport derivatives and a genuine derivative of its multiplier vector.
The spatial path is exactly the manuscript's configuration transport. -/
theorem ambient_correction_coordinate_derivatives {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω)
    (Z : (Fin N → E) → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ))
    (ξ : Fin N → E) (hZ : ContDiffAt ℝ 1 Z ξ)
    (hU : ContDiffOn ℝ 1 (closedDatumExtension (Z ξ).1.1) Ω)
    (hV : ContDiffOn ℝ 1 (closedDatumExtension (Z ξ).1.2) Ω)
    (ζ : ℝ → ℝ) (i : Fin N) (k : Fin 2) :
    let v := configurationCoordinateDirection i k
    let DZ := fderiv ℝ Z ξ v
    HasDerivAt (fun t : ℝ => (Z (ξ+t • v)).2) DZ.2 0 ∧
    ∀ x ∈ Ω,
      HasDerivAt (fun t : ℝ => closedDatumExtension (Z (ξ+t • v)).1.1
        (x+t • configurationTransportVelocity ζ ξ v x))
        (closedDatumExtension DZ.1.1 x+ζ ‖x-ξ i‖*classicalPartial (closedDatumExtension (Z ξ).1.1) k x) 0 ∧
      HasDerivAt (fun t : ℝ => closedDatumExtension (Z (ξ+t • v)).1.2
        (x+t • configurationTransportVelocity ζ ξ v x))
        (closedDatumExtension DZ.1.2 x+ζ ‖x-ξ i‖*classicalPartial (closedDatumExtension (Z ξ).1.2) k x) 0 := by
  intro v DZ
  have hγ : HasDerivAt (fun t : ℝ => ξ+t • v) v 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add ξ
  have hD : HasDerivAt (fun t : ℝ => Z (ξ+t • v)) DZ 0 := by
    have hh : HasFDerivAt Z (fderiv ℝ Z ξ) (ξ+(0:ℝ) • v) := by
      simpa only [zero_smul,add_zero] using (hZ.differentiableAt (by norm_num)).hasFDerivAt
    exact hh.comp_hasDerivAt 0 hγ
  have hW : HasDerivAt (fun t : ℝ => (Z (ξ+t • v)).1) DZ.1 0 :=
    (ContinuousLinearMap.fst ℝ ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
      (Fin N × Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hD
  have hDU : HasDerivAt (fun t : ℝ => (Z (ξ+t • v)).1.1) DZ.1.1 0 :=
    (ContinuousLinearMap.fst ℝ (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hW
  have hDV : HasDerivAt (fun t : ℝ => (Z (ξ+t • v)).1.2) DZ.1.2 0 :=
    (ContinuousLinearMap.snd ℝ (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hW
  refine ⟨(ContinuousLinearMap.snd ℝ ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
    (Fin N × Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hD,?_⟩
  intro x hx
  constructor
  · exact bcf_coordinate_transport_hasDerivAt hΩ _ DZ.1.1 hDU
      (fun β => closedDatumExtension (Z β).1.1) ξ ζ i k
      (Filter.Eventually.of_forall (fun _ _ _ => rfl)) hU hx
  · exact bcf_coordinate_transport_hasDerivAt hΩ _ DZ.1.2 hDV
      (fun β => closedDatumExtension (Z β).1.2) ξ ζ i k
      (Filter.Eventually.of_forall (fun _ _ _ => rfl)) hV hx

end RadialPower.TransportCorrection
