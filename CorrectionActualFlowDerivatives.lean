import CorrectionOriginalDerivatives

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

namespace RadialPower.TransportCorrection

open ProjectedLinear Residual Residual.Spatial Matching LinearInverse
open Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_coordinate_flow_derivatives {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω)
    (Z : (Fin N → E) →
      ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ))
    (ξ : Fin N → E) (hZ : ContDiffAt ℝ 1 Z ξ)
    (hU : ContDiffOn ℝ 1 (closedDatumExtension (Z ξ).1.1) Ω)
    (hV : ContDiffOn ℝ 1 (closedDatumExtension (Z ξ).1.2) Ω)
    (ζ : ℝ → ℝ) (i : Fin N) (k : Fin 2)
    {x : E} (hx : x ∈ Ω)
    (X : ℝ → E) (hX0 : X 0 = x)
    (hX : HasDerivAt X
      (configurationTransportVelocity ζ ξ
        (configurationCoordinateDirection i k) x) 0) :
    HasDerivAt
      (fun t : ℝ =>
        closedDatumExtension
          (Z (ξ + t • configurationCoordinateDirection i k)).1.1 (X t))
      (actualCoordinateTransportU Z ζ ξ i k x) 0 ∧
    HasDerivAt
      (fun t : ℝ =>
        closedDatumExtension
          (Z (ξ + t • configurationCoordinateDirection i k)).1.2 (X t))
      (actualCoordinateTransportV Z ζ ξ i k x) 0 := by
  let v := configurationCoordinateDirection i k
  let DZ := fderiv ℝ Z ξ v
  have hγ : HasDerivAt (fun t : ℝ => ξ + t • v) v 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hD : HasDerivAt (fun t : ℝ => Z (ξ + t • v)) DZ 0 := by
    have hh : HasFDerivAt Z (fderiv ℝ Z ξ) (ξ + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using
        (hZ.differentiableAt (by norm_num)).hasFDerivAt
    exact hh.comp_hasDerivAt 0 hγ
  have hW : HasDerivAt (fun t : ℝ => (Z (ξ + t • v)).1) DZ.1 0 :=
    (ContinuousLinearMap.fst ℝ
      ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
      (Fin N × Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hD
  have hDU : HasDerivAt (fun t : ℝ => (Z (ξ + t • v)).1.1) DZ.1.1 0 :=
    (ContinuousLinearMap.fst ℝ
      (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hW
  have hDV : HasDerivAt (fun t : ℝ => (Z (ξ + t • v)).1.2) DZ.1.2 0 :=
    (ContinuousLinearMap.snd ℝ
      (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hW
  have hActualU :
      actualCoordinateTransportU Z ζ ξ i k x =
        closedDatumExtension DZ.1.1 x +
          ζ ‖x - ξ i‖ *
            classicalPartial (closedDatumExtension (Z ξ).1.1) k x :=
    (actual_coordinate_derivative_identities hΩ Z ξ hZ hU hV ζ i k).2.1 hx
  have hActualV :
      actualCoordinateTransportV Z ζ ξ i k x =
        closedDatumExtension DZ.1.2 x +
          ζ ‖x - ξ i‖ *
            classicalPartial (closedDatumExtension (Z ξ).1.2) k x :=
    (actual_coordinate_derivative_identities hΩ Z ξ hZ hU hV ζ i k).2.2 hx
  constructor
  · have hbase :
        DifferentiableAt ℝ
          (closedDatumExtension (Z (ξ + (0 : ℝ) • v)).1.1) (X 0) := by
      simpa only [hX0, zero_smul, add_zero] using
        (hU.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
    have hh := bcf_family_moving_hasDerivAt_interior hΩ
      (fun t : ℝ => (Z (ξ + t • v)).1.1) DZ.1.1 hDU X
      (configurationTransportVelocity ζ ξ
        (configurationCoordinateDirection i k) x)
      hX (by rw [hX0]; exact hx) hbase
    rw [hActualU]
    simpa only [hX0, zero_smul, add_zero, v,
      configurationTransportVelocity_coordinate, map_smul, smul_eq_mul,
      EuclideanSpace.basisFun_apply, classicalPartial] using hh
  · have hbase :
        DifferentiableAt ℝ
          (closedDatumExtension (Z (ξ + (0 : ℝ) • v)).1.2) (X 0) := by
      simpa only [hX0, zero_smul, add_zero] using
        (hV.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
    have hh := bcf_family_moving_hasDerivAt_interior hΩ
      (fun t : ℝ => (Z (ξ + t • v)).1.2) DZ.1.2 hDV X
      (configurationTransportVelocity ζ ξ
        (configurationCoordinateDirection i k) x)
      hX (by rw [hX0]; exact hx) hbase
    rw [hActualV]
    simpa only [hX0, zero_smul, add_zero, v,
      configurationTransportVelocity_coordinate, map_smul, smul_eq_mul,
      EuclideanSpace.basisFun_apply, classicalPartial] using hh

end RadialPower.TransportCorrection
