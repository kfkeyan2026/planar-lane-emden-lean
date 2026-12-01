import IndividualPeaksPhysicalPeakTransport

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric
namespace RadialPower.FineScales
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem physical_max_of_normalized_max (U : Plane → ℝ) (ξ y : Plane)
    {δ q A r : ℝ} (hδ : 0 < δ) (hq : 0 < q) (hA : 0 < A)
    (hmax : IsMaxOn (fun z => q * (U (ξ + δ • z) / A - 1)) (closedBall 0 r) y) :
    IsMaxOn U (closedBall ξ (δ * r)) (ξ + δ • y) := by
  intro x hx
  let z := δ⁻¹ • (x - ξ)
  have hT : ξ + δ • z = x := by
    simp only [z, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    abel
  have hn : ‖z‖ = ‖x - ξ‖ / δ := by
    simp only [z, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ]
    ring
  have hz : z ∈ closedBall (0 : Plane) r := by
    rw [mem_closedBall, dist_zero_right, hn]
    apply (div_le_iff₀ hδ).mpr
    simpa only [mem_closedBall, dist_eq_norm, mul_comm] using hx
  have hh := hmax hz
  change q * (U (ξ + δ • z) / A - 1) ≤ q * (U (ξ + δ • y) / A - 1) at hh
  rw [hT] at hh
  have hdiv : U x / A ≤ U (ξ + δ • y) / A := by nlinarith
  exact (div_le_div_iff_of_pos_right hA).mp hdiv

end RadialPower.FineScales
