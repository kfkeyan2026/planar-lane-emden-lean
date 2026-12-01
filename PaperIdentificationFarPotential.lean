import PaperLogPotentialDifferentiability

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Sources outside four physical radii give a true centered potential
whose derivatives on three radii are bounded by the actual source mass.
The L-infinity bound is needed only to justify differentiation, and does
not enter the resulting constant. -/
theorem far_source_centered_potential_C1 {g : Plane→ℝ}
    (hg : AEStronglyMeasurable g volume) (hi : Integrable g)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᵐz ∂volume,|g z| ≤ M)
    (hw : Integrable (fun z=>(1+|Real.log ‖z‖|)*|g z|))
    {r : ℝ} (hr : 0 < r) (hz : ∀z,‖z‖ < 4*r → g z=0) :
    (∀x∈closedBall (0:Plane) (3*r),
      DifferentiableAt ℝ (bridgePotential g) x ∧
      ‖fderiv ℝ (bridgePotential g) x‖ ≤ (1/(2*Real.pi*r))*(∫z,|g z|)) ∧
    (∀x∈closedBall (0:Plane) (3*r),∀y∈closedBall (0:Plane) (3*r),
      |bridgePotential g x-bridgePotential g y| ≤ (1/(2*Real.pi*r))*(∫z,|g z|)*‖x-y‖) := by
  have hlocal (x:Plane) (hx:x∈closedBall (0:Plane) (3*r)) :
      DifferentiableAt ℝ (bridgePotential g) x ∧
      ‖fderiv ℝ (bridgePotential g) x‖ ≤ (1/(2*Real.pi*r))*(∫z,|g z|) := by
    obtain ⟨hI,hD⟩ := bridgePotential_hasFDerivAt g hg hi M hM hb hw x
    have hpoint (z:Plane) : ‖(g z*(‖x-z‖^2)⁻¹) • (x-z)‖ ≤ (1/r)*|g z| := by
      by_cases h : ‖z‖ < 4*r
      · simp only [hz z h,zero_mul,zero_smul,norm_zero,abs_zero,mul_zero,le_refl]
      · have hx' : ‖x‖ ≤ 3*r := by simpa only [mem_closedBall,dist_zero_right] using hx
        have ht : ‖z‖ ≤ ‖x‖+‖x-z‖ := by
          have hh := norm_add_le x (z-x)
          simpa only [add_sub_cancel,norm_sub_rev z x] using hh
        have hd : r ≤ ‖x-z‖ := by linarith [le_of_not_gt h]
        have hd0 : 0 < ‖x-z‖ := hr.trans_le hd
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖x-z‖))]
        have he : |g z| *(‖x-z‖^2)⁻¹*‖x-z‖ = |g z|/‖x-z‖ := by field_simp
        rw [he]
        simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using
          div_le_div_of_nonneg_left (abs_nonneg (g z)) hr hd
    have hn : ‖∫z,(g z*(‖x-z‖^2)⁻¹) • (x-z)‖ ≤ (1/r)*(∫z,|g z|) := by
      have h := (norm_integral_le_integral_norm _).trans
        (integral_mono_ae hI.norm (hi.norm.const_mul (1/r)) (Eventually.of_forall hpoint))
      simpa only [integral_const_mul,Real.norm_eq_abs] using h
    refine ⟨hD.differentiableAt,?_⟩
    rw [hD.fderiv,innerSL_apply_norm,norm_smul,Real.norm_eq_abs,
      abs_neg,abs_of_pos (inv_pos.mpr (by positivity : 0 < 2*Real.pi))]
    exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by ring)
  refine ⟨hlocal,?_⟩
  intro x hx y hy
  have ht := (convex_closedBall (0:Plane) (3*r)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz=>(hlocal z hz).1) (fun z hz=>(hlocal z hz).2) hy hx
  simpa only [Real.norm_eq_abs] using ht

end PlanarArxiv.Multicore
