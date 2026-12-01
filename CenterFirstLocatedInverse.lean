import CenterFirstQuantitativeInverse

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations

/-- The chosen zero may already have its genuine C/p location from the
existence theorem. Only the actual canonical Taylor and S difference are
used here; no first-order displacement is assumed. -/
theorem located_zero_first_order_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G S F : E → E) (H : E ≃L[ℝ] E) {x₀ x : E}
    {L Ls B A C p c : ℝ}
    (hL : 0 ≤ L) (hLs : 0 ≤ Ls) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hp : 0 < p) (hc : |c| ≤ C)
    (hG₀ : G x₀ = 0) (hzero : F x = 0)
    (hloc : ‖x-x₀‖ ≤ B/p)
    (htaylor : ‖G x-G x₀-H (x-x₀)‖ ≤ L*‖x-x₀‖^2)
    (hS : ‖S x-S x₀‖ ≤ Ls*‖x-x₀‖)
    (hrem : ‖F x-G x+(c/p) • S x‖ ≤ A/p^2) :
    ‖x-x₀-(c/p) • H.symm (S x₀)‖ ≤
      (‖H.symm.toContinuousLinearMap‖*(L*B^2+C*Ls*B+A))/p^2 := by
  have hcp : |c/p| ≤ C/p := by
    rw [abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right hc hp.le
  have hCp : 0 ≤ C/p := div_nonneg hC hp.le
  have hres : ‖G x-(c/p) • S x‖ ≤ A/p^2 := by
    have he : G x-(c/p) • S x = -(F x-G x+(c/p) • S x) := by rw [hzero]; abel
    rw [he, norm_neg]
    exact hrem
  have ht : ‖H (x-x₀)-G x‖ ≤ L*‖x-x₀‖^2 := by
    rw [hG₀, sub_zero] at htaylor
    rw [norm_sub_rev]
    exact htaylor
  have hquad : L*‖x-x₀‖^2 ≤ (L*B^2)/p^2 := by
    have hs : ‖x-x₀‖^2 ≤ (B/p)^2 := sq_le_sq₀ (norm_nonneg _) (div_nonneg hB hp.le) |>.2 hloc
    calc
      L*‖x-x₀‖^2 ≤ L*(B/p)^2 := mul_le_mul_of_nonneg_left hs hL
      _ = (L*B^2)/p^2 := by ring
  have hlast : ‖(c/p) • (S x-S x₀)‖ ≤ (C*Ls*B)/p^2 := by
    calc
      ‖(c/p) • (S x-S x₀)‖ = |c/p| * ‖S x-S x₀‖ := norm_smul _ _
      _ ≤ (C/p)*(Ls*‖x-x₀‖) := mul_le_mul hcp hS (norm_nonneg _) hCp
      _ ≤ (C/p)*(Ls*(B/p)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hloc hLs) hCp
      _ = (C*Ls*B)/p^2 := by ring
  have hforward : ‖H (x-x₀)-(c/p) • S x₀‖ ≤ (L*B^2+C*Ls*B+A)/p^2 := by
    calc
      ‖H (x-x₀)-(c/p) • S x₀‖ =
          ‖(H (x-x₀)-G x)+(G x-(c/p) • S x)+(c/p) • (S x-S x₀)‖ := by
        congr 1
        rw [smul_sub]
        abel
      _ ≤ ‖H (x-x₀)-G x‖+‖G x-(c/p) • S x‖+‖(c/p) • (S x-S x₀)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (L*B^2)/p^2+A/p^2+(C*Ls*B)/p^2 :=
        add_le_add (add_le_add (ht.trans hquad) hres) hlast
      _ = (L*B^2+C*Ls*B+A)/p^2 := by ring
  calc
    ‖x-x₀-(c/p) • H.symm (S x₀)‖ = ‖H.symm (H (x-x₀)-(c/p) • S x₀)‖ := by
      rw [map_sub, map_smul, H.symm_apply_apply]
    _ ≤ ‖H.symm.toContinuousLinearMap‖*‖H (x-x₀)-(c/p) • S x₀‖ :=
      H.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖H.symm.toContinuousLinearMap‖*((L*B^2+C*Ls*B+A)/p^2) :=
      mul_le_mul_of_nonneg_left hforward (norm_nonneg _)
    _ = (‖H.symm.toContinuousLinearMap‖*(L*B^2+C*Ls*B+A))/p^2 := by ring

end RadialPower.ReducedEquations
