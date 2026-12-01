import MatchingImplicitQuantitative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric
namespace PlanarArxiv.Multicore

theorem perturbed_linear_distance_of_remainder_bound {Z:Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B:Z≃L[ℝ]Z) (E:Z→Z) (z₀:Z) {L ε:ℝ} (hL:0≤L)
    (hB:‖(B.symm:Z→L[ℝ]Z)‖≤L) (hsmall:L*ε≤1/2)
    {z w:Z} (hLip:‖E z-E w‖≤ε*‖z-w‖) :
    ‖z-w‖≤2*L*‖(-B (z-z₀)+E z)-(-B (w-z₀)+E w)‖ := by
  have hblock:‖z-w‖≤L*‖B (z-w)‖:=by
    calc
      _ = ‖B.symm (B (z-w))‖ := by rw [B.symm_apply_apply]
      _ ≤ ‖(B.symm:Z→L[ℝ]Z)‖*‖B (z-w)‖ := (B.symm:Z→L[ℝ]Z).le_opNorm _
      _ ≤ L*‖B (z-w)‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  have he:B (z-w)=(E z-E w)-((-B (z-z₀)+E z)-(-B (w-z₀)+E w)):=by
    simp only [map_sub]
    abel
  have hb:‖B (z-w)‖≤ε*‖z-w‖+‖(-B (z-z₀)+E z)-(-B (w-z₀)+E w)‖:=by
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hLip le_rfl)
  have hfinal:=hblock.trans (mul_le_mul_of_nonneg_left hb hL)
  have hhalf:=mul_le_mul_of_nonneg_right hsmall (norm_nonneg (z-w))
  nlinarith only [hfinal,hhalf]

/-- Quantitative comparison with an existing matching zero. This only
uses the inverse of the proved leading block and the derivative of the
actual remainder on the segment between the two states. -/
theorem perturbed_linear_residual_distance {Z:Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B:Z≃L[ℝ]Z) (E:Z→Z) (z₀:Z) {S L ε:ℝ} (hL:0≤L)
    (hB:‖(B.symm:Z→L[ℝ]Z)‖≤L) (hsmall:L*ε≤1/2)
    (hE:∀z∈closedBall (0:Z) S,DifferentiableAt ℝ E z)
    (hD:∀z∈closedBall (0:Z) S,‖fderiv ℝ E z‖≤ε)
    {z w:Z} (hz:z∈closedBall (0:Z) S) (hw:w∈closedBall (0:Z) S) :
    ‖z-w‖≤2*L*‖(-B (z-z₀)+E z)-(-B (w-z₀)+E w)‖ :=
  perturbed_linear_distance_of_remainder_bound B E z₀ hL hB hsmall
    ((convex_closedBall (0:Z) S).norm_image_sub_le_of_norm_fderiv_le hE hD hw hz)

end PlanarArxiv.Multicore
