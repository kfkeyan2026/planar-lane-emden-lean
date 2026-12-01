import PaperGroundStateWeightedDensity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory ContinuousLinearMap
namespace PlanarArxiv.GroundStateIndex

/-- The explicit orthogonal correction stays in the dense range. Thus
the contraction estimate proved for bounded directions extends to the
whole codimension-one hyperplane, including possible equality directions. -/
theorem contraction_hyperplane_of_denseRange
    {Z Y W:Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L:Z→L[ℝ]Y) (hL:DenseRange L) (e₀:Z) {e:Y} (he:L e₀=e) (hne:e≠0)
    (B:Y→L[ℝ]W)
    (hb:∀k:Z,inner ℝ e (L k)=0→‖B (L k)‖≤‖L k‖) :
    ∀x:Y,inner ℝ e x=0→‖B x‖≤‖x‖ := by
  let P:Y→Y:=fun x=>x-(inner ℝ e x/‖e‖^2) • e
  have hP:Continuous P:=by fun_prop
  have hN:‖e‖^2≠0:=pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have horth (x:Y):inner ℝ e (P x)=0:=by
    dsimp[P]
    rw[inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hN,sub_self]
  have hLP (k:Z):L (k-(inner ℝ e (L k)/‖e‖^2) • e₀)=P (L k):=by
    simp only[map_sub,map_smul,he,P]
  have hbound (x:Y):‖B (P x)‖≤‖P x‖:=by
    apply hL.induction_on (p:=fun y=>‖B (P y)‖≤‖P y‖) x
      (isClosed_le (B.continuous.comp hP).norm hP.norm)
    intro k
    have hh:=hb (k-(inner ℝ e (L k)/‖e‖^2) • e₀) (by rw[hLP];exact horth _)
    rwa[hLP] at hh
  intro x hx
  have hPx:P x=x:=by simp only[P,hx,zero_div,zero_smul,sub_zero]
  simpa only[hPx] using hbound x

end PlanarArxiv.GroundStateIndex
