import SignedGreenConvexUniformLimit
import Mathlib.Topology.ContinuousMap.Compact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.SignedGreen

theorem chart_uniform_derivative_limit
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hSc : IsCompact S) (hS : Convex ℝ S)
    (T : E ≃ₜ E) (hT : ContDiff ℝ 1 T) (hTi : Differentiable ℝ T.symm)
    {f : ℕ → E → F} {D : ℕ → E → E →L[ℝ] F}
    {g : E → F} {G : E → E →L[ℝ] F}
    (hd : ∀ n x, x ∈ T '' S → HasFDerivWithinAt (f n) (D n x) (T '' S) x)
    (hfg : ∀ x ∈ T '' S, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hDG : TendstoUniformlyOn D G atTop (T '' S))
    (hG : ContinuousOn G (T '' S))
    {x : E} (hx : x ∈ T '' S) : HasFDerivWithinAt g (G x) (T '' S) x := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  have hmap : MapsTo T S (T '' S) := fun y hy => ⟨y,hy,rfl⟩
  have himap : MapsTo T.symm (T '' S) S := by
    rintro y ⟨z,hz,rfl⟩
    simpa using hz
  let A : C(S,E →L[ℝ] E) := ⟨fun y => fderiv ℝ T y,
    (hT.continuous_fderiv one_ne_zero).comp continuous_subtype_val⟩
  let C : ℝ := ‖A‖+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hAb (y : E) (hy : y ∈ S) : ‖fderiv ℝ T y‖ ≤ C :=
    (ContinuousMap.norm_coe_le_norm A ⟨y,hy⟩).trans (by dsimp [C]; linarith)
  let Dp : ℕ → E → E →L[ℝ] F := fun n y => (D n (T y)).comp (fderiv ℝ T y)
  let Gp : E → E →L[ℝ] F := fun y => (G (T y)).comp (fderiv ℝ T y)
  have hDp : TendstoUniformlyOn Dp Gp atTop S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hDG (ε/C) (div_pos hε hC)] with n hn y hy
    have hb := hn (T y) (hmap hy)
    rw [dist_eq_norm] at hb ⊢
    change ‖(G (T y)).comp (fderiv ℝ T y)-(D n (T y)).comp (fderiv ℝ T y)‖ < ε
    rw [← ContinuousLinearMap.sub_comp]
    calc
      _ ≤ ‖G (T y)-D n (T y)‖*‖fderiv ℝ T y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖G (T y)-D n (T y)‖*C := mul_le_mul_of_nonneg_left (hAb y hy) (norm_nonneg _)
      _ < (ε/C)*C := mul_lt_mul_of_pos_right hb hC
      _ = ε := div_mul_cancel₀ ε hC.ne'
  have hGp : ContinuousOn Gp S :=
    (hG.comp T.continuous.continuousOn hmap).clm_comp (hT.continuous_fderiv one_ne_zero).continuousOn
  have hder (n : ℕ) (y : E) (hy : y ∈ S) :
      HasFDerivWithinAt (fun z => f n (T z)) (Dp n y) S y :=
    (hd n (T y) (hmap hy)).comp y
      (hT.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt hmap
  have hp := uniform_derivative_limit_on_convex hS hder
    (fun y hy => hfg (T y) (hmap hy)) hDp hGp (himap hx)
  have hback := hp.comp x (hTi x).hasFDerivAt.hasFDerivWithinAt himap
  have hinv : (fderiv ℝ T (T.symm x)).comp (fderiv ℝ T.symm x) = ContinuousLinearMap.id ℝ E := by
    have hh := (hT.differentiable one_ne_zero (T.symm x)).hasFDerivAt.comp x (hTi x).hasFDerivAt
    have he : (T : E → E) ∘ T.symm = id := by ext y; simp
    rw [he] at hh
    exact hh.unique (hasFDerivAt_id x)
  simpa only [Function.comp_def,T.apply_symm_apply,Gp,ContinuousLinearMap.comp_assoc,
    hinv,ContinuousLinearMap.comp_id] using hback

end RadialPower.SignedGreen

