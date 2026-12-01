import LinearTangentGraphCurve

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
namespace RadialPower.ProjectedLinear

/-- Actual C4 regularity of the original graph residual after tangent rotation. -/
theorem tangentSide_contDiffAt {ψ : ℝ→ℝ} {c : ℝ} (hψ : ContDiffAt ℝ 4 ψ c) :
    ContDiffAt ℝ 4 (tangentSide ψ c) (0,0) := by
  unfold tangentSide
  apply ContDiffAt.sub
  · fun_prop
  · have h : ContDiffAt ℝ 4 ψ
        (c+tangentCos (deriv ψ c)*(0:ℝ)-tangentSin (deriv ψ c)*(0:ℝ)) := by
      simpa only [mul_zero,add_zero,sub_zero] using hψ
    exact h.comp (0,0) (by fun_prop)

/-- The true vertical derivative of the original residual is positive
 after tangent rotation; no side-preservation condition is assumed. -/
theorem tangentSide_vertical_positive {ψ : ℝ→ℝ} {c : ℝ} (hψ : ContDiffAt ℝ 4 ψ c) :
    0<fderiv ℝ (tangentSide ψ c) (0,0) (0,1) := by
  let a := tangentCos (deriv ψ c)
  let b := tangentSin (deriv ψ c)
  let m := deriv ψ c
  have hdψ : HasDerivAt ψ m (c-b*(0:ℝ)) := by
    simpa only [mul_zero,sub_zero] using (hψ.differentiableAt (by norm_num)).hasDerivAt
  have hi : HasDerivAt (fun t : ℝ => c-b*t) (-b) 0 := by
    convert! (hasDerivAt_const (0:ℝ) c).sub ((hasDerivAt_id 0).const_mul b) using 1
    simp only [mul_one,zero_sub]
  have ho : HasDerivAt (fun t : ℝ => ψ c+a*t) a 0 := by
    convert! ((hasDerivAt_id (0:ℝ)).const_mul a).const_add (ψ c) using 1
    simp only [mul_one]
  have hd : HasDerivAt (fun t : ℝ => tangentSide ψ c (0,t)) (a+b*m) 0 := by
    convert! ho.sub (hdψ.comp 0 hi) using 1
    · funext t
      simp [tangentSide,a,b,Function.comp_def]
    · ring
  have hpair : HasDerivAt (fun t : ℝ => ((0:ℝ),t)) (0,1) 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id 0)
  have hchain := ((tangentSide_contDiffAt hψ).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hpair
  have he : fderiv ℝ (tangentSide ψ c) (0,0) (0,1)=a+b*m := hchain.unique hd
  rw [he]
  have hab : b=m*a := tangentSin_eq_mul m
  have ha : 0<a := tangentCos_pos m
  rw [hab]
  have hm : a+m*a*m=a*(1+m^2) := by ring
  rw [hm]
  exact mul_pos ha (by positivity)

end RadialPower.ProjectedLinear
