import LinearEulerLaplacian
import RadialLaplacian
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Filter InnerProductSpace
open scoped Topology ContDiff

namespace RadialPower.ProjectedLinear

local notation "Plane" => RadialLaplacian.Plane

private lemma translated_log_differentiable (ξ x : Plane) (hx : x ≠ ξ) :
    DifferentiableAt ℝ (fun y : Plane => Real.log ‖y - ξ‖) x := by
  have hn : DifferentiableAt ℝ (fun y : Plane => ‖y‖) (x - ξ) :=
    (contDiffAt_norm ℝ (sub_ne_zero.mpr hx) :
      ContDiffAt ℝ 2 (fun y : Plane => ‖y‖) (x - ξ)).differentiableAt
        (by norm_num)
  exact (hn.comp x (differentiableAt_id.sub_const ξ)).log
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))

theorem euler_translated_log (ξ x : Plane) (hx : x ≠ ξ) :
    fderiv ℝ (fun y : Plane => Real.log ‖y - ξ‖) x (x - ξ) = 1 := by
  have hx0 : x - ξ ≠ 0 := sub_ne_zero.mpr hx
  have hn0 : ‖x - ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hn : DifferentiableAt ℝ (fun y : Plane => ‖y‖) (x - ξ) :=
    (contDiffAt_norm ℝ hx0 :
      ContDiffAt ℝ 2 (fun y : Plane => ‖y‖) (x - ξ)).differentiableAt
        (by norm_num)
  have ht : HasFDerivAt (fun y : Plane => y - ξ)
      (ContinuousLinearMap.id ℝ Plane) x := by
    simpa using (hasFDerivAt_id x).sub_const ξ
  have hlog := ((hn.hasFDerivAt.comp x ht).log hn0).fderiv
  simp only [Function.comp_def] at hlog
  rw [hlog]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  rw [RadialLaplacian.fderiv_norm_apply hx0, real_inner_self_eq_norm_sq]
  field_simp

theorem dilation_remainder_derivative_bound {U F : Plane → ℝ} {ξ x : Plane}
    {α c z b R : ℝ} (hc : 0 ≤ c) (hR : ‖x - ξ‖ ≤ R) (hx : x ≠ ξ)
    (hU : ContDiffAt ℝ 2 U x) (hF : ContDiffAt ℝ 2 F x)
    (he : U =ᶠ[𝓝 x] (fun y => z - b * Real.log ‖y - ξ‖ + F y)) :
    ‖fderiv ℝ (fun y => c * (α * U y + fderiv ℝ U y (y - ξ))) x‖ ≤
      c * (|α| * ‖fderiv ℝ U x‖ +
        (R + 1) * (‖fderiv ℝ F x‖ + ‖iteratedFDeriv ℝ 2 F x‖)) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hDU : DifferentiableAt ℝ U x :=
    hU.differentiableAt (by norm_num)
  have hDF : DifferentiableAt ℝ F x :=
    hF.differentiableAt (by norm_num)
  have hDDF : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ht : HasFDerivAt (fun y : Plane => y - ξ)
      (ContinuousLinearMap.id ℝ Plane) x := by
    simpa using (hasFDerivAt_id x).sub_const ξ
  have hEF : DifferentiableAt ℝ
      (fun y : Plane => fderiv ℝ F y (y - ξ)) x :=
    hDDF.clm_apply ht.differentiableAt

  have he_local :
      ∀ᶠ y in 𝓝 x,
        U =ᶠ[𝓝 y] (fun q => z - b * Real.log ‖q - ξ‖ + F q) :=
    eventually_eventually_nhds.mpr he
  have hEuler :
      (fun y : Plane => fderiv ℝ U y (y - ξ)) =ᶠ[𝓝 x]
        (fun y => -b + fderiv ℝ F y (y - ξ)) := by
    filter_upwards [he_local, hF.eventually (by norm_num),
      eventually_ne_nhds hx] with y hey hFy hy
    have hFy' : DifferentiableAt ℝ F y :=
      hFy.differentiableAt (by norm_num)
    have hLy := translated_log_differentiable ξ y hy
    have hd :
        HasFDerivAt
          (fun q : Plane => z - b * Real.log ‖q - ξ‖ + F q)
          (0 - b • fderiv ℝ (fun q : Plane => Real.log ‖q - ξ‖) y +
            fderiv ℝ F y) y :=
      ((hasFDerivAt_const z y).sub
        (hLy.hasFDerivAt.const_mul b)).add hFy'.hasFDerivAt
    rw [hey.fderiv_eq, hd.fderiv]
    simp [smul_apply, euler_translated_log ξ y hy]

  have hnear :
      (fun y : Plane => c * (α * U y + fderiv ℝ U y (y - ξ))) =ᶠ[𝓝 x]
        (fun y => c * (α * U y + (-b + fderiv ℝ F y (y - ξ)))) := by
    filter_upwards [hEuler] with y hy
    rw [hy]
  have htarget :
      fderiv ℝ (fun y => c * (α * U y + fderiv ℝ U y (y - ξ))) x =
        c • (α • fderiv ℝ U x +
          fderiv ℝ (fun y : Plane => fderiv ℝ F y (y - ξ)) x) := by
    rw [hnear.fderiv_eq]
    have hd :
        HasFDerivAt
          (fun y : Plane => c * (α * U y + (-b + fderiv ℝ F y (y - ξ))))
          (c • (α • fderiv ℝ U x +
            fderiv ℝ (fun y : Plane => fderiv ℝ F y (y - ξ)) x)) x := by
      simpa using
        ((hDU.hasFDerivAt.const_mul α).add
          ((hasFDerivAt_const (-b) x).add hEF.hasFDerivAt)).const_mul c
    exact hd.fderiv

  have hsecond :
      ‖fderiv ℝ (fderiv ℝ F) x‖ = ‖iteratedFDeriv ℝ 2 F x‖ := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ F),
      norm_iteratedFDeriv_fderiv]
  have hEF_apply (v : Plane) :
      fderiv ℝ (fun y : Plane => fderiv ℝ F y (y - ξ)) x v =
        fderiv ℝ F x v + fderiv ℝ (fderiv ℝ F) x v (x - ξ) := by
    rw [fderiv_clm_apply hDDF ht.differentiableAt, ht.fderiv]
    rfl
  have hEF_bound :
      ‖fderiv ℝ (fun y : Plane => fderiv ℝ F y (y - ξ)) x‖ ≤
        ‖fderiv ℝ F x‖ + R * ‖iteratedFDeriv ℝ 2 F x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound
    · exact add_nonneg (norm_nonneg _) (mul_nonneg hR0 (norm_nonneg _))
    · intro v
      rw [hEF_apply]
      calc
        ‖fderiv ℝ F x v + fderiv ℝ (fderiv ℝ F) x v (x - ξ)‖ ≤
            ‖fderiv ℝ F x v‖ +
              ‖fderiv ℝ (fderiv ℝ F) x v (x - ξ)‖ :=
          norm_add_le _ _
        _ ≤ ‖fderiv ℝ F x‖ * ‖v‖ +
            ‖fderiv ℝ (fderiv ℝ F) x v‖ * ‖x - ξ‖ :=
          add_le_add ((fderiv ℝ F x).le_opNorm v)
            ((fderiv ℝ (fderiv ℝ F) x v).le_opNorm (x - ξ))
        _ ≤ ‖fderiv ℝ F x‖ * ‖v‖ +
            (‖fderiv ℝ (fderiv ℝ F) x‖ * ‖v‖) * ‖x - ξ‖ :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_right
              ((fderiv ℝ (fderiv ℝ F) x).le_opNorm v)
              (norm_nonneg _))
        _ ≤ ‖fderiv ℝ F x‖ * ‖v‖ +
            (‖fderiv ℝ (fderiv ℝ F) x‖ * ‖v‖) * R :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hR
              (mul_nonneg
                (norm_nonneg (fderiv ℝ (fderiv ℝ F) x))
                (norm_nonneg v)))
        _ = (‖fderiv ℝ F x‖ + R * ‖iteratedFDeriv ℝ 2 F x‖) * ‖v‖ := by
          rw [hsecond]
          ring
  have hEF_bound' :
      ‖fderiv ℝ (fun y : Plane => fderiv ℝ F y (y - ξ)) x‖ ≤
        (R + 1) * (‖fderiv ℝ F x‖ + ‖iteratedFDeriv ℝ 2 F x‖) := by
    refine hEF_bound.trans ?_
    have hp : 0 ≤ R * ‖fderiv ℝ F x‖ :=
      mul_nonneg hR0 (norm_nonneg _)
    have hs : 0 ≤ ‖iteratedFDeriv ℝ 2 F x‖ := norm_nonneg _
    nlinarith

  rw [htarget, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  calc
    ‖α • fderiv ℝ U x +
        fderiv ℝ (fun y : Plane => fderiv ℝ F y (y - ξ)) x‖ ≤
        ‖α • fderiv ℝ U x‖ +
          ‖fderiv ℝ (fun y : Plane => fderiv ℝ F y (y - ξ)) x‖ :=
      norm_add_le _ _
    _ = |α| * ‖fderiv ℝ U x‖ +
          ‖fderiv ℝ (fun y : Plane => fderiv ℝ F y (y - ξ)) x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |α| * ‖fderiv ℝ U x‖ +
          (R + 1) * (‖fderiv ℝ F x‖ + ‖iteratedFDeriv ℝ 2 F x‖) :=
      add_le_add le_rfl hEF_bound'

end RadialPower.ProjectedLinear
