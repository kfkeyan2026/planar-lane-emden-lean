import PaperActualCircleBounds
import ReversePohozaevGradientFlux
import LocalDefectExactIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open RadialPower.ProjectedLinear RadialPower.ReducedEquations RadialPower.ReversePohozaev
open scoped Topology ContDiff
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

theorem circle_actual_traces_continuous {u : E → ℝ} {a : E} {r : ℝ}
    (hu : ∀ θ, ContDiffAt ℝ 1 u (physicalCircle a r θ)) :
    Continuous (fun θ => circleNormalDerivative u (physicalCircle a r θ) θ) ∧
    Continuous (fun θ => circleTangentDerivative u (physicalCircle a r θ) θ) := by
  have hD : Continuous (fun θ => fderiv ℝ u (physicalCircle a r θ)) :=
    continuous_iff_continuousAt.mpr (fun θ =>
      ((hu θ).continuousAt_fderiv one_ne_zero).comp
        (RadialPower.LocalDefects.continuous_physicalCircle a r).continuousAt)
  have hp (j : Fin 2) : Continuous (fun θ => coordinatePartial u j (physicalCircle a r θ)) :=
    hD.clm_apply continuous_const
  exact ⟨((hp 0).mul Real.continuous_cos).add ((hp 1).mul Real.continuous_sin),
    ((hp 0).neg.mul Real.continuous_sin).add ((hp 1).mul Real.continuous_cos)⟩

theorem circle_traces_residual_bound {u v : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (θ : ℝ) :
    |circleNormalDerivative u x θ-circleNormalDerivative v x θ| ≤
      2*‖fderiv ℝ (u-v) x‖ ∧
    |circleTangentDerivative u x θ-circleTangentDerivative v x θ| ≤
      2*‖fderiv ℝ (u-v) x‖ := by
  have hc (j : Fin 2) : |coordinatePartial u j x-coordinatePartial v j x| ≤
      ‖fderiv ℝ (u-v) x‖ := by
    have h := coordinatePartial_le_fderiv_norm (u-v) x j
    simpa only [coordinatePartial,fderiv_sub hu hv,sub_apply] using h
  have hbound (b c s t : ℝ) (hb : |b| ≤ ‖fderiv ℝ (u-v) x‖)
      (hc : |c| ≤ ‖fderiv ℝ (u-v) x‖) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
      |b*s+c*t| ≤ 2*‖fderiv ℝ (u-v) x‖ := by
    have h1 := mul_le_mul hb hs (abs_nonneg s) (norm_nonneg _)
    have h2 := mul_le_mul hc ht (abs_nonneg t) (norm_nonneg _)
    have h3 := abs_add_le (b*s) (c*t)
    simp only [abs_mul,mul_one] at h1 h2 h3
    linarith
  constructor
  · have he : circleNormalDerivative u x θ-circleNormalDerivative v x θ =
        (coordinatePartial u 0 x-coordinatePartial v 0 x)*Real.cos θ+
        (coordinatePartial u 1 x-coordinatePartial v 1 x)*Real.sin θ := by
      unfold circleNormalDerivative
      ring
    rw [he]
    exact hbound _ _ _ _ (hc 0) (hc 1) (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)
  · have he : circleTangentDerivative u x θ-circleTangentDerivative v x θ =
        -(coordinatePartial u 0 x-coordinatePartial v 0 x)*Real.sin θ+
        (coordinatePartial u 1 x-coordinatePartial v 1 x)*Real.cos θ := by
      unfold circleTangentDerivative
      ring
    rw [he]
    exact hbound _ _ _ _ (by simpa only [abs_neg] using hc 0) (hc 1)
      (Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ)

/-- The four genuine normal/tangential traces converge uniformly on the
fixed physical circle, directly from actual Frechet residual derivatives. -/
theorem circle_traces_of_residual_gradient {a : E} {r : ℝ} (hr : 0 < r)
    (W : ℕ → E → ℝ) (U : E → ℝ)
    (hW : ∀ n x, x ∈ sphere a r → DifferentiableAt ℝ (W n) x)
    (hU : ∀ x ∈ sphere a r, DifferentiableAt ℝ U x)
    (hd : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ sphere a r,
      ‖fderiv ℝ (fun y => W n y-U y) x‖ < ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ,
      |circleNormalDerivative (W n) (physicalCircle a r θ) θ-
        circleNormalDerivative U (physicalCircle a r θ) θ| < ε ∧
      |circleTangentDerivative (W n) (physicalCircle a r θ) θ-
        circleTangentDerivative U (physicalCircle a r θ) θ| < ε := by
  intro ε hε
  filter_upwards [hd (ε/4) (by positivity)] with n hn θ
  have hx : physicalCircle a r θ ∈ sphere a r := by
    rw [mem_sphere,dist_eq_norm,physicalCircle_radius a hr.le]
  have h := circle_traces_residual_bound (hW n _ hx) (hU _ hx) θ
  have hh := hn _ hx
  change ‖fderiv ℝ (W n-U) (physicalCircle a r θ)‖ < ε/4 at hh
  exact ⟨h.1.trans_lt (by linarith),h.2.trans_lt (by linarith)⟩

/-- Actual compact-local derivative convergence yields the scalar cross-flux
limit on any fixed interior circle. Integral convergence is proved from the
four actual traces, rather than assumed. -/
theorem fixed_circle_cross_flux_limit {a : E} {r : ℝ} (hr : 0 < r)
    (W Z : ℕ → E → ℝ) (U V : E → ℝ)
    (hW : ∀ n x, x ∈ sphere a r → ContDiffAt ℝ 1 (W n) x)
    (hZ : ∀ n x, x ∈ sphere a r → ContDiffAt ℝ 1 (Z n) x)
    (hU : ∀ x ∈ sphere a r, ContDiffAt ℝ 1 U x)
    (hV : ∀ x ∈ sphere a r, ContDiffAt ℝ 1 V x)
    (hdW : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ sphere a r,
      ‖fderiv ℝ (fun y => W n y-U y) x‖ < ε)
    (hdZ : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ sphere a r,
      ‖fderiv ℝ (fun y => Z n y-V y) x‖ < ε) :
    Tendsto (fun n => actualCrossFlux (W n) (Z n) a r) atTop (𝓝 (actualCrossFlux U V a r)) := by
  let F : ℕ → Fin 4 → ℝ → ℝ := fun n =>
    ![fun θ => circleNormalDerivative (W n) (physicalCircle a r θ) θ,
      fun θ => circleNormalDerivative (Z n) (physicalCircle a r θ) θ,
      fun θ => circleTangentDerivative (W n) (physicalCircle a r θ) θ,
      fun θ => circleTangentDerivative (Z n) (physicalCircle a r θ) θ]
  let f : Fin 4 → ℝ → ℝ :=
    ![fun θ => circleNormalDerivative U (physicalCircle a r θ) θ,
      fun θ => circleNormalDerivative V (physicalCircle a r θ) θ,
      fun θ => circleTangentDerivative U (physicalCircle a r θ) θ,
      fun θ => circleTangentDerivative V (physicalCircle a r θ) θ]
  have hx (θ : ℝ) : physicalCircle a r θ ∈ sphere a r := by
    rw [mem_sphere,dist_eq_norm,physicalCircle_radius a hr.le]
  have hcW := fun n => circle_actual_traces_continuous (fun θ => hW n _ (hx θ))
  have hcZ := fun n => circle_actual_traces_continuous (fun θ => hZ n _ (hx θ))
  have hcU := circle_actual_traces_continuous (fun θ => hU _ (hx θ))
  have hcV := circle_actual_traces_continuous (fun θ => hV _ (hx θ))
  have hc : ∀ n j, ContinuousOn (F n j) (Icc (-Real.pi) Real.pi) := by
    intro n j
    fin_cases j
    · simpa [F] using (hcW n).1.continuousOn
    · simpa [F] using (hcZ n).1.continuousOn
    · simpa [F] using (hcW n).2.continuousOn
    · simpa [F] using (hcZ n).2.continuousOn
  have hcf : ∀ j, ContinuousOn (f j) (Icc (-Real.pi) Real.pi) := by
    intro j
    fin_cases j
    · simpa [f] using hcU.1.continuousOn
    · simpa [f] using hcV.1.continuousOn
    · simpa [f] using hcU.2.continuousOn
    · simpa [f] using hcV.2.continuousOn
  have hb : ∀ j : Fin 4, ∃ B : ℝ, ∀ t ∈ Icc (-Real.pi) Real.pi, ‖f j t‖ ≤ B :=
    fun j => isCompact_Icc.exists_bound_of_continuousOn (hcf j)
  choose B hB using hb
  let K : ℝ := (∑ j : Fin 4, |B j|)+1
  have hsum : 0 ≤ ∑ j : Fin 4, |B j| := Finset.sum_nonneg (fun j _ => abs_nonneg (B j))
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have hbound : ∀ j t, t ∈ Icc (-Real.pi) Real.pi → |f j t| ≤ K := by
    intro j t ht
    have hbjt : |f j t| ≤ B j := hB j t ht
    have hj : |B j| ≤ ∑ i : Fin 4, |B i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (B i)) (Finset.mem_univ j)
    dsimp [K]
    linarith [le_abs_self (B j)]
  have htW := circle_traces_of_residual_gradient hr W U
    (fun n x hx => (hW n x hx).differentiableAt one_ne_zero)
    (fun x hx => (hU x hx).differentiableAt one_ne_zero) hdW
  have htZ := circle_traces_of_residual_gradient hr Z V
    (fun n x hx => (hZ n x hx).differentiableAt one_ne_zero)
    (fun x hx => (hV x hx).differentiableAt one_ne_zero) hdZ
  have hlim : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j t,
      t ∈ Icc (-Real.pi) Real.pi → |F n j t-f j t| < ε := by
    intro ε hε
    filter_upwards [htW ε hε,htZ ε hε] with n hnW hnZ j t _ht
    fin_cases j
    · simpa [F,f] using (hnW t).1
    · simpa [F,f] using (hnZ t).1
    · simpa [F,f] using (hnW t).2
    · simpa [F,f] using (hnZ t).2
  simpa [actualCrossFlux,F,f] using cross_flux_integral_limit r K hK F f hc hbound hlim

end PlanarArxiv.Concentration
