import ReversePohozaevGradientFlux

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace RadialPower.ReversePohozaev

open RadialPower.ReducedEquations RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem infinity_coordinate_bound (z : Plane) (i : Fin 2) :
    |z i| ≤ ‖z‖ := by
  calc
    |z i| = |inner ℝ z (EuclideanSpace.single i 1)| := by
      simp [EuclideanSpace.inner_single_right]
    _ ≤ ‖z‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
      abs_real_inner_le_norm z (EuclideanSpace.single i 1)
    _ = ‖z‖ := by simp

private theorem infinity_projection_bound
    {p q s t δ : ℝ} (hδ : 0 ≤ δ)
    (hp : |p| ≤ δ) (hq : |q| ≤ δ)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |p * s + q * t| ≤ 2 * δ := by
  have hps : |p| * |s| ≤ δ := by
    simpa only [mul_one] using mul_le_mul hp hs (abs_nonneg s) hδ
  have hqt : |q| * |t| ≤ δ := by
    simpa only [mul_one] using mul_le_mul hq ht (abs_nonneg t) hδ
  calc
    |p * s + q * t| ≤ |p * s| + |q * t| := abs_add_le _ _
    _ = |p| * |s| + |q| * |t| := by rw [abs_mul, abs_mul]
    _ ≤ 2 * δ := by linarith

private theorem infinity_circle_norm {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖physicalCircle (0 : Plane) r θ‖ = r := by
  have hinner : inner ℝ (circleNormal θ) (circleNormal θ) = 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, circleNormal_zero, circleNormal_one]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hnormal : ‖circleNormal θ‖ = 1 := by
    have hs : ‖circleNormal θ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hinner
    nlinarith [norm_nonneg (circleNormal θ)]
  rw [physicalCircle_eq_circle, zero_add, norm_smul, hnormal]
  simp only [Real.norm_eq_abs, abs_of_pos hr, mul_one]

theorem scaled_circle_trace_error
    {u : Plane → ℝ} {a r θ δ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ)
    (hg :
      ‖‖physicalCircle 0 r θ‖ •
          DeGiorgi.smoothGradField u (physicalCircle 0 r θ) +
        a • (‖physicalCircle 0 r θ‖⁻¹ •
          physicalCircle 0 r θ)‖ ≤ δ) :
    |r * circleNormalDerivative u (physicalCircle 0 r θ) θ - (-a)| ≤
        2 * δ ∧
    |r * circleTangentDerivative u (physicalCircle 0 r θ) θ| ≤
        2 * δ := by
  let E : Plane :=
    r • DeGiorgi.smoothGradField u (physicalCircle 0 r θ) +
      a • circleNormal θ
  have hE : ‖E‖ ≤ δ := by
    have hx := infinity_circle_norm hr θ
    rw [hx] at hg
    simpa [E, physicalCircle_eq_circle, smul_smul, ne_of_gt hr] using hg
  have hc (i : Fin 2) : |E i| ≤ δ :=
    (infinity_coordinate_bound E i).trans hE
  have h0 :
      E 0 = r * coordinatePartial u 0 (physicalCircle 0 r θ) +
        a * Real.cos θ := by
    simp [E, smoothGradField_coordinate, circleNormal_zero, smul_eq_mul]
  have h1 :
      E 1 = r * coordinatePartial u 1 (physicalCircle 0 r θ) +
        a * Real.sin θ := by
    simp [E, smoothGradField_coordinate, circleNormal_one, smul_eq_mul]
  constructor
  · have hb := infinity_projection_bound hδ (hc 0) (hc 1)
      (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)
    have he :
        r * circleNormalDerivative u (physicalCircle 0 r θ) θ - (-a) =
          E 0 * Real.cos θ + E 1 * Real.sin θ := by
      rw [h0, h1]
      unfold circleNormalDerivative
      linear_combination -a * Real.sin_sq_add_cos_sq θ
    rw [he]
    exact hb
  · have hn : |-(E 0)| ≤ δ := by
      simpa only [abs_neg] using hc 0
    have hb := infinity_projection_bound hδ hn (hc 1)
      (Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ)
    have he :
        r * circleTangentDerivative u (physicalCircle 0 r θ) θ =
          (-(E 0)) * Real.sin θ + E 1 * Real.cos θ := by
      rw [h0, h1]
      unfold circleTangentDerivative
      ring
    rw [he]
    exact hb

private theorem infinity_scaled_traces_uniform
    {u : Plane → ℝ} {a : ℝ}
    (hgu : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
      ∀ x : Plane, T ≤ ‖x‖ →
        ‖‖x‖ • DeGiorgi.smoothGradField u x +
          a • (‖x‖⁻¹ • x)‖ < ε)
    (R : ℕ → ℝ) (hRp : ∀ n, 0 < R n)
    (hRt : Tendsto R atTop atTop) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ : ℝ,
      |R n * circleNormalDerivative u (physicalCircle 0 (R n) θ) θ -
          (-a)| < ε ∧
      |R n * circleTangentDerivative u (physicalCircle 0 (R n) θ) θ| <
          ε := by
  intro ε hε
  have hquarter : 0 < ε / 4 := by linarith
  obtain ⟨T, _hT, hTgrad⟩ := hgu (ε / 4) hquarter
  have hevent : ∀ᶠ n in atTop, T ≤ R n :=
    hRt.eventually (eventually_ge_atTop T)
  filter_upwards [hevent] with n hn
  intro θ
  have hx : T ≤ ‖physicalCircle (0 : Plane) (R n) θ‖ := by
    rw [infinity_circle_norm (hRp n) θ]
    exact hn
  have hg := hTgrad (physicalCircle 0 (R n) θ) hx
  have hb := scaled_circle_trace_error
    (hRp n) (le_of_lt hquarter) (le_of_lt hg)
  have hsmall : 2 * (ε / 4) < ε := by linarith
  exact ⟨lt_of_le_of_lt hb.1 hsmall, lt_of_le_of_lt hb.2 hsmall⟩

private theorem infinity_actual_traces_continuous
    {u : Plane → ℝ} {r : ℝ}
    (hu : ContDiff ℝ 2 u) :
    Continuous (fun θ => circleNormalDerivative u (physicalCircle 0 r θ) θ) ∧
    Continuous (fun θ => circleTangentDerivative u (physicalCircle 0 r θ) θ) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hg :
      Continuous (fun θ => DeGiorgi.smoothGradField u (physicalCircle 0 r θ)) := by
    simpa only [physicalCircle_eq_circle] using
      (smoothGradField_circle_continuous_of_circle
        (u := u) (ξ := (0 : Plane)) (R := r)
        (by
          intro θ
          exact hu1.contDiffAt))
  have hp (i : Fin 2) :
      Continuous (fun θ => coordinatePartial u i (physicalCircle 0 r θ)) := by
    have hpi := (EuclideanSpace.proj i).continuous.comp hg
    change Continuous
      (fun θ => DeGiorgi.smoothGradField u (physicalCircle 0 r θ) i) at hpi
    simpa only [smoothGradField_coordinate] using hpi
  constructor
  · exact ((hp 0).mul Real.continuous_cos).add
      ((hp 1).mul Real.continuous_sin)
  · exact ((hp 0).neg.mul Real.continuous_sin).add
      ((hp 1).mul Real.continuous_cos)

theorem actual_cross_flux_limit_at_infinity
    {u v : Plane → ℝ} {a b : ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hgu : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
      ∀ x : Plane, T ≤ ‖x‖ →
        ‖‖x‖ • DeGiorgi.smoothGradField u x +
          a • (‖x‖⁻¹ • x)‖ < ε)
    (hgv : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
      ∀ x : Plane, T ≤ ‖x‖ →
        ‖‖x‖ • DeGiorgi.smoothGradField v x +
          b • (‖x‖⁻¹ • x)‖ < ε)
    (R : ℕ → ℝ) (hRp : ∀ n, 0 < R n)
    (hRt : Tendsto R atTop atTop) :
    Tendsto (fun n => actualCrossFlux u v 0 (R n)) atTop
      (𝓝 (2 * Real.pi * a * b)) := by
  let F : ℕ → Fin 4 → ℝ → ℝ := fun n =>
    ![fun θ => R n * circleNormalDerivative u (physicalCircle 0 (R n) θ) θ,
      fun θ => R n * circleNormalDerivative v (physicalCircle 0 (R n) θ) θ,
      fun θ => R n * circleTangentDerivative u (physicalCircle 0 (R n) θ) θ,
      fun θ => R n * circleTangentDerivative v (physicalCircle 0 (R n) θ) θ]
  let f : Fin 4 → ℝ → ℝ :=
    ![fun _ => -a, fun _ => -b, fun _ => 0, fun _ => 0]
  let K : ℝ := |a| + |b|
  have hK : 0 ≤ K := add_nonneg (abs_nonneg a) (abs_nonneg b)
  have hc : ∀ n j, ContinuousOn (F n j) (Icc (-Real.pi) Real.pi) := by
    intro n j
    have hcu := infinity_actual_traces_continuous (r := R n) hu
    have hcv := infinity_actual_traces_continuous (r := R n) hv
    fin_cases j
    · change ContinuousOn
        ((fun _ : ℝ => R n) *
          (fun θ => circleNormalDerivative u (physicalCircle 0 (R n) θ) θ))
        (Icc (-Real.pi) Real.pi)
      exact (continuous_const.mul hcu.1).continuousOn
    · change ContinuousOn
        ((fun _ : ℝ => R n) *
          (fun θ => circleNormalDerivative v (physicalCircle 0 (R n) θ) θ))
        (Icc (-Real.pi) Real.pi)
      exact (continuous_const.mul hcv.1).continuousOn
    · change ContinuousOn
        ((fun _ : ℝ => R n) *
          (fun θ => circleTangentDerivative u (physicalCircle 0 (R n) θ) θ))
        (Icc (-Real.pi) Real.pi)
      exact (continuous_const.mul hcu.2).continuousOn
    · change ContinuousOn
        ((fun _ : ℝ => R n) *
          (fun θ => circleTangentDerivative v (physicalCircle 0 (R n) θ) θ))
        (Icc (-Real.pi) Real.pi)
      exact (continuous_const.mul hcv.2).continuousOn
  have hbound : ∀ j t, t ∈ Icc (-Real.pi) Real.pi → |f j t| ≤ K := by
    intro j t _ht
    fin_cases j <;> simp [f, K] <;>
      linarith [abs_nonneg a, abs_nonneg b]
  have htu := infinity_scaled_traces_uniform hgu R hRp hRt
  have htv := infinity_scaled_traces_uniform hgv R hRp hRt
  have hlim : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j t,
      t ∈ Icc (-Real.pi) Real.pi → |F n j t - f j t| < ε := by
    intro ε hε
    filter_upwards [htu ε hε, htv ε hε] with n hnU hnV
    intro j t _ht
    fin_cases j
    · simpa [F, f] using (hnU t).1
    · simpa [F, f] using (hnV t).1
    · simpa [F, f] using (hnU t).2
    · simpa [F, f] using (hnV t).2
  have hflux := cross_flux_integral_limit 1 K hK F f hc hbound hlim
  have hsource :
      (fun n => ∫ t in -Real.pi..Real.pi,
        (1 : ℝ) ^ 2 *
          (F n 0 t * F n 1 t - F n 2 t * F n 3 t)) =
      (fun n => actualCrossFlux u v 0 (R n)) := by
    funext n
    unfold actualCrossFlux
    apply intervalIntegral.integral_congr
    intro t _ht
    simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_pow, one_mul]
    ring
  have htarget :
      (∫ t in -Real.pi..Real.pi,
        (1 : ℝ) ^ 2 *
          (f 0 t * f 1 t - f 2 t * f 3 t)) =
      2 * Real.pi * a * b := by
    simp [f, intervalIntegral.integral_const]; ring
  rw [hsource, htarget] at hflux
  exact hflux

end RadialPower.ReversePohozaev
