import LinearCoreLogPlane
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem growing_core_eventually_contains {δ:ℕ→ℝ} {ρ:ℝ}
    (hd:∀n,0<δ n) (hδ:Tendsto δ atTop (𝓝 0)) (hρ:0<ρ) (y:E) :
    ∀ᶠn in atTop,y∈ball (0:E) (ρ/δ n) := by
  have hh:Tendsto (fun n=>‖y‖*δ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul ‖y‖
  filter_upwards [hh.eventually (Iio_mem_nhds hρ)] with n hn
  simpa only [mem_ball,dist_zero_right] using (lt_div_iff₀ (hd n)).mpr hn

theorem growing_core_limit_measurable {δ:ℕ→ℝ} {ρ:ℝ}
    (hd:∀n,0<δ n) (hδ:Tendsto δ atTop (𝓝 0)) (hρ:0<ρ)
    {f:ℕ→E→ℝ} {F:E→ℝ}
    (hm:∀n,AEStronglyMeasurable (f n) (volume.restrict (ball 0 (ρ/δ n))))
    (hl:∀y,Tendsto (fun n=>f n y) atTop (𝓝 (F y))) : AEStronglyMeasurable F := by
  classical
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f:=fun n=>(ball (0:E) (ρ/δ n)).indicator (f n))
  · exact fun n=>(aestronglyMeasurable_indicator_iff measurableSet_ball).mpr (hm n)
  · apply ae_of_all
    intro y
    apply (hl y).congr'
    filter_upwards [growing_core_eventually_contains hd hδ hρ y] with n hn
    simp only [indicator_of_mem hn]

/-- A genuine integrable logarithmic majorant treats both the origin and
the entire tail of a growing core. No logarithmic moment is assumed. -/
theorem growing_core_log_moment_convergence {m ρ A M:ℝ} (hm : 2 < m)
    (hρ:0<ρ) (hA:0≤A) (hM:0≤M) {δ:ℕ→ℝ}
    (hd:∀n,0<δ n) (hδ:Tendsto δ atTop (𝓝 0))
    (q w:ℕ→E→ℝ) (Q W:E→ℝ)
    (hqm:∀ᶠn in atTop,AEStronglyMeasurable (q n) (volume.restrict (ball 0 (ρ/δ n))))
    (hwm:∀ᶠn in atTop,AEStronglyMeasurable (w n) (volume.restrict (ball 0 (ρ/δ n))))
    (hqb:∀ᶠn in atTop,∀y∈ball (0:E) (ρ/δ n),|q n y|≤A*(1+‖y‖)^(-m))
    (hwb:∀ᶠn in atTop,∀y∈ball (0:E) (ρ/δ n),|w n y|≤M)
    (hq:∀y,Tendsto (fun n=>q n y) atTop (𝓝 (Q y)))
    (hw:∀y,Tendsto (fun n=>w n y) atTop (𝓝 (W y)))
    (hQm:AEStronglyMeasurable Q) (hWm:AEStronglyMeasurable W) :
    (∀ᶠn in atTop,IntegrableOn (fun y=>Real.log ‖y‖*q n y*w n y) (ball 0 (ρ/δ n))) ∧
    Integrable (fun y=>Real.log ‖y‖*Q y*W y) ∧
    Tendsto (fun n=>∫y in ball (0:E) (ρ/δ n),Real.log ‖y‖*q n y*w n y) atTop
      (𝓝 (∫y:E,Real.log ‖y‖*Q y*W y)) := by
  classical
  let B:=fun y:E=>A*M*coreLogDensity m ‖y‖
  let F:=fun n=>(ball (0:E) (ρ/δ n)).indicator (fun y=>Real.log ‖y‖*q n y*w n y)
  have hB:Integrable B := (core_log_plane_integrable hm).const_mul (A*M)
  have hBn (y:E):0≤B y := mul_nonneg (mul_nonneg hA hM) (core_log_density_nonneg m (norm_nonneg y))
  have hlog:Measurable (fun y:E=>Real.log ‖y‖) := Real.measurable_log.comp continuous_norm.measurable
  have hFm:∀ᶠn in atTop,AEStronglyMeasurable (F n) := by
    filter_upwards [hqm,hwm] with n hn hw'
    exact (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
      ((hlog.aestronglyMeasurable.mul hn).mul hw')
  have hbound (y:E) (a b:ℝ) (ha:|a|≤A*(1+‖y‖)^(-m)) (hb:|b|≤M) :
      ‖Real.log ‖y‖*a*b‖≤B y := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    calc
      _ ≤ |Real.log ‖y‖| *(A*(1+‖y‖)^(-m))*M :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) hb (abs_nonneg _) (by positivity)
      _ ≤ (1+|Real.log ‖y‖|)*(A*(1+‖y‖)^(-m))*M := by gcongr; linarith
      _ = _ := by dsimp [B,coreLogDensity]; ring
  have hFb:∀ᶠn in atTop,∀y:E,‖F n y‖≤B y := by
    filter_upwards [hqb,hwb] with n hn hwn y
    by_cases hy:y∈ball (0:E) (ρ/δ n)
    · simpa only [F,indicator_of_mem hy] using hbound y (q n y) (w n y) (hn y hy) (hwn y hy)
    · simpa only [F,indicator_of_notMem hy,norm_zero] using hBn y
  have hFl:∀y:E,Tendsto (fun n=>F n y) atTop (𝓝 (Real.log ‖y‖*Q y*W y)) := by
    intro y
    apply (((hq y).const_mul (Real.log ‖y‖)).mul (hw y)).congr'
    filter_upwards [growing_core_eventually_contains hd hδ hρ y] with n hn
    simp only [F,indicator_of_mem hn]
  have hlimb (y:E):‖Real.log ‖y‖*Q y*W y‖≤B y := by
    exact le_of_tendsto (hFl y).norm (hFb.mono (fun _ hn=>hn y))
  have hlimI:Integrable (fun y=>Real.log ‖y‖*Q y*W y) :=
    hB.mono' ((hlog.aestronglyMeasurable.mul hQm).mul hWm) (ae_of_all _ hlimb)
  refine ⟨?_,hlimI,?_⟩
  · filter_upwards [hFm,hFb] with n hn hbn
    exact (integrable_indicator_iff measurableSet_ball).mp (hB.mono' hn (ae_of_all _ hbn))
  · have ht:Tendsto (fun n=>∫y:E,F n y) atTop (𝓝 (∫y:E,Real.log ‖y‖*Q y*W y)) :=
      tendsto_integral_filter_of_dominated_convergence B hFm
        (hFb.mono (fun _ hn=>ae_of_all _ hn)) hB (ae_of_all _ hFl)
    simpa only [F,integral_indicator measurableSet_ball] using ht

end RadialPower.ProjectedLinear
