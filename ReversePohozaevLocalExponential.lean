import ReversePohozaevPositiveLocalPotential
import ReversePohozaevDensityJensen
import ReversePohozaevInverseBall

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology Convolution

namespace RadialPower.ReversePohozaev

open SignedGreen

local notation "E" => EuclideanSpace ℝ (Fin 2)

private def exponentialKernel (z : E) : ℝ :=
  (ball (0 : E) 8).indicator
    (fun z => Real.exp (Real.log 8 - Real.log ‖z‖)) z

private lemma exponentialKernel_nonneg (z : E) :
    0 ≤ exponentialKernel z := by
  unfold exponentialKernel
  by_cases hz : z ∈ ball (0 : E) 8
  · simpa [hz] using
      (Real.exp_pos (Real.log 8 - Real.log ‖z‖)).le
  · simp [hz]

private lemma exponentialKernel_measurable :
    Measurable exponentialKernel := by
  unfold exponentialKernel
  exact
    ((measurable_const.sub measurable_norm.log).exp).indicator
      measurableSet_ball

private lemma exponentialKernel_bound (z : E) :
    exponentialKernel z ≤
      (ball (0 : E) 8).indicator
        (fun z => 8 * (1 + ‖z‖⁻¹)) z := by
  by_cases hz : z ∈ ball (0 : E) 8
  · simp only [exponentialKernel, indicator_of_mem hz]
    by_cases hzero : z = 0
    · subst z
      norm_num [Real.exp_log]
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hzero
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 8),
        Real.exp_log hn, div_eq_mul_inv]
      have hi : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr (norm_nonneg z)
      nlinarith
  · simp [exponentialKernel, hz]

private lemma exponentialKernel_integrable :
    Integrable exponentialKernel := by
  obtain ⟨D, hD, hInv⟩ := inverse_distance_ball_integral
  have hi :
      IntegrableOn (fun z : E => ‖z‖⁻¹) (ball (0 : E) 8) := by
    simpa only [zero_sub, norm_neg] using
      (hInv (0 : E) 8 (by norm_num)).1
  have hc :
      IntegrableOn (fun _ : E => (1 : ℝ)) (ball (0 : E) 8) := by
    exact integrableOn_const
  have hDom :
      IntegrableOn (fun z : E => 8 * (1 + ‖z‖⁻¹))
        (ball (0 : E) 8) := by
    simpa only [IntegrableOn, Pi.add_apply] using
      (hc.add hi).const_mul 8
  have hd :
      Integrable
        ((ball (0 : E) 8).indicator
          (fun z : E => 8 * (1 + ‖z‖⁻¹))) :=
    hDom.integrable_indicator measurableSet_ball
  apply hd.mono' exponentialKernel_measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (exponentialKernel_nonneg z)]
    exact exponentialKernel_bound z

private lemma convolution_mass
    {ρ k : E → ℝ} (hρ : Integrable ρ) (hk : Integrable k) :
    Integrable (fun x : E => ∫ y : E, ρ y * k (x - y)) ∧
      (∫ x : E, ∫ y : E, ρ y * k (x - y)) =
        (∫ y : E, ρ y) * (∫ z : E, k z) := by
  have hp :
      Integrable
        (fun p : E × E => ρ p.2 * k (p.1 - p.2))
        (volume.prod volume) := by
    simpa using
      hρ.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hk
  refine ⟨hp.integral_prod_left, ?_⟩
  rw [integral_integral_swap hp]
  have he :
      (fun y : E => ∫ x : E, ρ y * k (x - y)) =
        (fun y : E => ρ y * ∫ z : E, k z) := by
    funext y
    rw [integral_const_mul, integral_sub_right_eq_self]
  rw [he, integral_mul_const]

theorem positive_local_potential_exp_integral :
    ∃ C : ℝ, 0 < C ∧ ∀ (f W : E → ℝ), Continuous f → (∀ y, 0 ≤ f y) →
      (∫ y in ball (0:E) 4, f y) ≤ Real.pi → Continuous W →
      EqOn W (positiveLocalLogPotential f 4) (closedBall 0 4) →
      (∫ x in ball (0:E) 2, Real.exp (2 * W x)) ≤ C := by
  let k : E → ℝ := exponentialKernel
  have hk : Integrable k := exponentialKernel_integrable
  have hkn : ∀ z, 0 ≤ k z := exponentialKernel_nonneg
  have hK : 0 ≤ ∫ z : E, k z :=
    integral_nonneg hkn
  refine
    ⟨volume.real (ball (0 : E) 2) + (∫ z : E, k z) + 1, ?_, ?_⟩
  · have hv : 0 ≤ volume.real (ball (0 : E) 2) :=
      ENNReal.toReal_nonneg
    linarith
  intro f W hf hfn hmass hW hEq
  let ρ : E → ℝ :=
    (ball (0 : E) 4).indicator (fun y => f y / Real.pi)
  have hp : 0 < Real.pi := Real.pi_pos
  have hρm : Measurable ρ :=
    (hf.measurable.div_const Real.pi).indicator measurableSet_ball
  have hρn : ∀ y, 0 ≤ ρ y := by
    intro y
    by_cases hy : y ∈ ball (0 : E) 4
    · simpa [ρ, hy] using div_nonneg (hfn y) hp.le
    · simp [ρ, hy]
  have hfi : IntegrableOn f (ball (0 : E) 4) :=
    (hf.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) 4)).mono_set ball_subset_closedBall
  have hρlocal :
      IntegrableOn (fun y : E => f y / Real.pi) (ball (0 : E) 4) :=
    hfi.div_const Real.pi
  have hρi : Integrable ρ :=
    hρlocal.integrable_indicator measurableSet_ball
  have hρmass :
      (∫ y : E, ρ y) ≤ 1 := by
    change
      (∫ y : E,
        (ball (0 : E) 4).indicator (fun y => f y / Real.pi) y) ≤ 1
    rw [integral_indicator measurableSet_ball, integral_div]
    exact (div_le_one hp).mpr hmass
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : E) 4).exists_bound_of_continuousOn
      hf.continuousOn
  have hρbound : ∀ᵐ y : E, |ρ y| ≤ max (B / Real.pi) 0 := by
    exact Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ ball (0 : E) 4
      · have hb : |f y| ≤ B := by
          simpa only [Real.norm_eq_abs] using
            hB y (ball_subset_closedBall hy)
        simpa [ρ, hy, abs_div, abs_of_pos hp] using
          (le_trans (div_le_div_of_nonneg_right hb hp.le)
            (le_max_left (B / Real.pi) 0))
      · simp [ρ, hy]
  let F : E → ℝ := fun x => ∫ y : E, ρ y * k (x - y)
  obtain ⟨hFi, hFmass⟩ := convolution_mass hρi hk
  have hFn : ∀ x, 0 ≤ F x := by
    intro x
    exact integral_nonneg fun y => mul_nonneg (hρn y) (hkn (x - y))
  have hpoint :
      ∀ x ∈ ball (0 : E) 2, Real.exp (2 * W x) ≤ 1 + F x := by
    intro x hx
    let g : E → ℝ :=
      fun y => Real.log 8 - Real.log ‖x - y‖
    have hprod :
        (fun y : E => ρ y * g y) =
          (ball (0 : E) 4).indicator
            (fun y => (f y * (Real.log 8 - Real.log ‖x - y‖)) /
              Real.pi) := by
      funext y
      by_cases hy : y ∈ ball (0 : E) 4
      · simp [ρ, g, hy]
        ring
      · simp [ρ, hy]
    have hgi : Integrable (fun y : E => ρ y * g y) := by
      rw [hprod]
      have hi :
          IntegrableOn
            (fun y : E => f y * (Real.log 8 - Real.log ‖x - y‖))
            (ball (0 : E) 4) := by
        have ht := (hfi.mul_const (Real.log 8)).sub
          (continuous_source_local_log_integrable hf 4 x)
        change IntegrableOn
          (fun y : E =>
            f y * Real.log 8 - f y * Real.log ‖x - y‖)
          (ball (0 : E) 4) at ht
        simpa only [mul_sub] using ht
      have hlocal :
          IntegrableOn
            (fun y : E =>
              (f y * (Real.log 8 - Real.log ‖x - y‖)) / Real.pi)
            (ball (0 : E) 4) :=
        hi.div_const Real.pi
      exact hlocal.integrable_indicator measurableSet_ball
    have hexp :
        (fun y : E => ρ y * Real.exp (g y)) =
          (fun y : E => ρ y * k (x - y)) := by
      funext y
      by_cases hy : y ∈ ball (0 : E) 4
      · have hxn : ‖x‖ < 2 := by
          simpa only [mem_ball, dist_zero_right] using hx
        have hyn : ‖y‖ < 4 := by
          simpa only [mem_ball, dist_zero_right] using hy
        have hxy : x - y ∈ ball (0 : E) 8 := by
          rw [mem_ball, dist_zero_right]
          have ht := norm_sub_le x y
          linarith
        simp [g, k, exponentialKernel, hxy]
      · simp [ρ, hy]
    have hei : Integrable (fun y : E => ρ y * Real.exp (g y)) := by
      rw [hexp]
      simpa only [smul_eq_mul] using
        (bounded_convolution_uniform_bound hk
          hρm.aestronglyMeasurable hρbound x).1
    have hidentity :
        (∫ y : E, ρ y * g y) = 2 * W x := by
      rw [hprod, integral_indicator measurableSet_ball, integral_div]
      have hxc : x ∈ closedBall (0 : E) 4 := by
        rw [mem_closedBall, dist_zero_right]
        have hxn : ‖x‖ < 2 := by
          simpa only [mem_ball, dist_zero_right] using hx
        linarith
      rw [hEq hxc]
      unfold positiveLocalLogPotential
      norm_num only [show (2 : ℝ) * 4 = 8 by norm_num]
      field_simp
    have hj :=
      density_exp_integral_bound volume hρm hρn hρi hρmass hgi hei
    rw [hidentity, hexp] at hj
    exact hj
  have hcW : Continuous (fun x : E => Real.exp (2 * W x)) :=
    Real.continuous_exp.comp (continuous_const.mul hW)
  have hWi :
      IntegrableOn (fun x : E => Real.exp (2 * W x))
        (ball (0 : E) 2) :=
    (hcW.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) 2)).mono_set ball_subset_closedBall
  have hOne :
      IntegrableOn (fun _ : E => (1 : ℝ)) (ball (0 : E) 2) :=
    integrableOn_const
  have hbound :
      (∫ x in ball (0 : E) 2, Real.exp (2 * W x)) ≤
        volume.real (ball (0 : E) 2) +
          (∫ x in ball (0 : E) 2, F x) := by
    calc
      (∫ x in ball (0 : E) 2, Real.exp (2 * W x)) ≤
          ∫ x in ball (0 : E) 2, 1 + F x :=
        setIntegral_mono_on hWi (hOne.add hFi.integrableOn)
          measurableSet_ball hpoint
      _ = volume.real (ball (0 : E) 2) +
          (∫ x in ball (0 : E) 2, F x) := by
        rw [integral_add hOne hFi.integrableOn]
        simp [F]
  have hset :
      (∫ x in ball (0 : E) 2, F x) ≤ ∫ x : E, F x := by
    calc
      (∫ x in ball (0 : E) 2, F x) =
          ∫ x : E, (ball (0 : E) 2).indicator F x := by
        rw [integral_indicator measurableSet_ball]
      _ ≤ ∫ x : E, F x := by
        apply integral_mono
          (hFi.integrableOn.integrable_indicator measurableSet_ball) hFi
        intro x
        by_cases hx : x ∈ ball (0 : E) 2
        · simp [hx]
        · simpa [hx] using hFn x
  have hwhole : (∫ x : E, F x) ≤ ∫ z : E, k z := by
    change (∫ x : E, ∫ y : E, ρ y * k (x - y)) ≤ ∫ z : E, k z
    rw [hFmass]
    calc
      (∫ y : E, ρ y) * (∫ z : E, k z) ≤
          1 * (∫ z : E, k z) :=
        mul_le_mul_of_nonneg_right hρmass hK
      _ = ∫ z : E, k z := one_mul _
  linarith

end RadialPower.ReversePohozaev
