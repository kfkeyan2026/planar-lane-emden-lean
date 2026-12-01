import PaperLogInversePotentialBound
import PaperLogInverseGradientConvergence
import ReversePohozaevLocalNewtonGradient
import ReducedLogPoleGradient
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff

namespace PlanarArxiv.LogInverse

open RadialPower.SignedGreen DifferentialGeometry.Analysis

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem bridgeDifferentiability_local
    {g : E → ℝ} (hi : Integrable g) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ z ∂volume, |g z| ≤ M)
    {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ < R) :
    IntegrableOn (fun z : E => (g z * (‖x - z‖ ^ 2)⁻¹) • (x - z))
      (ball 0 (2 * R)) ∧
    HasFDerivAt
      (fun y : E => -(2 * Real.pi)⁻¹ *
        ∫ z in ball (0 : E) (2 * R), g z * Real.log ‖y - z‖)
      (innerSL ℝ (-(2 * Real.pi)⁻¹ •
        (∫ z in ball (0 : E) (2 * R),
          (g z * (‖x - z‖ ^ 2)⁻¹) • (x - z)))) x := by
  let S := ball (0 : E) (2 * R)
  let a : ℝ := -(2 * Real.pi)⁻¹
  have ha : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  let f := S.indicator g
  let χ : ContDiffBump (0 : ℂ) := ⟨4 * R, 5 * R, by positivity, by linarith⟩
  have hc : ContDiff ℝ 1 (χ : ℂ → ℝ) := χ.contDiff
  have hf : Integrable f := hi.indicator measurableSet_ball
  have hfb : ∀ᵐ z ∂volume, |f z| ≤ M := by
    filter_upwards [hb] with z hz
    by_cases h : z ∈ S
    · simpa only [f, indicator_of_mem h] using hz
    · simpa only [f, indicator_of_notMem h, abs_zero] using hM
  have hone {y z : E} (hy : ‖y‖ < R) (hz : z ∈ S) :
      (χ : ℂ → ℝ) =ᶠ[𝓝 (planeComplex (y - z))] (fun _ => 1) := by
    have hz' : ‖z‖ < 2 * R := by
      simpa only [S, mem_ball, dist_zero_right] using hz
    have hn : ‖planeComplex (y - z)‖ < 4 * R := by
      rw [planeComplex.norm_map]
      exact (norm_sub_le y z).trans_lt (by linarith)
    have hp : planeComplex (y - z) ∈ ball (0 : ℂ) (4 * R) := by
      simpa only [mem_ball, dist_zero_right] using hn
    filter_upwards [isOpen_ball.mem_nhds hp] with w hw
    exact χ.one_of_mem_closedBall (ball_subset_closedBall hw)
  have hxb : x ∈ ball (0 : E) R := by
    simpa only [mem_ball, dist_zero_right] using hx
  have hlocal :
      (fun y : E => ∫ z, f z * planarLogKernel χ (y - z)) =ᶠ[𝓝 x]
        (fun y : E => a * ∫ z in S, g z * Real.log ‖y - z‖) := by
    filter_upwards [isOpen_ball.mem_nhds hxb] with y hy
    have hy' : ‖y‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hy
    rw [← integral_indicator (show MeasurableSet S from measurableSet_ball)]
    calc
      (∫ z, f z * planarLogKernel χ (y - z)) =
          ∫ z, a * S.indicator (fun w => g w * Real.log ‖y - w‖) z := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro z
        by_cases hz : z ∈ S
        · have hχ := (hone hy' hz).self_of_nhds
          simp only [f, indicator_of_mem hz, planarLogKernel, truncatedLogKernel,
            hχ, one_mul, planeComplex.norm_map, a]
          ring
        · simp only [f, indicator_of_notMem hz, zero_mul, mul_zero]
      _ = a * ∫ z, S.indicator (fun w => g w * Real.log ‖y - w‖) z := by
        rw [integral_const_mul]
  let J : E → E := fun z => (g z * (‖x - z‖ ^ 2)⁻¹) • (x - z)
  have hgrad :
      (fun z => f z • planarLogGradient χ (x - z)) =
        (fun z => a • S.indicator J z) := by
    funext z
    by_cases hz : z ∈ S
    · rw [RadialPower.ReversePohozaev.planarLogGradient_eq_real_inverse (hone hx hz)]
      simp only [f, indicator_of_mem hz, J, a]
      module
    · simp only [f, indicator_of_notMem hz, zero_smul, smul_zero]
  have hconv :=
    (bounded_convolution_uniform_bound
      (integrable_planarLogGradient hc χ.hasCompactSupport) hf.aestronglyMeasurable hfb x).1
  have hJ : Integrable (S.indicator J) := by
    have he :
        (fun z => a⁻¹ • (f z • planarLogGradient χ (x - z))) = S.indicator J := by
      funext z
      rw [congrFun hgrad z, inv_smul_smul₀ ha]
    rw [← he]
    convert! hconv.smul a⁻¹ using 1
  have hd := ((bounded_planarLogPotential_C1 hc χ.hasCompactSupport hf hM hfb).2.1 x).congr_of_eventuallyEq hlocal.symm
  rw [hgrad, integral_smul, integral_indicator
    (show MeasurableSet S from measurableSet_ball)] at hd
  exact ⟨(integrable_indicator_iff measurableSet_ball).mp hJ, hd⟩

private theorem bridgeDifferentiability_tail
    {g : E → ℝ} (hg : AEStronglyMeasurable g volume) (hi : Integrable g)
    {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ < R)
    (hlog : Integrable (fun z : E => g z * Real.log ‖x - z‖)) :
    IntegrableOn (fun z : E => (g z * (‖x - z‖ ^ 2)⁻¹) • (x - z))
      (ball (0 : E) (2 * R))ᶜ ∧
    HasFDerivAt
      (fun y : E => ∫ z in (ball (0 : E) (2 * R))ᶜ, g z * Real.log ‖y - z‖)
      (innerSL ℝ (∫ z in (ball (0 : E) (2 * R))ᶜ,
        (g z * (‖x - z‖ ^ 2)⁻¹) • (x - z))) x := by
  let T := (ball (0 : E) (2 * R))ᶜ
  let μ : Measure E := volume.restrict T
  let F : E → E → ℝ := fun y z => g z * Real.log ‖y - z‖
  let G : E → E → E := fun y z => (g z * (‖y - z‖ ^ 2)⁻¹) • (y - z)
  let D : E → E → E →L[ℝ] ℝ := fun y z => innerSL ℝ (G y z)
  let b : E → ℝ := fun z => ‖g z‖ / R
  have hT : MeasurableSet T := measurableSet_ball.compl
  have hmem : ∀ᵐ z ∂μ, z ∈ T := ae_restrict_mem hT
  have hxb : x ∈ ball (0 : E) R := by
    simpa only [mem_ball, dist_zero_right] using hx
  have hsep (z : E) (hz : z ∈ T) (y : E) (hy : y ∈ ball (0 : E) R) :
      R < ‖y - z‖ := by
    have hz' : 2 * R ≤ ‖z‖ := le_of_not_gt (by
      simpa only [T, mem_compl_iff, mem_ball, dist_zero_right] using hz)
    have hy' : ‖y‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hy
    have hn : ‖z‖ - ‖y‖ ≤ ‖y - z‖ := by
      simpa only [norm_sub_rev] using norm_sub_norm_le z y
    linarith
  have hgμ : AEStronglyMeasurable g μ := hg.restrict
  have hsub (y : E) : Measurable (fun z : E => y - z) :=
    measurable_const.sub measurable_id
  have hGmeas (y : E) : AEStronglyMeasurable (G y) μ :=
    (hgμ.mul (((hsub y).norm.pow_const 2).inv.aestronglyMeasurable)).smul
      (hsub y).aestronglyMeasurable
  have hDmeas : AEStronglyMeasurable (D x) μ :=
    (innerSL ℝ).continuous.comp_aestronglyMeasurable (hGmeas x)
  have hFmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ :=
    Eventually.of_forall fun y =>
      hgμ.mul ((Real.measurable_log.comp (hsub y).norm).aestronglyMeasurable)
  have hbound (z : E) (hz : z ∈ T) (y : E) (hy : y ∈ ball (0 : E) R) :
      ‖G y z‖ ≤ b z := by
    have hn : 0 < ‖y - z‖ := hR.trans (hsep z hz y hy)
    calc
      ‖G y z‖ = ‖g z‖ / ‖y - z‖ := by
        simp only [G, norm_smul, norm_mul, norm_inv, norm_pow, norm_norm]
        field_simp
      _ ≤ b z :=
        div_le_div_of_nonneg_left (norm_nonneg _) hR (hsep z hz y hy).le
  have hbint : Integrable b μ := (hi.norm.restrict).div_const R
  have hGint : Integrable (G x) μ :=
    hbint.mono' (hGmeas x) (hmem.mono fun z hz => hbound z hz x hxb)
  have hFint : Integrable (F x) μ := hlog.restrict
  have hDbound : ∀ᵐ z ∂μ, ∀ y ∈ ball (0 : E) R, ‖D y z‖ ≤ b z := by
    filter_upwards [hmem] with z hz
    intro y hy
    simpa only [D, innerSL_apply_norm] using hbound z hz y hy
  have hdiff : ∀ᵐ z ∂μ, ∀ y ∈ ball (0 : E) R,
      HasFDerivAt (fun w => F w z) (D y z) y := by
    filter_upwards [hmem] with z hz
    intro y hy
    have hne : y ≠ z := by
      intro he
      have hn := hsep z hz y hy
      simp only [he, sub_self, norm_zero] at hn
      linarith
    have hd := (RadialPower.ReducedEquations.hasFDerivAt_log_norm_sub hne).const_mul (g z)
    (convert! hd using 1; simp [D, G, map_smul, smul_smul])
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (isOpen_ball.mem_nhds hxb) hFmeas hFint hDmeas hDbound hbint hdiff
  refine ⟨hGint, ?_⟩
  change HasFDerivAt (fun y => ∫ z, F y z ∂μ)
    (innerSL ℝ (∫ z, G x z ∂μ)) x
  rw [← (innerSL ℝ).integral_comp_comm hGint]
  exact hd

theorem bridgePotential_hasFDerivAt
    (g : E → ℝ) (hg : AEStronglyMeasurable g volume) (hi : Integrable g)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ᵐ z ∂volume, |g z| ≤ M)
    (hw : Integrable (fun z : E => (1 + |Real.log ‖z‖|) * |g z|))
    (x : E) :
    Integrable (fun z : E => (g z * (‖x - z‖ ^ 2)⁻¹) • (x - z)) ∧
    HasFDerivAt (bridgePotential g)
      (innerSL ℝ (-(2 * Real.pi)⁻¹ •
        (∫ z : E, (g z * (‖x - z‖ ^ 2)⁻¹) • (x - z)))) x := by
  let L : E → ℝ := fun z => g z * Real.log ‖z‖
  have hL : Integrable L := by
    refine hw.mono' (hg.mul
      ((Real.measurable_log.comp continuous_norm.measurable).aestronglyMeasurable)) ?_
    apply Eventually.of_forall
    intro z
    simp only [L, Real.norm_eq_abs, abs_mul]
    rw [mul_comm |g z|]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hne (p : E) : ∀ᵐ z ∂volume, z ≠ p := by
    rw [ae_iff]
    simp
  have hquot (y : E) :
      (fun z : E => Real.log (‖y - z‖ / ‖z‖) * g z) =ᵐ[volume]
        (fun z : E => g z * Real.log ‖y - z‖ - L z) := by
    filter_upwards [hne 0, hne y] with z hz hzy
    rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzy.symm))
      (norm_ne_zero_iff.mpr hz)]
    dsimp [L]
    ring
  have hlog (y : E) : Integrable (fun z : E => g z * Real.log ‖y - z‖) := by
    have he :
        (fun z : E => Real.log (‖y - z‖ / ‖z‖) * g z + L z) =ᵐ[volume]
          (fun z : E => g z * Real.log ‖y - z‖) := by
      filter_upwards [hquot y] with z hz
      rw [hz, sub_add_cancel]
    exact ((bridgePotential_integrable g M hg hb hw y).add hL).congr he
  let R := ‖x‖ + 1
  let S := ball (0 : E) (2 * R)
  let a : ℝ := -(2 * Real.pi)⁻¹
  let J : E → E := fun z => (g z * (‖x - z‖ ^ 2)⁻¹) • (x - z)
  have hR : 0 < R := by dsimp [R]; positivity
  have hx : ‖x‖ < R := by dsimp [R]; linarith
  have hS : MeasurableSet S := measurableSet_ball
  obtain ⟨hJS, hdS⟩ := bridgeDifferentiability_local hi hM hb hR hx
  obtain ⟨hJT, hdT⟩ := bridgeDifferentiability_tail hg hi hR hx (hlog x)
  have hJ : Integrable J := by
    have hu : IntegrableOn J (S ∪ Sᶜ) := hJS.union hJT
    simpa only [union_compl_self, IntegrableOn, Measure.restrict_univ] using hu
  refine ⟨hJ, ?_⟩
  have hd := (hdS.add (hdT.const_mul a)).sub_const (a * ∫ z, L z)
  have he :
      (fun y : E =>
        (a * ∫ z in S, g z * Real.log ‖y - z‖) +
        (a * ∫ z in Sᶜ, g z * Real.log ‖y - z‖) -
        (a * ∫ z, L z)) = bridgePotential g := by
    funext y
    have hq := integral_congr_ae (hquot y)
    rw [integral_sub (hlog y) hL] at hq
    unfold bridgePotential
    rw [hq, ← mul_add, integral_add_compl hS (hlog y)]
    simp only [a, one_div, mul_sub]
  have hD :
      innerSL ℝ (a • (∫ z in S, J z)) +
        a • innerSL ℝ (∫ z in Sᶜ, J z) =
        innerSL ℝ (a • (∫ z, J z)) := by
    rw [← map_smul, ← map_add, ← smul_add, integral_add_compl hS hJ]
  change HasFDerivAt (fun y : E =>
    (a * ∫ z in S, g z * Real.log ‖y - z‖) +
    (a * ∫ z in Sᶜ, g z * Real.log ‖y - z‖) -
    (a * ∫ z, L z))
    (innerSL ℝ (a • (∫ z in S, J z)) +
      a • innerSL ℝ (∫ z in Sᶜ, J z)) x at hd
  rw [he, hD] at hd
  exact hd

theorem bridgePotential_hasFDerivAt_zero
    (g : E → ℝ) (hg : AEStronglyMeasurable g volume) (hi : Integrable g)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ᵐ z ∂volume, |g z| ≤ M)
    (hw : Integrable (fun z : E => (1 + |Real.log ‖z‖|) * |g z|)) :
    HasFDerivAt (bridgePotential g) (innerSL ℝ (bridgeGradient g)) 0 := by
  have hd := (bridgePotential_hasFDerivAt g hg hi M hM hb hw (0 : E)).2
  simpa only [bridgeGradient, zero_sub, norm_neg, smul_neg, integral_neg,
    neg_smul, neg_neg, one_div] using hd

end PlanarArxiv.LogInverse
