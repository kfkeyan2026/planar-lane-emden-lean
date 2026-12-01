import ReversePohozaevActualRenormalizedRemainder
import ReducedLogPoleGradient
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff

namespace RadialPower.ReversePohozaev

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem physical_renormalized_tail_hasFDerivAt {f : E → ℝ}
    (hf : Continuous f) (hi : Integrable f) {R : ℝ} (hR : 0 < R)
    {x : E} (hx : ‖x‖ < R) :
    IntegrableOn (fun y : E => (f y * (‖x - y‖ ^ 2)⁻¹) • (x - y))
      {y : E | 2 * R < ‖y‖} ∧
    HasFDerivAt (fun z : E => ∫ y in {y : E | 2 * R < ‖y‖},
      f y * (Real.log ‖z - y‖ - Real.log (1 + ‖y‖)))
      (innerSL ℝ (∫ y in {y : E | 2 * R < ‖y‖},
        (f y * (‖x - y‖ ^ 2)⁻¹) • (x - y))) x := by
  let T : Set E := {y : E | 2 * R < ‖y‖}
  let μ : Measure E := volume.restrict T
  let F : E → E → ℝ :=
    fun z y => f y * (Real.log ‖z - y‖ - Real.log (1 + ‖y‖))
  let G : E → E → E :=
    fun z y => (f y * (‖z - y‖ ^ 2)⁻¹) • (z - y)
  let D : E → E → E →L[ℝ] ℝ :=
    fun z y => innerSL ℝ (G z y)
  let b : E → ℝ := fun y => ‖f y‖ / R
  have hT : MeasurableSet T :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hmem : ∀ᵐ y ∂μ, y ∈ T := ae_restrict_mem hT
  have hs : ball (0 : E) R ∈ 𝓝 x := by
    apply isOpen_ball.mem_nhds
    simpa only [mem_ball, dist_zero_right] using hx
  have hsep : ∀ y ∈ T, ∀ z ∈ ball (0 : E) R, R < ‖z - y‖ := by
    intro y hy z hz
    have hy' : 2 * R < ‖y‖ := hy
    have hz' : ‖z‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hz
    have hn : ‖y‖ - ‖z‖ ≤ ‖z - y‖ := by
      simpa only [norm_sub_rev] using norm_sub_norm_le y z
    linarith
  have hGmeas : ∀ z : E, AEStronglyMeasurable (G z) μ := by
    intro z
    have hfm : Measurable f := hf.measurable
    have hsub : Measurable (fun y : E => z - y) :=
      measurable_const.sub measurable_id
    have hm : Measurable (G z) :=
      (hfm.mul ((hsub.norm.pow_const 2).inv)).smul hsub
    exact hm.aestronglyMeasurable
  have hDmeas : AEStronglyMeasurable (D x) μ :=
    (innerSL ℝ).continuous.comp_aestronglyMeasurable (hGmeas x)
  have hbound : ∀ y ∈ T, ∀ z ∈ ball (0 : E) R, ‖G z y‖ ≤ b y := by
    intro y hy z hz
    have hn : 0 < ‖z - y‖ := lt_trans hR (hsep y hy z hz)
    calc
      ‖G z y‖ = ‖f y‖ / ‖z - y‖ := by
        simp only [G, norm_smul, norm_mul, norm_inv, norm_pow, norm_norm]
        field_simp
      _ ≤ ‖f y‖ / R :=
        div_le_div_of_nonneg_left (norm_nonneg _) hR (hsep y hy z hz).le
      _ = b y := rfl
  have hbint : Integrable b μ := (hi.norm.restrict).div_const R
  have hxball : x ∈ ball (0 : E) R := by
    simpa only [mem_ball, dist_zero_right] using hx
  have hGint : Integrable (G x) μ :=
    hbint.mono' (hGmeas x) (hmem.mono fun y hy => hbound y hy x hxball)
  have hFint : Integrable (F x) μ := by
    let P := RadialPower.SignedGreen.planeComplex
    let fc : ℂ → ℝ := fun w => f (P.symm w)
    have hfc : Continuous fc := hf.comp P.symm.continuous
    have hici : Integrable fc :=
      P.symm.measurePreserving.integrable_comp_of_integrable hi
    have hc := integrable_renormalized_log_kernel hfc hici (P x)
    have hp := P.measurePreserving.integrable_comp_of_integrable hc
    have hwhole : Integrable (F x) := by
      convert! hp using 1
      ext y
      change
        f y * (Real.log ‖x - y‖ - Real.log (1 + ‖y‖)) =
          f (P.symm (P y)) *
            (Real.log ‖P x - P y‖ - Real.log (1 + ‖P y‖))
      rw [P.symm_apply_apply, ← P.map_sub, P.norm_map, P.norm_map]
    exact hwhole.restrict
  have hFmeas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (F z) μ := by
    apply Filter.Eventually.of_forall
    intro z
    have hfm : Measurable f := hf.measurable
    have hsub : Measurable (fun y : E => z - y) :=
      measurable_const.sub measurable_id
    have hm : Measurable (F z) :=
      hfm.mul
        ((Real.measurable_log.comp hsub.norm).sub
          (Real.measurable_log.comp
            (measurable_const.add continuous_norm.measurable)))
    exact hm.aestronglyMeasurable
  have hDbound : ∀ᵐ y ∂μ, ∀ z ∈ ball (0 : E) R, ‖D z y‖ ≤ b y := by
    filter_upwards [hmem] with y hy
    intro z hz
    simpa only [D, innerSL_apply_norm] using hbound y hy z hz
  have hdiff : ∀ᵐ y ∂μ, ∀ z ∈ ball (0 : E) R,
      HasFDerivAt (fun w => F w y) (D z y) z := by
    filter_upwards [hmem] with y hy
    intro z hz
    have hne : z ≠ y := by
      intro he
      have hn := hsep y hy z hz
      simp only [he, sub_self, norm_zero] at hn
      linarith
    have hd :=
      ((RadialPower.ReducedEquations.hasFDerivAt_log_norm_sub hne).sub_const
        (Real.log (1 + ‖y‖))).const_mul (f y)
    (convert! hd using 1;
      simp [D, G, map_smul, smul_smul])
  have hdint :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      hs hFmeas hFint hDmeas hDbound hbint hdiff
  have hcomm :
      innerSL ℝ (∫ y, G x y ∂μ) = ∫ y, D x y ∂μ :=
    ((innerSL ℝ).integral_comp_comm hGint).symm
  refine ⟨hGint, ?_⟩
  change HasFDerivAt (fun z => ∫ y, F z y ∂μ)
    (innerSL ℝ (∫ y, G x y ∂μ)) x
  rw [hcomm]
  exact hdint

end RadialPower.ReversePohozaev
