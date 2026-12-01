import PaperLogPotentialDifferentiability
import ReversePohozaevLocalNewtonGradient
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

theorem bridgePotential_lipschitzOnWith_ball
    (g : E → ℝ) (hg : AEStronglyMeasurable g volume) (hi : Integrable g)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ᵐ z ∂volume, |g z| ≤ M)
    (hw : Integrable (fun z : E => (1 + |Real.log ‖z‖|) * |g z|))
    (R : ℝ) (hR : 0 < R) :
    ∃ C : NNReal, LipschitzOnWith C (bridgePotential g) (ball (0 : E) R) := by
  let S := ball (0 : E) (2 * R)
  let f := S.indicator g
  let a : ℝ := -(2 * Real.pi)⁻¹
  let χ : ContDiffBump (0 : ℂ) := ⟨4 * R, 5 * R, by positivity, by linarith⟩
  have hc : ContDiff ℝ 1 (χ : ℂ → ℝ) := χ.contDiff
  have hS : MeasurableSet S := measurableSet_ball
  have hf : Integrable f := hi.indicator hS
  have hfb : ∀ᵐ z ∂volume, |f z| ≤ M := by
    filter_upwards [hb] with z hz
    by_cases hs : z ∈ S
    · simpa only [f, indicator_of_mem hs] using hz
    · simpa only [f, indicator_of_notMem hs, abs_zero] using hM
  have hkernel := integrable_planarLogGradient hc χ.hasCompactSupport
  let B : ℝ := M * ∫ w : E, ‖planarLogGradient χ w‖
  let b : E → ℝ := fun z => ‖g z‖ / R
  let T : ℝ := ∫ z in Sᶜ, b z
  have hbint : Integrable b (volume.restrict Sᶜ) :=
    (hi.norm.restrict).div_const R
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg hM (integral_nonneg fun _ => norm_nonneg _)
  have hT : 0 ≤ T := by
    dsimp [T]
    exact integral_nonneg fun z => div_nonneg (norm_nonneg _) hR.le
  let C : NNReal := ⟨B + ‖a‖ * T, add_nonneg hB (mul_nonneg (norm_nonneg _) hT)⟩
  let J : E → E → E := fun x z =>
    (g z * (‖x - z‖ ^ 2)⁻¹) • (x - z)
  let D : E → E →L[ℝ] ℝ := fun x => innerSL ℝ (a • (∫ z, J x z))
  have hd (x : E) : HasFDerivAt (bridgePotential g) (D x) x :=
    (bridgePotential_hasFDerivAt g hg hi M hM hb hw x).2
  have hD (x : E) (hx : x ∈ ball (0 : E) R) : ‖D x‖₊ ≤ C := by
    have hx' : ‖x‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hx
    have hJ : Integrable (J x) :=
      (bridgePotential_hasFDerivAt g hg hi M hM hb hw x).1
    have hgrad :
        (fun z => f z • planarLogGradient χ (x - z)) =
          (fun z => a • S.indicator (J x) z) := by
      funext z
      by_cases hz : z ∈ S
      · have hz' : ‖z‖ < 2 * R := by
          simpa only [S, mem_ball, dist_zero_right] using hz
        have hn : ‖planeComplex (x - z)‖ < 4 * R := by
          rw [planeComplex.norm_map]
          exact (norm_sub_le x z).trans_lt (by linarith)
        have hp : planeComplex (x - z) ∈ ball (0 : ℂ) (4 * R) := by
          simpa only [mem_ball, dist_zero_right] using hn
        have hone : (χ : ℂ → ℝ) =ᶠ[𝓝 (planeComplex (x - z))] (fun _ => 1) := by
          filter_upwards [isOpen_ball.mem_nhds hp] with w hw'
          exact χ.one_of_mem_closedBall (ball_subset_closedBall hw')
        rw [RadialPower.ReversePohozaev.planarLogGradient_eq_real_inverse hone]
        simp only [f, indicator_of_mem hz, J, a]
        module
      · simp only [f, indicator_of_notMem hz, zero_smul, smul_zero]
    have hnear : ‖a • (∫ z in S, J x z)‖ ≤ B := by
      have hconv := bounded_convolution_uniform_bound hkernel hf.aestronglyMeasurable hfb x
      have he :
          (∫ z, f z • planarLogGradient χ (x - z)) = a • (∫ z in S, J x z) := by
        rw [hgrad, integral_smul, integral_indicator hS]
      rw [← he]
      simpa [B, mul_comm] using hconv.2
    have htail : ‖∫ z in Sᶜ, J x z‖ ≤ T := by
      apply norm_integral_le_of_norm_le hbint
      filter_upwards [ae_restrict_mem hS.compl] with z hz
      have hz' : 2 * R ≤ ‖z‖ := le_of_not_gt (by
        simpa only [S, mem_compl_iff, mem_ball, dist_zero_right] using hz)
      have hn : ‖z‖ - ‖x‖ ≤ ‖x - z‖ := by
        simpa only [norm_sub_rev] using norm_sub_norm_le z x
      have hsep : R < ‖x - z‖ := by linarith
      have hpos : 0 < ‖x - z‖ := hR.trans hsep
      calc
        ‖J x z‖ = ‖g z‖ / ‖x - z‖ := by
          simp only [J, norm_smul, norm_mul, norm_inv, norm_pow, norm_norm]
          field_simp [hpos.ne']
        _ ≤ b z :=
          div_le_div_of_nonneg_left (norm_nonneg _) hR hsep.le
    change ‖D x‖ ≤ B + ‖a‖ * T
    dsimp only [D]
    rw [innerSL_apply_norm, ← integral_add_compl hS hJ, smul_add]
    calc
      ‖a • (∫ z in S, J x z) + a • (∫ z in Sᶜ, J x z)‖
          ≤ ‖a • (∫ z in S, J x z)‖ + ‖a • (∫ z in Sᶜ, J x z)‖ :=
        norm_add_le _ _
      _ ≤ B + ‖a‖ * T := by
        apply add_le_add hnear
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left htail (norm_nonneg a)
  refine ⟨C, ?_⟩
  exact (convex_ball (0 : E) R).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun x _ => (hd x).hasFDerivWithinAt) hD

end PlanarArxiv.LogInverse
