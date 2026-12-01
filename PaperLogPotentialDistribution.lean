import DifferentialGeometry.Analysis.Integration.Integral.Laplacian
import PaperLogInversePotentialBound
import SignedGreenPlanarDistribution
import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.Distribution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace PlanarArxiv.LogInverse

open PlanarPDE.GreenQuotient
open DifferentialGeometry.Analysis
open RadialPower.SignedGreen

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

private theorem distribution_kernel_integral (y : E) :
    Integrable (fun z : E => logKernel 1 (y - z)) ∧
      (∫ z : E, logKernel 1 (y - z)) = ∫ z : E, logKernel 1 z := by
  let k : ℝ → ℝ := fun r => max (Real.log (1 / r)) 0 / (2 * Real.pi)
  have hk (x : E) : logKernel 1 x = k ‖x‖ :=
    logKernel_eq_positive_part (by norm_num : (0 : ℝ) < 1) x
  have hi : Integrable (logKernel 1 : E → ℝ) := by
    have h := (logKernel_power_integral
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)).1
    simpa only [Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (logKernel_nonneg (by norm_num : (0 : ℝ) < 1) _)] using h
  have hr : Integrable (fun z : E => k ‖z‖) := by
    simpa only [← hk] using hi
  have hs (z : E) : ‖z - y‖ = ‖y - z‖ := norm_sub_rev z y
  constructor
  · simpa only [one_pow, div_one, one_mul, hs, ← hk] using
      RadialPower.ProjectedLinear.scaled_radial_integrable
        hr (by norm_num : (0 : ℝ) < 1) y
  · simpa only [one_pow, div_one, one_mul, hs, ← hk] using
      RadialPower.ProjectedLinear.scaled_radial_integral
        k (by norm_num : (0 : ℝ) < 1) y

private theorem distribution_kernel_bound (y z : E) (hz : z ≠ 0)
    (hzy : z ≠ y) :
    |Real.log (‖y - z‖ / ‖z‖)| ≤
      2 * ell y * (1 + |Real.log ‖z‖|) +
        (2 * Real.pi) * logKernel 1 (y - z) := by
  have hb : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have ha : 0 < ‖y - z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hzy.symm)
  have hp : 0 < 2 * Real.pi := by positivity
  have hk : 0 ≤ logKernel 1 (y - z) := logKernel_nonneg (by norm_num) _
  have hlogTwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hlog : Real.log (1 + ‖z‖) ≤ 1 + |Real.log ‖z‖| := by
    by_cases h : ‖z‖ ≤ 1
    · have hm : Real.log (1 + ‖z‖) ≤ Real.log 2 :=
        Real.log_le_log (by positivity) (by linarith)
      linarith [abs_nonneg (Real.log ‖z‖)]
    · have hm : Real.log (1 + ‖z‖) ≤ Real.log (2 * ‖z‖) :=
        Real.log_le_log (by positivity) (by linarith [lt_of_not_ge h])
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hb.ne'] at hm
      linarith [le_abs_self (Real.log ‖z‖)]
  have hupper : Real.log ‖y - z‖ ≤ ell y + |Real.log ‖z‖| := by
    have hn : ‖y - z‖ ≤ (1 + ‖y‖) * (1 + ‖z‖) := by
      calc
        ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ (1 + ‖y‖) * (1 + ‖z‖) := by
          nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg z)]
    have h := Real.log_le_log ha hn
    rw [Real.log_mul (by positivity : (1 + ‖y‖ : ℝ) ≠ 0)
      (by positivity : (1 + ‖z‖ : ℝ) ≠ 0)] at h
    unfold ell
    linarith
  have hlower : -Real.log ‖y - z‖ ≤ (2 * Real.pi) * logKernel 1 (y - z) := by
    rw [logKernel_eq_positive_part (by norm_num : (0 : ℝ) < 1),
      mul_div_cancel₀ _ hp.ne', ← Real.log_inv, ← one_div]
    exact le_max_left _ _
  have hfactor : 0 ≤ (ell y - 1) * |Real.log ‖z‖| :=
    mul_nonneg (sub_nonneg.mpr (one_le_ell y)) (abs_nonneg _)
  rw [Real.log_div ha.ne' hb.ne', abs_le]
  constructor
  · nlinarith [le_abs_self (Real.log ‖z‖), one_le_ell y, abs_nonneg (Real.log ‖z‖)]
  · nlinarith [neg_abs_le (Real.log ‖z‖), one_le_ell y, mul_nonneg hp.le hk]

private theorem distribution_integral_laplacian_zero {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hcφ : HasCompactSupport φ) :
    (∫ y, Δ φ y) = 0 := by
  have h := integral_smul_laplacian_eq_integral_laplacian_smul
    (μ := volume) (f := fun _ : E => (1 : ℝ)) hφ hcφ (fun _ _ => contDiffAt_const)
  simpa only [laplacian_const, Pi.zero_apply, smul_zero, integral_zero, smul_eq_mul, mul_one, mul_zero] using h.symm

private theorem distribution_integral_log_shift {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hcφ : HasCompactSupport φ) (z : E) :
    (∫ y : E, Real.log ‖y - z‖ * Δ φ y) = (2 * Real.pi) * φ z := by
  let ψ : E → ℝ := fun t => φ (t + z)
  let χ : ℂ → ℝ := ψ ∘ planeComplex.symm
  have hψ : ContDiff ℝ 2 ψ := hφ.comp (contDiff_id.add contDiff_const)
  have hcψ : HasCompactSupport ψ := hcφ.comp_homeomorph (Homeomorph.addRight z)
  have hχ : ContDiff ℝ 2 χ :=
    hψ.comp planeComplex.symm.toContinuousLinearEquiv.contDiff
  have hcχ : HasCompactSupport χ := hcψ.comp_homeomorph planeComplex.symm.toHomeomorph
  have hL (t : E) : Δ ψ t = Δ φ (t + z) := by
    simp only [ψ, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_comp_add_right]
  have hLc (w : ℂ) : Δ χ w = Δ ψ (planeComplex.symm w) :=
    planeComplex.symm.laplacian_comp ψ w
  have hm : MeasurePreserving planeComplex volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr_symm
  have he : MeasurableEmbedding planeComplex :=
    planeComplex.toHomeomorph.measurableEmbedding
  have hchange := hm.integral_comp he (fun w : ℂ => Real.log ‖w‖ * Δ χ w)
  have hplane :
      (∫ t : E, Real.log ‖t‖ * Δ φ (t + z)) = (2 * Real.pi) * φ z := by
    simpa only [Function.comp_apply, hLc, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.symm_apply_apply, hL, χ, ψ,
      LinearIsometryEquiv.map_zero, zero_add] using
        hchange.trans (integral_log_norm_mul_laplacian hcχ hχ)
  let f : E → ℝ := fun y => Real.log ‖y - z‖ * Δ φ y
  have htranslate : (∫ t : E, f (t + z)) = ∫ y : E, f y := by
    exact integral_add_right_eq_self f z
  exact htranslate.symm.trans (by simpa only [f, add_sub_cancel_right] using hplane)

/-- The literal logarithmic ratio potential has distributional Laplacian `-g`. -/
theorem bridgePotential_distribution (g : E → ℝ)
    (hg : AEStronglyMeasurable g volume) (hi : Integrable g)
    (M : ℝ) (_hM : 0 ≤ M) (hb : ∀ᵐ z : E ∂volume, |g z| ≤ M)
    (hw : Integrable (fun z : E => (1 + |Real.log ‖z‖|) * |g z|))
    (φ : E → ℝ) (hφ : ContDiff ℝ 2 φ) (hcφ : HasCompactSupport φ) :
    Integrable (fun y : E => bridgePotential g y * Δ φ y) ∧
      Integrable (fun y : E => g y * φ y) ∧
      (∫ y : E, bridgePotential g y * Δ φ y) = -(∫ y : E, g y * φ y) := by
  let D : E → ℝ := Δ φ
  let w : E → ℝ := fun z => (1 + |Real.log ‖z‖|) * |g z|
  let K : E → E → ℝ := fun y z => Real.log (‖y - z‖ / ‖z‖)
  let F : E × E → ℝ := fun p => K p.1 p.2 * g p.2 * D p.1
  have hDc : Continuous D :=
    continuous_iff_continuousAt.mpr (fun x =>
      (hφ.contDiffAt (x := x)).continuousAt_laplacian)
  have hDs : HasCompactSupport D :=
    hcφ.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset φ)
  have hDi : Integrable D := hDc.integrable_of_hasCompactSupport hDs
  have hDzero : (∫ y : E, D y) = 0 := distribution_integral_laplacian_zero hφ hcφ
  have hK : Measurable (fun p : E × E => K p.1 p.2) :=
    (((continuous_fst.sub continuous_snd).norm.measurable).div
      continuous_snd.norm.measurable).log
  have hg' : AEStronglyMeasurable (fun p : E × E => g p.2)
      ((volume : Measure E).prod (volume : Measure E)) := by
    apply hg.comp_quasiMeasurePreserving
    exact Measure.quasiMeasurePreserving_snd
  have hFm : AEStronglyMeasurable F ((volume : Measure E).prod (volume : Measure E)) :=
    (hK.aestronglyMeasurable.mul hg').mul
      (hDc.comp continuous_fst).aestronglyMeasurable
  have hsection (y : E) : Integrable (fun z : E => F (y, z)) :=
    (bridgePotential_integrable g M hg hb hw y).mul_const (D y)
  let A : E → ℝ := fun y =>
    2 * ell y * (∫ z : E, w z) +
      (2 * Real.pi * M) * (∫ z : E, logKernel 1 z)
  have hAc : Continuous A :=
    ((continuous_const.mul continuous_ell).mul continuous_const).add continuous_const
  have hAi : Integrable (fun y : E => A y * ‖D y‖) := by
    apply (hAc.mul hDc.norm).integrable_of_hasCompactSupport
    apply hDs.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport D)
    intro x hx
    by_contra hn
    have hz : D x = 0 := image_eq_zero_of_notMem_tsupport hn
    exact hx (by simp [hz])
  have hbound (y : E) : (∫ z : E, ‖F (y, z)‖) ≤ A y * ‖D y‖ := by
    have h₁ : Integrable (fun z : E => (2 * ell y) * w z) :=
      hw.const_mul _
    have h₂ : Integrable (fun z : E => (2 * Real.pi * M) * logKernel 1 (y - z)) :=
      (distribution_kernel_integral y).1.const_mul _
    have h0 : ∀ᵐ z : E ∂volume, z ≠ 0 := by rw [ae_iff]; simp
    have hy : ∀ᵐ z : E ∂volume, z ≠ y := by rw [ae_iff]; simp
    have hmajor : ∀ᵐ z : E ∂volume,
        ‖F (y, z)‖ ≤
          ((2 * ell y) * w z + (2 * Real.pi * M) * logKernel 1 (y - z)) * ‖D y‖ := by
      filter_upwards [hb, h0, hy] with z hgz hz hzy
      have hk : 0 ≤ (2 * Real.pi) * logKernel 1 (y - z) :=
        mul_nonneg (by positivity) (logKernel_nonneg (by norm_num) _)
      simp only [F, K, Real.norm_eq_abs, abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      calc
        _ ≤ (2 * ell y * (1 + |Real.log ‖z‖|) +
              (2 * Real.pi) * logKernel 1 (y - z)) * |g z| :=
          mul_le_mul_of_nonneg_right (distribution_kernel_bound y z hz hzy) (abs_nonneg _)
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hgz hk
          dsimp only [w]
          linarith only [h]
    have h := integral_mono_ae (hsection y).norm ((h₁.add h₂).mul_const _) hmajor
    simp only [Pi.add_apply] at h
    rw [integral_mul_const, integral_add h₁ h₂, integral_const_mul,
      integral_const_mul, (distribution_kernel_integral y).2] at h
    exact h
  have hNm : AEStronglyMeasurable (fun y : E => ∫ z : E, ‖F (y, z)‖) volume := by
    exact hFm.norm.integral_prod_right'
  have hFi : Integrable F ((volume : Measure E).prod (volume : Measure E)) := by
    apply (integrable_prod_iff hFm).2
    refine ⟨Filter.Eventually.of_forall hsection, hAi.mono' hNm ?_⟩
    exact Filter.Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact hbound y)
  have houter : Integrable (fun y : E => ∫ z : E, F (y, z)) volume := by
    exact hFi.integral_prod_left
  let a : ℝ := -(1 / (2 * Real.pi))
  have hP (y : E) : bridgePotential g y * D y = a * (∫ z : E, F (y, z)) := by
    simp only [F, K, a, bridgePotential, integral_mul_const]
    ring
  have hφb : ∃ B : ℝ, ∀ y : E, ‖φ y‖ ≤ B := by
    obtain ⟨B, hB⟩ := hcφ.exists_bound_of_continuous hφ.continuous
    exact ⟨B, hB⟩
  obtain ⟨B, hB⟩ := hφb
  have hgφ : Integrable (fun y : E => g y * φ y) :=
    (hi.norm.mul_const B).mono' (hg.mul hφ.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun y => by
        simpa only [norm_mul] using mul_le_mul_of_nonneg_left (hB y) (norm_nonneg (g y))))
  have hswap : Integrable (fun p : E × E => F (p.2, p.1))
      ((volume : Measure E).prod (volume : Measure E)) := by
    exact integrable_swap_iff.mp hFi
  have hslices : ∀ᵐ z : E ∂volume, Integrable (fun y : E => F (y, z)) :=
    ((integrable_prod_iff hswap.aestronglyMeasurable).1 hswap).1
  have hz0 : ∀ᵐ z : E ∂volume, z ≠ 0 := by rw [ae_iff]; simp
  have htested : ∀ᵐ z : E ∂volume,
      (∫ y : E, F (y, z)) = (2 * Real.pi) * (g z * φ z) := by
    filter_upwards [hslices, hz0] with z hzF hz
    by_cases hgz : g z = 0
    · simp [F, hgz]
    have hratio : Integrable (fun y : E => K y z * D y) := by
      apply (hzF.const_mul (g z)⁻¹).congr
      exact Filter.Eventually.of_forall (fun y => by
        change (g z)⁻¹ * (K y z * g z * D y) = K y z * D y
        field_simp)
    have heq : (fun y : E => Real.log ‖y - z‖ * D y) =ᵐ[volume]
        (fun y : E => K y z * D y + Real.log ‖z‖ * D y) := by
      have hy : ∀ᵐ y : E ∂volume, y ≠ z := by rw [ae_iff]; simp
      filter_upwards [hy] with y hy
      dsimp only [K]
      rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
        (norm_ne_zero_iff.mpr hz)]
      ring
    have hlog := integral_congr_ae heq
    rw [integral_add hratio (hDi.const_mul _), integral_const_mul, hDzero,
      mul_zero, add_zero] at hlog
    have hshift := distribution_integral_log_shift hφ hcφ z
    change (∫ y : E, Real.log ‖y - z‖ * D y) = _ at hshift
    calc
      (∫ y : E, F (y, z)) = g z * (∫ y : E, K y z * D y) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun y => by dsimp only [F]; ring)
      _ = (2 * Real.pi) * (g z * φ z) := by rw [← hlog, hshift]; ring
  have hFubini : (∫ y : E, ∫ z : E, F (y, z)) =
      ∫ z : E, ∫ y : E, F (y, z) := by
    exact integral_integral_swap hFi
  refine ⟨?_, hgφ, ?_⟩
  · change Integrable (fun y : E => bridgePotential g y * D y)
    simpa only [hP] using houter.const_mul a
  · change (∫ y : E, bridgePotential g y * D y) = _
    simp only [hP]
    rw [integral_const_mul, hFubini, integral_congr_ae htested, integral_const_mul]
    dsimp only [a]
    field_simp [Real.pi_ne_zero]

end PlanarArxiv.LogInverse
