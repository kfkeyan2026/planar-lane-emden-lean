-- PaperLogInverseEquicontinuity.lean
import PaperLogInversePotentialBound
import GreenQuotientKernelNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open MeasureTheory
open PlanarPDE.GreenQuotient

namespace PlanarArxiv.LogInverse

local notation "E" => EuclideanSpace ℝ (Fin 2)

private def truncatedLog (t : ℝ) (x : E) : ℝ :=
  Real.log (max t ‖x‖)

private theorem log_sub_le_div_of_le {t a b : ℝ}
    (ht : 0 < t) (hta : t ≤ a) (hab : a ≤ b) :
    Real.log b - Real.log a ≤ (b - a) / t := by
  have ha : 0 < a := ht.trans_le hta
  have hb : 0 < b := ha.trans_le hab
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have hfraction : b / a - 1 = (b - a) / a := by field_simp
  rw [hfraction] at h
  calc
    Real.log b - Real.log a ≤ (b - a) / a := h
    _ ≤ (b - a) / t :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab) ht hta

private theorem abs_log_sub_le_div {t a b : ℝ}
    (ht : 0 < t) (ha : t ≤ a) (hb : t ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / t := by
  rcases le_total a b with hab | hba
  · have hl := Real.log_le_log (ht.trans_le ha) hab
    rw [abs_of_nonpos (sub_nonpos.mpr hl), abs_of_nonpos (sub_nonpos.mpr hab),
      neg_sub, neg_sub]
    exact log_sub_le_div_of_le ht ha hab
  · have hl := Real.log_le_log (ht.trans_le hb) hba
    rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact log_sub_le_div_of_le ht hb hba

private theorem abs_max_sub_max_le (t a b : ℝ) :
    |max t a - max t b| ≤ |a - b| := by
  have upper (u v : ℝ) : max t u - max t v ≤ |u - v| := by
    apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith [le_max_left t v, abs_nonneg (u - v)]
    · linarith [le_max_right t v, le_abs_self (u - v)]
  have h := upper b a
  rw [abs_sub_comm b a] at h
  exact abs_le.mpr ⟨by linarith only [h], upper a b⟩

private theorem truncatedLog_sub_le {t : ℝ} (ht : 0 < t) (x x' : E) :
    |truncatedLog t x - truncatedLog t x'| ≤ ‖x - x'‖ / t := by
  unfold truncatedLog
  calc
    _ ≤ |max t ‖x‖ - max t ‖x'‖| / t :=
      abs_log_sub_le_div ht (le_max_left _ _) (le_max_left _ _)
    _ ≤ |‖x‖ - ‖x'‖| / t :=
      div_le_div_of_nonneg_right (abs_max_sub_max_le _ _ _) ht.le
    _ ≤ ‖x - x'‖ / t :=
      div_le_div_of_nonneg_right (abs_norm_sub_norm_le x x') ht.le

private theorem log_eq_truncatedLog_sub_kernel {t : ℝ}
    (ht : 0 < t) {x : E} (hx : x ≠ 0) :
    Real.log ‖x‖ = truncatedLog t x - (2 * Real.pi) * logKernel t x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [logKernel_eq_positive_part ht, mul_div_cancel₀ _ hp, truncatedLog,
    Real.log_div ht.ne' hn.ne']
  rcases le_total ‖x‖ t with h | h
  · rw [max_eq_left h,
      max_eq_left (sub_nonneg.mpr (Real.log_le_log hn h))]
    ring
  · rw [max_eq_right h,
      max_eq_right (sub_nonpos.mpr (Real.log_le_log ht h))]
    ring

private theorem translated_logKernel {t : ℝ} (ht : 0 < t) (y : E) :
    Integrable (fun z : E => logKernel t (y - z)) ∧
      (∫ z : E, logKernel t (y - z)) = t ^ 2 / 4 := by
  obtain ⟨hi, hv⟩ := logKernel_power_integral ht (show (0 : ℝ) < 1 by norm_num)
  simp only [Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (logKernel_nonneg ht _)] at hi hv
  have hGamma : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0), Real.Gamma_one, mul_one]
  rw [hGamma, mul_one] at hv
  have hv' : (∫ z : E, logKernel t z) = t ^ 2 / 4 := by
    rw [hv]
    field_simp [Real.pi_ne_zero]
  let radial : ℝ → ℝ := fun r => max (Real.log (t / r)) 0 / (2 * Real.pi)
  have hr (x : E) : logKernel t x = radial ‖x‖ :=
    logKernel_eq_positive_part ht x
  have hi' : Integrable (fun z : E => radial ‖z‖) := by
    simpa only [← hr] using hi
  have hnorm (z : E) : ‖z - y‖ = ‖y - z‖ := norm_sub_rev z y
  constructor
  · have h := RadialPower.ProjectedLinear.scaled_radial_integrable
      hi' (by norm_num : (0 : ℝ) < 1) y
    simpa only [one_pow, div_one, one_mul, hnorm, ← hr] using h
  · have h := RadialPower.ProjectedLinear.scaled_radial_integral
      radial (by norm_num : (0 : ℝ) < 1) y
    have heq : (∫ z : E, logKernel t (y - z)) = ∫ z : E, logKernel t z := by
      simpa only [one_pow, div_one, one_mul, hnorm, ← hr] using h
    exact heq.trans hv'

private theorem integrable_abs_source {g : E → ℝ}
    (hg : AEStronglyMeasurable g volume)
    (hw : Integrable (fun z : E => (1 + |Real.log ‖z‖|) * |g z|)) :
    Integrable (fun z : E => |g z|) := by
  apply hw.mono' (by simpa only [Real.norm_eq_abs] using hg.norm)
  filter_upwards with z
  change ‖|g z|‖ ≤ (1 + |Real.log ‖z‖|) * |g z|
  rw [Real.norm_eq_abs, abs_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [abs_nonneg (Real.log ‖z‖)])

private theorem bridgePotential_sub_bound
    {M t q : ℝ} {g : E → ℝ} {y y' : E}
    (_hM : 0 ≤ M) (ht : 0 < t) (hq : 0 ≤ q)
    (hg : AEStronglyMeasurable g volume)
    (hb : ∀ᵐ z : E ∂volume, |g z| ≤ M)
    (hw : Integrable (fun z : E => (1 + |Real.log ‖z‖|) * |g z|))
    (hmass : (∫ z : E, |g z|) ≤ M)
    (hd : ‖y - y'‖ / t ≤ q) :
    |bridgePotential g y - bridgePotential g y'| ≤ (t ^ 2 / 2 + q) * M := by
  let p : ℝ := 2 * Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  have hpone : 1 ≤ p := by dsimp [p]; linarith [Real.pi_gt_three]
  let f (u z : E) : ℝ := Real.log (‖u - z‖ / ‖z‖) * g z
  have hf (u : E) : Integrable (f u) :=
    bridgePotential_integrable g M hg hb hw u
  let A (z : E) : ℝ := M * logKernel t (y - z)
  let B (z : E) : ℝ := M * logKernel t (y' - z)
  let C (z : E) : ℝ := q * |g z|
  have hA : Integrable A := (translated_logKernel ht y).1.const_mul M
  have hB : Integrable B := (translated_logKernel ht y').1.const_mul M
  have hC : Integrable C := (integrable_abs_source hg hw).const_mul q
  have hmajor : ∀ᵐ z : E ∂volume,
      ‖f y z - f y' z‖ ≤ p * (A z + B z + C z) := by
    have hpoint (u : E) : ∀ᵐ z : E ∂volume, z ≠ u := by
      rw [ae_iff]
      simp
    filter_upwards [hb, hpoint 0, hpoint y, hpoint y'] with z hgz hz hzy hzy'
    have hx : y - z ≠ 0 := sub_ne_zero.mpr hzy.symm
    have hx' : y' - z ≠ 0 := sub_ne_zero.mpr hzy'.symm
    let d : ℝ := truncatedLog t (y - z) - truncatedLog t (y' - z)
    let k : ℝ := logKernel t (y - z)
    let k' : ℝ := logKernel t (y' - z)
    have hk : 0 ≤ k := logKernel_nonneg ht _
    have hk' : 0 ≤ k' := logKernel_nonneg ht _
    have heq : f y z - f y' z = ((d - p * k) + p * k') * g z := by
      dsimp [f, d, p, k, k']
      rw [Real.log_div (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hz),
        Real.log_div (norm_ne_zero_iff.mpr hx') (norm_ne_zero_iff.mpr hz),
        log_eq_truncatedLog_sub_kernel ht hx, log_eq_truncatedLog_sub_kernel ht hx']
      ring
    have hdiff : (y - z) - (y' - z) = y - y' := by abel
    have htr : |d| ≤ q := by
      have h := truncatedLog_sub_le ht (y - z) (y' - z)
      rw [hdiff] at h
      exact h.trans hd
    have habs : |(d - p * k) + p * k'| ≤ q + p * k + p * k' := by
      calc
        _ ≤ |d - p * k| + |p * k'| := abs_add_le _ _
        _ ≤ (|d| + |p * k|) + |p * k'| :=
          add_le_add (abs_sub d (p * k)) le_rfl
        _ ≤ _ := by
          rw [abs_of_nonneg (mul_nonneg hp.le hk),
            abs_of_nonneg (mul_nonneg hp.le hk')]
          linarith only [htr]
    rw [Real.norm_eq_abs, heq, abs_mul]
    calc
      _ ≤ (q + p * k + p * k') * |g z| :=
        mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ ≤ p * (A z + B z + C z) := by
        change (q + p * k + p * k') * |g z| ≤
          p * (M * k + M * k' + q * |g z|)
        have h₁ := mul_le_mul_of_nonneg_left hgz (mul_nonneg hp.le hk)
        have h₂ := mul_le_mul_of_nonneg_left hgz (mul_nonneg hp.le hk')
        have h₃ := mul_le_mul_of_nonneg_right hpone (mul_nonneg hq (abs_nonneg (g z)))
        linarith only [h₁, h₂, h₃]
  have hint := integral_mono_ae ((hf y).sub (hf y')).norm
    (((hA.add hB).add hC).const_mul p) hmajor
  simp only [Pi.sub_apply, Pi.add_apply] at hint
  have hAB : Integrable (fun z : E => A z+B z) := hA.add hB
  rw [integral_const_mul, integral_add hAB hC,
    integral_add hA hB] at hint
  have hAi : (∫ z : E, A z) = M * (t ^ 2 / 4) := by
    simp only [A, integral_const_mul, (translated_logKernel ht y).2]
  have hBi : (∫ z : E, B z) = M * (t ^ 2 / 4) := by
    simp only [B, integral_const_mul, (translated_logKernel ht y').2]
  have hCi : (∫ z : E, C z) = q * ∫ z : E, |g z| := by
    simp only [C, integral_const_mul]
  rw [hAi, hBi, hCi] at hint
  have hsum :
      M * (t ^ 2 / 4) + M * (t ^ 2 / 4) + q * (∫ z : E, |g z|) ≤
        (t ^ 2 / 2 + q) * M := by
    linarith only [mul_le_mul_of_nonneg_left hmass hq]
  have hnorm : |∫ z : E, (f y z - f y' z)| ≤
      p * ((t ^ 2 / 2 + q) * M) := by
    calc
      _ ≤ ∫ z : E, ‖f y z - f y' z‖ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun z : E => f y z - f y' z)
      _ ≤ _ := hint.trans (mul_le_mul_of_nonneg_left hsum hp.le)
  change |(-(1 / p)) * (∫ z : E, f y z) -
    (-(1 / p)) * (∫ z : E, f y' z)| ≤ _
  rw [← mul_sub, ← integral_sub (hf y) (hf y'), abs_mul, abs_neg,
    abs_of_pos (one_div_pos.mpr hp)]
  calc
    _ ≤ (1 / p) * (p * ((t ^ 2 / 2 + q) * M)) :=
      mul_le_mul_of_nonneg_left hnorm (one_div_pos.mpr hp).le
    _ = _ := by field_simp [hp.ne']

theorem bridgePotential_uniform_equicontinuity :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : ℝ) (g : E → ℝ), 0 ≤ M →
        AEStronglyMeasurable g volume →
        (∀ᵐ z : E ∂volume, |g z| ≤ M) →
        Integrable (fun z : E => (1 + |Real.log ‖z‖|) * |g z|) →
        (∫ z : E, |g z|) ≤ M →
        ∀ y y' : E, ‖y - y'‖ ≤ δ →
          |bridgePotential g y - bridgePotential g y'| ≤ ε * M := by
  intro ε hε
  let t : ℝ := min 1 ε
  have ht : 0 < t := lt_min (by norm_num) hε
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htε : t ≤ ε := min_le_right _ _
  have ht₂ : t ^ 2 ≤ ε := by
    calc
      t ^ 2 = t * t := pow_two _
      _ ≤ 1 * t := mul_le_mul_of_nonneg_right ht₁ ht.le
      _ = t := one_mul _
      _ ≤ ε := htε
  refine ⟨t * (ε / 2), mul_pos ht (by positivity), ?_⟩
  intro M g hM hg hb hw hmass y y' hy
  have hd : ‖y - y'‖ / t ≤ ε / 2 :=
    (div_le_iff₀ ht).mpr (by simpa only [mul_comm] using hy)
  exact (bridgePotential_sub_bound hM ht (by positivity : 0 ≤ ε / 2)
    hg hb hw hmass hd).trans
      (mul_le_mul_of_nonneg_right (by linarith only [ht₂]) hM)

theorem continuous_bridgePotential {g : E → ℝ}
    (hg : AEStronglyMeasurable g volume)
    (hb : ∃ B : ℝ, ∀ᵐ z : E ∂volume, |g z| ≤ B)
    (hw : Integrable (fun z : E => (1 + |Real.log ‖z‖|) * |g z|)) :
    Continuous (bridgePotential g) := by
  obtain ⟨B, hB⟩ := hb
  let I : ℝ := ∫ z : E, |g z|
  let M : ℝ := max B I
  have hI : 0 ≤ I := integral_nonneg (fun z => abs_nonneg (g z))
  have hmass : I ≤ M := le_max_right _ _
  have hM : 0 ≤ M := hI.trans hmass
  have hbound : ∀ᵐ z : E ∂volume, |g z| ≤ M := by
    filter_upwards [hB] with z hz
    exact hz.trans (le_max_left _ _)
  rw [Metric.continuous_iff]
  intro y ε hε
  have hden : 0 < M + 1 := by positivity
  let η : ℝ := ε / (M + 1)
  have hη : 0 < η := div_pos hε hden
  obtain ⟨δ, hδ, h⟩ := bridgePotential_uniform_equicontinuity η hη
  refine ⟨δ, hδ, ?_⟩
  intro y' hy'
  have hd : ‖y' - y‖ ≤ δ := by
    simpa only [dist_eq_norm] using hy'.le
  have hout := h M g hM hg hbound hw hmass y' y hd
  rw [Real.dist_eq]
  apply hout.trans_lt
  calc
    η * M < η * (M + 1) :=
      mul_lt_mul_of_pos_left (by linarith) hη
    _ = ε := div_mul_cancel₀ ε hden.ne'

end PlanarArxiv.LogInverse
