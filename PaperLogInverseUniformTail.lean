import Mathlib
import PaperLogInversePotentialBound
import LinearCoreLogPlane

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open MeasureTheory
open RadialPower.ProjectedLinear

namespace PlanarArxiv.LogInverse

local notation "E" => EuclideanSpace ℝ (Fin 2)

private def tailWeight (z : E) : ℝ := 1 + |Real.log ‖z‖|

private theorem tailWeight_one_le (z : E) : 1 ≤ tailWeight z := by
  unfold tailWeight
  linarith [abs_nonneg (Real.log ‖z‖)]

private theorem tailWeight_measurable : Measurable tailWeight := by
  unfold tailWeight
  exact measurable_const.add continuous_norm.measurable.log.abs

private theorem absorb_ell {a : ℝ} (ha : 0 < a) (z : E) :
    ell z ≤ (1 + 1 / a) * (1 + ‖z‖) ^ a := by
  let x : ℝ := 1 + ‖z‖
  have hx₁ : 1 ≤ x := by dsimp [x]; linarith [norm_nonneg z]
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx₁
  have hxa : 1 ≤ x ^ a := Real.one_le_rpow hx₁ ha.le
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)
  rw [Real.log_rpow hx] at hlog
  have h : Real.log x ≤ x ^ a / a := by
    apply (le_div_iff₀ ha).2
    linarith only [hlog]
  change 1 + Real.log x ≤ (1 + 1 / a) * x ^ a
  calc
    _ ≤ x ^ a + x ^ a / a := add_le_add hxa h
    _ = _ := by ring

private theorem absorbed_envelope {m A : ℝ} (hm : 2 < m) (hA : 0 ≤ A)
    (g : E → ℝ)
    (h : ∀ᵐ z : E ∂volume, |g z| ≤ A * (1 + ‖z‖) ^ (-m) * ell z) :
    ∀ᵐ z : E ∂volume,
      |g z| ≤ (A * (1 + 1 / ((m - 2) / 4))) *
        (1 + ‖z‖) ^ (-((m + 2) / 2 + (m - 2) / 4)) := by
  let a : ℝ := (m - 2) / 4
  let p : ℝ := (m + 2) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  filter_upwards [h] with z hz
  let x : ℝ := 1 + ‖z‖
  have hx : 0 < x := by dsimp [x]; positivity
  change |g z| ≤ (A * (1 + 1 / a)) * x ^ (-(p + a))
  calc
    |g z| ≤ A * x ^ (-m) * ell z := hz
    _ ≤ A * x ^ (-m) * ((1 + 1 / a) * x ^ a) :=
      mul_le_mul_of_nonneg_left (absorb_ell ha z)
        (mul_nonneg hA (Real.rpow_nonneg hx.le _))
    _ = (A * (1 + 1 / a)) * (x ^ (-m) * x ^ a) := by ring
    _ = _ := by
      rw [← Real.rpow_add hx]
      congr 2
      dsimp [p, a]
      ring

private theorem decay_le_one {p : ℝ} (hp : 0 ≤ p) (z : E) :
    (1 + ‖z‖) ^ (-p) ≤ 1 := by
  have hx : 0 < (1 : ℝ) + ‖z‖ := by positivity
  rw [Real.rpow_neg hx.le]
  apply inv_le_one_of_one_le₀
  exact Real.one_le_rpow (by linarith [norm_nonneg z]) hp

private theorem abs_integral_le_majorant {f D : E → ℝ}
    (hf : Integrable f) (hD : Integrable D)
    (h : ∀ᵐ z : E ∂volume, |f z| ≤ D z) :
    |∫ z : E, f z| ≤ ∫ z : E, D z := by
  have h' : (fun z : E => ‖f z‖) ≤ᵐ[volume] D := by
    filter_upwards [h] with z hz
    simpa only [Real.norm_eq_abs] using hz
  calc
    |∫ z : E, f z| ≤ ∫ z : E, ‖f z‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _ ≤ _ := integral_mono_ae hf.norm hD h'

private theorem decay_prerequisites {p B : ℝ} (hp : 2 < p) (hB : 0 ≤ B)
    (g : E → ℝ) (hg : AEStronglyMeasurable g volume)
    (hb : ∀ᵐ z : E ∂volume, |g z| ≤ B * (1 + ‖z‖) ^ (-p)) :
    Integrable g ∧
      Integrable (fun z : E => tailWeight z * |g z|) ∧
      (∀ᵐ z : E ∂volume, |g z| ≤ B) ∧
      (∫ z : E, tailWeight z * |g z|) ≤ B * coreLogMass p ∧
      |∫ z : E, g z| ≤ B * coreLogMass p := by
  let D : E → ℝ := fun z => B * coreLogDensity p ‖z‖
  have hD : Integrable D := (core_log_plane_integrable hp).const_mul B
  have hw : ∀ᵐ z : E ∂volume, tailWeight z * |g z| ≤ D z := by
    filter_upwards [hb] with z hz
    have ht : 0 ≤ tailWeight z :=
      le_trans zero_le_one (tailWeight_one_le z)
    calc
      tailWeight z * |g z| ≤ tailWeight z * (B * (1 + ‖z‖) ^ (-p)) :=
        mul_le_mul_of_nonneg_left hz ht
      _ = D z := by dsimp [D, tailWeight, coreLogDensity]; ring
  have hab : ∀ᵐ z : E ∂volume, |g z| ≤ D z := by
    filter_upwards [hw] with z hz
    exact (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (tailWeight_one_le z) (abs_nonneg (g z))
      : |g z| ≤ tailWeight z * |g z|).trans hz
  have hi : Integrable g := hD.mono' hg (by
    simpa only [Real.norm_eq_abs] using hab)
  have hiw : Integrable (fun z : E => tailWeight z * |g z|) := by
    apply hD.mono' (tailWeight_measurable.aestronglyMeasurable.mul hg.norm)
    filter_upwards [hw] with z hz
    simp only [Pi.mul_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg
      (mul_nonneg (le_trans zero_le_one (tailWeight_one_le z)) (abs_nonneg _))]
    exact hz
  have hDint : (∫ z : E, D z) = B * coreLogMass p := by
    unfold D coreLogMass
    rw [integral_const_mul]
  refine ⟨hi, hiw, ?_, ?_, ?_⟩
  · filter_upwards [hb] with z hz
    simpa only [mul_one] using
      hz.trans (mul_le_mul_of_nonneg_left (decay_le_one (by linarith) z) hB)
  · rw [← hDint]
    exact integral_mono_ae hiw hD hw
  · rw [← hDint]
    exact abs_integral_le_majorant hi hD hab

theorem PaperLogInverseUniformTailPrerequisites (m : ℝ) (hm : 2 < m) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (A : ℝ) (g : E → ℝ), 0 ≤ A →
        AEStronglyMeasurable g volume →
        (∀ᵐ z : E ∂volume, |g z| ≤ A * (1 + ‖z‖) ^ (-m) * ell z) →
        Integrable g ∧
          Integrable (fun z : E => (1 + |Real.log ‖z‖|) * |g z|) ∧
          (∀ᵐ z : E ∂volume, |g z| ≤ A * K) := by
  let a : ℝ := (m - 2) / 4
  let p : ℝ := (m + 2) / 2 + a
  have ha : 0 < a := by dsimp [a]; linarith
  have hp : 2 < p := by dsimp [p]; linarith
  refine ⟨1 + 1 / a, by positivity, ?_⟩
  intro A g hA hg hb
  have hB : 0 ≤ A * (1 + 1 / a) := by positivity
  obtain ⟨hi, hw, hs, _, _⟩ :=
    decay_prerequisites hp hB g hg (absorbed_envelope hm hA g hb)
  exact ⟨hi, hw, hs⟩

private def tailError (y z : E) : ℝ :=
  Real.log (‖y - z‖ / ‖z‖) - ell y

private theorem compact_error_bound {y z : E}
    (hy : 1 ≤ ‖y‖) (hz : z ≠ 0) (hhalf : 2 * ‖z‖ ≤ ‖y‖) :
    |tailError y z| ≤ 3 * tailWeight z := by
  let r : ℝ := ‖y‖
  let d : ℝ := ‖y - z‖
  have hr : 0 < r := by dsimp [r]; linarith
  have hdLower : r - ‖z‖ ≤ d := by
    have h := norm_add_le (y - z) z
    rw [sub_add_cancel] at h
    dsimp [r, d]
    linarith
  have hdUpper : d ≤ r + ‖z‖ := norm_sub_le y z
  have hd : 0 < d := by change 2 * ‖z‖ ≤ r at hhalf; linarith
  have hqLower : (1 : ℝ) / 2 ≤ d / r := by
    apply (le_div_iff₀ hr).2
    change 2 * ‖z‖ ≤ r at hhalf
    linarith
  have hqUpper : d / r ≤ 2 := by
    apply (div_le_iff₀ hr).2
    change 2 * ‖z‖ ≤ r at hhalf
    linarith
  have hlogTwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hqAbs : |Real.log (d / r)| ≤ 1 := by
    have hlo := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hqLower
    have hhi := Real.log_le_log (div_pos hd hr) hqUpper
    rw [Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_one, zero_sub] at hlo
    exact abs_le.mpr ⟨by linarith, hhi.trans hlogTwo⟩
  have hlogLower : Real.log r ≤ Real.log (1 + r) :=
    Real.log_le_log hr (by linarith)
  have hlogUpper : Real.log (1 + r) ≤ Real.log 2 + Real.log r := by
    have h := Real.log_le_log (by positivity : 0 < 1 + r)
      (show 1 + r ≤ 2 * r by change 1 ≤ r at hy; linarith)
    rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hr.ne'] at h
  have hdiff : |Real.log r - ell y| ≤ 2 := by
    change |Real.log r - (1 + Real.log (1 + r))| ≤ 2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsplit :
      tailError y z =
        (Real.log (d / r) + (Real.log r - ell y)) - Real.log ‖z‖ := by
    unfold tailError
    change Real.log (d / ‖z‖) - ell y = _
    rw [Real.log_div hd.ne' (norm_ne_zero_iff.mpr hz),
      Real.log_div hd.ne' hr.ne']
    ring
  rw [hsplit]
  calc
    _ ≤ |Real.log (d / r) + (Real.log r - ell y)| + |Real.log ‖z‖| :=
      abs_sub _ _
    _ ≤ (|Real.log (d / r)| + |Real.log r - ell y|) + |Real.log ‖z‖| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 3 * tailWeight z := by
      unfold tailWeight
      linarith [abs_nonneg (Real.log ‖z‖)]

private theorem error_integrable_and_value (g : E → ℝ) (M : ℝ)
    (hg : AEStronglyMeasurable g volume) (hi : Integrable g)
    (hb : ∀ᵐ z : E ∂volume, |g z| ≤ M)
    (hw : Integrable (fun z : E => tailWeight z * |g z|)) (y : E) :
    Integrable (fun z => tailError y z * g z) ∧
      bridgePotential g y / ell y + (1 / (2 * Real.pi)) * (∫ z : E, g z) =
        -(1 / (2 * Real.pi)) * (∫ z : E, tailError y z * g z) / ell y := by
  have hk := bridgePotential_integrable g M hg hb hw y
  have he : ell y ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_ell y))
  have hf : (fun z => tailError y z * g z) =
      (fun z => Real.log (‖y - z‖ / ‖z‖) * g z - ell y * g z) := by
    funext z
    exact sub_mul _ _ _
  rw [hf]
  refine ⟨hk.sub (hi.const_mul _), ?_⟩
  rw [integral_sub hk (hi.const_mul _), integral_const_mul]
  unfold bridgePotential
  field_simp [he, Real.pi_ne_zero]
  ring

theorem PaperLogInverseUniformTail (m : ℝ) (hm : 2 < m)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (A : ℝ) (g : E → ℝ), 0 ≤ A →
        AEStronglyMeasurable g volume →
        (∀ᵐ z : E ∂volume, |g z| ≤ A * (1 + ‖z‖) ^ (-m) * ell z) →
        ∀ y : E, R ≤ ‖y‖ →
          |bridgePotential g y / ell y +
            (1 / (2 * Real.pi)) * (∫ z : E, g z)| ≤ ε * A := by
  classical
  obtain ⟨C, hC, hpotential⟩ := PaperLogInversePotentialBound
  let a : ℝ := (m - 2) / 4
  let p : ℝ := (m + 2) / 2
  let K : ℝ := 1 + 1 / a
  let L : ℝ := coreLogMass p
  let c : ℝ := 1 / (2 * Real.pi)
  have ha : 0 < a := by dsimp [a]; linarith
  have hp : 2 < p := by dsimp [p]; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 ≤ L := core_log_mass_nonneg p
  have hc : 0 < c := by dsimp [c]; positivity
  let Q : ℝ := K * (3 * c * L + C * (1 + L) + c * L)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let T : ℝ := 1 + Q / ε
  have hT₁ : 1 ≤ T := by
    dsimp [T]
    linarith [div_nonneg hQ hε.le]
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one hT₁
  have hQT : Q / T ≤ ε := by
    apply (div_le_iff₀ hT).2
    have h : Q / ε * ε = Q := div_mul_cancel₀ _ hε.ne'
    dsimp [T]
    nlinarith only [h, hε]
  let S : ℝ := Real.exp (T / a)
  let R : ℝ := max (2 * S) (Real.exp T)
  have hR : 0 < R := (Real.exp_pos T).trans_le (le_max_right _ _)
  refine ⟨R, hR, ?_⟩
  intro A g hA hg hb y hy
  let B : ℝ := A * K
  have hB : 0 ≤ B := mul_nonneg hA hK.le
  have hstrong : ∀ᵐ z : E ∂volume,
      |g z| ≤ B * (1 + ‖z‖) ^ (-(p + a)) :=
    absorbed_envelope hm hA g hb
  have hfactor (z : E) :
      (1 + ‖z‖) ^ (-(p + a)) =
        (1 + ‖z‖) ^ (-p) * (1 + ‖z‖) ^ (-a) := by
    rw [← Real.rpow_add (by positivity : 0 < (1 : ℝ) + ‖z‖)]
    congr 1
    ring
  have hpow (z : E) : (1 + ‖z‖) ^ (-a) ≤ 1 := decay_le_one ha.le z
  have hdecay : ∀ᵐ z : E ∂volume, |g z| ≤ B * (1 + ‖z‖) ^ (-p) := by
    filter_upwards [hstrong] with z hz
    rw [hfactor, ← mul_assoc] at hz
    exact hz.trans (by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hpow z)
          (mul_nonneg hB (Real.rpow_nonneg (by positivity) _)))
  obtain ⟨hig, hwg, hbg, _, _⟩ := decay_prerequisites hp hB g hg hdecay
  have hyS : 2 * S ≤ ‖y‖ := (le_max_left _ _).trans hy
  have hyT : Real.exp T ≤ ‖y‖ := (le_max_right _ _).trans hy
  have hy₁ : 1 ≤ ‖y‖ := by
    have h := Real.exp_le_exp.mpr hT.le
    rw [Real.exp_zero] at h
    exact h.trans hyT
  have hTe : T ≤ ell y := by
    have h := Real.log_le_log (Real.exp_pos T)
      (show Real.exp T ≤ 1 + ‖y‖ by linarith)
    rw [Real.log_exp] at h
    unfold ell
    linarith
  have he : 0 < ell y := hT.trans_le hTe
  let U : Set E := {z | S < ‖z‖}
  have hU : MeasurableSet U :=
    measurableSet_lt measurable_const continuous_norm.measurable
  let f : E → ℝ := U.indicator g
  have hf : AEStronglyMeasurable f volume := hg.indicator hU
  have hfar : ∀ᵐ z : E ∂volume, |f z| ≤ (B / T) * (1 + ‖z‖) ^ (-p) := by
    filter_upwards [hstrong] with z hz
    by_cases hzU : z ∈ U
    · have hzS : S < ‖z‖ := hzU
      let x : ℝ := 1 + ‖z‖
      have hx : 0 < x := by dsimp [x]; positivity
      have hlog := Real.log_le_log (Real.exp_pos (T / a))
        (show Real.exp (T / a) ≤ x by
          change S ≤ 1 + ‖z‖
          linarith)
      rw [Real.log_exp] at hlog
      have hTlog : T ≤ Real.log x * a := (div_le_iff₀ ha).1 hlog
      have hpowT : T ≤ x ^ a := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)
        rw [Real.log_rpow hx] at h
        linarith
      have hsmall : x ^ (-a) ≤ 1 / T := by
        rw [Real.rpow_neg hx.le, one_div]
        exact inv_anti₀ hT hpowT
      change |U.indicator g z| ≤ (B / T) * x ^ (-p)
      rw [Set.indicator_of_mem hzU]
      rw [hfactor, ← mul_assoc] at hz
      calc
        _ ≤ (B * x ^ (-p)) * x ^ (-a) := hz
        _ ≤ (B * x ^ (-p)) * (1 / T) :=
          mul_le_mul_of_nonneg_left hsmall
            (mul_nonneg hB (Real.rpow_nonneg hx.le _))
        _ = _ := by ring
    · change |U.indicator g z| ≤ _
      rw [Set.indicator_of_notMem hzU, abs_zero]
      positivity
  have hBT : 0 ≤ B / T := div_nonneg hB hT.le
  obtain ⟨hif, hwf, hbf, hWf, hMf⟩ := decay_prerequisites hp hBT f hf hfar
  obtain ⟨higErr, hgValue⟩ := error_integrable_and_value g B hg hig hbg hwg y
  obtain ⟨hifErr, hfValue⟩ :=
    error_integrable_and_value f (B / T) hf hif hbf hwf y
  let u : E → ℝ := Uᶜ.indicator (fun z => tailError y z * g z)
  have hui : Integrable u := higErr.indicator hU.compl
  have hsplit :
      (∫ z : E, tailError y z * g z) =
        (∫ z : E, u z) + ∫ z : E, tailError y z * f z := by
    rw [← integral_add hui hifErr]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by
      by_cases hz : z ∈ U <;> simp [u, f, hz])
  let D : E → ℝ := fun z => (3 * B) * coreLogDensity p ‖z‖
  have hD : Integrable D := (core_log_plane_integrable hp).const_mul _
  have hzero : ∀ᵐ z : E ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simp
  have huD : ∀ᵐ z : E ∂volume, |u z| ≤ D z := by
    filter_upwards [hdecay, hzero] with z hz hz₀
    by_cases hzU : z ∈ U
    · have hzNot : z ∉ Uᶜ := by simpa using hzU
      change |Uᶜ.indicator (fun z => tailError y z * g z) z| ≤ D z
      rw [Set.indicator_of_notMem hzNot, abs_zero]
      exact mul_nonneg (by positivity) (core_log_density_nonneg p (norm_nonneg z))
    · have hzMem : z ∈ Uᶜ := hzU
      have hzS : ‖z‖ ≤ S := le_of_not_gt hzU
      have hzHalf : 2 * ‖z‖ ≤ ‖y‖ := by linarith
      change |Uᶜ.indicator (fun z => tailError y z * g z) z| ≤ D z
      rw [Set.indicator_of_mem hzMem, abs_mul]
      calc
        _ ≤ (3 * tailWeight z) * |g z| :=
          mul_le_mul_of_nonneg_right (compact_error_bound hy₁ hz₀ hzHalf) (abs_nonneg _)
        _ ≤ (3 * tailWeight z) * (B * (1 + ‖z‖) ^ (-p)) :=
          mul_le_mul_of_nonneg_left hz (by
            have := tailWeight_one_le z
            linarith)
        _ = D z := by dsimp [D, coreLogDensity, tailWeight]; ring
  have huMass : |∫ z : E, u z| ≤ 3 * B * L := by
    have h := abs_integral_le_majorant hui hD huD
    have hDint : (∫ z : E, D z) = 3 * B * L := by
      unfold D L coreLogMass
      rw [integral_const_mul]
    exact h.trans_eq hDint
  have huBound : |(-c) * (∫ z : E, u z) / ell y| ≤ 3 * c * B * L / T := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hc, abs_of_pos he]
    calc
      _ ≤ (3 * c * B * L) / ell y := by
        apply div_le_div_of_nonneg_right _ he.le
        calc
          c * |∫ z : E, u z| ≤ c * (3 * B * L) :=
            mul_le_mul_of_nonneg_left huMass hc.le
          _ = _ := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hT hTe
  have hpot := hpotential (B / T) f hBT hf hbf hwf y
  have hpotDiv : |bridgePotential f y / ell y| ≤ C * (B / T + B / T * L) := by
    rw [abs_div, abs_of_pos he]
    apply (div_le_iff₀ he).2
    exact hpot.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hWf) hC.le) he.le)
  have hfBound : |(-c) * (∫ z : E, tailError y z * f z) / ell y| ≤
      C * (B / T + B / T * L) + c * (B / T * L) := by
    change bridgePotential f y / ell y + c * (∫ z : E, f z) =
      (-c) * (∫ z : E, tailError y z * f z) / ell y at hfValue
    rw [← hfValue]
    refine (abs_add_le _ _).trans (add_le_add hpotDiv ?_)
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left hMf hc.le
  change bridgePotential g y / ell y + c * (∫ z : E, g z) =
    (-c) * (∫ z : E, tailError y z * g z) / ell y at hgValue
  change |bridgePotential g y / ell y + c * (∫ z : E, g z)| ≤ ε * A
  rw [hgValue, hsplit, mul_add, add_div]
  calc
    _ ≤ |(-c) * (∫ z : E, u z) / ell y| +
        |(-c) * (∫ z : E, tailError y z * f z) / ell y| := abs_add_le _ _
    _ ≤ 3 * c * B * L / T + (C * (B / T + B / T * L) + c * (B / T * L)) :=
      add_le_add huBound hfBound
    _ = (Q / T) * A := by dsimp [Q, B]; ring
    _ ≤ ε * A := mul_le_mul_of_nonneg_right hQT hA

end PlanarArxiv.LogInverse
