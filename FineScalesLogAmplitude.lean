import LinearActualAmplitudeLimits
import ProjectionAmplitudeUniform

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

namespace RadialPower.FineScales

open Set ProjectionCell ProjectedLinear

theorem actual_amplitude_log_first_order {k₀ k₁ H : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hH : 0 ≤ H) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → |ell| ≤ H →
      2 ≤ p ∧ 2 ≤ κ * p ∧
      |Real.log (amplitudeU p (κ * p) (p * concentrationRate κ + ell))
          - 1 / (1 + κ)
          - (-Real.log p + 2 * concentrationRate κ + 2 * ell) / (κ * p)| +
      |Real.log (amplitudeV p (κ * p) (p * concentrationRate κ + ell))
          - κ / (1 + κ)
          - (-Real.log p - Real.log κ
              + 2 * concentrationRate κ / κ + 2 * ell) / p| ≤
        C * (1 + Real.log p) / p ^ 2 := by
  let K : ℝ := |Real.log k₀| + |Real.log k₁|
  let S : ℝ := 2 * H + K + 2
  let B : ℝ := 3 * S + S / k₀
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hS : 0 < S := by
    dsimp [S]
    linarith
  have hS1 : 1 ≤ S := by
    dsimp [S]
    linarith
  have hB : 0 < B := by
    dsimp [B]
    positivity
  refine ⟨max 2 (2 / k₀), 2 * B / k₀, ?_, by positivity, ?_⟩
  · exact (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  intro p κ ell hp hκ hell
  have hp2 : 2 ≤ p := (le_max_left _ _).trans hp
  have hpdiv : 2 / k₀ ≤ p := (le_max_right _ _).trans hp
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hκ0 : 0 < κ := hk₀.trans_le hκ.1
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  have hκden : 0 < 1 + κ := by positivity
  have hk₀p : 2 ≤ k₀ * p := by
    have h := (div_le_iff₀ hk₀).mp hpdiv
    nlinarith
  have hκp2 : 2 ≤ κ * p := by
    have h := mul_le_mul_of_nonneg_right hκ.1 hp0.le
    linarith
  have hκp0 : 0 < κ * p := by positivity
  have hκpk₀ : k₀ ≤ κ * p := by
    have h := mul_le_mul_of_nonneg_left hp1 hκ0.le
    nlinarith [hκ.1]
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hlogκ : |Real.log κ| ≤ K := by
    have hlo := Real.log_le_log hk₀ hκ.1
    have hhi := Real.log_le_log hκ0 hκ.2
    apply abs_le.mpr
    constructor
    · dsimp [K]
      have h₀ := neg_abs_le (Real.log k₀)
      have h₁ := abs_nonneg (Real.log k₁)
      linarith
    · dsimp [K]
      have h₀ := abs_nonneg (Real.log k₀)
      have h₁ := le_abs_self (Real.log k₁)
      linarith
  have hmulLog : Real.log (κ * p) = Real.log κ + Real.log p :=
    Real.log_mul hκ0.ne' hp0.ne'
  have hfracU0 : 0 ≤ 1 / (1 + κ) := by positivity
  have hfracU1 : 1 / (1 + κ) ≤ 1 := by
    apply (div_le_iff₀ hκden).mpr
    linarith
  have hfracV0 : 0 ≤ κ / (1 + κ) := by positivity
  have hfracV1 : κ / (1 + κ) ≤ 1 := by
    apply (div_le_iff₀ hκden).mpr
    linarith
  let W : ℝ := 1 + Real.log p
  have hW : 0 < W := by
    dsimp [W]
    linarith
  have hsmall : 2 * H + Real.log p + K + 1 ≤ S * W := by
    have hprod : 0 ≤ (S - 1) * Real.log p :=
      mul_nonneg (sub_nonneg.mpr hS1) hlog
    dsimp [S, W] at *
    nlinarith
  let a : ℝ := (-Real.log p + κ / (1 + κ) + 2 * ell) / (κ * p)
  let b : ℝ :=
    (-Real.log p - Real.log κ + 1 / (1 + κ) + 2 * ell) / p
  have hellBounds := abs_le.mp hell
  have hlogκBounds := abs_le.mp hlogκ
  have haNum :
      |-Real.log p + κ / (1 + κ) + 2 * ell| ≤ S * W := by
    apply abs_le.mpr
    constructor <;> linarith
  have hbNum :
      |-Real.log p - Real.log κ + 1 / (1 + κ) + 2 * ell| ≤ S * W := by
    apply abs_le.mpr
    constructor <;> linarith
  have ha : |a| ≤ S * W / k₀ := by
    dsimp [a]
    rw [abs_div, abs_of_pos hκp0]
    calc
      _ ≤ S * W / (κ * p) :=
        div_le_div_of_nonneg_right haNum hκp0.le
      _ ≤ S * W / k₀ :=
        div_le_div_of_nonneg_left (by positivity) hk₀ hκpk₀
  have hb : |b| ≤ S * W := by
    dsimp [b]
    rw [abs_div, abs_of_pos hp0]
    apply (div_le_iff₀ hp0).mpr
    have hprod := mul_le_mul_of_nonneg_left hp1
      (show 0 ≤ S * W by positivity)
    nlinarith
  have hDlow : (k₀ / 2) * p ^ 2 ≤ p * (κ * p) - 1 := by
    have ha₀ := mul_le_mul_of_nonneg_right hκ.1 (sq_nonneg p)
    have hb₀ := mul_le_mul_of_nonneg_right hk₀p hp0.le
    nlinarith
  have hbase : 0 < (k₀ / 2) * p ^ 2 := by positivity
  have hD : 0 < p * (κ * p) - 1 := hbase.trans_le hDlow
  have hDnorm : -1 + p ^ 2 * κ ≠ 0 := by
    have hpos : 0 < -1 + p ^ 2 * κ := by
      nlinarith [hD]
    exact hpos.ne'
  have hcoeffU :
      (-Real.log p + 2 * concentrationRate κ + 2 * ell) / (κ * p) = a := by
    dsimp [a, concentrationRate]
    field_simp [hκden.ne', hκ0.ne', hp0.ne']
  have hcoeffV :
      (-Real.log p - Real.log κ
        + 2 * concentrationRate κ / κ + 2 * ell) / p = b := by
    dsimp [b, concentrationRate]
    field_simp [hκden.ne', hκ0.ne', hp0.ne']
  have hidU :
      Real.log (amplitudeU p (κ * p) (p * concentrationRate κ + ell))
          - 1 / (1 + κ) - a =
        (2 * ell - Real.log p - Real.log κ + 1 / (1 + κ) + a) /
          (p * (κ * p) - 1) := by
    simp only [amplitudeU, Real.log_exp]
    rw [hmulLog]
    dsimp [a, concentrationRate]
    field_simp [hD.ne', hDnorm, hκden.ne', hκ0.ne', hp0.ne']
    ring_nf
    field_simp [hDnorm]
    ring
  have hidV :
      Real.log (amplitudeV p (κ * p) (p * concentrationRate κ + ell))
          - κ / (1 + κ) - b =
        (2 * ell - Real.log p + κ / (1 + κ) + b) /
          (p * (κ * p) - 1) := by
    simp only [amplitudeV, Real.log_exp]
    rw [hmulLog]
    dsimp [b, concentrationRate]
    field_simp [hD.ne', hDnorm, hκden.ne', hκ0.ne', hp0.ne']
    ring_nf
    field_simp [hDnorm]
    ring
  have hnU :
      |2 * ell - Real.log p - Real.log κ + 1 / (1 + κ) + a| ≤
        S * W + |a| := by
    have haLower := neg_abs_le a
    have haUpper := le_abs_self a
    apply abs_le.mpr
    constructor <;> linarith
  have hnV :
      |2 * ell - Real.log p + κ / (1 + κ) + b| ≤
        S * W + |b| := by
    have hbLower := neg_abs_le b
    have hbUpper := le_abs_self b
    apply abs_le.mpr
    constructor <;> linarith
  have hn :
      |2 * ell - Real.log p - Real.log κ + 1 / (1 + κ) + a| +
      |2 * ell - Real.log p + κ / (1 + κ) + b| ≤ B * W := by
    calc
      _ ≤ (S * W + |a|) + (S * W + |b|) := add_le_add hnU hnV
      _ ≤ (S * W + S * W / k₀) + (S * W + S * W) := by
        linarith
      _ = B * W := by
        dsimp [B]
        ring
  have hquot :
      B * W / (p * (κ * p) - 1) ≤
        (2 * B / k₀) * (1 + Real.log p) / p ^ 2 := by
    calc
      _ ≤ B * W / ((k₀ / 2) * p ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hbase hDlow
      _ = (2 * B / k₀) * (1 + Real.log p) / p ^ 2 := by
        dsimp [W]
        field_simp [hk₀.ne', hp0.ne']
  refine ⟨hp2, hκp2, ?_⟩
  rw [hcoeffU, hcoeffV, hidU, hidV, abs_div, abs_div, abs_of_pos hD]
  calc
    _ =
        (|2 * ell - Real.log p - Real.log κ + 1 / (1 + κ) + a| +
          |2 * ell - Real.log p + κ / (1 + κ) + b|) /
            (p * (κ * p) - 1) := by ring
    _ ≤ B * W / (p * (κ * p) - 1) :=
      div_le_div_of_nonneg_right hn hD.le
    _ ≤ (2 * B / k₀) * (1 + Real.log p) / p ^ 2 := hquot

end RadialPower.FineScales
