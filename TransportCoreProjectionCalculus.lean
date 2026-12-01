import TransportAmplitudeNormalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

namespace RadialPower.Residual

open ProjectionCell

theorem physical_core_projection_hasDerivAt
    {L CU CV EU EV RU RV : ℝ → ℝ}
    {t dL dCU dCV dEU dEV dRU dRV p q : ℝ}
    (hL : HasDerivAt L dL t)
    (hCU : HasDerivAt CU dCU t) (hCV : HasDerivAt CV dCV t)
    (hEU : HasDerivAt EU dEU t) (hEV : HasDerivAt EV dEV t)
    (hRU : HasDerivAt RU dRU t) (hRV : HasDerivAt RV dRV t) :
    HasDerivAt
      (fun s => CU s + (amplitudeU p q (L s) / q) * EU s + RU s)
      (dCU + (amplitudeU p q (L t) / q) *
        ((2 * (p + 1) / (p * q - 1) * dL) * EU t + dEU) + dRU) t ∧
    HasDerivAt
      (fun s => CV s + (amplitudeV p q (L s) / p) * EV s + RV s)
      (dCV + (amplitudeV p q (L t) / p) *
        ((2 * (q + 1) / (p * q - 1) * dL) * EV t + dEV) + dRV) t := by
  obtain ⟨hU, hV⟩ := amplitude_curve_hasDerivAt hL p q
  constructor
  · have h := (hCU.add ((hU.div_const q).mul hEU)).add hRU
    change HasDerivAt
      (fun s => CU s + (amplitudeU p q (L s) / q) * EU s + RU s)
      _ t at h
    exact h.congr_deriv (by ring)
  · have h := (hCV.add ((hV.div_const p).mul hEV)).add hRV
    change HasDerivAt
      (fun s => CV s + (amplitudeV p q (L s) / p) * EV s + RV s)
      _ t at h
    exact h.congr_deriv (by ring)

theorem core_projection_pair_derivative_bound
    {p a b H V E K Cr cA cB EU EV dEU dEV dCU dCV dRU dRV : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hH : 0 ≤ H) (hV : 0 ≤ V)
    (_hE : 0 ≤ E) (_hK : 0 ≤ K) (_hCr : 0 ≤ Cr)
    (haH : a ≤ H / p) (hbH : b ≤ H / p)
    (hcA : |cA| ≤ V) (hcB : |cB| ≤ V)
    (hE0 : |EU| + |EV| ≤ E)
    (hE1 : |dEU| + |dEV| ≤ E)
    (hcell : |dCU| + |dCV| ≤ K / p)
    (hrem : |dRU| + |dRV| ≤ Cr / p) :
    |dCU + a * (cA * EU + dEU) + dRU| +
      |dCV + b * (cB * EV + dEV) + dRV| ≤
      (K + H * (V + 1) * E + Cr) / p := by
  have hHp : 0 ≤ H / p := div_nonneg hH hp.le
  have hU : |cA * EU + dEU| ≤ V * |EU| + |dEU| := by
    calc
      |cA * EU + dEU| ≤ |cA * EU| + |dEU| :=
        abs_add_le _ _
      _ = |cA| * |EU| + |dEU| := by rw [abs_mul]
      _ ≤ V * |EU| + |dEU| :=
        add_le_add
          (mul_le_mul_of_nonneg_right hcA (abs_nonneg EU)) le_rfl
  have hV' : |cB * EV + dEV| ≤ V * |EV| + |dEV| := by
    calc
      |cB * EV + dEV| ≤ |cB * EV| + |dEV| :=
        abs_add_le _ _
      _ = |cB| * |EV| + |dEV| := by rw [abs_mul]
      _ ≤ V * |EV| + |dEV| :=
        add_le_add
          (mul_le_mul_of_nonneg_right hcB (abs_nonneg EV)) le_rfl
  have hUa :
      |a * (cA * EU + dEU)| ≤
        (H / p) * (V * |EU| + |dEU|) := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul haH hU (abs_nonneg _) hHp
  have hVb :
      |b * (cB * EV + dEV)| ≤
        (H / p) * (V * |EV| + |dEV|) := by
    rw [abs_mul, abs_of_nonneg hb]
    exact mul_le_mul hbH hV' (abs_nonneg _) hHp
  have hpaired :
      (V * |EU| + |dEU|) + (V * |EV| + |dEV|) ≤
        (V + 1) * E := by
    have hVE := mul_le_mul_of_nonneg_left hE0 hV
    nlinarith
  have hweighted :
      |a * (cA * EU + dEU)| + |b * (cB * EV + dEV)| ≤
        (H / p) * ((V + 1) * E) := by
    calc
      |a * (cA * EU + dEU)| + |b * (cB * EV + dEV)| ≤
          (H / p) * (V * |EU| + |dEU|) +
            (H / p) * (V * |EV| + |dEV|) :=
        add_le_add hUa hVb
      _ = (H / p) *
          ((V * |EU| + |dEU|) + (V * |EV| + |dEV|)) := by ring
      _ ≤ (H / p) * ((V + 1) * E) :=
        mul_le_mul_of_nonneg_left hpaired hHp
  have htriangleU :
      |dCU + a * (cA * EU + dEU) + dRU| ≤
        |dCU| + |a * (cA * EU + dEU)| + |dRU| := by
    exact (abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)
  have htriangleV :
      |dCV + b * (cB * EV + dEV) + dRV| ≤
        |dCV| + |b * (cB * EV + dEV)| + |dRV| := by
    exact (abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)
  calc
    |dCU + a * (cA * EU + dEU) + dRU| +
        |dCV + b * (cB * EV + dEV) + dRV| ≤
        (|dCU| + |dCV|) +
          (|a * (cA * EU + dEU)| + |b * (cB * EV + dEV)|) +
          (|dRU| + |dRV|) := by
      linarith [htriangleU, htriangleV]
    _ ≤ K / p + (H / p) * ((V + 1) * E) + Cr / p :=
      add_le_add (add_le_add hcell hweighted) hrem
    _ = (K + H * (V + 1) * E + Cr) / p := by ring

end RadialPower.Residual
