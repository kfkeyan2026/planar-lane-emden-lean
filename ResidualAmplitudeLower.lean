import ProjectionAmplitudes

set_option autoImplicit false

noncomputable section

namespace RadialPower.Residual

open RadialPower.ProjectionCell

theorem amplitudeU_lower
    (p q E L : ℝ)
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q)
    (hE : 0 ≤ E) (hL : -E ≤ L) :
    Real.exp (-(2 * E + 2 * (p / q) + 1)) ≤ amplitudeU p q L := by
  have hp : 0 < p := by linarith
  have hq : 0 < q := by linarith
  have hpq : 4 ≤ p * q := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp2) (sub_nonneg.mpr hq2)]
  let d : ℝ := p * q - 1
  have hdpos : 0 < d := by
    dsimp [d]
    linarith
  have hdhalf : p * q / 2 ≤ d := by
    dsimp [d]
    linarith
  have hpd : p + 1 ≤ d := by
    dsimp [d]
    nlinarith [mul_nonneg (le_of_lt hp) (sub_nonneg.mpr hq2)]
  have hqd : q ≤ d := by
    dsimp [d]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp2) (le_of_lt hq)]
  have hlogp : Real.log p ≤ p := by
    have h := Real.log_le_sub_one_of_pos hp
    linarith
  have hlogq : Real.log q ≤ q := by
    have h := Real.log_le_sub_one_of_pos hq
    linarith
  have hplog : p * Real.log p ≤ p * p :=
    mul_le_mul_of_nonneg_left hlogp (le_of_lt hp)
  have hterm : -(2 * E * d) ≤ 2 * (p + 1) * L := by
    have h₁ := mul_nonneg (show 0 ≤ p + 1 by linarith)
      (show 0 ≤ L + E by linarith)
    have h₂ := mul_nonneg hE (sub_nonneg.mpr hpd)
    nlinarith
  have hratio : 0 ≤ 2 * (p / q) := by
    positivity
  have hid : (2 * (p / q)) * (p * q / 2) = p * p := by
    field_simp
  have hsq : p * p ≤ (2 * (p / q)) * d := by
    have h := mul_le_mul_of_nonneg_left hdhalf hratio
    rw [hid] at h
    exact h
  apply Real.exp_le_exp.mpr
  change -(2 * E + 2 * (p / q) + 1) ≤
    (2 * (p + 1) * L - p * Real.log p - Real.log q) / d
  apply (le_div_iff₀ hdpos).2
  nlinarith

theorem amplitudeV_lower
    (p q E L : ℝ)
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q)
    (hE : 0 ≤ E) (hL : -E ≤ L) :
    Real.exp (-(2 * E + 2 * (q / p) + 1)) ≤ amplitudeV p q L := by
  simpa only [amplitudeU, amplitudeV, mul_comm] using
    amplitudeU_lower q p E L hq2 hp2 hE hL

theorem uniform_compact_amplitude_lower
    (k0 k1 E : ℝ)
    (hk0 : 0 < k0) (hk01 : k0 ≤ k1) (hE : 0 ≤ E) :
    let c : ℝ := Real.exp (-(2 * E + 2 / k0 + 2 * k1 + 1))
    0 < c ∧
      ∀ p kappa lambda ell : ℝ,
        2 ≤ p →
        2 ≤ kappa * p →
        kappa ∈ Set.Icc k0 k1 →
        0 ≤ lambda →
        |ell| ≤ E →
        c ≤ amplitudeU p (kappa * p) (p * lambda + ell) ∧
        c ≤ amplitudeV p (kappa * p) (p * lambda + ell) := by
  dsimp only
  constructor
  · exact Real.exp_pos _
  · intro p kappa lambda ell hp2 hq2 hkappa hlambda hell
    have hp : 0 < p := by linarith
    have hk : 0 < kappa := lt_of_lt_of_le hk0 hkappa.1
    have hk1 : 0 ≤ k1 := by linarith
    have hinv : 0 ≤ 1 / k0 := by positivity
    have hL : -E ≤ p * lambda + ell := by
      have he : -E ≤ ell := (abs_le.mp hell).1
      have hm : 0 ≤ p * lambda :=
        mul_nonneg (le_of_lt hp) hlambda
      linarith
    have hu_ratio : p / (kappa * p) = 1 / kappa := by
      field_simp
    have hv_ratio : (kappa * p) / p = kappa := by
      field_simp
    have hinv_le : 1 / kappa ≤ 1 / k0 := by
      apply (div_le_div_iff₀ hk hk0).2
      simpa only [one_mul] using hkappa.1
    have hu_bound : p / (kappa * p) ≤ 1 / k0 := by
      rw [hu_ratio]
      exact hinv_le
    have hv_bound : (kappa * p) / p ≤ k1 := by
      rw [hv_ratio]
      exact hkappa.2
    have htwo : 2 / k0 = 2 * (1 / k0) := by ring
    constructor
    · apply le_trans _ (amplitudeU_lower p (kappa * p) E
        (p * lambda + ell) hp2 hq2 hE hL)
      apply Real.exp_le_exp.mpr
      rw [htwo]
      linarith
    · apply le_trans _ (amplitudeV_lower p (kappa * p) E
        (p * lambda + ell) hp2 hq2 hE hL)
      apply Real.exp_le_exp.mpr
      rw [htwo]
      linarith

end RadialPower.Residual
