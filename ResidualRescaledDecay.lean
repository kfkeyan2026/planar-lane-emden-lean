import Mathlib

set_option autoImplicit false

noncomputable section

namespace RadialPower.Residual

theorem rescaled_tail
    (delta rho d m : ℝ)
    (hdelta : 0 < delta) (hrho : 0 < rho)
    (hrhod : rho ≤ d) (hm : 2 ≤ m) :
    (1 / delta ^ 2) * (1 + d / delta) ^ (-m) ≤
      rho ^ (-m) * delta ^ (m - 2) := by
  have hd : 0 < d := lt_of_lt_of_le hrho hrhod
  have hratio : 0 < d / delta := div_pos hd hdelta
  have hbase : d / delta ≤ 1 + d / delta := by linarith
  have hneg : -m ≤ 0 := by linarith
  have hdecay :
      (1 + d / delta) ^ (-m) ≤ (d / delta) ^ (-m) :=
    Real.rpow_le_rpow_of_nonpos hratio hbase hneg
  have hdrho : d ^ (-m) ≤ rho ^ (-m) :=
    Real.rpow_le_rpow_of_nonpos hrho hrhod hneg
  have hpower :
      delta ^ (m - 2) * (delta ^ (-m) * delta ^ 2) = 1 := by
    calc
      delta ^ (m - 2) * (delta ^ (-m) * delta ^ 2) =
          (delta ^ (m - 2) * delta ^ (-m)) * delta ^ (2 : ℝ) := by
            rw [Real.rpow_two]
            ring
      _ = delta ^ ((m - 2) + (-m)) * delta ^ (2 : ℝ) := by
            rw [Real.rpow_add hdelta]
      _ = delta ^ (((m - 2) + (-m)) + 2) :=
            (Real.rpow_add hdelta _ _).symm
      _ = 1 := by
            have hexp : ((m - 2) + (-m)) + 2 = 0 := by ring
            rw [hexp, Real.rpow_zero]
  have hden : 0 < delta ^ 2 * delta ^ (-m) :=
    mul_pos (sq_pos_of_pos hdelta) (Real.rpow_pos_of_pos hdelta _)
  have hinv :
      1 / (delta ^ 2 * delta ^ (-m)) = delta ^ (m - 2) := by
    apply (div_eq_iff (ne_of_gt hden)).2
    calc
      1 = delta ^ (m - 2) * (delta ^ (-m) * delta ^ 2) :=
        hpower.symm
      _ = delta ^ (m - 2) * (delta ^ 2 * delta ^ (-m)) := by ring
  calc
    (1 / delta ^ 2) * (1 + d / delta) ^ (-m) ≤
        (1 / delta ^ 2) * (d / delta) ^ (-m) :=
      mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = (1 / delta ^ 2) * (d ^ (-m) / delta ^ (-m)) := by
      rw [Real.div_rpow (le_of_lt hd) (le_of_lt hdelta) (-m)]
    _ = d ^ (-m) * (1 / (delta ^ 2 * delta ^ (-m))) := by ring
    _ = d ^ (-m) * delta ^ (m - 2) := by rw [hinv]
    _ ≤ rho ^ (-m) * delta ^ (m - 2) :=
      mul_le_mul_of_nonneg_right hdrho
        (le_of_lt (Real.rpow_pos_of_pos hdelta _))

theorem physical_source_pair_tail
    (p H S delta rho d m a b f g : ℝ)
    (hp : 0 < p) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hdelta : 0 < delta) (hrho : 0 < rho)
    (hrhod : rho ≤ d) (hm : 2 ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haH : a ≤ H / p) (hbH : b ≤ H / p)
    (hsource : |f| + |g| ≤ S * (1 + d / delta) ^ (-m)) :
    |(a / delta ^ 2) * f| + |(b / delta ^ 2) * g| ≤
      (H * S * rho ^ (-m)) * delta ^ (m - 2) / p := by
  have hdelta2 : 0 < delta ^ 2 := sq_pos_of_pos hdelta
  have ha_div : 0 ≤ a / delta ^ 2 := div_nonneg ha (le_of_lt hdelta2)
  have hb_div : 0 ≤ b / delta ^ 2 := div_nonneg hb (le_of_lt hdelta2)
  have hH_div : 0 ≤ (H / p) / delta ^ 2 := by positivity
  have ha_bound : a / delta ^ 2 ≤ (H / p) / delta ^ 2 :=
    div_le_div_of_nonneg_right haH (le_of_lt hdelta2)
  have hb_bound : b / delta ^ 2 ≤ (H / p) / delta ^ 2 :=
    div_le_div_of_nonneg_right hbH (le_of_lt hdelta2)
  have htail := rescaled_tail delta rho d m hdelta hrho hrhod hm
  calc
    |(a / delta ^ 2) * f| + |(b / delta ^ 2) * g| =
        (a / delta ^ 2) * |f| + (b / delta ^ 2) * |g| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha_div, abs_of_nonneg hb_div]
    _ ≤ ((H / p) / delta ^ 2) * |f| +
        ((H / p) / delta ^ 2) * |g| :=
      add_le_add
        (mul_le_mul_of_nonneg_right ha_bound (abs_nonneg f))
        (mul_le_mul_of_nonneg_right hb_bound (abs_nonneg g))
    _ = ((H / p) / delta ^ 2) * (|f| + |g|) := by ring
    _ ≤ ((H / p) / delta ^ 2) *
        (S * (1 + d / delta) ^ (-m)) :=
      mul_le_mul_of_nonneg_left hsource hH_div
    _ = (H * S / p) *
        ((1 / delta ^ 2) * (1 + d / delta) ^ (-m)) := by ring
    _ ≤ (H * S / p) * (rho ^ (-m) * delta ^ (m - 2)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (H * S * rho ^ (-m)) * delta ^ (m - 2) / p := by ring

end RadialPower.Residual
