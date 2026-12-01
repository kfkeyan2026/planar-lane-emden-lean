import Mathlib

set_option autoImplicit false

noncomputable section

namespace RadialPower.Residual

lemma one_le_real_power
    {x p : ℝ} (hx : 1 ≤ x) (hp : 0 ≤ p) :
    1 ≤ x ^ p := by
  simpa using
    (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hx hp)

theorem residual_weighted_radius
    {delta r C a eta : ℝ}
    (hdelta : 0 < delta)
    (hdelta_one : delta ≤ 1)
    (hr : 0 ≤ r)
    (hC : 0 ≤ C)
    (hr_bound : r ≤ C / delta)
    (heta : 0 < eta)
    (heta_one : eta < 1)
    (heta_a : eta ≤ a) :
    delta * r / (1 + r) ^ a ≤ (C + 1) * delta ^ eta := by
  let t : ℝ := 1 + r
  let q : ℝ := 1 - eta
  have ht_one : 1 ≤ t := by
    dsimp [t]
    linarith
  have ht : 0 < t := by
    linarith
  have hq : 0 ≤ q := by
    dsimp [q]
    linarith
  have hq_one : q ≤ 1 := by
    dsimp [q]
    linarith
  have hC_one : 1 ≤ C + 1 := by
    linarith
  have hden : t ^ eta ≤ t ^ a :=
    Real.rpow_le_rpow_of_exponent_le ht_one heta_a
  have heta_pos : 0 < t ^ eta :=
    Real.rpow_pos_of_pos ht eta
  have hreduce :
      delta * r / t ^ a ≤ delta * r / t ^ eta :=
    div_le_div_of_nonneg_left
      (mul_nonneg hdelta.le hr) heta_pos hden
  have ht_split : t ^ q * t ^ eta = t := by
    rw [← Real.rpow_add ht]
    have hexp : q + eta = 1 := by
      dsimp [q]
      ring
    rw [hexp, Real.rpow_one]
  have hlinear : delta * r ≤ delta * t := by
    apply mul_le_mul_of_nonneg_left _ hdelta.le
    dsimp [t]
    linarith
  have hweighted :
      delta * r / t ^ eta ≤ delta * t ^ q := by
    apply (div_le_iff₀ heta_pos).2
    calc
      delta * r ≤ delta * t := hlinear
      _ = (delta * t ^ q) * t ^ eta := by
        rw [mul_assoc, ht_split]
  have hr_scaled : r * delta ≤ C :=
    (le_div_iff₀ hdelta).mp hr_bound
  have hdt : delta * t ≤ C + 1 := by
    dsimp [t]
    nlinarith
  have hpower : (delta * t) ^ q ≤ (C + 1) ^ q :=
    Real.rpow_le_rpow (mul_nonneg hdelta.le ht.le) hdt hq
  have hconstant : (C + 1) ^ q ≤ C + 1 := by
    simpa using
      (Real.rpow_le_rpow_of_exponent_le hC_one hq_one)
  have hdelta_split : delta ^ eta * delta ^ q = delta := by
    rw [← Real.rpow_add hdelta]
    have hexp : eta + q = 1 := by
      dsimp [q]
      ring
    rw [hexp, Real.rpow_one]
  have hscale :
      delta ^ eta * (delta * t) ^ q = delta * t ^ q := by
    rw [Real.mul_rpow hdelta.le ht.le]
    calc
      delta ^ eta * (delta ^ q * t ^ q) =
          (delta ^ eta * delta ^ q) * t ^ q := by ring
      _ = delta * t ^ q := by rw [hdelta_split]
  have hfinal : delta * t ^ q ≤ (C + 1) * delta ^ eta := by
    calc
      delta * t ^ q = delta ^ eta * (delta * t) ^ q := hscale.symm
      _ ≤ delta ^ eta * (C + 1) ^ q :=
        mul_le_mul_of_nonneg_left hpower
          (Real.rpow_pos_of_pos hdelta eta).le
      _ ≤ delta ^ eta * (C + 1) :=
        mul_le_mul_of_nonneg_left hconstant
          (Real.rpow_pos_of_pos hdelta eta).le
      _ = (C + 1) * delta ^ eta := by ring
  exact hreduce.trans (hweighted.trans hfinal)

theorem residual_weighted_radius_sum
    {delta r C a eta s D epsilon : ℝ}
    (hdelta : 0 < delta)
    (hdelta_one : delta ≤ 1)
    (hr : 0 ≤ r)
    (hC : 0 ≤ C)
    (hr_bound : r ≤ C / delta)
    (heta : 0 < eta)
    (heta_one : eta < 1)
    (heta_a : eta ≤ a)
    (heta_s : eta ≤ s)
    (hD : 0 ≤ D)
    (hepsilon : 0 < epsilon)
    (hepsilon_one : epsilon ≤ 1)
    (hdelta_epsilon : delta ≤ D * epsilon) :
    delta * r / (1 + r) ^ a + epsilon ^ s / (1 + r) ^ a ≤
      ((C + 1) * D ^ eta + 1) * epsilon ^ eta := by
  have hfirst :=
    residual_weighted_radius hdelta hdelta_one hr hC hr_bound
      heta heta_one heta_a
  have hscale : delta ^ eta ≤ D ^ eta * epsilon ^ eta := by
    calc
      delta ^ eta ≤ (D * epsilon) ^ eta :=
        Real.rpow_le_rpow hdelta.le hdelta_epsilon heta.le
      _ = D ^ eta * epsilon ^ eta :=
        Real.mul_rpow hD hepsilon.le
  have hepsilon_eta : 0 ≤ epsilon ^ eta :=
    (Real.rpow_pos_of_pos hepsilon eta).le
  have hsmall : epsilon ^ (s - eta) ≤ 1 := by
    simpa using
      (Real.rpow_le_rpow hepsilon.le hepsilon_one
        (sub_nonneg.mpr heta_s))
  have hexpand : epsilon ^ s = epsilon ^ eta * epsilon ^ (s - eta) := by
    rw [← Real.rpow_add hepsilon]
    congr 1
    ring
  have hs_power : epsilon ^ s ≤ epsilon ^ eta := by
    calc
      epsilon ^ s = epsilon ^ eta * epsilon ^ (s - eta) := hexpand
      _ ≤ epsilon ^ eta * 1 :=
        mul_le_mul_of_nonneg_left hsmall hepsilon_eta
      _ = epsilon ^ eta := mul_one _
  have hbase : 1 ≤ (1 + r : ℝ) := by
    linarith
  have ha : 0 ≤ a := by
    linarith
  have hden_one : 1 ≤ (1 + r) ^ a :=
    one_le_real_power hbase ha
  have hden_pos : 0 < (1 + r) ^ a := by
    linarith
  have hsecond : epsilon ^ s / (1 + r) ^ a ≤ epsilon ^ eta := by
    apply (div_le_iff₀ hden_pos).2
    calc
      epsilon ^ s ≤ epsilon ^ eta := hs_power
      _ = epsilon ^ eta * 1 := (mul_one _).symm
      _ ≤ epsilon ^ eta * (1 + r) ^ a :=
        mul_le_mul_of_nonneg_left hden_one hepsilon_eta
  have hfirst_scaled :
      delta * r / (1 + r) ^ a ≤
        (C + 1) * (D ^ eta * epsilon ^ eta) := by
    exact hfirst.trans
      (mul_le_mul_of_nonneg_left hscale (by linarith : 0 ≤ C + 1))
  calc
    delta * r / (1 + r) ^ a + epsilon ^ s / (1 + r) ^ a ≤
        (C + 1) * (D ^ eta * epsilon ^ eta) + epsilon ^ eta :=
      add_le_add hfirst_scaled hsecond
    _ = ((C + 1) * D ^ eta + 1) * epsilon ^ eta := by ring

end RadialPower.Residual
