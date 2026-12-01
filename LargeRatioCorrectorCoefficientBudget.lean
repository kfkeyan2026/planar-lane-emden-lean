import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 12000000

noncomputable section

namespace RadialShooting.LargeRatioCorrector

theorem tail_moment_coefficient_budget {D C : ℝ}
    (hD : 0 ≤ D) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ k d e c EV : ℝ, 1 ≤ k → |d| ≤ D →
      |2 * (1 + k) - k * e / 2| ≤ C →
      |c - k ^ 2 * e / 4| ≤ C →
      |EV - (d * k * e / 2 - (2 + 2 / k) * k ^ 2 * e / 4)| ≤ C →
      |e - 4| ≤ B / k ∧ |c - k ^ 2| ≤ B * k ∧
        |EV + 2 * k ^ 2| ≤ B * k := by
  let T : ℝ := D * (C + 4)
  have hT : 0 ≤ T := mul_nonneg hD (by linarith)
  let B : ℝ := 10 + 10 * C + 10 * T
  have hB : 0 < B := by
    dsimp [B]
    positivity
  refine ⟨B, hB, ?_⟩
  intro k d e c EV hk hd hzero hone htwo
  have hkpos : 0 < k := by linarith
  have hkne : k ≠ 0 := ne_of_gt hkpos
  have hkC : 0 ≤ C * (k - 1) :=
    mul_nonneg hC (by linarith)

  let a : ℝ := k * e / 2
  let e0 : ℝ := a - 2 * (1 + k)
  let e1 : ℝ := c - k ^ 2 * e / 4
  let e2 : ℝ := EV - d * a + (2 + 2 / k) * k ^ 2 * e / 4

  have he0 : |e0| ≤ C := by
    dsimp [e0, a]
    rw [abs_sub_comm]
    exact hzero
  have he1 : |e1| ≤ C := hone
  have he2 : |e2| ≤ C := by
    have hid :
        e2 = EV -
          (d * k * e / 2 - (2 + 2 / k) * k ^ 2 * e / 4) := by
      dsimp [e2, a]
      ring
    rw [hid]
    exact htwo

  obtain ⟨he0lo, he0hi⟩ := abs_le.mp he0
  obtain ⟨he1lo, he1hi⟩ := abs_le.mp he1
  obtain ⟨he2lo, he2hi⟩ := abs_le.mp he2

  have haid : a = e0 + 2 * (1 + k) := by
    dsimp [e0]
    ring
  have ha : |a| ≤ (C + 4) * k := by
    apply abs_le.mpr
    constructor <;> nlinarith [haid]

  have hda : |d * a| ≤ T * k := by
    rw [abs_mul]
    calc
      |d| * |a| ≤ D * ((C + 4) * k) :=
        mul_le_mul hd ha (abs_nonneg a) hD
      _ = T * k := by dsimp [T]; ring
  obtain ⟨hdalo, hdahi⟩ := abs_le.mp hda

  have hp : |(k / 2) * e0| ≤ (k / 2) * C := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ k / 2)]
    exact mul_le_mul_of_nonneg_left he0 (by positivity)
  obtain ⟨hplo, hphi⟩ := abs_le.mp hp

  have hq : |(k + 1) * e0| ≤ (k + 1) * C := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ k + 1)]
    exact mul_le_mul_of_nonneg_left he0 (by linarith)
  obtain ⟨hqlo, hqhi⟩ := abs_le.mp hq

  have heid : k * (e - 4) = 2 * e0 + 4 := by
    dsimp [e0, a]
    ring
  have henum : |2 * e0 + 4| ≤ 2 * C + 4 := by
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : |e - 4| ≤ (2 * C + 4) / k := by
    apply (le_div_iff₀ hkpos).mpr
    calc
      |e - 4| * k = |k * (e - 4)| := by
        rw [abs_mul, abs_of_pos hkpos]
        ring
      _ = |2 * e0 + 4| := congrArg abs heid
      _ ≤ 2 * C + 4 := henum

  have hcid : c - k ^ 2 = e1 + k + (k / 2) * e0 := by
    dsimp [e1, e0, a]
    ring
  have hc : |c - k ^ 2| ≤ (1 + 2 * C) * k := by
    rw [hcid]
    apply abs_le.mpr
    constructor <;> nlinarith

  have hEid :
      EV + 2 * k ^ 2 =
        e2 + d * a - 4 * k - 2 - (k + 1) * e0 := by
    dsimp [e2, e0, a]
    field_simp [hkne]
    ring
  have hE : |EV + 2 * k ^ 2| ≤ (T + 6 + 3 * C) * k := by
    rw [hEid]
    apply abs_le.mpr
    constructor <;> nlinarith

  have hBe : 2 * C + 4 ≤ B := by
    dsimp [B]
    nlinarith
  have hBc : 1 + 2 * C ≤ B := by
    dsimp [B]
    nlinarith
  have hBE : T + 6 + 3 * C ≤ B := by
    dsimp [B]
    nlinarith
  refine ⟨he.trans ?_, hc.trans ?_, hE.trans ?_⟩
  · exact div_le_div_of_nonneg_right hBe (le_of_lt hkpos)
  · exact mul_le_mul_of_nonneg_right hBc (le_of_lt hkpos)
  · exact mul_le_mul_of_nonneg_right hBE (le_of_lt hkpos)

end RadialShooting.LargeRatioCorrector
