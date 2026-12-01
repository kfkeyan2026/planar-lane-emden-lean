import PolynomialUniquenessHalfBall

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section

namespace RadialPower.CoreAccuracy

open Set RadialPower.NonlinearFixedPoint RadialPower.ProjectionCell
  RadialPower.TubeUniqueness

theorem uniform_actual_core_accuracy_budget {k₀ k₁ η C cstar Ccorr C₀ : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hη : 0 < η)
    (hC : 0 < C) (hcstar : 0 < cstar) (hCcorr : 0 ≤ Ccorr)
    (hC₀ : 0 < C₀) :
    ∃ c₀ P : ℝ, 0 < c₀ ∧ 0 < P ∧
      ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
        1 ≤ p ∧
        Ccorr * (Real.exp (-(p * concentrationRate κ))) ^ η ≤ C₀ / p ∧
        Ccorr * (Real.exp (-(p * concentrationRate κ))) ^ η ≤ c₀ / p ^ 2 ∧
        ∀ din dglobal : ℝ, din ≤ c₀ / p ^ 2 →
          dglobal ≤ C * (din + (Real.exp (-(p * concentrationRate κ))) ^ η / p) →
          dglobal ≤ cstar / p ^ 2 := by
  let c₀ : ℝ := cstar / (2 * C)
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]
    positivity
  obtain ⟨Pres, _, hres⟩ :=
    exponential_error_below_half_polynomial
      (C := C) (c := cstar) hk₀ hk hη hC.le hcstar
  obtain ⟨Pcore, _, hcore⟩ :=
    exponential_error_below_half_polynomial
      (C := Ccorr) (c := c₀) hk₀ hk hη hCcorr hc₀
  obtain ⟨Prough, _, hrough⟩ :=
    actual_concentration_contraction_threshold
      (M := Ccorr + 1) (D := 0) (C₀ := C₀)
      hk₀ hk hη (by linarith) (by norm_num) hC₀
  refine ⟨c₀, max 1 (max Pres (max Pcore Prough)), hc₀,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro p κ hp hκ
  have hp1 : 1 ≤ p := (le_max_left _ _).trans hp
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hpall : max Pres (max Pcore Prough) ≤ p :=
    (le_max_right _ _).trans hp
  have hpres : Pres ≤ p := (le_max_left _ _).trans hpall
  have hprest : max Pcore Prough ≤ p := (le_max_right _ _).trans hpall
  have hpcore : Pcore ≤ p := (le_max_left _ _).trans hprest
  have hprough : Prough ≤ p := (le_max_right _ _).trans hprest
  have hepos : 0 < (Real.exp (-(p * concentrationRate κ))) ^ η :=
    (hrough p κ hprough hκ).1
  have hroughBound :
      Ccorr * (Real.exp (-(p * concentrationRate κ))) ^ η ≤ C₀ / p := by
    calc
      Ccorr * (Real.exp (-(p * concentrationRate κ))) ^ η
          ≤ (Ccorr + 1) * (Real.exp (-(p * concentrationRate κ))) ^ η :=
        mul_le_mul_of_nonneg_right (by linarith) hepos.le
      _ ≤ C₀ / p := (hrough p κ hprough hκ).2.1
  have hcoreBound :
      Ccorr * (Real.exp (-(p * concentrationRate κ))) ^ η ≤ c₀ / p ^ 2 := by
    have hhalf := hcore p κ hpcore hκ
    have hid : c₀ / (2 * p ^ 2) = (c₀ / p ^ 2) / 2 := by ring
    rw [hid] at hhalf
    have hnonneg : 0 ≤ c₀ / p ^ 2 := div_nonneg hc₀.le (sq_nonneg p)
    linarith
  refine ⟨hp1, hroughBound, hcoreBound, ?_⟩
  intro din dglobal hdin hdglobal
  have hresBound :
      C * ((Real.exp (-(p * concentrationRate κ))) ^ η / p)
        ≤ cstar / (2 * p ^ 2) := by
    calc
      C * ((Real.exp (-(p * concentrationRate κ))) ^ η / p)
          = (C * (Real.exp (-(p * concentrationRate κ))) ^ η) / p := by ring
      _ ≤ C * (Real.exp (-(p * concentrationRate κ))) ^ η := by
        apply (div_le_iff₀ hp0).mpr
        have hh := mul_le_mul_of_nonneg_left hp1 (mul_nonneg hC.le hepos.le)
        simpa only [mul_one] using hh
      _ ≤ cstar / (2 * p ^ 2) := hres p κ hpres hκ
  calc
    dglobal
        ≤ C * (din + (Real.exp (-(p * concentrationRate κ))) ^ η / p) :=
      hdglobal
    _ = C * din + C * ((Real.exp (-(p * concentrationRate κ))) ^ η / p) := by
      ring
    _ ≤ C * (c₀ / p ^ 2) + cstar / (2 * p ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hdin hC.le) hresBound
    _ = cstar / p ^ 2 := by
      dsimp [c₀]
      field_simp [ne_of_gt hC, ne_of_gt hp0]
      ring

end RadialPower.CoreAccuracy
