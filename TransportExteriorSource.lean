import ResidualExteriorPowerBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace RadialPower.Residual
open ProjectionCell

/-- Ordinary powers of the actual nonnegative exterior values remain
superexponentially small after differentiating their scalar curves. -/
theorem uniform_small_pair_power_derivatives {C k₀ k₁ M V : ℝ}
    (hC : 0 ≤ C) (hk₀ : 0 < k₀) (hM : 0 ≤ M) (hV : 0 ≤ V) :
    ∃ P : ℝ, 0 < P ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      2 ≤ p ∧ 2 ≤ κ*p ∧ ∀ U W : ℝ → ℝ, ∀ t dU dW : ℝ,
      HasDerivAt U dU t → HasDerivAt W dW t →
      0 ≤ U t → 0 ≤ W t → U t+W t ≤ C/p →
      |dU| ≤ V/p → |dW| ≤ V/p →
      |deriv (fun s => (W s)^p) t|+|deriv (fun s => (U s)^(κ*p)) t| ≤
        V*(Real.exp (-(p*concentrationRate κ)))^M/p := by
  obtain ⟨P,hP,hbound⟩ := uniform_small_pair_powers_potentials (k₁:=k₁) hC hk₀ hM
  refine ⟨P,hP,?_⟩
  intro p κ hp hκ
  obtain ⟨hp2,hq2,hpow⟩ := hbound p κ hp hκ
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < κ*p := by linarith
  refine ⟨hp2,hq2,?_⟩
  intro U W t dU dW hU hW hU0 hW0 hsmall hdU hdW
  have hd₁ := (hW.rpow_const (p:=p) (Or.inr (by linarith))).deriv
  have hd₂ := (hU.rpow_const (p:=κ*p) (Or.inr (by linarith))).deriv
  rw [hd₁,hd₂]
  have ha : 0 ≤ p*(W t)^(p-1) := mul_nonneg hp0.le (Real.rpow_nonneg hW0 _)
  have hb : 0 ≤ (κ*p)*(U t)^(κ*p-1) := mul_nonneg hq0.le (Real.rpow_nonneg hU0 _)
  have hs := (hpow (U t) (W t) hU0 hW0 hsmall).2.2.2
  have he : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have heps : 0 ≤ (Real.exp (-(p*concentrationRate κ)))^M := by positivity
  have hs' : p*(W t)^(p-1)+(κ*p)*(U t)^(κ*p-1) ≤
      (Real.exp (-(p*concentrationRate κ)))^M := hs.trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he heps)
  calc
    _ = (p*(W t)^(p-1))*|dW|+((κ*p)*(U t)^(κ*p-1))*|dU| := by
      simp only [abs_mul,abs_of_nonneg hp0.le,abs_of_nonneg hq0.le,
        abs_of_nonneg (Real.rpow_nonneg hW0 (p-1)),
        abs_of_nonneg (Real.rpow_nonneg hU0 (κ*p-1))]
      ring
    _ ≤ (p*(W t)^(p-1))*(V/p)+((κ*p)*(U t)^(κ*p-1))*(V/p) :=
      add_le_add (mul_le_mul_of_nonneg_left hdW ha) (mul_le_mul_of_nonneg_left hdU hb)
    _ = (p*(W t)^(p-1)+(κ*p)*(U t)^(κ*p-1))*(V/p) := by ring
    _ ≤ (Real.exp (-(p*concentrationRate κ)))^M*(V/p) :=
      mul_le_mul_of_nonneg_right hs' (div_nonneg hV hp0.le)
    _ = _ := by ring

end RadialPower.Residual
