import TransportAmplitudeNormalization
import ResidualAmplitudeLower

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set
namespace RadialPower.Residual
open ProjectionCell

/-- The genuine physical normalization along parameter curves preserves the
small error and its derivative. The positive amplitude lower bound and the
amplitude derivative are proved internally from the actual formulas. -/
theorem uniform_physical_normalized_transport
    {k₀ k₁ M Cg Cr V : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hM : 0 ≤ M) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) (hV : 0 ≤ V) :
    ∃ K : ℝ, 0 < K ∧ ∀ p κ lam ell : ℝ,
      2 ≤ p → 2 ≤ κ*p → κ ∈ Icc k₀ k₁ → 0 ≤ lam → |ell| ≤ M →
      ∀ L EU EV RU RV : ℝ → ℝ, ∀ t dL dEU dEV dRU dRV d e : ℝ,
      L t = p*lam+ell → HasDerivAt L dL t →
      HasDerivAt EU dEU t → HasDerivAt EV dEV t →
      HasDerivAt RU dRU t → HasDerivAt RV dRV t →
      0 ≤ d → 0 ≤ e → |dL| ≤ V →
      |EU t|+|EV t| ≤ Cg*d → |dEU|+|dEV| ≤ Cg*d →
      |RU t|+|RV t| ≤ Cr*e/p → |dRU|+|dRV| ≤ Cr*e/p →
      let nu := fun s => normalizedPerturbation (κ*p) (amplitudeU p (κ*p) (L s)) (EU s) (RU s)
      let nv := fun s => normalizedPerturbation p (amplitudeV p (κ*p) (L s)) (EV s) (RV s)
      DifferentiableAt ℝ nu t ∧ DifferentiableAt ℝ nv t ∧
      |nu t| ≤ K*(d+e) ∧ |nv t| ≤ K*(d+e) ∧
      |deriv nu t| ≤ K*(d+e) ∧ |deriv nv t| ≤ K*(d+e) := by
  let b₀ : ℝ := Real.exp (-(2*M+2/k₀+2*k₁+1))
  have hb₀ : 0 < b₀ := Real.exp_pos _
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  let C : ℝ := (k₁+1)*Cr
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨Cg+(1+2*V)*C/b₀+1,by positivity,?_⟩
  intro p κ lam ell hp hq hκ hlam hell L EU EV RU RV t dL dEU dEV dRU dRV d e
    hLt hL hEU hEV hRU hRV hd he hdL hE hdE hR hdR
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < κ*p := by linarith
  have hk0 : 0 < κ := hk₀.trans_le hκ.1
  have hab := (uniform_compact_amplitude_lower k₀ k₁ M hk₀ hk hM).2
    p κ lam ell hp hq hκ hlam hell
  rw [← hLt] at hab
  have hCu : κ*Cr ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (sub_nonneg.mpr hκ.2) hCr]
  have hCv : Cr ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg hk₁.le hCr]
  have hscaleU : Cr*e/p ≤ C*e/(κ*p) := by
    calc
      _ = (κ*Cr)*e/(κ*p) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCu he) hq0.le
  have hscaleV : Cr*e/p ≤ C*e/p := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCv he) hp0.le
  have hcoef := amplitude_curve_log_bound hp hq hV hdL
  have hu := (physical_normalized_perturbation_hasDerivAt
    (p:=p) (q:=κ*p) hL hEU hRU).1
  have hv := (physical_normalized_perturbation_hasDerivAt
    (p:=p) (q:=κ*p) hL hEV hRV).2
  have hbu := normalized_transport_bound hq0 hb₀ hab.1 hCg hC
    (show 0 ≤ 2*V by positivity) hd he
    (show |EU t| ≤ Cg*d by linarith [abs_nonneg (EV t)])
    (show |dEU| ≤ Cg*d by linarith [abs_nonneg dEV])
    ((show |RU t| ≤ Cr*e/p by linarith [abs_nonneg (RV t)]).trans hscaleU)
    ((show |dRU| ≤ Cr*e/p by linarith [abs_nonneg dRV]).trans hscaleU)
    hcoef.1
  have hbv := normalized_transport_bound hp0 hb₀ hab.2 hCg hC
    (show 0 ≤ 2*V by positivity) hd he
    (show |EV t| ≤ Cg*d by linarith [abs_nonneg (EU t)])
    (show |dEV| ≤ Cg*d by linarith [abs_nonneg dEU])
    ((show |RV t| ≤ Cr*e/p by linarith [abs_nonneg (RU t)]).trans hscaleV)
    ((show |dRV| ≤ Cr*e/p by linarith [abs_nonneg dRU]).trans hscaleV)
    hcoef.2
  exact ⟨hu.differentiableAt,hv.differentiableAt,hbu.1,hbv.1,
    by rw [hu.deriv]; exact hbu.2,by rw [hv.deriv]; exact hbv.2⟩

end RadialPower.Residual

