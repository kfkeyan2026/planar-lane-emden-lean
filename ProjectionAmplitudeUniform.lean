import ProjectionAmplitudes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionCell

/-- Actual explicit amplitudes and both physical projection prefactors
are uniformly controlled before all large-p/ratio/scale parameters. -/
theorem actual_amplitudes_uniform_prefactors {k₀ k₁ M E : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hM : 0 ≤ M) (hE : 0 ≤ E) :
    ∃ P D C : ℝ, 0 < P ∧ 0 < D ∧ 0 < C ∧
      ∀ p κ lam ell : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ → lam ≤ M → |ell| ≤ E →
      1 < p ∧ 1 < κ*p ∧
      0 < amplitudeU p (κ*p) (p*lam+ell) ∧
      0 < amplitudeV p (κ*p) (p*lam+ell) ∧
      amplitudeU p (κ*p) (p*lam+ell) ≤ D ∧
      amplitudeV p (κ*p) (p*lam+ell) ≤ D ∧
      amplitudeU p (κ*p) (p*lam+ell)/(κ*p) ≤ C/p ∧
      amplitudeV p (κ*p) (p*lam+ell)/p ≤ C/p := by
  let H : ℝ := 4*(k₁+2)*(M+E)/k₀
  let D : ℝ := Real.exp H
  let C : ℝ := D+D/k₀+1
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hD : 0 < D := Real.exp_pos _
  have hC : 0 < C := by dsimp [C]; positivity
  have hDC : D ≤ C := by dsimp [C]; have hh := div_pos hD hk₀; linarith
  have hDkC : D/k₀ ≤ C := by dsimp [C]; linarith
  refine ⟨max 2 (2/k₀),D,C,by positivity,hD,hC,?_⟩
  intro p κ lam ell hp hκ hlam hell
  have hp2 : 2 ≤ p := (le_max_left _ _).trans hp
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hk₀p : 2 ≤ k₀*p := by
    have hh := (div_le_iff₀ hk₀).mp ((le_max_right _ _).trans hp)
    nlinarith
  have hκp : k₀*p ≤ κ*p := mul_le_mul_of_nonneg_right hκ.1 hp0.le
  have hq2 : 2 ≤ κ*p := hk₀p.trans hκp
  have hq1 : 1 < κ*p := by linarith
  have hq0 : 0 < κ*p := by linarith
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  have hlogq : 0 ≤ Real.log (κ*p) := Real.log_nonneg hq1.le
  have hL : p*lam+ell ≤ p*(M+E) := by
    have he : ell ≤ E := (le_abs_self ell).trans hell
    nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hlam),
      mul_nonneg (sub_nonneg.mpr hp1.le) hE]
  have hcoefp : p+1 ≤ (k₁+2)*p := by
    nlinarith [mul_pos hk₁ hp0]
  have hcoefq : κ*p+1 ≤ (k₁+2)*p := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hκ.2) hp0.le]
  have hden : (k₀/2)*p^2 ≤ p*(κ*p)-1 := by
    have hlarge : 4 ≤ k₀*p^2 := by
      have hh := mul_le_mul hk₀p hp2 (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ k₀*p)
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hκ.1) (sq_nonneg p)]
  have hden0 : 0 < p*(κ*p)-1 :=
    (mul_pos (div_pos hk₀ (by norm_num)) (sq_pos_of_pos hp0)).trans_le hden
  have hcommon : 2*((k₁+2)*p)*(p*(M+E)) ≤ H*(p*(κ*p)-1) := by
    calc
      _ = H*((k₀/2)*p^2) := by dsimp [H]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden hH
  have hnumU : 2*(p+1)*(p*lam+ell)-p*Real.log p-Real.log (κ*p) ≤
      H*(p*(κ*p)-1) := by
    have hprod := (mul_le_mul_of_nonneg_left hL (by linarith : 0 ≤ p+1)).trans
      (mul_le_mul_of_nonneg_right hcoefp (by positivity : 0 ≤ p*(M+E)))
    nlinarith [mul_nonneg hp0.le hlogp]
  have hnumV : 2*(κ*p+1)*(p*lam+ell)-(κ*p)*Real.log (κ*p)-Real.log p ≤
      H*(p*(κ*p)-1) := by
    have hprod := (mul_le_mul_of_nonneg_left hL (by linarith : 0 ≤ κ*p+1)).trans
      (mul_le_mul_of_nonneg_right hcoefq (by positivity : 0 ≤ p*(M+E)))
    nlinarith [mul_nonneg hq0.le hlogq]
  have hAU : amplitudeU p (κ*p) (p*lam+ell) ≤ D :=
    Real.exp_le_exp.mpr ((div_le_iff₀ hden0).mpr hnumU)
  have hBV : amplitudeV p (κ*p) (p*lam+ell) ≤ D :=
    Real.exp_le_exp.mpr ((div_le_iff₀ hden0).mpr hnumV)
  refine ⟨hp1,hq1,Real.exp_pos _,Real.exp_pos _,hAU,hBV,?_,?_⟩
  · calc
      _ ≤ D/(κ*p) := div_le_div_of_nonneg_right hAU hq0.le
      _ ≤ D/(k₀*p) := div_le_div_of_nonneg_left hD.le (mul_pos hk₀ hp0) hκp
      _ = (D/k₀)/p := by rw [div_mul_eq_div_div]
      _ ≤ C/p := div_le_div_of_nonneg_right hDkC hp0.le
  · exact (div_le_div_of_nonneg_right hBV hp0.le).trans
      (div_le_div_of_nonneg_right hDC hp0.le)

end RadialPower.ProjectionCell

#print axioms RadialPower.ProjectionCell.actual_amplitudes_uniform_prefactors
