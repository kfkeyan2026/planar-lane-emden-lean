import GreenQuotientGammaBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.GreenQuotient

theorem scaled_log_gamma_upper {σ : ℝ} (hσ : 0 < σ) (hσu : σ ≤ (2:ℝ)/3) :
    σ*Real.log (Real.Gamma (1+1/σ)) ≤
      -Real.log σ-1+4*σ*Real.log (Real.exp 1/σ) := by
  have hh : (3:ℝ)/2 ≤ 1/σ := (le_div_iff₀ hσ).mpr (by linarith)
  have h := mul_le_mul_of_nonneg_left (log_gamma_upper hh) hσ.le
  have he : σ*((1/σ)*Real.log (1/σ)-1/σ+4*(1+Real.log (1/σ))) =
      -Real.log σ-1+4*σ*Real.log (Real.exp 1/σ) := by
    rw [one_div,Real.log_inv,Real.log_div (Real.exp_pos 1).ne' hσ.ne',Real.log_exp]
    field_simp
    ring
  simpa only [add_comm (1/σ) 1,he] using h

/-- Exact analytic lower and trial upper bounds, once proved for the real
Green quotient, imply the required uniform logarithmic error. -/
theorem quotient_log_budget_from_bounds {V W : ℝ} (hV : 0 < V) (hW : 0 < W) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ S : ℝ}, 0 < σ → σ ≤ (2:ℝ)/3 → 0 < S →
      4*Real.pi/(V*Real.Gamma (1+1/σ))^σ ≤ S →
      S ≤ 4*Real.pi*Real.exp 1*σ*W^(-σ) →
      |Real.log (S/(4*Real.pi*Real.exp 1*σ))| ≤
        C*σ*Real.log (Real.exp 1/σ) := by
  let C := |Real.log V|+|Real.log W|+4
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro σ S hσ hσu hS hlow hupp
  have hσ1 : σ ≤ 1 := by linarith
  have hlσ : Real.log σ ≤ 0 := Real.log_nonpos hσ.le hσ1
  have hℓ : 1 ≤ Real.log (Real.exp 1/σ) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hσ.ne',Real.log_exp]
    linarith
  have hΓ : 0 < Real.Gamma (1+1/σ) := Real.Gamma_pos_of_pos (by positivity)
  have hbase : 0 < 4*Real.pi*Real.exp 1*σ := by positivity
  have hfour : 0 < 4*Real.pi := by positivity
  have hid : Real.log (S/(4*Real.pi*Real.exp 1*σ)) =
      Real.log S-Real.log (4*Real.pi)-1-Real.log σ := by
    rw [Real.log_div hS.ne' hbase.ne',
      Real.log_mul (mul_pos hfour (Real.exp_pos 1)).ne' hσ.ne',
      Real.log_mul hfour.ne' (Real.exp_pos 1).ne',Real.log_exp]
    ring
  have hloglow := Real.log_le_log (div_pos hfour (Real.rpow_pos_of_pos (mul_pos hV hΓ) σ)) hlow
  rw [Real.log_div hfour.ne' (Real.rpow_pos_of_pos (mul_pos hV hΓ) σ).ne',
    Real.log_rpow (mul_pos hV hΓ),Real.log_mul hV.ne' hΓ.ne'] at hloglow
  have hgam := scaled_log_gamma_upper hσ hσu
  have hlow' : -σ*Real.log V-4*σ*Real.log (Real.exp 1/σ) ≤
      Real.log (S/(4*Real.pi*Real.exp 1*σ)) := by
    rw [hid]
    nlinarith only [hloglow,hgam]
  have hlogup := Real.log_le_log hS hupp
  rw [Real.log_mul hbase.ne' (Real.rpow_pos_of_pos hW (-σ)).ne',Real.log_rpow hW] at hlogup
  have hupp' : Real.log (S/(4*Real.pi*Real.exp 1*σ)) ≤ -σ*Real.log W := by
    rw [Real.log_div hS.ne' hbase.ne']
    linarith only [hlogup]
  have hVbound : σ*Real.log V ≤ |Real.log V| *(σ*Real.log (Real.exp 1/σ)) := by
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log V)) hσ.le
    have h2 := mul_le_mul_of_nonneg_left hℓ (mul_nonneg hσ.le (abs_nonneg (Real.log V)))
    nlinarith only [h1,h2]
  have hWbound : -σ*Real.log W ≤ |Real.log W| *(σ*Real.log (Real.exp 1/σ)) := by
    have h1 := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log W)) hσ.le
    have h2 := mul_le_mul_of_nonneg_left hℓ (mul_nonneg hσ.le (abs_nonneg (Real.log W)))
    nlinarith only [h1,h2]
  have hVnon : 0 ≤ |Real.log V| *(σ*Real.log (Real.exp 1/σ)) := by positivity
  have hWnon : 0 ≤ |Real.log W| *(σ*Real.log (Real.exp 1/σ)) := by positivity
  have hnon : 0 ≤ σ*Real.log (Real.exp 1/σ) := by positivity
  apply abs_le.mpr
  dsimp [C]
  constructor <;> nlinarith only [hlow',hupp',hVbound,hWbound,hVnon,hWnon,hnon]

end PlanarPDE.GreenQuotient

