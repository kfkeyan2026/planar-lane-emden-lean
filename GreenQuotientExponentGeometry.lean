import GreenQuotientBudgetAssembly

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PlanarPDE.GreenQuotient

/-- The manuscript's exponents satisfy precisely the strict Young range;
no bound on q/p is used. -/
theorem original_young_exponents {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    let r := (p+1)/p
    let s := q+1
    let σ := 1/(p+1)+1/(q+1)
    let h := 1/σ
    1 ≤ r ∧ 1 < s ∧ 0 < h ∧ r < s ∧ h < s ∧ 1+1/s = 1/r+1/h := by
  dsimp only
  obtain ⟨hσ,_hσu⟩ := exponent_sigma_bounds hp hq
  have hp0 : 0 < p := by linarith
  have hpp : 0 < p+1 := by linarith
  have hqp : 0 < q+1 := by linarith
  have hr1 : 1 ≤ (p+1)/p := (le_div_iff₀ hp0).mpr (by linarith)
  have hr2 : (p+1)/p ≤ (3:ℝ)/2 := (div_le_iff₀ hp0).mpr (by linarith)
  have hbase : 1/(q+1) < 1/(p+1)+1/(q+1) := by
    linarith only [one_div_pos.mpr hpp]
  have hhs := one_div_lt_one_div_of_lt (one_div_pos.mpr hqp) hbase
  simp only [one_div_one_div] at hhs
  refine ⟨hr1,by linarith,one_div_pos.mpr hσ,by linarith,hhs,?_⟩
  rw [one_div_one_div]
  have he := quotient_sigma_identity hp hq
  linarith only [he]

end PlanarPDE.GreenQuotient
