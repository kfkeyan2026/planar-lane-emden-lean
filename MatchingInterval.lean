import FiniteExpansionParameterInterval

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
namespace RadialPower.Matching

/-- Every positive compact ratio interval admits the actual common shooting
interval used by the finite-p expansion, without an assumed interval witness. -/
theorem matching_parameter_interval_exists {k₀ k₁ : ℝ}
    (hk₀ : 0<k₀) (hk : k₀≤k₁) :
    ∃ (m l u : ℝ), (2 : ℝ) < m ∧ ExpansionParameterInterval k₀ k₁ m l u := by
  have hk₁ : 0<k₁ := hk₀.trans_le hk
  let δ := min k₀ (1/k₁)
  have hδ : 0<δ := lt_min hk₀ (one_div_pos.mpr hk₁)
  have hδ₀ : δ≤k₀ := min_le_left _ _
  have hδ₁ : δ≤1/k₁ := min_le_right _ _
  have hm : 2<2+δ := by linarith
  obtain ⟨l,u,hJ⟩ := expansion_parameter_interval_exists hk₀ hk hm
    (by linarith : 2+δ<2*(1+k₀)) (by linarith : 2+δ<2*(1+1/k₁))
  exact ⟨2+δ,l,u,hm,hJ⟩

end RadialPower.Matching
