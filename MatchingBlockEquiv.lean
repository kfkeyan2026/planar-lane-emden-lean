import MatchingRadialJacobian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped Topology
namespace RadialPower.Matching

def blockMap (a b ap bp : ℝ) : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ+(ap/b) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (b • ContinuousLinearMap.fst ℝ ℝ ℝ+(bp/b) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem blockMap_apply (a b ap bp : ℝ) (z : ℝ×ℝ) :
    blockMap a b ap bp z=(a*z.1+(ap/b)*z.2,b*z.1+(bp/b)*z.2) := rfl

theorem blockMap_bijective (a b ap bp : ℝ) (hb : b≠0) (hD : matchingDet a b ap bp≠0) :
    Function.Bijective (blockMap a b ap bp) := by
  constructor
  · intro x y hxy
    have hx := matching_constants_unique a b ap bp (blockMap a b ap bp x).1
      (blockMap a b ap bp x).2 x.1 x.2 hb hD rfl rfl
    have hy := matching_constants_unique a b ap bp (blockMap a b ap bp y).1
      (blockMap a b ap bp y).2 y.1 y.2 hb hD rfl rfl
    rw [hxy] at hx
    exact Prod.ext (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm)
  · intro e
    refine ⟨(matchingLambda a b ap bp e.1 e.2,matchingT a b ap bp e.1 e.2),?_⟩
    have h := matching_constants_solve a b ap bp e.1 e.2 hb hD
    exact Prod.ext h.1 h.2

def radialBlock {κ : ℝ} (hκ : 0<κ) : (ℝ×ℝ) ≃L[ℝ] (ℝ×ℝ) :=
  ContinuousLinearEquiv.ofBijective (blockMap (radialA κ) (radialB κ) (radialAP κ) (radialBP κ))
    (LinearMap.ker_eq_bot.mpr (blockMap_bijective _ _ _ _
      (radial_coefficients_signs hκ).2.1.ne' (radial_coefficients_signs hκ).2.2.2.2.ne').1)
    (LinearMap.range_eq_top.mpr (blockMap_bijective _ _ _ _
      (radial_coefficients_signs hκ).2.1.ne' (radial_coefficients_signs hκ).2.2.2.2.ne').2)

theorem radialBlock_apply {κ : ℝ} (hκ : 0<κ) (z : ℝ×ℝ) :
    radialBlock hκ z=(radialA κ*z.1+(radialAP κ/radialB κ)*z.2,
      radialB κ*z.1+(radialBP κ/radialB κ)*z.2) := rfl

def radialBlockFamily (n : ℕ) {κ : ℝ} (hκ : 0<κ) :
    (Fin n → ℝ×ℝ) ≃L[ℝ] (Fin n → ℝ×ℝ) :=
  ContinuousLinearEquiv.piCongrRight (fun _ : Fin n => radialBlock hκ)

theorem radialBlockFamily_apply (n : ℕ) {κ : ℝ} (hκ : 0<κ)
    (z : Fin n → ℝ×ℝ) (i : Fin n) :
    radialBlockFamily n hκ z i=(radialA κ*(z i).1+(radialAP κ/radialB κ)*(z i).2,
      radialB κ*(z i).1+(radialBP κ/radialB κ)*(z i).2) := rfl

theorem actual_radial_block_inverse_norm_uniform {k₀ k₁ : ℝ}
    (hk₀ : 0<k₀) (hk : k₀≤k₁) :
    ∃ C : ℝ,0<C ∧ ∀ κ,∀ hκ : κ∈Icc k₀ k₁,
      ‖((radialBlock (hk₀.trans_le hκ.1)).symm : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ))‖≤C ∧
      ∀ n : ℕ,‖((radialBlockFamily n (hk₀.trans_le hκ.1)).symm :
        (Fin n → ℝ×ℝ) →L[ℝ] (Fin n → ℝ×ℝ))‖≤C := by
  obtain ⟨C,hC,hbound⟩ := actual_radial_inverse_uniform hk₀ hk
  have hv (κ : ℝ) (hκ : κ∈Icc k₀ k₁) (e : ℝ×ℝ) :
      ‖(radialBlock (hk₀.trans_le hκ.1)).symm e‖≤2*C*‖e‖ := by
    let B := radialBlock (hk₀.trans_le hκ.1)
    have he := B.apply_symm_apply e
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    have hb := hbound κ hκ e.1 e.2 (B.symm e).1 (B.symm e).2 h₁ h₂
    have hn : ‖B.symm e‖≤|(B.symm e).1|+|(B.symm e).2| := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    have ha : |e.1|+|e.2|≤2*‖e‖ := by
      have hfst := norm_fst_le e
      have hsnd := norm_snd_le e
      simpa only [Real.norm_eq_abs] using (show ‖e.1‖+‖e.2‖≤2*‖e‖ by linarith)
    exact (hn.trans hb).trans ((mul_le_mul_of_nonneg_left ha hC.le).trans_eq (by ring))
  refine ⟨2*C,by positivity,?_⟩
  intro κ hκ
  constructor
  · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hv κ hκ)
  · intro n
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro e
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    change ‖(radialBlock (hk₀.trans_le hκ.1)).symm (e i)‖≤2*C*‖e‖
    exact (hv κ hκ (e i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm e i) (by positivity))

end RadialPower.Matching
