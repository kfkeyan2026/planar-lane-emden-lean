import SignedGreenMollifierHigherBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ContDiff

namespace RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem mollifier_coarse_jet_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : E → ℝ), Continuous N →
      ∀ ε B : ℝ, 0 < ε → 0 ≤ B → (∀ y, |N y| ≤ B) → ∀ x : E,
      ‖iteratedFDeriv ℝ n
        (fun z => ∫ y : E, N (z-y)*scaledKernel (unitMollifierBump.normed volume) ε y) x‖
        ≤ C*B*ε⁻¹^n := by
  obtain ⟨C,hC,hCb⟩ := mollifier_jet_l1 n
  refine ⟨C,hC,fun N hN ε B hε hB hNb x => ?_⟩
  change ‖iteratedFDeriv ℝ n (fun z => ∫ y : E,
    N (z-y) • scaledKernel (unitMollifierBump.normed volume) ε y) x‖ ≤ _
  rw [smooth_kernel_convolution_jets_left
    (scaledKernel_contDiff (unitMollifierBump.normed volume) unitMollifierBump.contDiff_normed)
    (scaledKernel_hasCompactSupport (unitMollifierBump.normed volume) hε unitMollifierBump.hasCompactSupport_normed)
    hN.locallyIntegrable n x]
  have hb : ‖∫ y : E, N (x-y) • iteratedFDeriv ℝ n
      (scaledKernel (unitMollifierBump.normed volume) ε) y‖ ≤
      ∫ y : E, B * ‖iteratedFDeriv ℝ n
        (scaledKernel (unitMollifierBump.normed volume) ε) y‖ :=
    norm_integral_le_of_norm_le ((hCb ε hε).1.const_mul B)
    (ae_of_all volume fun y => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hNb (x-y)) (norm_nonneg _))
  rw [integral_const_mul] at hb
  calc
    _ ≤ B*(∫ y : E, ‖iteratedFDeriv ℝ n
      (scaledKernel (unitMollifierBump.normed volume) ε) y‖) := hb
    _ ≤ B*(C*ε⁻¹^n) := mul_le_mul_of_nonneg_left (hCb ε hε).2 hB
    _ = _ := by ring

private theorem inverse_pow_le_four_scale {ε α : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hα1 : α ≤ 1) {n : ℕ} (hn : n ≤ 1) :
    ε⁻¹^n ≤ ε^α*ε⁻¹^3 := by
  have hn' : (n : ℝ) ≤ 1 := by exact_mod_cast hn
  have hh := Real.rpow_le_rpow_of_exponent_ge hε hε1
    (show α-3 ≤ -(n : ℝ) by linarith)
  rw [Real.rpow_sub hε, Real.rpow_neg hε.le, Real.rpow_natCast] at hh
  simpa only [div_eq_mul_inv, inv_pow, Real.rpow_ofNat] using hh

private theorem inverse_pow_le_three {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {n : ℕ} (hn : n ≤ 3) : ε⁻¹^n ≤ ε⁻¹^3 := by
  exact pow_le_pow_right₀ ((one_le_inv₀ hε).2 hε1) hn

/-- A common genuine bound for every spatial jet through order four. -/
theorem mollifier_four_jet_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : E → ℝ), ContDiff ℝ 1 N →
      ∀ ε B H α : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ B → 0 ≤ H → 0 ≤ α → α ≤ 1 →
      (∀ y, |N y| ≤ B) → ∀ x : E,
      (∀ y ∈ closedBall x ε, ∀ z ∈ closedBall x ε,
        ‖fderiv ℝ N y-fderiv ℝ N z‖ ≤ H*‖y-z‖^α) →
      ∀ j : ℕ, j ≤ 4 →
      ‖iteratedFDeriv ℝ j
        (fun z => ∫ y : E, N (z-y)*scaledKernel (unitMollifierBump.normed volume) ε y) x‖
        ≤ C*(B+H)*ε^α*ε⁻¹^3 := by
  choose A hA hAb using mollifier_coarse_jet_bound
  choose D hD hDb using mollifier_higher_bound
  let C := A 0+A 1+D 0+D 1+D 2
  have hC : 0 < C := by dsimp [C]; linarith [hA 0,hA 1,hD 0,hD 1,hD 2]
  have hAC (j : ℕ) (hj : j ≤ 1) : A j ≤ C := by
    interval_cases j <;> dsimp [C] <;> linarith [hA 0,hA 1,hD 0,hD 1,hD 2]
  have hDC (j : ℕ) (hj : j ≤ 2) : D j ≤ C := by
    interval_cases j <;> dsimp [C] <;> linarith [hA 0,hA 1,hD 0,hD 1,hD 2]
  refine ⟨C,hC,fun N hN ε B H α hε hε1 hB hH hα hα1 hNb x hh j hj => ?_⟩
  by_cases hj1 : j ≤ 1
  · calc
      _ ≤ A j*B*ε⁻¹^j := hAb j N hN.continuous ε B hε hB hNb x
      _ ≤ C*(B+H)*(ε^α*ε⁻¹^3) := by
        apply mul_le_mul
        · exact mul_le_mul (hAC j hj1) (by linarith) hB hC.le
        · exact inverse_pow_le_four_scale hε hε1 hα1 hj1
        · positivity
        · positivity
      _ = _ := by ring
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = n+2 := ⟨j-2,by omega⟩
    have hn : n ≤ 2 := by omega
    calc
      _ ≤ D n*H*ε^α*ε⁻¹^(n+1) := hDb n N hN ε H α hε hH hα x hh
      _ ≤ C*(B+H)*ε^α*ε⁻¹^3 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hDC n hn) (by linarith) hH hC.le) (Real.rpow_nonneg hε.le _)
        · exact inverse_pow_le_three hε hε1 (by omega)
        · positivity
        · positivity

end RadialPower.SignedGreen
