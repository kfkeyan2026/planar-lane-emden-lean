import TubeModulationTestingDensityL1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory
namespace RadialPower.Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Reparameterization by the original physical scale keeps the genuine
derivative. The inverse scale is only cancelled in the diagonal case. -/
theorem testing_curve_reparameterized_L1
    (Q : ℝ → E → ℝ) (Qdot : E → ℝ)
    (hQ : ∀x,HasDerivAt (fun t => Q t x) (Qdot x) 0)
    (hI : Integrable Qdot)
    {C p δ₀ δ R : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hδ₀ : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1) (_hδ : 0 < δ)
    (hR : 0 ≤ R) (b : Bool) (hratio : b=true → δ₀/δ ≤ R)
    (hbound : ∀S : Set E,(∫x in S,|Qdot x|) ≤ C*(1+(if b then δ⁻¹ else 0))) :
    (∀x,HasDerivAt (fun t : ℝ => Q ((p*δ₀)*t) x) ((p*δ₀)*Qdot x) 0) ∧
    Integrable (fun x => (p*δ₀)*Qdot x) ∧
    ∀S : Set E,(∫x in S,|(p*δ₀)*Qdot x|) ≤ (C*(1+R))*p := by
  have hb0 : 0 ≤ p*δ₀ := mul_nonneg hp hδ₀
  refine ⟨?_,hI.const_mul _,?_⟩
  · intro x
    have hc : HasDerivAt (fun t : ℝ => (p*δ₀)*t) (p*δ₀) 0 := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (p*δ₀)
    have hqx : HasDerivAt (fun t => Q t x) (Qdot x) ((p*δ₀)*0) := by
      simpa only [mul_zero] using hQ x
    have hh := hqx.comp 0 hc
    simpa only [Function.comp_def,mul_zero,mul_comm] using hh
  · intro S
    simp only [abs_mul,abs_of_nonneg hp,abs_of_nonneg hδ₀]
    rw [integral_const_mul]
    have hh := mul_le_mul_of_nonneg_left (hbound S) hb0
    have ha : δ₀*(1+(if b then δ⁻¹ else 0)) ≤ 1+R := by
      cases b with
      | false => simpa using hδ₀1.trans (le_add_of_nonneg_right hR)
      | true =>
        have hr : δ₀*δ⁻¹ ≤ R := by simpa only [div_eq_mul_inv] using hratio rfl
        simp only [if_true]
        nlinarith
    have hh' := mul_le_mul_of_nonneg_left ha (mul_nonneg hC hp)
    nlinarith

end RadialPower.Matching
