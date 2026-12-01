import LinearSourceStarIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory
namespace RadialPower.ProjectedLinear

/-- The swapped source/discrepancy error has an actual Lebesgue integral,
controlled by the source L1 norm and the coefficient-error L1 norm. -/
theorem weighted_flux_error_integrable_bound
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Su Sv u v h1 h2 D1 D2 : X → ℝ} {C M : ℝ}
    (hC : 0 ≤ C)
    (hS : ∀ᵐ x ∂μ,|Su x|+|Sv x| ≤ C)
    (huv : ∀ᵐ x ∂μ,|u x|+|v x| ≤ M)
    (hh : Integrable (fun x => |h1 x|+|h2 x|) μ)
    (hD : Integrable (fun x => |D1 x|+|D2 x|) μ)
    (hF : AEStronglyMeasurable (fun x =>
      Sv x*h1 x+Su x*h2 x+D1 x*Sv x*v x+D2 x*Su x*u x) μ) :
    Integrable (fun x => Sv x*h1 x+Su x*h2 x+D1 x*Sv x*v x+D2 x*Su x*u x) μ ∧
    |∫x,Sv x*h1 x+Su x*h2 x+D1 x*Sv x*v x+D2 x*Su x*u x ∂μ| ≤
      C*((∫x,|h1 x|+|h2 x| ∂μ)+M*(∫x,|D1 x|+|D2 x| ∂μ)) := by
  have hi : Integrable (fun x => C*((|h1 x|+|h2 x|)+M*(|D1 x|+|D2 x|))) μ :=
    (hh.add (hD.const_mul M)).const_mul C
  have hbound : ∀ᵐ x ∂μ,
      ‖Sv x*h1 x+Su x*h2 x+D1 x*Sv x*v x+D2 x*Su x*u x‖ ≤
        C*((|h1 x|+|h2 x|)+M*(|D1 x|+|D2 x|)) := by
    filter_upwards [hS,huv] with x hs hx
    have hsu : |Su x| ≤ C := (le_add_of_nonneg_right (abs_nonneg _)).trans hs
    have hsv : |Sv x| ≤ C := (le_add_of_nonneg_left (abs_nonneg _)).trans hs
    have hu : |u x| ≤ M := (le_add_of_nonneg_right (abs_nonneg _)).trans hx
    have hv : |v x| ≤ M := (le_add_of_nonneg_left (abs_nonneg _)).trans hx
    have hs1 := mul_le_mul_of_nonneg_right hsv (abs_nonneg (h1 x))
    have hs2 := mul_le_mul_of_nonneg_right hsu (abs_nonneg (h2 x))
    have he1 := mul_le_mul_of_nonneg_left
      (mul_le_mul hsv hv (abs_nonneg _) hC) (abs_nonneg (D1 x))
    have he2 := mul_le_mul_of_nonneg_left
      (mul_le_mul hsu hu (abs_nonneg _) hC) (abs_nonneg (D2 x))
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (|Sv x*h1 x|+|Su x*h2 x|)+|D1 x*Sv x*v x|+|D2 x*Su x*u x| := by
        exact (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ _ := by
        simp only [abs_mul]
        nlinarith only [hs1,hs2,he1,he2]
  refine ⟨hi.mono' hF hbound,?_⟩
  have h := norm_integral_le_of_norm_le hi hbound
  rw [integral_const_mul,integral_add hh (hD.const_mul M),integral_const_mul] at h
  simpa only [Real.norm_eq_abs] using h

end RadialPower.ProjectedLinear
