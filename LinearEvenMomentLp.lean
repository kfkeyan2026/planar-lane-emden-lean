import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RadialPower.ProjectedLinear

/-- Genuine finite even moments give the corresponding Lp membership. -/
theorem memLp_of_integrable_even_pow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (n : ℕ) (hn : 1 ≤ n) {f : α → ℝ}
    (hm : AEStronglyMeasurable f μ) (hi : Integrable (fun x => f x^(2*n)) μ) :
    MemLp f (2*n : ℕ) μ := by
  have hp : ((2*n : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  apply (integrable_norm_rpow_iff hm hp (ENNReal.natCast_ne_top _)).mp
  simpa only [ENNReal.toReal_natCast,Real.rpow_natCast,Real.norm_eq_abs,pow_abs_two_mul] using hi

/-- Conversion from a true even-moment estimate to the corresponding real
Lp norm bound. No extended integral is silently replaced by zero. -/
theorem lpNorm_le_of_even_moment_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (n : ℕ) (hn : 1 ≤ n) {f g : α → ℝ}
    (hmf : AEStronglyMeasurable f μ) (hmg : AEStronglyMeasurable g μ)
    (hif : Integrable (fun x => f x^(2*n)) μ)
    (hig : Integrable (fun x => g x^(2*n)) μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : (∫ x, g x^(2*n) ∂μ) ≤ C*(∫ x, f x^(2*n) ∂μ)) :
    MemLp f (2*n : ℕ) μ ∧ MemLp g (2*n : ℕ) μ ∧
    lpNorm g (2*n : ℕ) μ ≤ C^((2*n : ℝ)⁻¹)*lpNorm f (2*n : ℕ) μ := by
  refine ⟨memLp_of_integrable_even_pow n hn hmf hif,
    memLp_of_integrable_even_pow n hn hmg hig,?_⟩
  have hp : ((2*n : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hformula (u : α → ℝ) (hu : AEStronglyMeasurable u μ) :
      lpNorm u (2*n : ℕ) μ = (∫ x, u x^(2*n) ∂μ)^((2*n : ℝ)⁻¹) := by
    have hh := lpNorm_eq_integral_norm_rpow_toReal hp (ENNReal.natCast_ne_top _) hu
    simp only [ENNReal.toReal_natCast,Real.rpow_natCast,Real.norm_eq_abs,pow_abs_two_mul] at hh
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh
  rw [hformula f hmf,hformula g hmg]
  have he : Even (2*n) := ⟨n,by omega⟩
  have hf0 : 0 ≤ ∫ x, f x^(2*n) ∂μ := integral_nonneg (fun x => he.pow_nonneg (f x))
  have hg0 : 0 ≤ ∫ x, g x^(2*n) ∂μ := integral_nonneg (fun x => he.pow_nonneg (g x))
  calc
    _ ≤ (C*(∫ x, f x^(2*n) ∂μ))^((2*n : ℝ)⁻¹) :=
      Real.rpow_le_rpow hg0 hb (by positivity)
    _ = _ := Real.mul_rpow hC hf0

end RadialPower.ProjectedLinear
