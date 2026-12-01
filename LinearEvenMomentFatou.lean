import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RadialPower.ProjectedLinear

/-- A true bounded sequence of even moments passes to its pointwise limit,
including integrability of that limit. -/
theorem even_moment_bound_of_tendsto (n : ℕ) {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ k, Integrable (fun x : ℝ => F k x^(2*n)))
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ k, (∫ x : ℝ, F k x^(2*n)) ≤ B)
    (ht : ∀ x : ℝ, Tendsto (fun k => F k x) atTop (𝓝 (f x))) :
    Integrable (fun x : ℝ => f x^(2*n)) ∧ (∫ x : ℝ, f x^(2*n)) ≤ B := by
  have he : Even (2*n) := ⟨n,by omega⟩
  have hnorm (a : ℝ) : ‖a^(2*n)‖ = a^(2*n) := Real.norm_of_nonneg (he.pow_nonneg a)
  have hlin (k : ℕ) : (∫⁻ x : ℝ, ‖F k x^(2*n)‖ₑ) ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hF k)]
    simp_rw [hnorm]
    exact ENNReal.ofReal_le_ofReal (hb k)
  have hlim : liminf (fun k => ∫⁻ x : ℝ, ‖F k x^(2*n)‖ₑ) atTop ≤ ENNReal.ofReal B := by
    exact liminf_le_of_frequently_le' (Eventually.of_forall hlin).frequently
  have htp : ∀ᵐ x : ℝ, Tendsto (fun k => F k x^(2*n)) atTop (𝓝 (f x^(2*n))) :=
    Eventually.of_forall (fun x => (ht x).pow _)
  have hi : Integrable (fun x : ℝ => f x^(2*n)) :=
    integrable_of_tendsto htp (fun k => (hF k).aestronglyMeasurable)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlim)
  refine ⟨hi,?_⟩
  have hh := (lintegral_enorm_le_liminf_of_tendsto htp
    (fun k => (hF k).aestronglyMeasurable.aemeasurable.enorm)).trans hlim
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi] at hh
  simp_rw [hnorm] at hh
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hh

end RadialPower.ProjectedLinear
