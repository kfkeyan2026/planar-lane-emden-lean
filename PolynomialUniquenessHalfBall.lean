import NonlinearExponentialSmallness

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
namespace RadialPower.TubeUniqueness
open NonlinearFixedPoint ProjectionCell

/-- The genuine uniform exponential rate makes the correction smaller
than half of any fixed polynomial radius, uniformly over the ratio interval. -/
theorem exponential_error_below_half_polynomial {k₀ k₁ η C c : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hη : 0 < η) (hC : 0 ≤ C) (hc : 0 < c) :
    ∃P : ℝ,0 < P ∧ ∀p κ : ℝ,P ≤ p → κ∈Icc k₀ k₁ →
      C*(Real.exp (-(p*concentrationRate κ)))^η ≤ c/(2*p^2) := by
  obtain ⟨P,hP,hSmall⟩ := actual_concentration_contraction_threshold
    (M:=1) (D:=C/c) (C₀:=1) hk₀ hk hη zero_lt_one (div_nonneg hC hc.le) zero_lt_one
  refine ⟨P,hP,?_⟩
  intro p κ hp hκ
  have hp0 : 0 < p := hP.trans_le hp
  have hh := mul_le_mul_of_nonneg_right (hSmall p κ hp hκ).2.2 hc.le
  have he : ((C/c)*p^2*(Real.exp (-(p*concentrationRate κ)))^η)*c=
      C*p^2*(Real.exp (-(p*concentrationRate κ)))^η := by field_simp
  rw [he] at hh
  apply (le_div_iff₀ (by positivity : 0 < 2*p^2)).mpr
  nlinarith

/-- With the original sum of component norms, a half-radius ball around
the constructed pair lies in the full-radius background neighborhood. -/
theorem pair_half_polynomial_ball_containment
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (z a b : X×Y) {c p : ℝ}
    (hza : ‖z.1-a.1‖+‖z.2-a.2‖ ≤ c/(2*p^2))
    (hab : ‖a.1-b.1‖+‖a.2-b.2‖ ≤ c/(2*p^2)) :
    ‖z.1-b.1‖+‖z.2-b.2‖ ≤ c/p^2 := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub z.1 a.1 b.1
  have h₂ := norm_sub_le_norm_sub_add_norm_sub z.2 a.2 b.2
  have he : c/(2*p^2)+c/(2*p^2)=c/p^2 := by ring
  linarith

end RadialPower.TubeUniqueness
