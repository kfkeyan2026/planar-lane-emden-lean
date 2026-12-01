import FineScalesAmplitudeExpansion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarArxiv.Construction
open RadialPower RadialPower.ProjectedLinear RadialPower.ProjectionCell

/-- The actual exact prefactors have the manuscript's leading logarithmic
peak correction; the remaining error is uniformly of order 1/p. -/
theorem actual_amplitudes_leading_log_peak {k₀ k₁ H : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hH : 0 ≤ H) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → |ell| ≤ H →
      2 ≤ p ∧ 2 ≤ κ*p ∧
      |amplitudeU p (κ*p) (p*concentrationRate κ+ell) -
        Real.exp (1/(1+κ))*(1-Real.log p/(κ*p))| +
      |amplitudeV p (κ*p) (p*concentrationRate κ+ell) -
        Real.exp (κ/(1+κ))*(1-Real.log p/p)| ≤ C/p := by
  obtain ⟨P₀,C₀,hP₀,hC₀,hfirst⟩ := FineScales.actual_amplitude_first_order hk₀ hk hH
  let F : ℝ×ℝ → ℝ×ℝ := fun z =>
    (Real.exp (1/(1+z.1))*(2*concentrationRate z.1+2*z.2)/z.1,
      Real.exp (z.1/(1+z.1))*(-Real.log z.1+2*concentrationRate z.1/z.1+2*z.2))
  have hF : ContinuousOn F (Icc k₀ k₁ ×ˢ Icc (-H) H) := by
    intro z hz
    have hz0 : 0 < z.1 := hk₀.trans_le hz.1.1
    apply ContinuousAt.continuousWithinAt
    dsimp only [F,concentrationRate]
    fun_prop (disch := positivity)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  have hlog2 : Tendsto (fun p : ℝ => (1+Real.log p)^2/p) atTop (𝓝 0) := by
    have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hh := (h0.add (h1.const_mul 2)).add h2
    convert hh using 1 <;> simp only [pow_zero,pow_one,one_mul,add_zero,mul_zero]
    funext p
    ring
  obtain ⟨P₁,hP₁⟩ := eventually_atTop.mp (hlog2.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max P₀ P₁,C₀+2*(|B|+1),hP₀.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ ell hp hκ hell
  obtain ⟨hp2,hq2,happrox⟩ := hfirst p κ ell ((le_max_left _ _).trans hp) hκ hell
  have hp0 : 0 < p := by linarith
  have hκ0 : 0 < κ := hk₀.trans_le hκ.1
  have hf := (hB (κ,ell) ⟨hκ,abs_le.mp hell⟩).trans (le_abs_self B)
  change max |(F (κ,ell)).1| |(F (κ,ell)).2| ≤ |B| at hf
  have hfu : |(F (κ,ell)).1| ≤ |B| := (le_max_left _ _).trans hf
  have hfv : |(F (κ,ell)).2| ≤ |B| := (le_max_right _ _).trans hf
  have hsmall : (1+Real.log p)^2/p ≤ 1 := (hP₁ p ((le_max_right _ _).trans hp)).le
  have herr : C₀*(1+Real.log p)^2/p^2 ≤ C₀/p := by
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hC₀.le) hp0.le
    calc
      _ = (C₀*((1+Real.log p)^2/p))/p := by ring
      _ ≤ (C₀*1)/p := hh
      _ = C₀/p := by rw [mul_one]
  have hdu : Real.exp (1/(1+κ))*(1+(-Real.log p+2*concentrationRate κ+2*ell)/(κ*p)) -
      Real.exp (1/(1+κ))*(1-Real.log p/(κ*p)) = (F (κ,ell)).1/p := by
    dsimp only [F]
    field_simp [hp0.ne',hκ0.ne']
    ring
  have hdv : Real.exp (κ/(1+κ))*(1+(-Real.log p-Real.log κ+2*concentrationRate κ/κ+2*ell)/p) -
      Real.exp (κ/(1+κ))*(1-Real.log p/p) = (F (κ,ell)).2/p := by
    dsimp only [F]
    ring
  have hdiff :
      |Real.exp (1/(1+κ))*(1+(-Real.log p+2*concentrationRate κ+2*ell)/(κ*p)) -
        Real.exp (1/(1+κ))*(1-Real.log p/(κ*p))| +
      |Real.exp (κ/(1+κ))*(1+(-Real.log p-Real.log κ+2*concentrationRate κ/κ+2*ell)/p) -
        Real.exp (κ/(1+κ))*(1-Real.log p/p)| ≤ 2*|B|/p := by
    rw [hdu,hdv]
    calc
      _ = |(F (κ,ell)).1|/p+|(F (κ,ell)).2|/p := by
        simp only [abs_div,abs_of_pos hp0]
      _ ≤ |B|/p+|B|/p := add_le_add (div_le_div_of_nonneg_right hfu hp0.le)
        (div_le_div_of_nonneg_right hfv hp0.le)
      _ = _ := by ring
  refine ⟨hp2,hq2,?_⟩
  have hu := abs_sub_le (amplitudeU p (κ*p) (p*concentrationRate κ+ell))
    (Real.exp (1/(1+κ))*(1+(-Real.log p+2*concentrationRate κ+2*ell)/(κ*p)))
    (Real.exp (1/(1+κ))*(1-Real.log p/(κ*p)))
  have hv := abs_sub_le (amplitudeV p (κ*p) (p*concentrationRate κ+ell))
    (Real.exp (κ/(1+κ))*(1+(-Real.log p-Real.log κ+2*concentrationRate κ/κ+2*ell)/p))
    (Real.exp (κ/(1+κ))*(1-Real.log p/p))
  have hpos : 0 ≤ 2/p := by positivity
  have heq : (C₀+2*(|B|+1))/p=C₀/p+2*|B|/p+2/p := by ring
  rw [heq]
  linarith only [hu,hv,happrox,herr,hdiff,hpos]

end PlanarArxiv.Construction
