import ReducedOuterCoefficientDerivative
import ReducedCanonicalOuterCoefficients

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open Matching ProjectionCell Geometric

/-- The literal normalized coefficients of the actual matched cells have
the canonical logarithmic value error and genuine O(1/p) first derivative
along every bounded actual matching curve. -/
theorem uniform_actual_outer_coefficient_C1
    {k₀ k₁ m l u E M:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hE:0≤E) (hM:0≤M) :
    ∃P C:ℝ,1<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p → κ∈Icc k₀ k₁ →
      ∀hp:1<p,∀hq:1<κ*p,∀n:ℕ,∀z:ℝ→Fin n→ℝ×ℝ,
      DifferentiableAt ℝ z 0 → (∀j,|(z 0 j).1|≤E ∧ |(z 0 j).2|≤E) →
      ‖deriv z 0‖≤M → ∀j:Fin n,
      let U:=fun t=>p*(2*Real.pi*amplitudeU p (κ*p) (p*concentrationRate κ+(z t j).1)*
        massA (matchedProfile p κ (z t j).2 hp hq)/(κ*p))
      let V:=fun t=>p*(2*Real.pi*amplitudeV p (κ*p) (p*concentrationRate κ+(z t j).1)*
        massB (matchedProfile p κ (z t j).2 hp hq)/p)
      HasDerivAt U (deriv U 0) 0 ∧ HasDerivAt V (deriv V 0) 0 ∧
      |U 0-canonicalOuterCoefficientU κ|+|V 0-canonicalOuterCoefficientV κ|≤C*(1+Real.log p)/p ∧
      |deriv U 0|+|deriv V 0|≤C/p := by
  obtain ⟨P₁,C₁,hP₁,hC₁,hder⟩ := uniform_normalized_outer_coefficient_derivative hJ hk₀ hk hE hM
  obtain ⟨P₂,C₂,_hP₂,hC₂,hval⟩ := actual_outer_coefficients_uniform_log_rate hJ hk₀ hk hE
  let C:=C₂+2*Real.pi*C₁
  refine ⟨max P₁ P₂,C,hP₁.trans_le (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro p κ hpP hκ hp hq n z hz hz0 hzD j U V
  obtain ⟨hu,hv,hbound⟩ := hder p κ ((le_max_left _ _).trans hpP) hκ n z hz hz0 hzD j
  let u:=fun t=>p*((amplitudeU p (κ*p) (p*concentrationRate κ+(z t j).1)/(κ*p))*
    (shiftedCoefficient p κ (z t j).2).1.1)
  let v:=fun t=>p*((amplitudeV p (κ*p) (p*concentrationRate κ+(z t j).1)/p)*
    (shiftedCoefficient p κ (z t j).2).1.2)
  have hU : U=fun t=>2*Real.pi*u t := by
    funext t
    have hs:=shiftedCoefficient_eq_actual p κ (z t j).2 hp hq
    dsimp only [U,u]
    rw [hs]
    change p*(2*Real.pi*amplitudeU p (κ*p) (p*concentrationRate κ+(z t j).1)*
      massA (matchedProfile p κ (z t j).2 hp hq)/(κ*p)) = _
    unfold matchedProfile
    ring
  have hV : V=fun t=>2*Real.pi*v t := by
    funext t
    have hs:=shiftedCoefficient_eq_actual p κ (z t j).2 hp hq
    dsimp only [V,v]
    rw [hs]
    change p*(2*Real.pi*amplitudeV p (κ*p) (p*concentrationRate κ+(z t j).1)*
      massB (matchedProfile p κ (z t j).2 hp hq)/p) = _
    unfold matchedProfile
    ring
  have hDu : HasDerivAt U (2*Real.pi*deriv u 0) 0 := by rw [hU]; exact hu.hasDerivAt.const_mul _
  have hDv : HasDerivAt V (2*Real.pi*deriv v 0) 0 := by rw [hV]; exact hv.hasDerivAt.const_mul _
  refine ⟨hDu.differentiableAt.hasDerivAt,hDv.differentiableAt.hasDerivAt,?_,?_⟩
  · have hh:=hval p κ (z 0 j).1 (z 0 j).2 ((le_max_right _ _).trans hpP) hκ (hz0 j).1 (hz0 j).2 hp hq
    exact hh.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [C]; exact le_add_of_nonneg_right (by positivity) : C₂≤C)
        (by linarith [Real.log_nonneg hp.le])) (zero_lt_one.trans hp).le)
  · simp only [hDu.deriv,hDv.deriv,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [←mul_add]
    have hh := mul_le_mul_of_nonneg_left hbound (by positivity : 0≤2*Real.pi)
    apply hh.trans
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by dsimp [C]; linarith) (zero_lt_one.trans hp).le

end RadialPower.ReducedEquations
