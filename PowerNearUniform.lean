import PowerNearExponential
import PowerParameterInterior
import Mathlib.Analysis.Calculus.TangentCone.Prod

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem parameter_halfplane_uniqueDiff : UniqueDiffOn ℝ {p : ℝ×ℝ | 0 ≤ p.1} := by
  have he : {p : ℝ×ℝ | 0 ≤ p.1} = Ici 0 ×ˢ (univ : Set ℝ) := by ext p; simp
  rw [he]
  exact (uniqueDiffOn_Ici (0:ℝ)).prod uniqueDiffOn_univ

theorem parameterPower_iteratedWithin_eq_extension (n : ℕ) {p : ℝ×ℝ}
    (hr : 0 ≤ p.1) (ha : 0 < 1+p.1*p.2) :
    iteratedFDerivWithin ℝ n (fun q : ℝ×ℝ => parameterPower q.1 q.2)
      {q | 0 ≤ q.1} p = iteratedFDeriv ℝ n parameterPowerExtension p := by
  rw [(parameterPower_eventually_extension_of_pos ha).iteratedFDerivWithin_eq
    (parameterPower_logQuotient hr ha) n]
  exact iteratedFDerivWithin_eq_iteratedFDeriv parameter_halfplane_uniqueDiff
    (parameterPowerExtension_analytic_of_pos ha).contDiffAt hr

theorem one_add_abs_pow_bound (z : ℝ) (M : ℕ) :
    (1+|z|)^M ≤ 2^M * (1+|z|^M) := by
  have h : 1+|z| ≤ 2*max 1 |z| := by
    linarith [le_max_left (1:ℝ) |z|, le_max_right (1:ℝ) |z|]
  calc
    _ ≤ (2*max 1 |z|)^M := pow_le_pow_left₀ (by positivity) h M
    _ = 2^M * (max 1 |z|)^M := mul_pow _ _ _
    _ ≤ 2^M * (1+|z|^M) := by
      gcongr
      by_cases hz : |z| ≤ 1
      · rw [max_eq_left hz, one_pow]
        have hp : 0 ≤ |z|^M := pow_nonneg (abs_nonneg _) _
        linarith
      · rw [max_eq_right (le_of_not_ge hz)]
        linarith

theorem parameterPower_near_uniform_bound (N : ℕ) (C₀ ζ : ℝ) (hζ : 0 ≤ ζ) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 < C ∧ ∀ n ≤ N, ∀ ρ z : ℝ,
      0 ≤ ρ → ρ ≤ ρ₀ → z ≤ C₀ → -1/2 ≤ ρ*z →
      ‖iteratedFDerivWithin ℝ n (fun p : ℝ×ℝ => parameterPower p.1 p.2)
        {p | 0 ≤ p.1} (ρ,z)‖ ≤
      C * (1+|z|^(N*(2*N+1))) * Real.exp ((1-ζ)*z) := by
  obtain ⟨B, hB, hb⟩ := near_exponential_jet_bound N
  let M := N*(2*N+1)
  let R := 1/(2*(1+|C₀|))
  let C := B * 2^M * Real.exp (ζ*max C₀ 0)
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨R,C,hR,hC,?_⟩
  intro n hn ρ z hρ hρR hz hnear
  have habs : 0 ≤ |C₀| := abs_nonneg _
  have hscale : ρ*(2*(1+|C₀|)) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 2*(1+|C₀|))).mp hρR
  have hρ1 : ρ ≤ 1 := by nlinarith [mul_nonneg hρ habs]
  have hproduct : ρ*z ≤ 1/2 := by
    have hz' : z ≤ |C₀| := hz.trans (le_abs_self _)
    have hm := mul_le_mul_of_nonneg_left hz' hρ
    nlinarith
  have ht : ρ*z ∈ Icc (-1/2:ℝ) (1/2) := ⟨hnear,hproduct⟩
  have ha : 0 < 1+ρ*z := by linarith
  have hh := hb n hn (ρ,z) (by simpa only [abs_of_nonneg hρ] using hρ1) ht
  have he : Real.exp (powerLogExponent (ρ,z)) ≤ Real.exp z := by
    change Real.exp (z*logQuotient (ρ*z)) ≤ Real.exp z
    rw [← parameterPower_logQuotient hρ ha]
    exact parameterPower_le_exp hρ z
  have hex : Real.exp z ≤ Real.exp (ζ*max C₀ 0) * Real.exp ((1-ζ)*z) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left (hz.trans (le_max_left C₀ 0)) hζ
    nlinarith
  rw [parameterPower_iteratedWithin_eq_extension n hρ ha]
  calc
    _ ≤ B*(1+|z|)^M*Real.exp (powerLogExponent (ρ,z)) := hh
    _ ≤ B*(2^M*(1+|z|^M))*(Real.exp (ζ*max C₀ 0)*Real.exp ((1-ζ)*z)) := by
      gcongr
      · exact one_add_abs_pow_bound z M
      · exact he.trans hex
    _ = C*(1+|z|^M)*Real.exp ((1-ζ)*z) := by dsimp [C]; ring

end RadialPower

#print axioms RadialPower.parameter_halfplane_uniqueDiff
#print axioms RadialPower.parameterPower_iteratedWithin_eq_extension
#print axioms RadialPower.one_add_abs_pow_bound
#print axioms RadialPower.parameterPower_near_uniform_bound
