import FiniteExpansionArgumentJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem parameterPower_argument_contDiff (N : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hN : (N:ℝ)*ρ < 1) : ContDiff ℝ N (parameterPower ρ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have hc := parameterPower_contDiffAt_positive N (x := (ρ,z)) hρ
    ((lt_div_iff₀ hρ).mpr hN)
  exact hc.comp (f := fun t : ℝ => (ρ,t)) z (contDiffAt_const.prodMk contDiffAt_id)

theorem powerSource_argument_contDiff (N : ℕ) {p : ℝ}
    (hp : 0 < p) (hN : (N:ℝ) < p) : ContDiff ℝ N (powerSource p) := by
  have hNp : (N:ℝ)*(1/p) < 1 := by
    rw [mul_one_div]
    exact (div_lt_one hp).mpr hN
  have hc := parameterPower_argument_contDiff N (one_div_pos.mpr hp) hNp
  have he : parameterPower (1/p)=powerSource p := by
    funext z
    simpa only [one_div_one_div] using parameterPower_eq_source (one_div_pos.mpr hp) z
  rwa [he] at hc

theorem parameterPower_argument_iteratedDeriv_zero_after_threshold (n : ℕ) {ρ z : ℝ}
    (hρ : 0 < ρ) (hn : (n:ℝ)*ρ < 1) (hz : 1+ρ*z ≤ 0) :
    iteratedDeriv n (parameterPower ρ) z=0 := by
  rw [parameterPower_argument_iteratedDeriv n hρ hn]
  rw [iteratedFDerivWithin_eq_iteratedFDeriv parameter_halfplane_uniqueDiff
    (parameterPower_contDiffAt_positive n (x := (ρ,z)) hρ ((lt_div_iff₀ hρ).mpr hn)) hρ.le]
  rcases eq_or_lt_of_le hz with he | he
  · rw [parameterPower_iteratedFDeriv_threshold n hρ ((lt_div_iff₀ hρ).mpr hn) he]
    rfl
  · rw [parameterPower_iteratedFDeriv_negative n hρ he]
    rfl

end RadialPower

#print axioms RadialPower.parameterPower_argument_contDiff
#print axioms RadialPower.powerSource_argument_contDiff
#print axioms RadialPower.parameterPower_argument_iteratedDeriv_zero_after_threshold
