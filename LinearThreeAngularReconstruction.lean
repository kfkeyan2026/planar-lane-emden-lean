import LinearActualFourierReconstruction
import LinearActualZeroMode

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- If all genuine higher angular coefficients vanish, Fourier reconstruction
is exactly its three real modes, with the correct imaginary sign and factor two. -/
theorem actual_three_angular_reconstruction {f : ℂ → ℝ} (hf : Continuous f)
    (r : ℝ)
    (hhigh : ∀ k : ℤ, 4 ≤ (k:ℝ)^2 →
      angularRealProfile f k r=0 ∧ angularImagProfile f k r=0) :
    ∀ a : AddCircle (1:ℝ), f (r • fourier (T:=1) 1 a) =
      angularRealProfile f 0 r +
      2*angularRealProfile f 1 r*(fourier (T:=1) 1 a).re -
      2*angularImagProfile f 1 r*(fourier (T:=1) 1 a).im := by
  let S : Finset ℤ := {-1,0,1}
  have hz (k : ℤ) (hk : k ∉ S) : fourierCoeff (angularCircleTrace f hf r) k=0 := by
    have hk' : k ≤ -2 ∨ 2 ≤ k := by simp only [S,Finset.mem_insert,Finset.mem_singleton] at hk; omega
    have hsq : 4 ≤ (k:ℝ)^2 := by
      rcases hk' with hk'|hk'
      · have he : (k:ℝ) ≤ -2 := by exact_mod_cast hk'
        nlinarith
      · have he : (2:ℝ) ≤ k := by exact_mod_cast hk'
        nlinarith
    apply Complex.ext
    · simpa using (actual_angular_profiles_fourierCoeff hf k r).1.symm.trans (hhigh k hsq).1
    · simpa using (actual_angular_profiles_fourierCoeff hf k r).2.symm.trans (hhigh k hsq).2
  have hs : Summable (fourierCoeff (angularCircleTrace f hf r)) := summable_of_ne_finset_zero hz
  intro a
  have hp := has_pointwise_sum_fourier_series_of_summable hs a
  have hfin : HasSum (fun k : ℤ => fourierCoeff (angularCircleTrace f hf r) k • fourier k a)
      (∑ k ∈ S, fourierCoeff (angularCircleTrace f hf r) k • fourier k a) :=
    hasSum_sum_of_ne_finset_zero (fun k hk => by rw [hz k hk,zero_smul])
  have he := congrArg Complex.re (hp.unique hfin)
  have hsum (F : ℤ → ℂ) : (∑ k ∈ S, F k) = F (-1)+(F 0+F 1) := by
    dsimp only [S]
    rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  rw [hsum] at he
  change f (r • fourier (T:=1) 1 a) = _ at he
  simp only [smul_eq_mul,Complex.add_re,Complex.mul_re,
    fourier_neg,fourier_zero,Complex.conj_re,Complex.conj_im,mul_one] at he
  rw [←(actual_angular_profiles_fourierCoeff hf (-1) r).1,
    ←(actual_angular_profiles_fourierCoeff hf (-1) r).2,
    ←(actual_angular_profiles_fourierCoeff hf 0 r).1,
    ←(actual_angular_profiles_fourierCoeff hf 1 r).1,
    ←(actual_angular_profiles_fourierCoeff hf 1 r).2] at he
  rw [(actual_profiles_negative_frequency f 1 r).1,
    (actual_profiles_negative_frequency f 1 r).2] at he
  linarith

end RadialPower.LinearInverse
