import LinearActualAngularODE
import RadialNondegeneracy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem actual_imag_zero_frequency (f : ℂ → ℝ) (r : ℝ) : angularImagProfile f 0 r=0 := by
  simp [angularImagProfile,rayAngularAverage]

/-- The actual zeroth angular average of a bounded entire solution is the
verified genuine dilation mode of the constructed entire family. -/
theorem actual_zero_angular_classification {s : ℝ}
    (hs : s ∈ finiteMassParameters globalSolution) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hPDEf : ∀ z : ℂ, -Laplacian.laplacian f z = Real.exp ((globalSolution s).v ‖z‖)*g z)
    (hPDEg : ∀ z : ℂ, -Laplacian.laplacian g z = Real.exp ((globalSolution s).u ‖z‖)*f z)
    (hbound : ∃ M : ℝ, ∀ z : ℂ, |f z| ≤ M ∧ |g z| ≤ M) :
    ∃ c : ℝ, ∀ r ≥ 0,
      angularRealProfile f 0 r = c*(2+r*deriv (globalSolution s).u r) ∧
      angularRealProfile g 0 r = c*(2+r*deriv (globalSolution s).v r) := by
  have hm := entire_PDE_real_angular_mode (globalSolution s) hf hg hPDEf hPDEg 0
  obtain ⟨M,hM⟩ := hbound
  apply classical_radial_nondegeneracy hs (angularRealProfile f 0) (angularRealProfile g 0)
    (fun r _ => (actual_angular_profiles_C2 hf 0).1.contDiffAt)
    (fun r _ => (actual_angular_profiles_C2 hg 0).1.contDiffAt)
  · intro r hr
    have h := hm.equation_phi r hr
    norm_num only [Int.cast_zero,zero_pow (by norm_num : 2≠0),zero_mul,zero_div,add_zero] at h
    linarith
  · intro r hr
    have h := hm.equation_psi r hr
    norm_num only [Int.cast_zero,zero_pow (by norm_num : 2≠0),zero_mul,zero_div,add_zero] at h
    linarith
  · exact ⟨M,fun r _ => ⟨(actual_angular_profiles_bounded hf.continuous (fun z => (hM z).1) 0 r).1,
      (actual_angular_profiles_bounded hg.continuous (fun z => (hM z).2) 0 r).1⟩⟩

/-- Negative frequencies contain no additional real modes; this is the
actual Fourier conjugation symmetry, including its sign on imaginary parts. -/
theorem actual_profiles_negative_frequency (f : ℂ → ℝ) (k : ℤ) (r : ℝ) :
    angularRealProfile f (-k) r = angularRealProfile f k r ∧
    angularImagProfile f (-k) r = -angularImagProfile f k r := by
  constructor
  · simp only [angularRealProfile,rayAngularAverage,neg_neg,fourier_neg,Complex.conj_re]
  · simp only [angularImagProfile,rayAngularAverage,neg_neg,fourier_neg,Complex.conj_im,mul_neg,
      integral_neg,neg_neg]

end RadialPower.LinearInverse
