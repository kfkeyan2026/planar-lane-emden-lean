import LinearActualAngularODE
import LinearC2FirstMode
import RadialNondegeneracy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse

/-- Genuine bounded entire-plane solutions have only actual translation
profiles in the first real and imaginary angular frequencies. -/
theorem actual_first_angular_classification {s : ℝ} (sol : Solution s) (hfin : FiniteMass sol)
    {f g : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hPDEf : ∀ z : ℂ, -Laplacian.laplacian f z = Real.exp (sol.v ‖z‖)*g z)
    (hPDEg : ∀ z : ℂ, -Laplacian.laplacian g z = Real.exp (sol.u ‖z‖)*f z)
    (hbound : ∃ M : ℝ, ∀ z : ℂ, |f z| ≤ M) :
    ∃ c d : ℝ, ∀ r > 0,
      angularRealProfile f 1 r = c*entireTranslationU sol r ∧
      angularRealProfile g 1 r = c*entireTranslationV sol r ∧
      angularImagProfile f 1 r = d*entireTranslationU sol r ∧
      angularImagProfile g 1 r = d*entireTranslationV sol r := by
  obtain ⟨M,hM⟩ := hbound
  have hf0 := actual_angular_profiles_zero (f:=f) (by norm_num : (1:ℤ)≠0)
  have hg0 := actual_angular_profiles_zero (f:=g) (by norm_num : (1:ℤ)≠0)
  have hmR : EntireAngularMode sol 1 (angularRealProfile f 1) (angularRealProfile g 1) := by
    simpa using entire_PDE_real_angular_mode sol hf hg hPDEf hPDEg 1
  have hmI : EntireAngularMode sol 1 (angularImagProfile f 1) (angularImagProfile g 1) := by
    simpa using entire_PDE_imag_angular_mode sol hf hg hPDEf hPDEg 1
  obtain ⟨c,hc⟩ := bounded_C2_first_mode_classification sol hfin
    (actual_angular_profiles_C2 hf 1).1 (actual_angular_profiles_C2 hg 1).1
    hf0.1 hg0.1 hmR ⟨M,fun r _ => (actual_angular_profiles_bounded hf.continuous hM 1 r).1⟩
  obtain ⟨d,hd⟩ := bounded_C2_first_mode_classification sol hfin
    (actual_angular_profiles_C2 hf 1).2 (actual_angular_profiles_C2 hg 1).2
    hf0.2 hg0.2 hmI ⟨M,fun r _ => (actual_angular_profiles_bounded hf.continuous hM 1 r).2⟩
  exact ⟨c,d,fun r hr => ⟨(hc r hr).1,(hc r hr).2,(hd r hr).1,(hd r hr).2⟩⟩

end RadialPower.LinearInverse
