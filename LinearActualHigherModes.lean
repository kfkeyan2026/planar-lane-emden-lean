import LinearHigherModeOrigin
import LinearHigherModeInfinity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse

/-- Actual bounded C2 higher modes vanish, with both endpoint conditions
derived internally rather than supplied as hypotheses. -/
theorem bounded_C2_higher_mode_vanishes {s lam : ℝ} (sol : Solution s)
    (hfin : FiniteMass sol) {phi psi : ℝ → ℝ}
    (hphi : ContDiff ℝ 2 phi) (hpsi : ContDiff ℝ 2 psi)
    (hphi0 : phi 0=0) (hpsi0 : psi 0=0)
    (hm : EntireAngularMode sol lam phi psi) (hlam : 4 ≤ lam)
    (hb : ∃ M : ℝ, ∀ r ≥ 1, |phi r| ≤ M ∧ |psi r| ≤ M) :
    ∀ r ≥ 0, phi r=0 ∧ psi r=0 := by
  have hc := C2_higher_mode_origin sol hphi hpsi hphi0 hpsi0 hm (by linarith)
  have hi := bounded_higher_mode_infinity sol hfin hm hlam hb
  have hz := higher_angular_mode_vanishes sol hfin hm (by linarith) hc.1 hc.2 hi.1 hi.2
  intro r hr
  rcases eq_or_lt_of_le hr with he|he
  · subst r
    exact ⟨hphi0,hpsi0⟩
  · exact hz r he

/-- Every genuine higher Fourier coefficient of a bounded entire coupled
solution is zero. Actual plane regularity, PDE, and boundedness are the inputs. -/
theorem actual_higher_angular_vanishes {s : ℝ} (sol : Solution s) (hfin : FiniteMass sol)
    {f g : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hPDEf : ∀ z : ℂ, -Laplacian.laplacian f z = Real.exp (sol.v ‖z‖)*g z)
    (hPDEg : ∀ z : ℂ, -Laplacian.laplacian g z = Real.exp (sol.u ‖z‖)*f z)
    (hbound : ∃ M : ℝ, ∀ z : ℂ, |f z| ≤ M ∧ |g z| ≤ M)
    (k : ℤ) (hk : 4 ≤ (k:ℝ)^2) :
    ∀ r ≥ 0, angularRealProfile f k r=0 ∧ angularRealProfile g k r=0 ∧
      angularImagProfile f k r=0 ∧ angularImagProfile g k r=0 := by
  obtain ⟨M,hM⟩ := hbound
  have hk0 : k ≠ 0 := by intro he; subst k; norm_num at hk
  have hf0 := actual_angular_profiles_zero (f:=f) hk0
  have hg0 := actual_angular_profiles_zero (f:=g) hk0
  have hmR := entire_PDE_real_angular_mode sol hf hg hPDEf hPDEg k
  have hmI := entire_PDE_imag_angular_mode sol hf hg hPDEf hPDEg k
  have hr := bounded_C2_higher_mode_vanishes sol hfin
    (actual_angular_profiles_C2 hf k).1 (actual_angular_profiles_C2 hg k).1
    hf0.1 hg0.1 hmR hk
    ⟨M,fun r _ => ⟨(actual_angular_profiles_bounded hf.continuous (fun z => (hM z).1) k r).1,
      (actual_angular_profiles_bounded hg.continuous (fun z => (hM z).2) k r).1⟩⟩
  have hi := bounded_C2_higher_mode_vanishes sol hfin
    (actual_angular_profiles_C2 hf k).2 (actual_angular_profiles_C2 hg k).2
    hf0.2 hg0.2 hmI hk
    ⟨M,fun r _ => ⟨(actual_angular_profiles_bounded hf.continuous (fun z => (hM z).1) k r).2,
      (actual_angular_profiles_bounded hg.continuous (fun z => (hM z).2) k r).2⟩⟩
  exact fun r hrr => ⟨(hr r hrr).1,(hr r hrr).2,(hi r hrr).1,(hi r hrr).2⟩

end RadialPower.LinearInverse
