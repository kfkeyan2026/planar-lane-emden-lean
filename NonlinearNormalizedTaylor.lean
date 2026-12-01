import NonlinearScalarTaylor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set
open scoped ContDiff
namespace RadialPower.Residual

/-- Actual finite-power profiles have uniform quadratic and Lipschitz
remainders on bounded perturbation intervals, including threshold crossings.
The derivative bounds are supplied by the proved profile decay theorem. -/
theorem uniform_normalized_nonlinear_remainder {k₀ k₁ m l u H₀ H₁:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hm : 2 < m)
    (hH₀:0≤H₀) (hH₁:0≤H₁) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀p κ s:ℝ,P≤p→κ∈Icc k₀ k₁→s∈Icc l u→
      2<p ∧ 2<κ*p ∧ ∀a:PowerSolution p (κ*p) s,∀r≥0,∀eV eU:ℝ,
      |eV|≤H₀→|eU|≤H₀→
      (∀dV dU:ℝ,|dV|≤H₁→|dU|≤H₁→
        |scalarNonlinearRemainder (powerSource p) (a.v r+eV) dV|+
          |scalarNonlinearRemainder (powerSource (κ*p)) (a.u r+eU) dU|≤
            C*(|dV|+|dU|)^2*(1+r)^(-m)) ∧
      (∀dV dU eV' eU':ℝ,|dV|≤H₁→|dU|≤H₁→|eV'|≤H₁→|eU'|≤H₁→
        |scalarNonlinearRemainder (powerSource p) (a.v r+eV) dV-
          scalarNonlinearRemainder (powerSource p) (a.v r+eV) eV'|+
        |scalarNonlinearRemainder (powerSource (κ*p)) (a.u r+eU) dU-
          scalarNonlinearRemainder (powerSource (κ*p)) (a.u r+eU) eU'|≤
            C*H₁*(|dV-eV'|+|dU-eU'|)*(1+r)^(-m)) := by
  obtain ⟨P,C,hP,hC,hmain⟩:=hJ.uniform_shifted_argument_decay hk₀ hm 2 (add_nonneg hH₀ hH₁)
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨_,_,hp2,hq2,hfp,hfq,hdec⟩:=hmain p κ s hp hκ hs
  refine ⟨by simpa using hp2,by simpa using hq2,?_⟩
  intro a r hr eV eU heV heU
  have hpf:Differentiable ℝ (powerSource p) := hfp.differentiable (by norm_num)
  have hqf:Differentiable ℝ (powerSource (κ*p)) := hfq.differentiable (by norm_num)
  have hpdf:Differentiable ℝ (deriv (powerSource p)) := by
    simpa only [iteratedDeriv_one] using hfp.differentiable_iteratedDeriv 1 (by norm_num)
  have hqdf:Differentiable ℝ (deriv (powerSource (κ*p))) := by
    simpa only [iteratedDeriv_one] using hfq.differentiable_iteratedDeriv 1 (by norm_num)
  let D:=C*(1+r)^(-m)
  have ht:0≤(1+r)^(-m) := Real.rpow_nonneg (by linarith) _
  have hD:0≤D := mul_nonneg hC.le ht
  have hsecondV:∀x:ℝ,|x|≤H₁→|deriv (deriv (powerSource p)) ((a.v r+eV)+x)|≤D := by
    intro x hx
    have hh:=hdec a 2 le_rfl r hr (eV+x) 0
      ((abs_add_le _ _).trans (add_le_add heV hx)) (by simpa using add_nonneg hH₀ hH₁)
    have hsingle:|iteratedDeriv 2 (powerSource p) (a.v r+(eV+x))|≤D :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans hh
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero,add_assoc] using hsingle
  have hsecondU:∀x:ℝ,|x|≤H₁→|deriv (deriv (powerSource (κ*p))) ((a.u r+eU)+x)|≤D := by
    intro x hx
    have hh:=hdec a 2 le_rfl r hr 0 (eU+x)
      (by simpa using add_nonneg hH₀ hH₁) ((abs_add_le _ _).trans (add_le_add heU hx))
    have hsingle:|iteratedDeriv 2 (powerSource (κ*p)) (a.u r+(eU+x))|≤D :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans hh
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero,add_assoc] using hsingle
  constructor
  · intro dV dU hdV hdU
    have hv:=scalar_nonlinear_remainder_quadratic hH₁ hD hpf hpdf hsecondV hdV
    have hu:=scalar_nonlinear_remainder_quadratic hH₁ hD hqf hqdf hsecondU hdU
    calc
      _ ≤ D*|dV|^2+D*|dU|^2 := add_le_add hv hu
      _ ≤ D*(|dV|+|dU|)^2 := by
        nlinarith [mul_nonneg hD (mul_nonneg (abs_nonneg dV) (abs_nonneg dU))]
      _ = _ := by dsimp [D]; ring
  · intro dV dU eV' eU' hdV hdU heV' heU'
    have hv:=scalar_nonlinear_remainder_lipschitz hH₁ hD hpf hpdf hsecondV hdV heV'
    have hu:=scalar_nonlinear_remainder_lipschitz hH₁ hD hqf hqdf hsecondU hdU heU'
    calc
      _ ≤ D*H₁*|dV-eV'|+D*H₁*|dU-eU'| := add_le_add hv hu
      _ = _ := by dsimp [D]; ring

end RadialPower.Residual
