import RadialKernelBounded

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace RadialShooting

/-- Full manuscript Proposition 2.7 for the constructed global shooting family.
The linearized parameter solution is derived internally, not assumed as data. -/
theorem manuscript_radial_nondegeneracy {s : ℝ}
    (hs : s ∈ finiteMassParameters globalSolution)
    (F : RadialKernelSolution (globalSolution s))
    (hb : ∃ M : ℝ, ∀ r ≥ 0, |F.phi r| ≤ M ∧ |F.psi r| ≤ M) :
    ∃ c : ℝ, ∀ r ≥ 0,
      F.phi r = c*(2+r*deriv (globalSolution s).u r) ∧
      F.psi r = c*(2+r*deriv (globalSolution s).v r) := by
  obtain ⟨c,hc⟩ := F.bounded_is_dilation (actualLinearizedSolution globalSolution s) hs hb
  refine ⟨c,?_⟩
  intro r hr
  have hh := hc r hr
  rw [(globalSolution s).equation_u.slope_eq_deriv hr,
    (globalSolution s).equation_v.slope_eq_deriv hr] at hh
  exact hh

/-- An explicit bridge from classical C2 radial functions and the two displayed
linearized ODEs to the regular-solution interface. -/
def RadialKernelSolution.ofClassical {s : ℝ} (sol : Solution s) (phi psi : ℝ → ℝ)
    (hphi : ∀ r ≥ 0, ContDiffAt ℝ 2 phi r) (hpsi : ∀ r ≥ 0, ContDiffAt ℝ 2 psi r)
    (hp : ∀ r > 0, -(deriv (deriv phi) r+deriv phi r/r)=Real.exp (sol.v r)*psi r)
    (hq : ∀ r > 0, -(deriv (deriv psi) r+deriv psi r/r)=Real.exp (sol.u r)*phi r) :
    RadialKernelSolution sol where
  phi := phi
  psi := psi
  dphi := deriv phi
  dpsi := deriv psi
  equation_phi := regularEquation_of_classical hphi
    ((Real.continuous_exp.comp_continuousOn sol.equation_v.continuous).neg.mul
      (fun r hr => (hpsi r hr).continuousAt.continuousWithinAt))
    (fun r hr => by linarith [hp r hr])
  equation_psi := regularEquation_of_classical hpsi
    ((Real.continuous_exp.comp_continuousOn sol.equation_u.continuous).neg.mul
      (fun r hr => (hphi r hr).continuousAt.continuousWithinAt))
    (fun r hr => by linarith [hq r hr])

theorem classical_radial_nondegeneracy {s : ℝ}
    (hs : s ∈ finiteMassParameters globalSolution) (phi psi : ℝ → ℝ)
    (hphi : ∀ r ≥ 0, ContDiffAt ℝ 2 phi r) (hpsi : ∀ r ≥ 0, ContDiffAt ℝ 2 psi r)
    (hp : ∀ r > 0, -(deriv (deriv phi) r+deriv phi r/r)=Real.exp ((globalSolution s).v r)*psi r)
    (hq : ∀ r > 0, -(deriv (deriv psi) r+deriv psi r/r)=Real.exp ((globalSolution s).u r)*phi r)
    (hb : ∃ M : ℝ, ∀ r ≥ 0, |phi r| ≤ M ∧ |psi r| ≤ M) :
    ∃ c : ℝ, ∀ r ≥ 0,
      phi r=c*(2+r*deriv (globalSolution s).u r) ∧
      psi r=c*(2+r*deriv (globalSolution s).v r) :=
  manuscript_radial_nondegeneracy hs
    (RadialKernelSolution.ofClassical (globalSolution s) phi psi hphi hpsi hp hq) hb

end RadialShooting

#print axioms RadialShooting.manuscript_radial_nondegeneracy
#print axioms RadialShooting.RadialKernelSolution.ofClassical
#print axioms RadialShooting.classical_radial_nondegeneracy
