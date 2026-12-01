import FinitePowerTail

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower

theorem PowerSolution.classical_ivp {p q s : ℝ} (sol : PowerSolution p q s) :
    (∀ r > 0,
      -(deriv (deriv sol.u) r+deriv sol.u r/r)=powerSource p (sol.v r) ∧
      -(deriv (deriv sol.v) r+deriv sol.v r/r)=powerSource q (sol.u r)) ∧
    sol.u 0=s ∧ sol.v 0=0 ∧ deriv sol.u 0=0 ∧ deriv sol.v 0=0 := by
  refine ⟨?_,sol.initial_u,sol.initial_v,?_,?_⟩
  · intro r hr
    have hu := sol.equation_u.classical_equation hr
    have hv := sol.equation_v.classical_equation hr
    constructor <;> linarith
  · exact (sol.equation_u.derivative 0 le_rfl).deriv.trans sol.initial_du
  · exact (sol.equation_v.derivative 0 le_rfl).deriv.trans sol.initial_dv

/-- Full Lemma 2.10. The actual positive-part powers, global solution,
uniqueness, strict decrease, threshold crossings, integrable source moments,
positive slopes and exact logarithmic tails are all derived internally. -/
theorem manuscript_finite_global (p kappa s : ℝ)
    (hp : 1 < p) (hq : 1 < kappa*p) (hs : -(kappa*p)<s) :
    ∃ sol : PowerSolution p (kappa*p) s,
      (∀ other : PowerSolution p (kappa*p) s, ∀ r ≥ 0,
        sol.u r=other.u r ∧ sol.v r=other.v r) ∧
      (∀ r > 0,
        -(deriv (deriv sol.u) r+deriv sol.u r/r)=powerSource p (sol.v r) ∧
        -(deriv (deriv sol.v) r+deriv sol.v r/r)=powerSource (kappa*p) (sol.u r)) ∧
      sol.u 0=s ∧ sol.v 0=0 ∧ deriv sol.u 0=0 ∧ deriv sol.v 0=0 ∧
      StrictAntiOn sol.u (Ici 0) ∧ StrictAntiOn sol.v (Ici 0) ∧
      IntegrableOn (fun r => r*powerSource p (sol.v r)) (Ioi 0) ∧
      IntegrableOn (fun r => r*powerSource (kappa*p) (sol.u r)) (Ioi 0) ∧
      IntegrableOn (fun r => r*Real.log r*powerSource p (sol.v r)) (Ioi 0) ∧
      IntegrableOn (fun r => r*Real.log r*powerSource (kappa*p) (sol.u r)) (Ioi 0) ∧
      0 < massA sol ∧ 0 < massB sol ∧ ∃ R > 0, ∀ r ≥ R,
        sol.u r < -(kappa*p) ∧ sol.v r < -p ∧
        powerSource p (sol.v r)=0 ∧ powerSource (kappa*p) (sol.u r)=0 ∧
        sol.u r = -massA sol*Real.log r+tailC sol ∧
        sol.v r = -massB sol*Real.log r+tailD sol := by
  let sol := globalPowerSolution p (kappa*p) s hp hq
  have hi := sol.classical_ivp
  have hl := sol.strict_and_limits (lt_trans zero_lt_one hq) hs
  have ht := sol.exact_logarithmic_tail (lt_trans zero_lt_one hp) (lt_trans zero_lt_one hq) hs
  exact ⟨sol,fun other => power_solution_unique hp hq sol other,
    hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2,hl.1,hl.2.1,ht⟩

end RadialPower

#print axioms RadialPower.PowerSolution.classical_ivp
#print axioms RadialPower.manuscript_finite_global
