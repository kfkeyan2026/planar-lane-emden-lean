import FiniteExpansionEvenTaylor
import FiniteExpansionRatioBranch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem central_derivative_locally_even {F : ℝ×ℝ → E}
    (he : (fun z : ℝ×ℝ => F (-z.1,z.2)) =ᶠ[𝓝 0] F) :
    (fun t => deriv (fun τ => F (-t,τ)) 0) =ᶠ[𝓝 0]
      (fun t => deriv (fun τ => F (t,τ)) 0) := by
  have hz : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) := by
    exact continuousAt_id.prodMk continuousAt_const
  filter_upwards [hz.eventually (eventually_eventually_nhds.mpr he)] with t ht
  have hτ : Tendsto (fun τ : ℝ => (t,τ)) (𝓝 0) (𝓝 (t,0)) :=
    continuousAt_const.prodMk continuousAt_id
  have heq : (fun τ => F (-t,τ)) =ᶠ[𝓝 0] (fun τ => F (t,τ)) := hτ.eventually ht
  exact heq.deriv_eq

theorem central_derivative_contDiffAt {F : ℝ×ℝ → E} (N : ℕ)
    (hf : ContDiffAt ℝ (N+1) F 0) :
    ContDiffAt ℝ N (fun t => deriv (fun τ => F (t,τ)) 0) 0 := by
  have hf' : ContDiffAt ℝ (N+1) (Function.uncurry (fun t τ => F (t,τ)))
      (0,(fun _ : ℝ => (0:ℝ)) 0) := hf
  have hd : ContDiffAt ℝ N (fun t => fderiv ℝ (fun τ => F (t,τ)) 0) 0 :=
    hf'.fderiv (contDiffAt_const (c := (0:ℝ))) (by simp)
  exact hd.clm_apply contDiffAt_const

end RadialPower

namespace RadialShooting

def Solution.ratioBranchCoefficient {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ : ℝ) : ComplexProfilePair :=
  (1/2:ℝ) • iteratedDeriv 2 (fun t => sol.ratioSquaredBranch hs κ (t,0)) 0

def Solution.ratioCentralDerivative {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ t : ℝ) : ComplexProfilePair :=
  deriv (fun τ => sol.ratioSquaredBranch hs κ (t,τ)) 0

def Solution.ratioCentralCoefficient {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ : ℝ) : ComplexProfilePair :=
  (1/2:ℝ) • iteratedDeriv 2 (sol.ratioCentralDerivative hs κ) 0

theorem Solution.ratioBranch_quadratic_remainder {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ρ ∈ Icc 0 δ,
      ‖sol.ratioSquaredBranch hs κ (Real.sqrt ρ,0)-ρ • sol.ratioBranchCoefficient hs κ‖ ≤ C*ρ^2 := by
  have hc : ContDiffAt ℝ 4 (fun t => sol.ratioSquaredBranch hs κ (t,0)) 0 :=
    (sol.ratioSquaredBranch_contDiffAt hs 4 κ).comp
      (f := fun t : ℝ => (t,(0:ℝ))) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hz : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    continuousAt_id.prodMk continuousAt_const
  have he := hz.eventually (sol.ratioSquaredBranch_even hs κ)
  obtain ⟨δ,C,hδ,hC,hb⟩ := RadialPower.locally_even_sqrt_quadratic_remainder hc he
  refine ⟨δ,C,hδ,hC,?_⟩
  intro ρ hρ
  have hz : sol.ratioSquaredBranch hs κ ((0:ℝ),0)=0 := sol.ratioSquaredBranch_zero hs κ
  simpa only [Solution.ratioBranchCoefficient,hz,sub_zero] using hb ρ hρ

theorem Solution.ratioCentralDerivative_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (N : ℕ) (κ : ℝ) :
    ContDiffAt ℝ N (sol.ratioCentralDerivative hs κ) 0 :=
  RadialPower.central_derivative_contDiffAt N (sol.ratioSquaredBranch_contDiffAt hs (N+1) κ)

theorem Solution.ratioCentralDerivative_even {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    (fun t => sol.ratioCentralDerivative hs κ (-t)) =ᶠ[𝓝 0]
      sol.ratioCentralDerivative hs κ :=
  RadialPower.central_derivative_locally_even (sol.ratioSquaredBranch_even hs κ)

theorem Solution.ratioCentral_quadratic_remainder {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ρ ∈ Icc 0 δ,
      ‖sol.ratioCentralDerivative hs κ (Real.sqrt ρ)-sol.ratioCentralDerivative hs κ 0-
        ρ • sol.ratioCentralCoefficient hs κ‖ ≤ C*ρ^2 :=
  RadialPower.locally_even_sqrt_quadratic_remainder
    (sol.ratioCentralDerivative_contDiffAt hs 4 κ) (sol.ratioCentralDerivative_even hs κ)

end RadialShooting

#print axioms RadialPower.central_derivative_locally_even
#print axioms RadialPower.central_derivative_contDiffAt
#print axioms RadialShooting.Solution.ratioBranch_quadratic_remainder
#print axioms RadialShooting.Solution.ratioCentral_quadratic_remainder
