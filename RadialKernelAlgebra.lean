import RadialDilationKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

structure RadialKernelSolution {s : ℝ} (sol : Solution s) where
  phi : ℝ → ℝ
  psi : ℝ → ℝ
  dphi : ℝ → ℝ
  dpsi : ℝ → ℝ
  equation_phi : RegularEquation phi dphi (fun r => -Real.exp (sol.v r)*psi r)
  equation_psi : RegularEquation psi dpsi (fun r => -Real.exp (sol.u r)*phi r)

def RadialKernelSolution.sub {s : ℝ} {sol : Solution s}
    (F G : RadialKernelSolution sol) : RadialKernelSolution sol where
  phi := fun r => F.phi r-G.phi r
  psi := fun r => F.psi r-G.psi r
  dphi := fun r => F.dphi r-G.dphi r
  dpsi := fun r => F.dpsi r-G.dpsi r
  equation_phi := (F.equation_phi.sub G.equation_phi).congr_source (by intro r _; ring)
  equation_psi := (F.equation_psi.sub G.equation_psi).congr_source (by intro r _; ring)

def RadialKernelSolution.const_mul {s : ℝ} {sol : Solution s}
    (F : RadialKernelSolution sol) (c : ℝ) : RadialKernelSolution sol where
  phi := fun r => c*F.phi r
  psi := fun r => c*F.psi r
  dphi := fun r => c*F.dphi r
  dpsi := fun r => c*F.dpsi r
  equation_phi := (F.equation_phi.const_mul c).congr_source (by intro r _; ring)
  equation_psi := (F.equation_psi.const_mul c).congr_source (by intro r _; ring)

def dilationKernel {s : ℝ} (sol : Solution s) : RadialKernelSolution sol where
  phi := dilationU sol
  psi := dilationV sol
  dphi := dilationDU sol
  dpsi := dilationDV sol
  equation_phi := (dilation_equation sol).1
  equation_psi := (dilation_equation sol).2

def variationKernel {s : ℝ} {sol : Solution s} (L : LinearizedSolution sol) :
    RadialKernelSolution sol where
  phi := L.P
  psi := fun r => -L.Q r
  dphi := L.dP
  dpsi := fun r => -L.dQ r
  equation_phi := L.equation_P.congr_source (by intro r _; ring)
  equation_psi := L.equation_Q.neg.congr_source (by intro r _; ring)

theorem RadialKernelSolution.zero_initial {s : ℝ} {sol : Solution s}
    (F : RadialKernelSolution sol) (hphi : F.phi 0=0) (hpsi : F.psi 0=0) :
    ∀ r ≥ 0, F.phi r=0 ∧ F.psi r=0 := by
  intro r hr
  have hh := pair_difference_bound F.equation_phi F.equation_psi
    (C := 1+Real.exp s) (by positivity) hr (fun t ht => ?_)
  · rw [hphi,hpsi,abs_zero,add_zero,zero_mul] at hh
    have h1 := abs_nonneg (F.phi r)
    have h2 := abs_nonneg (F.psi r)
    exact ⟨abs_eq_zero.mp (by linarith),abs_eq_zero.mp (by linarith)⟩
  · have hV : Real.exp (sol.v t) ≤ 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr
        ((sol.decrease_and_tendsto.2.2.1 t ht).2)
    have hU := Real.exp_le_exp.mpr ((sol.decrease_and_tendsto.2.2.1 t ht).1)
    simp only [abs_mul,abs_neg,abs_of_pos (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right hV (abs_nonneg (F.psi t)),
      mul_le_mul_of_nonneg_right hU (abs_nonneg (F.phi t)),
      mul_nonneg (Real.exp_pos s).le (abs_nonneg (F.psi t)),abs_nonneg (F.phi t)]

theorem RadialKernelSolution.representation {s : ℝ} {sol : Solution s}
    (F : RadialKernelSolution sol) (L : LinearizedSolution sol) :
    ∀ r ≥ 0,
      F.phi r = (F.psi 0/2)*dilationU sol r+(F.phi 0-F.psi 0)*L.P r ∧
      F.psi r = (F.psi 0/2)*dilationV sol r-(F.phi 0-F.psi 0)*L.Q r := by
  let H := (F.sub ((dilationKernel sol).const_mul (F.psi 0/2))).sub
    ((variationKernel L).const_mul (F.phi 0-F.psi 0))
  have hphi : H.phi 0=0 := by
    dsimp [H,RadialKernelSolution.sub,RadialKernelSolution.const_mul,dilationKernel,
      variationKernel,dilationU,evenRadialMass,radialMass]
    simp only [abs_zero,intervalIntegral.integral_same,sub_zero,L.initial_P]
    ring
  have hpsi : H.psi 0=0 := by
    dsimp [H,RadialKernelSolution.sub,RadialKernelSolution.const_mul,dilationKernel,
      variationKernel,dilationV,evenRadialMass,radialMass]
    simp only [abs_zero,intervalIntegral.integral_same,sub_zero,L.initial_Q]
    ring
  intro r hr
  have hh := H.zero_initial hphi hpsi r hr
  dsimp [H,RadialKernelSolution.sub,RadialKernelSolution.const_mul,dilationKernel,
    variationKernel] at hh
  constructor <;> linarith [hh.1,hh.2]

end RadialShooting

#print axioms RadialShooting.RadialKernelSolution.sub
#print axioms RadialShooting.RadialKernelSolution.const_mul
#print axioms RadialShooting.dilationKernel
#print axioms RadialShooting.variationKernel
#print axioms RadialShooting.RadialKernelSolution.zero_initial
#print axioms RadialShooting.RadialKernelSolution.representation
