import FiniteExpansionRatioBranch
import FiniteExpansionEvenRootLocal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

def Solution.signedRatioParameterBranch {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (z : ℝ×(ℝ×ℝ)) : ComplexProfilePair :=
  sol.ratioSquaredBranch hs z.2.1 (z.1,z.2.2)

def Solution.reciprocalParameterBranch {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (z : ℝ×(ℝ×ℝ)) : ComplexProfilePair :=
  sol.signedRatioParameterBranch hs (Real.sqrt z.1,z.2)

theorem Solution.signedRatioParameterBranch_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (N : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ContDiffAt ℝ N (sol.signedRatioParameterBranch hs) (0,(κ,0)) := by
  have hh := (sol.ratioSquaredBranch_joint_contDiffAt hs N hκ).comp
    (f := fun z : ℝ×(ℝ×ℝ) => ((z.1,z.2.1),z.2.2)) (0,(κ,0))
    ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
  exact hh

theorem Solution.signedRatioParameterBranch_even {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    (fun z : ℝ×(ℝ×ℝ) => sol.signedRatioParameterBranch hs (-z.1,z.2)) =ᶠ[𝓝 (0,(κ,0))]
      sol.signedRatioParameterBranch hs := by
  let γ : ℝ×(ℝ×ℝ) → SquaredBranchParameter := fun z => ((z.1,z.1/Real.sqrt z.2.1),z.2.2)
  have hc : ContinuousAt γ (0,(κ,0)) := by
    exact ((squaredRatioCoordinate_contDiffAt 0 hκ).comp
      (f := fun z : ℝ×(ℝ×ℝ) => ((z.1,z.2.1),z.2.2)) (0,(κ,0))
      ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)).continuousAt
  have hzero : γ (0,(κ,0))=0 := by ext <;> simp [γ]
  have ht : Tendsto γ (𝓝 (0,(κ,0))) (𝓝 0) := by simpa only [hzero] using hc.tendsto
  filter_upwards [ht.eventually (sol.squaredBranch_even_both hs)] with z hz
  simpa only [Solution.signedRatioParameterBranch,Solution.ratioSquaredBranch,γ,neg_div] using hz

/-- All mixed right-parameter orders are obtained from the actual signed
branch. Every requested finite order may use its own parameter neighborhood. -/
theorem Solution.reciprocalParameterBranch_contDiffWithinAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ContDiffWithinAt ℝ N (sol.reciprocalParameterBranch hs)
      (Ici (0:ℝ) ×ˢ (univ:Set (ℝ×ℝ))) (0,(κ,0)) :=
  RadialPower.locally_even_sqrt_fst_contDiffWithinAt N
    (sol.signedRatioParameterBranch_contDiffAt hs (2*N) hκ)
    (sol.signedRatioParameterBranch_even hs hκ)

theorem Solution.reciprocalParameterBranch_contDiffWithinAt_infty {s : ℝ}
    (sol : Solution s) (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    ContDiffWithinAt ℝ ∞ (sol.reciprocalParameterBranch hs)
      (Ici (0:ℝ) ×ˢ (univ:Set (ℝ×ℝ))) (0,(κ,0)) :=
  RadialPower.locally_even_sqrt_fst_contDiffWithinAt_infty
    (fun N => sol.signedRatioParameterBranch_contDiffAt hs N hκ)
    (sol.signedRatioParameterBranch_even hs hκ)

end RadialShooting

#print axioms RadialShooting.Solution.reciprocalParameterBranch_contDiffWithinAt
#print axioms RadialShooting.Solution.reciprocalParameterBranch_contDiffWithinAt_infty
