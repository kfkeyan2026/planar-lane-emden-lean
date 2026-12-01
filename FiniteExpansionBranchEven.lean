import FiniteExpansionSquaredBranch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

attribute [local instance 1001]
  NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

namespace RadialShooting

def flipSquaredFirst (z : SquaredBranchParameter) : SquaredBranchParameter :=
  ((-z.1.1,z.1.2),z.2)

def flipSquaredSecond (z : SquaredBranchParameter) : SquaredBranchParameter :=
  ((z.1.1,-z.1.2),z.2)

theorem flipSquaredFirst_continuous : Continuous flipSquaredFirst :=
  ((continuous_fst.fst.neg).prodMk continuous_fst.snd).prodMk continuous_snd

theorem flipSquaredSecond_continuous : Continuous flipSquaredSecond :=
  (continuous_fst.fst.prodMk continuous_fst.snd.neg).prodMk continuous_snd

theorem Solution.squaredBranch_even_first {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    ∀ᶠ z in 𝓝 (0:SquaredBranchParameter),
      sol.squaredBranch hs (flipSquaredFirst z)=sol.squaredBranch hs z := by
  have hc := (sol.squaredBranch_contDiffAt hs 0).continuousAt
  have ht : Tendsto (fun z => (flipSquaredFirst z,sol.squaredBranch hs z))
      (𝓝 0) (𝓝 (0:SquaredBranchParameter × ComplexProfilePair)) := by
    have hzero : flipSquaredFirst (0:SquaredBranchParameter)=0 := by ext <;> simp [flipSquaredFirst]
    convert! (flipSquaredFirst_continuous.continuousAt.prodMk hc).tendsto using 1
    rw [hzero,sol.squaredBranch_zero hs]
    rfl
  filter_upwards [sol.squaredBranch_equation hs,ht.eventually (sol.squaredBranch_local_unique hs)]
    with z hz hu
  apply hu.mp
  rw [flipSquaredFirst,squaredImplicitEquation_even_first]
  exact hz

theorem Solution.squaredBranch_even_second {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    ∀ᶠ z in 𝓝 (0:SquaredBranchParameter),
      sol.squaredBranch hs (flipSquaredSecond z)=sol.squaredBranch hs z := by
  have hc := (sol.squaredBranch_contDiffAt hs 0).continuousAt
  have ht : Tendsto (fun z => (flipSquaredSecond z,sol.squaredBranch hs z))
      (𝓝 0) (𝓝 (0:SquaredBranchParameter × ComplexProfilePair)) := by
    have hzero : flipSquaredSecond (0:SquaredBranchParameter)=0 := by ext <;> simp [flipSquaredSecond]
    convert! (flipSquaredSecond_continuous.continuousAt.prodMk hc).tendsto using 1
    rw [hzero,sol.squaredBranch_zero hs]
    rfl
  filter_upwards [sol.squaredBranch_equation hs,ht.eventually (sol.squaredBranch_local_unique hs)]
    with z hz hu
  apply hu.mp
  rw [flipSquaredSecond,squaredImplicitEquation_even_second]
  exact hz

theorem Solution.squaredBranch_even_both {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    ∀ᶠ z in 𝓝 (0:SquaredBranchParameter),
      sol.squaredBranch hs ((-z.1.1,-z.1.2),z.2)=sol.squaredBranch hs z := by
  have ht : Tendsto flipSquaredSecond (𝓝 (0:SquaredBranchParameter)) (𝓝 0) := by
    have hzero : flipSquaredSecond (0:SquaredBranchParameter)=0 := by ext <;> simp [flipSquaredSecond]
    simpa only [hzero] using flipSquaredSecond_continuous.tendsto 0
  filter_upwards [ht.eventually (sol.squaredBranch_even_first hs),
    sol.squaredBranch_even_second hs] with z hfirst hsecond
  exact hfirst.trans hsecond

end RadialShooting

#print axioms RadialShooting.Solution.squaredBranch_even_first
#print axioms RadialShooting.Solution.squaredBranch_even_second
#print axioms RadialShooting.Solution.squaredBranch_even_both
