import FiniteExpansionBranchEven
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

def squaredRatioCoordinate (z : (ℝ×ℝ)×ℝ) : SquaredBranchParameter :=
  ((z.1.1,z.1.1/Real.sqrt z.1.2),z.2)

theorem squaredRatioCoordinate_base (κ : ℝ) : squaredRatioCoordinate ((0,κ),0)=0 := by
  ext <;> simp [squaredRatioCoordinate]

theorem squaredRatioCoordinate_contDiffAt (N : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ContDiffAt ℝ N squaredRatioCoordinate ((0,κ),0) := by
  have ht : ContDiffAt ℝ N (fun z : (ℝ×ℝ)×ℝ => z.1.1) ((0,κ),0) :=
    contDiffAt_fst.fst
  have hk : ContDiffAt ℝ N (fun z : (ℝ×ℝ)×ℝ => z.1.2) ((0,κ),0) :=
    contDiffAt_fst.snd
  have hsqrt := (Real.contDiffAt_sqrt hκ.ne').comp
    (f := fun z : (ℝ×ℝ)×ℝ => z.1.2) ((0,κ),0) hk
  exact (ht.prodMk (ht.div hsqrt (Real.sqrt_pos.mpr hκ).ne')).prodMk contDiffAt_snd

/-- The physical ratio q=κp is represented without evaluating the source at
negative reciprocal exponents. The second coordinate is a central shift. -/
def Solution.ratioSquaredBranch {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ : ℝ) (z : ℝ×ℝ) : ComplexProfilePair :=
  sol.squaredBranch hs ((z.1,z.1/Real.sqrt κ),z.2)

theorem Solution.ratioSquaredBranch_zero {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) : sol.ratioSquaredBranch hs κ 0=0 := by
  change sol.squaredBranch hs (squaredRatioCoordinate ((0,κ),0))=0
  rw [squaredRatioCoordinate_base,sol.squaredBranch_zero hs]

theorem Solution.ratioSquaredBranch_joint_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (N : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ContDiffAt ℝ N (fun z : (ℝ×ℝ)×ℝ => sol.ratioSquaredBranch hs z.1.2 (z.1.1,z.2))
      ((0,κ),0) := by
  have hf : ContDiffAt ℝ N (sol.squaredBranch hs) (squaredRatioCoordinate ((0,κ),0)) := by
    rw [squaredRatioCoordinate_base]
    exact sol.squaredBranch_contDiffAt hs N
  exact hf.comp _ (squaredRatioCoordinate_contDiffAt N hκ)

theorem Solution.ratioSquaredBranch_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (N : ℕ) (κ : ℝ) :
    ContDiffAt ℝ N (sol.ratioSquaredBranch hs κ) 0 := by
  have hg : ContDiffAt ℝ N
      (fun z : ℝ×ℝ => ((z.1,z.1/Real.sqrt κ),z.2)) 0 :=
    (contDiffAt_fst.prodMk (contDiffAt_fst.div_const _)).prodMk contDiffAt_snd
  have hf : ContDiffAt ℝ N (sol.squaredBranch hs) (((0:ℝ),0/Real.sqrt κ),0) := by
    have hz : (((0:ℝ),0/Real.sqrt κ),0)=(0:SquaredBranchParameter) := by ext <;> simp
    rw [hz]
    exact sol.squaredBranch_contDiffAt hs N
  exact hf.comp (f := fun z : ℝ×ℝ => ((z.1,z.1/Real.sqrt κ),z.2)) 0 hg

theorem Solution.ratioSquaredBranch_even {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    ∀ᶠ z in 𝓝 (0:ℝ×ℝ), sol.ratioSquaredBranch hs κ (-z.1,z.2)=
      sol.ratioSquaredBranch hs κ z := by
  have hg : Continuous (fun z : ℝ×ℝ => ((z.1,z.1/Real.sqrt κ),z.2)) :=
    (continuous_fst.prodMk (continuous_fst.div_const _)).prodMk continuous_snd
  have ht : Tendsto (fun z : ℝ×ℝ => ((z.1,z.1/Real.sqrt κ),z.2)) (𝓝 0) (𝓝 0) := by
    convert! hg.tendsto 0 using 1
    simp only [Prod.fst_zero,Prod.snd_zero,zero_div]
    rfl
  filter_upwards [ht.eventually (sol.squaredBranch_even_both hs)] with z hz
  simpa only [Solution.ratioSquaredBranch,neg_div] using hz

theorem Solution.ratioSquaredBranch_source_parameters {κ : ℝ} (hκ : 0 ≤ κ) (t : ℝ) :
    (t/Real.sqrt κ)^2=t^2/κ := by
  rw [div_pow]
  rw [Real.sq_sqrt hκ]

end RadialShooting

#print axioms RadialShooting.Solution.ratioSquaredBranch_joint_contDiffAt
#print axioms RadialShooting.Solution.ratioSquaredBranch_even
