import RobinMinimumSmoothArea

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace PlanarPDE.RobinMinimum

/-- A genuine compactly supported horizontal local translation. The map
is constructed from smooth bump shears, not supplied as a hypothesis. -/
theorem exists_local_horizontal_transport {e d : ℝ} (he : 0 < e) (hd : |d| ≤ e) :
    ∃T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),SmoothAreaProperties T ∧
      (∀z,|z.1| < e → |z.2| < e/4 → T z = z+(d,0)) ∧
      (∀z,4*e ≤ |z.1| ∨ 2*e ≤ |z.2| → T z = z) := by
  let b : ContDiffBump (0:ℝ) := ⟨e/4,e/2,by positivity,by linarith⟩
  let c : ContDiffBump (0:ℝ) := ⟨2*e,3*e,by positivity,by linarith⟩
  let f : ℝ → ℝ := fun y => d*b y
  let g : ℝ → ℝ := fun x => e*c x
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul b.contDiff
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul c.contDiff
  have hfc : HasCompactSupport f := b.hasCompactSupport.mul_left
  have hgc : HasCompactSupport g := c.hasCompactSupport.mul_left
  have hf0 : ∀y,e/2 ≤ |y| → f y = 0 := by
    intro y hy
    have hz : b y = 0 := b.zero_of_le_dist (by simpa [Real.dist_eq] using hy)
    simp only [f,hz,mul_zero]
  have hg0 : ∀x,3*e ≤ |x| → g x = 0 := by
    intro x hx
    have hz : c x = 0 := c.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
    simp only [g,hz,mul_zero]
  have hfB : ∀y,|f y| ≤ e := by
    intro y
    dsimp [f]
    rw [abs_mul,abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg d) b.le_one).trans hd
  have hgB : ∀x,|g x| ≤ e := by
    intro x
    dsimp [g]
    rw [abs_mul,abs_of_pos he,abs_of_nonneg c.nonneg]
    exact mul_le_of_le_one_right he.le c.le_one
  refine ⟨shearCommutator f g hf.continuous hg.continuous,
    smoothArea_shearCommutator hf hg hfc hgc,?_,?_⟩
  · intro z hx hy
    apply shearCommutator_eq_translation hf.continuous hg.continuous (e := e)
    · have hb : b z.2 = 1 := b.one_of_mem_closedBall (by
        simpa only [mem_closedBall,Real.dist_eq,sub_zero] using hy.le)
      simp only [f,hb,mul_one]
    · have hc : c z.1 = 1 := c.one_of_mem_closedBall (by
        simp only [mem_closedBall,Real.dist_eq,sub_zero]
        change |z.1| ≤ 2*e
        linarith)
      simp only [g,hc,mul_one]
    · apply hf0
      have ht := abs_sub_abs_le_abs_sub e z.2
      rw [abs_of_pos he,abs_sub_comm] at ht
      linarith
  · intro z hz
    apply shearCommutator_eq_self hf.continuous hg.continuous hf0 hg0 hfB hgB
    rcases hz with hx | hy
    · left; linarith
    · right; linarith

end PlanarPDE.RobinMinimum
