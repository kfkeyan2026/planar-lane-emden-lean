import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped ContDiff
namespace RadialPower.ReducedEquations

/-- The actual smooth transport cutoff at the two original radii. -/
theorem exists_unique_zero_transport_cutoff {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ζ:ℝ→ℝ,ContDiff ℝ ∞ ζ ∧ (∀s≥0,|ζ s|≤1) ∧
      (∀s,0≤s → s≤13*ρ/4 → ζ s=1) ∧ (∀s,7*ρ/2≤s → ζ s=0) := by
  let b:ContDiffBump (0:ℝ):=⟨13*ρ/4,7*ρ/2,by positivity,by linarith⟩
  refine ⟨b,b.contDiff,?_,?_,?_⟩
  · intro s _
    rw [abs_of_nonneg b.nonneg]
    exact b.le_one
  · intro s hs hsR
    apply b.one_of_mem_closedBall
    simpa only [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg hs] using hsR
  · intro s hs
    apply b.zero_of_le_dist
    change 7*ρ/2≤dist s 0
    simpa only [Real.dist_eq,sub_zero] using hs.trans (le_abs_self s)

end RadialPower.ReducedEquations
