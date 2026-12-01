import FiniteExpansionPotentialSmooth
import FiniteExpansionSquaredEquation
import Mathlib.Analysis.Calculus.ImplicitContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem Solution.actual_squaredImplicitEquation_contDiffAt {s : ℝ}
    (sol : Solution s) (hs : FiniteMass sol) (N : ℕ) :
    ContDiffAt ℝ N (squaredImplicitEquation (sol.complexPotentialDataU hs)
      (sol.complexPotentialDataV hs)) 0 :=
  squaredImplicitEquation_contDiffAt _ _ N
    (sol.actual_squaredPotentials_contDiffAt hs N).1
    (sol.actual_squaredPotentials_contDiffAt hs N).2

theorem Solution.actual_squaredImplicitEquation_invertible {s : ℝ}
    (sol : Solution s) (hs : FiniteMass sol) :
    (fderiv ℝ (squaredImplicitEquation (sol.complexPotentialDataU hs)
      (sol.complexPotentialDataV hs)) 0 ∘L
      ContinuousLinearMap.inr ℝ SquaredBranchParameter ComplexProfilePair).IsInvertible :=
  sol.actual_squaredImplicitEquation_partial_invertible hs
    ((sol.actual_squaredImplicitEquation_contDiffAt hs 1).differentiableAt (by norm_num))

/-- A genuine Banach implicit branch. Its two exponent parameters are signed
square roots, so every source evaluation has nonnegative reciprocal exponent. -/
def Solution.squaredBranch {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    SquaredBranchParameter → ComplexProfilePair :=
  (sol.actual_squaredImplicitEquation_contDiffAt hs 1).implicitFunction (by norm_num)
    (sol.actual_squaredImplicitEquation_invertible hs)

theorem Solution.squaredBranch_zero {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    sol.squaredBranch hs 0 = 0 :=
  (sol.actual_squaredImplicitEquation_contDiffAt hs 1).implicitFunction_apply_self (by norm_num)
    (sol.actual_squaredImplicitEquation_invertible hs)

theorem Solution.squaredBranch_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (N : ℕ) : ContDiffAt ℝ N (sol.squaredBranch hs) 0 := by
  have hh := (sol.actual_squaredImplicitEquation_contDiffAt hs (N+1)).contDiffAt_implicitFunction
    (by simp) (sol.actual_squaredImplicitEquation_invertible hs)
  have he : (sol.actual_squaredImplicitEquation_contDiffAt hs (N+1)).implicitFunction
      (by simp) (sol.actual_squaredImplicitEquation_invertible hs) = sol.squaredBranch hs := rfl
  rw [he] at hh
  exact hh.of_le (by exact_mod_cast (Nat.le_succ N))

theorem Solution.squaredBranch_equation {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    ∀ᶠ z in 𝓝 (0:SquaredBranchParameter),
      squaredImplicitEquation (sol.complexPotentialDataU hs) (sol.complexPotentialDataV hs)
        (z,sol.squaredBranch hs z) = 0 := by
  simpa only [squaredImplicitEquation_zero,squaredBranch,Prod.fst_zero] using
    (sol.actual_squaredImplicitEquation_contDiffAt hs 1).eventually_apply_implicitFunction
      (by norm_num) (sol.actual_squaredImplicitEquation_invertible hs)

theorem Solution.squaredBranch_local_unique {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    ∀ᶠ z in 𝓝 (0:SquaredBranchParameter × ComplexProfilePair),
      squaredImplicitEquation (sol.complexPotentialDataU hs) (sol.complexPotentialDataV hs) z=0 ↔
        sol.squaredBranch hs z.1=z.2 := by
  simpa only [squaredImplicitEquation_zero,squaredBranch] using
    (sol.actual_squaredImplicitEquation_contDiffAt hs 1).eventually_apply_eq_iff_implicitFunction
      (by norm_num) (sol.actual_squaredImplicitEquation_invertible hs)

end RadialShooting

#print axioms RadialShooting.Solution.actual_squaredImplicitEquation_contDiffAt
#print axioms RadialShooting.Solution.squaredBranch_contDiffAt
#print axioms RadialShooting.Solution.squaredBranch_local_unique
