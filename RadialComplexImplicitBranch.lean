import RadialComplexImplicitEquation
import Mathlib.Analysis.Complex.CauchyIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

/-- A single complex parameter upgrades a local C1 Banach-valued map
to an analytic map. This uses complex differentiability on a genuine
neighbourhood, not a differentiability hypothesis only at one point. -/
theorem complex_contDiffAt_one_analyticAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {z : ℂ}
    (hf : ContDiffAt ℂ 1 f z) : AnalyticAt ℂ f z := by
  obtain ⟨u,hu,hfu⟩ := hf.contDiffOn (m := 1) le_rfl (by simp)
  exact (hfu.differentiableOn (by norm_num)).analyticAt hu

def Solution.complexBranch {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    ℂ → ComplexProfilePair :=
  (complexImplicitEquation_contDiffAt_one (sol.complexPotentialDataU hs)
    (sol.complexPotentialDataV hs)).implicitFunction (by norm_num)
    (sol.complexImplicitEquation_partial_invertible hs)

theorem Solution.complexBranch_zero {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    sol.complexBranch hs 0 = 0 :=
  (complexImplicitEquation_contDiffAt_one (sol.complexPotentialDataU hs)
    (sol.complexPotentialDataV hs)).implicitFunction_apply_self (by norm_num)
    (sol.complexImplicitEquation_partial_invertible hs)

theorem Solution.complexBranch_contDiffAt_one {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    ContDiffAt ℂ 1 (sol.complexBranch hs) 0 :=
  (complexImplicitEquation_contDiffAt_one (sol.complexPotentialDataU hs)
    (sol.complexPotentialDataV hs)).contDiffAt_implicitFunction (by norm_num)
    (sol.complexImplicitEquation_partial_invertible hs)

theorem Solution.complexBranch_analyticAt {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    AnalyticAt ℂ (sol.complexBranch hs) 0 :=
  complex_contDiffAt_one_analyticAt (sol.complexBranch_contDiffAt_one hs)

theorem Solution.complexBranch_contDiffAt {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    ContDiffAt ℂ ∞ (sol.complexBranch hs) 0 :=
  (sol.complexBranch_analyticAt hs).contDiffAt

theorem Solution.complexBranch_equation {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    ∀ᶠ z in 𝓝 (0:ℂ), complexImplicitEquation (sol.complexPotentialDataU hs)
      (sol.complexPotentialDataV hs) (z,sol.complexBranch hs z) = 0 := by
  simpa only [complexImplicitEquation_zero, complexBranch, Prod.fst_zero] using
    (complexImplicitEquation_contDiffAt_one (sol.complexPotentialDataU hs)
      (sol.complexPotentialDataV hs)).eventually_apply_implicitFunction (by norm_num)
      (sol.complexImplicitEquation_partial_invertible hs)

theorem Solution.complexBranch_local_unique {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    ∀ᶠ z in 𝓝 (0:ℂ × ComplexProfilePair),
      complexImplicitEquation (sol.complexPotentialDataU hs) (sol.complexPotentialDataV hs) z = 0 ↔
        sol.complexBranch hs z.1 = z.2 := by
  simpa only [complexImplicitEquation_zero, complexBranch] using
    (complexImplicitEquation_contDiffAt_one (sol.complexPotentialDataU hs)
      (sol.complexPotentialDataV hs)).eventually_apply_eq_iff_implicitFunction (by norm_num)
      (sol.complexImplicitEquation_partial_invertible hs)

end RadialShooting

#print axioms RadialShooting.Solution.complexBranch_analyticAt
#print axioms RadialShooting.Solution.complexBranch_local_unique
