import LinearPlaneLpRotation
import LinearSmoothCompactLp
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory
open scoped ENNReal ContDiff
namespace RadialPower.ProjectedLinear
open SmoothLp
local notation "P" => ℝ×ℝ
local notation "μ" => Measure.prod (volume:Measure ℝ) (volume:Measure ℝ)

def planeRotationHomeomorph (θ:ℝ) : P≃ₜP where
  toFun:=planeRotation θ
  invFun:=planeRotation (-θ)
  left_inv:=planeRotation_neg_apply θ
  right_inv:=planeRotation_apply_neg θ
  continuous_toFun:=(planeRotationContinuous θ).continuous
  continuous_invFun:=(planeRotationContinuous (-θ)).continuous

theorem planeRotation_contDiff (θ:ℝ) : ContDiff ℝ ∞ (planeRotation θ) := by
  unfold planeRotation
  exact ((contDiff_const.mul contDiff_fst).sub (contDiff_const.mul contDiff_snd)).prodMk
    ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd))

def rotateCompactSmooth (θ:ℝ) (f:compactSmoothSubmodule P) : compactSmoothSubmodule P :=
  ⟨(f:P→ℝ) ∘ planeRotation θ,f.property.1.comp_homeomorph (planeRotationHomeomorph θ),
    f.property.2.comp (planeRotation_contDiff θ)⟩

theorem rotateCompactSmooth_apply (θ:ℝ) (f:compactSmoothSubmodule P) (x:P) :
    (rotateCompactSmooth θ f:P→ℝ) x=(f:P→ℝ) (planeRotation θ x) := rfl

theorem planeRotationLp_compactSmooth (p:ℝ≥0∞) [Fact (1 ≤ p)]
    (θ:ℝ) (f:compactSmoothSubmodule P) :
    planeRotationLp p θ (compactSmoothToLp μ p f)=compactSmoothToLp μ p (rotateCompactSmooth θ f) :=
  Lp.toLp_compMeasurePreserving (compactSmooth_memLp μ p f) (planeRotation_measurePreserving θ)

end RadialPower.ProjectedLinear
