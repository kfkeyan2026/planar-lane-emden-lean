import LinearRotatedLpOperator
import LinearPlaneSmoothRotation
import LinearPlaneHilbertOperator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace RadialPower.ProjectedLinear
open SmoothLp
local notation "P" => ℝ×ℝ
local notation "μ" => Measure.prod (volume:Measure ℝ) (volume:Measure ℝ)
variable (n:ℕ) (hn:1 ≤ n) [Fact (1 ≤ ((2*n:ℕ):ℝ≥0∞))]

/-- The actual directional Hilbert family, obtained by isometric
conjugation of the proved plane slice integral operator. -/
def rotatedSliceHilbertLp (θ:ℝ) : Lp ℝ (2*n:ℕ) μ →L[ℝ] Lp ℝ (2*n:ℕ) μ :=
  planeRotatedLpOperator (2*n:ℕ) (sliceHilbertLp n hn) θ

theorem rotatedSliceHilbertLp_uniform_bound :
    ∃C:ℝ,0 < C ∧ ∀θ:ℝ,‖rotatedSliceHilbertLp n hn θ‖ ≤ C := by
  obtain ⟨C,hC,hT⟩:=sliceHilbertLp_uniform_bound n hn
  exact ⟨C,hC,fun θ=>(planeRotatedLpOperator_norm_le (2*n:ℕ) (sliceHilbertLp n hn) θ).trans hT⟩

theorem rotatedSliceHilbertLp_strong_continuous (f:Lp ℝ (2*n:ℕ) μ) :
    Continuous (fun θ=>rotatedSliceHilbertLp n hn θ f) :=
  planeRotatedLpOperator_strong_continuous (2*n:ℕ) (ENNReal.natCast_ne_top _) (sliceHilbertLp n hn) f

theorem rotatedSliceHilbertLp_joint_continuous :
    Continuous (fun q:ℝ×Lp ℝ (2*n:ℕ) μ=>rotatedSliceHilbertLp n hn q.1 q.2) :=
  planeRotatedLpOperator_joint_continuous (2*n:ℕ) (ENNReal.natCast_ne_top _) (sliceHilbertLp n hn)

/-- On the original compact smooth datum this is the actual rotated
principal-value slice integral, not a freely chosen bounded operator. -/
theorem rotatedSliceHilbertLp_coeFn (θ:ℝ) (f:compactSmoothSubmodule P) :
    (rotatedSliceHilbertLp n hn θ (compactSmoothToLp μ (2*n:ℕ) f):P→ℝ)=ᵐ[μ]
      fun x=>sliceHilbert (fun y=>(f:P→ℝ) (planeRotation θ y)) (planeRotation (-θ) x) := by
  change (planeRotatedLpOperator (2*n:ℕ) (sliceHilbertLp n hn) θ
    (compactSmoothToLp μ (2*n:ℕ) f):P→ℝ)=ᵐ[μ]_
  rw [planeRotatedLpOperator_apply,planeRotationLp_compactSmooth]
  exact (planeRotationLp_coeFn (2*n:ℕ) (-θ) _).trans
    ((planeRotation_measurePreserving (-θ)).quasiMeasurePreserving.ae_eq_comp
      (sliceHilbertLp_coeFn n hn (rotateCompactSmooth θ f)))

end RadialPower.ProjectedLinear
