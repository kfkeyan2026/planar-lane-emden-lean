import LinearRotationAverageLp
import LinearRotatedSliceHilbert

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace RadialPower.ProjectedLinear
local notation "μ" => Measure.prod (volume:Measure ℝ) (volume:Measure ℝ)
variable (n:ℕ) (hn:1 ≤ n) [Fact (1 ≤ ((2*n:ℕ):ℝ≥0∞))]

/-- The actual angular average of the proved directional Hilbert family.
It is intentionally not identified with a Riesz transform by definition. -/
def sliceHilbertAngularAverage (w:ℝ→ℝ) (hw:Continuous w)
    (hwb:∀θ∈Icc (0:ℝ) (2*Real.pi),|w θ| ≤ 1) :
    Lp ℝ (2*n:ℕ) μ →L[ℝ] Lp ℝ (2*n:ℕ) μ :=
  rotationAverageLp (2*n:ℕ) (ENNReal.natCast_ne_top _) (sliceHilbertLp n hn) w hw
    zero_le_one hwb

theorem sliceHilbertAngularAverage_apply (w:ℝ→ℝ) (hw:Continuous w)
    (hwb:∀θ∈Icc (0:ℝ) (2*Real.pi),|w θ| ≤ 1) (f:Lp ℝ (2*n:ℕ) μ) :
    sliceHilbertAngularAverage n hn w hw hwb f=
      ∫θ in (0:ℝ)..2*Real.pi,w θ • rotatedSliceHilbertLp n hn θ f := rfl

theorem sliceHilbertAngularAverage_integrable (w:ℝ→ℝ) (hw:Continuous w)
    (f:Lp ℝ (2*n:ℕ) μ) :
    IntervalIntegrable (fun θ=>w θ • rotatedSliceHilbertLp n hn θ f) volume 0 (2*Real.pi) :=
  rotationAverage_integrable (2*n:ℕ) (ENNReal.natCast_ne_top _) (sliceHilbertLp n hn) w hw f

/-- The constant depends on the exponent before the weight or datum.
Sine and cosine weights therefore have the same genuine bound. -/
theorem sliceHilbertAngularAverage_uniform_bound :
    ∃C:ℝ,0 < C ∧ ∀(w:ℝ→ℝ) (hw:Continuous w)
      (hwb:∀θ∈Icc (0:ℝ) (2*Real.pi),|w θ| ≤ 1),
      ‖sliceHilbertAngularAverage n hn w hw hwb‖ ≤ C := by
  obtain ⟨C,hC,hT⟩:=sliceHilbertLp_uniform_bound n hn
  refine ⟨2*Real.pi*C,by positivity,?_⟩
  intro w hw hwb
  have hh:=rotationAverageLp_norm_le (2*n:ℕ) (ENNReal.natCast_ne_top _)
    (sliceHilbertLp n hn) w hw zero_le_one hwb
  change ‖sliceHilbertAngularAverage n hn w hw hwb‖ ≤ _ at hh
  simp only [mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hT (by positivity))

end RadialPower.ProjectedLinear
