import LinearSliceHilbertAverage
import Mathlib.MeasureTheory.Function.Holder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace RadialPower.ProjectedLinear
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
variable (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (w : ℝ → ℝ) (hw : Continuous w)
variable {W : ℝ} (hW : 0 ≤ W) (hwb : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), |w θ| ≤ W)

/-- Continuous linear observations commute with the genuine pointwise Lp average. -/
theorem rotationAverageLp_observe {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] (L : Lp ℝ p μ →L[ℝ] Y) (f : Lp ℝ p μ) :
    L (rotationAverageLp p hp T w hw hW hwb f) =
      ∫ θ in (0:ℝ)..2*Real.pi, w θ • L (planeRotatedLpOperator p T θ f) := by
  rw [rotationAverageLp_apply]
  simpa only [map_smul] using
    (L.intervalIntegral_comp_comm (rotationAverage_integrable p hp T w hw f)).symm

include hp hw in
theorem rotationAverageLp_observe_integrable {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (L : Lp ℝ p μ →L[ℝ] Y) (f : Lp ℝ p μ) :
    IntervalIntegrable (fun θ => w θ • L (planeRotatedLpOperator p T θ f))
      volume 0 (2*Real.pi) :=
  (hw.smul (L.continuous.comp (planeRotatedLpOperator_strong_continuous p hp T f))).intervalIntegrable _ _

variable (q : ℝ≥0∞) [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- This is a true integral pairing, including complex-valued Fourier test data.
No pointwise Fourier transform of a general Lp equivalence class is postulated. -/
theorem rotationAverageLp_pairing
    (B : ℝ →L[ℝ] F →L[ℝ] G) (f : Lp ℝ p μ) (g : Lp F q μ) :
    (∫ x, B ((rotationAverageLp p hp T w hw hW hwb f) x) (g x) ∂μ) =
      ∫ θ in (0:ℝ)..2*Real.pi,
        w θ • (∫ x, B ((planeRotatedLpOperator p T θ f) x) (g x) ∂μ) := by
  let L : Lp ℝ p μ →L[ℝ] G := (B.lpPairing μ p q).flip g
  have h := rotationAverageLp_observe p hp T w hw hW hwb L f
  simpa only [L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral] using h

theorem rotationAverageLp_pairing_integrable
    (B : ℝ →L[ℝ] F →L[ℝ] G) (f : Lp ℝ p μ) (g : Lp F q μ) :
    Integrable (fun x => B ((rotationAverageLp p hp T w hw hW hwb f) x) (g x)) μ ∧
    (∀ θ, Integrable (fun x => B ((planeRotatedLpOperator p T θ f) x) (g x)) μ) ∧
    IntervalIntegrable (fun θ => w θ • (∫ x, B ((planeRotatedLpOperator p T θ f) x) (g x) ∂μ))
      volume 0 (2*Real.pi) := by
  refine ⟨memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 (Lp.memLp _) (Lp.memLp g)), ?_, ?_⟩
  · intro θ
    exact memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 (Lp.memLp _) (Lp.memLp g))
  · let L : Lp ℝ p μ →L[ℝ] G := (B.lpPairing μ p q).flip g
    simpa only [L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral] using
      rotationAverageLp_observe_integrable p hp T w hw L f

end RadialPower.ProjectedLinear
