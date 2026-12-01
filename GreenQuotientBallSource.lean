import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.GreenQuotient
local notation "E" => EuclideanSpace ℝ (Fin 2)

def normalizedBallSource (c : E) (ε : ℝ) : E → ℝ :=
  (ball c ε).indicator (fun _ => (Real.pi*ε^2)⁻¹)

theorem normalizedBallSource_nonneg (c : E) (ε : ℝ) (y : E) :
    0 ≤ normalizedBallSource c ε y := by
  by_cases hy : y ∈ ball c ε
  · simp only [normalizedBallSource,indicator_of_mem hy]
    positivity
  · simp only [normalizedBallSource,indicator_of_notMem hy,le_refl]

theorem normalizedBallSource_bound (c : E) (ε : ℝ) (y : E) :
    |normalizedBallSource c ε y| ≤ (Real.pi*ε^2)⁻¹ := by
  by_cases hy : y ∈ ball c ε
  · simp only [normalizedBallSource,indicator_of_mem hy,abs_of_nonneg (by positivity :
      0 ≤ (Real.pi*ε^2)⁻¹),le_refl]
  · simp only [normalizedBallSource,indicator_of_notMem hy,abs_zero]
    positivity

theorem normalizedBallSource_integrable (c : E) (ε : ℝ) :
    Integrable (normalizedBallSource c ε) := by
  change Integrable ((ball c ε).indicator (fun _ => (Real.pi*ε^2)⁻¹)) volume
  exact (integrableOn_const (μ := volume) (C := (Real.pi*ε^2)⁻¹) (measure_ball_ne_top) :
    IntegrableOn (fun _ : E => (Real.pi*ε^2)⁻¹) (ball c ε)).integrable_indicator
      measurableSet_ball

theorem normalizedBallSource_memLp_top (c : E) (ε : ℝ) (Ω : Set E) :
    MemLp (normalizedBallSource c ε) ∞ (volume.restrict Ω) := by
  apply memLp_top_of_bound
    (normalizedBallSource_integrable c ε).aestronglyMeasurable.restrict ((Real.pi*ε^2)⁻¹)
  exact Eventually.of_forall (fun y => by
    simpa only [Real.norm_eq_abs] using normalizedBallSource_bound c ε y)

theorem plane_ball_real_volume (c : E) {ε : ℝ} (hε : 0 ≤ ε) :
    volume.real (ball c ε) = Real.pi*ε^2 := by
  rw [Measure.real,EuclideanSpace.volume_ball_fin_two]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hε,
    ENNReal.toReal_ofReal Real.pi_pos.le,mul_comm]

theorem normalizedBallSource_mass {Ω : Set E} (c : E) {ε : ℝ}
    (hε : 0 < ε) (hsub : ball c ε ⊆ Ω) :
    (∫ y in Ω,normalizedBallSource c ε y) = 1 := by
  rw [normalizedBallSource,setIntegral_indicator measurableSet_ball,
    inter_eq_right.mpr hsub,setIntegral_const]
  change volume.real (ball c ε)*(Real.pi*ε^2)⁻¹ = 1
  rw [plane_ball_real_volume c hε.le,mul_inv_cancel₀ (by positivity : Real.pi*ε^2 ≠ 0)]

end PlanarPDE.GreenQuotient
