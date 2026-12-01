import LinearPlaneSmoothRotation
import Mathlib.Analysis.Fourier.FourierTransform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory
namespace RadialPower.ProjectedLinear
local notation "P" => ℝ × ℝ
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- Explicit dot-product Fourier integral on the product-measure plane.
The product norm is never treated as an inner-product norm. -/
def actualPlaneFourier (f : P → ℂ) (ξ : P) : ℂ :=
  ∫ x, Complex.exp (((-2*Real.pi*(ξ.1*x.1+ξ.2*x.2) : ℝ) : ℂ)*Complex.I)*f x ∂μ

theorem planeRotation_dot_inverse (θ : ℝ) (ξ x : P) :
    ξ.1*(planeRotation (-θ) x).1 + ξ.2*(planeRotation (-θ) x).2 =
      (planeRotation θ ξ).1*x.1 + (planeRotation θ ξ).2*x.2 := by
  simp only [planeRotation, Real.cos_neg, Real.sin_neg]
  ring

theorem actualPlaneFourier_integrable {f : P → ℂ} (hf : Integrable f μ) (ξ : P) :
    Integrable (fun x => Complex.exp (((-2*Real.pi*(ξ.1*x.1+ξ.2*x.2) : ℝ) : ℂ)*Complex.I)*f x) μ := by
  apply hf.bdd_mul
  · exact (show Continuous (fun x : P =>
      Complex.exp (((-2*Real.pi*(ξ.1*x.1+ξ.2*x.2) : ℝ) : ℂ)*Complex.I)) by fun_prop).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun x => (Complex.norm_exp_ofReal_mul_I _).le)

theorem actualPlaneFourier_norm_le (f : P → ℂ) (ξ : P) :
    ‖actualPlaneFourier f ξ‖ ≤ ∫ x, ‖f x‖ ∂μ := by
  calc
    _ ≤ ∫ x, ‖Complex.exp (((-2*Real.pi*(ξ.1*x.1+ξ.2*x.2) : ℝ) : ℂ)*Complex.I)*f x‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = _ := by simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Exact covariance under actual measure-preserving rotations. The identity
holds for the native totalized integral; L1 integrability is proved separately. -/
theorem actualPlaneFourier_rotate (θ : ℝ) (f : P → ℂ) (ξ : P) :
    actualPlaneFourier (fun x => f (planeRotation θ x)) ξ =
      actualPlaneFourier f (planeRotation θ ξ) := by
  unfold actualPlaneFourier
  rw [← (planeRotation_measurePreserving (-θ)).integral_comp
    (planeRotationHomeomorph (-θ)).measurableEmbedding
    (fun x => Complex.exp (((-2*Real.pi*(ξ.1*x.1+ξ.2*x.2) : ℝ) : ℂ)*Complex.I)*f (planeRotation θ x))]
  simp only [planeRotation_apply_neg, planeRotation_dot_inverse]

theorem actualPlaneFourier_congr_ae {f g : P → ℂ} (h : f =ᵐ[μ] g) :
    actualPlaneFourier f = actualPlaneFourier g := by
  funext ξ
  exact integral_congr_ae (h.mono (fun _ hx => by dsimp only; rw [hx]))

end RadialPower.ProjectedLinear
