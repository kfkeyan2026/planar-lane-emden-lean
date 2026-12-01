import LinearPlaneL2Fourier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology FourierTransform ENNReal
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- Physical Euclidean coordinates to product-measure coordinates. The
coordinate map is continuous linear and volume preserving. -/
def euclideanPlaneEquiv : E ≃L[ℝ] P :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.trans Complex.equivRealProdCLM

theorem euclideanPlaneEquiv_apply (x : E) : euclideanPlaneEquiv x = (x 0,x 1) := by
  change ((Complex.orthonormalBasisOneI.repr.symm x).re,
    (Complex.orthonormalBasisOneI.repr.symm x).im) = (x 0,x 1)
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

theorem euclideanPlaneEquiv_symm_apply (x : P) :
    euclideanPlaneEquiv.symm x = WithLp.toLp 2 ![x.1,x.2] := by
  apply euclideanPlaneEquiv.injective
  simp [euclideanPlaneEquiv_apply]

theorem euclideanPlane_measurePreserving :
    MeasurePreserving euclideanPlaneEquiv (volume : Measure E) μ := by
  exact complexPlane_measurePreserving.comp Complex.orthonormalBasisOneI.repr.symm.measurePreserving

theorem planeEuclidean_measurePreserving :
    MeasurePreserving euclideanPlaneEquiv.symm μ (volume : Measure E) := by
  exact MeasurePreserving.symm euclideanPlaneEquiv.toHomeomorph.toMeasurableEquiv
    euclideanPlane_measurePreserving

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

def euclideanPlaneLp : Lp ℝ p μ →ₗᵢ[ℝ] Lp ℝ p (volume : Measure E) :=
  Lp.compMeasurePreservingₗᵢ ℝ euclideanPlaneEquiv euclideanPlane_measurePreserving

def planeEuclideanLp : Lp ℝ p (volume : Measure E) →ₗᵢ[ℝ] Lp ℝ p μ :=
  Lp.compMeasurePreservingₗᵢ ℝ euclideanPlaneEquiv.symm planeEuclidean_measurePreserving

theorem euclideanPlaneLp_coeFn (f : Lp ℝ p μ) :
    (euclideanPlaneLp p f : E → ℝ) =ᵐ[volume] fun x => f (x 0,x 1) := by
  have h : (euclideanPlaneLp p f : E → ℝ) =ᵐ[volume]
      fun x => f (euclideanPlaneEquiv x) :=
    Lp.coeFn_compMeasurePreserving f euclideanPlane_measurePreserving
  filter_upwards [h] with x hx
  simpa only [euclideanPlaneEquiv_apply] using hx

theorem planeEuclideanLp_coeFn (f : Lp ℝ p (volume : Measure E)) :
    (planeEuclideanLp p f : P → ℝ) =ᵐ[μ] fun x => f (WithLp.toLp 2 ![x.1,x.2]) := by
  have h : (planeEuclideanLp p f : P → ℝ) =ᵐ[μ]
      fun x => f (euclideanPlaneEquiv.symm x) :=
    Lp.coeFn_compMeasurePreserving f planeEuclidean_measurePreserving
  filter_upwards [h] with x hx
  simpa only [euclideanPlaneEquiv_symm_apply] using hx

theorem euclideanPlaneLp_norm (f : Lp ℝ p μ) : ‖euclideanPlaneLp p f‖ = ‖f‖ :=
  (euclideanPlaneLp p).norm_map f

theorem planeEuclideanLp_norm (f : Lp ℝ p (volume : Measure E)) : ‖planeEuclideanLp p f‖ = ‖f‖ :=
  (planeEuclideanLp p).norm_map f

/-- Fourier transport uses the Euclidean inner product on the physical
plane and the explicit dot-product kernel on the product coordinates. -/
theorem actualPlaneFourier_eq_euclidean (f : P → ℂ) (ξ : E) :
    actualPlaneFourier f (ξ 0,ξ 1) = 𝓕 (fun x : E => f (x 0,x 1)) ξ := by
  unfold actualPlaneFourier
  rw [← euclideanPlane_measurePreserving.integral_comp
    euclideanPlaneEquiv.toHomeomorph.measurableEmbedding]
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  simp [euclideanPlaneEquiv_apply,PiLp.inner_apply,Fin.sum_univ_two,
    RCLike.inner_apply,smul_eq_mul,mul_comm]

end RadialPower.ProjectedLinear
