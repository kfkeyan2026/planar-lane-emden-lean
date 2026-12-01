import LinearRealPlaneFourierDerivatives
import LinearPhysicalDiskChart
import LinearPlaneL2Fourier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory InnerProductSpace
open scoped ContDiff
namespace RadialPower.ProjectedLinear
local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- The genuine product-coordinate chart into the Euclidean plane.
It is a continuous linear equivalence and preserves volume; it is not
claimed to preserve the product maximum norm. -/
def productEuclideanChart : P ≃L[ℝ] E :=
  Complex.equivRealProdCLM.symm.trans complexPlaneIsometry.toContinuousLinearEquiv

theorem productEuclideanChart_measurePreserving :
    MeasurePreserving productEuclideanChart μ volume :=
  complexPlaneIsometry.measurePreserving.comp planeComplex_measurePreserving

theorem productEuclideanChart_symm_measurePreserving :
    MeasurePreserving productEuclideanChart.symm volume μ := by
  exact MeasurePreserving.symm productEuclideanChart.toHomeomorph.toMeasurableEquiv
    productEuclideanChart_measurePreserving

/-- Chain rule for true second coordinate derivatives under an actual chart. -/
theorem realPlaneSecondDeriv_comp_equiv {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (C : P ≃L[ℝ] Y)
    (u : Y → ℝ) (v w x : P) :
    realPlaneSecondDeriv (u ∘ C) v w x =
      fderiv ℝ (fun y => fderiv ℝ u y (C v)) (C x) (C w) := by
  have he : (fun y => fderiv ℝ (u ∘ C) y v) =
      (fun y => fderiv ℝ u (C y) (C v)) := by
    funext y
    rw [C.comp_right_fderiv]
    rfl
  unfold realPlaneSecondDeriv
  rw [he]
  change (fderiv ℝ ((fun y => fderiv ℝ u y (C v)) ∘ C) x) w = _
  rw [C.comp_right_fderiv]
  rfl

theorem complex_laplacian_eq_directional {u : ℂ → ℝ} (hc : ContDiff ℝ 2 u) (z : ℂ) :
    Laplacian.laplacian u z =
      fderiv ℝ (fun y => fderiv ℝ u y 1) z 1 +
      fderiv ℝ (fun y => fderiv ℝ u y Complex.I) z Complex.I := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  have hd := (hc.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hd z) (differentiableAt_const (1 : ℂ)),
    fderiv_clm_apply (hd z) (differentiableAt_const Complex.I)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

theorem realPlaneNegativeLaplacian_comp_complex {u : ℂ → ℝ}
    (hc : ContDiff ℝ 2 u) (x : P) :
    realPlaneNegativeLaplacian (u ∘ Complex.equivRealProdCLM.symm) x =
      -Laplacian.laplacian u (Complex.equivRealProdCLM.symm x) := by
  unfold realPlaneNegativeLaplacian
  rw [realPlaneSecondDeriv_comp_equiv, realPlaneSecondDeriv_comp_equiv,
    complex_laplacian_eq_directional hc]
  simp only [Complex.equivRealProdCLM_symm_apply, Complex.ofReal_one, Complex.ofReal_zero,
    zero_mul, add_zero, one_mul, zero_add]

/-- The actual negative Euclidean Laplacian is transported to the actual
negative coordinate Laplacian, with no differential-operator premise. -/
theorem realPlaneNegativeLaplacian_productEuclideanChart {u : E → ℝ}
    (hc : ContDiff ℝ 2 u) (x : P) :
    realPlaneNegativeLaplacian (u ∘ productEuclideanChart) x =
      -Laplacian.laplacian u (productEuclideanChart x) := by
  have hh : ContDiff ℝ 2 (u ∘ complexPlaneIsometry) :=
    hc.comp complexPlaneIsometry.toContinuousLinearEquiv.contDiff
  change realPlaneNegativeLaplacian
    ((u ∘ complexPlaneIsometry) ∘ Complex.equivRealProdCLM.symm) x = _
  rw [realPlaneNegativeLaplacian_comp_complex hh, complexPlaneIsometry.laplacian_comp]
  rfl

theorem compactSmooth_productEuclideanChart {u : E → ℝ}
    (hs : HasCompactSupport u) (hc : ContDiff ℝ ∞ u) :
    HasCompactSupport (u ∘ productEuclideanChart) ∧ ContDiff ℝ ∞ (u ∘ productEuclideanChart) :=
  ⟨hs.comp_homeomorph productEuclideanChart.toHomeomorph,
    hc.comp productEuclideanChart.contDiff⟩

end RadialPower.ProjectedLinear
