import ReducedGradientNorm
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

namespace RadialPower.ReducedC1

open scoped Topology ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem moving_smoothGradField_hasDerivAt
    (u : ℝ → Plane → ℝ) (X : ℝ → Plane)
    (D : Plane →L[ℝ] ℝ) (t₀ : ℝ)
    (h : HasDerivAt (fun t => fderiv ℝ (u t) (X t)) D t₀) :
    HasDerivAt (fun t => DeGiorgi.smoothGradField (u t) (X t))
      ((InnerProductSpace.toDual ℝ Plane).symm D) t₀ := by
  let R : (Plane →L[ℝ] ℝ) →L[ℝ] Plane :=
    (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.toContinuousLinearMap
  simp only [RadialPower.ReducedEquations.smoothGradField_eq_gradient,
    gradient]
  change HasDerivAt
    (R ∘ (fun t => fderiv ℝ (u t) (X t))) (R D) t₀
  exact (R.hasFDerivAt).comp_hasDerivAt t₀ h

theorem moving_smoothGradField_transport_hasDerivAt
    (u : ℝ → Plane → ℝ) (X : ℝ → Plane)
    (d : Plane → ℝ) (t₀ : ℝ)
    (h : HasDerivAt (fun t => fderiv ℝ (u t) (X t))
      (fderiv ℝ d (X t₀)) t₀) :
    HasDerivAt (fun t => DeGiorgi.smoothGradField (u t) (X t))
      (DeGiorgi.smoothGradField d (X t₀)) t₀ := by
  simpa only [RadialPower.ReducedEquations.smoothGradField_eq_gradient,
    gradient] using
    moving_smoothGradField_hasDerivAt u X (fderiv ℝ d (X t₀)) t₀ h

theorem smoothGradField_contDiffOn_of_fderiv
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {U : Set T} (u : T → Plane → ℝ) (X : T → Plane)
    (h : ContDiffOn ℝ 1 (fun t => fderiv ℝ (u t) (X t)) U) :
    ContDiffOn ℝ 1 (fun t => DeGiorgi.smoothGradField (u t) (X t)) U := by
  let R : (Plane →L[ℝ] ℝ) →L[ℝ] Plane :=
    (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.toContinuousLinearMap
  simp only [RadialPower.ReducedEquations.smoothGradField_eq_gradient,
    gradient]
  change ContDiffOn ℝ 1
    (R ∘ (fun t => fderiv ℝ (u t) (X t))) U
  exact R.contDiff.comp_contDiffOn h

end RadialPower.ReducedC1
