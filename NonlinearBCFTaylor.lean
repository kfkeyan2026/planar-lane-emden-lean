import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Defs

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology BoundedContinuousFunction

namespace RadialPower.NonlinearFixedPoint

/-- A uniform pointwise first-order estimate proves a derivative in the
actual supremum norm, even when the domain of the bounded functions is infinite. -/
theorem hasFDerivAt_bcf_of_uniform_taylor
    {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
    (F : E → K →ᵇ ℝ) (D : E →L[ℝ] (K →ᵇ ℝ)) (a : E)
    (hT : ∀ ε : ℝ, 0 < ε → ∀ᶠ b in 𝓝 a, ∀ x : K,
      |F b x - F a x - D (b - a) x| ≤ ε * ‖b - a‖) :
    HasFDerivAt F D a := by
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [hT ε hε] with b hb
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro x
  simpa only [BoundedContinuousFunction.sub_apply, Real.norm_eq_abs] using hb x

/-- Continuity of the genuine operator-valued first derivative completes C1. -/
theorem contDiff_bcf_of_uniform_taylor
    {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
    (F : E → K →ᵇ ℝ) (D : E → E →L[ℝ] (K →ᵇ ℝ))
    (hD : Continuous D)
    (hT : ∀ a : E, ∀ ε : ℝ, 0 < ε → ∀ᶠ b in 𝓝 a, ∀ x : K,
      |F b x - F a x - D a (b - a) x| ≤ ε * ‖b - a‖) :
    ContDiff ℝ 1 F :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨D, hD, fun a => hasFDerivAt_bcf_of_uniform_taylor F (D a) a (hT a)⟩

end RadialPower.NonlinearFixedPoint
