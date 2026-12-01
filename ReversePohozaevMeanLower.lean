import ReversePohozaevCircularMean
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.ReversePohozaev
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual nonradial circular mean has a global logarithmic lower bound
from the total mass of the nonnegative Poisson source. -/
theorem circularMean_log_lower {u f : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (heq : ∀ x, -Laplacian.laplacian u x = f x)
    (hf : Integrable f) (hfn : ∀ x, 0 ≤ f x) {R : ℝ} (hR : 1 ≤ R) :
    circularMean u 1 - ((∫ x, f x)/(2*Real.pi))*Real.log R ≤ circularMean u R := by
  let c := 2*Real.pi
  let M := ∫ x, f x
  let F := fun t : ℝ => circularMean u t + (M/c)*Real.log t
  have hc : 0 < c := by dsimp [c]; positivity
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt F
      (-(∫ x in closedBall (0:Plane) t, f x)/(c*t)+(M/c)*t⁻¹) t := by
    exact (circularMean_poisson_derivative hu heq ht).add
      ((Real.hasDerivAt_log ht.ne').const_mul (M/c))
  have hn (t : ℝ) (ht : 0 < t) :
      0 ≤ -(∫ x in closedBall (0:Plane) t, f x)/(c*t)+(M/c)*t⁻¹ := by
    have hm : (∫ x in closedBall (0:Plane) t, f x) ≤ M :=
      setIntegral_le_integral hf (Eventually.of_forall hfn)
    have hi : -(∫ x in closedBall (0:Plane) t, f x)/(c*t)+(M/c)*t⁻¹ =
        (M-(∫ x in closedBall (0:Plane) t, f x))/(c*t) := by
      field_simp
      ring
    rw [hi]
    exact div_nonneg (sub_nonneg.mpr hm) (mul_pos hc ht).le
  have hmono : MonotoneOn F (Ici (1:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro t ht
      exact (hd t (by have := ht; simp only [mem_Ici] at this; linarith)).continuousAt.continuousWithinAt
    · intro t ht
      have ht1 : 1 ≤ t := interior_subset ht
      exact (hd t (by linarith)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht1 : 1 ≤ t := interior_subset ht
      rw [(hd t (by linarith)).deriv]
      exact hn t (by linarith)
  have hh := hmono (by simp : (1:ℝ) ∈ Ici 1) hR hR
  dsimp [F,M,c] at hh
  rw [Real.log_one,mul_zero,add_zero] at hh
  linarith

end RadialPower.ReversePohozaev
