import TransportTestingKernel
import TransportPhysicalCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Matching
open ReducedEquations ProjectedLinear Residual RadialShooting
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine scale derivative of the original cutoff multiplier. -/
theorem logarithmic_testing_scale_hasDerivAt {L : ℝ → ℝ} {a t : ℝ}
    (hL : HasDerivAt L a t) (χ : ℝ → ℝ) (ξ x : E) (j : Fin 2) :
    HasDerivAt (fun s => translationTestingWeight χ (Real.exp (-L s)) ξ j x)
      (a*scaledTestingDilation χ (Real.exp (-L t)) ξ j x) t := by
  let y : E := Real.exp (L t) • (x-ξ)
  have hy : HasDerivAt (fun s => Real.exp (L s) • (x-ξ))
      ((Real.exp (L t)*a) • (x-ξ)) t := hL.exp.smul_const (x-ξ)
  have hk := ((normalizedTranslationKernel_contDiff j).differentiable (by simp) y).hasFDerivAt
  have hker := hk.comp_hasDerivAt t hy
  have hpow := hL.exp.pow 2
  have hprod := (hpow.const_mul (χ ‖x-ξ‖)).mul hker
  have hfun : (fun s => translationTestingWeight χ (Real.exp (-L s)) ξ j x) =
      (fun s => χ ‖x-ξ‖ * Real.exp (L s)^2 *
        normalizedTranslationKernel j (Real.exp (L s) • (x-ξ))) := by
    funext s
    rw [translationTestingWeight_eq_kernel, Real.exp_neg, inv_inv]
  rw [hfun]
  convert! hprod using 1
  dsimp [scaledTestingDilation, testingDilationKernel, y]
  rw [Real.exp_neg, inv_inv]
  simp only [map_smul, smul_eq_mul, pow_one]
  ring

/-- With the core and evaluation point translated together, the original
cutoff radius stays exactly constant; only the logarithmic scale contributes. -/
theorem translated_testing_weight_hasDerivAt {n : ℕ}
    {L : (Fin n → E) → ℝ} {L' : (Fin n → E) →L[ℝ] ℝ} {ξ : Fin n → E}
    (hL : HasFDerivAt L L' ξ) (χ : ℝ → ℝ) (i : Fin n) (j : Fin 2)
    (v : Fin n → E) (x : E) :
    HasDerivAt (fun t : ℝ => translationTestingWeight χ
      (Real.exp (-L (ξ+t • v))) ((ξ+t • v) i) j (x+t • v i))
      ((L' v)*scaledTestingDilation χ (Real.exp (-L ξ)) (ξ i) j x) 0 := by
  have hpath : HasDerivAt (fun t : ℝ => ξ+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hcomp : HasDerivAt (fun t : ℝ => L (ξ+t • v)) (L' v) 0 :=
    hL.comp_hasDerivAt_of_eq 0 hpath (by simp)
  have heq : (fun t : ℝ => translationTestingWeight χ
      (Real.exp (-L (ξ+t • v))) ((ξ+t • v) i) j (x+t • v i)) =
      (fun t : ℝ => translationTestingWeight χ (Real.exp (-L (ξ+t • v))) (ξ i) j x) := by
    funext t
    unfold translationTestingWeight
    have hc : x+t • v i-(ξ+t • v) i = x-ξ i := by
      simp only [Pi.add_apply, Pi.smul_apply]
      abel
    rw [hc]
  rw [heq]
  simpa only [zero_smul, add_zero] using
    logarithmic_testing_scale_hasDerivAt hcomp χ (ξ i) x j

end RadialPower.Matching
