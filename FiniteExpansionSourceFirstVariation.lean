import PowerParameterZeroSmooth
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

def parameterPowerFirstVariation (z : ℝ) : (ℝ×ℝ) →L[ℝ] ℝ :=
  Real.exp z • ((ContinuousLinearMap.snd ℝ ℝ ℝ)-
    (z^2/2) • (ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem parameterPowerFirstVariation_apply (z : ℝ) (h : ℝ×ℝ) :
    parameterPowerFirstVariation z h=Real.exp z*(h.2-z^2/2*h.1) := rfl

theorem parameterPowerExtension_hasFDerivAt_zero (z : ℝ) :
    HasFDerivAt parameterPowerExtension (parameterPowerFirstVariation z) (0,z) := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0,z))
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0,z))
  have hq : HasDerivAt logQuotient (-1/2) ((fun p : ℝ×ℝ => p.1*p.2) (0,z)) := by
    simpa only [zero_mul] using logQuotient_hasDerivAt_zero
  have hh := (h2.mul (hq.comp_hasFDerivAt (0,z) (h1.mul h2))).exp
  convert! hh using 1
  apply ContinuousLinearMap.ext
  intro h
  change Real.exp z*(h.2-z^2/2*h.1)=Real.exp (z*logQuotient (0*z))*
    (z*((-1/2)*(0*h.2+z*h.1))+logQuotient (0*z)*h.2)
  rw [zero_mul,logQuotient_zero,mul_one]
  ring

theorem parameterPower_hasFDerivWithinAt_zero (z : ℝ) :
    HasFDerivWithinAt (fun p : ℝ×ℝ => parameterPower p.1 p.2)
      (parameterPowerFirstVariation z) {p | 0 ≤ p.1} (0,z) := by
  apply (parameterPowerExtension_hasFDerivAt_zero z).hasFDerivWithinAt.congr_of_eventuallyEq
    (parameterPower_eventually_extension z)
  simp [parameterPowerExtension,parameterPower_zero,logQuotient_zero]

theorem parameterPower_curve_hasDerivWithinAt_zero {z : ℝ → ℝ} {Z a : ℝ}
    (ha : 0 ≤ a) (hz : HasDerivWithinAt z Z (Ici 0) 0) :
    HasDerivWithinAt (fun ρ => parameterPower (a*ρ) (z ρ))
      (Real.exp (z 0)*(Z-a*(z 0)^2/2)) (Ici 0) 0 := by
  have hρ : HasDerivWithinAt (fun ρ : ℝ => a*ρ) a (Ici 0) 0 := by
    convert! (hasDerivWithinAt_id (0:ℝ) (Ici 0)).const_mul a using 1
    simp only [mul_one]
  have he : (0,z 0)=(fun ρ : ℝ => (a*ρ,z ρ)) 0 := by simp only [mul_zero]
  have hh := (parameterPower_hasFDerivWithinAt_zero (z 0)).comp_hasDerivWithinAt_of_eq
    0 (hρ.prodMk hz) (fun ρ hρ => mul_nonneg ha hρ) he
  convert! hh using 1
  rw [parameterPowerFirstVariation_apply]
  ring

end RadialPower

#print axioms RadialPower.parameterPowerExtension_hasFDerivAt_zero
#print axioms RadialPower.parameterPower_hasFDerivWithinAt_zero
#print axioms RadialPower.parameterPower_curve_hasDerivWithinAt_zero
