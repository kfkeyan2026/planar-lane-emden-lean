import FiniteTailIntegralIdentity
import FiniteTailSourceIdentification
import FiniteExpansionNamedCoefficientC1
import FinitePowerTail

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

def finiteValueTailU (z : ℝ×(ℝ×ℝ)) (r : ℝ) : ℝ :=
  (finiteProfileMap z.1 z.2.1 z.2.2 r).1+
    (finiteCoefficientMap z.1 z.2.1 z.2.2).1.1*Real.log r-
    (finiteCoefficientMap z.1 z.2.1 z.2.2).2.1

def finiteValueTailV (z : ℝ×(ℝ×ℝ)) (r : ℝ) : ℝ :=
  (finiteProfileMap z.1 z.2.1 z.2.2 r).2+
    (finiteCoefficientMap z.1 z.2.1 z.2.2).1.2*Real.log r-
    (finiteCoefficientMap z.1 z.2.1 z.2.2).2.2

def finiteRadialTailU (z : ℝ×(ℝ×ℝ)) (r : ℝ) : ℝ :=
  deriv (fun t => (finiteProfileMap z.1 z.2.1 z.2.2 t).1) r+
    (finiteCoefficientMap z.1 z.2.1 z.2.2).1.1/r

def finiteRadialTailV (z : ℝ×(ℝ×ℝ)) (r : ℝ) : ℝ :=
  deriv (fun t => (finiteProfileMap z.1 z.2.1 z.2.2 t).2) r+
    (finiteCoefficientMap z.1 z.2.1 z.2.2).1.2/r

/-- Both sources are the literal finite-IVP sources throughout the actual
large-exponent domain, including beyond their positivity thresholds. -/
theorem finiteSourceMap_eq_actual {z : ℝ×(ℝ×ℝ)}
    (hρ : 0 < z.1) (hp : 1 < 1/z.1) (hq : 1 < z.2.1/z.1) :
    let a := globalPowerSolution (1/z.1) (z.2.1/z.1) z.2.2 hp hq
    (∀ r, finiteSourceMapV z r=powerSource (1/z.1) (a.v r)) ∧
    (∀ r, finiteSourceMapU z r=powerSource (z.2.1/z.1) (a.u r)) := by
  have hκ : 0 < z.2.1 := by
    have hh := (lt_div_iff₀ hρ).mp hq
    nlinarith
  constructor
  · intro r
    simp only [finiteSourceMapV,finiteProfileMap_eq _ _ _ _ hp hq]
    exact parameterPower_eq_source hρ _
  · intro r
    simp only [finiteSourceMapU,finiteProfileMap_eq _ _ _ _ hp hq]
    rw [parameterPower_eq_source (div_pos hρ hκ)]
    simp only [one_div_div]

/-- Exact identities for the actual canonical value and radial-derivative
remainders. Full and tail integrals are genuine integrable functions. -/
theorem finite_actual_tail_integral_identities {z : ℝ×(ℝ×ℝ)}
    (hρ : 0 < z.1) (hp : 1 < 1/z.1) (hq : 1 < z.2.1/z.1)
    (hstart : -(z.2.1/z.1) < z.2.2) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t => t*finiteSourceMapV z t) (Ioi 0) ∧
    IntegrableOn (fun t => t*finiteSourceMapU z t) (Ioi 0) ∧
    IntegrableOn (fun t => t*Real.log t*finiteSourceMapV z t) (Ioi 0) ∧
    IntegrableOn (fun t => t*Real.log t*finiteSourceMapU z t) (Ioi 0) ∧
    finiteValueTailU z r=-(∫ t in Ioi r,t*Real.log (t/r)*finiteSourceMapV z t) ∧
    finiteValueTailV z r=-(∫ t in Ioi r,t*Real.log (t/r)*finiteSourceMapU z t) ∧
    finiteRadialTailU z r=(∫ t in Ioi r,t*finiteSourceMapV z t)/r ∧
    finiteRadialTailV z r=(∫ t in Ioi r,t*finiteSourceMapU z t)/r := by
  let a := globalPowerSolution (1/z.1) (z.2.1/z.1) z.2.2 hp hq
  have hsrc := finiteSourceMap_eq_actual hρ hp hq
  have htail := a.exact_logarithmic_tail (zero_lt_one.trans hp) (zero_lt_one.trans hq) hstart
  have hiV := htail.1
  have hiU := htail.2.1
  have hjV := htail.2.2.1
  have hjU := htail.2.2.2.1
  have hcV : ContinuousOn (fun t => powerSource (1/z.1) (a.v t)) (Ici 0) := by
    convert! a.equation_u.continuous_source.neg using 1
    funext t
    simp
  have hcU : ContinuousOn (fun t => powerSource (z.2.1/z.1) (a.u t)) (Ici 0) := by
    convert! a.equation_v.continuous_source.neg using 1
    funext t
    simp
  have hvU := a.equation_u.tail_value_integral_identity hcV hiV hjV hr
  have hvV := a.equation_v.tail_value_integral_identity hcU hiU hjU hr
  have hdU := a.equation_u.tail_derivative_integral_identity hiV hr
  have hdV := a.equation_v.tail_derivative_integral_identity hiU hr
  have hidU : deriv a.u r+massA a/r=(∫ t in Ioi r,t*powerSource (1/z.1) (a.v t))/r := by
    apply (eq_div_iff hr.ne').mpr
    dsimp [massA]
    field_simp
    nlinarith [hdU]
  have hidV : deriv a.v r+massB a/r=(∫ t in Ioi r,t*powerSource (z.2.1/z.1) (a.u t))/r := by
    apply (eq_div_iff hr.ne').mpr
    dsimp [massB]
    field_simp
    nlinarith [hdV]
  simp_rw [hsrc.1,hsrc.2]
  refine ⟨hiV,hiU,hjV,hjU,?_,?_,?_,?_⟩
  · unfold finiteValueTailU
    rw [finiteProfileMap_eq _ _ _ _ hp hq,finiteCoefficientMap_eq_named _ _ _ hp hq]
    change a.u r+massA a*Real.log r-tailC a=-(∫ t in Ioi r,t*Real.log (t/r)*powerSource (1/z.1) (a.v t))
    simpa only [massA,tailC,a.initial_u] using hvU
  · unfold finiteValueTailV
    rw [finiteProfileMap_eq _ _ _ _ hp hq,finiteCoefficientMap_eq_named _ _ _ hp hq]
    change a.v r+massB a*Real.log r-tailD a=-(∫ t in Ioi r,t*Real.log (t/r)*powerSource (z.2.1/z.1) (a.u t))
    simpa only [massB,tailD,a.initial_v,zero_add] using hvV
  · unfold finiteRadialTailU
    simp_rw [finiteProfileMap_eq _ _ _ _ hp hq,finiteCoefficientMap_eq_named _ _ _ hp hq]
    exact hidU
  · unfold finiteRadialTailV
    simp_rw [finiteProfileMap_eq _ _ _ _ hp hq,finiteCoefficientMap_eq_named _ _ _ hp hq]
    exact hidV

end RadialPower

#print axioms RadialPower.finiteSourceMap_eq_actual
#print axioms RadialPower.finite_actual_tail_integral_identities
