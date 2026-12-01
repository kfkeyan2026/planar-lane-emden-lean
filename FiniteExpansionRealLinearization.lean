import FiniteExpansionSquaredPotential
import RadialComplexImplicitLinear
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

namespace RadialShooting

def realProfileCLM : LogProfileSpace →L[ℝ] LogProfileSpace :=
  (Complex.ofRealCLM.comp Complex.reCLM).compLeftContinuousBounded (Ici (0:ℝ))

theorem realProfileCLM_apply (y : LogProfileSpace) (r : Ici (0:ℝ)) :
    realProfileCLM y r=((y r).re:ℂ) := rfl

theorem realProfileCLM_norm_apply (y : LogProfileSpace) : ‖realProfileCLM y‖ ≤ ‖y‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg y)).mpr
  intro r
  rw [realProfileCLM_apply,Complex.norm_real,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (y.norm_coe_le_norm r)

theorem realProfileCLM_norm : ‖realProfileCLM‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  simpa only [one_mul] using realProfileCLM_norm_apply y

theorem ComplexPotentialData.squaredPotential_zero_slice (d : ComplexPotentialData)
    {y : LogProfileSpace} (hy : ‖y‖ < d.radius) :
    d.squaredPotential (0,y)=d.potential (realProfileCLM y) := by
  apply BoundedContinuousFunction.ext
  intro r
  rw [d.squaredPotential_apply (p := ((0:ℝ),y)) hy.le,
    d.potential_apply (y := realProfileCLM y) ((realProfileCLM_norm_apply y).trans_lt hy)]
  congr 2
  funext t
  simp only [ComplexPotentialData.squaredSource,pow_two,mul_zero,
    RadialPower.parameterPower_zero,ComplexPotentialData.powerArgument,
    ComplexPotentialData.source,profileExtend,realProfileCLM_apply]
  rw [←Complex.ofReal_mul,←Complex.ofReal_add,←Complex.ofReal_exp]

def ComplexPotentialData.realPotentialLinear (d : ComplexPotentialData) :
    LogProfileSpace →L[ℝ] LogProfileSpace :=
  ((d.derivativeCandidate 0).restrictScalars ℝ).comp realProfileCLM

theorem ComplexPotentialData.squaredPotential_zero_slice_hasFDerivAt (d : ComplexPotentialData) :
    HasFDerivAt (fun y => d.squaredPotential (0,y)) d.realPotentialLinear 0 := by
  have hd := (d.potential_hasFDerivAt (y := 0)
    (by simpa only [norm_zero] using d.radius_pos)).restrictScalars ℝ
  have hD : HasFDerivAt (fun y => d.potential (realProfileCLM y)) d.realPotentialLinear 0 := by
    convert! hd.comp (0:LogProfileSpace) realProfileCLM.hasFDerivAt using 1
  apply hD.congr_of_eventuallyEq
  filter_upwards [continuous_norm.continuousAt.eventually
    (Iio_mem_nhds (show ‖(0:LogProfileSpace)‖ < d.radius by simpa using d.radius_pos))] with y hy
  exact d.squaredPotential_zero_slice hy

theorem ComplexPotentialData.realPotentialLinear_norm_half (d : ComplexPotentialData)
    (hb : ∀ r ≥ 0, Real.exp (d.base r) ≤ d.B r) :
    ‖d.realPotentialLinear‖ ≤ (1/2:ℝ) := by
  have hd := d.derivativeCandidate_zero_norm_half hb
  calc
    ‖d.realPotentialLinear‖ ≤ ‖(d.derivativeCandidate 0).restrictScalars ℝ‖*‖realProfileCLM‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1/2:ℝ)*1 := by
      gcongr
      · simpa only [ContinuousLinearMap.norm_restrictScalars] using hd
      · exact realProfileCLM_norm
    _ = 1/2 := mul_one _

def realNegativeOffDiagonal (A B : LogProfileSpace →L[ℝ] LogProfileSpace) :
    ComplexProfilePair →L[ℝ] ComplexProfilePair :=
  (-(B.comp (ContinuousLinearMap.snd ℝ LogProfileSpace LogProfileSpace))).prod
    (-(A.comp (ContinuousLinearMap.fst ℝ LogProfileSpace LogProfileSpace)))

theorem realNegativeOffDiagonal_norm_half (A B : LogProfileSpace →L[ℝ] LogProfileSpace)
    (hA : ‖A‖ ≤ (1/2:ℝ)) (hB : ‖B‖ ≤ (1/2:ℝ)) :
    ‖realNegativeOffDiagonal A B‖ ≤ (1/2:ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  change ‖(-B y.2,-A y.1)‖ ≤ _
  rw [Prod.norm_def,norm_neg,norm_neg]
  apply max_le
  · exact (B.le_opNorm y.2).trans ((mul_le_mul_of_nonneg_right hB (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le y) (by norm_num)))
  · exact (A.le_opNorm y.1).trans ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le y) (by norm_num)))

theorem realNegativeOffDiagonal_one_sub_invertible (A B : LogProfileSpace →L[ℝ] LogProfileSpace)
    (hA : ‖A‖ ≤ (1/2:ℝ)) (hB : ‖B‖ ≤ (1/2:ℝ)) :
    (1-realNegativeOffDiagonal A B).IsInvertible := by
  obtain ⟨u,hu⟩ := isUnit_one_sub_of_norm_lt_one
    (x := realNegativeOffDiagonal A B)
    ((realNegativeOffDiagonal_norm_half A B hA hB).trans_lt (by norm_num))
  exact ⟨ContinuousLinearEquiv.ofUnit u,hu⟩

def squaredZeroSliceEquation (dU dV : ComplexPotentialData) (y : ComplexProfilePair) :
    ComplexProfilePair :=
  (y.1+dV.squaredPotential (0,y.2)-dV.squaredPotential 0,
    y.2+dU.squaredPotential (0,y.1)-dU.squaredPotential 0)

theorem squaredZeroSliceEquation_hasFDerivAt (dU dV : ComplexPotentialData) :
    HasFDerivAt (squaredZeroSliceEquation dU dV)
      (1-realNegativeOffDiagonal dU.realPotentialLinear dV.realPotentialLinear) 0 := by
  have h1 := (ContinuousLinearMap.fst ℝ LogProfileSpace LogProfileSpace).hasFDerivAt
    (x := (0:ComplexProfilePair))
  have h2 := (ContinuousLinearMap.snd ℝ LogProfileSpace LogProfileSpace).hasFDerivAt
    (x := (0:ComplexProfilePair))
  have hh := ((h1.add (dV.squaredPotential_zero_slice_hasFDerivAt.comp 0 h2)).sub_const
    (dV.squaredPotential 0)).prodMk
    ((h2.add (dU.squaredPotential_zero_slice_hasFDerivAt.comp 0 h1)).sub_const
      (dU.squaredPotential 0))
  convert! hh using 1
  apply ContinuousLinearMap.ext
  intro y
  apply Prod.ext
  · change y.1 - -dV.realPotentialLinear y.2=y.1+dV.realPotentialLinear y.2
    exact sub_neg_eq_add _ _
  · change y.2 - -dU.realPotentialLinear y.1=y.2+dU.realPotentialLinear y.1
    exact sub_neg_eq_add _ _

theorem Solution.actual_squared_zero_slice_invertible {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) :
    (fderiv ℝ (squaredZeroSliceEquation (sol.complexPotentialDataU hs)
      (sol.complexPotentialDataV hs)) 0).IsInvertible := by
  rw [(squaredZeroSliceEquation_hasFDerivAt _ _).fderiv]
  apply realNegativeOffDiagonal_one_sub_invertible
  · apply ComplexPotentialData.realPotentialLinear_norm_half
    intro r _
    change Real.exp (sol.u r) ≤ Real.exp (sol.u r)+Real.exp (sol.v r)
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · apply ComplexPotentialData.realPotentialLinear_norm_half
    intro r _
    change Real.exp (sol.v r) ≤ Real.exp (sol.u r)+Real.exp (sol.v r)
    exact le_add_of_nonneg_left (Real.exp_pos _).le

end RadialShooting

#print axioms RadialShooting.ComplexPotentialData.squaredPotential_zero_slice_hasFDerivAt
#print axioms RadialShooting.ComplexPotentialData.realPotentialLinear_norm_half
#print axioms RadialShooting.Solution.actual_squared_zero_slice_invertible
