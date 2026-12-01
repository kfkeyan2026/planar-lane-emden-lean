import RadialComplexImplicitLinear
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

def ComplexPotentialData.reciprocalWeight (d : ComplexPotentialData) : LogProfileSpace := by
  refine BoundedContinuousFunction.ofNormedAddCommGroup
    (fun r : Ici (0:ℝ) => (1:ℂ)/(globalLogWeight d.B r:ℂ)) ?_ 1 ?_
  · apply continuous_const.div
    · exact Complex.continuous_ofReal.comp
        ((globalLogWeight_continuousOn d.B_continuous).comp_continuous continuous_subtype_val
          (fun r => r.property))
    · intro r
      exact Complex.ofReal_ne_zero.mpr (globalLogWeight_pos d.B r.property).ne'
  · intro r
    rw [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (globalLogWeight_pos d.B r.property)]
    apply (div_le_one (globalLogWeight_pos d.B r.property)).mpr
    exact (radialLogWeight_ge_one r.property).trans
      (globalLogWeight_comparable d.B_nonneg d.B_integrable r.property).1

theorem ComplexPotentialData.reciprocalWeight_apply (d : ComplexPotentialData) (r : Ici (0:ℝ)) :
    d.reciprocalWeight r = (1:ℂ)/(globalLogWeight d.B r:ℂ) := rfl

/-- The complex parameter is the change in the first central value.
Subtracting the base potentials makes the zero profile solve the equation
at parameter zero. -/
def complexImplicitEquation (dU dV : ComplexPotentialData) (z : ℂ × ComplexProfilePair) :
    ComplexProfilePair :=
  (z.2.1+dV.potential z.2.2-dV.potential 0-z.1 • dU.reciprocalWeight,
    z.2.2+dU.potential z.2.1-dU.potential 0)

theorem complexImplicitEquation_zero (dU dV : ComplexPotentialData) :
    complexImplicitEquation dU dV 0 = 0 := by simp [complexImplicitEquation]

def parameterProfileCLM (d : ComplexPotentialData) : ℂ →L[ℂ] LogProfileSpace :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight d.reciprocalWeight

def profileFirstCLM : (ℂ × ComplexProfilePair) →L[ℂ] LogProfileSpace :=
  (ContinuousLinearMap.fst ℂ LogProfileSpace LogProfileSpace).comp
    (ContinuousLinearMap.snd ℂ ℂ ComplexProfilePair)

def profileSecondCLM : (ℂ × ComplexProfilePair) →L[ℂ] LogProfileSpace :=
  (ContinuousLinearMap.snd ℂ LogProfileSpace LogProfileSpace).comp
    (ContinuousLinearMap.snd ℂ ℂ ComplexProfilePair)

def complexImplicitDerivative (dU dV : ComplexPotentialData) :
    (ℂ × ComplexProfilePair) →L[ℂ] ComplexProfilePair :=
  (profileFirstCLM+(dV.derivativeCandidate 0).comp profileSecondCLM-
    (parameterProfileCLM dU).comp (ContinuousLinearMap.fst ℂ ℂ ComplexProfilePair)).prod
  (profileSecondCLM+(dU.derivativeCandidate 0).comp profileFirstCLM)

theorem complexImplicitEquation_hasFDerivAt (dU dV : ComplexPotentialData) :
    HasFDerivAt (complexImplicitEquation dU dV) (complexImplicitDerivative dU dV) 0 := by
  have hU := dU.potential_hasFDerivAt (y := 0) (by simpa only [norm_zero] using dU.radius_pos)
  have hV := dV.potential_hasFDerivAt (y := 0) (by simpa only [norm_zero] using dV.radius_pos)
  have h1 := profileFirstCLM.hasFDerivAt (x := (0 : ℂ × ComplexProfilePair))
  have h2 := profileSecondCLM.hasFDerivAt (x := (0 : ℂ × ComplexProfilePair))
  have hp := ((parameterProfileCLM dU).comp (ContinuousLinearMap.fst ℂ ℂ ComplexProfilePair)).hasFDerivAt (x := (0 : ℂ × ComplexProfilePair))
  exact (((h1.add (hV.comp 0 h2)).sub_const (dV.potential 0)).sub hp).prodMk
    ((h2.add (hU.comp 0 h1)).sub_const (dU.potential 0))

theorem complexImplicitEquation_contDiffAt_one (dU dV : ComplexPotentialData) :
    ContDiffAt ℂ 1 (complexImplicitEquation dU dV) 0 := by
  have hU := dU.potential_contDiffAt_one (y := 0) (by simpa only [norm_zero] using dU.radius_pos)
  have hV := dV.potential_contDiffAt_one (y := 0) (by simpa only [norm_zero] using dV.radius_pos)
  have h1 : ContDiffAt ℂ 1 (fun z : ℂ × ComplexProfilePair => z.2.1) 0 :=
    profileFirstCLM.contDiff.contDiffAt
  have h2 : ContDiffAt ℂ 1 (fun z : ℂ × ComplexProfilePair => z.2.2) 0 :=
    profileSecondCLM.contDiff.contDiffAt
  have hp : ContDiffAt ℂ 1 (fun z : ℂ × ComplexProfilePair => z.1 • dU.reciprocalWeight) 0 :=
    ((parameterProfileCLM dU).comp (ContinuousLinearMap.fst ℂ ℂ ComplexProfilePair)).contDiff.contDiffAt
  exact (((h1.add (hV.comp 0 h2)).sub contDiffAt_const).sub hp).prodMk
    ((h2.add (hU.comp 0 h1)).sub contDiffAt_const)

theorem complexImplicitEquation_partial (dU dV : ComplexPotentialData) :
    fderiv ℂ (complexImplicitEquation dU dV) 0 ∘L
      ContinuousLinearMap.inr ℂ ℂ ComplexProfilePair =
    1-negativeOffDiagonal (dU.derivativeCandidate 0) (dV.derivativeCandidate 0) := by
  rw [(complexImplicitEquation_hasFDerivAt dU dV).fderiv]
  apply ContinuousLinearMap.ext
  intro y
  apply Prod.ext
  · change y.1+dV.derivativeCandidate 0 y.2-(0:ℂ) • dU.reciprocalWeight =
      y.1- -dV.derivativeCandidate 0 y.2
    simp only [zero_smul,sub_zero,sub_neg_eq_add]
  · change y.2+dU.derivativeCandidate 0 y.1 = y.2- -dU.derivativeCandidate 0 y.1
    simp only [sub_neg_eq_add]

theorem Solution.complexImplicitEquation_partial_invertible {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) :
    (fderiv ℂ (complexImplicitEquation (sol.complexPotentialDataU hs) (sol.complexPotentialDataV hs)) 0 ∘L
      ContinuousLinearMap.inr ℂ ℂ ComplexProfilePair).IsInvertible := by
  rw [complexImplicitEquation_partial]
  exact sol.actual_complex_linearization_invertible hs

end RadialShooting

#print axioms RadialShooting.complexImplicitEquation_hasFDerivAt
#print axioms RadialShooting.complexImplicitEquation_contDiffAt_one
#print axioms RadialShooting.Solution.complexImplicitEquation_partial_invertible
