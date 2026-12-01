import NonlinearBCFAugmentedMap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped ContDiff BoundedContinuousFunction
namespace RadialPower.TubeModulation
open NonlinearFixedPoint
variable {X S ι:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace S] [Fintype ι]
local notation "BCF" => S →ᵇ ℝ

/-- The literal moving-test moments of the discrepancy from the actual
background. The input pair z is fixed and needs no spatial differentiability. -/
def modulationMomentMap (I:BCF→L[ℝ]ℝ) (z:BCF×BCF)
    (Q:X→ι→BCF) (W:X→BCF×BCF) (ξ:X) : ι→ℝ :=
  fun μ=>I (Q ξ μ*(z.1+z.2-((W ξ).1+(W ξ).2)))

def modulationMomentDerivative (I:BCF→L[ℝ]ℝ) (z w:BCF×BCF) (q:ι→BCF)
    (DQ:X→L[ℝ](ι→BCF)) (DW:X→L[ℝ](BCF×BCF)) : X→L[ℝ](ι→ℝ) :=
  ContinuousLinearMap.pi (fun μ=>I.comp
    (q μ • (0-((ContinuousLinearMap.fst ℝ BCF BCF).comp DW+
      (ContinuousLinearMap.snd ℝ BCF BCF).comp DW))+
      (z.1+z.2-(w.1+w.2)) • ((ContinuousLinearMap.proj μ).comp DQ)))

theorem modulationMomentMap_hasFDerivAt (I:BCF→L[ℝ]ℝ) (z:BCF×BCF)
    {Q:X→ι→BCF} {W:X→BCF×BCF} {ξ:X}
    {DQ:X→L[ℝ](ι→BCF)} {DW:X→L[ℝ](BCF×BCF)}
    (hQ:HasFDerivAt Q DQ ξ) (hW:HasFDerivAt W DW ξ) :
    HasFDerivAt (modulationMomentMap I z Q W)
      (modulationMomentDerivative I z (W ξ) (Q ξ) DQ DW) ξ := by
  apply hasFDerivAt_pi.mpr
  intro μ
  have hq:=((ContinuousLinearMap.proj μ).hasFDerivAt).comp ξ hQ
  have hr:HasFDerivAt (fun β:X=>z.1+z.2-((W β).1+(W β).2))
      (0-((ContinuousLinearMap.fst ℝ BCF BCF).comp DW+
        (ContinuousLinearMap.snd ℝ BCF BCF).comp DW)) ξ:=
    (hasFDerivAt_const (𝕜:=ℝ) (z.1+z.2) ξ).sub (hW.fst.add hW.snd)
  exact I.hasFDerivAt.comp ξ (hq.mul hr)

omit [Fintype ι] in
/-- Exact derivative splitting: derivative of the moving tests times the
discrepancy, minus the true background tangent moment. -/
theorem modulationMomentDerivative_apply (I:BCF→L[ℝ]ℝ) (z w:BCF×BCF) (q:ι→BCF)
    (DQ:X→L[ℝ](ι→BCF)) (DW:X→L[ℝ](BCF×BCF)) (v:X) (μ:ι) :
    modulationMomentDerivative I z w q DQ DW v μ=
      I (DQ v μ*(z.1+z.2-(w.1+w.2))-q μ*((DW v).1+(DW v).2)) := by
  change I (q μ*(0-((DW v).1+(DW v).2))+
    (z.1+z.2-(w.1+w.2))*DQ v μ)=_
  congr 1
  ring

theorem modulationMomentMap_fderiv_apply (I:BCF→L[ℝ]ℝ) (z:BCF×BCF)
    {Q:X→ι→BCF} {W:X→BCF×BCF} {ξ:X}
    (hQ:DifferentiableAt ℝ Q ξ) (hW:DifferentiableAt ℝ W ξ) (v:X) (μ:ι) :
    fderiv ℝ (modulationMomentMap I z Q W) ξ v μ=
      I (fderiv ℝ Q ξ v μ*(z.1+z.2-((W ξ).1+(W ξ).2))-
        Q ξ μ*((fderiv ℝ W ξ v).1+(fderiv ℝ W ξ v).2)) := by
  rw [(modulationMomentMap_hasFDerivAt I z hQ.hasFDerivAt hW.hasFDerivAt).fderiv]
  exact modulationMomentDerivative_apply I z (W ξ) (Q ξ) _ _ v μ

theorem modulationMomentMap_contDiffOn (I:BCF→L[ℝ]ℝ) (z:BCF×BCF)
    {Q:X→ι→BCF} {W:X→BCF×BCF} {O:Set X}
    (hQ:ContDiffOn ℝ 1 Q O) (hW:ContDiffOn ℝ 1 W O) :
    ContDiffOn ℝ 1 (modulationMomentMap I z Q W) O := by
  apply contDiffOn_pi.mpr
  intro μ
  have hq:ContDiffOn ℝ 1 (fun ξ=>Q ξ μ) O:=
    ((ContinuousLinearMap.proj μ : (ι→BCF)→L[ℝ]BCF).contDiff.comp_contDiffOn hQ)
  exact I.contDiff.comp_contDiffOn
    (hq.mul (contDiffOn_const.sub (hW.fst.add hW.snd)))

end RadialPower.TubeModulation
