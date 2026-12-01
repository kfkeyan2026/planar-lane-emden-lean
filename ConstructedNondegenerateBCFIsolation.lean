import ConstructedNondegenerateLocalIsolation
import NonlinearBCFAugmentedDerivative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.Nondegenerate
open NonlinearFixedPoint ProjectedLinear
variable {S:Type*} [TopologicalSpace S] [CompactSpace S]
local notation "BCF" => S →ᵇ ℝ

/-- Literal positive-power Dirichlet residual on the complete supremum space. -/
def bcfDirichletResidual (p q:ℝ) (hp:1<p) (hq:1<q)
    (G:BCF→L[ℝ]BCF) (a:BCF×BCF) : BCF×BCF :=
  (a.1-G (bcfPositivePower p hp a.2),a.2-G (bcfPositivePower q hq a.1))

def bcfDirichletCompactPart (p q:ℝ) (hp:1<p) (hq:1<q)
    (G:BCF→L[ℝ]BCF) (a:BCF×BCF) : (BCF×BCF)→L[ℝ](BCF×BCF) :=
  (G.comp ((ContinuousLinearMap.mul ℝ BCF (bcfPowerCoefficient p hp a.2)).comp
    (ContinuousLinearMap.snd ℝ BCF BCF))).prod
  (G.comp ((ContinuousLinearMap.mul ℝ BCF (bcfPowerCoefficient q hq a.1)).comp
    (ContinuousLinearMap.fst ℝ BCF BCF)))

theorem bcfDirichletResidual_contDiff (p q:ℝ) (hp:1<p) (hq:1<q)
    (G:BCF→L[ℝ]BCF) : ContDiff ℝ 1 (bcfDirichletResidual p q hp hq G) := by
  have hpw:ContDiff ℝ 1 (bcfPositivePower (X:=S) p hp):=
    max_rpow_bcfComposition_contDiff_one hp
  have hqw:ContDiff ℝ 1 (bcfPositivePower (X:=S) q hq):=
    max_rpow_bcfComposition_contDiff_one hq
  exact (contDiff_fst.sub (G.contDiff.comp (hpw.comp contDiff_snd))).prodMk
    (contDiff_snd.sub (G.contDiff.comp (hqw.comp contDiff_fst)))

theorem bcfDirichletResidual_hasFDerivAt (p q:ℝ) (hp:1<p) (hq:1<q)
    (G:BCF→L[ℝ]BCF) (a:BCF×BCF) :
    HasFDerivAt (bcfDirichletResidual p q hp hq G)
      (ContinuousLinearMap.id ℝ (BCF×BCF)-bcfDirichletCompactPart p q hp hq G a) a := by
  have hu:HasFDerivAt (fun z:BCF×BCF=>z.1) (ContinuousLinearMap.fst ℝ BCF BCF) a:=
    hasFDerivAt_fst
  have hv:HasFDerivAt (fun z:BCF×BCF=>z.2) (ContinuousLinearMap.snd ℝ BCF BCF) a:=
    hasFDerivAt_snd
  have hpw:=(hasFDerivAt_bcfComposition (fun t:ℝ=>(max t 0)^p)
    (max_rpow_contDiff_one hp) a.2).comp a hv
  have hqw:=(hasFDerivAt_bcfComposition (fun t:ℝ=>(max t 0)^q)
    (max_rpow_contDiff_one hq) a.1).comp a hu
  convert (hu.sub (G.hasFDerivAt.comp a hpw)).prodMk
    (hv.sub (G.hasFDerivAt.comp a hqw)) using 1 <;> ext h <;> rfl

theorem bcfDirichletCompactPart_isCompact (p q:ℝ) (hp:1<p) (hq:1<q)
    (G:BCF→L[ℝ]BCF) (hG:IsCompactOperator G) (a:BCF×BCF) :
    IsCompactOperator (bcfDirichletCompactPart p q hp hq G a) := by
  apply compact_clm_pair <;> exact hG.comp_clm _

/-- For the literal nonsymmetric positive-power equation, zero kernel
alone implies isolation in its actual supremum norm. The compact
Dirichlet operator supplies the missing surjectivity internally. -/
theorem bcfDirichlet_solution_isolated (p q:ℝ) (hp:1<p) (hq:1<q)
    (G:BCF→L[ℝ]BCF) (hG:IsCompactOperator G) (a:BCF×BCF)
    (hker:∀w:BCF×BCF,
      w.1=G (bcfPowerCoefficient p hp a.2*w.2) →
      w.2=G (bcfPowerCoefficient q hq a.1*w.1) → w=0) :
    ∃r:ℝ,0<r ∧ ∀b∈ball a r,
      bcfDirichletResidual p q hp hq G b=bcfDirichletResidual p q hp hq G a → b=a := by
  apply local_isolation_of_compact_derivative_kernel
    (bcfDirichletResidual p q hp hq G) (bcfDirichletCompactPart p q hp hq G a)
    (bcfDirichletResidual_contDiff p q hp hq G).contDiffAt
    (bcfDirichletResidual_hasFDerivAt p q hp hq G a)
    (bcfDirichletCompactPart_isCompact p q hp hq G hG a)
  intro w hw
  have hu:=congrArg Prod.fst hw
  have hv:=congrArg Prod.snd hw
  change w.1-G (bcfPowerCoefficient p hp a.2*w.2)=0 at hu
  change w.2-G (bcfPowerCoefficient q hq a.1*w.1)=0 at hv
  exact hker w (sub_eq_zero.mp hu) (sub_eq_zero.mp hv)

end RadialPower.Nondegenerate
