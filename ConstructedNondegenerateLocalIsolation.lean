import LinearBorderedFredholm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.Nondegenerate

/-- Actual C1 and a compact-perturbation derivative with zero kernel give
local isolation. Surjectivity and the bounded inverse are derived by the
Fredholm alternative, rather than supplied as extra hypotheses. -/
theorem local_isolation_of_compact_derivative_kernel
    {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (F:X→X) (K:X→L[ℝ]X) {a:X}
    (hF:ContDiffAt ℝ 1 F a)
    (hD:HasFDerivAt F (ContinuousLinearMap.id ℝ X-K) a)
    (hK:IsCompactOperator K)
    (hker:∀w:X,(ContinuousLinearMap.id ℝ X-K) w=0 → w=0) :
    ∃r:ℝ,0<r ∧ ∀b∈ball a r,F b=F a → b=a := by
  have hfix:∀x:X,K x=x → x=0:=by
    intro x hx
    apply hker x
    simp only [sub_apply,ContinuousLinearMap.id_apply,hx,sub_self]
  have hbij:Function.Bijective (ContinuousLinearMap.id ℝ X-K):=
    ProjectedLinear.compact_fixed_point_inverse K hK hfix
  let e:X≃L[ℝ]X:=ContinuousLinearEquiv.ofBijective (ContinuousLinearMap.id ℝ X-K)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hs:HasStrictFDerivAt F e.toContinuousLinearMap a:=
    hF.hasStrictFDerivAt' hD (by norm_num)
  let φ:=hs.toOpenPartialHomeomorph F
  have ha:a∈φ.source:=hs.mem_toOpenPartialHomeomorph_source
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (φ.open_source.mem_nhds ha)
  refine ⟨r,hr,?_⟩
  intro b hb he
  exact φ.injOn (hball hb) ha he

end RadialPower.Nondegenerate
