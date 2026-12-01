import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology
namespace RadialPower.ReducedEquations

/-- A genuine invertible derivative at a zero supplies a quantitative
local gradient lower bound. The estimate is deduced from the derivative
remainder, without a lower-bound hypothesis. -/
theorem nondegenerate_zero_local_inverse_bound {E:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F:E→E} {a:E} (H:E≃L[ℝ]E)
    (hzero:F a=0) (hder:HasFDerivAt F H.toContinuousLinearMap a) :
    ∃r C:ℝ,0<r ∧ 0<C ∧ ∀x∈ball a r,‖x-a‖≤C*‖F x‖ := by
  let B:=H.symm.toContinuousLinearMap
  let K:=‖B‖+1
  have hK:0<K:=by dsimp [K]; positivity
  have hBK:‖B‖≤K:=by dsimp [K]; linarith
  have hsmall:∀ᶠx in 𝓝 a,‖F x-F a-H.toContinuousLinearMap (x-a)‖≤
      (4*K)⁻¹*‖x-a‖:=hder.isLittleO.bound (by positivity)
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp hsmall
  refine ⟨r,2*K,hr,by positivity,?_⟩
  intro x hx
  have hid:B (F x-F a-H.toContinuousLinearMap (x-a))=B (F x)-(x-a):=by
    simp [B,hzero]
  have hrem:‖B (F x)-(x-a)‖≤‖x-a‖/4:=by
    calc
      _ = ‖B (F x-F a-H.toContinuousLinearMap (x-a))‖:=by rw [hid]
      _ ≤ ‖B‖*‖F x-F a-H.toContinuousLinearMap (x-a)‖:=B.le_opNorm _
      _ ≤ K*((4*K)⁻¹*‖x-a‖):=mul_le_mul hBK (hball hx) (norm_nonneg _) hK.le
      _ = ‖x-a‖/4:=by field_simp [hK.ne']
  have hbound:‖B (F x)‖≤K*‖F x‖:=(B.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hBK (norm_nonneg _))
  have ht:=norm_add_le (x-a-B (F x)) (B (F x))
  rw [sub_add_cancel,norm_sub_rev (x-a) (B (F x))] at ht
  have hnonneg : 0 ≤ K * ‖F x‖ := mul_nonneg hK.le (norm_nonneg _)
  nlinarith only [ht, hrem, hbound, hnonneg]

end RadialPower.ReducedEquations

