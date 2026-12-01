import PaperGroundStateGreenIdentification
import Mathlib.MeasureTheory.Function.Holder

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
variable {X:Type*} [MeasurableSpace X] (μ:Measure X)

/-- Multiplication by the actual essentially bounded real weight on the
domain L² space. -/
def mulL2 (b:X→ℝ) (hb:MemLp b ∞ μ):Lp ℝ 2 μ→L[ℝ]Lp ℝ 2 μ:=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 (hb.toLp b)

theorem mulL2_ae (b:X→ℝ) (hb:MemLp b ∞ μ) (f:Lp ℝ 2 μ):
    mulL2 μ b hb f=ᵐ[μ]fun x=>b x*f x:=by
  filter_upwards [ContinuousLinearMap.coeFn_holder (r:=2) (ContinuousLinearMap.mul ℝ ℝ)
    (hb.toLp b) f,hb.coeFn_toLp] with x hx he
  exact hx.trans (by simp only[he,ContinuousLinearMap.mul_apply'])

theorem mulL2_inner (b:X→ℝ) (hb:MemLp b ∞ μ) (f g:Lp ℝ 2 μ):
    inner ℝ (mulL2 μ b hb f) g=∫x,b x*f x*g x∂μ:=by
  rw[L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulL2_ae μ b hb f] with x hx
  simp only[hx,Real.inner_apply]

theorem mulL2_adjoint (b:X→ℝ) (hb:MemLp b ∞ μ):
    (mulL2 μ b hb).adjoint=mulL2 μ b hb:=by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  rw[adjoint_inner_left,mulL2_inner,real_inner_comm,mulL2_inner]
  apply integral_congr_ae
  exact Eventually.of_forall fun _=>by ring

theorem mulL2_norm_le (b:X→ℝ) (hb:MemLp b ∞ μ) {B:ℝ} (hB:0≤B)
    (hbound:∀ᵐx∂μ,|b x|≤B):‖mulL2 μ b hb‖≤B:=by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulL2_ae μ b hb f,hbound] with x hx he
  rw[hx,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

end PlanarArxiv.GroundStateEnergy
