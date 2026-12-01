import PaperGroundStateL2Multiplier

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
variable {X:Type*} [MeasurableSpace X] (μ:Measure X)

/-- Bounded multiplicative directions of an actual L² vector. -/
def boundedDirections (e:Lp ℝ 2 μ):Lp ℝ ∞ μ→L[ℝ]Lp ℝ 2 μ:=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 ∞ 2 e

theorem boundedDirections_ae (e:Lp ℝ 2 μ) (k:Lp ℝ ∞ μ):
    boundedDirections μ e k=ᵐ[μ]fun x=>e x*k x:=by
  filter_upwards [ContinuousLinearMap.coeFn_holder (r:=2) (ContinuousLinearMap.mul ℝ ℝ) e k] with x hx
  exact hx

/-- Strict positivity almost everywhere makes bounded multiplicative
directions dense in the full L² space. The proof tests an orthogonal
vector against the bounded sign of its product with the weight. -/
theorem boundedDirections_dense [IsFiniteMeasure μ] (e:Lp ℝ 2 μ) (he:∀ᵐx∂μ,0<e x):
    DenseRange (boundedDirections μ e) := by
  let W:=boundedDirections μ e
  let S:Submodule ℝ (Lp ℝ 2 μ):=LinearMap.range W.toLinearMap
  have horth:Sᗮ=⊥:=by
    apply eq_bot_iff.mpr
    intro y hy
    change y=0
    let A:Set X:={x|0≤e x*y x}
    have hA:MeasurableSet A:=measurableSet_le measurable_const
      ((Lp.stronglyMeasurable e).measurable.mul (Lp.stronglyMeasurable y).measurable)
    let k:X→ℝ:=fun x=>if x∈A then 1 else -1
    have hkm:Measurable k:=measurable_const.piecewise hA measurable_const
    have hk:MemLp k ∞ μ:=MemLp.of_bound hkm.aestronglyMeasurable 1 (Eventually.of_forall fun x=>by
      dsimp[k]
      split_ifs <;> norm_num)
    let kl:=hk.toLp k
    have ht:inner ℝ (W kl) y=0:=(S.mem_orthogonal y).mp hy _ ⟨kl,rfl⟩
    have hi:Integrable (fun x=>e x*y x) μ:=(Lp.memLp e).integrable_mul (Lp.memLp y)
    have hint:(∫x,|e x*y x|∂μ)=0:=by
      rw[←ht,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [boundedDirections_ae μ e kl,hk.coeFn_toLp] with x hx hkx
      rw[hx,hkx,Real.inner_apply]
      dsimp[k]
      by_cases ha:x∈A
      · rw[if_pos ha,abs_of_nonneg ha,mul_one]
      · have hn:e x*y x≤0:=(lt_of_not_ge ha).le
        rw[if_neg ha,abs_of_nonpos hn]
        ring
    have hz:∀ᵐx∂μ,|e x*y x|=0:=
      (integral_eq_zero_iff_of_nonneg (fun x=>abs_nonneg _) hi.norm).mp hint
    apply Lp.ext
    filter_upwards [hz,he,Lp.coeFn_zero ℝ 2 μ] with x hx hp hzero
    rw[hzero]
    exact (mul_eq_zero.mp (abs_eq_zero.mp hx)).resolve_left hp.ne'
  have hs:S.topologicalClosure=⊤:=by
    rw[←S.orthogonal_orthogonal_eq_closure,horth]
    exact Submodule.bot_orthogonal_eq_top
  rw[denseRange_iff_closure_range]
  change (S.topologicalClosure:Set (Lp ℝ 2 μ))=univ
  rw[hs]
  rfl

end PlanarArxiv.GroundStateEnergy
