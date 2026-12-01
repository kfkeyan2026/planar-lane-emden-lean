import PaperConstructedNondegenerateChosenFamily
import PaperActualReverseGramDomination

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower RadialPower.ProjectedLinear RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {ho:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η M C p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:ActualC1ReducedFamily ho hb hg k₀ k₁ ρ H Cg m η M C p χ K)

def familySpatialDirection (t:Icc k₀ k₁×K) (v:E):closure Ω →ᵇ ℝ:=
  let U:=fun y=>(A.d t).sumU y+(A.a t).φ y
  let V:=fun y=>(A.d t).sumV y+(A.a t).ψ y
  let hdom:=BoundaryGeometry.finite_C2_uniqueDiffOn_closure ho hg
  closedContinuousDatum hb (fun x=>(fderivWithin ℝ U (closure Ω) x) v+(fderivWithin ℝ V (closure Ω) x) v)
    ((((A.a t).correctedU_C1.continuousOn_fderivWithin hdom (by norm_num)).clm_apply continuousOn_const).add
      (((A.a t).correctedV_C1.continuousOn_fderivWithin hdom (by norm_num)).clm_apply continuousOn_const))

theorem familySpatialDirection_apply (t:Icc k₀ k₁×K) (j:Fin 2) {x:E} (hx:x∈Ω):
    familySpatialDirection A t (EuclideanSpace.single j 1) ⟨x,subset_closure hx⟩=
      coordinatePartial (fun y=>((A.d t).sumU y+(A.a t).φ y)+((A.d t).sumV y+(A.a t).ψ y)) j x:=by
  have hN:closure Ω∈𝓝 x:=mem_of_superset (ho.mem_nhds hx) subset_closure
  unfold familySpatialDirection
  rw [closedContinuousDatum_apply,fderivWithin_of_mem_nhds hN,fderivWithin_of_mem_nhds hN]
  exact (coordinatePartial_add
    (((A.a t).correctedU_C1 x (subset_closure hx)).contDiffAt hN |>.differentiableAt (by norm_num))
    (((A.a t).correctedV_C1 x (subset_closure hx)).contDiffAt hN |>.differentiableAt (by norm_num)) j).symm

theorem familySpatialDirection_continuous (v:E) :
    Continuous (fun t=>familySpatialDirection A t v):=by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r:=ε/(2*(1+‖v‖))
  have hr:0<r:=by dsimp only [r];positivity
  filter_upwards [A.solution_C1_continuous t r hr] with z hz
  apply lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (show 0≤r*‖v‖ by positivity)).mpr ?_)
  · dsimp only [r]
    field_simp
    nlinarith [mul_nonneg hε.le (norm_nonneg v)]
  intro x
  have h:=hz x x.property
  let U:=fun t x=>(A.d t).sumU x+(A.a t).φ x
  let V:=fun t x=>(A.d t).sumV x+(A.a t).ψ x
  let L:=fun (u:(Icc k₀ k₁×K)→E→ℝ) t=>fderivWithin ℝ (u t) (closure Ω) x
  have hB:‖L U z-L U t‖+‖L V z-L V t‖≤r:=by
    dsimp only [L,U,V]
    linarith only [h,abs_nonneg (((A.d z).sumU x+(A.a z).φ x)-((A.d t).sumU x+(A.a t).φ x)),
      abs_nonneg (((A.d z).sumV x+(A.a z).ψ x)-((A.d t).sumV x+(A.a t).ψ x))]
  change ‖(L U z v+L V z v)-(L U t v+L V t v)‖≤_
  rw [show (L U z v+L V z v)-(L U t v+L V t v)=(L U z-L U t) v+(L V z-L V t) v by
    simp only [sub_apply];ring]
  calc
    _≤‖(L U z-L U t) v‖+‖(L V z-L V t) v‖:=norm_add_le _ _
    _≤‖L U z-L U t‖*‖v‖+‖L V z-L V t‖*‖v‖:=add_le_add
      (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _≤_:=by rw [←add_mul];exact mul_le_mul_of_nonneg_right hB (norm_nonneg v)

end PlanarArxiv.Construction
