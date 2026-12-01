import LinearCoefficientOperatorContinuity
import LinearTestingWeightIntegrals
import Mathlib.Topology.ContinuousMap.Compact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory RadialShooting
open scoped Topology BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Joint continuity on a compact spatial set gives true uniform-norm
continuity of the associated bounded continuous functions. -/
theorem closed_family_continuous {T S:Type*} [TopologicalSpace T] [TopologicalSpace S]
    [CompactSpace S] (f:T→S→ᵇ ℝ) (hf:Continuous (fun z:T×S=>f z.1 z.2)) : Continuous f := by
  have hc:Continuous (fun t=>(f t).toContinuousMap) :=
    ContinuousMap.continuous_of_continuous_uncurry _ hf
  exact (ContinuousMap.isometryEquivBoundedOfCompact S ℝ).continuous.comp hc

/-- This is the literal manuscript multiplier kernel, jointly continuous
in its positive scale, center and spatial point. -/
theorem translationTestingWeight_joint_continuous {T:Type*} [TopologicalSpace T]
    {χ:ℝ→ℝ} (hχ:Continuous χ) {δ:T→ℝ} {ξ:T→E}
    (hδ:Continuous δ) (hδpos:∀t,0<δ t) (hξ:Continuous ξ) (j:Fin 2) :
    Continuous (fun z:T×E=>translationTestingWeight χ (δ z.1) (ξ z.1) j z.2) := by
  have hd:Continuous (fun z:T×E=>(δ z.1)⁻¹) :=
    (hδ.comp continuous_fst).inv₀ (fun z=>(hδpos z.1).ne')
  have hx:Continuous (fun z:T×E=>z.2-ξ z.1) := continuous_snd.sub (hξ.comp continuous_fst)
  have hy:Continuous (fun z:T×E=>(δ z.1)⁻¹ • (z.2-ξ z.1)) := hd.smul hx
  have he:Continuous equalProfile := continuous_iff_continuousAt.mpr
    (fun r=>(equalProfile_derivative r).continuousAt)
  exact (((hχ.comp hx.norm).mul (hd.pow 2)).mul (Real.continuous_exp.comp (he.comp hy.norm))).mul
    (((PiLp.continuous_apply 2 _ j).comp hy).div (continuous_const.add (hy.norm.pow 2)) (fun _=>by positivity))

/-- In particular the actual translated/scaled cutoff kernels vary in
closed-domain sup norm, and hence in every literal testing operator. -/
theorem translationTestingWeight_closed_continuous {T:Type*} [TopologicalSpace T]
    {Ω:Set E} [CompactSpace (closure Ω)] {χ:ℝ→ℝ} (hχ:Continuous χ)
    {δ:T→ℝ} {ξ:T→E} (hδ:Continuous δ) (hδpos:∀t,0<δ t) (hξ:Continuous ξ)
    (j:Fin 2) :
      Continuous (fun t=>BoundedContinuousFunction.mkOfCompact
      (⟨fun x:closure Ω=>translationTestingWeight χ (δ t) (ξ t) j x,
        (translationTestingWeight_continuous hχ (δ t) (ξ t) j).comp continuous_subtype_val⟩:
          C(closure Ω,ℝ))) := by
  apply closed_family_continuous
  change Continuous (fun z:T×closure Ω=>translationTestingWeight χ (δ z.1) (ξ z.1) j z.2)
  have hm:Continuous (fun z:T×closure Ω=>(z.1,(z.2:E))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  simpa only [Function.comp_def] using (translationTestingWeight_joint_continuous hχ hδ hδpos hξ j).comp hm

end RadialPower.ProjectedLinear
