import NormalizedBoundaryExteriorBall

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace PlanarPDE.NormalizedBoundary
open RadialPower.ProjectionBoundaryGeometry
local notation "V" => EuclideanSpace ℝ (Fin 2)

structure BoundaryDefiningFunction (Ω : Set V) (x : V) where
  f : V → ℝ
  smooth : ContDiff ℝ 2 f
  zero : f x=0
  regular : fderiv ℝ f x ≠ 0
  domain_germ : ∀ᶠy in 𝓝 x,y∈Ω ↔ 0<f y

theorem C2GraphBoundaryAt.defining_function {Ω : Set V} {x : V}
    (hx : C2GraphBoundaryAt Ω x) : Nonempty (BoundaryDefiningFunction Ω x) := by
  obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hbase,hxbase,hgraph⟩ := hx
  obtain ⟨r,hr,χ,hχ,heq⟩ := finite_C2_graph_extension hI hψ hc
  let q : V := euclideanGraphLift ψ (coordinatesToPlane (c,0))
  let T := Rigid.chart e a
  let W' : Set V := W ∩ {y : V | y 0 ∈ ball c r}
  have hW' : IsOpen W' := hW.inter (isOpen_ball.preimage (by fun_prop))
  have hq : q ∈ W' := ⟨hbase,by change c∈ball c r; exact mem_ball_self hr⟩
  have hχc : χ c=ψ c := heq (mem_ball_self hr)
  let g : V → ℝ := fun y => y 1-χ (y 0)
  have hg : ContDiff ℝ 2 g :=
    (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).contDiff.sub
      (hχ.comp (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).contDiff)
  have hqg : g q=0 := by change (0+ψ c)-χ c=0; rw [zero_add,hχc,sub_self]
  let D : V →L[ℝ] ℝ := (EuclideanSpace.proj 1) -
    (fderiv ℝ χ c).comp (EuclideanSpace.proj 0)
  have hD : HasFDerivAt g D q :=
    (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).hasFDerivAt.sub
      (((hχ.differentiable (by norm_num)) c).hasFDerivAt.comp q
        (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).hasFDerivAt)
  have hTx : T q=x := hxbase
  have hTq : T.symm x=q := by rw [←hTx,T.symm_apply_apply]
  let f : V → ℝ := fun y => g (T.symm y)
  have hf : ContDiff ℝ 2 f := hg.comp (Rigid.chart_symm_contDiff e a)
  have hTinverse : HasFDerivAt T.symm e.symm.toContinuousLinearEquiv.toContinuousLinearMap x :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const a)
  have hDf : HasFDerivAt f (D.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) x :=
    (hTq.symm ▸ hD).comp x hTinverse
  have hregular : fderiv ℝ f x≠0 := by
    rw [hDf.fderiv]
    intro hz
    have he := congrArg (fun L : V →L[ℝ] ℝ => L (e (coordinatesToPlane (0,1)))) hz
    have hvalue : (D.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
        (e (coordinatesToPlane (0,1)))=1 := by
      change D (e.symm (e (coordinatesToPlane (0,1))))=1
      rw [e.symm_apply_apply]
      change 1-(fderiv ℝ χ c) 0=1
      rw [map_zero,sub_zero]
    rw [hvalue,zero_apply] at he
    exact one_ne_zero he
  refine ⟨⟨f,hf,?_,hregular,?_⟩⟩
  · change g (T.symm x)=0
    rw [hTq,hqg]
  · have hn : T '' W' ∈ 𝓝 x := (T.isOpenMap _ hW').mem_nhds ⟨q,hq,hTx⟩
    filter_upwards [hn] with y hy
    obtain ⟨z,hz,rfl⟩ := hy
    change T z∈Ω ↔ 0<g (T.symm (T z))
    rw [T.symm_apply_apply]
    change T z∈Ω ↔ 0<z 1-χ (z 0)
    rw [heq hz.2,hgraph z hz.1]
    exact sub_pos.symm

namespace BoundaryDefiningFunction
variable {Ω : Set V} {x : V} (F : BoundaryDefiningFunction Ω x)

def inwardGradient : V := (toDual ℝ V).symm (fderiv ℝ F.f x)

theorem inwardGradient_ne_zero : F.inwardGradient≠0 := by
  intro hz
  apply F.regular
  have hh := (toDual ℝ V).apply_symm_apply (fderiv ℝ F.f x)
  rw [show (toDual ℝ V).symm (fderiv ℝ F.f x)=F.inwardGradient from rfl,hz,map_zero] at hh
  exact hh.symm

theorem fderiv_apply (v : V) : fderiv ℝ F.f x v=⟪F.inwardGradient,v⟫_ℝ :=
  congrArg (fun L : V →L[ℝ] ℝ => L v)
    ((toDual ℝ V).apply_symm_apply (fderiv ℝ F.f x)).symm

theorem closure_nonneg_germ : ∀ᶠy in 𝓝 x,y∈closure Ω → 0≤F.f y := by
  obtain ⟨U,hgerm,hU,hUx⟩ := _root_.mem_nhds_iff.mp F.domain_germ
  filter_upwards [hU.mem_nhds hUx] with y hy hcl
  have hh := hU.inter_closure ⟨hy,hcl⟩
  exact closure_minimal (fun z hz => ((hgerm hz.1).mp hz.2).le)
    (isClosed_le continuous_const F.smooth.continuous) hh

/-- The center lies on the actual normal, and the entire closure has unique
contact. This retains the normal identity needed for inversion. -/
theorem normal_strict_exterior_ball :
    ∃a : ℝ,0<a ∧ ∀z∈closure Ω,z≠x →
      dist x (x-a • F.inwardGradient) < dist z (x-a • F.inwardGradient) := by
  obtain ⟨r,C,hr,hC,htaylor⟩ :=
    RadialPower.ReducedEquations.contDiffAt_two_local_quadratic F.smooth.contDiffAt
  obtain ⟨s,hs,hside⟩ := Metric.eventually_nhds_iff_ball.mp F.closure_nonneg_germ
  apply quadratic_support_strict_exterior_ball F.inwardGradient_ne_zero hC.le (lt_min hr hs)
  intro z hz hd
  have hp := hside z (lt_of_lt_of_le hd (min_le_right _ _)) hz
  have hq := htaylor z (lt_of_lt_of_le hd (min_le_left _ _))
  rw [F.zero,sub_zero,F.fderiv_apply,Real.norm_eq_abs] at hq
  linarith [(abs_le.mp hq).2]

end BoundaryDefiningFunction
end PlanarPDE.NormalizedBoundary
