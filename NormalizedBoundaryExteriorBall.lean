import NormalizedBoundaryLocalGraph
import NormalizedBoundaryExteriorBallAlgebra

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

theorem finite_C2_graph_extension {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 2 ψ I) {c : ℝ} (hc : c ∈ I) :
    ∃ r : ℝ,0 < r ∧ ∃χ : ℝ → ℝ,ContDiff ℝ 2 χ ∧ EqOn χ ψ (ball c r) := by
  obtain ⟨ε,hε,hεI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hc)
  let β : ContDiffBump c := ⟨ε/4,ε/2,by positivity,by linarith⟩
  have hsupp : tsupport β ⊆ I := by
    rw [β.tsupport_eq]
    intro x hx
    exact hεI (lt_of_le_of_lt (show dist x c ≤ ε/2 from hx) (by linarith))
  let χ : ℝ → ℝ := fun x => β x*ψ x
  have hχ : ContDiff ℝ 2 χ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ I
    · exact β.contDiffAt.mul ((hψ x hx).contDiffAt (hI.mem_nhds hx))
    · have hn : x ∉ tsupport β := fun ht => hx (hsupp ht)
      have hz : (β : ℝ → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
      have he : χ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hz] with y hy
        simp only [χ,hy,Pi.zero_apply,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  refine ⟨ε/4,by positivity,χ,hχ,?_⟩
  intro x hx
  change β x*ψ x=ψ x
  rw [β.one_of_mem_closedBall (ball_subset_closedBall hx),one_mul]

/-- The original C2 boundary chart yields an actual exterior tangent disk,
whose closed disk touches the entire closed domain at only the specified point.
No horizontal-tangent normalization is assumed. -/
theorem C2GraphBoundaryAt.strict_exterior_ball {Ω : Set V} {x : V}
    (hx : C2GraphBoundaryAt Ω x) :
    ∃b : V,0 < dist x b ∧ ∀z∈closure Ω,z ≠ x → dist x b < dist z b := by
  obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hbase,hxbase,hgraph⟩ := hx
  obtain ⟨r,hr,χ,hχ,heq⟩ := finite_C2_graph_extension hI hψ hc
  let q : V := euclideanGraphLift ψ (coordinatesToPlane (c,0))
  let T := Rigid.chart e a
  let W' : Set V := W ∩ {y : V | y 0 ∈ ball c r}
  have hW' : IsOpen W' := hW.inter (isOpen_ball.preimage (by fun_prop))
  have hq : q ∈ W' := ⟨hbase,by change c∈ball c r; exact mem_ball_self hr⟩
  have hχc : χ c = ψ c := heq (mem_ball_self hr)
  let f : V → ℝ := fun y => y 1-χ (y 0)
  have hf : ContDiff ℝ 2 f :=
    (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).contDiff.sub
      (hχ.comp (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).contDiff)
  have hqf : f q = 0 := by change (0+ψ c)-χ c=0; rw [zero_add,hχc,sub_self]
  let D : V →L[ℝ] ℝ := (EuclideanSpace.proj 1) -
    (fderiv ℝ χ c).comp (EuclideanSpace.proj 0)
  have hD : HasFDerivAt f D q :=
    (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).hasFDerivAt.sub
      (((hχ.differentiable (by norm_num)) c).hasFDerivAt.comp q
        (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).hasFDerivAt)
  have hdf : fderiv ℝ f q ≠ 0 := by
    rw [hD.fderiv]
    intro hz
    have he := congrArg (fun L : V →L[ℝ] ℝ => L (coordinatesToPlane (0,1))) hz
    have hvalue : D (coordinatesToPlane (0,1)) = 1 := by
      change 1-(fderiv ℝ χ c) 0=1
      rw [map_zero,sub_zero]
    rw [hvalue,zero_apply] at he
    exact one_ne_zero he
  have hside : ∀ᶠz in 𝓝 q,z∈T ⁻¹' closure Ω → 0 ≤ f z := by
    filter_upwards [hW'.mem_nhds hq] with z hz hcl
    have hzcl : z ∈ closure (T ⁻¹' Ω) := by
      rw [←T.preimage_closure]
      exact hcl
    have hzloc := hW'.inter_closure ⟨hz,hzcl⟩
    have hclosed : IsClosed {y : V | 0 ≤ f y} :=
      isClosed_le continuous_const hf.continuous
    apply closure_minimal (t := {y : V | 0 ≤ f y}) ?_ hclosed hzloc
    intro y hy
    have hyf := (hgraph y hy.1.1).mp hy.2
    change 0 ≤ y 1 - χ (y 0)
    rw [heq hy.1.2]
    linarith
  obtain ⟨b,hb,hstrict⟩ := regular_defining_function_strict_exterior_ball
    hf.contDiffAt hqf hdf hside
  have hTdist (v w : V) : dist (T v) (T w) = dist v w := by
    change dist (e v+a) (e w+a)=dist v w
    rw [dist_add_right,e.isometry.dist_eq]
  have hTx : T q=x := hxbase
  refine ⟨T b,by rw [←hTx,hTdist]; exact hb,?_⟩
  intro z hz hzx
  have hh := hstrict (T.symm z) (by simpa only [mem_preimage,T.apply_symm_apply] using hz)
    (by intro he; apply hzx; rw [←hTx,←he,T.apply_symm_apply])
  rw [←hTx,←T.apply_symm_apply z,hTdist,hTdist]
  exact hh

end PlanarPDE.NormalizedBoundary
