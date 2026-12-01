import ProjectionClassicalGlobalGluing
import ProjectionGraphWeakCalculus
import ProjectionGraphLocalExtension

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Actual rigid coordinates following a global graph shear. -/
def rigidGraphChart (e : V ≃ₗᵢ[ℝ] V) (t : V) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 2 ψ) :
    (ℝ × ℝ) ≃ₜ V :=
  coordinatesToPlane.toHomeomorph.trans
    ((euclideanGraphHomeomorph (hψ.of_le (by norm_num))).trans (Rigid.chart e t))

@[simp] theorem rigidGraphChart_apply (e : V ≃ₗᵢ[ℝ] V) (t : V)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 2 ψ) (z : ℝ × ℝ) :
    rigidGraphChart e t ψ hψ z =
      Rigid.chart e t (coordinatesToPlane (z.1,z.2+ψ z.1)) := rfl

/-- A closed two-sided graph rectangle on which the literal domain is the
upper half. Its open rectangle is reserved for compactly supported weights. -/
structure BoundaryGaussChart (Ω : Set V) where
  rotation : V ≃ₗᵢ[ℝ] V
  translation : V
  graph : ℝ → ℝ
  smooth : ContDiff ℝ 2 graph
  left : ℝ
  right : ℝ
  height : ℝ
  left_lt_right : left < right
  height_pos : 0 < height
  domain : ∀ z ∈ Icc left right ×ˢ Icc (-height) height,
    rigidGraphChart rotation translation graph smooth z ∈ Ω ↔ 0 < z.2

namespace BoundaryGaussChart
variable {Ω : Set V} (A : BoundaryGaussChart Ω)
def chart : (ℝ × ℝ) ≃ₜ V := rigidGraphChart A.rotation A.translation A.graph A.smooth
def rectangle : Set (ℝ × ℝ) := Ioo A.left A.right ×ˢ Ioo (-A.height) A.height
def closedRectangle : Set (ℝ × ℝ) := Icc A.left A.right ×ˢ Icc (-A.height) A.height
def patch : Set V := A.chart '' A.rectangle
theorem patch_isOpen : IsOpen A.patch := A.chart.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
theorem patch_isBounded : Bornology.IsBounded A.patch := by
  apply ((isCompact_Icc.prod isCompact_Icc).image A.chart.continuous).isBounded.subset
  exact image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
theorem domain_iff {z : ℝ × ℝ} (hz : z ∈ A.closedRectangle) :
    A.chart z ∈ Ω ↔ 0 < z.2 := A.domain z hz
end BoundaryGaussChart

/-- Every genuine finite C4 boundary chart supplies the closed rectangle;
the global C2 graph is constructed by a real smooth cutoff extension. -/
theorem boundary_gauss_chart_at {Ω : Set V} {x : V} (hx : C4GraphBoundaryAt Ω x) :
    ∃ A : BoundaryGaussChart Ω, x ∈ A.patch := by
  obtain ⟨e,t,ψ,I,W,c,hW,hI,hψ,hc,hbase,hx,hdom⟩ := hx
  obtain ⟨r,hr,_hrI,χ,hχ,heq,_K,_hK,_hder⟩ := finite_C4_graph_local_extension hI hψ hc
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  let G : (ℝ × ℝ) → V := fun z => euclideanGraphLift χ (coordinatesToPlane z)
  have hGc : Continuous G := (euclideanGraphLift_contDiff hχ2).continuous.comp coordinatesToPlane.continuous
  have heqc : χ c = ψ c := heq (mem_ball_self hr)
  have hGbase : G (c,0) ∈ W := by
    simpa only [G,euclideanGraphLift,graphLift,ContinuousLinearEquiv.symm_apply_apply,heqc] using hbase
  have hO : IsOpen (G ⁻¹' W ∩ {z : ℝ × ℝ | z.1 ∈ ball c r}) :=
    (hW.preimage hGc).inter (isOpen_ball.preimage continuous_fst)
  have hbO : (c,0) ∈ G ⁻¹' W ∩ {z : ℝ × ℝ | z.1 ∈ ball c r} := ⟨hGbase,mem_ball_self hr⟩
  obtain ⟨ε,hε,hεO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hbO)
  let d := ε/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hrect : Icc (c-d) (c+d) ×ˢ Icc (-d) d ⊆ G ⁻¹' W ∩ {z : ℝ × ℝ | z.1 ∈ ball c r} := by
    intro z hz
    apply hεO
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    constructor
    · rw [Real.dist_eq,abs_lt]
      dsimp [d] at hz ⊢
      constructor <;> linarith [hz.1.1,hz.1.2]
    · rw [Real.dist_eq,sub_zero,abs_lt]
      dsimp [d] at hz ⊢
      constructor <;> linarith [hz.2.1,hz.2.2]
  let A : BoundaryGaussChart Ω := {
    rotation := e, translation := t, graph := χ, smooth := hχ2,
    left := c-d, right := c+d, height := d,
    left_lt_right := by linarith,
    height_pos := hd,
    domain := by
      intro z hz
      have hw := (hrect hz).1
      have hcχ := heq (hrect hz).2
      change Rigid.chart e t (G z) ∈ Ω ↔ 0 < z.2
      rw [hdom (G z) hw]
      change ψ z.1 < z.2+χ z.1 ↔ 0 < z.2
      rw [hcχ]
      exact lt_add_iff_pos_left _ }
  refine ⟨A,?_⟩
  change x ∈ A.chart '' (Ioo (c-d) (c+d) ×ˢ Ioo (-d) d)
  refine ⟨(c,0),⟨⟨by linarith,by linarith⟩,⟨by linarith,hd⟩⟩,?_⟩
  change Rigid.chart e t (coordinatesToPlane (c,0+χ c)) = x
  rw [heqc]
  exact hx

end PlanarPDE.AllPathSourceRobin
