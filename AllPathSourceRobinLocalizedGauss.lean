import AllPathSourceRobinPhysicalGauss

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology ContDiff Interval
namespace PlanarPDE.AllPathSourceRobin
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem planarDivergence_eq_zero_of_notMem_tsupport {F : V → V} {x : V}
    (hx : x ∉ tsupport F) : planarDivergence F x = 0 := by
  simp [planarDivergence,fderiv_of_notMem_tsupport ℝ hx]

namespace BoundaryGaussChart
variable {Ω : Set V} (A : BoundaryGaussChart Ω)

/-- The literal outward graph-flux functional, including the inverse rigid
rotation on the vector field. No boundary measure is postulated. -/
def boundaryFlux (F : V → V) : ℝ :=
  ∫ s in A.left..A.right,
    graphBoundaryFlux A.graph
      (fun z => (rigidVectorPullback A.rotation A.translation F z).1)
      (fun z => (rigidVectorPullback A.rotation A.translation F z).2) s

/-- A true compact boundary localization has no artificial edge flux.
The integral on the left is over the whole original domain. -/
theorem localized_physical_gauss (hΩ : IsOpen Ω) {F : V → V}
    (hFc : ContinuousOn F (closure Ω))
    (hFd : ∀ x ∈ Ω,DifferentiableAt ℝ F x)
    (hi : IntegrableOn (planarDivergence F) Ω)
    (hs : tsupport F ⊆ A.patch) :
    (∫ x in Ω,planarDivergence F x) = A.boundaryFlux F := by
  have hlocal : (∫ x in Ω,planarDivergence F x) =
      ∫ x in Ω ∩ A.patch,planarDivergence F x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet inter_subset_left
    intro x hx
    apply planarDivergence_eq_zero_of_notMem_tsupport
    intro hh
    exact hx.2 ⟨hx.1,hs hh⟩
  have hz : ∀ z∉A.rectangle,F (A.chart z)=0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hh
    obtain ⟨w,hw,he⟩ := hs hh
    exact hz (A.chart.injective he ▸ hw)
  have htop : ∀ s,F (A.chart (s,A.height))=0 := by
    intro s
    apply hz
    intro hh
    exact lt_irrefl A.height hh.2.2
  have hleft : ∀ t,F (A.chart (A.left,t))=0 := by
    intro t
    apply hz
    intro hh
    exact lt_irrefl A.left hh.1.1
  have hright : ∀ t,F (A.chart (A.right,t))=0 := by
    intro t
    apply hz
    intro hh
    exact lt_irrefl A.right hh.1.2
  let P := fun z => (rigidVectorPullback A.rotation A.translation F z).1
  let Q := fun z => (rigidVectorPullback A.rotation A.translation F z).2
  have hpq : ∀ s,P (s,A.height+A.graph s)=0 ∧ Q (s,A.height+A.graph s)=0 := by
    intro s
    change (RadialPower.ProjectionBoundaryGeometry.coordinatesToPlane.symm
      (A.rotation.symm (F (A.chart (s,A.height))))).1=0 ∧
      (RadialPower.ProjectionBoundaryGeometry.coordinatesToPlane.symm
      (A.rotation.symm (F (A.chart (s,A.height))))).2=0
    rw [htop]
    simp only [map_zero,Prod.fst_zero,Prod.snd_zero,and_self]
  have hpl : ∀ t,P (A.left,t+A.graph A.left)=0 := by
    intro t
    change (RadialPower.ProjectionBoundaryGeometry.coordinatesToPlane.symm
      (A.rotation.symm (F (A.chart (A.left,t))))).1=0
    rw [hleft]
    simp only [map_zero,Prod.fst_zero]
  have hpr : ∀ t,P (A.right,t+A.graph A.right)=0 := by
    intro t
    change (RadialPower.ProjectionBoundaryGeometry.coordinatesToPlane.symm
      (A.rotation.symm (F (A.chart (A.right,t))))).1=0
    rw [hright]
    simp only [map_zero,Prod.fst_zero]
  have ht : (∫ s in A.left..A.right,
      Q (s,A.height+A.graph s)-deriv A.graph s*P (s,A.height+A.graph s))=0 := by
    simp only [(hpq _).1,(hpq _).2,mul_zero,sub_zero,intervalIntegral.integral_zero]
  have hl : (∫ t in (0:ℝ)..A.height,P (A.left,t+A.graph A.left))=0 := by
    simp only [hpl,intervalIntegral.integral_zero]
  have hr : (∫ t in (0:ℝ)..A.height,P (A.right,t+A.graph A.right))=0 := by
    simp only [hpr,intervalIntegral.integral_zero]
  rw [hlocal,A.physical_rectangle_gauss hFc hFd hi]
  change ((∫ s in A.left..A.right,
      Q (s,A.height+A.graph s)-deriv A.graph s*P (s,A.height+A.graph s)) -
      (∫ s in A.left..A.right,Q (s,A.graph s)-deriv A.graph s*P (s,A.graph s))) +
      (∫ t in (0:ℝ)..A.height,P (A.right,t+A.graph A.right)) -
      (∫ t in (0:ℝ)..A.height,P (A.left,t+A.graph A.left)) = _
  rw [ht,hl,hr,zero_sub,add_zero,sub_zero,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro s _hs
  dsimp only [boundaryFlux,graphBoundaryFlux]
  ring

/-- Each fixed chart has a finite geometry-only norm bound for its literal
boundary flux. In particular it applies to the PDE stress times a weight. -/
theorem boundaryFlux_bound : ∃ C : ℝ,0<C ∧ ∀ {F : V → V} {B : ℝ},
    0≤B → (∀ x∈frontier Ω,‖F x‖≤B) → |A.boundaryFlux F|≤C*B := by
  have hd : Continuous (deriv A.graph) := A.smooth.continuous_deriv (by norm_num)
  obtain ⟨K,hK⟩ := (isCompact_Icc.image hd).isBounded.subset_closedBall (0:ℝ)
  let C := (max K 0+1)*(A.right-A.left)
  have hCp : 0<C := by
    dsimp [C]
    exact mul_pos (by positivity) (sub_pos.mpr A.left_lt_right)
  refine ⟨C,hCp,?_⟩
  intro F B hB hFB
  let P := fun z => (rigidVectorPullback A.rotation A.translation F z).1
  let Q := fun z => (rigidVectorPullback A.rotation A.translation F z).2
  have hP : ∀ s∈Icc A.left A.right,|P (s,A.graph s)|≤B := by
    intro s hs
    have hn := PiLp.norm_apply_le (A.rotation.symm (F (A.chart (s,0)))) 0
    rw [Real.norm_eq_abs,A.rotation.symm.norm_map] at hn
    simpa only [P,rigidVectorPullback,chart,rigidGraphChart_apply,zero_add] using!
      hn.trans (hFB _ (A.bottom_mem_frontier hs))
  have hQ : ∀ s∈Icc A.left A.right,|Q (s,A.graph s)|≤B := by
    intro s hs
    have hn := PiLp.norm_apply_le (A.rotation.symm (F (A.chart (s,0)))) 1
    rw [Real.norm_eq_abs,A.rotation.symm.norm_map] at hn
    simpa only [Q,rigidVectorPullback,chart,rigidGraphChart_apply,zero_add] using!
      hn.trans (hFB _ (A.bottom_mem_frontier hs))
  have hder : ∀ s∈Icc A.left A.right, |deriv A.graph s| ≤ max K 0 := by
    intro s hs
    have hh := hK ⟨s,hs,rfl⟩
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hh
    exact hh.trans (le_max_left _ _)
  have hh := graph_boundary_flux_integral_bound A.left_lt_right.le hB
    (le_max_right K 0) hP hQ hder
  change |A.boundaryFlux F|≤(max K 0+1)*B*(A.right-A.left) at hh
  dsimp only [C]
  nlinarith [hh]

end BoundaryGaussChart
end PlanarPDE.AllPathSourceRobin
