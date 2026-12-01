import AllPathSourceRobinBoundaryCharts

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff
namespace PlanarPDE.AllPathSourceRobin.BoundaryGaussChart
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set V} (A : BoundaryGaussChart Ω)

theorem upper_rectangle_subset_closure :
    A.chart '' (Icc A.left A.right ×ˢ Icc 0 A.height) ⊆ closure Ω := by
  have hsub : A.chart '' (Icc A.left A.right ×ˢ Ioc 0 A.height) ⊆ Ω := by
    rintro x ⟨z,hz,rfl⟩
    apply (A.domain_iff ⟨hz.1,⟨by linarith [hz.2.1,A.height_pos],hz.2.2⟩⟩).2 hz.2.1
  have he : closure (Icc A.left A.right ×ˢ Ioc 0 A.height) =
      Icc A.left A.right ×ˢ Icc 0 A.height := by
    rw [closure_prod_eq,isClosed_Icc.closure_eq,closure_Ioc A.height_pos.ne]
  rw [←he]
  exact (image_closure_subset_closure_image A.chart.continuous).trans (closure_mono hsub)

theorem bottom_mem_frontier {s : ℝ} (hs : s ∈ Icc A.left A.right) :
    A.chart (s,0) ∈ frontier Ω := by
  have hc : A.chart (s,0) ∈ closure Ω :=
    A.upper_rectangle_subset_closure ⟨(s,0),⟨hs,⟨le_rfl,A.height_pos.le⟩⟩,rfl⟩
  have hn : A.chart (s,0) ∉ Ω := by
    intro hx
    have hz := (A.domain_iff ⟨hs,⟨by linarith [A.height_pos],A.height_pos.le⟩⟩).1 hx
    exact (lt_irrefl (0 : ℝ)) hz
  exact ⟨hc,fun hi => hn (interior_subset hi)⟩

theorem domain_inter_patch :
    Ω ∩ A.patch = A.chart '' (Ioo A.left A.right ×ˢ Ioo 0 A.height) := by
  ext x
  constructor
  · rintro ⟨hx,⟨z,hz,rfl⟩⟩
    have hp : 0 < z.2 := (A.domain_iff
      ⟨⟨hz.1.1.le,hz.1.2.le⟩,⟨hz.2.1.le,hz.2.2.le⟩⟩).1 hx
    exact ⟨z,⟨hz.1,⟨hp,hz.2.2⟩⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    have hrect : z ∈ A.rectangle := ⟨hz.1,⟨by linarith [hz.2.1,A.height_pos],hz.2.2⟩⟩
    exact ⟨(A.domain_iff
      ⟨⟨hrect.1.1.le,hrect.1.2.le⟩,⟨hrect.2.1.le,hrect.2.2.le⟩⟩).2 hz.2.1,
      ⟨z,hrect,rfl⟩⟩

theorem weight_zero_outside_rectangle {w : V → ℝ} (hw : tsupport w ⊆ A.patch)
    {z : ℝ × ℝ} (hz : z ∉ A.rectangle) : w (A.chart z) = 0 := by
  by_contra hn
  obtain ⟨v,hv,he⟩ := hw (subset_tsupport _ hn)
  have hve : v=z := A.chart.injective he
  exact hz (hve ▸ hv)

/-- All three artificial edges have zero weight, including the corners. -/
theorem weight_zero_artificial_edges {w : V → ℝ} (hw : tsupport w ⊆ A.patch) :
    (∀ s, w (A.chart (s,A.height)) = 0) ∧
    (∀ t, w (A.chart (A.left,t)) = 0) ∧
    (∀ t, w (A.chart (A.right,t)) = 0) := by
  refine ⟨?_,?_,?_⟩
  · intro s
    apply A.weight_zero_outside_rectangle hw
    intro hz
    exact (lt_irrefl A.height) hz.2.2
  · intro t
    apply A.weight_zero_outside_rectangle hw
    intro hz
    exact (lt_irrefl A.left) hz.1.1
  · intro t
    apply A.weight_zero_outside_rectangle hw
    intro hz
    exact (lt_irrefl A.right) hz.1.2

end PlanarPDE.AllPathSourceRobin.BoundaryGaussChart
