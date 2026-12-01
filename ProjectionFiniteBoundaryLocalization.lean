import ProjectionLocalBoundaryCutoff
import ProjectionGraphH01Preservation
import ProjectionGraphSlopeLipschitz
import ProjectionTangentialTranslation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- An actual local graph description becomes genuine agreement with the
upper half-plane on a ball in flattened coordinates. -/
theorem graph_description_local_halfPlane {Ω V : Set EuclideanPlane}
    (hV : IsOpen V) {ψ χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    {c s : ℝ} (hs : 0 < s) (he : EqOn χ ψ (Metric.ball c s))
    (hbase : euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ V)
    (hgraph : ∀ y ∈ V, y ∈ Ω ↔ ψ (y 0) < y 1) :
    ∃ R > 0, ∀ x ∈ Metric.ball (coordinatesToPlane (c,0)) R,
      x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HalfPlane := by
  let z := coordinatesToPlane (c,0)
  let W := {x : EuclideanPlane | x 0 ∈ Metric.ball c s} ∩ euclideanGraphLift χ ⁻¹' V
  have hW : IsOpen W :=
    (Metric.isOpen_ball.preimage (EuclideanSpace.proj 0).continuous).inter
      (hV.preimage (euclideanGraphLift_contDiff hχ).continuous)
  have hec : χ c = ψ c := he (Metric.mem_ball_self hs)
  have hbaseeq : euclideanGraphLift χ z = euclideanGraphLift ψ z := by
    ext i
    fin_cases i
    · rfl
    · change 0+χ c=0+ψ c
      rw [hec]
  have hz : z ∈ W := ⟨Metric.mem_ball_self hs,by simpa only [mem_preimage,hbaseeq,z] using hbase⟩
  obtain ⟨R,hR,hRW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hz)
  refine ⟨R,hR,?_⟩
  intro x hx
  have hxW := hRW hx
  change euclideanGraphLift χ x ∈ Ω ↔ 0 < x 1
  rw [hgraph _ hxW.2]
  rw [(euclideanGraphLift_components χ x).1,(euclideanGraphLift_components χ x).2,he hxW.1]
  constructor <;> intro h <;> linarith

/-- A finite C4 original boundary graph and a genuine original H01 function
construct a compact cutoff of its actual graph pullback in H01 of the half-plane. -/
theorem finite_C4_boundary_cutoff_memH01 {Ω V : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hV : IsOpen V) {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I) {c : ℝ} (hc : c ∈ I)
    (hbase : euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ V)
    (hgraph : ∀ y ∈ V, y ∈ Ω ↔ ψ (y 0) < y 1)
    {u : EuclideanPlane → ℝ} (hu : DeGiorgi.MemH01 u Ω) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 4 χ ∧ HasCompactSupport χ ∧
      ∃ R > 0, (∀ x ∈ Metric.ball (coordinatesToPlane (c,0)) R,
        x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HalfPlane) ∧
      ∃ r > 0, r < R ∧ ∃ η : EuclideanPlane → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ Metric.ball (coordinatesToPlane (c,0)) R ∧
        EqOn η (fun _ => 1) (Metric.ball (coordinatesToPlane (c,0)) r) ∧
        DeGiorgi.MemH01
          (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (u ∘ euclideanGraphLift χ) x)
          HalfPlane := by
  obtain ⟨s,hs,_,χ,hχ,hcompact,he,K,_,hK,_,_⟩ := finite_C4_graph_lipschitz_extension hI hψ hc
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  obtain ⟨R,hR,hlocal⟩ := graph_description_local_halfPlane hV hχ₁ hs he hbase hgraph
  have hS : IsOpen (euclideanGraphLift χ ⁻¹' Ω) := hΩ.preimage (euclideanGraphLift_contDiff hχ₁).continuous
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  have huS := h01_graph_pullback_memH01 hΩ hχ₁ (fun x _ => hK (x 0)) hu
  obtain ⟨r,hr,hrR,η,hη,hηc,hηs,hη1,hη01,_⟩ :=
    local_domain_agreement_boundary_cutoff hS hT hR hlocal huS
  exact ⟨χ,hχ,hcompact,R,hR,hlocal,r,hr,hrR,η,hη,hηc,hηs,hη1,hη01⟩

#print axioms graph_description_local_halfPlane
#print axioms finite_C4_boundary_cutoff_memH01
end RadialPower.ProjectionBoundaryGeometry
