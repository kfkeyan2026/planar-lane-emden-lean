import PaperGreenRepresentation
import PaperGreenCutoffSplit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary
open scoped Topology ENNReal
namespace PlanarArxiv.GreenOperator
local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- The actual continuous source, without a choice of Lp representative. -/
theorem classical_green_identity (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {f w : P → ℝ} (hf : ContinuousOn f (closure D.region))
    (hw : ContinuousOn w (closure D.region))
    (hz : EqOn w (fun _ => 0) (frontier D.region))
    (hs : ∀ x ∈ D.region, ContDiffAt ℝ 2 w x)
    (hP : ∀ x ∈ D.region, -Laplacian.laplacian w x=f x) :
    EqOn w (potential D hg f) (closure D.region) := by
  let : IsFiniteMeasure (volume.restrict D.region) := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  let : Fact (1 ≤ ENNReal.ofReal (((2:ℝ)+1)/2)) := ⟨by norm_num⟩
  obtain ⟨M,hM⟩ := D.compact.exists_bound_of_continuousOn hf
  have hfm : AEStronglyMeasurable f (volume.restrict D.region) :=
    (hf.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have hfLp : MemLp f (ENNReal.ofReal (((2:ℝ)+1)/2)) (volume.restrict D.region) :=
    MemLp.of_bound hfm M (by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      exact hM x (subset_closure hx))
  let F := hfLp.toLp f
  have hforce : ∀ᵐ x ∂volume.restrict D.region, -Laplacian.laplacian w x=F x := by
    filter_upwards [hfLp.coeFn_toLp,ae_restrict_mem D.isOpen.measurableSet] with x hx hxΩ
    exact (hP x hxΩ).trans hx.symm
  have hrep := classical_representation D hg (p := 2) (by norm_num) F hw hz hs hforce
  intro x hx
  refine (hrep hx).trans ?_
  apply integral_congr_ae
  filter_upwards [hfLp.coeFn_toLp] with y hy
  rw [hy]

theorem solution_green_identity (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (Z : Solution D p q) :
    EqOn Z.u (potential D hg (fun y => (Z.v y)^p)) (closure D.region) ∧
    EqOn Z.v (potential D hg (fun y => (Z.u y)^q)) (closure D.region) := by
  constructor
  · exact classical_green_identity D hg
      (Z.continuous_v.rpow_const (fun _ _ => Or.inr hp.le))
      Z.continuous_u Z.boundary_u Z.smooth_u Z.equation_u
  · exact classical_green_identity D hg
      (Z.continuous_u.rpow_const (fun _ _ => Or.inr hq.le))
      Z.continuous_v Z.boundary_v Z.smooth_v Z.equation_v

theorem potential_const_mul (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (f : P → ℝ) (t : ℝ) (x : P) :
    potential D hg (fun y => t*f y) x=t*potential D hg f x := by
  rw [potential,potential,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by ring

end PlanarArxiv.GreenOperator
