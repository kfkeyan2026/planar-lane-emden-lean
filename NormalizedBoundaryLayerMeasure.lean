import PlanarPDE
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Connected.Clopen

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.NormalizedBoundary

/-- The actual interior boundary layer. The frontier itself is excluded. -/
def interiorBoundaryLayer {X : Type*} [PseudoMetricSpace X]
    (Ω : Set X) (t : ℝ) : Set X :=
  {x | x ∈ Ω ∧ infDist x (frontier Ω) < t}

theorem interiorBoundaryLayer_subset {X : Type*} [PseudoMetricSpace X]
    (Ω : Set X) (t : ℝ) : interiorBoundaryLayer Ω t ⊆ Ω := fun _ h => h.1

theorem interiorBoundaryLayer_mono {X : Type*} [PseudoMetricSpace X]
    (Ω : Set X) {s t : ℝ} (h : s ≤ t) :
    interiorBoundaryLayer Ω s ⊆ interiorBoundaryLayer Ω t :=
  fun _ hx => ⟨hx.1,hx.2.trans_le h⟩

theorem isOpen_interiorBoundaryLayer {X : Type*} [PseudoMetricSpace X]
    {Ω : Set X} (hΩ : IsOpen Ω) (t : ℝ) :
    IsOpen (interiorBoundaryLayer Ω t) :=
  hΩ.inter (isOpen_lt (continuous_infDist_pt (frontier Ω)) continuous_const)

/-- Finite measure continuity gives genuine vanishing of the interior layers.
No rate of decay or boundary-measure-zero conclusion is assumed. -/
theorem interiorBoundaryLayer_measure_tendsto_zero
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {Ω : Set X} (hΩ : IsOpen Ω)
    (hfront : (frontier Ω).Nonempty) (hfin : μ Ω ≠ ∞) :
    Tendsto (fun t : ℝ => μ (interiorBoundaryLayer Ω t))
      (𝓝[>] 0) (𝓝 0) := by
  have hinter : (⋂ t > (0:ℝ), interiorBoundaryLayer Ω t) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxΩ : x ∈ Ω := (mem_iInter.mp (mem_iInter.mp hx 1) (by norm_num)).1
    have hxF : x ∉ frontier Ω := by
      rw [hΩ.frontier_eq]
      exact fun h => h.2 hxΩ
    have hd : 0 < infDist x (frontier Ω) :=
      (isClosed_frontier.notMem_iff_infDist_pos hfront).mp hxF
    exact (lt_irrefl (infDist x (frontier Ω)))
      (mem_iInter.mp (mem_iInter.mp hx (infDist x (frontier Ω))) hd).2
  have ht := tendsto_measure_biInter_gt
    (μ := μ) (s := interiorBoundaryLayer Ω) (a := (0:ℝ))
    (fun t _ => (isOpen_interiorBoundaryLayer hΩ t).measurableSet.nullMeasurableSet)
    (fun i j _ hij => interiorBoundaryLayer_mono Ω hij)
    ⟨1,by norm_num,ne_top_of_le_ne_top hfin (measure_mono (interiorBoundaryLayer_subset Ω 1))⟩
  simpa only [hinter,measure_empty,Function.comp_def] using ht

/-- Every original bounded nonempty planar domain has a nonempty frontier. -/
theorem domain_frontier_nonempty (D : Domain) : (frontier D.region).Nonempty := by
  refine nonempty_frontier_iff.mpr ⟨D.nonempty,?_⟩
  intro h
  apply D.compact.ne_univ
  rw [h,closure_univ]

theorem domain_boundary_layer_area_tendsto_zero (D : Domain) :
    Tendsto (fun t : ℝ => volume (interiorBoundaryLayer D.region t))
      (𝓝[>] 0) (𝓝 0) := by
  exact interiorBoundaryLayer_measure_tendsto_zero D.isOpen
    (domain_frontier_nonempty D)
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne

theorem domain_boundary_layer_real_area_tendsto_zero (D : Domain) :
    Tendsto (fun t : ℝ => volume.real (interiorBoundaryLayer D.region t))
      (𝓝[>] 0) (𝓝 0) := by
  simpa only [ENNReal.toReal_zero,Function.comp_def,measureReal_def] using
    (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).tendsto.comp
      (domain_boundary_layer_area_tendsto_zero D)

end PlanarPDE.NormalizedBoundary
