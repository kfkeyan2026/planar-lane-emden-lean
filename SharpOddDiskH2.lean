import SharpOddDiskSchauder
import LinearGlobalRoughH2Norm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis SignedGreen ProjectionBoundaryGeometry ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem oddDisk_source_memLp {α : ℝ≥0} {S R : ℝ} (hα : 0<α)
    (f : FlatHolderData α S) (p : ℝ≥0∞) :
    MemLp (oddReflection (fun z=>f.1 z) ∘ planeComplex) p
      (volume.restrict (ball (0:E) R)) := by
  let : IsFiniteMeasure (volume.restrict (ball (0:E) R)) :=
    isFiniteMeasure_restrict.mpr isBounded_ball.measure_lt_top.ne
  obtain ⟨hi,_hs,hb,_hz⟩ := supportedHolder_odd_source hα f
  have hm : MeasurePreserving planeComplex volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr_symm
  have hg := hm.integrable_comp_of_integrable hi
  have htop : MemLp (oddReflection (fun z=>f.1 z) ∘ planeComplex) ∞
      (volume.restrict (ball (0:E) R)) :=
    memLp_top_of_bound hg.aestronglyMeasurable.restrict ‖f‖
      (Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs,Function.comp_apply] using hb (planeComplex x)))
  exact htop.mono_exponent le_top

/-- The same disk solution used by every Holder operator has genuine
global H2 witnesses, even though its odd forcing may jump at the diameter.
This allows comparison in the rough H2 uniqueness theorem. -/
theorem oddDiskDirichletPotential_H2_bound {α : ℝ≥0}
    (hα : 0<α) (hα1 : α<1) (S R : ℝ) (hR : 0<R) :
    ∃ C : ℝ,0<C ∧ ∀ f : FlatHolderData α S,
      MemW2 (oddDiskDirichletPotential hα hα1 hR f) (ball (0:E) R) ∧
      ∀ (w : DeGiorgi.MemW1pWitness 2 (oddDiskDirichletPotential hα hα1 hR f) (ball (0:E) R))
        (wd : ∀ j : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>w.weakGrad x j) (ball (0:E) R)),
        w22Size w wd≤C*‖f‖ := by
  obtain ⟨C,hC,hbound⟩ := finite_C4_poisson_global_H2_source_bound isOpen_ball isBounded_ball
    (actual_disk_C4_graph R hR)
  refine ⟨C,hC,?_⟩
  intro f
  have hf := oddDisk_source_memLp (R:=R) hα f 2
  have hp := (oddDiskDirichletPotential_spec hα hα1 hR f).2.1
  obtain ⟨hmem,hest⟩ := hbound _ _ hf hp
  refine ⟨hmem,?_⟩
  exact hest ‖f‖ (norm_nonneg f) (fun x _=>(supportedHolder_odd_source hα f).2.2.1 (planeComplex x))

end RadialPower.SharpSchauder
