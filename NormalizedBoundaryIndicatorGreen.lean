import LeastEnergyActualGreenContinuousBound
import GreenQuotientWeakPositivity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.NormalizedBoundary
open GreenQuotient RadialPower.ProjectedLinear RadialPower.ProjectionWeak
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every actual small-set indicator has a genuine nonnegative Dirichlet
potential with uniform bound proportional to the square root of its area. -/
theorem indicator_green_small_set_bound (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Set E, MeasurableSet A → A ⊆ D.region →
      ∃ τ : E → ℝ, Continuous τ ∧
        IsH01Poisson D.region (A.indicator (fun _ => (1:ℝ))) τ ∧
        (∀ x ∈ closure D.region, 0 ≤ τ x) ∧
        (∀ x ∈ closure D.region, τ x ≤ C*Real.sqrt (volume.real A)) := by
  let hb := D.compact.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : Fact (1 ≤ ENNReal.ofReal (2:ℝ)) := ⟨by norm_num⟩
  let L := diam (closure D.region)+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hdiam : ∀ x ∈ closure D.region, ∀ y ∈ D.region, ‖x-y‖ < L := by
    intro x hx y hy
    rw [←dist_eq_norm]
    exact (dist_le_diam_of_mem D.compact.isBounded hx (subset_closure hy)).trans_lt
      (by dsimp [L]; linarith)
  obtain ⟨C,hC,hbound⟩ := actual_boundedGreenOperator_has_source_norm_bound
    (r := 2) D.isOpen hb hg hL (by norm_num) (by norm_num) hdiam
  refine ⟨C,hC,?_⟩
  intro A hA hsub
  let f := A.indicator (fun _ : E => (1:ℝ))
  have hf : MemLp f ∞ (volume.restrict D.region) :=
    (memLp_const (1:ℝ)).indicator hA
  let b := hf.toLp f
  let T := boundedGreenOperator D.isOpen hb hg b
  let τ := closedDatumExtension T
  have ht : Continuous τ := τ.continuous
  have hτ (x : E) (hx : x ∈ closure D.region) : τ x = T ⟨x,hx⟩ :=
    closedDatumExtension_apply T x hx
  have hp : IsH01Poisson D.region f τ :=
    (boundedGreenOperator_graph D.isOpen hb hg b hf.coeFn_toLp.symm ht.continuousOn).mp
      (fun x => hτ x x.property)
  have hfn : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ A <;> simp [f,hx]
  have hn : ‖linftyInclusion (volume.restrict D.region) (ENNReal.ofReal (2:ℝ)) b‖ =
      Real.sqrt (volume.real A) := by
    rw [Lp.norm_def,eLpNorm_congr_ae ((linftyInclusion_coeFn _ _ b).trans hf.coeFn_toLp)]
    rw [show f = A.indicator (fun _ : E => (1:ℝ)) from rfl,
      eLpNorm_indicator_const hA (by norm_num) ENNReal.ofReal_ne_top]
    rw [ENNReal.toReal_mul,←ENNReal.toReal_rpow,toReal_enorm,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤2),
      Measure.restrict_apply hA,inter_eq_left.mpr hsub]
    simp only [norm_one,one_mul,Real.sqrt_eq_rpow,measureReal_def]
  refine ⟨τ,ht,hp,weak_dirichlet_nonneg D.isOpen hb hg
    (Eventually.of_forall hfn) hp ht.continuousOn,?_⟩
  intro x hx
  calc
    τ x = T ⟨x,hx⟩ := hτ x hx
    _ ≤ ‖T‖ := BoundedContinuousFunction.apply_le_norm T _
    _ ≤ C*Real.sqrt (volume.real A) := by
      simpa only [hn] using hbound b

end PlanarPDE.NormalizedBoundary
