import PaperC2HolderUniform
import PaperC2HarmonicLiftC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal ENNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open RadialPower RadialPower.SharpSchauder RadialPower.ProjectionWeak
open RadialPower.ProjectionBoundaryRegularity
open SchauderBridge BoundaryGeometry.HolderGeometry
open DifferentialGeometry.Analysis.Schauder
local notation "E" => PlanarPDE.Plane

/-- Plain pointwise Holder data on a closed set determine an element of
the complete source Banach space with its quantitative norm. -/
theorem holder_data_of_pair_bound {S : Set E} {α : ℝ≥0} {f : E→ℝ} {M : ℝ}
    (hM : 0≤M) (hv : ∀x∈S,|f x|≤M)
    (hh : ∀x∈S,∀y∈S,|f x-f y|≤M*dist x y^(α:ℝ)) :
    ∃F : BoundedHolderSpace (X:=S) (F:=ℝ) α,
      (∀x : S,F x=f x) ∧ ‖F‖≤2*M := by
  let B : ℝ≥0 := ⟨M,hM⟩
  let g : S→ℝ := fun x=>f x
  have hH : HolderWith B α g := by
    intro x y
    rw [edist_dist,edist_dist,ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
    change ENNReal.ofReal (dist (f x) (f y)) ≤ (B:ℝ≥0∞)*ENNReal.ofReal (dist x y^(α:ℝ))
    rw [←ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (dist (f x) (f y)) ≤ ENNReal.ofReal M*ENNReal.ofReal (dist x y^(α:ℝ))
    rw [←ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.dist_eq,Subtype.dist_eq] using hh x x.property y y.property)
  have hs : eSupNormOn univ g ≤ ENNReal.ofReal M := by
    rw [eSupNormOn_le]
    intro x _
    exact ENNReal.ofReal_le_ofReal (by simpa only [g,Real.norm_eq_abs] using hv x x.property)
  have hN : eHolderGauge α g≤ENNReal.ofReal (2*M) := by
    calc
      _ ≤ ENNReal.ofReal M+(B:ℝ≥0∞) := add_le_add hs hH.eHolderNorm_le
      _ = ENNReal.ofReal (2*M) := by
        rw [←ENNReal.ofReal_coe_nnreal]
        change ENNReal.ofReal M+ENNReal.ofReal M=ENNReal.ofReal (2*M)
        rw [←ENNReal.ofReal_add hM hM]
        congr 1
        ring
  let F : BoundedHolderSpace (X:=S) (F:=ℝ) α :=
    ⟨g,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hN⟩
  refine ⟨F,fun _=>rfl,?_⟩
  change (eHolderGauge α g).toReal≤2*M
  simpa only [ENNReal.toReal_ofReal (by positivity : 0≤2*M)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hN

/-- The original uniform Schauder estimate accepts the actual continuous
source directly. No closed C2 regularity is presupposed for the solution. -/
theorem uniform_schauder_of_actual_source (D : PlanarPDE.Domain)
    {α₀ α : ℝ≥0} (hg : ∀x∈frontier D.region,C2alphaGraphBoundaryAt α₀ D.region x)
    (hα : 0<α) (hα1 : α<1) (hα₀ : α≤α₀) :
    ∃C>0,∀f u : E→ℝ,∀M : ℝ,0≤M →
      (∀x∈closure D.region,|f x|≤M) →
      (∀x∈closure D.region,∀y∈closure D.region,|f x-f y|≤M*dist x y^(α:ℝ)) →
      IsH01Poisson D.region f u → ContinuousOn u (closure D.region) →
      ActualC2HolderBound (α:ℝ) (closure D.region) u (C*M) := by
  obtain ⟨A,hA,hs⟩ := original_weak_uniform_schauder D hg hα hα1 hα₀
  refine ⟨2*A,by positivity,?_⟩
  intro f u M hM hv hh hP hu
  obtain ⟨F,hF,hFn⟩ := holder_data_of_pair_bound hM hv hh
  have he : ∀x∈D.region,
      f x=RadialPower.ProjectedLinear.closedDatumExtension (holderToBoundedContinuous hα F) x := by
    intro x hx
    rw [RadialPower.ProjectedLinear.closedDatumExtension_apply _ x (subset_closure hx),holderToBoundedContinuous_apply]
    exact (hF ⟨x,subset_closure hx⟩).symm
  have hPF := RadialPower.ProjectedLinear.isH01Poisson_source_congr D.isOpen hP (fun x hx=>he x hx)
  have hb := hs F u hu hPF
  have hbound : A*‖F‖≤2*A*M := by nlinarith only [mul_le_mul_of_nonneg_left hFn hA.le]
  refine ⟨hb.1,?_,?_⟩
  · intro x hx
    exact ⟨(hb.2.1 x hx).1.trans hbound,(hb.2.1 x hx).2.1.trans hbound,
      (hb.2.1 x hx).2.2.trans hbound⟩
  · intro x hx y hy
    have hh := mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg (dist_nonneg (x:=x) (y:=y)) (α:ℝ))
    exact ⟨(hb.2.2 x hx y hy).1.trans hh,(hb.2.2 x hx y hy).2.1.trans hh,
      (hb.2.2 x hx y hy).2.2.trans hh⟩

end PlanarArxiv.Construction
