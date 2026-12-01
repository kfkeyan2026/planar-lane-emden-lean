import PaperC2HolderGreenInverse
import PaperClosedFirstJetFromValues
import SharpC2ZeroHolderOperations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal ENNReal BoundedContinuousFunction
namespace PlanarArxiv.SchauderBridge
open RadialPower RadialPower.SharpSchauder RadialPower.ProjectedLinear
open RadialPower.ProjectionWeak RadialPower.ProjectionBoundaryRegularity
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open DifferentialGeometry.Analysis.Schauder
local notation "E" => PlanarPDE.Plane

theorem actual_holder_bound_congr {α A : ℝ} {S : Set E} {u v : E → ℝ}
    (hb : ActualC2HolderBound α S u A) (he : EqOn v u S) :
    ActualC2HolderBound α S v A := by
  refine ⟨hb.1.congr (fun x hx => he hx),?_,?_⟩
  · intro x hx
    simpa only [he hx,fderivWithin_congr he (he hx),
      iteratedFDerivWithin_congr he hx 2] using hb.2.1 x hx
  · intro x hx y hy
    simpa only [he hx,he hy,fderivWithin_congr he (he hx),fderivWithin_congr he (he hy),
      iteratedFDerivWithin_congr he hx 2,iteratedFDerivWithin_congr he hy 2]
      using hb.2.2 x hx y hy

theorem originalHolderGreen_unique (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (f : OriginalHolderData D α) {u : E → ℝ}
    (hu : ContinuousOn u (closure D.region))
    (hP : IsH01Poisson D.region
      (closedDatumExtension (holderToBoundedContinuous hα f)) u) :
    EqOn u (originalHolderGreen D hg hα f) (closure D.region) := by
  have hp := originalHolderGreen_regular D hg hα hα1 f
  exact SignedGreen.continuous_dirichlet_representatives_unique D.isOpen
    (D.compact.isBounded.subset subset_closure) hP hp.2.2.1 hu hp.1.continuousOn

theorem originalHolderGreen_uniform_of_first_jets (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    {α₀ α : ℝ≥0}
    (hgraph : ∀ x ∈ frontier D.region, C2alphaGraphBoundaryAt α₀ D.region x)
    (hα : 0 < α) (hα1 : α < 1) (hα₀ : α ≤ α₀)
    (hfirst : ∀ x ∈ closure D.region, Continuous (fun f : OriginalHolderData D α =>
      iteratedFDerivWithin ℝ 1 (originalHolderGreen D hg hα f) (closure D.region) x)) :
    ∃ C > 0, ∀ f : OriginalHolderData D α,
      ActualC2HolderBound (α:ℝ) (closure D.region) (originalHolderGreen D hg hα f) (C*‖f‖) := by
  have hUD := finite_C2_uniqueDiffOn_closure D.isOpen hg
  apply exists_uniform_actualC2HolderBound D.isOpen hUD hα (originalHolderGreen D hg hα)
    (fun f g x _ => originalHolderGreen_add D hg hα f g x)
    (fun t f x _ => originalHolderGreen_smul D hg hα t f x)
  · intro f
    obtain ⟨A,hA,hB⟩ := originalHolderGreen_qualitative D hg hgraph hα hα1 hα₀ f
    exact ⟨A,hA.le,hB⟩
  · intro x _
    exact originalHolderGreen_continuous_data D hg hα x
  · exact hfirst

/-- The constant is selected before the actual Holder datum. Every
regularity and continuity input is derived from the original Green inverse. -/
theorem originalHolderGreen_uniform (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    {α₀ α : ℝ≥0}
    (hgraph : ∀ x ∈ frontier D.region, C2alphaGraphBoundaryAt α₀ D.region x)
    (hα : 0 < α) (hα1 : α < 1) (hα₀ : α ≤ α₀) :
    ∃ C > 0, ∀ f : OriginalHolderData D α,
      ActualC2HolderBound (α:ℝ) (closure D.region) (originalHolderGreen D hg hα f) (C*‖f‖) := by
  have hUD := finite_C2_uniqueDiffOn_closure D.isOpen hg
  have hfirst := closed_first_jet_continuous_of_values D.isOpen hUD
    (originalHolderGreen D hg hα)
    (fun f g x _ => originalHolderGreen_add D hg hα f g x)
    (fun t f x _ => originalHolderGreen_smul D hg hα t f x)
    (fun f => (originalHolderGreen_regular D hg hα hα1 f).2.2.2)
    (fun x _ => originalHolderGreen_continuous_data D hg hα x)
  exact originalHolderGreen_uniform_of_first_jets D hg hgraph hα hα1 hα₀ hfirst

/-- The same uniform estimate applies to every continuous representative
of the original H01 solution, with no C1 or C2 premise on that representative. -/
theorem original_weak_uniform_schauder (D : PlanarPDE.Domain)
    {α₀ α : ℝ≥0}
    (hgraph : ∀ x ∈ frontier D.region, C2alphaGraphBoundaryAt α₀ D.region x)
    (hα : 0 < α) (hα1 : α < 1) (hα₀ : α ≤ α₀) :
    ∃ C > 0, ∀ (f : OriginalHolderData D α) (u : E → ℝ),
      ContinuousOn u (closure D.region) →
      IsH01Poisson D.region (closedDatumExtension (holderToBoundedContinuous hα f)) u →
      ActualC2HolderBound (α:ℝ) (closure D.region) u (C*‖f‖) := by
  let hg := fun x hx => (hgraph x hx).to_C2
  obtain ⟨C,hC,hB⟩ := originalHolderGreen_uniform D hg hgraph hα hα1 hα₀
  refine ⟨C,hC,?_⟩
  intro f u hu hP
  exact actual_holder_bound_congr (hB f) (originalHolderGreen_unique D hg hα hα1 f hu hP)

/-- An arbitrary weak H01 representative has a true zero-trace C2,alpha
representative satisfying the uniform estimate; no prior continuity is required. -/
theorem original_weak_schauder_representative (D : PlanarPDE.Domain)
    {α₀ α : ℝ≥0}
    (hgraph : ∀ x ∈ frontier D.region, C2alphaGraphBoundaryAt α₀ D.region x)
    (hα : 0 < α) (hα1 : α < 1) (hα₀ : α ≤ α₀) :
    ∃ C > 0, ∀ (f : OriginalHolderData D α) (P : E → ℝ),
      IsH01Poisson D.region (closedDatumExtension (holderToBoundedContinuous hα f)) P →
      ∃ u : E → ℝ, u =ᵐ[volume.restrict D.region] P ∧
        EqOn u 0 (frontier D.region) ∧
        IsH01Poisson D.region (closedDatumExtension (holderToBoundedContinuous hα f)) u ∧
        ActualC2HolderBound (α:ℝ) (closure D.region) u (C*‖f‖) := by
  let hg := fun x hx => (hgraph x hx).to_C2
  obtain ⟨C,hC,hB⟩ := originalHolderGreen_uniform D hg hgraph hα hα1 hα₀
  refine ⟨C,hC,?_⟩
  intro f P hP
  have hp := originalHolderGreen_regular D hg hα hα1 f
  exact ⟨originalHolderGreen D hg hα f,
    hp.2.2.1.ae_unique D.isOpen (D.compact.isBounded.subset subset_closure) hP,
    hp.2.1,hp.2.2.1,hB f⟩

/-- The actual Green inverse is a bounded linear map into the genuine
closed-domain C2,alpha zero-trace jet space. -/
theorem originalHolderGreen_bounded_operator (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    {α₀ α : ℝ≥0}
    (hgraph : ∀ x ∈ frontier D.region, C2alphaGraphBoundaryAt α₀ D.region x)
    (hα : 0 < α) (hα1 : α < 1) (hα₀ : α ≤ α₀) :
    ∃ T : OriginalHolderData D α →L[ℝ]
        C2ZeroHolderSpace α D.region (finite_C2_uniqueDiffOn_closure D.isOpen hg),
      ∀ (f : OriginalHolderData D α) (x : closure D.region),
        c2ZeroHolderValueCLM (finite_C2_uniqueDiffOn_closure D.isOpen hg) (T f) x=
          originalHolderGreen D hg hα f x := by
  obtain ⟨C,hC,hB⟩ := originalHolderGreen_uniform D hg hgraph hα hα1 hα₀
  let hUD := finite_C2_uniqueDiffOn_closure D.isOpen hg
  let u := originalHolderGreen D hg hα
  have hadd : ∀ f g, EqOn (u (f+g)) (u f+u g) (closure D.region) :=
    fun f g x _ => originalHolderGreen_add D hg hα f g x
  have hsmul : ∀ (t : ℝ) f, EqOn (u (t • f)) (t • u f) (closure D.region) :=
    fun t f x _ => originalHolderGreen_smul D hg hα t f x
  have hz : ∀ f, EqOn (u f) (fun _ => 0) (frontier D.region) :=
    fun f => (originalHolderGreen_regular D hg hα hα1 f).2.1
  refine ⟨c2ZeroHolderFamilyCLM hUD u hadd hsmul hC.le hB hz,?_⟩
  intro f x
  exact c2ZeroHolderFamilyCLM_value hUD u hadd hsmul hC.le hB hz f x

end PlanarArxiv.SchauderBridge
