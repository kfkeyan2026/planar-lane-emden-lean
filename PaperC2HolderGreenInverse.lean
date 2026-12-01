import PaperC2HolderGlobal
import PaperC2HolderExponent
import PaperHolderDistributionRegularity
import PaperGreenInterior
import PaperC2HarmonicLiftC1
import SharpHolderClosedData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal ENNReal BoundedContinuousFunction
namespace PlanarArxiv.SchauderBridge
open RadialPower RadialPower.SharpSchauder RadialPower.ProjectedLinear
open RadialPower.ProjectionWeak RadialPower.ProjectionBoundaryRegularity
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open DifferentialGeometry.Analysis.Schauder
local notation "E" => PlanarPDE.Plane

abbrev OriginalHolderData (D : PlanarPDE.Domain) (α : ℝ≥0) :=
  BoundedHolderSpace (X := closure D.region) (F := ℝ) α

variable (D : PlanarPDE.Domain)
local notation "μ" => volume.restrict D.region
local notation "r" => ENNReal.ofReal (((2:ℝ)+1)/2)
local notation "s" => ENNReal.ofReal ((2:ℝ)+1)
local instance finiteDomainMeasure : IsFiniteMeasure μ :=
  isFiniteMeasure_restrict.mpr (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
local instance sourceExponent : Fact (1 ≤ r) := ⟨by norm_num⟩
local instance rowExponent : Fact (1 ≤ s) := ⟨by norm_num⟩
local instance conjugateExponent : ENNReal.HolderConjugate r s := by
  have h : (((2:ℝ)+1)/2).HolderConjugate ((2:ℝ)+1) := by
    rw [Real.holderConjugate_iff]
    norm_num
  exact h.ennrealOfReal

def originalHolderSourceLp {α : ℝ≥0} (hα : 0 < α) : OriginalHolderData D α →L[ℝ] Lp ℝ r μ :=
  (closedDatumLpOperator D.isOpen r).comp (holderToBoundedContinuous hα)

variable (hg : ∀ x ∈ frontier D.region, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)

/-- The actual Perron Green inverse of the original Holder data. -/
def originalHolderGreen {α : ℝ≥0} (hα : 0 < α) (f : OriginalHolderData D α) (x : E) : ℝ :=
  GreenOperator.potential D hg (originalHolderSourceLp D hα f) x

theorem originalHolderGreen_evaluation {α : ℝ≥0} (hα : 0 < α) (x : E) :
    ∃ L : OriginalHolderData D α →L[ℝ] ℝ, ∀ f,
      L f=originalHolderGreen D hg hα f x := by
  let Q := PlanarPDE.LeastEnergy.realLpPairing μ r s
  let R := GreenOperator.row D hg ((2:ℝ)+1) (by norm_num) x
  refine ⟨(Q.flip R).comp (originalHolderSourceLp D hα),?_⟩
  intro f
  change Q (originalHolderSourceLp D hα f) R = _
  rw [PlanarPDE.LeastEnergy.realLpPairing_apply]
  apply integral_congr_ae
  have he := ((GreenOperator.uniform_rows D hg ((2:ℝ)+1) (by norm_num)).memLp x).coeFn_toLp
  filter_upwards [he] with y hy
  exact (congrArg (fun b => (originalHolderSourceLp D hα f) y*b) hy).trans (mul_comm _ _)

theorem originalHolderGreen_continuous_data {α : ℝ≥0} (hα : 0 < α) (x : E) :
    Continuous (fun f : OriginalHolderData D α => originalHolderGreen D hg hα f x) := by
  obtain ⟨L,hL⟩ := originalHolderGreen_evaluation D hg hα x
  exact L.continuous.congr hL

theorem originalHolderGreen_add {α : ℝ≥0} (hα : 0 < α)
    (f g : OriginalHolderData D α) (x : E) :
    originalHolderGreen D hg hα (f+g) x=
      originalHolderGreen D hg hα f x+originalHolderGreen D hg hα g x := by
  obtain ⟨L,hL⟩ := originalHolderGreen_evaluation D hg hα x
  simp only [←hL,map_add]

theorem originalHolderGreen_smul {α : ℝ≥0} (hα : 0 < α)
    (t : ℝ) (f : OriginalHolderData D α) (x : E) :
    originalHolderGreen D hg hα (t • f) x=t*originalHolderGreen D hg hα f x := by
  obtain ⟨L,hL⟩ := originalHolderGreen_evaluation D hg hα x
  simp only [←hL,map_smul,smul_eq_mul]

theorem originalHolderGreen_regular {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (f : OriginalHolderData D α) :
    let F := closedDatumExtension (holderToBoundedContinuous hα f)
    Continuous (originalHolderGreen D hg hα f) ∧
      EqOn (originalHolderGreen D hg hα f) 0 (frontier D.region) ∧
      IsH01Poisson D.region F (originalHolderGreen D hg hα f) ∧
      ContDiffOn ℝ 1 (originalHolderGreen D hg hα f) (closure D.region) := by
  let F := closedDatumExtension (holderToBoundedContinuous hα f)
  let U := originalHolderGreen D hg hα f
  let k := originalHolderSourceLp D hα f
  have hk : (k : E → ℝ) =ᵐ[μ] F :=
    closedDatumLpOperator_coeFn D.isOpen r (holderToBoundedContinuous hα f)
  have hfH : HolderOnWith ‖f‖₊ α F (closure D.region) := by
    intro x hx y hy
    simpa only [F,closedDatumExtension_apply _ x hx,closedDatumExtension_apply _ y hy,
      holderToBoundedContinuous_apply,Subtype.edist_eq] using
      (boundedHolderSpace_holderWith f) ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨hUc,hUz⟩ := GreenOperator.continuous_zero_boundary D hg (by norm_num : (2:ℝ) ≤ 2) k
  have hdist : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D.region →
      (∫ y in D.region,U y*Laplacian.laplacian φ y)=-(∫ y in D.region,F y*φ y) := by
    intro φ hφ hφc hφs
    have hd := GreenOperator.distribution D hg (Lp.stronglyMeasurable k).measurable
      ((Lp.memLp k).integrable (by norm_num : 1 ≤ r))
      (hφ.of_le (by norm_cast : (2:ℕ∞ω) ≤ (∞ : ℕ∞ω))) hφc hφs
    simp_rw [mul_neg,integral_neg] at hd
    have he : (∫ y in D.region,φ y*k y)=∫ y in D.region,F y*φ y :=
      integral_congr_ae (hk.mono (fun y hy => (congrArg (φ y*·) hy).trans (mul_comm _ _)))
    change -(∫ y in D.region,U y*Laplacian.laplacian φ y)=_ at hd
    linarith only [hd,he]
  have hUi := continuous_holder_distribution_classical D.isOpen hUc hα hα1
    (hfH.mono subset_closure) hdist
  have hUw := BoundaryRegularity.signed_C2_isH01Poisson D hg hUc.continuousOn hUz
    (fun x hx => (hUi x hx).1) F.continuous.continuousOn (fun x hx => (hUi x hx).2)
  have hUC1 := BoundaryRegularity.rough_poisson_closed_C1 D.isOpen hg
    (ClassicalH01.continuous_closed_memLp D F.continuous.continuousOn 2)
    (ClassicalH01.continuous_closed_memLp D F.continuous.continuousOn 4)
    hUw hUc.continuousOn (fun x hx => (hUi x hx).1)
  exact ⟨hUc,hUz,hUw,hUC1⟩

theorem originalHolderGreen_qualitative {α₀ α : ℝ≥0}
    (hgraph : ∀ x ∈ frontier D.region, C2alphaGraphBoundaryAt α₀ D.region x)
    (hα : 0 < α) (hα1 : α < 1) (hα₀ : α ≤ α₀)
    (f : OriginalHolderData D α) :
    ∃ A > 0, ActualC2HolderBound (α:ℝ) (closure D.region) (originalHolderGreen D hg hα f) A := by
  have hp := originalHolderGreen_regular D hg hα hα1 f
  have hH : HolderOnWith ‖f‖₊ α
      (closedDatumExtension (holderToBoundedContinuous hα f)) (closure D.region) := by
    intro x hx y hy
    simpa only [closedDatumExtension_apply _ x hx,closedDatumExtension_apply _ y hy,
      holderToBoundedContinuous_apply,Subtype.edist_eq] using
      (boundedHolderSpace_holderWith f) ⟨x,hx⟩ ⟨y,hy⟩
  exact original_poisson_C2Holder_global_holder_on D.isOpen
    (D.compact.isBounded.subset subset_closure)
    (fun x hx => (hgraph x hx).of_exponent_le hα₀)
    (closedDatumExtension (holderToBoundedContinuous hα f)).continuous.continuousOn
    hp.2.2.2 hp.2.2.1 hp.2.1 hα hα1 hH

end PlanarArxiv.SchauderBridge
