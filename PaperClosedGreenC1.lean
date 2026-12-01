import PaperClosedDirichletGraph
import PaperGreenInterior
import PaperC2UniqueDiff
import PaperClosedFirstJetFromValues

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal BoundedContinuousFunction
namespace PlanarArxiv.GreenOperator
open PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak
local notation "E" => PlanarPDE.Plane
variable (D : PlanarPDE.Domain)
local notation "μ" => volume.restrict D.region
local notation "r" => ENNReal.ofReal (((2:ℝ)+1)/2)
local instance C1finiteDomainMeasure : IsFiniteMeasure μ :=
  isFiniteMeasure_restrict.mpr (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
local instance C1sourceExponent : Fact (1 ≤ r) := ⟨by norm_num⟩
variable (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)

/-- Continuous data have an actual C1 representative on the original C2
closure. Interior C1 and the rough weak boundary theorem suffice. -/
theorem closedGreenOperator_closed_C1 (f : closure D.region →ᵇ ℝ) :
    ContDiffOn ℝ 1 (potential D hg (closedDatumExtension f)) (closure D.region) := by
  let P := potential D hg (closedDatumExtension f)
  have hPc := (closedGreenOperator_continuous_zero D hg f).1
  have hP := closedGreenOperator_poisson D hg f
  have hf := (closedDatumExtension f).continuous.continuousOn (s:=closure D.region)
  have hi : ContDiffOn ℝ 1 P D.region := by
    have hh := interior_C1 D hg (by norm_num : (2:ℝ)≤2) (closedDatumLpOperator D.isOpen r f)
      (closedDatumLpOperator_coeFn D.isOpen r f) hf
    have he := funext (potential_congr D hg (closedDatumLpOperator_coeFn D.isOpen r f))
    rwa [he] at hh
  intro x hx
  by_cases hxi : x∈D.region
  · exact ((hi x hxi).contDiffAt (D.isOpen.mem_nhds hxi)).contDiffWithinAt
  · have hxf : x∈frontier D.region := ⟨hx,by simpa only [D.isOpen.interior_eq] using hxi⟩
    obtain ⟨U,hU,hxU,hpatch⟩ := C2GraphBoundaryAt_rough_poisson_patch_C1 D.isOpen (hg x hxf)
    obtain ⟨g,hgc,he⟩ := hpatch (ClassicalH01.continuous_closed_memLp D hf 2)
      (ClassicalH01.continuous_closed_memLp D hf 4) hP hPc.continuousOn
    have heq : P =ᶠ[𝓝[closure D.region] x] g := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)]
        with y hy hyU
      exact (he ⟨hy,hyU⟩).symm
    exact hgc.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq_of_mem heq hx

/-- One constant, selected before the continuous datum, controls the value
and genuine within derivative of the actual zero-Dirichlet Green solution. -/
theorem closedGreenOperator_uniform_C1 :
    ∃ C > 0, ∀ (f : closure D.region →ᵇ ℝ) (x : E), x∈closure D.region →
      |potential D hg (closedDatumExtension f) x|+
        ‖fderivWithin ℝ (potential D hg (closedDatumExtension f)) (closure D.region) x‖≤C*‖f‖ := by
  let u (f : closure D.region →ᵇ ℝ) := potential D hg (closedDatumExtension f)
  let G := closedGreenOperator D hg
  have he (f : closure D.region →ᵇ ℝ) (x : closure D.region) : G f x=u f x :=
    closedGreenOperator_apply D hg f x
  have hadd : ∀ f g, EqOn (u (f+g)) (u f+u g) (closure D.region) := by
    intro f g x hx
    simp only [Pi.add_apply,←he _ ⟨x,hx⟩,map_add,BoundedContinuousFunction.add_apply]
  have hsmul : ∀ (t : ℝ) f, EqOn (u (t • f)) (t • u f) (closure D.region) := by
    intro t f x hx
    simp only [Pi.smul_apply,←he _ ⟨x,hx⟩,map_smul,BoundedContinuousFunction.smul_apply,smul_eq_mul]
  have hC (f : closure D.region →ᵇ ℝ) := closedGreenOperator_closed_C1 D hg f
  have hUD := BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hg
  have hval (x : E) (hx : x∈closure D.region) : Continuous (fun f => u f x) := by
    have hv : Continuous (fun f => G f ⟨x,hx⟩) :=
      ((BoundedContinuousFunction.evalCLM ℝ (⟨x,hx⟩ : closure D.region)).comp G).continuous
    exact hv.congr (fun f => he f ⟨x,hx⟩)
  have hj := SchauderBridge.closed_first_jet_continuous_of_values D.isOpen hUD u hadd hsmul hC hval
  let L (x : closure D.region) : (closure D.region →ᵇ ℝ) →L[ℝ] (E [×1]→L[ℝ] ℝ) :=
    { toLinearMap :=
        { toFun := fun f => iteratedFDerivWithin ℝ 1 (u f) (closure D.region) x
          map_add' := fun f g => by
            rw [iteratedFDerivWithin_congr (hadd f g) x.property 1]
            exact iteratedFDerivWithin_add_apply (hC f x x.property) (hC g x x.property) hUD x.property
          map_smul' := fun t f => by
            rw [iteratedFDerivWithin_congr (hsmul t f) x.property 1]
            exact iteratedFDerivWithin_const_smul_apply (hC f x x.property) hUD x.property }
      cont := hj x x.property }
  have hpoint : ∀ f, ∃ M : ℝ, ∀ x : closure D.region, ‖L x f‖≤M := by
    intro f
    obtain ⟨M,hM⟩ := D.compact.exists_bound_of_continuousOn
      ((hC f).continuousOn_iteratedFDerivWithin le_rfl hUD)
    exact ⟨M,fun x => hM x x.property⟩
  obtain ⟨M,hM⟩ := banach_steinhaus (g:=L) hpoint
  refine ⟨‖G‖+|M|+1,by positivity,?_⟩
  intro f x hx
  have hv : |u f x|≤‖G‖*‖f‖ := by
    rw [←he f ⟨x,hx⟩,←Real.norm_eq_abs]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans (G.le_opNorm f)
  have hd : ‖fderivWithin ℝ (u f) (closure D.region) x‖ ≤ |M| * ‖f‖ := by
    have hh := ((L ⟨x,hx⟩).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right ((hM ⟨x,hx⟩).trans (le_abs_self M)) (norm_nonneg f))
    change ‖iteratedFDerivWithin ℝ 1 (u f) (closure D.region) x‖ ≤ |M| * ‖f‖ at hh
    simpa only [norm_iteratedFDerivWithin_one (u f) (hUD x hx)] using hh
  change |u f x|+‖fderivWithin ℝ (u f) (closure D.region) x‖≤(‖G‖+|M|+1)*‖f‖
  nlinarith [norm_nonneg f]

end PlanarArxiv.GreenOperator
