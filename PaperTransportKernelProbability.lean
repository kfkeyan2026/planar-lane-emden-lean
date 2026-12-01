import PaperTransportGreenDifference
import RobinMinimumBoundedKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE PlanarPDE.NormalizedBoundary
open scoped Topology ContDiff
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

def interiorTransportGreenDifference (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) (φ : E → E) : E × E → ℝ :=
  (D.region ×ˢ D.region).indicator (fun z => transportGreen D hg (φ z.1,φ z.2)-transportGreen D hg z)

theorem interiorTransportGreenDifference_measurable (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (φ : E → E) (hφ : Continuous φ) (hφΩ : MapsTo φ D.region D.region) :
    Measurable (interiorTransportGreenDifference D hg φ) := by
  classical
  let F := fun z:E × E => (φ z.1,φ z.2)
  have hF : Continuous F := by dsimp [F];fun_prop
  have hm : MapsTo F (D.region ×ˢ D.region) (D.region ×ˢ D.region) := fun z hz => ⟨hφΩ hz.1,hφΩ hz.2⟩
  have hH := (Perron.regularValue_joint_C2 D hg).continuousOn
  have hR : ContinuousOn (fun z => transportRegular D hg (F z)-transportRegular D hg z)
      (D.region ×ˢ D.region) := (hH.comp hF.continuousOn hm).sub hH
  have hRmeas : Measurable ((D.region ×ˢ D.region).indicator
      (fun z => transportRegular D hg (F z)-transportRegular D hg z)) := by
    have heq : (D.region ×ˢ D.region).indicator (fun z => transportRegular D hg (F z)-transportRegular D hg z) =
        (D.region ×ˢ D.region).piecewise (fun z => transportRegular D hg (F z)-transportRegular D hg z) (fun _=>0) := by
      ext z
      by_cases hz:z∈D.region ×ˢ D.region <;> simp [hz]
    rw [heq]
    exact hR.measurable_piecewise (g:=fun _=>0) continuousOn_const (D.isOpen.prod D.isOpen).measurableSet
  have hLmeas : Measurable (fun z:E × E =>
      -Real.log ‖φ z.1-φ z.2‖/(2*Real.pi)+Real.log ‖z.1-z.2‖/(2*Real.pi)) := by
    fun_prop
  have he : interiorTransportGreenDifference D hg φ =
      (fun z => (D.region ×ˢ D.region).indicator
        (fun w:E × E => -Real.log ‖φ w.1-φ w.2‖/(2*Real.pi)+Real.log ‖w.1-w.2‖/(2*Real.pi)) z-
        (D.region ×ˢ D.region).indicator (fun w => transportRegular D hg (F w)-transportRegular D hg w) z) := by
    funext z
    by_cases hz:z∈D.region ×ˢ D.region
    · simp only [interiorTransportGreenDifference,indicator_of_mem hz,transportGreen_eq_log,F];ring
    · simp only [interiorTransportGreenDifference,indicator_of_notMem hz,sub_self]
  rw [he]
  exact (hLmeas.indicator (D.isOpen.prod D.isOpen).measurableSet).sub hRmeas

theorem interiorTransportGreenDifference_bounded (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) {L : Set E}
    (hL : IsCompact L) (hLΩ : L ⊆ D.region)
    (φ : E → E) (hinj : Function.Injective φ) (hφΩ : MapsTo φ D.region D.region)
    (hid : ∀x,x∉L → φ x=x) {K : ℝ} (hK : 1 ≤ K)
    (hupper : ∀x y,‖φ x-φ y‖ ≤ K*‖x-y‖)
    (hlower : ∀x y,‖x-y‖ ≤ K*‖φ x-φ y‖) :
    ∃C:ℝ,0 < C ∧ ∀z,‖interiorTransportGreenDifference D hg φ z‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := transport_green_difference_bounded D hg hL hLΩ φ hinj hφΩ hid hK hupper hlower
  refine ⟨C,hC,fun z => ?_⟩
  by_cases hz:z∈D.region ×ˢ D.region
  · simpa only [interiorTransportGreenDifference,indicator_of_mem hz,Real.norm_eq_abs] using hbound z.1 hz.1 z.2 hz.2
  · simp only [interiorTransportGreenDifference,indicator_of_notMem hz,norm_zero]
    exact hC.le

theorem interiorTransportGreenDifference_continuousAt (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (φ : E → E) (hφ : Continuous φ) {a b:E} (ha:a∈D.region) (hbΩ:b∈D.region)
    (hlocal : ∀ᶠx in 𝓝 a,φ x=x+(b-a)) :
    ContinuousAt (interiorTransportGreenDifference D hg φ) (a,a) ∧
    interiorTransportGreenDifference D hg φ (a,a)=Perron.robinValue D hg a-Perron.robinValue D hg b := by
  obtain ⟨hc,he⟩ := transport_green_difference_continuousAt_diagonal D hg φ hφ ha hbΩ hlocal
  have heq : (fun z:E × E => transportGreen D hg (φ z.1,φ z.2)-transportGreen D hg z)
      =ᶠ[𝓝 (a,a)] interiorTransportGreenDifference D hg φ := by
    filter_upwards [(D.isOpen.prod D.isOpen).mem_nhds ⟨ha,ha⟩] with z hz
    dsimp only [interiorTransportGreenDifference]
    rw [indicator_of_mem hz]
  refine ⟨hc.congr heq,?_⟩
  simpa only [interiorTransportGreenDifference,indicator_of_mem (show (a,a)∈D.region ×ˢ D.region from ⟨ha,ha⟩)] using he

theorem transport_green_difference_probability_limit (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) {L : Set E}
    (hL : IsCompact L) (hLΩ : L ⊆ D.region)
    (φ : E → E) (hφ : Continuous φ) (hinj : Function.Injective φ) (hφΩ : MapsTo φ D.region D.region)
    (hid : ∀x,x∉L → φ x=x) {K : ℝ} (hK : 1 ≤ K)
    (hupper : ∀x y,‖φ x-φ y‖ ≤ K*‖x-y‖)
    (hlower : ∀x y,‖x-y‖ ≤ K*‖φ x-φ y‖)
    (a : closure D.region) {b:E} (ha:(a:E)∈D.region) (hbΩ:b∈D.region)
    (hlocal : ∀ᶠx in 𝓝 (a:E),φ x=x+(b-(a:E)))
    (μ ν : ℕ → ProbabilityMeasure (closure D.region))
    (hμ : Tendsto μ atTop (𝓝 (diracProba a))) (hν : Tendsto ν atTop (𝓝 (diracProba a))) :
    Tendsto (fun n => ∫z:closure D.region × closure D.region,
      interiorTransportGreenDifference D hg φ ((z.1:E),(z.2:E))
        ∂((μ n : Measure (closure D.region)).prod (ν n : Measure (closure D.region))))
      atTop (𝓝 (Perron.robinValue D hg a-Perron.robinValue D hg b)) := by
  obtain ⟨C,_hC,hbound⟩ := interiorTransportGreenDifference_bounded D hg hL hLΩ φ hinj hφΩ hid hK hupper hlower
  let F := fun z:closure D.region × closure D.region => ((z.1:E),(z.2:E))
  have hF : Continuous F := by dsimp [F];fun_prop
  have hm : Measurable (fun z => interiorTransportGreenDifference D hg φ (F z)) :=
    (interiorTransportGreenDifference_measurable D hg φ hφ hφΩ).comp hF.measurable
  have hi n : Integrable (fun z => interiorTransportGreenDifference D hg φ (F z))
      ((μ n : Measure (closure D.region)).prod (ν n : Measure (closure D.region))) :=
    (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall fun z=>hbound (F z))
  obtain ⟨hc,he⟩ := interiorTransportGreenDifference_continuousAt D hg φ hφ ha hbΩ hlocal
  have hcF := hc.comp (f:=F) (hF.continuousAt (x:=(a,a)))
  have ht := RobinMinimum.bounded_kernel_integral_tendsto μ ν hμ hν hi (fun z=>hbound (F z)) hcF
  simpa only [F,he] using ht

end PlanarArxiv.Concentration
