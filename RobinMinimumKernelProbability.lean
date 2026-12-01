import RobinMinimumGreenDifference
import RobinMinimumBoundedKernel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarPDE.RobinMinimum
open RadialPower.MatchingGreen RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def interiorGreenDifference {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x) (φ : E → E) : E × E → ℝ :=
  (Ω ×ˢ Ω).indicator (fun z => canonicalGreen hΩ hb hg (φ z.1,φ z.2)-canonicalGreen hΩ hb hg z)

theorem interiorGreenDifference_measurable {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (φ : E → E) (hφ : Continuous φ) (hφΩ : MapsTo φ Ω Ω) :
    Measurable (interiorGreenDifference hΩ hb hg φ) := by
  classical
  let F := fun z:E × E => (φ z.1,φ z.2)
  have hF : Continuous F := by dsimp [F];fun_prop
  have hm : MapsTo F (Ω ×ˢ Ω) (Ω ×ˢ Ω) := fun z hz => ⟨hφΩ hz.1,hφΩ hz.2⟩
  have hH := (regularPartJoint_contDiffOn_one hΩ hb hg).continuousOn
  have hR : ContinuousOn (fun z => regularPartJoint hΩ hb hg (F z)-regularPartJoint hΩ hb hg z)
      (Ω ×ˢ Ω) := (hH.comp hF.continuousOn hm).sub hH
  have hRmeas : Measurable ((Ω ×ˢ Ω).indicator
      (fun z => regularPartJoint hΩ hb hg (F z)-regularPartJoint hΩ hb hg z)) := by
    have heq : (Ω ×ˢ Ω).indicator (fun z => regularPartJoint hΩ hb hg (F z)-regularPartJoint hΩ hb hg z) =
        (Ω ×ˢ Ω).piecewise (fun z => regularPartJoint hΩ hb hg (F z)-regularPartJoint hΩ hb hg z) (fun _=>0) := by
      ext z
      by_cases hz:z∈Ω ×ˢ Ω <;> simp [hz]
    rw [heq]
    exact hR.measurable_piecewise (g:=fun _=>0) continuousOn_const (hΩ.prod hΩ).measurableSet
  have hLmeas : Measurable (fun z:E × E =>
      -Real.log ‖φ z.1-φ z.2‖/(2*Real.pi)+Real.log ‖z.1-z.2‖/(2*Real.pi)) := by
    fun_prop
  have he : interiorGreenDifference hΩ hb hg φ =
      (fun z => (Ω ×ˢ Ω).indicator
        (fun w:E × E => -Real.log ‖φ w.1-φ w.2‖/(2*Real.pi)+Real.log ‖w.1-w.2‖/(2*Real.pi)) z-
        (Ω ×ˢ Ω).indicator (fun w => regularPartJoint hΩ hb hg (F w)-regularPartJoint hΩ hb hg w) z) := by
    funext z
    by_cases hz:z∈Ω ×ˢ Ω
    · simp only [interiorGreenDifference,indicator_of_mem hz,canonicalGreen,F];ring
    · simp only [interiorGreenDifference,indicator_of_notMem hz,sub_self]
  rw [he]
  exact (hLmeas.indicator (hΩ.prod hΩ).measurableSet).sub hRmeas

theorem interiorGreenDifference_bounded {Ω L : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (hL : IsCompact L) (hLΩ : L ⊆ Ω)
    (φ : E → E) (hinj : Function.Injective φ) (hφΩ : MapsTo φ Ω Ω)
    (hid : ∀x,x∉L → φ x=x) {K : ℝ} (hK : 1 ≤ K)
    (hupper : ∀x y,‖φ x-φ y‖ ≤ K*‖x-y‖)
    (hlower : ∀x y,‖x-y‖ ≤ K*‖φ x-φ y‖) :
    ∃C:ℝ,0 < C ∧ ∀z,‖interiorGreenDifference hΩ hb hg φ z‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := actual_green_difference_bounded hΩ hb hg hL hLΩ φ hinj hφΩ hid hK hupper hlower
  refine ⟨C,hC,fun z => ?_⟩
  by_cases hz:z∈Ω ×ˢ Ω
  · simpa only [interiorGreenDifference,indicator_of_mem hz,Real.norm_eq_abs] using hbound z.1 hz.1 z.2 hz.2
  · simp only [interiorGreenDifference,indicator_of_notMem hz,norm_zero]
    exact hC.le

theorem interiorGreenDifference_continuousAt {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (φ : E → E) (hφ : Continuous φ) {a b:E} (ha:a∈Ω) (hbΩ:b∈Ω)
    (hlocal : ∀ᶠx in 𝓝 a,φ x=x+(b-a)) :
    ContinuousAt (interiorGreenDifference hΩ hb hg φ) (a,a) ∧
    interiorGreenDifference hΩ hb hg φ (a,a)=canonicalRobin hΩ hb hg a-canonicalRobin hΩ hb hg b := by
  obtain ⟨hc,he⟩ := actual_green_difference_continuousAt_diagonal hΩ hb hg φ hφ ha hbΩ hlocal
  have heq : (fun z:E × E => canonicalGreen hΩ hb hg (φ z.1,φ z.2)-canonicalGreen hΩ hb hg z)
      =ᶠ[𝓝 (a,a)] interiorGreenDifference hΩ hb hg φ := by
    filter_upwards [(hΩ.prod hΩ).mem_nhds ⟨ha,ha⟩] with z hz
    dsimp only [interiorGreenDifference]
    rw [indicator_of_mem hz]
  refine ⟨hc.congr heq,?_⟩
  simpa only [interiorGreenDifference,indicator_of_mem (show (a,a)∈Ω ×ˢ Ω from ⟨ha,ha⟩)] using he

theorem actual_green_difference_probability_limit {Ω L : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (hL : IsCompact L) (hLΩ : L ⊆ Ω)
    (φ : E → E) (hφ : Continuous φ) (hinj : Function.Injective φ) (hφΩ : MapsTo φ Ω Ω)
    (hid : ∀x,x∉L → φ x=x) {K : ℝ} (hK : 1 ≤ K)
    (hupper : ∀x y,‖φ x-φ y‖ ≤ K*‖x-y‖)
    (hlower : ∀x y,‖x-y‖ ≤ K*‖φ x-φ y‖)
    (a : closure Ω) {b:E} (ha:(a:E)∈Ω) (hbΩ:b∈Ω)
    (hlocal : ∀ᶠx in 𝓝 (a:E),φ x=x+(b-(a:E)))
    (μ ν : ℕ → ProbabilityMeasure (closure Ω))
    (hμ : Tendsto μ atTop (𝓝 (diracProba a))) (hν : Tendsto ν atTop (𝓝 (diracProba a))) :
    Tendsto (fun n => ∫z:closure Ω × closure Ω,
      interiorGreenDifference hΩ hb hg φ ((z.1:E),(z.2:E))
        ∂((μ n : Measure (closure Ω)).prod (ν n : Measure (closure Ω))))
      atTop (𝓝 (canonicalRobin hΩ hb hg a-canonicalRobin hΩ hb hg b)) := by
  obtain ⟨C,_hC,hbound⟩ := interiorGreenDifference_bounded hΩ hb hg hL hLΩ φ hinj hφΩ hid hK hupper hlower
  let F := fun z:closure Ω × closure Ω => ((z.1:E),(z.2:E))
  have hF : Continuous F := by dsimp [F];fun_prop
  have hm : Measurable (fun z => interiorGreenDifference hΩ hb hg φ (F z)) :=
    (interiorGreenDifference_measurable hΩ hb hg φ hφ hφΩ).comp hF.measurable
  have hi n : Integrable (fun z => interiorGreenDifference hΩ hb hg φ (F z))
      ((μ n : Measure (closure Ω)).prod (ν n : Measure (closure Ω))) :=
    (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall fun z=>hbound (F z))
  obtain ⟨hc,he⟩ := interiorGreenDifference_continuousAt hΩ hb hg φ hφ ha hbΩ hlocal
  have hcF := hc.comp (f:=F) (hF.continuousAt (x:=(a,a)))
  have ht := bounded_kernel_integral_tendsto μ ν hμ hν hi (fun z=>hbound (F z)) hcF
  simpa only [F,he] using ht

end PlanarPDE.RobinMinimum
