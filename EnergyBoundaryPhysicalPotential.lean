import EnergyBoundaryComplexPotential
import EnergyBoundaryPhysicalCircleLog
import PdeEnergyActualPotential

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PlanarPDE.EnergyBoundary
open RadialPower.ProjectedLinear RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem physical_potential_circle_average_bound {Ω : Set E}
    (hΩ : IsOpen Ω) {f u : E→ℝ} (hf : ContinuousOn f Ω)
    (hi : IntegrableOn f Ω) (hn : ∀y∈Ω,0 ≤ f y)
    (hu : ContinuousOn u (closure Ω)) {R ρ : ℝ} (hR : 1 ≤ R) (hρ : 0 < ρ)
    (ξ : E) (hcircle : closedBall ξ ρ ⊆ closure Ω)
    (hdiam : ∀x∈closure Ω,∀y∈Ω,‖x-y‖ ≤ R)
    (hpot : ∀x∈closure Ω,u x ≤
      ∫y in Ω,(Real.log (R/‖x-y‖)/(2*Real.pi))*f y) :
    ((∫θ in -Real.pi..Real.pi,u (physicalCircle ξ ρ θ))/(2*Real.pi)) ≤
      ((Real.log R-Real.log ρ)/(2*Real.pi))*(∫y in Ω,f y) := by
  classical
  let H : ℂ ≃ₜ E := complexPlaneIsometry.toHomeomorph.trans (Homeomorph.addLeft ξ)
  have hm : MeasurePreserving H volume volume :=
    (measurePreserving_add_left volume ξ).comp complexPlaneIsometry.measurePreserving
  let Ωc : Set ℂ := H ⁻¹' Ω
  have hΩc : MeasurableSet Ωc := hΩ.measurableSet.preimage H.continuous.measurable
  let fc : ℂ→ℝ := fun z=>(Ω.indicator f) (H z)
  have hfm : Measurable (Ω.indicator f) := by
    change Measurable (Ω.piecewise f (fun _=>0))
    exact hf.measurable_piecewise continuousOn_const hΩ.measurableSet
  have hfc : Measurable fc := hfm.comp H.continuous.measurable
  have hfe z (hz:z∈Ωc) : fc z=f (H z) :=
    indicator_of_mem (show H z∈Ω from hz) f
  have hfi : IntegrableOn fc Ωc := by
    have hh := (hm.restrict_preimage_emb H.measurableEmbedding Ω).integrable_comp_emb
      (g:=f) H.measurableEmbedding
    exact (hh.mpr hi).congr (by
      filter_upwards [ae_restrict_mem hΩc] with z hz
      exact (hfe z hz).symm)
  have hmass : (∫z in Ωc,fc z)=(∫y in Ω,f y) := by
    calc
      (∫z in Ωc,fc z)=(∫z in Ωc,f (H z)) := setIntegral_congr_fun hΩc hfe
      _ = _ := hm.setIntegral_preimage_emb H.measurableEmbedding f Ω
  have hnorm z w : ‖H z-H w‖=‖z-w‖ := by
    change ‖(ξ+complexPlaneIsometry z)-(ξ+complexPlaneIsometry w)‖=‖z-w‖
    rw [add_sub_add_left_eq_sub,←map_sub,complexPlaneIsometry.norm_map]
  have hcp θ : H (circleMap 0 ρ θ)=physicalCircle ξ ρ θ := by
    change physicalComplexChart ξ (circleMap 0 ρ θ)=physicalCircle ξ ρ θ
    congr 1
    simp [Complex.polarCoord_symm_apply,circleMap,Complex.exp_mul_I]
  have hcc θ : H (circleMap 0 ρ θ)∈closure Ω := by
    rw [hcp]
    apply hcircle
    rw [mem_closedBall,dist_eq_norm,physicalCircle_radius _ hρ.le θ]
  have hw : CircleIntegrable (fun z=>u (H z)) 0 ρ :=
    (hu.comp_continuous (H.continuous.comp (continuous_circleMap 0 ρ)) hcc).intervalIntegrable _ _
  have hp θ : u (H (circleMap 0 ρ θ)) ≤
      (∫z in Ωc,fc z*(Real.log R-Real.log ‖circleMap 0 ρ θ-z‖))/(2*Real.pi) := by
    apply (hpot _ (hcc θ)).trans_eq
    rw [←hm.setIntegral_preimage_emb H.measurableEmbedding
      (fun y=>(Real.log (R/‖H (circleMap 0 ρ θ)-y‖)/(2*Real.pi))*f y) Ω,
      ←integral_div]
    apply integral_congr_ae
    have hne : ∀ᵐ z:ℂ ∂volume,z≠circleMap 0 ρ θ := by simp [ae_iff]
    filter_upwards [ae_restrict_mem hΩc,ae_restrict_of_ae hne] with z hz hzn
    rw [hfe z hz,hnorm,Real.log_div (by linarith : R≠0)
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzn.symm))]
    ring
  have hb := actual_complex_potential_circle_average_bound hΩc fc (fun z=>u (H z))
    hfc hfi (fun z hz=>by rw [hfe z hz];exact hn (H z) hz) 0 hρ hR
    (fun θ z hz=>by rw [←hnorm];exact hdiam _ (hcc θ) _ hz) hw hp
  rw [hmass] at hb
  have hmean : Real.circleAverage (fun z=>u (H z)) 0 ρ=
      (∫θ in -Real.pi..Real.pi,u (physicalCircle ξ ρ θ))/(2*Real.pi) := by
    rw [Real.circleAverage_eq_integral_add (-Real.pi)]
    rw [intervalIntegral.integral_comp_add_right
      (fun θ=>u (H (circleMap 0 ρ θ))) (-Real.pi)]
    have hpi : 2*Real.pi+-Real.pi=Real.pi := by ring
    simp only [zero_add,hpi,hcp,smul_eq_mul,div_eq_mul_inv]
    ring
  simpa only [hmean] using hb

/-- The radius and circle constant are chosen from the domain before all
exponents, centers and solutions. The true PDE potential supplies the estimate. -/
theorem actual_solution_circle_average_bound (D : PlanarPDE.Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x) :
    ∃R:ℝ,1 ≤ R ∧ ∀ρ:ℝ,0 < ρ → ∀ξ:E,
      closedBall ξ ρ ⊆ D.region → ∀{p q:ℝ},1 < p → 1 < q →
      ∀Z:PlanarPDE.Solution D p q,
      ((∫θ in -Real.pi..Real.pi,Z.u (physicalCircle ξ ρ θ))/(2*Real.pi)) ≤
        ((Real.log R-Real.log ρ)/(2*Real.pi))*(∫y in D.region,(Z.v y)^p) ∧
      ((∫θ in -Real.pi..Real.pi,Z.v (physicalCircle ξ ρ θ))/(2*Real.pi)) ≤
        ((Real.log R-Real.log ρ)/(2*Real.pi))*(∫y in D.region,(Z.u y)^q) := by
  let R := Metric.diam (closure D.region)+1
  have hR : 1 ≤ R := by dsimp [R];linarith [Metric.diam_nonneg (s:=closure D.region)]
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hd : ∀x∈closure D.region,∀y∈D.region,‖x-y‖ ≤ R := by
    intro x hx y hy
    have hh := Metric.dist_le_diam_of_mem D.compact.isBounded hx (subset_closure hy)
    rw [dist_eq_norm] at hh
    exact hh.trans (by dsimp [R];linarith)
  refine ⟨R,hR,?_⟩
  intro ρ hρ ξ hball p q hp hq Z
  have hb := D.compact.isBounded.subset subset_closure
  have hu : ContDiffOn ℝ 2 Z.u D.region := fun x hx=>(Z.smooth_u x hx).contDiffWithinAt
  have hv : ContDiffOn ℝ 2 Z.v D.region := fun x hx=>(Z.smooth_v x hx).contDiffWithinAt
  have hw := RadialPower.TubeUniqueness.classical_positive_pair_isH01Poisson
    D.isOpen hb hg hp hq hu hv Z.continuous_u Z.continuous_v Z.boundary_u Z.boundary_v
    (fun x hx=>⟨Z.positive_u x hx,Z.positive_v x hx⟩)
    (fun x hx=>⟨Z.equation_u x hx,Z.equation_v x hx⟩)
  have hvc : ContinuousOn (fun y=>(Z.v y)^p) (closure D.region) :=
    Z.continuous_v.rpow_const (fun _ _=>Or.inr (by linarith))
  have huc : ContinuousOn (fun y=>(Z.u y)^q) (closure D.region) :=
    Z.continuous_u.rpow_const (fun _ _=>Or.inr (by linarith))
  have hvn : ∀y∈D.region,0 ≤ (Z.v y)^p :=
    fun y hy=>Real.rpow_nonneg (Z.positive_v y hy).le _
  have hun : ∀y∈D.region,0 ≤ (Z.u y)^q :=
    fun y hy=>Real.rpow_nonneg (Z.positive_u y hy).le _
  have hpu := EnergyGrowth.weak_dirichlet_le_logarithmic_potential D.isOpen hb hRp hd
    hvc hvn hw.1 (hu.of_le (by norm_num)) Z.continuous_u Z.boundary_u
  have hpv := EnergyGrowth.weak_dirichlet_le_logarithmic_potential D.isOpen hb hRp hd
    huc hun hw.2.1 (hv.of_le (by norm_num)) Z.continuous_v Z.boundary_v
  exact ⟨physical_potential_circle_average_bound D.isOpen (hvc.mono subset_closure)
      ((hvc.integrableOn_compact D.compact).mono_set subset_closure) hvn Z.continuous_u
      hR hρ ξ (hball.trans subset_closure) hd (fun x hx=>(hpu x hx).2),
    physical_potential_circle_average_bound D.isOpen (huc.mono subset_closure)
      ((huc.integrableOn_compact D.compact).mono_set subset_closure) hun Z.continuous_v
      hR hρ ξ (hball.trans subset_closure) hd (fun x hx=>(hpv x hx).2)⟩

end PlanarPDE.EnergyBoundary
