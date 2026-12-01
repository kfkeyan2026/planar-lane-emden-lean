import LinearCoreLogKernel
import LinearCoreRadialRestriction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

def coreLogDensity (m:ℝ) (r:ℝ) :ℝ := (1+|Real.log r|)*(1+r)^(-m)

def coreLogMass (m:ℝ) :ℝ := ∫x:E,coreLogDensity m ‖x‖

theorem core_log_density_nonneg (m:ℝ) {r:ℝ} (hr:0≤r) : 0≤coreLogDensity m r := by
  dsimp [coreLogDensity]
  positivity

theorem core_log_plane_integrable {m:ℝ} (hm : 2 < m) :
    Integrable (fun x:E=>coreLogDensity m ‖x‖) := by
  apply (entire_plane_radial_integrable_iff _).mpr
  simpa only [coreLogDensity,mul_left_comm,mul_assoc] using core_log_decay_integrable hm

theorem core_log_mass_nonneg (m:ℝ) :0≤coreLogMass m :=
  integral_nonneg (fun x=>core_log_density_nonneg m (norm_nonneg x))

theorem core_log_physical_integrable {m δ:ℝ} (hm : 2 < m) (hδ:0<δ) (ξ:E) :
    Integrable (fun x:E=>(1/δ^2)*coreLogDensity m (‖x-ξ‖/δ)) :=
  scaled_radial_integrable (core_log_plane_integrable hm) hδ ξ

theorem core_log_physical_integral (m:ℝ) {δ:ℝ} (hδ:0<δ) (ξ:E) :
    (∫x:E,(1/δ^2)*coreLogDensity m (‖x-ξ‖/δ))=coreLogMass m :=
  scaled_radial_integral _ hδ ξ

theorem core_log_plane_tail {m:ℝ} (hm : 2 < m) :
    ∃C:ℝ,0<C ∧ ∀R:ℝ,1≤R→
      IntegrableOn (fun x:E=>coreLogDensity m ‖x‖) {x:E|R≤‖x‖} ∧
      (∫x:E in {x:E|R≤‖x‖},coreLogDensity m ‖x‖)≤C*R^(2-m)*(1+Real.log R) := by
  obtain ⟨C,hC,hT⟩:=core_log_decay_tail hm
  refine ⟨2*Real.pi*C,by positivity,?_⟩
  intro R hR
  have hR0:0<R := by linarith
  refine ⟨(core_log_plane_integrable hm).integrableOn,?_⟩
  rw [plane_radial_exterior_integral _ hR0]
  have hh:=mul_le_mul_of_nonneg_left (hT R hR).2 (by positivity : 0≤2*Real.pi)
  simpa only [coreLogDensity,mul_left_comm,mul_assoc] using hh

theorem scaled_exterior_integral (F:ℝ→ℝ) {δ:ℝ} (hδ:0<δ) (ξ:E) (R:ℝ) :
    (∫x:E in {x:E|R*δ≤‖x-ξ‖},(1/δ^2)*F (‖x-ξ‖/δ))=
      ∫y:E in {y:E|R≤‖y‖},F ‖y‖ := by
  classical
  have hS:MeasurableSet {x:E|R*δ≤‖x-ξ‖} :=
    measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
  have hT:MeasurableSet {y:E|R≤‖y‖} := measurableSet_le measurable_const continuous_norm.measurable
  rw [←integral_indicator hS]
  have he:(fun x:E=>({x:E|R*δ≤‖x-ξ‖}).indicator (fun x=>(1/δ^2)*F (‖x-ξ‖/δ)) x)=
      (fun x:E=>(1/δ^2)*(Ici R).indicator F (‖x-ξ‖/δ)) := by
    funext x
    have hh:R≤‖x-ξ‖/δ ↔R*δ≤‖x-ξ‖ := le_div_iff₀ hδ
    by_cases hx:R*δ≤‖x-ξ‖ <;> simp [hx,hh]
  rw [he,scaled_radial_integral _ hδ ξ]
  rw [←integral_indicator hT]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by by_cases hy:R≤‖y‖ <;> simp [hy])

theorem core_log_physical_tail {m:ℝ} (hm : 2 < m) :
    ∃C:ℝ,0<C ∧ ∀δ:ℝ,0<δ→∀ξ:E,∀R:ℝ,1≤R→
      IntegrableOn (fun x:E=>(1/δ^2)*coreLogDensity m (‖x-ξ‖/δ)) {x:E|R*δ≤‖x-ξ‖} ∧
      (∫x:E in {x:E|R*δ≤‖x-ξ‖},(1/δ^2)*coreLogDensity m (‖x-ξ‖/δ))≤
        C*R^(2-m)*(1+Real.log R) := by
  obtain ⟨C,hC,hT⟩:=core_log_plane_tail hm
  refine ⟨C,hC,?_⟩
  intro δ hδ ξ R hR
  refine ⟨(core_log_physical_integrable hm hδ ξ).integrableOn,?_⟩
  rw [scaled_exterior_integral _ hδ ξ R]
  exact (hT R hR).2

end RadialPower.ProjectedLinear
