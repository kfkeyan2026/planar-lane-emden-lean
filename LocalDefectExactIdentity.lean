import LocalDefectActualRescaling
import LocalDefectGreenIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LocalDefects
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem continuous_physicalCircle (ξ : E) (ρ : ℝ) :
    Continuous (physicalCircle ξ ρ) := by
  unfold physicalCircle physicalComplexChart
  simp only [Complex.polarCoord_symm_apply]
  fun_prop

theorem physical_boundary_trace_integrable {D : PlanarPDE.Domain}
    {u : E → ℝ} (hu : ContinuousOn u (closure D.region))
    {ξ : E} {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall ξ ρ ⊆ D.region) :
    IntervalIntegrable (fun θ => u (physicalCircle ξ ρ θ)) volume (-Real.pi) Real.pi := by
  have hc : Continuous (fun θ => u (physicalCircle ξ ρ θ)) :=
    hu.comp_continuous (continuous_physicalCircle ξ ρ) (fun θ =>
      subset_closure (hball (by
        rw [mem_closedBall,dist_eq_norm,physicalCircle_radius ξ hρ.le θ])))
  exact hc.intervalIntegrable _ _

theorem normalized_circle_average {u : E → ℝ} {ξ : E} {ρ δ c A : ℝ}
    (hδ : δ ≠ 0)
    (hu : IntervalIntegrable (fun θ => u (physicalCircle ξ ρ θ))
      volume (-Real.pi) Real.pi) :
    (∫ θ in -Real.pi..Real.pi,
      c*(u (ξ+δ • physicalCircle 0 (ρ/δ) θ)/A-1))/(2*Real.pi) =
      c/A*((∫ θ in -Real.pi..Real.pi,u (physicalCircle ξ ρ θ))/(2*Real.pi))-c := by
  have he (θ : ℝ) :
      c*(u (ξ+δ • physicalCircle 0 (ρ/δ) θ)/A-1) =
      c/A*u (physicalCircle ξ ρ θ)-c := by
    rw [physicalCircle_affine_scale ξ hδ θ]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub (hu.const_mul (c/A)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

/-- Literal Appendix B defect formulas for an arbitrary positive original
solution. Source and logarithmic-source integrability are derived, not assumed. -/
theorem exact_local_defects {D : PlanarPDE.Domain} {p q : ℝ}
    (s : PlanarPDE.Solution D p q) (hp : 0 < p) (hq : 0 < q)
    {ξ : E} {ρ δ A B : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hball : closedBall ξ ρ ⊆ D.region)
    (hbalU : δ^2*q*B^p/A=1) (hbalV : δ^2*p*A^q/B=1) :
    let U := fun y : E => q*(s.u (ξ+δ • y)/A-1)
    let V := fun y : E => p*(s.v (ξ+δ • y)/B-1)
    let f := fun y : E => (1+V y/p)^p
    let g := fun y : E => (1+U y/q)^q
    let a := (∫ y in ball (0 : E) (ρ/δ),f y)/(2*Real.pi)
    let b := (∫ y in ball (0 : E) (ρ/δ),g y)/(2*Real.pi)
    let L := Real.log (1/δ)
    let Eu := q/A*((∫ θ in -Real.pi..Real.pi,s.u (physicalCircle ξ ρ θ))/(2*Real.pi))-
      U 0+a*Real.log ρ-(∫ y in ball (0 : E) (ρ/δ),Real.log ‖y‖*f y)/(2*Real.pi)
    let Ev := p/B*((∫ θ in -Real.pi..Real.pi,s.v (physicalCircle ξ ρ θ))/(2*Real.pi))-
      V 0+b*Real.log ρ-(∫ y in ball (0 : E) (ρ/δ),Real.log ‖y‖*g y)/(2*Real.pi)
    IntegrableOn f (ball (0 : E) (ρ/δ)) ∧
    IntegrableOn (fun y => Real.log ‖y‖*f y) (ball (0 : E) (ρ/δ)) ∧
    IntegrableOn g (ball (0 : E) (ρ/δ)) ∧
    IntegrableOn (fun y => Real.log ‖y‖*g y) (ball (0 : E) (ρ/δ)) ∧
    IntervalIntegrable (fun θ => s.u (physicalCircle ξ ρ θ)) volume (-Real.pi) Real.pi ∧
    IntervalIntegrable (fun θ => s.v (physicalCircle ξ ρ θ)) volume (-Real.pi) Real.pi ∧
    q=a*L+Eu ∧ p=b*L+Ev := by
  dsimp only
  obtain ⟨hS,hi,hU,hV,he⟩ := actual_local_normalized_system s hp hq hρ hδ hA hB
    hball hbalU hbalV
  obtain ⟨hfi,hfl,hgu⟩ := normalized_local_green_balance hS hU hρ hδ hi
    (fun y hy => (he y hy).2.2.1)
  obtain ⟨hgi,hgl,hgv⟩ := normalized_local_green_balance hS hV hρ hδ hi
    (fun y hy => (he y hy).2.2.2)
  have hui := physical_boundary_trace_integrable s.continuous_u hρ hball
  have hvi := physical_boundary_trace_integrable s.continuous_v hρ hball
  have hmu := normalized_circle_average (c := q) (A := A) hδ.ne' hui
  have hmv := normalized_circle_average (c := p) (A := B) hδ.ne' hvi
  dsimp only at hgu hgv
  rw [hmu] at hgu
  rw [hmv] at hgv
  refine ⟨hfi,hfl,hgi,hgl,hui,hvi,?_,?_⟩
  · nlinarith only [hgu]
  · nlinarith only [hgv]

end RadialPower.LocalDefects
