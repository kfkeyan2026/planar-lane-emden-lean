import LeastEnergyActualLimits

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarPDE.LeastEnergy
open Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

theorem euler_scaling_factors {p q S : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hS : 0 < S) :
    let t := S^((p+1)/(p*q-1))
    let b := t^(1/p)
    0 < t ∧ 0 < b ∧ b^p=t ∧ b*S^((p+1)/p)=t^q ∧
      t^(q+1)=S^(1/(1-(1/(p+1)+1/(q+1)))) := by
  dsimp only
  have hp0 : 0 < p := by linarith
  have hpp : 0 < p+1 := by linarith
  have hqp : 0 < q+1 := by linarith
  have hpq : 0 < p*q-1 := by nlinarith
  have ht : 0 < S^((p+1)/(p*q-1)) := Real.rpow_pos_of_pos hS _
  refine ⟨ht,Real.rpow_pos_of_pos ht _,?_,?_,?_⟩
  · rw [← Real.rpow_mul ht.le,one_div_mul_cancel hp0.ne',Real.rpow_one]
  · rw [← Real.rpow_mul hS.le,← Real.rpow_add hS,← Real.rpow_mul hS.le]
    congr 1
    field_simp
    ring
  · rw [← Real.rpow_mul hS.le]
    congr 1
    have hid : 1-(1/(p+1)+1/(q+1)) = (p*q-1)/((p+1)*(q+1)) := by field_simp; ring
    rw [hid]
    field_simp

/-- A normalized classical Euler pair, to be supplied by the actual
variational argument. This record asserts no existence or minimizing claim. -/
structure EulerDirichletPair (D : Domain) (p q S : ℝ) where
  u0 : Plane → ℝ
  v0 : Plane → ℝ
  continuous_u0 : ContinuousOn u0 (closure D.region)
  continuous_v0 : ContinuousOn v0 (closure D.region)
  smooth_u0 : ∀x∈D.region, ContDiffAt ℝ 2 u0 x
  smooth_v0 : ∀x∈D.region, ContDiffAt ℝ 2 v0 x
  positive_u0 : ∀x∈D.region, 0 < u0 x
  positive_v0 : ∀x∈D.region, 0 < v0 x
  boundary_u0 : ∀x∈frontier D.region, u0 x=0
  boundary_v0 : ∀x∈frontier D.region, v0 x=0
  equation_u0 : ∀x∈D.region, -Laplacian.laplacian u0 x=(v0 x)^p
  equation_v0 : ∀x∈D.region, -Laplacian.laplacian v0 x=S^((p+1)/p)*(u0 x)^q
  normalized : (∫x in D.region, (u0 x)^(q+1))=1

def EulerDirichletPair.toSolution {D : Domain} {p q S : ℝ}
    (A : EulerDirichletPair D p q S) (hp : 2 ≤ p) (hq : 2 ≤ q) (hS : 0 < S) :
    Solution D p q := by
  let t := S^((p+1)/(p*q-1))
  let b := t^(1/p)
  have hscale := euler_scaling_factors hp hq hS
  have ht := hscale.1
  have hb := hscale.2.1
  have hbp := hscale.2.2.1
  have hbS := hscale.2.2.2.1
  change 0 < t at ht
  change 0 < b at hb
  refine {
    u := fun x => t*A.u0 x
    v := fun x => b*A.v0 x
    continuous_u := continuousOn_const.mul A.continuous_u0
    continuous_v := continuousOn_const.mul A.continuous_v0
    smooth_u := fun x hx => contDiffAt_const.mul (A.smooth_u0 x hx)
    smooth_v := fun x hx => contDiffAt_const.mul (A.smooth_v0 x hx)
    positive_u := fun x hx => mul_pos ht (A.positive_u0 x hx)
    positive_v := fun x hx => mul_pos hb (A.positive_v0 x hx)
    boundary_u := fun x hx => by rw [A.boundary_u0 x hx,mul_zero]
    boundary_v := fun x hx => by rw [A.boundary_v0 x hx,mul_zero]
    equation_u := ?_
    equation_v := ?_ }
  · intro x hx
    have hl : Laplacian.laplacian (fun y => t*A.u0 y) x = t*Laplacian.laplacian A.u0 x := by
      convert! laplacian_smul t (A.smooth_u0 x hx) using 1
    rw [hl,neg_mul_eq_mul_neg,A.equation_u0 x hx,Real.mul_rpow hb.le (A.positive_v0 x hx).le,hbp]
  · intro x hx
    have hl : Laplacian.laplacian (fun y => b*A.v0 y) x = b*Laplacian.laplacian A.v0 x := by
      convert! laplacian_smul b (A.smooth_v0 x hx) using 1
    rw [hl,neg_mul_eq_mul_neg,A.equation_v0 x hx,Real.mul_rpow ht.le (A.positive_u0 x hx).le]
    calc
      b*(S^((p+1)/p)*(A.u0 x)^q) = (b*S^((p+1)/p))*(A.u0 x)^q := by ring
      _ = t^q*(A.u0 x)^q := by rw [hbS]

theorem EulerDirichletPair.toSolution_energy {D : Domain} {p q S : ℝ}
    (A : EulerDirichletPair D p q S)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hS : 0 < S) :
    solutionEnergy (A.toSolution hp hq hS) = S^(1/(1-(1/(p+1)+1/(q+1)))) := by
  let t := S^((p+1)/(p*q-1))
  obtain ⟨ht,_hb,_hbp,_hbS,hen⟩ := euler_scaling_factors hp hq hS
  obtain ⟨_hv,_hu,_hg,hEV,hVU⟩ := EnergyGrowth.classical_solution_energy_identity D hg
    (by linarith : 1 < p) (by linarith : 1 < q) (A.toSolution hp hq hS)
  change (∫x in D.region, ⟪DeGiorgi.smoothGradField (A.toSolution hp hq hS).u x,
    DeGiorgi.smoothGradField (A.toSolution hp hq hS).v x⟫_ℝ) = _
  rw [hEV,hVU]
  have he : (fun x => ((A.toSolution hp hq hS).u x)^(q+1)) =ᵐ[volume.restrict D.region]
      (fun x => t^(q+1)*(A.u0 x)^(q+1)) := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    change (t*A.u0 x)^(q+1) = _
    exact Real.mul_rpow ht.le (A.positive_u0 x hx).le
  rw [integral_congr_ae he,integral_const_mul,A.normalized,mul_one]
  exact hen

end PlanarPDE.LeastEnergy
