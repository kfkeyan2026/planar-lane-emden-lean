import ProjectionClassicalHalfBallBounds
import ProjectionInnerCutoffNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Actual Hessian W22 control and the original W1 size control every lower
norm required by the genuine same-jet Morrey theorem. -/
theorem compact_H4_classical_of_hessian_size_uniform
    {q : ℝ} (hq : 2<q) {K : Set E} (hK : IsCompact K)
    {c : E} (hc : 0≤c 1) {r : ℝ} (hr : 0<r) :
    ∃ C : ℝ,0<C ∧ ∀ {f : E → ℝ}
      (w : DeGiorgi.MemW1pWitness 2 f HP)
      (_h1 : ∀ i : Fin 2,MemW2 (fun x => w.weakGrad x i) HP)
      (_h2 : ∀ (i : Fin 2) (wi : DeGiorgi.MemW1pWitness 2
        (fun x => w.weakGrad x i) HP) (j : Fin 2),MemW2 (fun x => wi.weakGrad x j) HP)
      (A B : ℝ),w12Size w≤A →
      (∀ (i : Fin 2) (wi : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) HP)
        (j : Fin 2) (wij : DeGiorgi.MemW1pWitness 2 (fun x => wi.weakGrad x j) HP)
        (wijd : ∀ k : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => wij.weakGrad x k) HP),
        w22Size wij wijd ≤ B) →
      f =ᵐ[volume.restrict HP] K.indicator f →
      ∃ v : E → ℝ,Continuous v ∧
        (v =ᵐ[volume.restrict (Metric.ball c r ∩ HP)] f) ∧
        ClassicalHalfBallC2Bound q c r v (C*(A+B)) := by
  obtain ⟨C,hC,hCb⟩ := compactH4_uniform_classical_halfBall_bound hq hK hc hr
  refine ⟨4*C,by positivity,?_⟩
  intro f w h1 h2 A B hA hB hs
  let wd (i : Fin 2) := (h1 i).choose
  let wdd (i j : Fin 2) := (h2 i (wd i) j).choose
  let wddd (i j k : Fin 2) := ((h2 i (wd i) j).choose_spec k).someWitness
  have hh (i j : Fin 2) : w22Size (wdd i j) (wddd i j) ≤ B := hB i (wd i) j _ _
  have hAn : 0≤A := (w12Size_nonneg w).trans hA
  have hBn : 0≤B := (w22Size_nonneg (wdd 0 0) (wddd 0 0)).trans (hh 0 0)
  have hlo := hessianW22_control_lower_norms w wd wdd wddd hh
  have hv : w22Size w wd ≤ 4*(A+B) := by linarith [hlo.1]
  have hg (i : Fin 2) : w22Size (wd i) (wdd i) ≤ 4*(A+B) := by linarith [hlo.2 i]
  have hess (i j : Fin 2) : w22Size (wdd i j) (wddd i j) ≤ 4*(A+B) := by linarith [hh i j]
  simpa only [mul_assoc,mul_left_comm C 4] using
    hCb w wd wdd wddd (4*(A+B)) (by positivity) hv hg hess hs

end RadialPower.Residual.Spatial
