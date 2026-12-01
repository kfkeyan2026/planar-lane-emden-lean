import SignedGreenClassicalWitness
import ProjectionSobolevSecondNorm
import ProjectionSobolevSecondOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A classical coordinate partial, with no chosen weak-derivative representative. -/
def classicalPartial (f : E → ℝ) (i : Fin 2) : E → ℝ :=
  fun x => fderiv ℝ f x (EuclideanSpace.single i 1)

theorem classicalPartial_norm_le (f : E → ℝ) (i : Fin 2) (x : E) :
    ‖classicalPartial f i x‖ ≤ ‖fderiv ℝ f x‖ := by
  simpa only [classicalPartial,PiLp.norm_single,norm_one,mul_one] using
    (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i 1)

theorem classicalPartial_contDiffOn {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Ω) (i : Fin 2) :
    ContDiffOn ℝ 1 (classicalPartial f i) Ω :=
  (hf.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const

theorem classicalPartial_fderiv_eq {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin 2) (v : E) :
    fderiv ℝ (classicalPartial f i) x v =
      iteratedFDeriv ℝ 2 f x ![v,EuclideanSpace.single i 1] := by
  unfold classicalPartial
  rw [fderiv_clm_apply
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (differentiableAt_const _)]
  simp [iteratedFDeriv_two_apply]

theorem classicalPartial_fderiv_norm_le {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin 2) :
    ‖fderiv ℝ (classicalPartial f i) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  apply (fderiv ℝ (classicalPartial f i) x).opNorm_le_bound (norm_nonneg _)
  intro v
  rw [classicalPartial_fderiv_eq hf]
  simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,PiLp.norm_single,norm_one,mul_one] using
    (iteratedFDeriv ℝ 2 f x).le_opNorm ![v,EuclideanSpace.single i 1]

theorem classicalPartial_memLp {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    (hd : MemLp (fderiv ℝ f) 2 (volume.restrict Ω)) (i : Fin 2) :
    MemLp (classicalPartial f i) 2 (volume.restrict Ω) := by
  have hc : ContinuousOn (classicalPartial f i) Ω := by
    intro x hx
    have hdc := ((hf x hx).contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv (by norm_num)
    exact (hdc.clm_apply continuousAt_const).continuousWithinAt
  exact hd.norm.mono' (hc.aestronglyMeasurable hΩ.measurableSet)
    (Filter.Eventually.of_forall fun x => classicalPartial_norm_le f i x)

/-- The witness gradient is the actual classical gradient on the open set;
the L2 assumptions concern the real function and its derivative, not arbitrary jets. -/
def classicalL2Witness {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) (h0 : MemLp f 2 (volume.restrict Ω))
    (h1 : MemLp (fderiv ℝ f) 2 (volume.restrict Ω)) :
    DeGiorgi.MemW1pWitness 2 f Ω where
  memLp := h0
  weakGrad := DeGiorgi.smoothGradField f
  weakGrad_component_memLp := classicalPartial_memLp hΩ hf h1
  isWeakGrad := SignedGreen.weakPartial_of_contDiffOn hΩ hf

theorem classicalPartial_fderiv_memLp {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Ω)
    (h2 : MemLp (fun x => iteratedFDeriv ℝ 2 f x) 2 (volume.restrict Ω)) (i : Fin 2) :
    MemLp (fderiv ℝ (classicalPartial f i)) 2 (volume.restrict Ω) := by
  have hc : ContinuousOn (fderiv ℝ (classicalPartial f i)) Ω := by
    intro x hx
    have hdc := ((classicalPartial_contDiffOn hΩ hf i x hx).contDiffAt
      (hΩ.mem_nhds hx)).continuousAt_fderiv (by norm_num)
    exact hdc.continuousWithinAt
  exact h2.norm.mono' (hc.aestronglyMeasurable hΩ.measurableSet)
    ((ae_restrict_mem hΩ.measurableSet).mono fun x hx =>
      classicalPartial_fderiv_norm_le ((hf x hx).contDiffAt (hΩ.mem_nhds hx)) i)

/-- A genuine second-order witness, whose second derivatives are the actual
Hessian entries. This uses classical integration by parts twice. -/
def classicalSecondL2Witness {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω)
    (h1 : MemLp (fderiv ℝ f) 2 (volume.restrict Ω))
    (h2 : MemLp (fun x => iteratedFDeriv ℝ 2 f x) 2 (volume.restrict Ω)) (i : Fin 2) :
    DeGiorgi.MemW1pWitness 2 (classicalPartial f i) Ω :=
  classicalL2Witness hΩ (classicalPartial_contDiffOn hΩ hf i)
    (classicalPartial_memLp hΩ (hf.of_le (by norm_num)) h1 i)
    (classicalPartial_fderiv_memLp hΩ hf h2 i)

theorem memW2_of_classical_L2 {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) (h0 : MemLp f 2 (volume.restrict Ω))
    (h1 : MemLp (fderiv ℝ f) 2 (volume.restrict Ω))
    (h2 : MemLp (fun x => iteratedFDeriv ℝ 2 f x) 2 (volume.restrict Ω)) :
    MemW2 f Ω := by
  refine ⟨classicalL2Witness hΩ (hf.of_le (by norm_num)) h0 h1,?_⟩
  intro i
  exact (classicalSecondL2Witness hΩ hf h1 h2 i).memW1p

end RadialPower.Residual.Spatial
