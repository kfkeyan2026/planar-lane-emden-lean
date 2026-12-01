import NonlinearClassicalHessianLp
import ProjectionHalfPlaneH2Norm
import ReducedGradientNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Equality of the actual classical derivative norm and the genuine weak
gradient norm, established by weak-derivative uniqueness. -/
theorem classical_fderiv_norm_ae_weakGrad {Ω:Set E} (hΩ:IsOpen Ω)
    {f:E→ℝ} (hf:ContDiffOn ℝ 1 f Ω) (w:DeGiorgi.MemW1pWitness 2 f Ω) :
    (fun x=>‖fderiv ℝ f x‖) =ᵐ[volume.restrict Ω] (fun x=>‖w.weakGrad x‖) := by
  have hall:∀ᵐx ∂volume.restrict Ω,∀i:Fin 2,w.weakGrad x i=classicalPartial f i x :=
    ae_all_iff.mpr (weakGrad_ae_eq_classicalPartial hΩ hf w)
  filter_upwards [hall] with x hx
  have he:w.weakGrad x=DeGiorgi.smoothGradField f x := by
    ext i
    exact hx i
  rw [he,ReducedEquations.smoothGradField_norm_eq_fderiv]

/-- The Lq size concerns the genuine Frechet derivative, not an unrelated
choice of Sobolev representative. -/
theorem classical_fderiv_Lp_of_weakGrad {Ω:Set E} (hΩ:IsOpen Ω)
    {f:E→ℝ} (hf:ContDiffOn ℝ 1 f Ω) (w:DeGiorgi.MemW1pWitness 2 f Ω)
    {q:ℝ≥0∞} (hG:MemLp w.weakGrad q (volume.restrict Ω)) :
    MemLp (fderiv ℝ f) q (volume.restrict Ω) ∧
      lpNorm (fderiv ℝ f) q (volume.restrict Ω)=lpNorm w.weakGrad q (volume.restrict Ω) := by
  have hm:AEStronglyMeasurable (fderiv ℝ f) (volume.restrict Ω) := by
    apply ContinuousOn.aestronglyMeasurable _ hΩ.measurableSet
    intro x hx
    exact (((hf x hx).contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  have he:=classical_fderiv_norm_ae_weakGrad hΩ hf w
  refine ⟨hG.norm.mono' hm (he.mono fun _ hx=>hx.le),?_⟩
  rw [←toReal_eLpNorm hm,←toReal_eLpNorm hG.aestronglyMeasurable,eLpNorm_congr_norm_ae he]

/-- Actual compact half-plane H2 data control the actual gradient in L4,
with a constant fixed before every function and every witness. -/
theorem halfPlane_compact_classical_gradient_L4_uniform {K:Set E} (hK:IsCompact K) :
    ∃C:ℝ,0 ≤ C ∧ ∀{f:E→ℝ},ContDiffOn ℝ 1 f UpperHalfPlane →
      ∀w:DeGiorgi.MemW1pWitness 2 f UpperHalfPlane,
      ∀wd:∀i:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>w.weakGrad x i) UpperHalfPlane,
      f =ᵐ[volume.restrict UpperHalfPlane] K.indicator f →
      MemLp (fderiv ℝ f) 4 (volume.restrict UpperHalfPlane) ∧
        lpNorm (fderiv ℝ f) 4 (volume.restrict UpperHalfPlane) ≤ C*w22Size w wd := by
  obtain ⟨C,hC,hbound⟩:=halfPlane_ae_compactH2_norm_uniform
    (p:=4/3) (by norm_num) (by norm_num) hK
  refine ⟨C,hC,?_⟩
  intro f hf w wd hs
  have hΩ:IsOpen UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  let W:=halfPlane_ae_compactH2_higherExponentWitness
    (p:=4/3) (by norm_num) (by norm_num) hK hs w (fun i=>(wd i).memW1p)
  have hG:MemLp w.weakGrad 4 (volume.restrict UpperHalfPlane) := by
    have hh:=W.weakGrad_memLp
    change MemLp w.weakGrad (ENNReal.ofReal (2*(4/3)/(2-4/3))) (volume.restrict UpperHalfPlane) at hh
    norm_num at hh
    exact hh
  obtain ⟨hm,he⟩:=classical_fderiv_Lp_of_weakGrad hΩ hf w hG
  refine ⟨hm,?_⟩
  rw [he,←toReal_eLpNorm hG.aestronglyMeasurable]
  have hh:=hbound w wd hs
  norm_num at hh
  exact (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hh

end RadialPower.Residual.Spatial
