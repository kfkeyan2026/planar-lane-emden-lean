import NonlinearSpatialW22Algebra
import ProjectionCompactHigherNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A fixed compact C2 multiplier controls actual W22 witnesses on an
arbitrary open domain, including one whose boundary meets its support. -/
theorem actual_w22_compact_mul_uniform {η:E→ℝ} (hη:ContDiff ℝ 2 η)
    (hc:HasCompactSupport η) :
    ∃C:ℝ,0<C ∧ ∀{Ω:Set E},IsOpen Ω→∀{f:E→ℝ}{D:ℝ},HasActualW22Bound f Ω D→
      HasActualW22Bound (fun x=>η x*f x) Ω (C*D) := by
  obtain ⟨C,hC,hbound⟩:=compactC2MultiplyWitness_uniform_w22Size_le hη hc
  refine ⟨C,hC,?_⟩
  intro Ω hΩ f D hf
  obtain ⟨w,wd,hw⟩:=hf
  let z:=compactC1MultiplyWitness hΩ w (hη.of_le (by norm_num)) hc
  let zd(i:Fin 2):=(compactC2MultiplyWitness_gradient_memW12 hΩ w
    (fun j=>(wd j).memW1p) hη hc i).someWitness
  exact ⟨z,zd,(hbound Ω hΩ f w wd zd).trans (mul_le_mul_of_nonneg_left hw hC.le)⟩

/-- Only equality on the actual cutoff support is needed to replace a
localized source by a genuine global Sobolev representative. -/
theorem actual_w22_cutoff_replacement_uniform {η:E→ℝ} (hη:ContDiff ℝ 2 η)
    (hc:HasCompactSupport η) :
    ∃C:ℝ,0<C ∧ ∀{Ω:Set E},IsOpen Ω→∀{f g:E→ℝ}{D:ℝ},HasActualW22Bound g Ω D→
      (∀x∈tsupport η∩Ω,f x=g x)→
      HasActualW22Bound (fun x=>η x*f x) Ω (C*D) := by
  obtain ⟨C,hC,hbound⟩:=actual_w22_compact_mul_uniform hη hc
  refine ⟨C,hC,?_⟩
  intro Ω hΩ f g D hg he
  apply (hbound hΩ hg).congr hΩ
  intro x hx
  change η x*g x=η x*f x
  by_cases hs:x∈tsupport η
  · rw [he x ⟨hs,hx⟩]
  · simp only [image_eq_zero_of_notMem_tsupport hs,zero_mul]

end RadialPower.Residual.Spatial
