import ReducedC1ForceConfiguration
import ProjectionPhysicalCell

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter MeasureTheory RadialShooting
open scoped Topology ContDiff Interval
namespace RadialPower.ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem compact_interval_integral_contDiffOn_of_joint
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {U : Set X} (hU : IsOpen U) {a b : ℝ} (hab : a≤b)
    (F : X×ℝ→ℝ) (hF : ContDiffOn ℝ 1 F (U×ˢ univ)) :
    ContDiffOn ℝ 1 (fun x=>∫t in a..b,F (x,t)) U := by
  let D : X→ℝ→X→L[ℝ]ℝ := fun x t=>
    (fderiv ℝ F (x,t)).comp (ContinuousLinearMap.inl ℝ X ℝ)
  have hinc : U×ˢ Icc a b ⊆ U×ˢ (univ:Set ℝ) :=
    fun _ h=>⟨h.1,mem_univ _⟩
  apply compact_interval_parameter_frechet_contDiffOn hU hab
    (fun x t=>F (x,t)) D (hF.continuousOn.mono hinc)
  · exact ((hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ)
      (by norm_num)).clm_comp continuousOn_const).mono hinc
  · intro x hx t _ht
    have hline : HasFDerivAt (fun y:X=>(y,t))
        (ContinuousLinearMap.inl ℝ X ℝ) x := by
      simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
        ((ContinuousLinearMap.inl ℝ X ℝ).hasFDerivAt (x:=x)).add_const ((0:X),t)
    exact ((hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds
      ⟨hx,mem_univ t⟩)).differentiableAt (by norm_num)).hasFDerivAt.comp x hline

/-- The actual radial gradient is a fixed compact source integral. Thus
true joint C1 of the source gives joint C1 of this gradient, even at zero. -/
theorem radial_gradient_family_joint_contDiffOn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {U : Set X} (hU : IsOpen U)
    (w dw f : X→ℝ→ℝ)
    (heq : ∀t∈U,RegularEquation (w t) (dw t) (f t))
    (hzero : ∀t∈U,dw t 0=0)
    (hf : ContDiffOn ℝ 1 (fun z:X×E=>f z.1 ‖z.2‖) (U×ˢ univ)) :
    ContDiffOn ℝ 1 (fun z:X×E=>fderiv ℝ (fun y:E=>w z.1 ‖y‖) z.2)
      (U×ˢ univ) := by
  let F : (X×E)×ℝ→ℝ := fun z=>z.2*f z.1.1 ‖z.2 • z.1.2‖
  have hF : ContDiffOn ℝ 1 F ((U×ˢ (univ:Set E))×ˢ univ) := by
    have hmap : ContDiff ℝ 1 (fun z:(X×E)×ℝ=>(z.1.1,z.2 • z.1.2)) :=
      contDiff_fst.fst.prodMk (contDiff_snd.smul contDiff_fst.snd)
    exact contDiffOn_snd.mul (hf.comp hmap.contDiffOn
      (fun _ hz=>⟨hz.1.1,mem_univ _⟩))
  have hI := compact_interval_integral_contDiffOn_of_joint (hU.prod isOpen_univ)
    (by norm_num : (0:ℝ)≤1) F hF
  have hG := hI.smul ((innerSL ℝ («E»:=E)).contDiff.comp_contDiffOn contDiffOn_snd)
  apply hG.congr
  rintro ⟨t,x⟩ ⟨ht,_⟩
  rw [((heq t ht).radial_hasFDerivAt_massAverage (hzero t ht) x).fderiv]
  congr 1
  rw [massAverage_radial_eq_integral]
  simp only [DifferentialGeometry.Integral.radialIntegral,F,pow_one,smul_eq_mul]

end RadialPower.ReducedC1


