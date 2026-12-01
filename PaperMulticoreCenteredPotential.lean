import PaperMulticoreRegularOscillation
import PaperKSGreenBall

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.GreenOperator
local notation "Plane" => PlanarPDE.Plane

/-- The actual Green representation has a uniformly bounded regular
error after subtracting its center value. The logarithmic integral is
proved integrable here; the two diagonal points are discarded only a.e. -/
theorem centered_potential_regular_bound (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {L : Set Plane} (hL : IsCompact L) (hLD : L⊆D.region) :
    ∃C>0,∀f:Plane→ℝ,ContinuousOn f (closure D.region)→(∀z∈D.region,0≤f z)→
      ∀x∈L,∀ξ∈L,
      IntegrableOn (fun z=>(Real.log ‖ξ-z‖-Real.log ‖x-z‖)/(2*Real.pi)*f z) D.region ∧
      |(potential D hg f x-potential D hg f ξ)-
        (∫z in D.region,(Real.log ‖ξ-z‖-Real.log ‖x-z‖)/(2*Real.pi)*f z)|≤
        C*(∫z in D.region,f z) := by
  obtain ⟨C,hC,hbound⟩ := centered_green_kernel_regular_error D hg hL hLD
  refine ⟨C,hC,?_⟩
  intro f hf hf0 x hx ξ hξ
  let μ := volume.restrict D.region
  let B := fun z:Plane=>(Real.log ‖ξ-z‖-Real.log ‖x-z‖)/(2*Real.pi)
  let e := fun z:Plane=>(K D hg (x,z)-K D hg (ξ,z)-B z)*f z
  have hfi : Integrable f μ := (hf.integrableOn_compact D.compact).mono_set subset_closure
  have hf2 := ClassicalH01.continuous_closed_memLp D hf (2:ENNReal)
  have hrow (a:Plane) : Integrable (fun z=>K D hg (a,z)*f z) μ := by
    have hK2 : MemLp (fun z=>K D hg (a,z)) (2:ENNReal) μ := by
      simpa only [ENNReal.ofReal_ofNat] using (uniform_rows D hg 2 (by norm_num)).memLp a
    exact hK2.integrable_mul hf2
  have hBm : AEStronglyMeasurable (fun z=>B z*f z) μ :=
    (show Measurable B by dsimp [B]; fun_prop).aestronglyMeasurable.mul hfi.aestronglyMeasurable
  have hem : AEStronglyMeasurable e μ := by
    have hh := ((hrow x).aestronglyMeasurable.sub (hrow ξ).aestronglyMeasurable).sub hBm
    apply hh.congr
    exact Eventually.of_forall fun z=>by dsimp [e]; ring
  have heb : ∀ᵐz ∂μ,‖e z‖≤C*f z := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet,μ.ae_ne x,μ.ae_ne ξ] with z hz hzx hzξ
    have hxb : (x,z)∈offDiagonal D := ⟨hLD hx,hz,Ne.symm hzx⟩
    have hξb : (ξ,z)∈offDiagonal D := ⟨hLD hξ,hz,Ne.symm hzξ⟩
    dsimp [e]
    rw [abs_mul,abs_of_nonneg (hf0 z hz)]
    apply mul_le_mul_of_nonneg_right _ (hf0 z hz)
    simpa only [K,indicator_of_mem hxb,indicator_of_mem hξb,B] using hbound x hx ξ hξ z hz
  have hei : Integrable e μ := (hfi.const_mul C).mono' hem heb
  have hBi : Integrable (fun z=>B z*f z) μ := by
    apply (((hrow x).sub (hrow ξ)).sub hei).congr
    exact Eventually.of_forall fun z=>by dsimp [e]; ring
  have heint : (potential D hg f x-potential D hg f ξ)-
      (∫z in D.region,B z*f z)=∫z,e z ∂μ := by
    change (∫z,K D hg (x,z)*f z ∂μ)-(∫z,K D hg (ξ,z)*f z ∂μ)-
      (∫z,B z*f z ∂μ)=∫z,e z ∂μ
    rw [←integral_sub (hrow x) (hrow ξ)]
    rw [←integral_sub (f:=fun z=>K D hg (x,z)*f z-K D hg (ξ,z)*f z)
      (g:=fun z=>B z*f z) ((hrow x).sub (hrow ξ)) hBi]
    apply integral_congr_ae
    exact Eventually.of_forall fun z=>by dsimp [e]; ring
  refine ⟨hBi,?_⟩
  rw [heint,←Real.norm_eq_abs]
  calc
    ‖∫z,e z ∂μ‖≤∫z,‖e z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫z,C*f z ∂μ := integral_mono_ae hei.norm (hfi.const_mul C) heb
    _ = _ := integral_const_mul C f

end PlanarArxiv.Multicore
