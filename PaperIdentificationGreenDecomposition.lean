import PaperIdentificationRegularIntegral
import PaperMulticoreCenteredPotential

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.GreenOperator
local notation "Plane" => PlanarPDE.Plane

def centeredPhysicalLogKernel (ξ x z : Plane) : ℝ :=
  (Real.log ‖ξ-z‖-Real.log ‖x-z‖)/(2*Real.pi)

/-- Exact signed-source decomposition of the actual Perron Green
representation. The two diagonal points are removed only in the integral;
both regular terms and the logarithmic term are proved integrable. -/
theorem centered_green_source_decomposition (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {a : Plane} {r : ℝ} (hr : 0 < r)
    (hball : closedBall a (4*r) ⊆ D.region)
    {f : Plane→ℝ} (hf : ContinuousOn f (closure D.region))
    {x ξ : Plane} (hx : x∈closedBall a (3*r)) (hξ : ξ∈closedBall a (3*r)) :
    IntegrableOn (fun z=>centeredPhysicalLogKernel ξ x z*f z) D.region ∧
    potential D hg f x-potential D hg f ξ =
      (∫z in D.region,centeredPhysicalLogKernel ξ x z*f z)-
        (regularSourceIntegral D hg f x-regularSourceIntegral D hg f ξ) := by
  let μ := volume.restrict D.region
  have hsub : closedBall a (3*r) ⊆ D.region :=
    (closedBall_subset_closedBall (by linarith : 3*r ≤ 4*r)).trans hball
  have hfi : Integrable f μ := (hf.integrableOn_compact D.compact).mono_set subset_closure
  obtain ⟨_C,_hC,hreg⟩ := regular_source_integral_C1_bound D hg hr hball
  have hRx := ((hreg f hfi).1 x hx).1
  have hRξ := ((hreg f hfi).1 ξ hξ).1
  have hf2 := ClassicalH01.continuous_closed_memLp D hf (2:ENNReal)
  have hrow (b:Plane) : Integrable (fun z=>K D hg (b,z)*f z) μ := by
    have hk : MemLp (fun z=>K D hg (b,z)) (2:ENNReal) μ := by
      simpa only [ENNReal.ofReal_ofNat] using (uniform_rows D hg 2 (by norm_num)).memLp b
    exact hk.integrable_mul hf2
  let Q := fun z=>((K D hg (x,z)*f z-K D hg (ξ,z)*f z)+
    f z*Perron.regularValue D hg x z)-f z*Perron.regularValue D hg ξ z
  have hQ : Integrable Q μ := (((hrow x).sub (hrow ξ)).add hRx).sub hRξ
  have he : Q =ᵐ[μ] (fun z=>centeredPhysicalLogKernel ξ x z*f z) := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet,μ.ae_ne x,μ.ae_ne ξ] with z hz hzx hzξ
    have hxb : (x,z)∈offDiagonal D := ⟨hsub hx,hz,Ne.symm hzx⟩
    have hξb : (ξ,z)∈offDiagonal D := ⟨hsub hξ,hz,Ne.symm hzξ⟩
    dsimp [Q]
    rw [K,indicator_of_mem hxb,K,indicator_of_mem hξb,
      Perron.green_eq_fundamental_sub_regularValue,Perron.green_eq_fundamental_sub_regularValue]
    unfold centeredPhysicalLogKernel
    ring
  refine ⟨hQ.congr he,?_⟩
  have hi := integral_congr_ae he
  change (∫z,Q z ∂μ)=_ at hi
  dsimp [Q] at hi
  rw [integral_sub (f:=fun z=>K D hg (x,z)*f z-K D hg (ξ,z)*f z+
      f z*Perron.regularValue D hg x z) (g:=fun z=>f z*Perron.regularValue D hg ξ z)
      (((hrow x).sub (hrow ξ)).add hRx) hRξ,
    integral_add (f:=fun z=>K D hg (x,z)*f z-K D hg (ξ,z)*f z)
      (g:=fun z=>f z*Perron.regularValue D hg x z) ((hrow x).sub (hrow ξ)) hRx,
    integral_sub (hrow x) (hrow ξ)] at hi
  change (∫z,K D hg (x,z)*f z ∂μ)-(∫z,K D hg (ξ,z)*f z ∂μ)=
    (∫z,centeredPhysicalLogKernel ξ x z*f z ∂μ)-
      ((∫z,f z*Perron.regularValue D hg x z ∂μ)-(∫z,f z*Perron.regularValue D hg ξ z ∂μ))
  linarith

theorem centered_green_source_local_decomposition (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {a : Plane} {r : ℝ} (hr : 0 < r)
    (hball : closedBall a (4*r) ⊆ D.region)
    {f : Plane→ℝ} (hf : ContinuousOn f (closure D.region))
    {x ξ : Plane} (hx : x∈closedBall a (3*r)) (hξ : ξ∈closedBall a (3*r))
    {R : ℝ} (hcore : ball ξ R ⊆ D.region) :
    IntegrableOn (fun z=>centeredPhysicalLogKernel ξ x z*f z) (ball ξ R) ∧
    IntegrableOn (fun z=>centeredPhysicalLogKernel ξ x z*f z) (D.region\ball ξ R) ∧
    potential D hg f x-potential D hg f ξ =
      (∫z in ball ξ R,centeredPhysicalLogKernel ξ x z*f z)+
        (∫z in D.region\ball ξ R,centeredPhysicalLogKernel ξ x z*f z)-
          (regularSourceIntegral D hg f x-regularSourceIntegral D hg f ξ) := by
  obtain ⟨hi,he⟩ := centered_green_source_decomposition D hg hr hball hf hx hξ
  refine ⟨hi.mono_set hcore,hi.mono_set sdiff_subset,?_⟩
  have hs := integral_inter_add_sdiff (f:=fun z=>centeredPhysicalLogKernel ξ x z*f z)
    (s:=D.region) (t:=ball ξ R) measurableSet_ball hi
  rw [inter_eq_right.mpr hcore] at hs
  rw [he,hs]

end PlanarArxiv.Multicore
