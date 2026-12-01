import PaperIdentificationRegularGradient
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

theorem regularValue_observation_derivative_continuousOn (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {x : Plane} (hx : x ∈ D.region) :
    ContinuousOn (fun z => fderiv ℝ (fun w => Perron.regularValue D hg w z) x) D.region := by
  let F : Plane×Plane → ℝ := fun w => Perron.regularValue D hg w.1 w.2
  have hF : ContinuousOn (fun z => fderiv ℝ F (x,z)) D.region := by
    intro z hz
    have hj : ContDiffAt ℝ 2 F (x,z) := (Perron.regularValue_joint_C2 D hg).contDiffAt
      ((D.isOpen.prod D.isOpen).mem_nhds ⟨hx,hz⟩)
    exact ((hj.continuousAt_fderiv (by norm_num)).comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hc : ContinuousOn (fun z => (fderiv ℝ F (x,z)).comp (ContinuousLinearMap.inl ℝ Plane Plane)) D.region :=
    hF.clm_comp continuousOn_const
  apply hc.congr
  intro z hz
  have hj : DifferentiableAt ℝ F (x,z) := ((Perron.regularValue_joint_C2 D hg).contDiffAt
    ((D.isOpen.prod D.isOpen).mem_nhds (show (x,z)∈D.region×ˢD.region from ⟨hx,hz⟩))).differentiableAt (by norm_num)
  have hin : HasFDerivAt (fun w:Plane => (w,z)) (ContinuousLinearMap.inl ℝ Plane Plane) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const z x)
  exact (hj.hasFDerivAt.comp x hin).fderiv

def regularSourceIntegral (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (f : Plane → ℝ) (x : Plane) : ℝ :=
  ∫z in D.region, f z*Perron.regularValue D hg x z

/-- The regular part of a genuine Green source has uniformly bounded
interior derivatives proportional to the actual source L1 mass. No
uniform continuity of the source or boundary separation is imposed. -/
theorem regular_source_integral_C1_bound (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {a : Plane} {r : ℝ} (hr : 0 < r)
    (hball : closedBall a (4*r) ⊆ D.region) :
    ∃ C > 0, ∀f:Plane→ℝ, IntegrableOn f D.region →
      (∀ x ∈ closedBall a (3*r),
        IntegrableOn (fun z => f z*Perron.regularValue D hg x z) D.region ∧
        |regularSourceIntegral D hg f x| ≤ C*(∫z in D.region,|f z|)) ∧
      (∀x∈ball a (2*r), DifferentiableAt ℝ (regularSourceIntegral D hg f) x ∧
        ‖fderiv ℝ (regularSourceIntegral D hg f) x‖ ≤ C*(∫z in D.region,|f z|)) ∧
      (∀x∈closedBall a (3*r),∀y∈closedBall a (3*r),
        |regularSourceIntegral D hg f x-regularSourceIntegral D hg f y| ≤
          C*(∫z in D.region,|f z|)*‖x-y‖) := by
  obtain ⟨C,hC,hbound⟩ := regularValue_observation_ball_C1_bound D hg hr hball
  have hsub : closedBall a (3*r) ⊆ D.region :=
    (closedBall_subset_closedBall (by linarith : 3*r ≤ 4*r)).trans hball
  refine ⟨C,hC,?_⟩
  intro f hf
  let μ := volume.restrict D.region
  have hfabs : Integrable (fun z=>|f z|) μ := hf.norm
  have hvc (x:Plane) (hx:x∈D.region) : ContinuousOn (fun z=>Perron.regularValue D hg x z) D.region := by
    intro z hz
    have hj : ContDiffAt ℝ 2 (fun w:Plane×Plane=>Perron.regularValue D hg w.1 w.2) (x,z) :=
      (Perron.regularValue_joint_C2 D hg).contDiffAt
        ((D.isOpen.prod D.isOpen).mem_nhds ⟨hx,hz⟩)
    exact (hj.continuousAt.comp (f:=fun w:Plane=>(x,w))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hm (x:Plane) (hx:x∈D.region) : AEStronglyMeasurable (fun z=>f z*Perron.regularValue D hg x z) μ :=
    hf.aestronglyMeasurable.mul ((hvc x hx).aestronglyMeasurable D.isOpen.measurableSet)
  have hB (x:Plane) (hx:x∈closedBall a (3*r)) :
      ∀ᵐz ∂μ, ‖f z*Perron.regularValue D hg x z‖ ≤ C*|f z| := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with z hz
    rw [Real.norm_eq_abs,abs_mul]
    have hv : |Perron.regularValue D hg x z| ≤ C := by
      have h := (hbound z hz).1 x hx
      linarith [norm_nonneg (fderiv ℝ (fun w=>Perron.regularValue D hg w z) x)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hv (abs_nonneg (f z))
  have hi (x:Plane) (hx:x∈closedBall a (3*r)) :
      Integrable (fun z=>f z*Perron.regularValue D hg x z) μ :=
    (hfabs.const_mul C).mono' (hm x (hsub hx)) (hB x hx)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    refine ⟨hi x hx,?_⟩
    change |∫z,f z*Perron.regularValue D hg x z ∂μ| ≤ _
    have hn := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hi x hx).norm (hfabs.const_mul C) (hB x hx))
    simpa only [Real.norm_eq_abs,integral_const_mul] using hn
  · intro x hx
    have hx3 : x∈ball a (3*r) := ball_subset_ball (by linarith : 2*r ≤ 3*r) hx
    let L := fun y z => f z • fderiv ℝ (fun w=>Perron.regularValue D hg w z) y
    have hLm : AEStronglyMeasurable (L x) μ :=
      hf.aestronglyMeasurable.smul
        ((regularValue_observation_derivative_continuousOn D hg (hsub (ball_subset_closedBall hx3))).aestronglyMeasurable D.isOpen.measurableSet)
    have hLb : ∀ᵐz ∂μ,∀y∈ball a (3*r),‖L y z‖ ≤ C*|f z| := by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with z hz y hy
      have hb := (hbound z hz).1 y (ball_subset_closedBall hy)
      have hd : ‖fderiv ℝ (fun w=>Perron.regularValue D hg w z) y‖ ≤ C := by
        linarith [abs_nonneg (Perron.regularValue D hg y z)]
      simpa only [L,norm_smul,Real.norm_eq_abs,mul_comm] using
        mul_le_mul_of_nonneg_left hd (abs_nonneg (f z))
    have hLi : Integrable (L x) μ := (hfabs.const_mul C).mono' hLm
      (hLb.mono fun _ hz=>hz x hx3)
    have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F:=fun y z=>f z*Perron.regularValue D hg y z) (F':=L)
      (isOpen_ball.mem_nhds hx3)
      (by filter_upwards [isOpen_ball.mem_nhds hx3] with y hy
          exact hm y (hsub (ball_subset_closedBall hy)))
      (hi x (ball_subset_closedBall hx3)) hLm hLb (hfabs.const_mul C) (by
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with z hz y hy
        exact ((Perron.regularValue_harmonic_field D hg (hsub (ball_subset_closedBall hy)) hz).1.differentiableAt
          (by norm_num)).hasFDerivAt.const_mul (f z))
    refine ⟨hd.differentiableAt,?_⟩
    rw [show fderiv ℝ (regularSourceIntegral D hg f) x=∫z,L x z ∂μ from hd.fderiv]
    have hn := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hLi.norm (hfabs.const_mul C) (hLb.mono fun _ hz=>hz x hx3))
    simpa only [integral_const_mul] using hn
  · intro x hx y hy
    change |(∫z,f z*Perron.regularValue D hg x z ∂μ)-(∫z,f z*Perron.regularValue D hg y z ∂μ)| ≤ _
    rw [←integral_sub (hi x hx) (hi y hy)]
    have hb : ∀ᵐz ∂μ,‖f z*Perron.regularValue D hg x z-f z*Perron.regularValue D hg y z‖ ≤
        (C*‖x-y‖)*|f z| := by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with z hz
      rw [Real.norm_eq_abs,←mul_sub,abs_mul]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left ((hbound z hz).2 x hx y hy) (abs_nonneg (f z))
    have hn := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae ((hi x hx).sub (hi y hy)).norm (hfabs.const_mul (C*‖x-y‖)) hb)
    rw [integral_const_mul] at hn
    simp only [Real.norm_eq_abs,Pi.sub_apply] at hn
    exact hn.trans_eq (by ring)

end PlanarArxiv.Multicore
