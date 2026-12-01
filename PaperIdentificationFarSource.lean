import PaperIdentificationFarPotential
import PaperIdentificationGreenDecomposition
import PaperIdentificationPotentialEnvelope

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

def farTranslatedSource (Ω:Set Plane) (ξ:Plane) (r:ℝ) (f:Plane→ℝ) : Plane→ℝ :=
  fun z=>(Ω\ball ξ (4*r)).indicator f (ξ+z)

theorem farTranslatedSource_zero (Ω:Set Plane) (ξ:Plane) (r:ℝ) (f:Plane→ℝ)
    {z:Plane} (hz:‖z‖ < 4*r) : farTranslatedSource Ω ξ r f z=0 := by
  have hx : ξ+z∈ball ξ (4*r) := by simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left] using hz
  exact indicator_of_notMem (fun h=>h.2 hx) _

/-- Exact translation from the physical far-source integral to the same
centered planar potential used by Lemma 5.14. -/
theorem farTranslatedSource_potential (Ω:Set Plane) (hΩ:MeasurableSet Ω)
    (ξ x:Plane) (r:ℝ) (f:Plane→ℝ) :
    bridgePotential (farTranslatedSource Ω ξ r f) x =
      ∫z in Ω\ball ξ (4*r),centeredPhysicalLogKernel ξ (ξ+x) z*f z := by
  let S := Ω\ball ξ (4*r)
  have hS : MeasurableSet S := hΩ.diff measurableSet_ball
  rw [←integral_indicator hS]
  have ht := integral_add_left_eq_self (μ:=volume)
    (fun z=>S.indicator (fun z=>centeredPhysicalLogKernel ξ (ξ+x) z*f z) z) ξ
  rw [←ht]
  unfold bridgePotential
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:Plane),volume.ae_ne x] with z hz0 hzx
  by_cases hz : ξ+z∈S
  · simp only [farTranslatedSource,S,indicator_of_mem hz]
    have h1 : ‖ξ-(ξ+z)‖=‖z‖ := by rw [norm_sub_rev,add_sub_cancel_left]
    have h2 : ‖ξ+x-(ξ+z)‖=‖x-z‖ := by rw [add_sub_add_left_eq_sub]
    rw [centeredPhysicalLogKernel,h1,h2,Real.log_div
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hzx))) (norm_ne_zero_iff.mpr hz0)]
    ring
  · simp only [farTranslatedSource,S,indicator_of_notMem hz,mul_zero]

theorem farTranslatedSource_integral_mass {Ω:Set Plane} (hΩ:MeasurableSet Ω)
    (ξ:Plane) (r:ℝ) {f:Plane→ℝ} (hf:IntegrableOn f Ω) :
    Integrable (farTranslatedSource Ω ξ r f) ∧
      (∫z,|farTranslatedSource Ω ξ r f z|) ≤ ∫z in Ω,|f z| := by
  let S := Ω\ball ξ (4*r)
  have hS : MeasurableSet S := hΩ.diff measurableSet_ball
  have hi : Integrable (S.indicator f) := (integrable_indicator_iff hS).mpr (hf.mono_set sdiff_subset)
  refine ⟨hi.comp_add_left ξ,?_⟩
  change (∫z,|S.indicator f (ξ+z)|) ≤ _
  rw [integral_add_left_eq_self (μ:=volume) (fun z=>|S.indicator f z|) ξ]
  have he : (fun z=>|S.indicator f z|)=S.indicator (fun z=>|f z|) := by
    funext z
    by_cases hz:z∈S
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz,abs_zero]
  rw [he,integral_indicator hS]
  exact setIntegral_mono_set hf.norm
    (Eventually.of_forall (fun z=>abs_nonneg (f z))) (Eventually.of_forall sdiff_subset)

/-- Every translated physical far source has the genuine measurability,
boundedness and logarithmic integrability needed for differentiating its
potential. These are consequences of the original continuous datum. -/
theorem farTranslatedSource_regular (D:Domain) (ξ:Plane) (r:ℝ)
    {f:Plane→ℝ} (hf:ContinuousOn f (closure D.region)) :
    AEStronglyMeasurable (farTranslatedSource D.region ξ r f) volume ∧
    Integrable (farTranslatedSource D.region ξ r f) ∧
    (∃M:ℝ,0 ≤ M ∧ ∀z,|farTranslatedSource D.region ξ r f z|≤M) ∧
    Integrable (fun z=>(1+|Real.log ‖z‖|)*|farTranslatedSource D.region ξ r f z|) := by
  classical
  let g := farTranslatedSource D.region ξ r f
  have hi := (farTranslatedSource_integral_mass D.isOpen.measurableSet ξ r
    ((hf.integrableOn_compact D.compact).mono_set subset_closure)).1
  obtain ⟨M,hM⟩ := D.compact.exists_bound_of_continuousOn hf
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have hb (z:Plane) : |g z| ≤ B := by
    dsimp [g,farTranslatedSource]
    by_cases hz:ξ+z∈D.region\ball ξ (4*r)
    · rw [indicator_of_mem hz]
      exact (show |f (ξ+z)| ≤ M by simpa only [Real.norm_eq_abs] using hM (ξ+z) (subset_closure hz.1)).trans (le_max_left _ _)
    · rw [indicator_of_notMem hz,abs_zero]
      exact hB
  obtain ⟨R,hR,hDR⟩ := D.compact.isBounded.exists_pos_norm_le
  let T := R+‖ξ‖+1
  have hT : 0 < T := by dsimp [T]; positivity
  have hdec (z:Plane) : |g z| ≤ (B*(1+T)^(3:ℝ))*(1+‖z‖)^(-(3:ℝ)) := by
    by_cases hz:ξ+z∈D.region\ball ξ (4*r)
    · have hzR := hDR (ξ+z) (subset_closure hz.1)
      have hn : ‖z‖ ≤ T := by
        have ht := norm_sub_le (ξ+z) ξ
        rw [add_sub_cancel_left] at ht
        dsimp [T]
        linarith
      have hp : (1+‖z‖)^(3:ℝ) ≤ (1+T)^(3:ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have hden : 0 < (1+‖z‖)^(3:ℝ) := Real.rpow_pos_of_pos (by positivity) _
      rw [Real.rpow_neg (by positivity : 0 ≤ (1:ℝ)+‖z‖)]
      have he : B ≤ (B*(1+T)^(3:ℝ))*((1+‖z‖)^(3:ℝ))⁻¹ := by
        rw [←div_eq_mul_inv,le_div_iff₀ hden]
        exact mul_le_mul_of_nonneg_left hp hB
      exact (hb z).trans he
    · simp only [g,farTranslatedSource,indicator_of_notMem hz,abs_zero]
      positivity
  obtain ⟨K,_hK,hest⟩ := power_envelope_potential_bound (by norm_num : (2:ℝ)<3)
  have hdata := hest (B*(1+T)^(3:ℝ)) g (by positivity) hi.aestronglyMeasurable (Eventually.of_forall hdec)
  exact ⟨hi.aestronglyMeasurable,hi,⟨B,hB,hb⟩,hdata.2.1⟩

end PlanarArxiv.Multicore
