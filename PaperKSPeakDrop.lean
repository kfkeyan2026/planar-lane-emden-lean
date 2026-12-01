import PaperKSHarnack
import PaperKSPeakCore
import LinearLocalRescaling
import LinearPhysicalDiskChart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Metric InnerProductSpace MeasureTheory
open scoped Topology ContDiff
namespace PlanarArxiv.KS
open PlanarPDE RadialPower.ProjectedLinear

/-- An actual peak has quadratic drop on every admissible interior ball. -/
theorem actual_peak_quadratic_drop (D : Domain) {p q : ℝ} (Z : Solution D p q)
    (hp : 0≤p) {ξ : Plane} (hpeak : Z.u ξ=peak D Z.u)
    {r : ℝ} (hr : 0<r) (hball : closedBall ξ (2*r)⊆D.region) :
    ∀ x∈closedBall ξ r, peak D Z.u-Z.u x≤3*(peak D Z.v)^p*r^2 := by
  let J := complexPlaneIsometry
  let T : ℂ→Plane := fun z=>ξ+(2*r) • J z
  have hT : ContDiff ℝ 2 T := contDiff_const.add
    (J.toContinuousLinearEquiv.contDiff.const_smul (2*r))
  have hmaps : MapsTo T (closedBall 0 1) D.region := by
    intro z hz
    apply hball
    have hzN : ‖z‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using hz
    change dist (ξ+(2*r) • J z) ξ≤2*r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0<2*r),J.norm_map]
    nlinarith
  let w : ℂ→ℝ := fun z=>peak D Z.u-Z.u (T z)
  have hwC : ContinuousOn w (closedBall 0 1) := continuousOn_const.sub
    (Z.continuous_u.comp hT.continuous.continuousOn (fun z hz=>subset_closure (hmaps hz)))
  have hwD (z:ℂ) (hz:z∈ball (0:ℂ) 1) : ContDiffAt ℝ 2 w z :=
    contDiffAt_const.sub ((Z.smooth_u _ (hmaps (ball_subset_closedBall hz))).comp z hT.contDiffAt)
  have hwN (z:ℂ) (hz:z∈closedBall (0:ℂ) 1) : 0≤w z :=
    sub_nonneg.mpr (le_peak D Z.continuous_u (subset_closure (hmaps hz)))
  have hw0 : w 0=0 := by simp [w,T,J,hpeak]
  have hLap (z:ℂ) (hz:z∈ball (0:ℂ) 1) :
      Laplacian.laplacian w z=(2*r)^2*(Z.v (T z))^p := by
    have huD := (Z.smooth_u _ (hmaps (ball_subset_closedBall hz))).comp z hT.contDiffAt
    change Laplacian.laplacian ((fun _:ℂ=>peak D Z.u)-(Z.u ∘ T)) z=_
    rw [contDiffAt_const.laplacian_sub huD,laplacian_const,Pi.zero_apply,zero_sub]
    have hi := J.laplacian_comp (fun y:Plane=>Z.u (ξ+(2*r) • y)) z
    change Laplacian.laplacian (Z.u ∘ T) z=_ at hi
    rw [hi,laplacian_translate_rescale Z.u ξ (by positivity : 2*r≠0),←mul_neg]
    exact congrArg (fun a:ℝ=>(2*r)^2*a) (Z.equation_u _ (hmaps (ball_subset_closedBall hz)))
  have hbound : ∀z∈ball (0:ℂ) 1,0≤Laplacian.laplacian w z ∧
      Laplacian.laplacian w z≤(2*r)^2*(peak D Z.v)^p := by
    intro z hz
    rw [hLap z hz]
    have hvpos := Z.positive_v _ (hmaps (ball_subset_closedBall hz))
    exact ⟨mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hvpos.le _),
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hvpos.le (le_peak D Z.continuous_v
          (subset_closure (hmaps (ball_subset_closedBall hz)))) hp) (sq_nonneg _)⟩
  have hh := unit_disk_defect_bound hwC hwD hwN hw0 hbound
  intro x hx
  let z : ℂ := J.symm ((2*r)⁻¹ • (x-ξ))
  have hTx : T z=x := by
    simp only [T,z,J.apply_symm_apply,smul_smul,mul_inv_cancel₀ (by positivity : 2*r≠0),one_smul]
    abel
  have hz : z∈closedBall (0:ℂ) (1/2) := by
    have hxN : ‖x-ξ‖≤r := by simpa only [mem_closedBall,dist_eq_norm] using hx
    simp only [z,mem_closedBall,dist_zero_right,J.symm.norm_map,norm_smul,
      Real.norm_eq_abs,abs_inv,abs_of_pos (by positivity : 0<2*r)]
    have he : (2*r)⁻¹*r=1/2 := by field_simp
    exact (mul_le_mul_of_nonneg_left hxN (by positivity)).trans_eq he
  have hv := hh z hz
  change peak D Z.u-Z.u (T z)≤_ at hv
  rw [hTx] at hv
  nlinarith

/-- A uniform interior radius is selected before all exponents and solutions. -/
theorem actual_peak_ball_radius (D : Domain)
    (hg : ∀x∈frontier D.region,NormalizedBoundary.C2GraphBoundaryAt D.region x) :
    ∃δ:ℝ,0<δ ∧∀p q:ℝ,2≤p→2≤q→∀Z:Solution D p q,∀ξ∈closure D.region,
      (Z.u ξ=peak D Z.u ∨ Z.v ξ=peak D Z.v)→closedBall ξ (2*δ)⊆D.region := by
  obtain ⟨K,hK,hKD,hpeaks⟩ := actual_peaks_in_fixed_compact D hg
  obtain ⟨δ,hδ,hδK⟩ := hK.exists_cthickening_subset_open D.isOpen hKD
  refine ⟨δ/2,by positivity,?_⟩
  intro p q hp hq Z ξ hξ hmax x hx
  apply hδK
  have hξK := hpeaks p q hp hq Z ξ hξ hmax
  have hxδ : x∈closedBall ξ δ := by
    rwa [show 2*(δ/2)=δ by ring] at hx
  exact closedBall_subset_cthickening hξK δ hxδ

end PlanarArxiv.KS
