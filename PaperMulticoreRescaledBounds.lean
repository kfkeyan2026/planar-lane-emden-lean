import PaperMulticoreHarnack

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric InnerProductSpace MeasureTheory
open scoped Topology ContDiff
namespace PlanarArxiv.Multicore
open PlanarPDE RadialPower.ProjectedLinear

/-- Scale-correct inhomogeneous Harnack for a nonnegative actual Poisson
function on a planar ball. The center value may be nonzero. -/
theorem nonnegative_poisson_ball_bound {w : Plane→ℝ} {R F : ℝ}
    (hR : 0<R) (hw : ContDiffOn ℝ 2 w (ball 0 (4*R)))
    (hn : ∀x∈closedBall (0:Plane) (2*R),0≤w x)
    (hΔ : ∀x∈ball (0:Plane) (2*R),0≤Laplacian.laplacian w x ∧
      Laplacian.laplacian w x≤F) :
    ∀x∈closedBall (0:Plane) R,w x≤3*w 0+3*F*R^2 := by
  let J := complexPlaneIsometry
  let T : ℂ→Plane := fun z=>(0:Plane)+(2*R) • J z
  have hT : ContDiff ℝ 2 T := contDiff_const.add
    (J.toContinuousLinearEquiv.contDiff.const_smul (2*R))
  have hmaps : MapsTo T (closedBall 0 1) (closedBall 0 (2*R)) := by
    intro z hz
    have hzN : ‖z‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using hz
    simp only [T,zero_add,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0<2*R),J.norm_map]
    nlinarith
  have hmapsOpen : MapsTo T (ball 0 1) (ball 0 (2*R)) := by
    intro z hz
    have hzN : ‖z‖<1 := by simpa only [mem_ball,dist_zero_right] using hz
    simp only [T,zero_add,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0<2*R),J.norm_map]
    nlinarith
  have hsub : closedBall (0:Plane) (2*R)⊆ball 0 (4*R) := closedBall_subset_ball (by linarith)
  have hwC : ContinuousOn (w ∘ T) (closedBall 0 1) :=
    hw.continuousOn.comp hT.continuous.continuousOn (fun z hz=>hsub (hmaps hz))
  have hwD (z:ℂ) (hz:z∈ball (0:ℂ) 1) : ContDiffAt ℝ 2 (w ∘ T) z :=
    ((hw _ (hsub (hmaps (ball_subset_closedBall hz)))).contDiffAt
      (isOpen_ball.mem_nhds (hsub (hmaps (ball_subset_closedBall hz))))).comp z hT.contDiffAt
  have hwN (z:ℂ) (hz:z∈closedBall (0:ℂ) 1) : 0≤(w ∘ T) z := hn _ (hmaps hz)
  have hLap (z:ℂ) : Laplacian.laplacian (w ∘ T) z=(2*R)^2*Laplacian.laplacian w (T z) := by
    have hi := J.laplacian_comp (fun y:Plane=>w ((0:Plane)+(2*R) • y)) z
    change Laplacian.laplacian (w ∘ T) z=_ at hi
    rw [hi,laplacian_translate_rescale w 0 (by positivity : 2*R≠0)]
  have hbound : ∀z∈ball (0:ℂ) 1,0≤Laplacian.laplacian (w ∘ T) z ∧
      Laplacian.laplacian (w ∘ T) z≤(2*R)^2*F := by
    intro z hz
    rw [hLap]
    exact ⟨mul_nonneg (sq_nonneg _) (hΔ _ (hmapsOpen hz)).1,
      mul_le_mul_of_nonneg_left (hΔ _ (hmapsOpen hz)).2 (sq_nonneg _)⟩
  have hh := unit_disk_nonnegative_poisson_bound hwC hwD hwN hbound
  intro x hx
  let z : ℂ := J.symm ((2*R)⁻¹ • x)
  have hTx : T z=x := by
    simp only [T,z,J.apply_symm_apply,smul_smul,mul_inv_cancel₀ (by positivity : 2*R≠0),one_smul,zero_add]
  have hz : z∈closedBall (0:ℂ) (1/2) := by
    have hxN : ‖x‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hx
    simp only [z,mem_closedBall,dist_zero_right,J.symm.norm_map,norm_smul,
      Real.norm_eq_abs,abs_inv,abs_of_pos (by positivity : 0<2*R)]
    have he : (2*R)⁻¹*R=1/2 := by field_simp
    exact (mul_le_mul_of_nonneg_left hxN (by positivity)).trans_eq he
  have hv := hh z hz
  change w (T z)≤3*w (T 0)+3*((2*R)^2*F)/4 at hv
  rw [hTx] at hv
  have hT0 : T 0=0 := by simp only [T,J.map_zero,smul_zero,zero_add]
  rw [hT0] at hv
  nlinarith

/-- Bounded-above Poisson fields with a bounded center value have genuine
two-sided bounds on each fixed smaller ball. This is the compactness
input for the actual rescaled Lane–Emden fields. -/
theorem poisson_upper_center_gives_absolute_bound {u : Plane→ℝ} {R C F : ℝ}
    (hR : 0<R) (_hC : 0≤C) (hF : 0≤F)
    (hu : ContDiffOn ℝ 2 u (ball 0 (4*R)))
    (hupper : ∀x∈closedBall (0:Plane) (2*R),u x≤C)
    (hcenter : |u 0|≤C)
    (hΔ : ∀x∈ball (0:Plane) (2*R),0≤-Laplacian.laplacian u x ∧
      -Laplacian.laplacian u x≤F) :
    ∀x∈closedBall (0:Plane) R,|u x|≤5*C+3*F*R^2 := by
  have hw : ContDiffOn ℝ 2 (fun x=>C-u x) (ball (0:Plane) (4*R)) := contDiffOn_const.sub hu
  have hsub : ball (0:Plane) (2*R)⊆ball 0 (4*R) := ball_subset_ball (by linarith)
  have he (x : Plane) (hx : x∈ball (0:Plane) (2*R)) :
      Laplacian.laplacian (fun y=>C-u y) x=-Laplacian.laplacian u x := by
    have hd := (hu x (hsub hx)).contDiffAt (isOpen_ball.mem_nhds (hsub hx))
    have hh : Laplacian.laplacian (fun y=>C-u y) x=
        Laplacian.laplacian (fun _ : Plane=>C) x-Laplacian.laplacian u x := contDiffAt_const.laplacian_sub hd
    rw [hh,laplacian_const,Pi.zero_apply,zero_sub]
  have hb := nonnegative_poisson_ball_bound hR hw
    (fun x hx=>sub_nonneg.mpr (hupper x hx)) (fun x hx=>by rw [he x hx]; exact hΔ x hx)
  intro x hx
  have hl := hb x hx
  have hu' := hupper x (closedBall_subset_closedBall (by linarith : R≤2*R) hx)
  have hz := (abs_le.mp hcenter).1
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hF (sq_nonneg R)]

end PlanarArxiv.Multicore
