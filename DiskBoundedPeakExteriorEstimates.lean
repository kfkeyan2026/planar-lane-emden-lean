import DiskBoundedPeakSelectedSources

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
namespace PlanarPDE.DiskAllPath
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem radial_negative_source_mass {f g : ℝ → ℝ}
    (hfg : ∀t∈Icc 0 1,f t = -g t) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    radialMass f r = -radialMass g r := by
  unfold radialMass
  calc
    (∫t in 0..r,t*f t) = ∫t in 0..r,-(t*g t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hr] at ht
      dsimp only
      rw [hfg t ⟨ht.1,ht.2.trans hr1⟩,mul_neg]
    _ = _ := intervalIntegral.integral_neg

/-- A genuine decreasing density gives uniform radial source and average
estimates on a fixed closed exterior interval. -/
theorem radial_exterior_source_bounds {f g : ℝ → ℝ}
    (hc : ContinuousOn g (Icc 0 1)) (hg : ∀t∈Icc 0 1,0 ≤ g t)
    (ha : AntitoneOn g (Icc 0 1)) (hfg : ∀t∈Icc 0 1,f t = -g t)
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ r) (hr1 : r ≤ 1) :
    |massAverage f r| ≤ radialMass g 1/ρ^2 ∧
    |f r| ≤ 2*(radialMass g 1/ρ^2) := by
  have hr0 := hρ.trans_le hr
  obtain ⟨hm0,hm,hgpt⟩ := radial_source_le_total_mass hc hg ha hr0 hr1
  have ht0 : 0 ≤ radialMass g 1 := hm0.trans hm
  have hsq : ρ^2 ≤ r^2 := sq_le_sq₀ hρ.le hr0.le |>.mpr hr
  have havg : |massAverage f r| = radialMass g r/r^2 := by
    rw [massAverage_pos hr0,radial_negative_source_mass hfg hr0.le hr1,
      abs_div,abs_neg,abs_of_nonneg hm0,abs_of_pos (sq_pos_of_pos hr0)]
  constructor
  · rw [havg]
    exact (div_le_div_of_nonneg_right hm (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left ht0 (sq_pos_of_pos hρ) hsq)
  · rw [hfg r ⟨hr0.le,hr1⟩,abs_neg,abs_of_nonneg (hg r ⟨hr0.le,hr1⟩)]
    have hh := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht0)
      (sq_pos_of_pos hρ) hsq
    exact hgpt.trans (by simpa only [mul_div_assoc] using hh)

/-- The full value, planar gradient and planar Hessian are controlled on
the closed annulus by the actual source mass. -/
theorem radial_exterior_C2_bound {w dw f g : ℝ → ℝ}
    (h : RegularEquation w dw f) (hd0 : dw 0 = 0) (hw1 : w 1 = 0)
    {M : ℝ} (hf : ∀t≥0,|f t-f 0| ≤ M*t^2)
    (hc : ContinuousOn g (Icc 0 1)) (hg : ∀t∈Icc 0 1,0 ≤ g t)
    (ha : AntitoneOn g (Icc 0 1)) (hfg : ∀t∈Icc 0 1,f t = -g t)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {x : E}
    (hx : ρ ≤ ‖x‖) (hx1 : ‖x‖ ≤ 1) :
    |w ‖x‖| + ‖fderiv ℝ (fun y:E => w ‖y‖) x‖ +
      ‖fderiv ℝ (fderiv ℝ (fun y:E => w ‖y‖)) x‖ ≤ 7*(radialMass g 1/ρ^2) := by
  let K := radialMass g 1/ρ^2
  have ht0 : 0 ≤ radialMass g 1 :=
    (radial_source_le_total_mass hc hg ha (by norm_num : (0:ℝ)<1) le_rfl).1
  have hK : 0 ≤ K := div_nonneg ht0 (sq_nonneg _)
  have hderiv (r : ℝ) (hr : r ∈ Icc ρ 1) : ‖deriv w r‖ ≤ K := by
    have hr0 := hρ.trans_le hr.1
    have heq : dw r = massAverage f r*r := by
      rw [massAverage_pos hr0,←h.flux hr0.le]
      field_simp
    rw [←h.slope_eq_deriv hr0.le,heq,Real.norm_eq_abs,abs_mul,abs_of_pos hr0]
    exact (mul_le_mul_of_nonneg_right
      (radial_exterior_source_bounds hc hg ha hfg hρ hr.1 hr.2).1 hr0.le).trans
        (mul_le_of_le_one_right hK hr.2)
  have hv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun r (hr:r∈Icc ρ 1) => (h.derivative r (hρ.le.trans hr.1)).differentiableAt)
    hderiv (convex_Icc ρ 1) (show (1:ℝ) ∈ Icc ρ 1 from ⟨hρ1,le_rfl⟩)
    (show ‖x‖ ∈ Icc ρ 1 from ⟨hx,hx1⟩)
  rw [hw1,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hv
  have hdist : |‖x‖-1| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hx1)]
    linarith [norm_nonneg x]
  have hval : |w ‖x‖| ≤ K := hv.trans (mul_le_of_le_one_right hK hdist)
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hρ.trans_le hx)
  have hj := radial_planar_exterior_jets h hd0 hf hx0 hx1
  have hs := radial_exterior_source_bounds hc hg ha hfg hρ hx hx1
  change _ ≤ 7*K
  linarith only [hval,hj.1,hj.2,hs.1,hs.2]

end PlanarPDE.DiskAllPath
