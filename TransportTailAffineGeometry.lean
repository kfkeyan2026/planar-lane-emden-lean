import TransportBoundaryRadius
import TransportActualCutoffTailSmooth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option warningAsError true

noncomputable section

namespace RadialPower.Transport

open ProjectionSpatial Set Filter
open scoped Topology ContDiff

def tailAffineGeometry (L : ℝ → ℝ) (ξ : ℝ → Plane)
    (t : ℝ) : ℝ × Plane :=
  (Real.exp (L t - L 0),
    ξ 0 - Real.exp (L t - L 0) • ξ t)

theorem tailAffineGeometry_zero (L : ℝ → ℝ) (ξ : ℝ → Plane) :
    tailAffineGeometry L ξ 0 = (1, 0) := by
  simp [tailAffineGeometry]

theorem tailAffineGeometry_hasDerivAt
    (L : ℝ → ℝ) (ξ : ℝ → Plane) (L' : ℝ) (ξ' : Plane)
    (hL : HasDerivAt L L' 0) (hξ : HasDerivAt ξ ξ' 0) :
    HasDerivAt (tailAffineGeometry L ξ)
      (L', -L' • ξ 0 - ξ') 0 := by
  have he : HasDerivAt (fun t => Real.exp (L t - L 0)) L' 0 := by
    simpa using (hL.sub_const (L 0)).exp
  have hv : HasDerivAt
      (fun t => ξ 0 - Real.exp (L t - L 0) • ξ t)
      (-L' • ξ 0 - ξ') 0 := by
    have hh := (hasDerivAt_const (0 : ℝ) (ξ 0)).sub (he.smul hξ)
    convert! hh using 1
    simp only [sub_self, Real.exp_zero, one_smul, zero_sub]
    module
  exact he.prodMk hv

private theorem tailAffineGeometry_displacement
    (L : ℝ → ℝ) (ξ : ℝ → Plane) (t : ℝ) (x : Plane) :
    (tailAffineGeometry L ξ t).1 • x +
        (tailAffineGeometry L ξ t).2 - ξ 0 =
      Real.exp (L t - L 0) • (x - ξ t) := by
  simp only [tailAffineGeometry, smul_sub]
  abel

theorem tailAffineGeometry_radius
    (L : ℝ → ℝ) (ξ : ℝ → Plane) (t : ℝ) (x : Plane) :
    ‖(tailAffineGeometry L ξ t).1 • x +
        (tailAffineGeometry L ξ t).2 - ξ 0‖ /
        Real.exp (-L 0) =
      Real.exp (L t) * ‖x - ξ t‖ := by
  rw [tailAffineGeometry_displacement, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_sub, Real.exp_neg]
  field_simp

theorem tailAffineGeometry_cutoff_eventually
    {Ω : Set Plane} (hΩ : IsOpen Ω)
    {d : ℝ} (hd : 0 < d)
    (L : ℝ → ℝ) (ξ : ℝ → Plane)
    (hL : ContinuousAt L 0) (hξ : ContinuousAt ξ 0)
    (hball : Metric.ball (ξ 0) d ⊆ Ω) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ frontier Ω,
      exteriorCutoff (ξ 0) d hd
        ((tailAffineGeometry L ξ t).1 • x +
          (tailAffineGeometry L ξ t).2) = 1 := by
  have he : ContinuousAt (fun t => Real.exp (L t - L 0)) 0 :=
    Real.continuous_exp.continuousAt.comp
      (hL.sub continuousAt_const)
  have hevent :
      ∀ᶠ t in 𝓝 (0 : ℝ),
        (3 / 4 : ℝ) < Real.exp (L t - L 0) := by
    exact he.eventually
      (Ioi_mem_nhds
        (show (3 / 4 : ℝ) < Real.exp (L 0 - L 0) by
          simp only [sub_self, Real.exp_zero]
          norm_num))
  have hn : ContinuousAt (fun t => ‖ξ t - ξ 0‖) 0 :=
    (hξ.sub continuousAt_const).norm
  have hnevent :
      ∀ᶠ t in 𝓝 (0 : ℝ), ‖ξ t - ξ 0‖ < d / 4 := by
    exact hn.eventually
      (Iio_mem_nhds
        (show ‖ξ 0 - ξ 0‖ < d / 4 by
          simpa only [sub_self, norm_zero] using
            (show (0 : ℝ) < d / 4 by positivity)))
  filter_upwards [hevent, hnevent] with t ht hξt
  intro x hx
  have hboundary : d ≤ ‖x - ξ 0‖ :=
    boundary_distance_of_interior_ball hΩ hball hx
  have htriangle :
      ‖x - ξ 0‖ ≤ ‖x - ξ t‖ + ‖ξ t - ξ 0‖ := by
    calc
      ‖x - ξ 0‖ = ‖(x - ξ t) + (ξ t - ξ 0)‖ := by
        congr 1
        abel
      _ ≤ ‖x - ξ t‖ + ‖ξ t - ξ 0‖ :=
        norm_add_le _ _
  have hnear : 3 * d / 4 ≤ ‖x - ξ t‖ := by
    linarith
  have hproduct :
      (3 / 4 : ℝ) * (3 * d / 4) ≤
        Real.exp (L t - L 0) * ‖x - ξ t‖ :=
    mul_le_mul ht.le hnear
      (by positivity) (le_of_lt (Real.exp_pos _))
  apply exteriorCutoff_eq_one hd
  rw [tailAffineGeometry_displacement, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  nlinarith

end RadialPower.Transport

#print axioms RadialPower.Transport.tailAffineGeometry_zero
#print axioms RadialPower.Transport.tailAffineGeometry_hasDerivAt
#print axioms RadialPower.Transport.tailAffineGeometry_radius
#print axioms RadialPower.Transport.tailAffineGeometry_cutoff_eventually
