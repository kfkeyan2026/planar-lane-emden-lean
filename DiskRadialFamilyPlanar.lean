import DiskRadialFamilyRoot
import RadialC2Extension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

theorem Solution.source_quadratic_remainders {p q s : ℝ} (sol : Solution p q s)
    (hp : 1 < p) (hq : 1 < q) :
    (∀ r ≥ 0, |-positivePower p (sol.v r)-(-positivePower p (sol.v 0))| ≤
      (sourceLipschitzConstant p 1 hp*positivePower q s/4)*r^2) ∧
    (∀ r ≥ 0, |-positivePower q (sol.u r)-(-positivePower q (sol.u 0))| ≤
      (sourceLipschitzConstant q s hq/4)*r^2) := by
  constructor
  · intro r hr
    have hcent := sol.central_bounds r hr
    have hquad := (sol.quadratic_bounds (lt_trans zero_lt_one hp).le (lt_trans zero_lt_one hq).le r hr).2
    have hh := (sourceLipschitzConstant_spec p 1 hp).2 (sol.v r) hcent.2 1 le_rfl
    have habs : |sol.v r-1|=1-sol.v r := abs_of_nonpos (by linarith) |>.trans (by ring)
    rw [habs] at hh
    rw [neg_sub_neg,abs_sub_comm,sol.initial_v]
    have hL := (sourceLipschitzConstant_spec p 1 hp).1
    nlinarith [mul_le_mul_of_nonneg_left hquad hL]
  · intro r hr
    have hcent := sol.central_bounds r hr
    have hquad := (sol.quadratic_bounds (lt_trans zero_lt_one hp).le (lt_trans zero_lt_one hq).le r hr).1
    have hh := (sourceLipschitzConstant_spec q s hq).2 (sol.u r) hcent.1 s le_rfl
    have habs : |sol.u r-s|=s-sol.u r := abs_of_nonpos (by linarith) |>.trans (by ring)
    rw [habs] at hh
    rw [neg_sub_neg,abs_sub_comm,sol.initial_u]
    have hL := (sourceLipschitzConstant_spec q s hq).1
    nlinarith [mul_le_mul_of_nonneg_left hquad hL]

theorem Solution.planar_contDiff_two {p q s : ℝ} (sol : Solution p q s)
    (hp : 1 < p) (hq : 1 < q) :
    ContDiff ℝ 2 (fun x : RadialLaplacian.Plane => sol.u ‖x‖) ∧
    ContDiff ℝ 2 (fun x : RadialLaplacian.Plane => sol.v ‖x‖) :=
  ⟨sol.equation_u.radial_contDiff_two sol.initial_du (sol.source_quadratic_remainders hp hq).1,
   sol.equation_v.radial_contDiff_two sol.initial_dv (sol.source_quadratic_remainders hp hq).2⟩

theorem regular_scale {w dw f : ℝ → ℝ} (h : RegularEquation w dw f)
    (A : ℝ) {R : ℝ} (hR : 0 < R) :
    RegularEquation (fun r => A*w (R*r)) (fun r => A*R*dw (R*r))
      (fun r => A*R^2*f (R*r)) := by
  have hm : MapsTo (fun r : ℝ => R*r) (Ici 0) (Ici 0) := fun r hr => mul_nonneg hR.le hr
  have hc : ContinuousOn (fun r : ℝ => R*r) (Ici 0) := continuousOn_const.mul continuousOn_id
  refine ⟨continuousOn_const.mul (h.continuous.comp hc hm),
    continuousOn_const.mul (h.continuous_slope.comp hc hm),
    continuousOn_const.mul (h.continuous_source.comp hc hm),?_,?_⟩
  · intro r hr
    convert! ((h.derivative (R*r) (mul_nonneg hR.le hr)).comp r
      ((hasDerivAt_id r).const_mul R)).const_mul A using 1
    simp only [mul_one]
    ring
  · intro r hr
    convert! ((h.equation (R*r) (mul_pos hR hr)).comp r
      ((hasDerivAt_id r).const_mul R)).const_mul (A*R) using 1
    simp only [mul_one]
    field_simp

theorem scaled_source_remainder {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ r ≥ 0, |f r-f 0| ≤ M*r^2) (A : ℝ) {R : ℝ} (hR : 0 < R) :
    ∀ r ≥ 0, |A*R^2*f (R*r)-A*R^2*f (R*0)| ≤ (|A*R^2| * M*R^2)*r^2 := by
  intro r hr
  rw [mul_zero,←mul_sub,abs_mul]
  have hh := mul_le_mul_of_nonneg_left (hf (R*r) (mul_nonneg hR.le hr)) (abs_nonneg (A*R^2))
  convert! hh using 1
  ring

theorem scaled_planar_regular {w dw f : ℝ → ℝ} (h : RegularEquation w dw f)
    (hd0 : dw 0=0) {M : ℝ} (hf : ∀ r ≥ 0, |f r-f 0| ≤ M*r^2)
    (A : ℝ) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 2 (fun x : RadialLaplacian.Plane => A*w (R*‖x‖)) ∧
    ∀ x : RadialLaplacian.Plane,
      Laplacian.laplacian (fun y : RadialLaplacian.Plane => A*w (R*‖y‖)) x = A*R^2*f (R*‖x‖) := by
  have hs := regular_scale h A hR
  have hd : A*R*dw (R*0)=0 := by simp [hd0]
  exact ⟨hs.radial_contDiff_two hd (scaled_source_remainder hf A hR),
    hs.radial_laplacian hd (scaled_source_remainder hf A hR)⟩

end DiskRadialFamily
#print axioms DiskRadialFamily.Solution.source_quadratic_remainders
#print axioms DiskRadialFamily.Solution.planar_contDiff_two
#print axioms DiskRadialFamily.regular_scale
#print axioms DiskRadialFamily.scaled_planar_regular


