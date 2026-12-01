import FinitePowerQuadraticBounds
import ProjectionPhysicalCell
import RadialPlanarJetBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff
namespace RadialPower.NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem finitePower_source_quadratic {p q s : ℝ} (a : PowerSolution p q s)
    (hp : 1<p) (hq : 1<q) :
    (∃M : ℝ,∀r≥0,|(-powerSource p (a.v r))-(-powerSource p (a.v 0))|≤M*r^2) ∧
    (∃M : ℝ,∀r≥0,|(-powerSource q (a.u r))-(-powerSource q (a.u 0))|≤M*r^2) := by
  have hLp := sourceLipschitzConstant_spec p 0 hp
  have hLq := sourceLipschitzConstant_spec q s hq
  constructor
  · refine ⟨sourceLipschitzConstant p 0 hp*Real.exp s/4,?_⟩
    intro r hr
    have hb := a.quadratic_bounds (zero_lt_one.trans hp) (zero_lt_one.trans hq) hr
    have hl := hLp.2 (a.v r) 0
    rw [min_eq_left hb.2.2.2,min_self,sub_zero,abs_of_nonpos hb.2.2.2] at hl
    rw [a.initial_v]
    have he : |(-powerSource p (a.v r))-(-powerSource p 0)|=
        |powerSource p (a.v r)-powerSource p 0| := by rw [neg_sub_neg,abs_sub_comm]
    rw [he]
    have hmul := mul_le_mul_of_nonneg_left (show -a.v r≤Real.exp s*r^2/4 by linarith) hLp.1
    nlinarith
  · refine ⟨sourceLipschitzConstant q s hq/4,?_⟩
    intro r hr
    have hb := a.quadratic_bounds (zero_lt_one.trans hp) (zero_lt_one.trans hq) hr
    have hl := hLq.2 (a.u r) s
    rw [min_eq_left hb.2.1,min_self,abs_of_nonpos (by linarith : a.u r-s≤0)] at hl
    rw [a.initial_u]
    have he : |(-powerSource q (a.u r))-(-powerSource q s)|=
        |powerSource q (a.u r)-powerSource q s| := by rw [neg_sub_neg,abs_sub_comm]
    rw [he]
    have hmul := mul_le_mul_of_nonneg_left (show -(a.u r-s)≤r^2/4 by linarith) hLq.1
    nlinarith

theorem radial_planar_two_jet_bound {w dw f : ℝ→ℝ}
    (h : RegularEquation w dw f) (hd0 : dw 0=0) {M H R : ℝ}
    (hquad : ∀r≥0,|f r-f 0|≤M*r^2) (hH : 0≤H) (hR : 0≤R)
    (hb : ∀r∈Icc 0 R,|f r|≤H) {x : E} (hx : ‖x‖≤R) :
    ‖fderiv ℝ (fun y:E=>w ‖y‖) x‖≤(H/2)*R ∧
    ‖fderiv ℝ (fderiv ℝ (fun y:E=>w ‖y‖)) x‖≤5*H/2 := by
  have hz := regularEquation_quadratic 0
  have hz0 : (fun r:ℝ=>(0:ℝ)*r/2) 0=0 := by norm_num
  have hzq : ∀r≥0,|(0:ℝ)-0|≤0*r^2 := by intros; simp
  have hb' : ∀r∈Icc 0 R,|f r-0|≤H := by simpa only [sub_zero] using hb
  have hD := h.planar_gradient_difference_bound hz hd0 hz0 hR hb' hx
  have hHess := h.planar_hessian_difference_bound hz hd0 hz0 hquad hzq hH hR hb' hx
  simp only [zero_mul,zero_div] at hD hHess
  simp at hD hHess
  exact ⟨hD.trans (mul_le_mul_of_nonneg_left hx (by positivity)),hHess⟩

/-- Actual planar first and second derivatives of the finite profile have
a bound independent of its two exponents on each fixed ball. The center
is included; no radial Hessian or derivative bound is a premise. -/
theorem finitePower_compact_planar_jets {p q s S R : ℝ} (a : PowerSolution p q s)
    (hp : 1<p) (hq : 1<q) (hs : s≤S) (hR : 0≤R) :
    ContDiff ℝ 2 (fun y:E=>a.u ‖y‖) ∧ ContDiff ℝ 2 (fun y:E=>a.v ‖y‖) ∧
    ∀x:E,‖x‖≤R →
      ‖fderiv ℝ (fun y:E=>a.u ‖y‖) x‖+‖fderiv ℝ (fderiv ℝ (fun y:E=>a.u ‖y‖)) x‖+
      ‖fderiv ℝ (fun y:E=>a.v ‖y‖) x‖+‖fderiv ℝ (fderiv ℝ (fun y:E=>a.v ‖y‖)) x‖≤
        (1+Real.exp S)*(R+5) := by
  obtain ⟨⟨Mu,hMu⟩,⟨Mv,hMv⟩⟩ := finitePower_source_quadratic a hp hq
  refine ⟨a.equation_u.radial_contDiff_two a.initial_du hMu,
    a.equation_v.radial_contDiff_two a.initial_dv hMv,?_⟩
  intro x hx
  have hH : 0≤1+Real.exp S := by positivity
  have hu : ∀r∈Icc 0 R,|-powerSource p (a.v r)|≤1+Real.exp S := by
    intro r hr
    rw [abs_neg,abs_of_nonneg (powerSource_nonneg _ _)]
    have hb := (powerSource_le_exp (zero_lt_one.trans hp) (a.v r)).trans
      (Real.exp_le_one_iff.mpr (a.central_bounds r hr.1).2)
    linarith [Real.exp_pos S]
  have hv : ∀r∈Icc 0 R,|-powerSource q (a.u r)|≤1+Real.exp S := by
    intro r hr
    rw [abs_neg,abs_of_nonneg (powerSource_nonneg _ _)]
    have hb := (powerSource_le_exp (zero_lt_one.trans hq) (a.u r)).trans
      (Real.exp_le_exp.mpr ((a.central_bounds r hr.1).1.trans hs))
    linarith
  have hU := radial_planar_two_jet_bound a.equation_u a.initial_du hMu hH hR hu hx
  have hV := radial_planar_two_jet_bound a.equation_v a.initial_dv hMv hH hR hv hx
  nlinarith [hU.1,hU.2,hV.1,hV.2]

end RadialPower.NonlinearFixedPoint
