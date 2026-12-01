import KnownEntireOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.KnownEntire

/-- The actual normalized maximum determines the common symmetry center.
There is no radiality assumption on the approximating solutions or limit. -/
theorem finite_mass_limit_centered_at_origin {U V : Plane→ℝ}
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hpu : ∀x,-Laplacian.laplacian U x=Real.exp (V x))
    (hpv : ∀x,-Laplacian.laplacian V x=Real.exp (U x))
    (hiU : Integrable (fun x=>Real.exp (U x))) (hiV : Integrable (fun x=>Real.exp (V x)))
    (hV0 : V 0=0) (hVmax : ∀x,V x≤0) :
    (∀x y:Plane,‖x‖=‖y‖→U x=U y ∧ V x=V y) ∧
      (∀ e : Plane, ‖e‖=1 → ∀ r s : ℝ, 0≤r → r < s →
        U (s • e) < U (r • e) ∧ V (s • e) < V (r • e)) ∧
      (let a := (∫x,Real.exp (V x))/(2*Real.pi)
       let b := (∫x,Real.exp (U x))/(2*Real.pi)
       2<a ∧ 2<b ∧ a*b=2*(a+b)) := by
  obtain ⟨c,hrad,hstrict⟩ := actual_finite_mass_entire_pair_common_center hU hV hpu hpv hiU hiV
  have hc : c=0 := by
    by_contra hc
    have hn : 0<‖c‖ := norm_pos_iff.mpr hc
    let e : Plane := ‖c‖⁻¹ • (-c)
    have he : ‖e‖=1 := by
      simp only [e,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn,norm_neg]
      exact inv_mul_cancel₀ hn.ne'
    have hzero : c+‖c‖ • e=0 := by
      simp only [e,smul_smul,mul_inv_cancel₀ hn.ne',one_smul,add_neg_cancel]
    have hs := (hstrict e he 0 ‖c‖ le_rfl hn).2
    rw [hzero,zero_smul,add_zero,hV0] at hs
    exact (not_lt_of_ge (hVmax c)) hs
  subst c
  have hm := actual_centered_mass_conditions hU hV hpu hpv hiU hiV 0 hrad
  exact ⟨by simpa only [sub_zero] using hrad,
    by simpa only [zero_add] using hstrict,hm⟩

end PlanarArxiv.Multicore
