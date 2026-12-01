import NonlinearFixedPointContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set
open scoped Topology
namespace RadialPower.NonlinearFixedPoint
variable {X V:Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Rescaling the actual varying radius to a fixed ball preserves the
contraction factor exactly, including its dependence on the positive scale. -/
theorem rescaled_half_contraction {T:V→V} {a r:ℝ} (ha:0 < a)
    (hT:∀u v:V,‖u‖ ≤ r*a → ‖v‖ ≤ r*a → ‖T u-T v‖ ≤ (1/2)*‖u-v‖)
    {u v:V} (hu:‖u‖ ≤ r) (hv:‖v‖ ≤ r) :
    ‖a⁻¹ • T (a • u)-a⁻¹ • T (a • v)‖ ≤ (1/2)*‖u-v‖ := by
  have hu':‖a • u‖ ≤ r*a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    nlinarith [mul_le_mul_of_nonneg_left hu ha.le]
  have hv':‖a • v‖ ≤ r*a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    nlinarith [mul_le_mul_of_nonneg_left hv ha.le]
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ha]
  calc
    _ ≤ a⁻¹*((1/2)*‖a • u-a • v‖):=mul_le_mul_of_nonneg_left (hT _ _ hu' hv') (inv_nonneg.mpr ha.le)
    _ = _:=by
      rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      field_simp

/-- Continuous maps and a common contraction factor imply continuity of
their actual fixed points even when the admissible ball has radius r*a(t).
This is the normalization used for the manuscript scale epsilon(kappa)^eta. -/
theorem varying_radius_fixed_points_continuousAt
    {T:X→V→V} {z:X→V} {a:X→ℝ} {r:ℝ} {t₀:X}
    (ha:∀t,0 < a t) (haC:ContinuousAt a t₀)
    (hz:∀t,‖z t‖ ≤ r*a t) (hfix:∀t,T t (z t)=z t)
    (hT:∀t u v,‖u‖ ≤ r*a t → ‖v‖ ≤ r*a t → ‖T t u-T t v‖ ≤ (1/2)*‖u-v‖)
    (hTC:ContinuousAt (fun q:X×V=>T q.1 q.2) (t₀,z t₀)) :
    ContinuousAt z t₀ := by
  let y:X→V:=fun t=>(a t)⁻¹ • z t
  let S:X→V→V:=fun t v=>(a t)⁻¹ • T t (a t • v)
  have hid (t:X):a t • y t=z t:=by
    dsimp [y]
    rw [smul_smul,mul_inv_cancel₀ (ha t).ne',one_smul]
  have hy:∀t,‖y t‖ ≤ r:=by
    intro t
    dsimp [y]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (ha t)]
    calc
      _ ≤ (a t)⁻¹*(r*a t):=mul_le_mul_of_nonneg_left (hz t) (inv_nonneg.mpr (ha t).le)
      _ = r:=by field_simp [(ha t).ne']
  have hyfix:∀t,S t (y t)=y t:=by
    intro t
    dsimp only [S]
    rw [hid,hfix]
  have hSC:ContinuousAt (fun t=>S t (y t₀)) t₀:=by
    have hg:ContinuousAt (fun t:X=>(t,a t • y t₀)) t₀:=
      continuousAt_id.prodMk (haC.smul continuousAt_const)
    have hh:ContinuousAt (fun q:X×V=>T q.1 q.2) (t₀,a t₀ • y t₀):=by
      rw [hid]
      exact hTC
    have hc:ContinuousAt (fun t:X=>T t (a t • y t₀)) t₀:=
      hh.comp (f:=fun t:X=>(t,a t • y t₀)) hg
    exact (haC.inv₀ (ha t₀).ne').smul hc
  have hyC:ContinuousAt y t₀:=fixed_points_continuousAt_of_half_contraction hy hyfix
    (fun t _ _ hu hv=>rescaled_half_contraction (ha t) (hT t) hu hv) hSC
  have hh:=haC.smul hyC
  change ContinuousAt (fun t=>a t • y t) t₀ at hh
  simpa only [hid] using hh

end RadialPower.NonlinearFixedPoint
