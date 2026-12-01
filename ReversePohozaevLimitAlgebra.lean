import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set
open scoped Topology
namespace RadialPower.ReversePohozaev

theorem fixed_radius_flux_le {a b L : ℝ} {e massU massV flux : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (hu : Tendsto massU atTop (𝓝 (2*Real.pi*a)))
    (hv : Tendsto massV atTop (𝓝 (2*Real.pi*b)))
    (hf : Tendsto flux atTop (𝓝 L))
    (hbound : ∀ᶠ n in atTop,flux n ≤ 2*(1+e n)*(massU n+massV n)) :
    L ≤ 4*Real.pi*(a+b) := by
  have hh : Tendsto (fun n => 2*(1+e n)*(massU n+massV n)) atTop
      (𝓝 (4*Real.pi*(a+b))) := by
    convert ((tendsto_const_nhds.add he).const_mul 2).mul (hu.add hv) using 1
    ring
  exact le_of_tendsto_of_tendsto hf hh hbound

/-- The error is the actual quantitative singular-flux error from the
boundary lemma. Shrinking radii leave no extra boundary contribution. -/
theorem mass_product_le_of_small_radius_flux {a b K R : ℝ} (hR : 0 < R)
    (F : ℝ → ℝ)
    (hupper : ∀ r ∈ Ioc 0 R,F r ≤ 4*Real.pi*(a+b))
    (herror : ∀ r ∈ Ioc 0 R,|F r-2*Real.pi*a*b| ≤
      2*Real.pi*(r*(|a|+|b|)*K+2*r^2*K^2)) :
    a*b ≤ 2*(a+b) := by
  let r := fun n : ℕ => R/((n : ℝ)+1)
  have hr (n : ℕ) : r n ∈ Ioc 0 R := by
    refine ⟨by dsimp [r]; positivity,?_⟩
    dsimp [r]
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hrlim : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n => F (r n)-2*Real.pi*a*b) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs] using herror (r n) (hr n))
    simpa only [zero_mul,mul_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] using
      (((hrlim.mul_const (|a|+|b|)).mul_const K).add
        (((hrlim.pow 2).const_mul 2).mul_const (K^2))).const_mul (2*Real.pi)
  have htotal : Tendsto (fun n => F (r n)) atTop (𝓝 (2*Real.pi*a*b)) := by
    simpa only [sub_add_cancel,zero_add] using hlim.add_const (2*Real.pi*a*b)
  have hineq : 2*Real.pi*a*b ≤ 4*Real.pi*(a+b) :=
    le_of_tendsto htotal (Eventually.of_forall fun n => hupper (r n) (hr n))
  nlinarith [Real.pi_pos]

end RadialPower.ReversePohozaev
