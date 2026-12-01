import Mathlib
import DifferentialGeometry.Analysis.Calculus.SecondDerivative.Minimum

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Filter
open scoped Topology

namespace RadialPower.LinearInverse

private theorem second_deriv_nonpos_of_isLocalMax
    {f : ℝ → ℝ} {x : ℝ} (hmax : IsLocalMax f x)
    (hc : ContinuousAt f x) :
    deriv (deriv f) x ≤ 0 := by
  have hmin : IsLocalMin (fun t => -f t) x := by
    filter_upwards [hmax] with t ht
    exact neg_le_neg ht
  have hn :=
    DifferentialGeometry.Analysis.second_deriv_nonneg_of_isLocalMin
      hmin hc.neg
  have heq : deriv (fun t => -f t) = fun t => -deriv f t := by
    funext t
    exact deriv.neg
  rw [heq] at hn
  change 0 ≤ deriv (-(deriv f)) x at hn
  rw [deriv.neg] at hn
  linarith

theorem higher_mode_no_positive_contact {phi psi a b : ℝ → ℝ}
    {r c lam V : ℝ} (hr : 0 < r) (hc : 0 < c) (ha : 0 < a r)
    (hV : 0 ≤ V) (hlam : 1 < lam)
    (hphi : ContDiffAt ℝ 2 phi r) (haC : ContDiffAt ℝ 2 a r)
    (hphiODE : deriv (deriv phi) r = -V * psi r - deriv phi r / r + lam * phi r / r^2)
    (haODE : deriv (deriv a) r = -V * b r - deriv a r / r + a r / r^2)
    (htouch : phi r = c * a r) (hother : psi r ≤ c * b r)
    (hmax : IsLocalMax (fun t => phi t - c * a t) r) : False := by
  let w : ℝ → ℝ := fun t => phi t - c * a t
  have hp : HasDerivAt phi (deriv phi r) r :=
    (hphi.differentiableAt (by norm_num)).hasDerivAt
  have hap : HasDerivAt a (deriv a r) r :=
    (haC.differentiableAt (by norm_num)).hasDerivAt
  have hw : HasDerivAt w (deriv phi r - c * deriv a r) r :=
    hp.sub (hap.const_mul c)
  have hm : IsLocalMax w r := hmax
  have hdphi : deriv phi r = c * deriv a r := by
    have hz := hm.deriv_eq_zero
    rw [hw.deriv] at hz
    linarith
  have hnear :
      deriv w =ᶠ[𝓝 r] (fun t => deriv phi t - c * deriv a t) := by
    have hpnear : ∀ᶠ t in 𝓝 r, ContDiffAt ℝ 2 phi t :=
      hphi.eventually (by norm_num)
    have hanear : ∀ᶠ t in 𝓝 r, ContDiffAt ℝ 2 a t :=
      haC.eventually (by norm_num)
    filter_upwards [hpnear, hanear] with t hpt hat
    exact
      ((hpt.differentiableAt (by norm_num)).hasDerivAt.sub
        ((hat.differentiableAt (by norm_num)).hasDerivAt.const_mul c)).deriv
  have hpp : HasDerivAt (deriv phi) (deriv (deriv phi) r) r :=
    ((hphi.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt
  have happ : HasDerivAt (deriv a) (deriv (deriv a) r) r :=
    ((haC.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt
  have hww : HasDerivAt (deriv w)
      (deriv (deriv phi) r - c * deriv (deriv a) r) r :=
    (hpp.sub (happ.const_mul c)).congr_of_eventuallyEq hnear
  have hnonpos : deriv (deriv w) r ≤ 0 :=
    second_deriv_nonpos_of_isLocalMax hm hw.continuousAt
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hvalue :
      deriv (deriv w) r =
        V * (c * b r - psi r) + (lam - 1) * c * a r / r^2 := by
    rw [hww.deriv, hphiODE, haODE, htouch, hdphi]
    field_simp
    ring
  have hpotential : 0 ≤ V * (c * b r - psi r) :=
    mul_nonneg hV (sub_nonneg.mpr hother)
  have hangular : 0 < (lam - 1) * c * a r / r^2 :=
    div_pos
      (mul_pos (mul_pos (sub_pos.mpr hlam) hc) ha)
      (sq_pos_of_ne_zero hr0)
  rw [hvalue] at hnonpos
  linarith

end RadialPower.LinearInverse
