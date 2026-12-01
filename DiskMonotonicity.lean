import DiskRadialRatio
import PlanarPDE

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology ContDiff

namespace PlanarRadial

theorem radial_derivative_nonpos_of_nonnegative_source
    {w f : ℝ → ℝ}
    (hc : ContinuousOn (deriv w) (Ico 0 1))
    (hd : ∀ r ∈ Ioo 0 1, HasDerivAt (deriv w) (deriv (deriv w) r) r)
    (hf : ∀ r ∈ Ioo 0 1, 0 ≤ f r)
    (hODE : ∀ r ∈ Ioo 0 1, deriv (deriv w) r+deriv w r/r = -f r) :
    ∀ r ∈ Ioo 0 1, deriv w r ≤ 0 := by
  intro r hr
  let g : ℝ → ℝ := fun t => t*deriv w t
  have hgcont : ContinuousOn g (Icc 0 r) :=
    continuousOn_id.mul (hc.mono (fun x hx => ⟨hx.1,hx.2.trans_lt hr.2⟩))
  have hgd : ∀ t ∈ Ioo 0 r, HasDerivAt g (-t*f t) t := by
    intro t ht
    have ht1 : t ∈ Ioo 0 1 := ⟨ht.1,ht.2.trans hr.2⟩
    have he := hODE t ht1
    have ht0 : t ≠ 0 := ht.1.ne'
    have hid : deriv w t+t*deriv (deriv w) t = -t*f t := by
      field_simp at he
      nlinarith
    have hh : HasDerivAt g (deriv w t+t*deriv (deriv w) t) t := by
      simpa only [g,one_mul,id_eq,Pi.mul_def] using (hasDerivAt_id t).mul (hd t ht1)
    rwa [hid] at hh
  have hanti : AntitoneOn g (Icc 0 r) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 r) hgcont
    · intro t ht
      exact (hgd t (by simpa using ht)).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Ioo 0 r := by simpa using ht
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ht'.1]) (hf t ⟨ht'.1,ht'.2.trans hr.2⟩)
  have h := hanti ⟨le_rfl,hr.1.le⟩ ⟨hr.1.le,le_rfl⟩ hr.1.le
  change r*deriv w r ≤ 0*deriv w 0 at h
  by_contra hn
  have hp := mul_pos hr.1 (lt_of_not_ge hn)
  nlinarith

theorem radial_profile_antitone_of_planar_pde
    {w : Plane → ℝ} {f : ℝ → ℝ} {e : Plane} (he : ‖e‖ = 1)
    (hc : ContinuousOn w (Metric.closedBall (0:Plane) 1))
    (hC2 : ∀ x ∈ Metric.ball (0:Plane) 1, ContDiffAt ℝ 2 w x)
    (hrad : RadialOnDisk w)
    (hf : ∀ r ∈ Ioo 0 1, 0 ≤ f r)
    (hPDE : ∀ x ∈ Metric.ball (0:Plane) 1, -Laplacian.laplacian w x = f ‖x‖) :
    AntitoneOn (rayProfile w e) (Icc 0 1) := by
  have hc2 (r) (hr : r ∈ Ico 0 1) := rayProfile_contDiffAt he hC2 hr
  have hderivcont : ContinuousOn (deriv (rayProfile w e)) (Ico 0 1) := by
    intro r hr
    exact ((hc2 r hr).derivWithin (by norm_num : (0:ℕ∞ω)+1 ≤ 2)).continuousAt.continuousWithinAt
  have hd2 (r) (hr : r ∈ Ioo 0 1) :
      HasDerivAt (deriv (rayProfile w e)) (deriv (deriv (rayProfile w e)) r) r :=
    (((hc2 r ⟨hr.1.le,hr.2⟩).derivWithin (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by norm_num)).hasDerivAt
  have hsign := radial_derivative_nonpos_of_nonnegative_source hderivcont hd2 hf
    (fun r hr => radial_ode_of_planar_pde he hC2 hrad hPDE hr)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) (rayProfile_continuousOn he hc)
  · intro r hr
    have hr' : r ∈ Ioo 0 1 := by simpa using hr
    exact ((hc2 r ⟨hr'.1.le,hr'.2⟩).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt
  · intro r hr
    exact hsign r (by simpa using hr)

end PlanarRadial

#print axioms PlanarRadial.radial_profile_antitone_of_planar_pde
