import PaperKSNearPeak
import GreenQuotientBallSource

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Set Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.KS
open PlanarPDE

/-- The actual half-power lower bound on a near-peak ball and the actual
source integral bound imply the KS power-mass inequality. -/
theorem peak_power_mass_of_ball (D : Domain) {p q : ℝ} (Z : Solution D p q)
    (_hp : 2≤p) (hq : 2≤q) {B τ r : ℝ} (hτ : 0<τ) (hr : 0<r) {ξ : Plane}
    (hball : ball ξ r⊆D.region)
    (hrs : r^2=τ*peak D Z.u/(q*(peak D Z.v)^p))
    (hlower : ∀x∈ball ξ r,(peak D Z.u)^q/2≤(Z.u x)^q)
    (hbudget : (∫x in D.region,(Z.u x)^q)≤B) :
    (peak D Z.u)^(q+1)≤(2*B/(Real.pi*τ))*q*(peak D Z.v)^p := by
  have hq0 : 0<q := by linarith
  have hM : 0<peak D Z.u := peak_pos D Z.continuous_u Z.positive_u
  have hN : 0<peak D Z.v := peak_pos D Z.continuous_v Z.positive_v
  have hNp : 0<(peak D Z.v)^p := Real.rpow_pos_of_pos hN _
  have hc := Z.continuous_u.rpow_const (fun _ _=>Or.inr hq0.le)
  have hi : IntegrableOn (fun x=>(Z.u x)^q) D.region :=
    (hc.integrableOn_compact D.compact).mono_set subset_closure
  have hmono : (∫x in ball ξ r,(Z.u x)^q)≤∫x in D.region,(Z.u x)^q := by
    apply setIntegral_mono_set hi
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      exact Real.rpow_nonneg (Z.positive_u x hx).le _
    · exact Filter.Eventually.of_forall hball
  have hlo : (peak D Z.u)^q/2*(Real.pi*r^2)≤∫x in ball ξ r,(Z.u x)^q := by
    have hh : (∫x in ball ξ r,(peak D Z.u)^q/2)≤∫x in ball ξ r,(Z.u x)^q := by
      apply setIntegral_mono_on
        (integrableOn_const (measure_ball_ne_top)) (hi.mono_set hball) isOpen_ball.measurableSet
      exact hlower
    simpa only [setIntegral_const,smul_eq_mul,
      PlanarPDE.GreenQuotient.plane_ball_real_volume ξ hr.le,mul_comm] using hh
  have hb := hlo.trans (hmono.trans hbudget)
  have hm := mul_le_mul_of_nonneg_right hb (show 0≤2*q*(peak D Z.v)^p by positivity)
  have he : ((peak D Z.u)^q/2*(Real.pi*r^2))*(2*q*(peak D Z.v)^p)=
      (Real.pi*τ)*(peak D Z.u)^(q+1) := by
    rw [hrs,Real.rpow_add hM,Real.rpow_one]
    field_simp
  rw [he] at hm
  have hden : 0<Real.pi*τ := mul_pos Real.pi_pos hτ
  have hh : (peak D Z.u)^(q+1)≤(B*(2*q*(peak D Z.v)^p))/(Real.pi*τ) :=
    (le_div_iff₀ hden).mpr (by nlinarith only [hm])
  exact hh.trans_eq (by ring)

end PlanarArxiv.KS
