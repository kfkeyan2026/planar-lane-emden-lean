import DiskEndpointInnerJointC2
import RadialUniformLogTail
import RadialDecayKernel
import RadialWeightedCompactLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower
open scoped Topology
namespace DiskEndpointInner

/-- A flux strictly beyond the two-dimensional integrability threshold
controls the actual finite-power source on the entire half line. -/
theorem PowerSolution.source_decay_of_flux {p q τ R m : ℝ}
    (a : PowerSolution p q τ) (hq : 0 < q) (hτ : 0 ≤ τ)
    (hR : 1 ≤ R) (hm : 0 ≤ m) (hflux : m ≤ -R*a.dz R) :
    ∀r≥0,powerSource q (a.z r) ≤
      (Real.exp (m*Real.log R)*(2:ℝ)^m)*(1+r)^(-m) := by
  let D := Real.exp (m*Real.log R)
  have hD : 0 < D := Real.exp_pos _
  have hD1 : 1 ≤ D := Real.one_le_exp_iff.mpr (mul_nonneg hm (Real.log_nonneg hR))
  apply one_add_power_tail_bound hD.le hm
  · intro r hr
    exact (powerSource_le_exp hq _).trans
      ((Real.exp_le_one_iff.mpr (a.central_bounds hτ r hr).1).trans hD1)
  · intro r hr
    have hlog := a.equation_z.log_upper_of_negative_flux
      (fun t _ => neg_nonpos.mpr (powerSource_nonneg p (a.w t)))
      (fun t ht => (a.central_bounds hτ t ht).1) hm hR hflux hr
    have he : Real.exp (0+m*Real.log R-m*Real.log r)=D*r^(-m) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hr),←Real.exp_add]
      congr 1
      ring
    exact ((powerSource_le_exp hq _).trans (Real.exp_le_exp.mpr hlog)).trans_eq he

/-- Weighted L1 convergence from a common genuine source envelope and
uniform convergence on every bounded radial interval. The weight includes
both the mass and the absolute logarithmic moment. -/
theorem weighted_source_convergence {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C m : ℝ}
    (hm : 2 < m) (hC : 0 ≤ C)
    (hf : ∀n,ContinuousOn (f n) (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hf0 : ∀n,∀r≥0,0 ≤ f n r) (hg0 : ∀r≥0,0 ≤ g r)
    (hfb : ∀ᶠ n in atTop,∀r≥0,f n r ≤ C*(1+r)^(-m))
    (hgb : ∀r≥0,g r ≤ C*(1+r)^(-m))
    (hloc : ∀R≥0,∀ε>0,∀ᶠ n in atTop,∀r∈Icc 0 R,|f n r-g r| ≤ ε) :
    Tendsto (fun n => ∫r in Ioi 0,radialSourceWeight r*|f n r-g r|)
      atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    exact Eventually.of_forall fun n => hx.trans_le (integral_nonneg_of_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          exact mul_nonneg (radialSourceWeight_nonneg hr.le) (abs_nonneg _)))
  · intro ε hε
    have henv := radial_source_decay_integrable hm (show 0 ≤ 2*C by positivity)
    obtain ⟨R,η,hR,hη,hsmall⟩ := weighted_small_of_compact henv (half_pos hε)
    filter_upwards [hfb,hloc R (zero_le_one.trans hR) η hη] with n hfn hn
    have hh := hsmall (fun r => |f n r-g r|) ((hf n).sub hg).abs
      (fun r _ => abs_nonneg _) (fun r hr => ?_) hn
    · exact hh.2.trans_lt (half_lt_self hε)
    · have hdiff : |f n r-g r| ≤ f n r+g r := by
        apply abs_le.mpr
        constructor <;> linarith [hf0 n r hr.le,hg0 r hr.le]
      have h1 := hfn r hr.le
      have h2 := hgb r hr.le
      nlinarith only [hdiff,h1,h2]

end DiskEndpointInner
