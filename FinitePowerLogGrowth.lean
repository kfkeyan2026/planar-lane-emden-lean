import FinitePowerUniformDecay
import RadialVolterraFluxBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace PlanarRadial

theorem radial_source_decay_integrable {m C : ℝ} (hm : 2 < m) (hC : 0 ≤ C) :
    IntegrableOn (fun t => radialSourceWeight t*(C*(1+t)^(-m))) (Ioi 0) := by
  have hi := radial_decay_kernel_mul_integrable (K := C) hm
  apply hi.mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply (radialSourceWeight_continuous.continuousOn.mul
      (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
        (fun t (ht : t ∈ Ici (0:ℝ)) => Or.inl (by
          change 0 ≤ t at ht
          dsimp
          linarith))))).mono
    exact Ioi_subset_Ici_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hg : 0 ≤ C*(1+t)^(-m) := mul_nonneg hC (Real.rpow_nonneg (by linarith) _)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (radialSourceWeight_nonneg ht0) hg)]
    nlinarith only [mul_le_mul_of_nonneg_right (radialLogWeight_ge_one ht0)
      (mul_nonneg (radialSourceWeight_nonneg ht0) hg)]

end PlanarRadial

namespace RadialShooting

theorem RegularEquation.log_growth_of_majorant {w dw f g : ℝ → ℝ}
    (eqn : RegularEquation w dw f) (hg0 : ∀ r > 0, 0 ≤ g r)
    (hg : IntegrableOn (fun t => radialSourceWeight t*g t) (Ioi 0))
    (hfg : ∀ r > 0, |f r| ≤ g r) {r : ℝ} (hr : 0 ≤ r) :
    |w r| ≤ (|w 0|+∫ t in Ioi 0,radialSourceWeight t*g t)*radialLogWeight r := by
  have h := volterra_log_bound (z := w) (f := f) (b := fun _ => 0) (g := g)
    eqn.continuous eqn.continuous_source continuousOn_const (by simp) hg0 hg
    (by simp) (by simpa only [Real.norm_eq_abs,zero_mul,zero_add] using hfg)
    (fun t ht => by simpa only [smul_eq_mul] using eqn.volterra ht) hr
  simp only [mul_zero,integral_zero,Real.exp_zero,mul_one,Real.norm_eq_abs] at h
  exact (div_le_iff₀ (radialLogWeight_pos hr)).mp h

end RadialShooting

namespace RadialPower

theorem finite_power_uniform_log_growth (family : ∀ s, RadialShooting.Solution s)
    {l u m : ℝ} (hl : FiniteMass (family l)) (hu : FiniteMass (family u))
    (hm : 2 < m) (hA : m < shootingMassA family u) (hB : m < shootingMassB family l) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ p q s : ℝ,
      0 < p → 0 < q → 1/p ≤ δ → 1/q ≤ δ → s ∈ Icc l u →
      ∀ a : PowerSolution p q s, ∀ r ≥ 0,
      |a.u r|+|a.v r| ≤ K*radialLogWeight r := by
  obtain ⟨δ,C,hδ,hC,hdec⟩ := finite_power_uniform_source_decay family hl hu
    (show 0 ≤ m by linarith) hA hB
  let g := fun t : ℝ => C*(1+t)^(-m)
  let H := ∫ t in Ioi 0,radialSourceWeight t*g t
  let S := |l|+|u|
  have hg0 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ g t :=
    mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)
  have hH : 0 ≤ H := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (radialSourceWeight_nonneg (le_of_lt ht)) (hg0 t (le_of_lt ht))
  have hS : 0 ≤ S := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨δ,S+2*H+1,hδ,by linarith,?_⟩
  intro p q s hp hq hpd hqd hs a r hr
  have hi : IntegrableOn (fun t => radialSourceWeight t*g t) (Ioi 0) :=
    radial_source_decay_integrable hm hC.le
  have hsum := hdec p q s hp hq hpd hqd hs a
  have hU := a.equation_u.log_growth_of_majorant (fun t ht => hg0 t ht.le) hi
    (fun t ht => by
      simp only [abs_neg,abs_of_nonneg (powerSource_nonneg p (a.v t))]
      exact (le_add_of_nonneg_right (powerSource_nonneg q (a.u t))).trans (hsum t ht.le)) hr
  have hV := a.equation_v.log_growth_of_majorant (fun t ht => hg0 t ht.le) hi
    (fun t ht => by
      simp only [abs_neg,abs_of_nonneg (powerSource_nonneg q (a.u t))]
      exact (le_add_of_nonneg_left (powerSource_nonneg p (a.v t))).trans (hsum t ht.le)) hr
  rw [a.initial_u] at hU
  rw [a.initial_v,abs_zero,zero_add] at hV
  have hsS : |s| ≤ S := by
    apply abs_le.mpr
    constructor <;> dsimp [S] <;> linarith [hs.1,hs.2,neg_abs_le l,le_abs_self u,abs_nonneg l,abs_nonneg u]
  have hL := radialLogWeight_pos hr
  dsimp [H] at *
  nlinarith [mul_le_mul_of_nonneg_right hsS hL.le]

end RadialPower

#print axioms PlanarRadial.radial_source_decay_integrable
#print axioms RadialShooting.RegularEquation.log_growth_of_majorant
#print axioms RadialPower.finite_power_uniform_log_growth
