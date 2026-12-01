import EnergyBoundaryCircleLog
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open Set Filter Metric MeasureTheory Real
open scoped Topology

namespace PlanarPDE.EnergyBoundary

private theorem actual_log_kernel_nonneg
    (c z : Complex) (t R D : Real) (hD : 1 ≤ D)
    (hdist : ‖circleMap c R t - z‖ ≤ D) :
    0 ≤ Real.log D - Real.log ‖circleMap c R t - z‖ := by
  by_cases hz : ‖circleMap c R t - z‖ = 0
  · simpa only [hz, Real.log_zero, sub_zero] using Real.log_nonneg hD
  · have hp : 0 < ‖circleMap c R t - z‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    exact sub_nonneg.mpr (Real.log_le_log hp hdist)

private theorem actual_log_kernel_slice
    (c z : Complex) {R D : Real} (hR : 0 < R) (hD : 1 ≤ D)
    (a : Real) (ha : 0 ≤ a)
    (_hdist : ∀ t : Real, ‖circleMap c R t - z‖ ≤ D) :
    Integrable
        (fun t : Real =>
          a * (Real.log D - Real.log ‖circleMap c R t - z‖))
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) ∧
      (∫ t in Set.Ioc 0 (2 * Real.pi),
          a * (Real.log D - Real.log ‖circleMap c R t - z‖)) ≤
        ((2 * Real.pi) * (Real.log D - Real.log R)) * a := by
  have hT : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  obtain ⟨hc, hav⟩ :=
    actual_circle_log_kernel_bound c z hR (lt_of_lt_of_le zero_lt_one hD)
  change IntervalIntegrable
    (fun t : Real => Real.log D - Real.log ‖circleMap c R t - z‖)
    volume 0 (2 * Real.pi) at hc
  have hk : Integrable
      (fun t : Real => Real.log D - Real.log ‖circleMap c R t - z‖)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    hc.1
  have hraw :
      (∫ t in Set.Ioc 0 (2 * Real.pi),
        Real.log D - Real.log ‖circleMap c R t - z‖) ≤
        (2 * Real.pi) * (Real.log D - Real.log R) := by
    change (2 * Real.pi)⁻¹ *
      (∫ t in 0..(2 * Real.pi),
        Real.log D - Real.log ‖circleMap c R t - z‖) ≤
      Real.log D - Real.log R at hav
    rw [intervalIntegral.integral_of_le (le_of_lt hT)] at hav
    have hm := mul_le_mul_of_nonneg_left hav (le_of_lt hT)
    simpa only [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hT), one_mul] using hm
  constructor
  · exact hk.const_mul a
  · rw [integral_const_mul]
    calc
      a * (∫ t in Set.Ioc 0 (2 * Real.pi),
          Real.log D - Real.log ‖circleMap c R t - z‖) ≤
          a * ((2 * Real.pi) * (Real.log D - Real.log R)) :=
        mul_le_mul_of_nonneg_left hraw ha
      _ = ((2 * Real.pi) * (Real.log D - Real.log R)) * a := mul_comm _ _

theorem actual_log_kernel_source_integrable
    {Omega : Set Complex} (hOmega : MeasurableSet Omega)
    (f : Complex → Real) (hf : Measurable f) (hi : IntegrableOn f Omega)
    (hn : ∀ z ∈ Omega, 0 ≤ f z)
    (c : Complex) {R D : Real} (hR : 0 < R) (hD : 1 ≤ D)
    (hdist : ∀ t : Real, ∀ z ∈ Omega, ‖circleMap c R t - z‖ ≤ D) :
    Integrable
      (fun p : Real × Complex =>
        f p.2 * (Real.log D - Real.log ‖circleMap c R p.1 - p.2‖))
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict Omega)) := by
  let μ : Measure Real := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  let ν : Measure Complex := volume.restrict Omega
  let F : Real × Complex → Real :=
    fun p => f p.2 * (Real.log D - Real.log ‖circleMap c R p.1 - p.2‖)
  let C : Real := (2 * Real.pi) * (Real.log D - Real.log R)
  have hFmeas : Measurable F := by
    dsimp [F]
    apply (hf.comp measurable_snd).mul
    apply measurable_const.sub
    apply Real.measurable_log.comp
    fun_prop
  have hF : AEStronglyMeasurable F (μ.prod ν) :=
    hFmeas.aestronglyMeasurable
  have hslices : ∀ᵐ z ∂ν, Integrable (fun t => F (t, z)) μ := by
    filter_upwards [ae_restrict_mem hOmega] with z hz
    exact (actual_log_kernel_slice c z hR hD (f z) (hn z hz)
      (fun t => hdist t z hz)).1
  have hmajor : Integrable (fun z => |C| * f z) ν :=
    hi.const_mul |C|
  have hnormmeas :
      AEStronglyMeasurable (fun z => ∫ t, ‖F (t, z)‖ ∂μ) ν := by
    exact hF.prod_swap.norm.integral_prod_right'
  have hnormint : Integrable (fun z => ∫ t, ‖F (t, z)‖ ∂μ) ν := by
    apply hmajor.mono' hnormmeas
    filter_upwards [ae_restrict_mem hOmega] with z hz
    have hnonneg : ∀ t : Real, 0 ≤ F (t, z) := by
      intro t
      exact mul_nonneg (hn z hz)
        (actual_log_kernel_nonneg c z t R D hD (hdist t z hz))
    have heq :
        (∫ t, ‖F (t, z)‖ ∂μ) = ∫ t, F (t, z) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall
        (fun t => Real.norm_of_nonneg (hnonneg t))
    rw [Real.norm_of_nonneg (integral_nonneg (fun t => norm_nonneg _)), heq]
    calc
      (∫ t, F (t, z) ∂μ) ≤ C * f z :=
        (actual_log_kernel_slice c z hR hD (f z) (hn z hz)
          (fun t => hdist t z hz)).2
      _ ≤ |C| * f z :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (hn z hz)
  exact (integrable_prod_iff' hF).2 ⟨hslices, hnormint⟩

theorem actual_log_kernel_source_circle_bound
    {Omega : Set Complex} (hOmega : MeasurableSet Omega)
    (f : Complex → Real) (hf : Measurable f) (hi : IntegrableOn f Omega)
    (hn : ∀ z ∈ Omega, 0 ≤ f z)
    (c : Complex) {R D : Real} (hR : 0 < R) (hD : 1 ≤ D)
    (hdist : ∀ t : Real, ∀ z ∈ Omega, ‖circleMap c R t - z‖ ≤ D) :
    (∫ t in Set.Ioc 0 (2 * Real.pi),
      (∫ z in Omega,
        f z * (Real.log D - Real.log ‖circleMap c R t - z‖))) ≤
      (2 * Real.pi) * (Real.log D - Real.log R) *
        (∫ z in Omega, f z) := by
  let μ : Measure Real := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  let ν : Measure Complex := volume.restrict Omega
  let F : Real × Complex → Real :=
    fun p => f p.2 * (Real.log D - Real.log ‖circleMap c R p.1 - p.2‖)
  let C : Real := (2 * Real.pi) * (Real.log D - Real.log R)
  have hF : Integrable F (μ.prod ν) :=
    actual_log_kernel_source_integrable hOmega f hf hi hn c hR hD hdist
  have hswap :
      (∫ t, ∫ z, F (t, z) ∂ν ∂μ) =
        ∫ z, ∫ t, F (t, z) ∂μ ∂ν :=
    (integral_prod F hF).symm.trans (integral_prod_symm F hF)
  change (∫ t, ∫ z, F (t, z) ∂ν ∂μ) ≤ C * (∫ z, f z ∂ν)
  rw [hswap, ← integral_const_mul]
  apply integral_mono_ae hF.integral_prod_right (hi.const_mul C)
  filter_upwards [ae_restrict_mem hOmega] with z hz
  exact (actual_log_kernel_slice c z hR hD (f z) (hn z hz)
    (fun t => hdist t z hz)).2

end PlanarPDE.EnergyBoundary
