import RadialVolterraReconstruction
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

lemma exp_min_lipschitz (A x y : ℝ) :
    |Real.exp (min x A)-Real.exp (min y A)| ≤ Real.exp A*|x-y| := by
  apply (exp_difference_le (min_le_right x A) (min_le_right y A)).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos A).le
  by_cases hxy : x ≤ y
  · rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min_right A hxy)),abs_of_nonpos (sub_nonpos.mpr hxy)]
    by_cases hy : y ≤ A
    · rw [min_eq_left hy,min_eq_left (hxy.trans hy)]
    · by_cases hx : x ≤ A
      · rw [min_eq_left hx,min_eq_right (le_of_not_ge hy)]
        linarith
      · rw [min_eq_right (le_of_not_ge hx),min_eq_right (le_of_not_ge hy)]
        linarith
  · have hyx : y ≤ x := le_of_not_ge hxy
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_right A hyx)),abs_of_nonneg (sub_nonneg.mpr hyx)]
    by_cases hx : x ≤ A
    · rw [min_eq_left hx,min_eq_left (hyx.trans hx)]
    · by_cases hy : y ≤ A
      · rw [min_eq_left hy,min_eq_right (le_of_not_ge hx)]
        linarith
      · rw [min_eq_right (le_of_not_ge hx),min_eq_right (le_of_not_ge hy)]
        linarith

lemma integral_exp_linear {lam r : ℝ} (hlam : lam ≠ 0) :
    (∫ t in 0..r, Real.exp (lam*t)) = (Real.exp (lam*r)-1)/lam := by
  have hd (t : ℝ) : HasDerivAt (fun t => Real.exp (lam*t)/lam) (Real.exp (lam*t)) t := by
    convert! (((hasDerivAt_id t).const_mul lam).exp).div_const lam using 1
    simp only [mul_one,id_eq]
    field_simp
  have hi : IntervalIntegrable (fun t => Real.exp (lam*t)) volume 0 r :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 r
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  simpa only [mul_zero,Real.exp_zero,sub_div] using ht

/-- Exponential weighting makes the radial Volterra operator a contraction
on any finite interval. This estimate has no small-radius premise. -/
theorem weighted_potential_difference {f g : ℝ → ℝ} {R r lam L D : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hr : r ∈ Icc 0 R) (hlam : 0 < lam) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hb : ∀ t ∈ Icc 0 r, |f t-g t| ≤ L*Real.exp (lam*t)*D) :
    Real.exp (-lam*r)*|evenPotential f r-evenPotential g r| ≤ (R*L/lam)*D := by
  have hR : 0 ≤ R := hr.1.trans hr.2
  by_cases hz : r=0
  · subst r
    simp only [evenPotential,abs_zero,radialPotential,intervalIntegral.integral_same,mul_zero,
      sub_self,abs_zero,mul_zero]
    positivity
  have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
  have hk : ContinuousOn (fun t => t*Real.log (r/t)) (Icc 0 r) :=
    (radial_log_kernel_continuous hrp).continuousOn
  have hfi : IntervalIntegrable (fun t => (t*Real.log (r/t))*f t) volume 0 r :=
    (hk.mul (hf.mono (fun t ht => ht.1))).intervalIntegrable_of_Icc hr.1
  have hgi : IntervalIntegrable (fun t => (t*Real.log (r/t))*g t) volume 0 r :=
    (hk.mul (hg.mono (fun t ht => ht.1))).intervalIntegrable_of_Icc hr.1
  have hei : IntervalIntegrable (fun t => (R*L*D)*Real.exp (lam*t)) volume 0 r :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul (R*L*D)).intervalIntegrable 0 r
  have habs : |evenPotential f r-evenPotential g r| ≤
      (R*L*D)*((Real.exp (lam*r)-1)/lam) := by
    simp only [evenPotential,abs_of_nonneg hr.1]
    rw [potential_volterra hf hrp,potential_volterra hg hrp,← intervalIntegral.integral_sub hfi hgi]
    apply (intervalIntegral.abs_integral_le_integral_abs hr.1).trans
    have hi := intervalIntegral.integral_mono_on hr.1 ((hfi.sub hgi).abs) hei (fun t ht => ?_)
    · rw [intervalIntegral.integral_const_mul,integral_exp_linear hlam.ne'] at hi
      exact hi
    · rw [← mul_sub,abs_mul,abs_of_nonneg (radial_log_kernel_bound hrp ht).1]
      have hker : t*Real.log (r/t) ≤ R := (radial_kernel_le_radius hrp ht).trans hr.2
      have hh := mul_le_mul hker (hb t ht) (abs_nonneg _) hR
      convert! hh using 1
      ring
  have hm := mul_le_mul_of_nonneg_left habs (Real.exp_pos (-lam*r)).le
  have he : Real.exp (-lam*r)*Real.exp (lam*r)=1 := by
    rw [←Real.exp_add,show -lam*r+lam*r=0 by ring,Real.exp_zero]
  have hco : 0 ≤ R*L*D := mul_nonneg (mul_nonneg hR hL) hD
  have halg : Real.exp (-lam*r)*((R*L*D)*((Real.exp (lam*r)-1)/lam)) =
      (R*L/lam)*D-(R*L*D/lam)*Real.exp (-lam*r) := by
    calc
      _ = (R*L*D/lam)*(Real.exp (-lam*r)*Real.exp (lam*r)-Real.exp (-lam*r)) := by ring
      _ = _ := by rw [he]; ring
  rw [halg] at hm
  exact hm.trans (sub_le_self _ (mul_nonneg (div_nonneg hco hlam.le) (Real.exp_pos _).le))

end RadialShooting

#print axioms RadialShooting.exp_min_lipschitz
#print axioms RadialShooting.weighted_potential_difference
