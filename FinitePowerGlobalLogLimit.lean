import FinitePowerWeightedSourceLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialShooting

theorem RegularEquation.log_norm_of_majorant {w dw f g : ℝ → ℝ}
    (eqn : RegularEquation w dw f) (hg0 : ∀ r > 0, 0 ≤ g r)
    (hg : IntegrableOn (fun t => radialSourceWeight t*g t) (Ioi 0))
    (hfg : ∀ r > 0, |f r| ≤ g r) :
    radialLogNorm w ≤ 2*(|w 0|+∫ t in Ioi 0,radialSourceWeight t*g t) := by
  have h := volterra_log_norm_bound (z := w) (f := f) (b := fun _ => 0) (g := g)
    eqn.continuous eqn.continuous_source continuousOn_const (by simp) hg0 hg
    (by simp) (by simpa only [Real.norm_eq_abs,zero_mul,zero_add] using hfg)
    (fun t ht => by simpa only [smul_eq_mul] using eqn.volterra ht)
    (fun t ht => by
      simpa only [smul_eq_mul,←eqn.slope_eq_deriv ht,radialMass] using eqn.flux ht)
  simpa only [mul_zero,integral_zero,Real.exp_zero,add_zero,mul_one,Real.norm_eq_abs,
    one_add_one_eq_two] using h

end RadialShooting

namespace RadialPower

/-- Genuine whole-half-line convergence of the actual finite-power solutions,
including the weighted radial derivative, uniformly in the initial value. -/
theorem finite_power_global_log_limit (family : ∀ s, RadialShooting.Solution s)
    {l u m : ℝ} (hl : FiniteMass (family l)) (hu : FiniteMass (family u))
    (hm : 2 < m) (hA : m < shootingMassA family u) (hB : m < shootingMassB family l)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q s : ℝ,
      0 < p → 0 < q → 1/p ≤ δ → 1/q ≤ δ → s ∈ Icc l u →
      ∀ a : PowerSolution p q s,
      radialLogNorm (fun r => a.u r-(family s).u r)+
        radialLogNorm (fun r => a.v r-(family s).v r) ≤ ε := by
  obtain ⟨δ,hδ,hsources⟩ := finite_power_weighted_source_limit family hl hu hm hA hB
    (show 0 < ε/4 by linarith)
  refine ⟨δ,hδ,?_⟩
  intro p q s hp hq hpd hqd hs a
  let E := fun r => |powerSource p (a.v r)-Real.exp ((family s).v r)|+
    |powerSource q (a.u r)-Real.exp ((family s).u r)|
  have hsrc := hsources p q s hp hq hpd hqd hs a
  have hE (r : ℝ) (_hr : 0 < r) : 0 ≤ E r := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hu' := (a.equation_u.sub (family s).equation_u).log_norm_of_majorant hE hsrc.1
    (fun r _ => by
      have he : -powerSource p (a.v r)- -Real.exp ((family s).v r) =
          -(powerSource p (a.v r)-Real.exp ((family s).v r)) := by ring
      rw [he,abs_neg]
      exact le_add_of_nonneg_right (abs_nonneg _))
  have hv' := (a.equation_v.sub (family s).equation_v).log_norm_of_majorant hE hsrc.1
    (fun r _ => by
      have he : -powerSource q (a.u r)- -Real.exp ((family s).u r) =
          -(powerSource q (a.u r)-Real.exp ((family s).u r)) := by ring
      rw [he,abs_neg]
      exact le_add_of_nonneg_left (abs_nonneg _))
  simp only [a.initial_u,(family s).initial_u,sub_self,abs_zero,zero_add] at hu'
  simp only [a.initial_v,(family s).initial_v,sub_self,abs_zero,zero_add] at hv'
  have hI : (∫ r in Ioi 0,radialSourceWeight r*E r) ≤ ε/4 := hsrc.2
  linarith

end RadialPower

#print axioms RadialShooting.RegularEquation.log_norm_of_majorant
#print axioms RadialPower.finite_power_global_log_limit
