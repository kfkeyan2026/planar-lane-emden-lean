import RadialMassCoordinateBasic
import RadialVolterraFluxBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ENNReal
noncomputable section

namespace RadialShooting

/-- Actual supercritical flux implies the weighted source integrability
needed for a global logarithmic estimate of parameter variations. -/
theorem RegularEquation.exp_neg_weighted_integrable_of_flux {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (hf : ∀ t > 0, 0 ≤ f t)
    {R : ℝ} (hR : 0 < R) (hflux : 2 < R*dw R) :
    IntegrableOn (fun r => radialSourceWeight r*radialLogWeight r*Real.exp (-w r))
      (Ioi 0) := by
  let m := R*dw R
  let d := (m-2)/4
  let A := Real.exp (-w R+m*Real.log R)
  let B := 1+1/d
  let C := 1+Real.log 3+1/d
  have hd : 0 < d := by dsimp [d,m]; linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by
    have hh := Real.log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
    dsimp [C]
    positivity
  have hc : ContinuousOn
      (fun r => radialSourceWeight r*radialLogWeight r*Real.exp (-w r)) (Ici 0) :=
    (radialSourceWeight_continuous.continuousOn.mul radialLogWeight_continuousOn).mul
      (Real.continuous_exp.comp_continuousOn h.continuous.neg)
  have ho : (fun r => radialSourceWeight r*radialLogWeight r*Real.exp (-w r)) =O[atTop]
      (fun r : ℝ => r^(1+2*d-m)) := by
    apply Asymptotics.IsBigO.of_bound (A*B*C)
    filter_upwards [eventually_ge_atTop R,eventually_ge_atTop (1:ℝ)] with r hRr hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hp := radial_weights_power_bound hr hd
    have he : Real.exp (-w r) ≤ A*r^(-m) := by
      calc
        _ ≤ Real.exp (-w R-m*Real.log (r/R)) :=
          Real.exp_le_exp.mpr (by have hh := h.log_lower hf hR hRr; dsimp [m]; linarith)
        _ = A*r^(-m) := by
          dsimp [A]
          rw [Real.rpow_def_of_pos hr0,Real.log_div hr0.ne' hR.ne',←Real.exp_add]
          congr 1
          ring
    have hw := radialSourceWeight_nonneg hr0.le
    have hl := (radialLogWeight_pos hr0.le).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hw hl) (Real.exp_pos _).le),
      Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
    calc
      _ ≤ ((B*r*r^d)*(C*r^d))*(A*r^(-m)) := by
        apply mul_le_mul (mul_le_mul hp.1 hp.2 hl (by positivity)) he
          (Real.exp_pos _).le (by positivity)
      _ = (A*B*C)*(r^(1:ℝ)*r^d*r^d*r^(-m)) := by rw [Real.rpow_one]; ring
      _ = (A*B*C)*r^(1+2*d-m) := by
        rw [←Real.rpow_add hr0,←Real.rpow_add hr0,←Real.rpow_add hr0]
        congr 2
        ring
  have hexp : 1+2*d-m < -1 := by dsimp [d,m]; linarith
  have hi := hc.locallyIntegrableOn measurableSet_Ici |>.integrableOn_of_isBigO_atTop ho
    (integrableAtFilter_rpow_atTop_iff.mpr hexp)
  exact hi.mono_set Ioi_subset_Ici_self

theorem Solution.weighted_sources_integrable {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    IntegrableOn (fun r => radialSourceWeight r*radialLogWeight r*Real.exp (sol.u r)) (Ioi 0) ∧
    IntegrableOn (fun r => radialSourceWeight r*radialLogWeight r*Real.exp (sol.v r)) (Ioi 0) := by
  obtain ⟨R,hR,hu,hv⟩ := sol.finite_mass_iff_fluxes.mp hs
  have hfu := sol.negative_equation_u.flux hR.le
  have hfv := sol.negative_equation_v.flux hR.le
  rw [←hfu] at hu
  rw [←hfv] at hv
  constructor
  · simpa only [neg_neg] using sol.negative_equation_u.exp_neg_weighted_integrable_of_flux
      (fun r _ => (Real.exp_pos _).le) hR hu
  · simpa only [neg_neg] using sol.negative_equation_v.exp_neg_weighted_integrable_of_flux
      (fun r _ => (Real.exp_pos _).le) hR hv

lemma RegularEquation.add {w dw f v dv g : ℝ → ℝ}
    (h : RegularEquation w dw f) (h' : RegularEquation v dv g) :
    RegularEquation (fun r => w r+v r) (fun r => dw r+dv r) (fun r => f r+g r) where
  continuous := h.continuous.add h'.continuous
  continuous_slope := h.continuous_slope.add h'.continuous_slope
  continuous_source := h.continuous_source.add h'.continuous_source
  derivative := fun r hr => (h.derivative r hr).add (h'.derivative r hr)
  equation := by
    intro r hr
    convert! (h.equation r hr).add (h'.equation r hr) using 1
    ring

lemma LinearizedSolution.nonneg {s : ℝ} {sol : Solution s} (L : LinearizedSolution sol)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ L.P r ∧ 0 ≤ L.Q r := by
  by_cases hz : r=0
  · simp [hz,L.initial_P,L.initial_Q]
  have hh := L.strict.2.2 r (lt_of_le_of_ne hr (Ne.symm hz))
  exact ⟨by linarith [hh.1],hh.2.1.le⟩

/-- Uniform logarithmic growth from a genuine integrable coefficient
majorant. No growth bound is among the hypotheses. -/
theorem LinearizedSolution.log_bound {s : ℝ} {sol : Solution s} (L : LinearizedSolution sol)
    {B : ℝ → ℝ} (hBc : ContinuousOn B (Ici 0)) (hB0 : ∀ r ≥ 0, 0 ≤ B r)
    (hB : ∀ r ≥ 0, Real.exp (sol.u r)+Real.exp (sol.v r) ≤ B r)
    (hBi : IntegrableOn (fun r => radialSourceWeight r*radialLogWeight r*B r) (Ioi 0))
    {r : ℝ} (hr : 0 ≤ r) :
    L.P r+L.Q r ≤ Real.exp (∫ t in Ioi 0,radialSourceWeight t*radialLogWeight t*B t)*
      radialLogWeight r := by
  let z := fun r => L.P r+L.Q r
  let f := fun r => Real.exp (sol.v r)*L.Q r+Real.exp (sol.u r)*L.P r
  have hsum : RegularEquation z (fun r => L.dP r+L.dQ r) f := L.equation_P.add L.equation_Q
  have hz (t : ℝ) (ht : 0 ≤ t) : 0 ≤ z t := add_nonneg (L.nonneg ht).1 (L.nonneg ht).2
  have hsource (t : ℝ) (ht : 0 < t) : ‖f t‖ ≤ B t*‖z t‖+(0:ℝ) := by
    have hn := L.nonneg ht.le
    have hfn : 0 ≤ f t := add_nonneg (mul_nonneg (Real.exp_pos _).le hn.2)
      (mul_nonneg (Real.exp_pos _).le hn.1)
    rw [Real.norm_eq_abs,abs_of_nonneg hfn,Real.norm_eq_abs,abs_of_nonneg (hz t ht.le),add_zero]
    have hb := mul_le_mul_of_nonneg_right (hB t ht.le) (hz t ht.le)
    dsimp [f,z] at *
    nlinarith [mul_nonneg (Real.exp_pos (sol.u t)).le hn.2,
      mul_nonneg (Real.exp_pos (sol.v t)).le hn.1]
  have hzero : IntegrableOn (fun t => radialSourceWeight t*(0:ℝ)) (Ioi 0) := by simp
  have hh := volterra_log_bound hsum.continuous hsum.continuous_source hBc hB0
    (fun _ _ => le_rfl) hzero hBi hsource (fun t ht => hsum.volterra ht) hr
  have hz0 : z 0 = 1 := by simp [z,L.initial_P,L.initial_Q]
  rw [hz0] at hh
  simp only [Real.norm_eq_abs,abs_one,mul_zero,integral_zero,add_zero,one_mul,
    abs_of_nonneg (hz r hr)] at hh
  exact (div_le_iff₀ (radialLogWeight_pos hr)).mp hh

end RadialShooting

#print axioms RadialShooting.RegularEquation.exp_neg_weighted_integrable_of_flux
#print axioms RadialShooting.Solution.weighted_sources_integrable
#print axioms RadialShooting.LinearizedSolution.log_bound
