import RadialParameterLogBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

/-- A supercritical actual flux leaves a fixed positive decay margin.
Every logarithmic moment remains integrable even after a sufficiently
small positive logarithmic perturbation of the potential. -/
theorem RegularEquation.exp_neg_log_moment_integrable_of_flux {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (hf : ∀ t > 0, 0 ≤ f t)
    {R : ℝ} (hR : 0 < R) {e : ℝ} (he : 0 ≤ e) (hflux : 2+e < R*dw R)
    (n : ℕ) :
    IntegrableOn (fun r => radialSourceWeight r*(radialLogWeight r)^n*
      Real.exp (-w r+e*radialLogWeight r)) (Ioi 0) := by
  let m := R*dw R
  let d := (m-2-e)/(2*((n:ℝ)+1))
  let A := Real.exp (-w R+m*Real.log R)*Real.exp e*(3:ℝ)^e
  let B := 1+1/d
  let C := 1+Real.log 3+1/d
  have hd : 0 < d := by
    dsimp [d,m]
    apply div_pos (by linarith) (by positivity)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by
    have hh := Real.log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
    dsimp [C]
    positivity
  have hc : ContinuousOn (fun r => radialSourceWeight r*(radialLogWeight r)^n*
      Real.exp (-w r+e*radialLogWeight r)) (Ici 0) :=
    (radialSourceWeight_continuous.continuousOn.mul (radialLogWeight_continuousOn.pow n)).mul
      (Real.continuous_exp.comp_continuousOn
        (h.continuous.neg.add (continuousOn_const.mul radialLogWeight_continuousOn)))
  have ho : (fun r => radialSourceWeight r*(radialLogWeight r)^n*
      Real.exp (-w r+e*radialLogWeight r)) =O[atTop]
      (fun r : ℝ => r^(1+d*((n:ℝ)+1)+e-m)) := by
    apply Asymptotics.IsBigO.of_bound (A*B*C^n)
    filter_upwards [eventually_ge_atTop R,eventually_ge_atTop (1:ℝ)] with r hRr hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hp := radial_weights_power_bound hr hd
    have hexp : Real.exp (-w r) ≤ Real.exp (-w R+m*Real.log R)*r^(-m) := by
      calc
        _ ≤ Real.exp (-w R-m*Real.log (r/R)) :=
          Real.exp_le_exp.mpr (by have hh := h.log_lower hf hR hRr; dsimp [m]; linarith)
        _ = _ := by
          rw [Real.rpow_def_of_pos hr0,Real.log_div hr0.ne' hR.ne',←Real.exp_add]
          congr 1
          ring
    have hpert : Real.exp (e*radialLogWeight r) ≤ Real.exp e*(3:ℝ)^e*r^e := by
      have hr2 : 0 < 2+r := by linarith
      calc
        _ = Real.exp e*(2+r)^e := by
          rw [Real.rpow_def_of_pos hr2,←Real.exp_add]
          congr 1
          dsimp [radialLogWeight]
          ring
        _ ≤ Real.exp e*(3*r)^e := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hr2.le (by linarith) he) (Real.exp_pos _).le
        _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hr0.le]; ring
    have hbound : Real.exp (-w r+e*radialLogWeight r) ≤ A*r^(e-m) := by
      rw [Real.exp_add]
      calc
        _ ≤ (Real.exp (-w R+m*Real.log R)*r^(-m))*(Real.exp e*3^e*r^e) :=
          mul_le_mul hexp hpert (Real.exp_pos _).le (by positivity)
        _ = A*(r^e*r^(-m)) := by dsimp [A]; ring
        _ = _ := by rw [←Real.rpow_add hr0]; congr 2
    have hw := radialSourceWeight_nonneg hr0.le
    have hl := (radialLogWeight_pos hr0.le).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hw (pow_nonneg hl n))
      (Real.exp_pos _).le),Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
    calc
      _ ≤ ((B*r*r^d)*(C*r^d)^n)*(A*r^(e-m)) := by
        apply mul_le_mul (mul_le_mul hp.1 (pow_le_pow_left₀ hl hp.2 n)
          (pow_nonneg hl n) (by positivity)) hbound (Real.exp_pos _).le (by positivity)
      _ = (A*B*C^n)*(r^(1:ℝ)*r^d*(r^d)^n*r^(e-m)) := by
        rw [mul_pow,Real.rpow_one]
        ring
      _ = (A*B*C^n)*r^(1+d*((n:ℝ)+1)+e-m) := by
        rw [←Real.rpow_natCast (r^d) n,←Real.rpow_mul hr0.le,
          ←Real.rpow_add hr0,←Real.rpow_add hr0,←Real.rpow_add hr0]
        congr 2
        ring
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hexp : 1+d*((n:ℝ)+1)+e-m < -1 := by
    have hdval : d*((n:ℝ)+1) = (m-2-e)/2 := by dsimp [d]; field_simp
    rw [hdval]
    dsimp [m]
    linarith
  have hi := hc.locallyIntegrableOn measurableSet_Ici |>.integrableOn_of_isBigO_atTop ho
    (integrableAtFilter_rpow_atTop_iff.mpr hexp)
  exact hi.mono_set Ioi_subset_Ici_self

/-- The positive perturbation size is fixed before the logarithmic moment
order is chosen. It is obtained from the actual finite-mass solution. -/
theorem Solution.all_log_moments {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    ∃ e : ℝ, 0 < e ∧ ∀ n : ℕ,
      IntegrableOn (fun r => radialSourceWeight r*(radialLogWeight r)^n*
        Real.exp (sol.u r+e*radialLogWeight r)) (Ioi 0) ∧
      IntegrableOn (fun r => radialSourceWeight r*(radialLogWeight r)^n*
        Real.exp (sol.v r+e*radialLogWeight r)) (Ioi 0) := by
  obtain ⟨R,hR,hu,hv⟩ := sol.finite_mass_iff_fluxes.mp hs
  have hfu := sol.negative_equation_u.flux hR.le
  have hfv := sol.negative_equation_v.flux hR.le
  rw [←hfu] at hu
  rw [←hfv] at hv
  let e := (min (R*(-sol.du R)) (R*(-sol.dv R))-2)/2
  have he : 0 < e := by dsimp [e]; linarith [lt_min hu hv]
  refine ⟨e,he,?_⟩
  intro n
  constructor
  · simpa only [neg_neg] using sol.negative_equation_u.exp_neg_log_moment_integrable_of_flux
      (fun r _ => (Real.exp_pos _).le) hR he.le
      (show 2+e < R*(-sol.du R) by dsimp [e]; linarith [min_le_left (R*(-sol.du R)) (R*(-sol.dv R))]) n
  · simpa only [neg_neg] using sol.negative_equation_v.exp_neg_log_moment_integrable_of_flux
      (fun r _ => (Real.exp_pos _).le) hR he.le
      (show 2+e < R*(-sol.dv R) by dsimp [e]; linarith [min_le_right (R*(-sol.du R)) (R*(-sol.dv R))]) n

end RadialShooting

#print axioms RadialShooting.RegularEquation.exp_neg_log_moment_integrable_of_flux
#print axioms RadialShooting.Solution.all_log_moments
