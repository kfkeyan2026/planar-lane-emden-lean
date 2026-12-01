import AllPathSourceRobinHolder
import CommonConcentrationNearEquality

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarPDE.EnergyBoundary

def sourceBudget (C V b : ℝ) : ℝ :=
  C^(b/(b+1))*(2*(b+1)*V)^(1/(b+1))

theorem source_budget_pointwise {P C V E b S : ℝ}
    (hP : 0<P) (hC : 0<C) (hV : 0<V) (hE : 0<E) (hb : 0<b)
    (hPb : P≤2*(b+1)) (hPE : P*E≤C)
    (hS : S≤V^(1/(b+1))*E^(b/(b+1))) :
    P*S ≤ sourceBudget C V b := by
  have he : E≤C/P := (le_div_iff₀ hP).mpr (by nlinarith only [hPE])
  have hθ : 0≤b/(b+1) := by positivity
  have hτ : 0≤1/(b+1) := by positivity
  have hsplit : 1-b/(b+1)=1/(b+1) := by
    field_simp [ne_of_gt (show 0<b+1 by linarith)]
    ring
  have hid : P*(C/P)^(b/(b+1))=C^(b/(b+1))*P^(1/(b+1)) := by
    rw [Real.div_rpow hC.le hP.le,← hsplit,Real.rpow_sub hP,Real.rpow_one]
    ring
  calc
    P*S≤P*(V^(1/(b+1))*E^(b/(b+1))) := mul_le_mul_of_nonneg_left hS hP.le
    _ ≤ P*(V^(1/(b+1))*(C/P)^(b/(b+1))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hE.le he hθ)
          (Real.rpow_nonneg hV.le _)) hP.le
    _ = C^(b/(b+1))*(P*V)^(1/(b+1)) := by
      rw [Real.mul_rpow hP.le hV.le]
      calc
        _ = (P*(C/P)^(b/(b+1)))*V^(1/(b+1)) := by ring
        _ = _ := by rw [hid]; ring
    _ ≤ C^(b/(b+1))*(2*(b+1)*V)^(1/(b+1)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hPb hV.le) hτ)
        (Real.rpow_nonneg hC.le _)
    _ = sourceBudget C V b := rfl

theorem source_budget_tendsto {b : ℕ→ℝ} {C V : ℝ}
    (hb : ∀n,0<b n) (hbt : Tendsto b atTop atTop) (hC : 0<C) (hV : 0<V) :
    Tendsto (fun n=>sourceBudget C V (b n)) atTop (𝓝 C) := by
  let τ : ℕ→ℝ := fun n=>1/(b n+1)
  have hτ n : 0<τ n := by dsimp [τ]; have := hb n; positivity
  have hτt : Tendsto τ atTop (𝓝 0) := by
    simpa only [τ,one_div,Function.comp_def] using
      tendsto_inv_atTop_zero.comp (hbt.atTop_add tendsto_const_nhds)
  have hθ : Tendsto (fun n=>b n/(b n+1)) atTop (𝓝 1) := by
    have he n : 1-τ n=b n/(b n+1) := by
      dsimp [τ]
      field_simp [ne_of_gt (show 0<b n+1 by have := hb n; linarith)]
      ring
    simpa only [sub_zero] using ((tendsto_const_nhds (x:=(1:ℝ))).sub hτt).congr he
  have hc := (tendsto_const_nhds (x:=C)).rpow hθ (Or.inl hC.ne')
  have hsmall : Tendsto (fun n=>τ n*Real.log (τ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.log_zero,mul_zero] using
      (Real.continuous_mul_log.tendsto 0).comp hτt
  have hl : Tendsto (fun n=>τ n*Real.log (2*V)-τ n*Real.log (τ n)) atTop (𝓝 0) := by
    simpa only [zero_mul,sub_zero] using (hτt.mul_const (Real.log (2*V))).sub hsmall
  have he := (Real.continuous_exp.tendsto 0).comp hl
  have heq n : Real.exp (τ n*Real.log (2*V)-τ n*Real.log (τ n))=
      (2*(b n+1)*V)^(1/(b n+1)) := by
    rw [Real.rpow_def_of_pos (by have := hb n; positivity)]
    have hfac : 2*(b n+1)*V=(2*V)/(τ n) := by
      dsimp [τ]; field_simp
    rw [hfac,Real.log_div (by positivity : 2*V≠0) (hτ n).ne']
    dsimp [τ]
    congr 1
    ring
  have hf := he.congr heq
  simpa only [sourceBudget,Real.rpow_one,Real.exp_zero,mul_one] using hc.mul hf

/-- Actual Holder yields the original scaled source bound, with a budget
depending only on the energy bound, domain volume and exponent. -/
theorem actual_domain_source_budget (D : Domain) {w : Plane→ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀x∈D.region,0<w x)
    {P C b : ℝ} (hb : 0<b) (hP : 0<P) (hC : 0<C)
    (hPb : P≤2*(b+1))
    (hE : P*(∫x in D.region,(w x)^(b+1))≤C) :
    P*(∫x in D.region,(w x)^b) ≤ sourceBudget C (max (volume.real D.region) 1) b := by
  apply source_budget_pointwise hP hC (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (EnergyGrowth.positive_domain_power_integral D (by linarith) hw hpos) hb hPb hE
  exact AllPathSourceRobin.domain_power_local_holder D hw hpos hb D.isOpen.measurableSet Subset.rfl

end PlanarPDE.EnergyBoundary
