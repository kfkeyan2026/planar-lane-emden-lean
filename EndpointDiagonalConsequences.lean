import EndpointDiagonalFamily

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators InnerProductSpace BoundedContinuousFunction
namespace RadialPower.ReducedEquations
open Matching ProjectedLinear MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

namespace EndpointDiagonalSupply
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {ξstar:Fin N→E}
  {κ lowerP lowerQ:ℕ→ℝ}
  (F:EndpointDiagonalSupply hΩ hb hg ξstar κ lowerP lowerQ)

/-- The two attained maxima retain the actual scalar asymptotics along
the chosen sequence of exponents. -/
theorem peak_errors (i:Fin N) :
    Tendsto (fun n=>(F.data n).U ((F.data n).peakU i)-Real.exp (1/(1+κ n))) atTop (𝓝 0) ∧
    Tendsto (fun n=>(F.data n).V ((F.data n).peakV i)-Real.exp (κ n/(1+κ n))) atTop (𝓝 0) := by
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [F.scalar_limit ε hε] with n hn
    simpa only [dist_zero_right,Real.norm_eq_abs] using
      (le_add_of_nonneg_right (abs_nonneg _)).trans_lt (hn.2.1 i)
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [F.scalar_limit ε hε] with n hn
    simpa only [dist_zero_right,Real.norm_eq_abs] using
      (le_add_of_nonneg_left (abs_nonneg _)).trans_lt (hn.2.1 i)

theorem peaks_ratio_atTop (hκ:Tendsto κ atTop atTop) (i:Fin N) :
    Tendsto (fun n=>(F.data n).U ((F.data n).peakU i)) atTop (𝓝 1) ∧
    Tendsto (fun n=>(F.data n).V ((F.data n).peakV i)) atTop (𝓝 (Real.exp 1)) := by
  have hh:=EndpointExhaustion.reference_amplitudes_ratio_atTop hκ
  exact ⟨by simpa only [sub_add_cancel,zero_add] using (F.peak_errors i).1.add hh.1,
    by simpa only [sub_add_cancel,zero_add] using (F.peak_errors i).2.add hh.2⟩

theorem peaks_ratio_zero (hκ:Tendsto κ atTop (𝓝 0)) (i:Fin N) :
    Tendsto (fun n=>(F.data n).U ((F.data n).peakU i)) atTop (𝓝 (Real.exp 1)) ∧
    Tendsto (fun n=>(F.data n).V ((F.data n).peakV i)) atTop (𝓝 1) := by
  have hh:=EndpointExhaustion.reference_amplitudes_ratio_zero hκ
  exact ⟨by simpa only [sub_add_cancel,zero_add] using (F.peak_errors i).1.add hh.1,
    by simpa only [sub_add_cancel,zero_add] using (F.peak_errors i).2.add hh.2⟩

/-- Testing the two genuine energy measures with the constant unit test
gives the total energies for every prescribed positive ratio path. -/
theorem nonlinear_energies (hstar:∀i,ξstar i∈Ω) :
    Tendsto (fun n=>endpointExponent (F.p n) (κ n)*
      (∫x in Ω,(F.data n).V x^(F.p n+1))) atTop (𝓝 (8*Real.pi*Real.exp 1*(N:ℝ))) ∧
    Tendsto (fun n=>endpointExponent (F.p n) (κ n)*
      (∫x in Ω,(F.data n).U x^(κ n*F.p n+1))) atTop (𝓝 (8*Real.pi*Real.exp 1*(N:ℝ))) := by
  let f:closure Ω→ᵇℝ:=BoundedContinuousFunction.const _ 1
  have hf:f∈EndpointExhaustion.boundedLipschitzTests (closure Ω):=by
    constructor
    · exact (BoundedContinuousFunction.norm_const_le (1:ℝ)).trans (by norm_num)
    · intro x y
      simp only [f,BoundedContinuousFunction.const_apply,dist_self]
      exact dist_nonneg
  have hsum:(∑i,closedDatumExtension f (ξstar i))=(N:ℝ):=by
    simp only [closedDatumExtension_apply _ _ (subset_closure (hstar _)),f,
      BoundedContinuousFunction.const_apply,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hint (a:E→ℝ):(∫x in Ω,closedDatumExtension f x*a x)=∫x in Ω,a x:=by
    apply setIntegral_congr_fun hΩ.measurableSet
    intro x hx
    simp only [closedDatumExtension_apply _ _ (subset_closure hx),f,
      BoundedContinuousFunction.const_apply,one_mul]
  have hall (j:Fin 4):∀ε>0,∀ᶠn in atTop,
      |endpointExponent (F.p n) (κ n)*(∫x in Ω,(F.data n).density j x)-
        endpointMassCoefficient (κ n) j*(N:ℝ)|<ε:=by
    intro ε hε
    filter_upwards [F.measures_limit ε hε] with n hn
    simpa only [hint,hsum] using hn f hf j
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hall 2 ε hε] with n hn
    simpa [dist_eq_norm,Real.norm_eq_abs,EndpointPositiveDatum.density,endpointMassCoefficient] using hn
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hall 3 ε hε] with n hn
    simpa [dist_eq_norm,Real.norm_eq_abs,EndpointPositiveDatum.density,endpointMassCoefficient] using hn

/-- The cross energy is the actual integral of the two ordinary gradients,
identified with the nonlinear energy by the same positive PDE datum. -/
theorem cross_energy (hstar:∀i,ξstar i∈Ω) :
    Tendsto (fun n=>endpointExponent (F.p n) (κ n)*
      (∫x in Ω,⟪DeGiorgi.smoothGradField (F.data n).U x,
        DeGiorgi.smoothGradField (F.data n).V x⟫_ℝ)) atTop
      (𝓝 (8*Real.pi*Real.exp 1*(N:ℝ))) := by
  have heq (n:ℕ):(∫x in Ω,⟪DeGiorgi.smoothGradField (F.data n).U x,
      DeGiorgi.smoothGradField (F.data n).V x⟫_ℝ)=
      ∫x in Ω,(F.data n).V x^(F.p n+1):=by
    exact mul_left_cancel₀ (ne_of_gt (lt_trans zero_lt_one (F.data n).hp))
      (F.data n).energy_identity.2.2.2.1
  simpa only [heq] using (F.nonlinear_energies hstar).1

end EndpointDiagonalSupply
end RadialPower.ReducedEquations
