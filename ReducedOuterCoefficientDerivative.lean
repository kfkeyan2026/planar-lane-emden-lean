import TransportAbsoluteCoefficients
import TransportAmplitudeNormalization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open Matching ProjectionCell Geometric Matching.C1Algebra

private theorem normalized_amplitude_mass_derivative
    {a b:ℝ→ℝ} {c v b' p q F B M D:ℝ}
    (hp:0<p) (hq:0<q) (ha0:0<a 0)
    (hF:0≤F) (hB:0≤B) (hM:0≤M) (_hD:0≤D)
    (hc:0≤c) (hcB:c≤B/p) (hv:|v|≤M)
    (hval:a 0/q≤F/p) (hbval:|b 0|≤D) (hbder:|b'|≤D*M/p)
    (ha:HasDerivAt a ((c*v)*a 0) 0) (hb:HasDerivAt b b' 0) :
    DifferentiableAt ℝ (fun t=>p*((a t/q)*b t)) 0 ∧
      |deriv (fun t=>p*((a t/q)*b t)) 0|≤F*D*M*(B+1)/p := by
  have hh := ((ha.div_const q).mul hb).const_mul p
  simp only [Pi.mul_apply] at hh
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.deriv]
  have hapos : 0≤a 0/q := (div_pos ha0 hq).le
  have hf : 0≤F/p := div_nonneg hF hp.le
  have hcm : |c*v|≤(B/p)*M := by
    rw [abs_mul,abs_of_nonneg hc]
    exact mul_le_mul hcB hv (abs_nonneg _) (div_nonneg hB hp.le)
  have he : |(c*v)*a 0/q|≤((B/p)*M)*(F/p) := by
    rw [mul_div_assoc,abs_mul,abs_of_nonneg hapos]
    exact mul_le_mul hcm hval hapos (mul_nonneg (div_nonneg hB hp.le) hM)
  calc
    _≤p*(|(c*v)*a 0/q| * |b 0|+|a 0/q| * |b'|) := by
      rw [abs_mul,abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by rw [abs_mul,abs_mul])) hp.le
    _≤p*((((B/p)*M)*(F/p))*D+(F/p)*(D*M/p)) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      exact add_le_add (mul_le_mul he hbval (abs_nonneg _) (by positivity))
        (mul_le_mul (by simpa only [abs_of_nonneg hapos] using hval) hbder
          (abs_nonneg _) hf)
    _=_ := by field_simp

/-- The normalized outer mass coefficients have genuinely O(1/p)
parameter derivatives. Both small logarithmic amplitude slope and the
true shifted-mass derivative are retained. -/
theorem uniform_normalized_outer_coefficient_derivative
    {k₀ k₁ m l u E M:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hE:0≤E) (hM:0≤M) :
    ∃P C:ℝ,1<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p → κ∈Icc k₀ k₁ →
      ∀n:ℕ,∀z:ℝ→Fin n→ℝ×ℝ,DifferentiableAt ℝ z 0 →
      (∀j,|(z 0 j).1|≤E ∧ |(z 0 j).2|≤E) → ‖deriv z 0‖≤M → ∀j:Fin n,
      let U:=fun t=>p*((amplitudeU p (κ*p) (p*concentrationRate κ+(z t j).1)/(κ*p))*
        (shiftedCoefficient p κ (z t j).2).1.1)
      let V:=fun t=>p*((amplitudeV p (κ*p) (p*concentrationRate κ+(z t j).1)/p)*
        (shiftedCoefficient p κ (z t j).2).1.2)
      DifferentiableAt ℝ U 0 ∧ DifferentiableAt ℝ V 0 ∧
        |deriv U 0|+|deriv V 0|≤C/p := by
  obtain ⟨P₁,D,_hP₁,hD,hjets⟩ := Matching.ExpansionParameterInterval.uniform_shifted_coefficient_jets hJ hk₀ hk hE
  obtain ⟨P₂,_A,F,_hP₂,_hA,hF,hpref⟩ := actual_amplitudes_uniform_prefactors
    hk₀ hk (by norm_num : (0:ℝ)≤1/2) hE
  obtain ⟨P₃,B,_hP₃,hB,hexp⟩ := scaling_exponents_uniform hk₀ hk
  refine ⟨max 2 (max P₁ (max P₂ P₃)),1+2*F*D*M*(B+1),
    (show (1:ℝ)<2 by norm_num).trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hp hκ n z hz hzval hzder j U V
  have hp2 : 2≤p := (le_max_left _ _).trans hp
  have hp0 : 0<p := by linarith
  have hq0 : 0<κ*p := mul_pos (hk₀.trans_le hκ.1) hp0
  have hp₁ : P₁≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₂ : P₂≤p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hp₃ : P₃≤p := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  let Q₁ : (Fin n→ℝ×ℝ)→L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j)
  let Q₂ : (Fin n→ℝ×ℝ)→L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j)
  have hell : HasDerivAt (fun t=>(z t j).1) ((deriv z 0 j).1) 0 :=
    Q₁.hasFDerivAt.comp_hasDerivAt 0 hz.hasDerivAt
  have htau : HasDerivAt (fun t=>(z t j).2) ((deriv z 0 j).2) 0 :=
    Q₂.hasFDerivAt.comp_hasDerivAt 0 hz.hasDerivAt
  have hv₁ : |(deriv z 0 j).1|≤M := (norm_fst_le _).trans ((norm_le_pi_norm _ j).trans hzder)
  have hv₂ : |(deriv z 0 j).2|≤M := (norm_snd_le _).trans ((norm_le_pi_norm _ j).trans hzder)
  let L₁ : ((ℝ×ℝ)×(ℝ×ℝ))→L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ))
  let L₂ : ((ℝ×ℝ)×(ℝ×ℝ))→L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ))
  have hL₁ : ‖L₁‖≤1 := by
    apply L₁.opNorm_le_bound (by norm_num)
    intro y
    change ‖y.1.1‖≤1*‖y‖
    simpa only [one_mul] using (norm_fst_le y.1).trans (norm_fst_le y)
  have hL₂ : ‖L₂‖≤1 := by
    apply L₂.opNorm_le_bound (by norm_num)
    intro y
    change ‖y.1.2‖≤1*‖y‖
    simpa only [one_mul] using (norm_snd_le y.1).trans (norm_fst_le y)
  obtain ⟨_hp,_hq,_hc,hscalar⟩ := hjets p κ (z 0 j).2 hp₁ hκ (hzval j).2
  have hmass (L:((ℝ×ℝ)×(ℝ×ℝ))→L[ℝ] ℝ) (hL:‖L‖≤1) :
      ∃b':ℝ,HasDerivAt (fun t=>L (shiftedCoefficient p κ (z t j).2)) b' 0 ∧
        |L (shiftedCoefficient p κ (z 0 j).2)|≤D ∧ |b'|≤D*M/p := by
    have hs := hscalar L hL
    have hfd : ‖fderiv ℝ (fun s=>L (shiftedCoefficient p κ s)) (z 0 j).2‖≤D/p := by
      have hh := hs.1.2.2
      simpa only [map_sub,fderiv_sub_const] using hh
    let T := fderiv ℝ (fun s=>L (shiftedCoefficient p κ s)) (z 0 j).2
    have hf : DifferentiableAt ℝ (fun s=>L (shiftedCoefficient p κ s)) (z 0 j).2 := hs.2.1.1
    refine ⟨T (deriv z 0 j).2,?_,hs.2.1.2.1,?_⟩
    · exact hf.hasFDerivAt.comp_hasDerivAt 0 htau
    ·
      calc
        _≤‖T‖*|(deriv z 0 j).2| := T.le_opNorm _
        _≤(D/p)*M := mul_le_mul hfd hv₂ (abs_nonneg _) (by positivity)
        _=_ := by ring
  obtain ⟨bU',hbU,hbU0,hbUd⟩ := hmass L₁ hL₁
  obtain ⟨bV',hbV,hbV0,hbVd⟩ := hmass L₂ hL₂
  obtain ⟨_,_,haU,haV,_,_,hvalU,hvalV⟩ := hpref p κ (concentrationRate κ) (z 0 j).1 hp₂ hκ
    (concentrationRate_compact_bounds hk₀ hκ).2.2 (hzval j).1
  obtain ⟨hcU,hcV,hcUB,hcVB⟩ := hexp p κ hp₃ hκ
  have ha := Residual.amplitude_curve_hasDerivAt (hell.const_add (p*concentrationRate κ)) p (κ*p)
  have hu := normalized_amplitude_mass_derivative
    (a:=fun t=>amplitudeU p (κ*p) (p*concentrationRate κ+(z t j).1))
    (b:=fun t=>L₁ (shiftedCoefficient p κ (z t j).2)) hp0 hq0 haU hF.le hB.le hM hD.le
    hcU.le hcUB hv₁ hvalU hbU0 hbUd ha.1 hbU
  have hv := normalized_amplitude_mass_derivative
    (a:=fun t=>amplitudeV p (κ*p) (p*concentrationRate κ+(z t j).1))
    (b:=fun t=>L₂ (shiftedCoefficient p κ (z t j).2)) hp0 hp0 haV hF.le hB.le hM hD.le
    hcV.le hcVB hv₁ hvalV hbV0 hbVd ha.2 hbV
  change DifferentiableAt ℝ U 0 ∧ |deriv U 0|≤F*D*M*(B+1)/p at hu
  change DifferentiableAt ℝ V 0 ∧ |deriv V 0|≤F*D*M*(B+1)/p at hv
  refine ⟨hu.1,hv.1,?_⟩
  calc
    _≤F*D*M*(B+1)/p+F*D*M*(B+1)/p := add_le_add hu.2 hv.2
    _≤(1+2*F*D*M*(B+1))/p := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hp0.le

end RadialPower.ReducedEquations
