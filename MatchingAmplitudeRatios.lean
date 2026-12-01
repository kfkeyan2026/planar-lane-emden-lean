import ProjectionAmplitudes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped Topology ContDiff
namespace RadialPower.Matching
open ProjectionCell

def exponentU (p q : ℝ) : ℝ := 2*(p+1)/(p*q-1)
def exponentV (p q : ℝ) : ℝ := 2*(q+1)/(p*q-1)

theorem actual_amplitude_ratios (p q L ell₁ ell₂ : ℝ) :
    amplitudeU p q (L+ell₂)/amplitudeU p q (L+ell₁) =
      Real.exp (exponentU p q*(ell₂-ell₁)) ∧
    amplitudeV p q (L+ell₂)/amplitudeV p q (L+ell₁) =
      Real.exp (exponentV p q*(ell₂-ell₁)) := by
  constructor <;> simp only [amplitudeU,amplitudeV,← Real.exp_sub]
  · congr 1
    dsimp [exponentU]
    ring
  · congr 1
    dsimp [exponentV]
    ring

theorem exp_ratio_hasDerivAt (c ell₁ ell₂ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (c*(t-ell₁)))
      (Real.exp (c*(ell₂-ell₁))*c) ell₂ ∧
    HasDerivAt (fun t : ℝ => Real.exp (c*(ell₂-t)))
      (-(Real.exp (c*(ell₂-ell₁))*c)) ell₁ := by
  constructor
  · convert (((hasDerivAt_id ell₂).sub_const ell₁).const_mul c).exp using 1 <;> simp
  · convert (((hasDerivAt_const ell₁ ell₂).sub (hasDerivAt_id ell₁)).const_mul c).exp using 1 <;> simp

theorem actual_amplitude_ratio_derivatives (p q L ell₁ ell₂ : ℝ) :
    HasDerivAt (fun t => amplitudeU p q (L+t)/amplitudeU p q (L+ell₁))
      (Real.exp (exponentU p q*(ell₂-ell₁))*exponentU p q) ell₂ ∧
    HasDerivAt (fun t => amplitudeU p q (L+ell₂)/amplitudeU p q (L+t))
      (-(Real.exp (exponentU p q*(ell₂-ell₁))*exponentU p q)) ell₁ ∧
    HasDerivAt (fun t => amplitudeV p q (L+t)/amplitudeV p q (L+ell₁))
      (Real.exp (exponentV p q*(ell₂-ell₁))*exponentV p q) ell₂ ∧
    HasDerivAt (fun t => amplitudeV p q (L+ell₂)/amplitudeV p q (L+t))
      (-(Real.exp (exponentV p q*(ell₂-ell₁))*exponentV p q)) ell₁ := by
  have hU := exp_ratio_hasDerivAt (exponentU p q) ell₁ ell₂
  have hV := exp_ratio_hasDerivAt (exponentV p q) ell₁ ell₂
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [(actual_amplitude_ratios p q L ell₁ _).1] using hU.1
  · simpa only [(actual_amplitude_ratios p q L _ ell₂).1] using hU.2
  · simpa only [(actual_amplitude_ratios p q L ell₁ _).2] using hV.1
  · simpa only [(actual_amplitude_ratios p q L _ ell₂).2] using hV.2

theorem scaling_exponents_uniform {k₀ k₁ : ℝ} (hk₀ : 0<k₀) (hk : k₀≤k₁) :
    ∃ P C : ℝ,0<P ∧ 0<C ∧ ∀ p κ : ℝ,P≤p → κ∈Icc k₀ k₁ →
      0<exponentU p (κ*p) ∧ 0<exponentV p (κ*p) ∧
      exponentU p (κ*p) ≤ C/p ∧ exponentV p (κ*p) ≤ C/p := by
  let C : ℝ := 4*(k₁+2)/k₀
  have hk₁ : 0<k₁ := hk₀.trans_le hk
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨max 2 (2/k₀),C,by positivity,hC,?_⟩
  intro p κ hp hκ
  have hp2 : 2≤p := (le_max_left _ _).trans hp
  have hp0 : 0<p := by linarith
  have hkp : 2≤k₀*p := by
    have h := (div_le_iff₀ hk₀).mp ((le_max_right _ _).trans hp)
    nlinarith
  have hq2 : 2≤κ*p := hkp.trans (mul_le_mul_of_nonneg_right hκ.1 hp0.le)
  have hden : (k₀/2)*p^2≤p*(κ*p)-1 := by
    have hlarge : 4≤k₀*p^2 := by
      have h := mul_le_mul hkp hp2 (by norm_num : (0:ℝ)≤2) (by positivity : 0≤k₀*p)
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hκ.1) (sq_nonneg p)]
  have hd : 0<p*(κ*p)-1 :=
    (mul_pos (div_pos hk₀ (by norm_num)) (sq_pos_of_pos hp0)).trans_le hden
  have hcoefU : p+1≤(k₁+2)*p := by nlinarith [mul_pos hk₁ hp0]
  have hcoefV : κ*p+1≤(k₁+2)*p := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hκ.2) hp0.le]
  have hb : 2*((k₁+2)*p)≤(C/p)*(p*(κ*p)-1) := by
    calc
      _ = (C/p)*((k₀/2)*p^2) := by dsimp [C]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (div_pos hC hp0).le
  refine ⟨by dsimp [exponentU]; positivity,by dsimp [exponentV]; positivity,?_,?_⟩
  · exact (div_le_iff₀ hd).2 (le_trans (by linarith : 2*(p+1)≤2*((k₁+2)*p)) hb)
  · exact (div_le_iff₀ hd).2 (le_trans (by linarith : 2*(κ*p+1)≤2*((k₁+2)*p)) hb)

theorem exp_ratio_small {c ell₁ ell₂ E C p : ℝ}
    (hc : 0≤c) (hC : 0≤C) (hp : 0<p)
    (hb : c≤C/p) (hlarge : 2*C*E≤p) (h₁ : |ell₁|≤E) (h₂ : |ell₂|≤E) :
    |Real.exp (c*(ell₂-ell₁))-1| ≤ 4*C*E/p ∧
    |Real.exp (c*(ell₂-ell₁))*c| ≤ Real.exp 1*C/p := by
  have he : |ell₂-ell₁|≤2*E := (abs_sub _ _).trans (by linarith)
  have hsmall : |c*(ell₂-ell₁)|≤(2*C*E)/p := by
    rw [abs_mul,abs_of_nonneg hc]
    calc
      c*|ell₂-ell₁|≤(C/p)*(2*E) := mul_le_mul hb he (abs_nonneg _) (div_nonneg hC hp.le)
      _ = _ := by ring
  have harg : |c*(ell₂-ell₁)|≤1 := hsmall.trans ((div_le_one hp).2 hlarge)
  constructor
  · calc
      _ ≤ 2*|c*(ell₂-ell₁)| := Real.abs_exp_sub_one_le harg
      _ ≤ 2*((2*C*E)/p) := mul_le_mul_of_nonneg_left hsmall (by norm_num)
      _ = _ := by ring
  · rw [abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg hc]
    have hexp : Real.exp (c*(ell₂-ell₁))≤Real.exp 1 :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans harg)
    calc
      _ ≤ Real.exp 1*(C/p) := mul_le_mul hexp hb hc (Real.exp_pos _).le
      _ = _ := by ring

theorem actual_amplitude_ratios_uniform_C1 {k₀ k₁ E : ℝ}
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hE : 0≤E) :
    ∃ P D : ℝ,0<P ∧ 0<D ∧ ∀ p κ L ell₁ ell₂ : ℝ,
      P≤p → κ∈Icc k₀ k₁ → |ell₁|≤E → |ell₂|≤E →
      let AU := fun x y => amplitudeU p (κ*p) (L+y)/amplitudeU p (κ*p) (L+x)
      let AV := fun x y => amplitudeV p (κ*p) (L+y)/amplitudeV p (κ*p) (L+x)
      |AU ell₁ ell₂-1|≤D/p ∧ |AV ell₁ ell₂-1|≤D/p ∧
      DifferentiableAt ℝ (AU ell₁) ell₂ ∧
      DifferentiableAt ℝ (fun t => AU t ell₂) ell₁ ∧
      DifferentiableAt ℝ (AV ell₁) ell₂ ∧
      DifferentiableAt ℝ (fun t => AV t ell₂) ell₁ ∧
      |deriv (AU ell₁) ell₂|≤D/p ∧ |deriv (fun t => AU t ell₂) ell₁|≤D/p ∧
      |deriv (AV ell₁) ell₂|≤D/p ∧ |deriv (fun t => AV t ell₂) ell₁|≤D/p := by
  obtain ⟨P,C,hP,hC,hb⟩ := scaling_exponents_uniform hk₀ hk
  let D : ℝ := 4*C*E+Real.exp 1*C
  have hD : 0<D := by dsimp [D]; positivity
  have hd₁ : 4*C*E≤D := le_add_of_nonneg_right (by positivity)
  have hd₂ : Real.exp 1*C≤D := le_add_of_nonneg_left (by positivity)
  refine ⟨max P (2*C*E),D,hP.trans_le (le_max_left _ _),hD,?_⟩
  intro p κ L ell₁ ell₂ hp hκ h₁ h₂
  have hpP : P≤p := (le_max_left _ _).trans hp
  have hp0 : 0<p := hP.trans_le hpP
  obtain ⟨hcU,hcV,hbU,hbV⟩ := hb p κ hpP hκ
  have hsU := exp_ratio_small hcU.le hC.le hp0 hbU ((le_max_right _ _).trans hp) h₁ h₂
  have hsV := exp_ratio_small hcV.le hC.le hp0 hbV ((le_max_right _ _).trans hp) h₁ h₂
  have hdv₁ := div_le_div_of_nonneg_right hd₁ hp0.le
  have hdv₂ := div_le_div_of_nonneg_right hd₂ hp0.le
  have hrat := actual_amplitude_ratios p (κ*p) L ell₁ ell₂
  obtain ⟨hu₂,hu₁,hv₂,hv₁⟩ := actual_amplitude_ratio_derivatives p (κ*p) L ell₁ ell₂
  dsimp only
  refine ⟨?_,?_,hu₂.differentiableAt,hu₁.differentiableAt,
    hv₂.differentiableAt,hv₁.differentiableAt,?_,?_,?_,?_⟩
  · rw [hrat.1]
    exact hsU.1.trans hdv₁
  · rw [hrat.2]
    exact hsV.1.trans hdv₁
  · rw [hu₂.deriv]
    exact hsU.2.trans hdv₂
  · rw [hu₁.deriv,abs_neg]
    exact hsU.2.trans hdv₂
  · rw [hv₂.deriv]
    exact hsV.2.trans hdv₂
  · rw [hv₁.deriv,abs_neg]
    exact hsV.2.trans hdv₂

end RadialPower.Matching
