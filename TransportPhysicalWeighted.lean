import TransportSourceScaling
import ResidualPhysicalWeighted

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set
namespace RadialPower.Residual
open ProjectionCell

/-- The physical positive-part source difference along genuine scalar curves. -/
def physicalSourceIncrement (p q : ℝ) (L v e : ℝ → ℝ) (t : ℝ) : ℝ :=
  (max ((amplitudeV p q (L t)/p)*(p+v t+e t)) 0)^p -
    (max ((amplitudeV p q (L t)/p)*(p+v t)) 0)^p

theorem amplitudeV_swap (p q L : ℝ) : amplitudeV q p L = amplitudeU p q L := by
  unfold amplitudeV amplitudeU
  congr 1
  ring

/-- The actual physical derivative loses no extra factor of p. The two
curve derivatives and their small geometric-error derivatives remain explicit
inputs for connection to moving cells and harmonic projection remainders. -/
theorem uniform_physical_transport_source_increment
    {k₀ k₁ m l u σ η R K E V : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hσ : 0 ≤ σ) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hE : 0 ≤ E) (hV : 0 ≤ V) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
      1 < p ∧ 1 < κ*p ∧ ∀ a : PowerSolution p (κ*p) s,
      let δ := Real.exp (-(p*concentrationRate κ+ell))
      let ε := Real.exp (-(p*concentrationRate κ))
      ∀ r t dL dV dU deV deU : ℝ, ∀ L v w eV eU : ℝ → ℝ,
      0 ≤ r → r ≤ R/δ → L t = p*concentrationRate κ+ell →
      v t = a.v r → w t = a.u r →
      HasDerivAt L dL t → HasDerivAt v dV t → HasDerivAt w dU t →
      HasDerivAt eV deV t → HasDerivAt eU deU t →
      |eV t| ≤ K*(δ*r+ε^(m-2)) → |eU t| ≤ K*(δ*r+ε^(m-2)) →
      |deV| ≤ K*(δ*r+ε^(m-2)) → |deU| ≤ K*(δ*r+ε^(m-2)) →
      |dL| ≤ V → |dV| ≤ V → |dU| ≤ V →
      (|deriv (physicalSourceIncrement p (κ*p) L v eV) t| +
        |deriv (physicalSourceIncrement (κ*p) p L w eU) t|)/
        (1/(δ^2*(1+r)^(2+σ))) ≤ C*ε^η/p := by
  obtain ⟨P₁,C₁,hP₁,hC₁,hsrc⟩ := uniform_weighted_transport_source_increment
    hJ hk₀ hm hσ hη hη1 hηm hR hK (Real.exp_pos E).le (show 0 ≤ 4*V by positivity)
  obtain ⟨P₂,_D,C₂,hP₂,_hD,hC₂,hamp⟩ := actual_amplitudes_uniform_prefactors
    hk₀ hk (show (0:ℝ) ≤ 1/2 by norm_num) hE
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  have hlow : 0 < k₀/(2*(1+k₁)) := by positivity
  obtain ⟨P₃,hP₃,hscale⟩ := uniform_physical_scale_small (E:=E) hlow
    (show (0:ℝ) < 1 by norm_num)
  refine ⟨max P₁ (max P₂ (max P₃ (max 2 (2/k₀)))),C₂*C₁,
    hP₁.trans_le (le_max_left _ _),mul_pos hC₂ hC₁,?_⟩
  intro p κ s ell hp hκ hs hell
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans hp
  have hp₂ : P₂ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₃ : P₃ ≤ p := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hpmax : max 2 (2/k₀) ≤ p := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hp2 : 2 ≤ p := (le_max_left _ _).trans hpmax
  have hp0 : 0 < p := by linarith
  have hq2 : 2 ≤ κ*p := by
    have hh := (div_le_iff₀ hk₀).mp ((le_max_right _ _).trans hpmax)
    nlinarith [mul_le_mul_of_nonneg_right hκ.1 hp0.le]
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < κ*p := by linarith
  have hq0 : 0 < κ*p := by linarith
  obtain ⟨_,hlam,hupper⟩ := concentrationRate_compact_bounds hk₀ hκ
  have hlam0 : 0 < concentrationRate κ := hlow.trans_le hlam
  obtain ⟨_,_,hA,hB,_,_,hAp,hBp⟩ := hamp p κ (concentrationRate κ) ell hp₂ hκ hupper hell
  obtain ⟨hδ,hδ1⟩ := hscale p (concentrationRate κ) ell hp₃ hlam hell
  have hε : 0 < Real.exp (-(p*concentrationRate κ)) := Real.exp_pos _
  have hε1 : Real.exp (-(p*concentrationRate κ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hp0 hlam0).le)
  refine ⟨hp1,hq1,?_⟩
  intro a
  dsimp only
  intro r t dL dV dU deV deU L v w eV eU hr hrR hLt hvt hwt hL hv hw heV heU
    heVb heUb hdeV hdeU hdL hdV hdU
  have hcoefV := source_scale_log_coefficient_bound hp2 hq2
  have hcoefU := source_scale_log_coefficient_bound hq2 hp2
  have hcV : |2*p*(κ*p+1)/(p*(κ*p)-1)*dL| ≤ 4*V := by
    rw [abs_mul,abs_of_nonneg hcoefV.1]
    exact mul_le_mul hcoefV.2 hdL (abs_nonneg _) (by norm_num)
  have hcU : |2*(κ*p)*(p+1)/((κ*p)*p-1)*dL| ≤ 4*V := by
    rw [abs_mul,abs_of_nonneg hcoefU.1]
    exact mul_le_mul hcoefU.2 hdL (abs_nonneg _) (by norm_num)
  have hbound := hsrc p κ s hp₁ hκ hs a r _ _ (eV t) (eU t) dV dU deV deU
    (2*p*(κ*p+1)/(p*(κ*p)-1)*dL) (2*(κ*p)*(p+1)/((κ*p)*p-1)*dL)
    hr hδ hδ1 hε hε1 (physical_scale_ratio hell).2 hrR heVb heUb hdeV hdeU
    (hdV.trans (by linarith)) (hdU.trans (by linarith)) hcV hcU
  have hphysical := scaled_pair_weight_bound hδ.ne' (div_pos hA hq0).le
    (div_pos hB hp0).le hAp hBp (div_pos hC₂ hp0).le
    (show 0 ≤ (1+r)^(2+σ) by positivity) hbound
  have hd₁ := (physical_source_increment_hasDerivAt (q:=κ*p) hp1 hL hv heV).deriv
  have hd₂ := (physical_source_increment_hasDerivAt (q:=p) hq1 hL hw heU).deriv
  change deriv (physicalSourceIncrement p (κ*p) L v eV) t = _ at hd₁
  change deriv (physicalSourceIncrement (κ*p) p L w eU) t = _ at hd₂
  rw [hd₁,hd₂,hLt,hvt,hwt,amplitudeV_swap p (κ*p)]
  obtain ⟨_,_,hbalU,hbalV⟩ := actual_amplitude_balances hp1 hq1 (p*concentrationRate κ+ell)
  have hfacB : (amplitudeV p (κ*p) (p*concentrationRate κ+ell))^p =
      amplitudeU p (κ*p) (p*concentrationRate κ+ell)/((κ*p)*
        (Real.exp (-(p*concentrationRate κ+ell)))^2) := by
    apply (eq_div_iff (mul_ne_zero hq0.ne' (pow_ne_zero 2 hδ.ne'))).mpr
    have hh := (div_eq_iff hA.ne').mp hbalU
    nlinarith
  have hfacA : (amplitudeU p (κ*p) (p*concentrationRate κ+ell))^(κ*p) =
      amplitudeV p (κ*p) (p*concentrationRate κ+ell)/(p*
        (Real.exp (-(p*concentrationRate κ+ell)))^2) := by
    apply (eq_div_iff (mul_ne_zero hp0.ne' (pow_ne_zero 2 hδ.ne'))).mpr
    have hh := (div_eq_iff hB.ne').mp hbalV
    nlinarith
  rw [hfacB,hfacA]
  simp only [div_mul_eq_div_div] at hphysical ⊢
  convert! hphysical using 1
  ring

end RadialPower.Residual
