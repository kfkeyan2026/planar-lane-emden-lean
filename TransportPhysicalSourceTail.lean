import TransportSingleSource
import TransportPhysicalWeighted
import ResidualPhysicalTail

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set
namespace RadialPower.Residual
open ProjectionCell

/-- The differentiated actual cell sources retain the far-field gain.
The finite-profile source decay and amplitude factors are proved internally. -/
theorem uniform_physical_source_transport_tail {k₀ k₁ m l u M ρ V : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hM : 0 ≤ M) (hρ : 0 < ρ) (hV : 0 ≤ V) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ M →
      1 < p ∧ 1 < κ*p ∧ ∀ a : PowerSolution p (κ*p) s,
      let δ := Real.exp (-(p*concentrationRate κ+ell))
      let ε := Real.exp (-(p*concentrationRate κ))
      ∀ L v w : ℝ → ℝ, ∀ t d dL dV dU : ℝ,
      ρ ≤ d → L t = p*concentrationRate κ+ell →
      v t = a.v (d/δ) → w t = a.u (d/δ) →
      HasDerivAt L dL t → HasDerivAt v dV t → HasDerivAt w dU t →
      |dL| ≤ V → |dV| ≤ V → |dU| ≤ V →
      |deriv (fun τ => (max ((amplitudeV p (κ*p) (L τ)/p)*(p+v τ)) 0)^p) t|+
        |deriv (fun τ => (max ((amplitudeU p (κ*p) (L τ)/(κ*p))*((κ*p)+w τ)) 0)^(κ*p)) t|
        ≤ C*ε^(m-2)/p := by
  obtain ⟨P₁,S,hP₁,hS,hdec⟩ := hJ.uniform_shifted_argument_decay hk₀ hm 1 (H:=0) le_rfl
  obtain ⟨P₂,_D,H,_hP₂,_hD,hH,hamp⟩ := actual_amplitudes_uniform_prefactors
    hk₀ hk (show (0:ℝ) ≤ 1/2 by norm_num) hM
  let T := (5*V+1)*S
  have hT : 0 < T := by dsimp [T]; positivity
  let C := (H*T*ρ^(-m))*Real.exp ((m-2)*M)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨max P₁ (max P₂ (max 2 (2/k₀))),C,
    hP₁.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ s ell hp hκ hs hell
  have hp₁ := (le_max_left P₁ (max P₂ (max 2 (2/k₀)))).trans hp
  have hp₂ := (le_max_left P₂ (max 2 (2/k₀))).trans ((le_max_right _ _).trans hp)
  have hpMax : max 2 (2/k₀) ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have hp2 : 2 ≤ p := (le_max_left _ _).trans hpMax
  have hp0 : 0 < p := by linarith
  have hq2 : 2 ≤ κ*p := by
    have hh := (div_le_iff₀ hk₀).mp ((le_max_right _ _).trans hpMax)
    nlinarith [mul_le_mul_of_nonneg_right hκ.1 hp0.le]
  obtain ⟨hp1,hq1,_hNp,_hNq,_hfp,_hfq,hsource⟩ := hdec p κ s hp₁ hκ hs
  obtain ⟨_,_,hupper⟩ := concentrationRate_compact_bounds hk₀ hκ
  obtain ⟨_,_,hA,hB,_,_,hAp,hBp⟩ := hamp p κ (concentrationRate κ) ell hp₂ hκ hupper hell
  have hq0 : 0 < κ*p := by linarith
  refine ⟨hp1,hq1,?_⟩
  intro a
  dsimp only
  intro L v w t d dL dV dU hd hLt hvt hwt hL hv hw hdL hdV hdU
  let L₀ := p*concentrationRate κ+ell
  let δ := Real.exp (-L₀)
  have hδ : 0 < δ := Real.exp_pos _
  have hd0 : 0 < d := hρ.trans_le hd
  have hf := hsource a 0 (by omega) (d/δ) (div_nonneg hd0.le hδ.le) 0 0 (by simp) (by simp)
  have hdf := hsource a 1 (by omega) (d/δ) (div_nonneg hd0.le hδ.le) 0 0 (by simp) (by simp)
  simp only [iteratedDeriv_zero,iteratedDeriv_one,add_zero] at hf hdf
  have hcV := source_scale_log_coefficient_bound hp2 hq2
  have hcU := source_scale_log_coefficient_bound hq2 hp2
  have hcv : |2*p*(κ*p+1)/(p*(κ*p)-1)*dL| ≤ 4*V := by
    rw [abs_mul,abs_of_nonneg hcV.1]
    exact mul_le_mul hcV.2 hdL (abs_nonneg _) (by norm_num)
  have hcu : |2*(κ*p)*(p+1)/((κ*p)*p-1)*dL| ≤ 4*V := by
    rw [abs_mul,abs_of_nonneg hcU.1]
    exact mul_le_mul hcU.2 hdL (abs_nonneg _) (by norm_num)
  have hraw := transport_source_pair_bound hS.le hV (show 0 ≤ (1+d/δ)^(-m) by positivity)
    hf hdf hcv hcu hdV hdU
  have hraw' :
      |(2*p*(κ*p+1)/(p*(κ*p)-1)*dL)*powerSource p (a.v (d/δ))+
          deriv (powerSource p) (a.v (d/δ))*dV|+
        |(2*(κ*p)*(p+1)/((κ*p)*p-1)*dL)*powerSource (κ*p) (a.u (d/δ))+
          deriv (powerSource (κ*p)) (a.u (d/δ))*dU|
      ≤ T*(1+d/δ)^(-m) := hraw.trans (by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [T]
        nlinarith)
  have hb := physical_source_pair_tail p H T δ ρ d m
    (amplitudeU p (κ*p) L₀/(κ*p)) (amplitudeV p (κ*p) L₀/p) _ _
    hp0 hH.le hT.le hδ hρ hd hm.le (div_pos hA hq0).le (div_pos hB hp0).le
    hAp hBp hraw'
  have hd₁ := (physical_single_source_hasDerivAt (q:=κ*p) hp1 hL hv).deriv
  have hd₂ := (physical_single_source_hasDerivAt (q:=p) hq1 hL hw).deriv
  simp only [amplitudeV_swap p (κ*p)] at hd₂
  rw [hd₁,hd₂,hLt,hvt,hwt]
  obtain ⟨_,_,hbalU,hbalV⟩ := actual_amplitude_balances hp1 hq1 L₀
  have hfacB : (amplitudeV p (κ*p) L₀)^p = amplitudeU p (κ*p) L₀/((κ*p)*δ^2) := by
    apply (eq_div_iff (mul_ne_zero hq0.ne' (pow_ne_zero 2 hδ.ne'))).mpr
    have hh := (div_eq_iff hA.ne').mp hbalU
    nlinarith
  have hfacA : (amplitudeU p (κ*p) L₀)^(κ*p) = amplitudeV p (κ*p) L₀/(p*δ^2) := by
    apply (eq_div_iff (mul_ne_zero hp0.ne' (pow_ne_zero 2 hδ.ne'))).mpr
    have hh := (div_eq_iff hB.ne').mp hbalV
    nlinarith
  change |(amplitudeV p (κ*p) L₀)^p * _|+|(amplitudeU p (κ*p) L₀)^(κ*p) * _| ≤ _
  rw [hfacB,hfacA]
  simp only [div_mul_eq_div_div] at hb ⊢
  have hscale := physical_scale_power_bound (p:=p) (lam:=concentrationRate κ) hell (sub_pos.mpr hm).le
  have hb' := hb.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hscale (show 0 ≤ H*T*ρ^(-m) by positivity)) hp0.le)
  convert! hb' using 1
  dsimp [C]
  ring

end RadialPower.Residual
