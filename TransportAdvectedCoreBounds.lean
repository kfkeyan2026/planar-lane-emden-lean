import TransportActualCoreBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set RadialShooting PlanarRadial
namespace RadialPower.Matching
open ProjectionCell ProjectionTail ProjectedLinear
local notation "Plane" => RadialLaplacian.Plane

/-- A bounded relative radial velocity may be added to the genuine matching
velocity. Both normalized profile and physical-cell derivative bounds remain
uniform, using the actual finite-profile flux estimate. -/
theorem uniform_actual_advected_transport_bounds {k₀ k₁ m l u E R M G : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2 < m) (hE : 0 ≤ E) (hM : 0 ≤ M) (hG : 0 ≤ G) :
    ∃ P C : ℝ, 1<P ∧ 0<C ∧ ∀ p κ s ell : ℝ,
    P≤p → κ∈Icc k₀ k₁ → s∈Icc l u → |ell|≤E →
    ∀ pf : ∀ σ, PowerSolution p (κ*p) σ, ∀ ξ x : Plane, ‖x-ξ‖≤R →
    ∀ DL DS γ : ℝ, |DL|+p^2*|DS|≤M → |γ|≤G →
      let L := p*concentrationRate κ+ell
      let r := Real.exp L*‖x-ξ‖
      let a := pf s
      let Y := deriv (fun σ => ((pf σ).u r,(pf σ).v r)) s
      let D := ((DL+γ)*r) • (deriv a.u r,deriv a.v r)+DS • Y
      |D.1|+|D.2|≤C ∧
      |amplitudeU p (κ*p) L/(κ*p)*
        (DiskRadialFamily.scalingAlpha p (κ*p)*DL*(κ*p+a.u r)+D.1)|+
      |amplitudeV p (κ*p) L/p*
        (DiskRadialFamily.scalingBeta p (κ*p)*DL*(p+a.v r)+D.2)|≤C/p := by
  obtain ⟨P₀,C₀,hP₀,hC₀,hcore⟩ := uniform_actual_core_transport_bounds
    (R := R) hJ hk₀ hk hm hE (add_nonneg hM hG)
  obtain ⟨P₁,A,hP₁,hA,hmass⟩ := uniform_mass_and_slope hJ hk₀ hm
  obtain ⟨P₂,_B,F,hP₂,_hB,hF,hamp⟩ := actual_amplitudes_uniform_prefactors hk₀ hk
    (show (0:ℝ)≤1/2 by norm_num) hE
  refine ⟨max P₀ (max P₁ P₂),C₀+F*G*A+1,hP₀.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ s ell hpP hκ hs hell pf ξ x hx DL DS γ hvel hγ
  have hp₀ := (le_max_left P₀ (max P₁ P₂)).trans hpP
  have hp₁ := (le_max_left P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hpP)
  have hp₂ := (le_max_right P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hpP)
  have hp : 1<p := hP₀.trans_le hp₀
  have hp0 : 0<p := zero_lt_one.trans hp
  have hv0 : |DL|+p^2*|DS|≤M+G := hvel.trans (le_add_of_nonneg_right hG)
  have hv1 : |DL+γ|+p^2*|DS|≤M+G := by linarith [abs_add_le DL γ]
  have hown := (hcore p κ s ell hp₀ hκ hs hell pf ξ x hx DL DS hv0).2
  have hnew := (hcore p κ s ell hp₀ hκ hs hell pf ξ x hx (DL+γ) DS hv1).1
  let L := p*concentrationRate κ+ell
  let r := Real.exp L*‖x-ξ‖
  let a := pf s
  let Y := deriv (fun σ => ((pf σ).u r,(pf σ).v r)) s
  have hr0 : 0≤r := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hflux : |r*deriv a.u r|+|r*deriv a.v r|≤A := by
    by_cases hrz : r=0
    · simpa only [hrz,zero_mul,abs_zero,zero_add] using hA.le
    have hr : 0<r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    have hh := mul_le_mul_of_nonneg_left
      (((hmass p κ s hp₁ hκ hs).2.2.2 a).2.2.2 r hr) hr0
    have he : r*(A/r)=A := by field_simp
    rw [he] at hh
    simpa only [abs_mul,abs_of_nonneg hr0,mul_add] using hh
  obtain ⟨_,hq,hAu,hAv,_,_,hfu,hfv⟩ := hamp p κ (concentrationRate κ) ell hp₂ hκ
    (concentrationRate_compact_bounds hk₀ hκ).2.2 hell
  have hU0 : 0≤amplitudeU p (κ*p) L/(κ*p) := div_nonneg hAu.le (zero_lt_one.trans hq).le
  have hV0 : 0≤amplitudeV p (κ*p) L/p := div_nonneg hAv.le hp0.le
  have hFU : |amplitudeU p (κ*p) L/(κ*p)*γ*(r*deriv a.u r)| ≤ (F/p)*G*|r*deriv a.u r| := by
    rw [abs_mul,abs_mul,abs_of_nonneg hU0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hfu hγ (abs_nonneg _) (div_nonneg hF.le hp0.le)) (abs_nonneg _)
  have hFV : |amplitudeV p (κ*p) L/p*γ*(r*deriv a.v r)| ≤ (F/p)*G*|r*deriv a.v r| := by
    rw [abs_mul,abs_mul,abs_of_nonneg hV0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hfv hγ (abs_nonneg _) (div_nonneg hF.le hp0.le)) (abs_nonneg _)
  have hextra : |amplitudeU p (κ*p) L/(κ*p)*γ*(r*deriv a.u r)|+
      |amplitudeV p (κ*p) L/p*γ*(r*deriv a.v r)|≤F*G*A/p := by
    calc
      _ ≤ (F/p)*G*(|r*deriv a.u r|+|r*deriv a.v r|) := by linarith
      _ ≤ (F/p)*G*A := mul_le_mul_of_nonneg_left hflux (by positivity)
      _ = _ := by ring
  dsimp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hown hnew ⊢
  constructor
  · exact hnew.trans (by nlinarith [mul_nonneg (mul_nonneg hF.le hG) hA.le])
  · let U := amplitudeU p (κ*p) L/(κ*p)*
      (DiskRadialFamily.scalingAlpha p (κ*p)*DL*(κ*p+a.u r)+((DL*r)*deriv a.u r+DS*Y.1))
    let V := amplitudeV p (κ*p) L/p*
      (DiskRadialFamily.scalingBeta p (κ*p)*DL*(p+a.v r)+((DL*r)*deriv a.v r+DS*Y.2))
    change |amplitudeU p (κ*p) L/(κ*p)*
      (DiskRadialFamily.scalingAlpha p (κ*p)*DL*(κ*p+a.u r)+(((DL+γ)*r)*deriv a.u r+DS*Y.1))|+
      |amplitudeV p (κ*p) L/p*
      (DiskRadialFamily.scalingBeta p (κ*p)*DL*(p+a.v r)+(((DL+γ)*r)*deriv a.v r+DS*Y.2))| ≤ _
    have heU : amplitudeU p (κ*p) L/(κ*p)*
      (DiskRadialFamily.scalingAlpha p (κ*p)*DL*(κ*p+a.u r)+(((DL+γ)*r)*deriv a.u r+DS*Y.1))=
      U+amplitudeU p (κ*p) L/(κ*p)*γ*(r*deriv a.u r) := by dsimp [U]; ring
    have heV : amplitudeV p (κ*p) L/p*
      (DiskRadialFamily.scalingBeta p (κ*p)*DL*(p+a.v r)+(((DL+γ)*r)*deriv a.v r+DS*Y.2))=
      V+amplitudeV p (κ*p) L/p*γ*(r*deriv a.v r) := by dsimp [V]; ring
    rw [heU,heV]
    have ho : |U|+|V|≤C₀/p := hown
    have htU := abs_add_le U (amplitudeU p (κ*p) L/(κ*p)*γ*(r*deriv a.u r))
    have htV := abs_add_le V (amplitudeV p (κ*p) L/p*γ*(r*deriv a.v r))
    calc
      _ ≤ C₀/p+F*G*A/p := by linarith
      _ ≤ (C₀+F*G*A+1)/p := by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hp0.le

end RadialPower.Matching
