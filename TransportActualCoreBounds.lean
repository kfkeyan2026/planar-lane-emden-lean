import TransportUniformParameterBound
import TransportNumericBound
import LinearDilationCoreBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter RadialShooting PlanarRadial
open scoped Topology
namespace RadialPower.Matching
open ProjectionCell ProjectionTail ProjectedLinear
local notation "Plane" => RadialLaplacian.Plane

/-- Actual finite profiles, physical amplitudes and their transport velocities
on a fixed physical core. The logarithmic initial-parameter derivative and
radial flux estimates are proved from the finite-power family internally. -/
theorem uniform_actual_core_transport_bounds {k₀ k₁ m l u E R M : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hE : 0 ≤ E) (hM : 0 ≤ M) :
    ∃ P C : ℝ, 1 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
      ∀ pf : ∀ σ, PowerSolution p (κ*p) σ, ∀ ξ x : Plane,
      ‖x-ξ‖ ≤ R → ∀ DL DS : ℝ, |DL|+p^2*|DS| ≤ M →
      let L := p*concentrationRate κ+ell
      let r := Real.exp L*‖x-ξ‖
      let a := pf s
      let Y := deriv (fun σ => ((pf σ).u r,(pf σ).v r)) s
      let D := (DL*r) • (deriv a.u r,deriv a.v r)+DS • Y
      |D.1|+|D.2| ≤ C ∧
      |amplitudeU p (κ*p) L/(κ*p)*
        (DiskRadialFamily.scalingAlpha p (κ*p)*DL*(κ*p+a.u r)+D.1)|+
      |amplitudeV p (κ*p) L/p*
        (DiskRadialFamily.scalingBeta p (κ*p)*DL*(p+a.v r)+D.2)| ≤ C/p := by
  obtain ⟨P₀,K,hP₀,hK,hparam⟩ := hJ.uniform_parameter_log_bound hk₀
  obtain ⟨P₁,A,hP₁,hA,hmass⟩ := uniform_mass_and_slope hJ hk₀ hm
  obtain ⟨P₂,D,hP₂,hD,hdilation⟩ := actual_physical_dilations_core_bound
    (R := R) hJ hk₀ hk hm hE
  obtain ⟨P₃,_B,F,hP₃,_hB,hF,hamp⟩ := actual_amplitudes_uniform_prefactors hk₀ hk
    (show (0:ℝ) ≤ 1/2 by norm_num) hE
  let H := 3/2+E+Real.log (2+|R|)
  have hH : 0 < H := by
    have hlog : 0 ≤ Real.log (2+|R|) := Real.log_nonneg (by linarith [abs_nonneg R])
    dsimp [H]; positivity
  let C := 1+M*(A+K*H)+(M*D+F*M*(K*H))
  refine ⟨max P₀ (max P₁ (max P₂ P₃)),C,
    hP₀.trans_le (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro p κ s ell hpP hκ hs hell pf ξ x hx DL DS hvel
  have hp₀ := (le_max_left P₀ (max P₁ (max P₂ P₃))).trans hpP
  have hpR := (le_max_right P₀ (max P₁ (max P₂ P₃))).trans hpP
  have hp₁ := (le_max_left P₁ (max P₂ P₃)).trans hpR
  have hpR₂ := (le_max_right P₁ (max P₂ P₃)).trans hpR
  have hp₂ := (le_max_left P₂ P₃).trans hpR₂
  have hp₃ := (le_max_right P₂ P₃).trans hpR₂
  have hp : 1 < p := hP₀.trans_le hp₀
  have hp0 : 0 < p := zero_lt_one.trans hp
  let L := p*concentrationRate κ+ell
  let r := Real.exp L*‖x-ξ‖
  let a := pf s
  let Y := deriv (fun σ => ((pf σ).u r,(pf σ).v r)) s
  have hr0 : 0 ≤ r := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hrid : (Real.exp (-L))⁻¹*‖x-ξ‖=r := by simp [r,Real.exp_neg]
  have hlogr : radialLogWeight r ≤ H*p := by
    rw [←hrid]
    exact scaled_radial_log_weight_bound hp.le
      (concentrationRate_compact_bounds hk₀ hκ).2.2 hE hell (norm_nonneg _) hx
  have hY : |Y.1|+|Y.2| ≤ (K*H)*p :=
    (hparam p hp₀ κ hκ s hs pf r hr0).trans
      ((mul_le_mul_of_nonneg_left hlogr hK.le).trans_eq (by ring))
  have hrad : |r*deriv a.u r|+|r*deriv a.v r| ≤ A := by
    simp only [abs_mul,abs_of_nonneg hr0]
    by_cases hrz : r=0
    · simpa only [hrz,zero_mul,zero_add] using hA.le
    have hr : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    have hh := mul_le_mul_of_nonneg_left
      (((hmass p κ s hp₁ hκ hs).2.2.2 a).2.2.2 r hr) hr0
    have heq : r*(A/r)=A := by field_simp
    rw [heq] at hh
    nlinarith only [hh]
  obtain ⟨_,_,hAu,hAv,_,_,hfu,hfv⟩ := hamp p κ (concentrationRate κ) ell hp₃ hκ
    (concentrationRate_compact_bounds hk₀ hκ).2.2 hell
  obtain ⟨_,hq,hdil⟩ := hdilation p κ s ell hp₂ hκ hs hell
  have hh := hdil a ξ x hx
  dsimp only at hh
  rw [physical_dilation_radial_identity a.equation_u a.initial_du _ _ _ _ (Real.exp_pos _) ξ x,
    physical_dilation_radial_identity a.equation_v a.initial_dv _ _ _ _ (Real.exp_pos _) ξ x] at hh
  change |(p*amplitudeU p (κ*p) L/(κ*p))*
    (DiskRadialFamily.scalingAlpha p (κ*p)*(κ*p+a.u ((Real.exp (-L))⁻¹*‖x-ξ‖))+
      ((Real.exp (-L))⁻¹*‖x-ξ‖)*a.du ((Real.exp (-L))⁻¹*‖x-ξ‖))|+
    |(p*amplitudeV p (κ*p) L/p)*
    (DiskRadialFamily.scalingBeta p (κ*p)*(p+a.v ((Real.exp (-L))⁻¹*‖x-ξ‖))+
      ((Real.exp (-L))⁻¹*‖x-ξ‖)*a.dv ((Real.exp (-L))⁻¹*‖x-ξ‖))| ≤ D at hh
  rw [hrid,a.equation_u.slope_eq_deriv hr0,a.equation_v.slope_eq_deriv hr0] at hh
  have hfinal := transport_numeric_cell_bound hp.le hM hF.le hD.le
    (mul_nonneg hK.le hH.le)
    (div_nonneg hAu.le (zero_lt_one.trans hq).le) (div_nonneg hAv.le hp0.le)
    hfu hfv hvel (by simpa only [mul_div_assoc] using hh) hY
  have hprof := transport_numeric_profile_bound hp.le hM hA.le
    (mul_nonneg hK.le hH.le) hvel hrad hY
  dsimp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  constructor
  · change |(DL*r)*deriv a.u r+DS*Y.1|+|(DL*r)*deriv a.v r+DS*Y.2| ≤ C
    have hsmall : M*(A+K*H) ≤ C := by
      dsimp [C]
      nlinarith [mul_nonneg hM hD.le,mul_nonneg (mul_nonneg hF.le hM) (mul_nonneg hK.le hH.le)]
    have hhprof : |(DL*r)*deriv a.u r+DS*Y.1|+|(DL*r)*deriv a.v r+DS*Y.2| ≤ M*(A+K*H) := by
      simpa only [mul_assoc] using hprof
    exact hhprof.trans hsmall
  · change |amplitudeU p (κ*p) L/(κ*p)*
        (DiskRadialFamily.scalingAlpha p (κ*p)*DL*(κ*p+a.u r)+((DL*r)*deriv a.u r+DS*Y.1))|+
      |amplitudeV p (κ*p) L/p*
        (DiskRadialFamily.scalingBeta p (κ*p)*DL*(p+a.v r)+((DL*r)*deriv a.v r+DS*Y.2))| ≤ C/p
    have heqU : DiskRadialFamily.scalingAlpha p (κ*p)*DL*(κ*p+a.u r)+
        ((DL*r)*deriv a.u r+DS*Y.1)=
        DL*(DiskRadialFamily.scalingAlpha p (κ*p)*(κ*p+a.u r)+r*deriv a.u r)+DS*Y.1 := by ring
    have heqV : DiskRadialFamily.scalingBeta p (κ*p)*DL*(p+a.v r)+
        ((DL*r)*deriv a.v r+DS*Y.2)=
        DL*(DiskRadialFamily.scalingBeta p (κ*p)*(p+a.v r)+r*deriv a.v r)+DS*Y.2 := by ring
    rw [heqU,heqV]
    apply hfinal.trans
    exact div_le_div_of_nonneg_right (by
      dsimp [C]
      nlinarith [mul_nonneg hM (add_nonneg hA.le (mul_nonneg hK.le hH.le))]) hp0.le

end RadialPower.Matching
