import LinearDilationRadialIdentity
import LinearScaledLogWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter RadialShooting PlanarRadial
open scoped Topology
namespace RadialPower.ProjectedLinear
open ProjectionCell ProjectionTail LinearInverse Matching
local notation "Plane" => RadialLaplacian.Plane

/-- The actual finite-exponent dilation pair is uniformly bounded on each
fixed physical ball, including the center. No bound on its derivatives or
on the dilation pair is assumed. -/
theorem actual_physical_dilations_core_bound {k₀ k₁ m l u E R : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hE : 0 ≤ E) :
    ∃ P C : ℝ,0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ∈Icc k₀ k₁ → s∈Icc l u → |ell| ≤ E →
      1 < p ∧ 1 < κ*p ∧ ∀ a : PowerSolution p (κ*p) s,∀ ξ x : Plane,
      ‖x-ξ‖ ≤ R →
      let L := p*concentrationRate κ+ell
      let δ := Real.exp (-L)
      let U := physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) δ ξ a.u
      let V := physicalRadialComponent (amplitudeV p (κ*p) L) p δ ξ a.v
      |p*(DiskRadialFamily.scalingAlpha p (κ*p)*U x+fderiv ℝ U x (x-ξ))|+
        |p*(DiskRadialFamily.scalingBeta p (κ*p)*V x+fderiv ℝ V x (x-ξ))| ≤ C := by
  obtain ⟨P₀,_D,K,hP₀,_hD,hK,hgrowth⟩ := hJ.uniform_bounds hk₀ hm
  obtain ⟨P₁,M,hP₁,hM,hmass⟩ := uniform_mass_and_slope hJ hk₀ hm
  obtain ⟨P₂,A,F,hP₂,_hA,hF,hamp⟩ := actual_amplitudes_uniform_prefactors hk₀ hk
    (show (0:ℝ) ≤ 1/2 by norm_num) hE
  obtain ⟨P₃,B,hP₃,hB,hExp⟩ := Matching.scaling_exponents_uniform hk₀ hk
  let H := 3/2+E+Real.log (2+|R|)
  have hlog : 0 ≤ Real.log (2+|R|) := Real.log_nonneg (by linarith [abs_nonneg R])
  have hH : 0 < H := by dsimp [H]; positivity
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  let C := F*(B*(k₁+1+K*H)+M)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨max P₀ (max P₁ (max P₂ P₃)),C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ s ell hpP hκ hs hell
  have hp₀ := (le_max_left P₀ (max P₁ (max P₂ P₃))).trans hpP
  have hpRest := (le_max_right P₀ (max P₁ (max P₂ P₃))).trans hpP
  have hp₁ := (le_max_left P₁ (max P₂ P₃)).trans hpRest
  have hpRest₂ := (le_max_right P₁ (max P₂ P₃)).trans hpRest
  have hp₂ := (le_max_left P₂ P₃).trans hpRest₂
  have hp₃ := (le_max_right P₂ P₃).trans hpRest₂
  obtain ⟨hp,hq,_hstart,hg⟩ := hgrowth p κ s hp₀ hκ hs
  refine ⟨hp,hq,?_⟩
  intro a ξ x hxR
  dsimp only
  let L := p*concentrationRate κ+ell
  let δ := Real.exp (-L)
  let r := δ⁻¹*‖x-ξ‖
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < κ*p := zero_lt_one.trans hq
  have hδ : 0 < δ := Real.exp_pos _
  have hr0 : 0 ≤ r := mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg _)
  have hα := hExp p κ hp₃ hκ
  change 0 < DiskRadialFamily.scalingAlpha p (κ*p) ∧
    0 < DiskRadialFamily.scalingBeta p (κ*p) ∧
    DiskRadialFamily.scalingAlpha p (κ*p) ≤ B/p ∧
    DiskRadialFamily.scalingBeta p (κ*p) ≤ B/p at hα
  obtain ⟨_,_,ha0,hb0,_,_,haF,hbF⟩ := hamp p κ (concentrationRate κ) ell hp₂ hκ
    (concentrationRate_compact_bounds hk₀ hκ).2.2 hell
  have hAU : 0 ≤ p*amplitudeU p (κ*p) L/(κ*p) := by positivity
  have hAV : 0 ≤ p*amplitudeV p (κ*p) L/p := by positivity
  have hAUF : p*amplitudeU p (κ*p) L/(κ*p) ≤ F := by
    have hh := mul_le_mul_of_nonneg_left haF hp0.le
    simpa only [←mul_div_assoc,mul_div_cancel_left₀ F hp0.ne'] using hh
  have hAVF : p*amplitudeV p (κ*p) L/p ≤ F := by
    have hh := mul_le_mul_of_nonneg_left hbF hp0.le
    simpa only [←mul_div_assoc,mul_div_cancel_left₀ F hp0.ne'] using hh
  have hlogr : radialLogWeight r ≤ H*p := scaled_radial_log_weight_bound hp.le
    (concentrationRate_compact_bounds hk₀ hκ).2.2 hE hell (norm_nonneg _) hxR
  have hvals : |a.u r|+|a.v r| ≤ (K*H)*p := by
    calc
      _ ≤ K*radialLogWeight r := (hg a r hr0).2
      _ ≤ K*(H*p) := mul_le_mul_of_nonneg_left hlogr hK.le
      _ = _ := by ring
  have hslopes : r*|deriv a.u r|+r*|deriv a.v r| ≤ M := by
    by_cases hrz : r=0
    · simpa only [hrz,zero_mul,zero_add] using hM.le
    have hr : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    have hh := mul_le_mul_of_nonneg_left (((hmass p κ s hp₁ hκ hs).2.2.2 a).2.2.2 r hr) hr0
    have heq : r*(M/r)=M := by field_simp
    rw [heq] at hh
    nlinarith only [hh]
  have helper (f q w dw α : ℝ) (hf : 0 ≤ f) (hfF : f ≤ F) (hq : 0 ≤ q) (hα : 0 ≤ α) :
      |f*(α*(q+w)+r*dw)| ≤ F*(α*q+α*|w|+r*|dw|) := by
    rw [abs_mul,abs_of_nonneg hf]
    have harg : |α*(q+w)+r*dw| ≤ α*q+α*|w|+r*|dw| := by
      calc
        _ ≤ |α*(q+w)|+|r*dw| := abs_add_le _ _
        _ = α*|q+w|+r*|dw| := by rw [abs_mul,abs_mul,abs_of_nonneg hα,abs_of_nonneg hr0]
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left (abs_add_le q w) hα
          rw [abs_of_nonneg hq] at hh
          nlinarith only [hh]
    exact mul_le_mul hfF harg (abs_nonneg _) hF.le
  rw [physical_dilation_radial_identity a.equation_u a.initial_du _ _ _ _ hδ ξ x,
    physical_dilation_radial_identity a.equation_v a.initial_dv _ _ _ _ hδ ξ x]
  change |(p*amplitudeU p (κ*p) L/(κ*p))*(DiskRadialFamily.scalingAlpha p (κ*p)*(κ*p+a.u r)+r*a.du r)|+
    |(p*amplitudeV p (κ*p) L/p)*(DiskRadialFamily.scalingBeta p (κ*p)*(p+a.v r)+r*a.dv r)| ≤ C
  rw [a.equation_u.slope_eq_deriv hr0,a.equation_v.slope_eq_deriv hr0]
  have hU := helper _ (κ*p) (a.u r) (deriv a.u r) _ hAU hAUF hq0.le hα.1.le
  have hV := helper _ p (a.v r) (deriv a.v r) _ hAV hAVF hp0.le hα.2.1.le
  have hcoeff : DiskRadialFamily.scalingAlpha p (κ*p)*(κ*p+|a.u r|)+
      DiskRadialFamily.scalingBeta p (κ*p)*(p+|a.v r|) ≤ B*(k₁+1+K*H) := by
    calc
      _ ≤ (B/p)*(κ*p+p+(|a.u r|+|a.v r|)) := by
        have hu := mul_le_mul_of_nonneg_right hα.2.2.1 (add_nonneg hq0.le (abs_nonneg (a.u r)))
        have hv := mul_le_mul_of_nonneg_right hα.2.2.2 (add_nonneg hp0.le (abs_nonneg (a.v r)))
        nlinarith only [hu,hv]
      _ ≤ (B/p)*((k₁+1+K*H)*p) := mul_le_mul_of_nonneg_left
        (by nlinarith [mul_le_mul_of_nonneg_right hκ.2 hp0.le]) (div_pos hB hp0).le
      _ = _ := by field_simp
  have hh := mul_le_mul_of_nonneg_left (add_le_add hcoeff hslopes) hF.le
  dsimp [C]
  nlinarith only [hU,hV,hh]

end RadialPower.ProjectedLinear
