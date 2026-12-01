import PaperRadialEnergyIntegral
import LinearMatchedMassLimits
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open RadialPower RadialShooting PlanarRadial RadialPower.Geometric RadialPower.Matching

theorem radialEnergy_eq_of_unique {p q s:ℝ}(hp:1<p)(hq:1<q)
    (a b:PowerSolution p q s):radialEnergy a=radialEnergy b:=by
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>congrArg (normalizedEnergySource q)
    (power_solution_unique hp hq a b ‖y‖ (norm_nonneg y)).1

theorem massB_eq_of_unique {p q s:ℝ}(hp:1<p)(hq:1<q)
    (a b:PowerSolution p q s):massB a=massB b:=by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [(power_solution_unique hp hq a b r hr.le).1]

/-- The original finite-exponent energy differs from the canonical mass by
O(1/p), uniformly for bounded shifted shape parameters. -/
theorem uniform_radial_energy_matched_rate {k₀ k₁ m l u E:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)(hk₀:0<k₀)
    (hk:k₀≤k₁)(hm:2 < m)(hE:0≤E):
    ∃P C:ℝ,0<P ∧0<C ∧∀p≥P,∀κ∈Icc k₀ k₁,∀t,|t|≤E→
      ∀hp:1<p,∀hq:1<κ*p,
      ∀a:PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t/p),
      Integrable (fun y:PlanarPDE.Plane=>normalizedEnergySource (κ*p) (a.u ‖y‖)) ∧
      |radialEnergy a-2*Real.pi*radialB κ|≤C/p:=by
  obtain ⟨P₁,C,hP₁,hC,henergy⟩:=uniform_radial_energy_source_rate hJ hk₀ hm
  obtain ⟨P₂,D,_hP₂,hD,hmass⟩:=ProjectedLinear.actual_matched_masses_uniform_error hJ hk₀ hk hE
  obtain ⟨P₃,_hP₃,hshift⟩:=hJ.uniform_shift hk₀ hk hE
  refine ⟨max P₁ (max P₂ P₃),C+2*Real.pi*D,
    hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p hp κ hκ t ht hp1 hq1 a
  have hp₂:P₂≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₃:P₃≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have hs:=hshift p κ t hp₃ hκ ht
  obtain ⟨hi,he⟩:=henergy p ((le_max_left _ _).trans hp) κ hκ _ hs a
  have hmass':|massB a-radialB κ|≤D/p:=by
    rw [massB_eq_of_unique hp1 hq1 a (matchedProfile p κ t hp1 hq1)]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hmass p κ t hp₂ hκ ht hp1 hq1)
  refine ⟨hi,?_⟩
  calc
    _≤|radialEnergy a-2*Real.pi*massB a|+|2*Real.pi*massB a-2*Real.pi*radialB κ|:=
      abs_sub_le _ _ _
    _≤C/p+(2*Real.pi)*(D/p):=by
      apply add_le_add he
      rw [←mul_sub,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
      exact mul_le_mul_of_nonneg_left hmass' (by positivity)
    _=(C+2*Real.pi*D)/p:=by ring

/-- The same estimate with the actual initial value, without a chosen radial family. -/
theorem uniform_radial_energy_actual_rate {k₀ k₁ m l u E:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)(hk₀:0<k₀)
    (hk:k₀≤k₁)(hm:2 < m)(hE:0≤E):
    ∃P C:ℝ,0<P ∧0<C ∧∀p≥P,∀κ∈Icc k₀ k₁,∀s,
      |p*(s-massRatioParameter globalSolution κ)|≤E→
      ∀hp:1<p,∀hq:1<κ*p,∀a:PowerSolution p (κ*p) s,
      Integrable (fun y:PlanarPDE.Plane=>normalizedEnergySource (κ*p) (a.u ‖y‖)) ∧
      |radialEnergy a-2*Real.pi*radialB κ|≤C/p:=by
  obtain ⟨P,C,hP,hC,hbound⟩:=uniform_radial_energy_matched_rate hJ hk₀ hk hm hE
  refine ⟨P,C,hP,hC,?_⟩
  intro p hp κ hκ s hs hp1 hq1 a
  have he:massRatioParameter globalSolution κ+
      (p*(s-massRatioParameter globalSolution κ))/p=s:=by
    field_simp [(zero_lt_one.trans hp1).ne']
    ring
  have hh:=hbound p hp κ hκ (p*(s-massRatioParameter globalSolution κ)) hs hp1 hq1
  rw [he] at hh
  exact hh a

theorem uniform_radial_energy_shape_actual {k₀ k₁ m l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)(hk₀:0<k₀)(hm:2 < m):
    ∃P C:ℝ,0<P ∧0<C ∧∀p≥P,∀κ∈Icc k₀ k₁,∀s∈Icc l u,∀t∈Icc l u,
      ∀a:PowerSolution p (κ*p) s,∀b:PowerSolution p (κ*p) t,
      |radialEnergy a-radialEnergy b|≤C*|s-t|:=by
  obtain ⟨P₁,C,hP₁,hC,hshape⟩:=uniform_radial_energy_shape_lipschitz hJ hk₀ hm
  obtain ⟨P₂,B,K,_hP₂,_hB,_hK,hbounds⟩:=hJ.uniform_bounds hk₀ hm
  refine ⟨max P₁ P₂,C,hP₁.trans_le (le_max_left _ _),hC,?_⟩
  intro p hp κ hκ s hs t ht a b
  have H:=hbounds p κ s ((le_max_right _ _).trans hp) hκ hs
  let pf:=fun z=>globalPowerSolution p (κ*p) z H.1 H.2.1
  rw [radialEnergy_eq_of_unique H.1 H.2.1 a (pf s),
    radialEnergy_eq_of_unique H.1 H.2.1 b (pf t)]
  exact hshape p ((le_max_left _ _).trans hp) κ hκ pf s hs t ht

theorem scaled_radial_energy_shape_difference_tendsto_zero {k₀ k₁ m l u C D:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)(hk₀:0<k₀)(hm:2 < m)
    (_hC:0≤C)(hD:0≤D) {p κ s t w:ℕ→ℝ}
    (hp:Tendsto p atTop atTop)
    (hκ:∀ᶠn in atTop,κ n∈Icc k₀ k₁)
    (hs:∀ᶠn in atTop,s n∈Icc l u)(ht:∀ᶠn in atTop,t n∈Icc l u)
    (hst:∀ᶠn in atTop,|s n-t n|≤C/(p n)^2)
    (hw:∀ᶠn in atTop,|w n|≤D*p n)
    (a:∀n,PowerSolution (p n) (κ n*p n) (s n))
    (b:∀n,PowerSolution (p n) (κ n*p n) (t n)):
    Tendsto (fun n=>w n*(radialEnergy (a n)-radialEnergy (b n))) atTop (𝓝 0):=by
  obtain ⟨P,L,hP,hL,hshape⟩:=uniform_radial_energy_shape_actual hJ hk₀ hm
  have hbound:∀ᶠn in atTop,
      ‖w n*(radialEnergy (a n)-radialEnergy (b n))‖≤(D*L*C)/p n:=by
    filter_upwards [hp.eventually (eventually_ge_atTop P),hκ,hs,ht,hst,hw]
      with n hn hκn hsn htn hstn hwn
    have hp0:0<p n:=hP.trans_le hn
    rw [Real.norm_eq_abs,abs_mul]
    calc
      _≤(D*p n)*(L*|s n-t n|):=mul_le_mul hwn
        (hshape (p n) hn (κ n) hκn (s n) hsn (t n) htn (a n) (b n))
        (abs_nonneg _) (by positivity)
      _≤(D*p n)*(L*(C/(p n)^2)):=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hstn hL.le) (by positivity)
      _=(D*L*C)/p n:=by field_simp
  have hlim:Tendsto (fun n=>(D*L*C)/p n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hp).const_mul (D*L*C)
  exact squeeze_zero_norm' hbound hlim

theorem radial_energy_actual_tendsto {k₀ k₁ m l u E κ₀:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)(hk₀:0<k₀)
    (hk:k₀≤k₁)(hm:2 < m)(hE:0≤E)(hκ₀:0<κ₀)
    {p κ s:ℕ→ℝ}(hp:Tendsto p atTop atTop)(hκ:Tendsto κ atTop (𝓝 κ₀))
    (hκI:∀ᶠn in atTop,κ n∈Icc k₀ k₁)
    (hs:∀ᶠn in atTop,|p n*(s n-massRatioParameter globalSolution (κ n))|≤E)
    (hp1:∀n,1<p n)(hq1:∀n,1<κ n*p n)
    (a:∀n,PowerSolution (p n) (κ n*p n) (s n)):
    Tendsto (fun n=>radialEnergy (a n)) atTop (𝓝 (2*Real.pi*radialB κ₀)) ∧
      0<2*Real.pi*radialB κ₀:=by
  obtain ⟨P,C,_hP,_hC,hrate⟩:=uniform_radial_energy_actual_rate hJ hk₀ hk hm hE
  have hlim:Tendsto (fun n=>C/p n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp hp).const_mul C
  have he:Tendsto (fun n=>radialEnergy (a n)-2*Real.pi*radialB (κ n)) atTop (𝓝 0):=by
    apply squeeze_zero_norm' (a:=fun n=>C/p n) ?_ hlim
    filter_upwards [hp.eventually (eventually_ge_atTop P),hκI,hs] with n hn hκn hsn
    simpa only [Real.norm_eq_abs] using
      (hrate (p n) hn (κ n) hκn (s n) hsn (hp1 n) (hq1 n) (a n)).2
  have hbase:Tendsto (fun n=>2*Real.pi*radialB (κ n)) atTop
      (𝓝 (2*Real.pi*radialB κ₀)):=by
    have hh:Tendsto (fun n=>2*Real.pi*(2*(1+1/κ n))) atTop
        (𝓝 (2*Real.pi*(2*(1+1/κ₀)))):=
      ((tendsto_const_nhds.add (tendsto_const_nhds.div hκ hκ₀.ne')).const_mul 2).const_mul _
    rw [(ProjectedLinear.canonical_masses_closed_form hκ₀).2]
    apply hh.congr'
    filter_upwards [hκI] with n hn
    rw [(ProjectedLinear.canonical_masses_closed_form (hk₀.trans_le hn.1)).2]
  refine ⟨?_,?_⟩
  · simpa only [sub_add_cancel,zero_add] using he.add hbase
  · rw [(ProjectedLinear.canonical_masses_closed_form hκ₀).2]
    positivity

end PlanarArxiv.Multicore
