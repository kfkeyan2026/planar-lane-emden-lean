import IndividualPeaksFiniteFlux
import LinearPhysicalTranslationIdentity
import NonlinearBackgroundLocalJets
import ResidualAmplitudeLower

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric RadialShooting
namespace RadialPower.IndividualPeaks
open LinearInverse ProjectionCell Residual Geometric Matching MatchingGreen
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The true physical derivative in the displacement direction is the
actual finite radial flux multiplied by the physical amplitude. -/
theorem physical_radial_displacement_derivative {w dw f : ℝ → ℝ}
    (eqn : RegularEquation w dw f) (hd0 : dw 0 = 0)
    (A q : ℝ) {δ : ℝ} (hδ : 0 < δ) (ξ x : Plane) :
    fderiv ℝ (physicalRadialComponent A q δ ξ w) x (x-ξ) =
      (A/q) * (δ⁻¹*‖x-ξ‖) * dw (δ⁻¹*‖x-ξ‖) := by
  let y : Plane := δ⁻¹ • (x-ξ)
  have he : ξ+δ • y=x := by
    simp only [y,smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]
    abel
  have hy : δ • y=x-ξ := by
    simp only [y,smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]
  have hn : ‖y‖=δ⁻¹*‖x-ξ‖ := by
    simp only [y,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hδ]
  have h := physical_translation_identity eqn hd0 1 A q hδ ξ y y
  rw [he,one_mul,one_mul,
    (radial_hasFDerivAt eqn.derivative hd0 y).fderiv] at h
  have hr : radialDerivative dw y y = ‖y‖*dw ‖y‖ := by
    by_cases h0 : y=0
    · simp [h0,radialDerivative]
    · simp only [radialDerivative,smul_apply,smul_eq_mul,innerSL_apply_apply,
        real_inner_self_eq_norm_sq]
      field_simp
  rw [hr,hn] at h
  calc
    fderiv ℝ (physicalRadialComponent A q δ ξ w) x (x-ξ) =
      δ*fderiv ℝ (physicalRadialComponent A q δ ξ w) x y := by rw [←hy,map_smul,smul_eq_mul]
    _ = A/q*((δ⁻¹*‖x-ξ‖)*dw (δ⁻¹*‖x-ξ‖)) := h
    _ = _ := by ring

/-- Common strict negative radial derivative for the actual matched cells
outside a fixed rescaled ball. It is derived from finite flux and actual
amplitude lower bounds; no spatial derivative estimate is an input. -/
theorem uniform_actual_cell_radial_flux {N : ℕ} {Ω : Set Plane}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x}
    {k₀ k₁ m l u ρ H Cg Cr : ℝ} {K : Set (Fin N→Plane)}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 0 < m) (hH : 0 ≤ H) :
    ∃R c P : ℝ,1 ≤ R ∧ 0 < c ∧ 0 < P ∧
      ∀d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      P ≤ d.p → ∀i x,
      R*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)) ≤ ‖x-d.ξ i‖ →
      fderiv ℝ (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i) x (x-d.ξ i) ≤ -c/d.p ∧
      fderiv ℝ (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i) x (x-d.ξ i) ≤ -c/d.p := by
  obtain ⟨R,Pf,hR,hPf,hflux⟩ := uniform_finite_profile_flux hJ hk₀
  obtain ⟨Ps,hPs,hshift⟩ := hJ.uniform_shift hk₀ hk hH
  let b := Real.exp (-(2*H+2/k₀+2*k₁+1))
  have hbpos : 0 < b := Real.exp_pos _
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  let c := b*m/(1+k₁)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨R,c,Pf+Ps+2+2/k₀,hR,hc,by positivity,?_⟩
  intro d hp i x hx
  have hp0 : 0 < d.p := zero_lt_one.trans d.hp
  have hpF : Pf ≤ d.p := by linarith [show 0 < 2/k₀ by positivity]
  have hpS : Ps ≤ d.p := by linarith [show 0 < 2/k₀ by positivity]
  have hp2 : 2 ≤ d.p := by linarith [show 0 < 2/k₀ by positivity]
  have hpQ : 2/k₀ ≤ d.p := by linarith
  have hκ : 0 < d.κ := hk₀.trans_le d.hκ.1
  have hq2 : 2 ≤ d.κ*d.p := by
    have h := (div_le_iff₀ hk₀).mp hpQ
    nlinarith [mul_le_mul_of_nonneg_right d.hκ.1 hp0.le]
  let L := d.p*concentrationRate d.κ+(d.z i).1
  let δ := Real.exp (-L)
  have hδ : 0 < δ := Real.exp_pos _
  let r := δ⁻¹*‖x-d.ξ i‖
  have hr : R ≤ r := by
    have hh : R*δ ≤ ‖x-d.ξ i‖ := hx
    dsimp [r]
    rw [mul_comm,←div_eq_mul_inv]
    exact (le_div_iff₀ hδ).mpr hh
  have hs := hshift d.p d.κ (d.z i).2 hpS d.hκ (d.hz i).2
  have hf := (hflux d.p d.κ _ hpF d.hκ hs).2.2
    (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq) r hr
  have hab := (uniform_compact_amplitude_lower k₀ k₁ H hk₀ hk hH).2
    d.p d.κ (concentrationRate d.κ) (d.z i).1 hp2 hq2 d.hκ
    (by unfold concentrationRate; positivity) (d.hz i).1
  change b ≤ amplitudeU d.p (d.κ*d.p) L ∧ b ≤ amplitudeV d.p (d.κ*d.p) L at hab
  have hcu : c ≤ amplitudeU d.p (d.κ*d.p) L*m/d.κ := by
    have hh : b*m/(1+k₁) ≤ b*m/d.κ := div_le_div_of_nonneg_left
      (by positivity) hκ (by linarith [d.hκ.2])
    exact hh.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab.1 hm.le) hκ.le)
  have hcv : c ≤ amplitudeV d.p (d.κ*d.p) L*m := by
    have hh : b*m/(1+k₁) ≤ b*m := div_le_self (by positivity) (by linarith)
    exact hh.trans (mul_le_mul_of_nonneg_right hab.2 hm.le)
  have hu := physical_radial_displacement_derivative
    (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq).equation_u
    (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq).initial_du
    (amplitudeU d.p (d.κ*d.p) L) (d.κ*d.p) hδ (d.ξ i) x
  have hv := physical_radial_displacement_derivative
    (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq).equation_v
    (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq).initial_dv
    (amplitudeV d.p (d.κ*d.p) L) d.p hδ (d.ξ i) x
  change fderiv ℝ (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i) x (x-d.ξ i)=
    (amplitudeU d.p (d.κ*d.p) L/(d.κ*d.p))*r*(matchedProfile d.p d.κ (d.z i).2 d.hp d.hq).du r at hu
  change fderiv ℝ (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i) x (x-d.ξ i)=
    (amplitudeV d.p (d.κ*d.p) L/d.p)*r*(matchedProfile d.p d.κ (d.z i).2 d.hp d.hq).dv r at hv
  rw [hu,hv]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left (le_of_lt hf.1)
      (show 0 ≤ amplitudeU d.p (d.κ*d.p) L/(d.κ*d.p) by
        apply div_nonneg; exact hbpos.le.trans hab.1; positivity)
    have he : (amplitudeU d.p (d.κ*d.p) L/(d.κ*d.p))*m=
      (amplitudeU d.p (d.κ*d.p) L*m/d.κ)/d.p := by ring
    have hc' := div_le_div_of_nonneg_right hcu hp0.le
    rw [←he] at hc'
    convert neg_le_neg (hc'.trans hmul) using 1 <;> first | rfl | ring
  · have hmul := mul_le_mul_of_nonneg_left (le_of_lt hf.2)
      (show 0 ≤ amplitudeV d.p (d.κ*d.p) L/d.p by
        exact div_nonneg (hbpos.le.trans hab.2) hp0.le)
    have hc' := div_le_div_of_nonneg_right hcv hp0.le
    have he : (amplitudeV d.p (d.κ*d.p) L/d.p)*m=
      amplitudeV d.p (d.κ*d.p) L*m/d.p := by ring
    rw [←he] at hc'
    convert neg_le_neg (hc'.trans hmul) using 1 <;> first | rfl | ring

end RadialPower.IndividualPeaks
