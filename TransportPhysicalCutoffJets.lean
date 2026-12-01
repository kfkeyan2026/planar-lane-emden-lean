import TransportActualCutoffTailSmooth
import TransportPhysicalInitialTailJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set
open scoped ContDiff
namespace RadialPower.Transport
open ProjectionCell ProjectionTail ProjectionSpatial
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual fixed cutoff boundary data and its initial-parameter derivative
have common spatial jets with the physical exponentially small factor. -/
theorem uniform_physical_cutoff_tail_jets {k₀ k₁ m l u d R M : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hM : 0 ≤ M) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ M → ∀ ξ : Plane,
      let L := p*concentrationRate κ+ell
      let δ := Real.exp (-L)
      let GU := fun y => exteriorCutoff ξ d hd y*((amplitudeU p (κ*p) L/(κ*p))*originalValueTailU (p,(κ,s)) (‖y-ξ‖/δ))
      let GV := fun y => exteriorCutoff ξ d hd y*((amplitudeV p (κ*p) L/p)*originalValueTailV (p,(κ,s)) (‖y-ξ‖/δ))
      let DU := fun y => exteriorCutoff ξ d hd y*((amplitudeU p (κ*p) L/(κ*p))*deriv (fun τ => originalValueTailU (p,(κ,τ)) (‖y-ξ‖/δ)) s)
      let DV := fun y => exteriorCutoff ξ d hd y*((amplitudeV p (κ*p) L/p)*deriv (fun τ => originalValueTailV (p,(κ,τ)) (‖y-ξ‖/δ)) s)
      ContDiff ℝ 3 GU ∧ ContDiff ℝ 3 GV ∧ ContDiff ℝ 2 DU ∧ ContDiff ℝ 2 DV ∧
      (∀ x : Plane, ‖x-ξ‖ ≤ R → ∀ n : ℕ, n ≤ 3 →
        ‖iteratedFDeriv ℝ n GU x‖+‖iteratedFDeriv ℝ n GV x‖ ≤ C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
      (∀ x : Plane, ‖x-ξ‖ ≤ R → ∀ n : ℕ, n ≤ 2 →
        ‖iteratedFDeriv ℝ n DU x‖+‖iteratedFDeriv ℝ n DV x‖ ≤ C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) := by
  obtain ⟨P₀,C₀,hP₀,hC₀,hphysical⟩ := actual_physical_remainder_four_jets
    (R:=R) hJ hk₀ hk hm (show 0 < d/4 by positivity) hM
  obtain ⟨P₁,C₁,_hP₁,hC₁,hinit⟩ := uniform_physical_initial_tail_two_jets
    (R:=R) hJ hk₀ hk hm (show 0 < d/4 by positivity) hM
  obtain ⟨P₂,_C₂,_hP₂,_hC₂,hmixed⟩ := ExpansionParameterInterval.uniform_original_tail_initial_two_jet hJ hk₀ hk hm
  have hlow : 0 < k₀/(2*(1+k₁)) := by have hh := hk₀.trans_le hk; positivity
  obtain ⟨P₃,_hP₃,hscale⟩ := uniform_physical_scale_small (E:=M) hlow (show 0 < d/8 by positivity)
  obtain ⟨K₃,hK₃,hcut₃⟩ := exterior_product_annular_jets 3 d hd R
  obtain ⟨K₂,hK₂,hcut₂⟩ := exterior_product_annular_jets 2 d hd R
  let C := 2*(K₃*C₀+K₂*C₁)
  refine ⟨max P₀ (max P₁ (max P₂ P₃)),C,hP₀.trans_le (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro p κ s ell hp hκ hs hell ξ
  have hp₀ := (le_max_left P₀ (max P₁ (max P₂ P₃))).trans hp
  have hp₁ := (le_max_left P₁ (max P₂ P₃)).trans ((le_max_right _ _).trans hp)
  have hp₂ := (le_max_left P₂ P₃).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hp₃ := (le_max_right P₂ P₃).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  obtain ⟨hp2,hq2,_hst,hfour⟩ := hphysical p κ s ell hp₀ hκ hs hell
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < κ*p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨_,_,_,hdu,hdv,_,_⟩ := hmixed p κ s hp₂ hκ hs
  obtain ⟨_,hlam,_⟩ := concentrationRate_compact_bounds hk₀ hκ
  obtain ⟨hδ,hδd⟩ := hscale p (concentrationRate κ) ell hp₃ hlam hell
  have hδd' : Real.exp (-(p*concentrationRate κ+ell)) < d/4 := by linarith
  let L := p*concentrationRate κ+ell
  let δ := Real.exp (-L)
  let e := (Real.exp (-(p*concentrationRate κ)))^(m-2)/p
  have he : 0 ≤ e := by dsimp [e]; positivity
  let a := globalPowerSolution p (κ*p) s hp1 hq1
  let fU := fun y : Plane => (amplitudeU p (κ*p) L/(κ*p))*originalValueTailU (p,(κ,s)) (‖y-ξ‖/δ)
  let fV := fun y : Plane => (amplitudeV p (κ*p) L/p)*originalValueTailV (p,(κ,s)) (‖y-ξ‖/δ)
  let gU := fun y : Plane => (amplitudeU p (κ*p) L/(κ*p))*deriv (fun τ => originalValueTailU (p,(κ,τ)) (‖y-ξ‖/δ)) s
  let gV := fun y : Plane => (amplitudeV p (κ*p) L/p)*deriv (fun τ => originalValueTailV (p,(κ,τ)) (‖y-ξ‖/δ)) s
  have hsub : Ioi (1:ℝ) ⊆ Ioi (0:ℝ) := by
    intro r hr
    change (1:ℝ) < r at hr
    change (0:ℝ) < r
    linarith
  have hfU : ∀x : Plane,d/4≤‖x-ξ‖ → ContDiffAt ℝ 3 fU x := by
    intro x hx
    exact contDiffAt_const.mul (annular_scaled_radial_contDiff hd hδ hδd'
      (((original_value_tail_contDiff_four hp2 hq2 s).1.of_le (by norm_num)).mono hsub) ξ x hx)
  have hfV : ∀x : Plane,d/4≤‖x-ξ‖ → ContDiffAt ℝ 3 fV x := by
    intro x hx
    exact contDiffAt_const.mul (annular_scaled_radial_contDiff hd hδ hδd'
      (((original_value_tail_contDiff_four hp2 hq2 s).2.of_le (by norm_num)).mono hsub) ξ x hx)
  have hgU : ∀x : Plane,d/4≤‖x-ξ‖ → ContDiffAt ℝ 2 gU x := by
    intro x hx
    exact contDiffAt_const.mul (annular_scaled_radial_contDiff hd hδ hδd' hdu ξ x hx)
  have hgV : ∀x : Plane,d/4≤‖x-ξ‖ → ContDiffAt ℝ 2 gV x := by
    intro x hx
    exact contDiffAt_const.mul (annular_scaled_radial_contDiff hd hδ hδd' hdv ξ x hx)
  have heU : fU=physicalRemainderU a ell ξ := by
    funext y
    dsimp only [fU,physicalRemainderU,logTailRemainder]
    rw [(original_tail_maps_eq_actual p κ s hp1 hq1 (‖y-ξ‖/δ)).1]
  have heV : fV=physicalRemainderV a ell ξ := by
    funext y
    dsimp only [fV,physicalRemainderV,logTailRemainder]
    rw [(original_tail_maps_eq_actual p κ s hp1 hq1 (‖y-ξ‖/δ)).2.1]
  have hfjets (x : Plane) (hx : d/4≤‖x-ξ‖) (hxR : ‖x-ξ‖≤R) (n : ℕ) (hn : n≤3) :
      ‖iteratedFDeriv ℝ n fU x‖+‖iteratedFDeriv ℝ n fV x‖≤C₀*e := by
    have hh := (hfour a ξ x hx hxR).2.2 n (by omega)
    change ‖iteratedFDeriv ℝ n (physicalRemainderU a ell ξ) x‖+
      ‖iteratedFDeriv ℝ n (physicalRemainderV a ell ξ) x‖≤_ at hh
    rw [←heU,←heV] at hh
    convert! hh using 1
    dsimp [e]
    ring
  have hgjets (x : Plane) (hx : d/4≤‖x-ξ‖) (hxR : ‖x-ξ‖≤R) (n : ℕ) (hn : n≤2) :
      ‖iteratedFDeriv ℝ n gU x‖+‖iteratedFDeriv ℝ n gV x‖≤C₁*e := by
    have hh := (hinit p κ s ell hp₁ hκ hs hell ξ x hx hxR).2.2 n hn
    convert! hh using 1
    dsimp [e]
    ring
  have hGU := hcut₃ ξ fU (C₀*e) (mul_nonneg hC₀.le he) hfU (fun x hx hxR n hn =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hfjets x hx hxR n hn))
  have hGV := hcut₃ ξ fV (C₀*e) (mul_nonneg hC₀.le he) hfV (fun x hx hxR n hn =>
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hfjets x hx hxR n hn))
  have hDU := hcut₂ ξ gU (C₁*e) (mul_nonneg hC₁.le he) hgU (fun x hx hxR n hn =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hgjets x hx hxR n hn))
  have hDV := hcut₂ ξ gV (C₁*e) (mul_nonneg hC₁.le he) hgV (fun x hx hxR n hn =>
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hgjets x hx hxR n hn))
  refine ⟨hGU.1,hGV.1,hDU.1,hDV.1,?_,?_⟩
  · intro x hx n hn
    have hh := add_le_add (hGU.2 x hx n hn) (hGV.2 x hx n hn)
    have hc : 2*K₃*C₀ ≤ C := by dsimp [C]; nlinarith [mul_pos hK₂ hC₁]
    have hfinal := mul_le_mul_of_nonneg_right hc he
    change _ ≤ C*((Real.exp (-(p*concentrationRate κ)))^(m-2))/p
    calc
      _ ≤ C*e := by nlinarith
      _ = _ := by dsimp [e]; ring
  · intro x hx n hn
    have hh := add_le_add (hDU.2 x hx n hn) (hDV.2 x hx n hn)
    have hc : 2*K₂*C₁ ≤ C := by dsimp [C]; nlinarith [mul_pos hK₃ hC₀]
    have hfinal := mul_le_mul_of_nonneg_right hc he
    calc
      _ ≤ C*e := by nlinarith
      _ = _ := by dsimp [e]; ring

end RadialPower.Transport
