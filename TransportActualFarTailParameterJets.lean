import TransportMovingCutoffGerm
import TransportPhysicalHarmonicDatumBound
import ProjectionBoundaryAnnulus

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.Transport
open ProjectionSpatial ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The literal far physical finite tail has a true parameter derivative
in its value and ordinary spatial gradient, with a common physical C1 bound. -/
theorem uniform_actual_far_tail_parameter_jets
    {k₀ k₁ m l u d R E : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hm : 2 < m) (hd : 0<d) (hE : 0≤E) :
    ∃ P C : ℝ,0<P ∧ 0<C ∧ ∀ p κ s ell : ℝ,
      P≤p → κ∈Icc k₀ k₁ → s∈Icc l u → |ell|≤E → ∀ b : Bool,
      ∀ L σ : ℝ→ℝ, ∀ ξ : ℝ→Plane, ∀ L' σ' : ℝ, ∀ ξ' : Plane,
      L 0=p*concentrationRate κ+ell → σ 0=s →
      HasDerivAt L L' 0 → HasDerivAt σ σ' 0 → HasDerivAt ξ ξ' 0 →
      ∃ D : Plane→ℝ,ContDiff ℝ 2 D ∧ ∀ x : Plane,d≤‖x-ξ 0‖ → ‖x-ξ 0‖≤R →
        let F := fun t y => selectedTailAmplitude b p κ (L t)*
          selectedOriginalTail b (p,(κ,σ t)) (Real.exp (L t)*‖y-ξ t‖)
        HasDerivAt (fun t => F t x) (D x) 0 ∧
        HasDerivAt (fun t => fderiv ℝ (F t) x) (fderiv ℝ D x) 0 ∧
        |D x|+‖fderiv ℝ D x‖≤C*(|L'|+‖ξ'‖+|σ'|)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P₀,η,hP₀,hη,hparam⟩ := uniform_actual_cutoff_first_jet_parameter hJ hk₀ hk hm
  obtain ⟨P₁,C₁,_hP₁,hC₁,hdatum⟩ := uniform_physical_harmonic_datum_bound (R:=R) hJ hk₀ hk hm hd hE
  have hlo : 0<k₀/(2*(1+k₁)) := by have hh:=hk₀.trans_le hk; positivity
  obtain ⟨P₂,_hP₂,hscale⟩ := uniform_physical_scale_small (E:=E) hlo (show 0<d/8 by positivity)
  refine ⟨max P₀ (max P₁ P₂),2*C₁,hP₀.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ s ell hp hκ hs hell b L σ ξ L' σ' ξ' hL0 hs0 hL hσ hξ
  have hp₀ := (le_max_left P₀ _).trans hp
  have hp₁ := (le_max_left P₁ _).trans ((le_max_right P₀ _).trans hp)
  have hp₂ := (le_max_right P₁ _).trans ((le_max_right P₀ _).trans hp)
  have hp0 : 0<p := hP₀.trans_le hp₀
  have hq0 : 0<κ*p := mul_pos (hk₀.trans_le hκ.1) hp0
  obtain ⟨_,hlam,_⟩ := concentrationRate_compact_bounds hk₀ hκ
  have hδ : Real.exp (-L 0)<d/4 := by
    have hh := (hscale p (concentrationRate κ) ell hp₂ hlam hell).2
    rw [hL0]
    linarith
  let G := fun x => exteriorCutoff (ξ 0) d hd x*(selectedTailAmplitude b p κ (L 0)*
    selectedOriginalTail b (p,(κ,s)) (‖x-ξ 0‖/Real.exp (-L 0)))
  let D := fun x => exteriorCutoff (ξ 0) d hd x*(selectedTailAmplitude b p κ (L 0)*
    deriv (fun τ => selectedOriginalTail b (p,(κ,τ)) (‖x-ξ 0‖/Real.exp (-L 0))) s)
  let V := fun x => (selectedTailLogSlope b p κ*L')*G x+
    fderiv ℝ G x (L' • (x-ξ 0)-ξ')+σ'*D x
  have hh := hparam p κ s hp₀ hκ hs b L σ ξ L' σ' ξ' d hd hs0 hL hσ hξ hδ
  change ContDiff ℝ 2 V ∧ _ at hh
  refine ⟨V,hh.1,?_⟩
  intro x hx hR
  have hA0 : selectedTailAmplitude b p κ (L 0)≠0 := by
    cases b <;> dsimp [selectedTailAmplitude]
    · exact (div_pos (Real.exp_pos _) hp0).ne'
    · exact (div_pos (Real.exp_pos _) hq0).ne'
  have he := selectedMovingCutoff_eventuallyEq b p κ s d η hd hη L σ ξ
    hL.continuousAt hσ.continuousAt hξ.continuousAt hs0 hA0 x hx
  have hevalue := he.mono (fun _ ht => ht.self_of_nhds)
  have hegradient := he.mono (fun _ ht => ht.fderiv_eq (𝕜:=ℝ))
  refine ⟨((hh.2 x).1.congr_of_eventuallyEq (Filter.EventuallyEq.symm hevalue)),
    ((hh.2 x).2.congr_of_eventuallyEq (Filter.EventuallyEq.symm hegradient)),?_⟩
  have hjet (j : ℕ) (hj : j≤2) : ‖iteratedFDeriv ℝ j V x‖≤
      C₁*(|L'|+‖ξ'‖+|σ'|)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
    simpa only [V,G,D,hL0] using hdatum p κ s ell hp₁ hκ hs hell b (ξ 0) L' σ' ξ' x hR j hj
  have h0 := hjet 0 (by norm_num)
  have h1 := hjet 1 (by norm_num)
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h0
  rw [norm_iteratedFDeriv_one] at h1
  have hbnd := add_le_add h0 h1
  have heq : C₁*(|L'|+‖ξ'‖+|σ'|)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p+
      C₁*(|L'|+‖ξ'‖+|σ'|)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p =
      2*C₁*(|L'|+‖ξ'‖+|σ'|)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by ring
  exact hbnd.trans_eq heq

end RadialPower.Transport
