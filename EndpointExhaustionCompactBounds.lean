import EndpointExhaustionCompactFamily
import EndpointExhaustionNormalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
namespace RadialPower.ReducedEquations
open Matching ProjectionCell ProjectedLinear Geometric MatchingGreen
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

namespace EndpointCompactConstruction
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x}
  {k₀ k₁ : ℝ} {ξstar : Fin N → E}
  (F : EndpointCompactConstruction hΩ hb hgraph k₀ k₁ ξstar)

theorem scale_uniform (hk₀ : 0 < k₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ, F.P ≤ Q ∧ ∀ p hp, Q ≤ p → ∀ (κ : Icc k₀ k₁) (i : Fin N),
      let ell := (((F.A p hp).d (κ,F.Ξ p hp κ)).z i).1
      |Real.log (1/Real.exp (-(p*concentrationRate κ+ell)))/
        endpointExponent p κ-1/4| < ε := by
  let c : ℝ := k₀/(2*(1+k₁))
  by_cases hi : (Icc k₀ k₁).Nonempty
  · obtain ⟨κ₁,hκ₁⟩ := hi
    have hc : 0 < c := (concentrationRate_compact_bounds hk₀ hκ₁).1
    let Q := max F.P (max 1 (F.H/(4*c*ε)+1))
    refine ⟨Q,le_max_left _ _,?_⟩
    intro p hp hpQ κ i ell
    have hp1 : 1 ≤ p := (le_max_left 1 _).trans ((le_max_right F.P _).trans hpQ)
    have hp0 : 0 < p := zero_lt_one.trans_le hp1
    have hκ : 0 < (κ : ℝ) := hk₀.trans_le κ.property.1
    have hrate : c ≤ concentrationRate κ :=
      (concentrationRate_compact_bounds hk₀ κ.property).2.1
    have hrate0 : 0 < concentrationRate κ := hc.trans_le hrate
    have hell : |ell| ≤ F.H := (((F.A p hp).d (κ,F.Ξ p hp κ)).hz i).1
    rw [endpoint_scale_error hp0 hκ, endpointExponent_eq_four_rate]
    have hlarge : F.H/(4*c*ε) < p := by
      have hh := (le_max_right 1 (F.H/(4*c*ε)+1)).trans
        ((le_max_right F.P _).trans hpQ)
      linarith
    have hH : F.H < p*(4*c*ε) := (div_lt_iff₀ (by positivity)).mp hlarge
    apply (div_lt_iff₀ (by positivity : 0 < 4*p*concentrationRate κ)).mpr
    have hh := mul_le_mul_of_nonneg_left hrate (show 0 ≤ 4*p*ε by positivity)
    nlinarith
  · refine ⟨F.P,le_rfl,?_⟩
    intro p hp hpQ κ
    exact (hi ⟨κ,κ.property⟩).elim

theorem peaks_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ, F.P ≤ Q ∧ ∀ p hp, Q ≤ p → ∀ (κ : Icc k₀ k₁) (i : Fin N),
      let t := (κ,F.Ξ p hp κ)
      ∃ xU xV : E,
        CoreLocalPeak ((F.A p hp).correctedU t) ((F.Ξ p hp κ : Fin N → E) i) F.ρ xU ∧
        CoreLocalPeak ((F.A p hp).correctedV t) ((F.Ξ p hp κ : Fin N → E) i) F.ρ xV ∧
        |(F.A p hp).correctedU t xU-Real.exp (1/(1+(κ : ℝ)))|+
          |(F.A p hp).correctedV t xV-Real.exp ((κ : ℝ)/(1+(κ : ℝ)))| < ε := by
  obtain ⟨Q₀,C,hQ₀,_hC,hbound⟩ := F.peaks.height_rate
  have hlim : Tendsto (fun p : ℝ => C*(1+Real.log p)/p) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using logarithmic_error_scale_tendsto.const_mul C
  obtain ⟨Q₁,hQ₁⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max Q₀ Q₁,hQ₀.trans (le_max_left _ _),?_⟩
  intro p hp hpQ κ i t
  obtain ⟨xU,xV,hU,hV,herr⟩ := hbound p hp ((le_max_left _ _).trans hpQ) κ i
  exact ⟨xU,xV,hU,hV,herr.trans_lt (hQ₁ p ((le_max_right _ _).trans hpQ))⟩

theorem outer_uniform (hk₀ : 0 < k₀) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ Q : ℝ, F.P ≤ Q ∧ ∀ p hp, Q ≤ p → ∀ κ : Icc k₀ k₁,
      let eU := fun x : E => endpointExponent p κ*(F.A p hp).correctedU (κ,F.Ξ p hp κ) x-
        8*Real.pi*Real.exp (1/(1+(κ : ℝ)))*(∑ i,canonicalGreen hΩ hb hgraph (x,ξstar i))
      let eV := fun x : E => endpointExponent p κ*(F.A p hp).correctedV (κ,F.Ξ p hp κ) x-
        8*Real.pi*Real.exp ((κ : ℝ)/(1+(κ : ℝ)))*(∑ i,canonicalGreen hΩ hb hgraph (x,ξstar i))
      ∀ x ∈ closure Ω, (∀ i, r ≤ ‖x-ξstar i‖) →
        ContDiffWithinAt ℝ 1 eU (closure Ω) x ∧ ContDiffWithinAt ℝ 1 eV (closure Ω) x ∧
        ∀ n : ℕ, n ≤ 1 → ‖iteratedFDerivWithin ℝ n eU (closure Ω) x‖+
          ‖iteratedFDerivWithin ℝ n eV (closure Ω) x‖ < ε := by
  obtain ⟨Q,hQ,houter⟩ := F.outer.outer_C1 r hr (ε/2) (by positivity)
  refine ⟨Q,hQ,?_⟩
  intro p hp hpQ κ eU eV x hx hfar
  let f := fun y : E => p*(F.A p hp).correctedU (κ,F.Ξ p hp κ) y-
    ∑ i,canonicalOuterCoefficientU κ*canonicalGreen hΩ hb hgraph (y,ξstar i)
  let g := fun y : E => p*(F.A p hp).correctedV (κ,F.Ξ p hp κ) y-
    ∑ i,canonicalOuterCoefficientV κ*canonicalGreen hΩ hb hgraph (y,ξstar i)
  have hh := houter p hp hpQ κ x hx hfar
  change ContDiffWithinAt ℝ 1 f (closure Ω) x ∧ ContDiffWithinAt ℝ 1 g (closure Ω) x ∧
    ∀ n : ℕ, n ≤ 1 → ‖iteratedFDerivWithin ℝ n f (closure Ω) x‖+
      ‖iteratedFDerivWithin ℝ n g (closure Ω) x‖ < ε/2 at hh
  have hκ : 0 < (κ : ℝ) := hk₀.trans_le κ.property.1
  have hU : eU = fun y => endpointExponentRatio κ*f y := by
    funext y
    simp only [eU,f,endpointExponent,mul_sub,Finset.mul_sum,←mul_assoc,
      (endpoint_outer_normalization hκ).1]
  have hV : eV = fun y => endpointExponentRatio κ*g y := by
    funext y
    simp only [eV,g,endpointExponent,mul_sub,Finset.mul_sum,←mul_assoc,
      (endpoint_outer_normalization hκ).2]
  rw [hU,hV]
  refine ⟨contDiffWithinAt_const.mul hh.1,contDiffWithinAt_const.mul hh.2.1,?_⟩
  intro n hn
  have hn' : (n : ℕ∞ω) ≤ 1 := by exact_mod_cast hn
  have huniq := finite_C4_uniqueDiffOn_closure hΩ hb hgraph
  have hf := iteratedFDerivWithin_const_smul_apply (𝕜 := ℝ)
    (a := endpointExponentRatio κ) (hh.1.of_le hn') huniq hx
  have hg := iteratedFDerivWithin_const_smul_apply (𝕜 := ℝ)
    (a := endpointExponentRatio κ) (hh.2.1.of_le hn') huniq hx
  change ‖iteratedFDerivWithin ℝ n (endpointExponentRatio κ • f) (closure Ω) x‖+
    ‖iteratedFDerivWithin ℝ n (endpointExponentRatio κ • g) (closure Ω) x‖ < ε
  rw [hf,hg,norm_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (endpointExponentRatio_bounds hκ).1,←mul_add]
  have hsum := hh.2.2 n hn
  have hsmall := mul_lt_mul_of_pos_left hsum (endpointExponentRatio_bounds hκ).1
  have hupper := mul_le_mul_of_nonneg_right (endpointExponentRatio_bounds hκ).2
    (show 0 ≤ ε/2 by positivity)
  linarith

end EndpointCompactConstruction
end RadialPower.ReducedEquations
