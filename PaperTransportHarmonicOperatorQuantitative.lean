import PaperTransportQuantitativeHarmonicTransport
import TransportPhysicalHarmonicDatumBound
import PaperTransportHarmonicTraceLifting
import PaperTransportWeakC2Lifting
import ProjectionBoundaryAnnulus

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open ProjectionCell ProjectionSpatial ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual harmonic tails have genuine parameter derivatives, with the
physical exponentially small bound proved from their literal boundary data.
The constants precede all profiles, centres and velocities. -/
theorem uniform_actual_harmonic_operator_C1
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u d M : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀≤k₁) (hm : 2 < m) (hd : 0 < d) (hM : 0≤M) :
    ∃ P C : ℝ, 0<P ∧ 0<C ∧ ∀ p κ s ell : ℝ,
      P≤p → κ∈Icc k₀ k₁ → s∈Icc l u → |ell|≤M →
      ∀ b : Bool, ∀ L σ : ℝ→ℝ, ∀ ξ : ℝ→Plane, ∀ L' σ' : ℝ, ∀ ξ' : Plane,
      L 0=p*concentrationRate κ+ell → σ 0=s →
      HasDerivAt L L' 0 → HasDerivAt σ σ' 0 → HasDerivAt ξ ξ' 0 →
      Metric.ball (ξ 0) d⊆Ω → ∀ H : ℝ→Plane→ℝ,
      (∀ᶠ t in 𝓝 (0:ℝ), ContinuousOn (H t) (closure Ω) ∧ HarmonicOnNhd (H t) Ω ∧
        EqOn (H t) (fun x => selectedTailAmplitude b p κ (L t)*
          selectedOriginalTail b (p,(κ,σ t)) (Real.exp (L t)*‖x-ξ t‖)) (frontier Ω)) →
      ∃ HD : Plane→ℝ, ContDiffOn ℝ 1 HD (closure Ω) ∧
        (∀ x∈closure Ω, HasDerivAt (fun t => H t x) (HD x) 0 ∧
          HasDerivAt (fun t => fderivWithin ℝ (H t) (closure Ω) x)
            (fderivWithin ℝ HD (closure Ω) x) 0) ∧
        (∀ x∈closure Ω, |HD x|+‖fderivWithin ℝ HD (closure Ω) x‖ ≤
          C*(|L'|+‖ξ'‖+|σ'|)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
        (∀ x∈closure Ω, |H 0 x|+‖fderivWithin ℝ (H 0) (closure Ω) x‖ ≤
          C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
        (∀ (X : ℝ→Plane) (w : Plane), HasDerivAt X w 0 → X 0∈Ω →
          HasDerivAt (fun t => H t (X t)) (deriv (fun t => H t (X t)) 0) 0 ∧
          |H 0 (X 0)|+|deriv (fun t => H t (X t)) 0| ≤
            C*(1+|L'|+‖ξ'‖+|σ'|+‖w‖)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
        ∀ (X : ℝ→Plane) (w : Plane), HasDerivAt X w 0 → X 0∈Ω →
          HasDerivAt (fun t => H t (X t))
            (deriv (fun t => H t (X 0)) 0+fderiv ℝ (H 0) (X 0) w) 0 := by
  obtain ⟨P₀,C,hP₀,hC,hquant⟩ := uniform_actual_harmonic_transport_bound hΩ hb hgraph hJ hk₀ hk hm hd hM
  obtain ⟨P₁,C₁,_hP₁,_hC₁,hactual⟩ := uniform_actual_harmonic_tail_parameter hΩ hb hgraph hJ hk₀ hk hm
  have hlo : 0<k₀/(2*(1+k₁)) := by have hh:=hk₀.trans_le hk; positivity
  obtain ⟨P₂,_hP₂,hscale⟩ := uniform_physical_scale_small (E:=M) hlo (show 0<d/8 by positivity)
  refine ⟨max P₀ (max P₁ P₂),C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ s ell hp hκ hs hell b L σ ξ L' σ' ξ' hL0 hs0 hL hσ hξ hball H hH
  have hp₀ := (le_max_left P₀ _).trans hp
  have hp₁ := (le_max_left P₁ _).trans ((le_max_right P₀ _).trans hp)
  have hp₂ := (le_max_right P₁ _).trans ((le_max_right P₀ _).trans hp)
  obtain ⟨_,hlam,_⟩ := concentrationRate_compact_bounds hk₀ hκ
  have hδ : Real.exp (-L 0)<d/4 := by
    have hh := (hscale p (concentrationRate κ) ell hp₂ hlam hell).2
    rw [hL0]
    linarith
  obtain ⟨HD,hFixed,hDsmall,hBase,hMoving⟩ :=
    hquant p κ s ell hp₀ hκ hs hell b L σ ξ L' σ' ξ' hL0 hs0 hL hσ hξ hball H hH
  obtain ⟨HD₀,_hw,_ht,hReg,_hbc,_hbound,hFixed₀,hMoving₀⟩ :=
    hactual p κ s hp₁ hκ hs b L σ ξ L' σ' ξ' d hd hs0 hL hσ hξ hball hδ H hH
  have hEq : EqOn HD HD₀ (closure Ω) := by
    intro x hx
    exact (hFixed x hx).1.unique (hFixed₀ x hx).1
  refine ⟨HD,hReg.congr hEq,hFixed,hDsmall,hBase,hMoving,?_⟩
  intro X w hX hx
  have hh := hMoving₀ X w hX hx
  have hn : closure Ω∈𝓝 (X 0) :=
    mem_of_superset (hΩ.mem_nhds hx) subset_closure
  rw [fderivWithin_of_mem_nhds hn] at hh
  rw [(hFixed₀ (X 0) (subset_closure hx)).1.deriv]
  exact hh

end PlanarArxiv.Construction
