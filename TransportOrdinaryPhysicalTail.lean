import TransportBoundaryRadius
import TransportActualMovingTail
import TransportAmplitudeChain

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.Transport
open ProjectionCell
local notation "V2" => EuclideanSpace ℝ (Fin 2)

/-- The ordinary motion of the actual physical tail retains both the
radius drift and the initial-parameter derivative, with the actual
exponential amplitudes differentiated internally. -/
theorem ExpansionParameterInterval.uniform_ordinary_physical_tail_derivative
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) :
    ∃ P : ℝ,1<P ∧ ∀ p≥P,∀ κ∈Icc k₀ k₁,∀ s∈Icc l u,
    ∀ L σ : ℝ→ℝ,∀ ξ : ℝ→V2,∀ L' σ' : ℝ,∀ v x : V2,
    σ 0=s → HasDerivAt L L' 0 → HasDerivAt σ σ' 0 →
    HasDerivAt ξ v 0 → x≠ξ 0 →
    let r := fun t => Real.exp (L t)*‖x-ξ t‖
    let γ := L'-⟪x-ξ 0,v⟫_ℝ/‖x-ξ 0‖^2
    let Q := (γ*r 0) • (originalRadialTailU (p,(κ,s)) (r 0),
      originalRadialTailV (p,(κ,s)) (r 0)) + σ' •
      deriv (fun τ => (originalValueTailU (p,(κ,τ)) (r 0),
        originalValueTailV (p,(κ,τ)) (r 0))) s
    HasDerivAt (fun t => amplitudeU p (κ*p) (L t)/(κ*p)*
        originalValueTailU (p,(κ,σ t)) (r t))
      (amplitudeU p (κ*p) (L 0)/(κ*p)*
        ((2*(p+1)/(p*(κ*p)-1))*L'*originalValueTailU (p,(κ,s)) (r 0)+Q.1)) 0 ∧
    HasDerivAt (fun t => amplitudeV p (κ*p) (L t)/p*
        originalValueTailV (p,(κ,σ t)) (r t))
      (amplitudeV p (κ*p) (L 0)/p*
        ((2*((κ*p)+1)/(p*(κ*p)-1))*L'*originalValueTailV (p,(κ,s)) (r 0)+Q.2)) 0 := by
  obtain ⟨P,hP,hmove⟩ := ExpansionParameterInterval.uniform_actual_moving_value_tail hJ hk₀
  refine ⟨P,hP,?_⟩
  intro p hp κ hκ s hs L σ ξ L' σ' v x hσ0 hL hσ hξ hx
  dsimp only
  let r := fun t => Real.exp (L t)*‖x-ξ t‖
  let γ := L'-⟪x-ξ 0,v⟫_ℝ/‖x-ξ 0‖^2
  have hr : HasDerivAt r (γ*r 0) 0 :=
    ordinary_boundary_radius_hasDerivAt L ξ L' v x hL hξ hx
  have hr0 : 0<r 0 := mul_pos (Real.exp_pos _) (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hh := hmove p hp κ hκ s hs σ r σ' (γ*r 0) hσ0 hσ hr hr0
  have hu := hh.fst.sub_const (κ*p)
  have hv := hh.snd.sub_const p
  have hc := Matching.physical_cell_amplitude_chain hL hu hv p (κ*p)
  simpa only [add_sub_cancel, hσ0] using hc

end RadialPower.Transport
