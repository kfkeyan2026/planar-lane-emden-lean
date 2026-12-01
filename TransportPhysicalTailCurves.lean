import TransportPhysicalMovingTailBound
import TransportBoundaryRadius

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set InnerProductSpace
namespace RadialPower.Transport
open ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The radial estimate applies to genuine moving spatial points and poles.
The radius derivative and its common bound are proved inside this theorem. -/
theorem uniform_physical_tail_moving_points {k₀ k₁ m l u M ρ V : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hM : 0 ≤ M) (hρ : 0 < ρ) (hV : 0 ≤ V) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ M →
      ∀ L σ : ℝ → ℝ, ∀ ξ X : ℝ → Plane, ∀ dL dσ : ℝ, ∀ v w : Plane,
      ρ ≤ ‖X 0-ξ 0‖ → L 0 = p*concentrationRate κ+ell → σ 0 = s →
      HasDerivAt L dL 0 → HasDerivAt σ dσ 0 → HasDerivAt ξ v 0 → HasDerivAt X w 0 →
      |dL| ≤ V → |dσ| ≤ V → ‖v‖ ≤ V → ‖w‖ ≤ V →
      let U := fun t => amplitudeU p (κ*p) (L t)/(κ*p)*
        originalValueTailU (p,(κ,σ t)) (Real.exp (L t)*‖X t-ξ t‖)
      let W := fun t => amplitudeV p (κ*p) (L t)/p*
        originalValueTailV (p,(κ,σ t)) (Real.exp (L t)*‖X t-ξ t‖)
      HasDerivAt U (deriv U 0) 0 ∧ HasDerivAt W (deriv W 0) 0 ∧
        |U 0|+|W 0|+|deriv U 0|+|deriv W 0| ≤
          C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  let B := V+2*V/ρ+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hVB : V ≤ B := by
    have hh : 0 ≤ 2*V/ρ := by positivity
    dsimp [B]
    linarith
  obtain ⟨P,C,hP,hC,htail⟩ := uniform_physical_moving_tail_bound hJ hk₀ hk hm hM hρ hB
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ s ell hp hκ hs hell L σ ξ X dL dσ v w hdist hL0 hσ0 hL hσ hξ hX hdL hdσ hv hw
  let ctr := fun t => ξ t-X t+X 0
  let r := fun t => Real.exp (L t)*‖X t-ξ t‖
  let γ := dL-⟪X 0-ξ 0,v-w⟫_ℝ/‖X 0-ξ 0‖^2
  have hctr : HasDerivAt ctr (v-w) 0 := (hξ.sub hX).add_const (X 0)
  have hctr0 : ctr 0=ξ 0 := by dsimp [ctr]; abel
  have hne : X 0≠ctr 0 := by
    rw [hctr0]
    exact sub_ne_zero.mp (norm_ne_zero_iff.mp (ne_of_gt (hρ.trans_le hdist)))
  have hd := ordinary_boundary_radius_hasDerivAt L ctr dL (v-w) (X 0) hL hctr hne
  have hdiff (t : ℝ) : X 0-ctr t=X t-ξ t := by dsimp [ctr]; abel
  simp only [hdiff,hctr0] at hd
  have hrad : HasDerivAt r (γ*r 0) 0 := hd
  have hvel : ‖v-w‖ ≤ 2*V := (norm_sub_le v w).trans (by linarith)
  have hg : |γ| ≤ B := by
    have hg' := ordinary_boundary_gamma_bound (X 0) (ξ 0) (v-w) dL ρ (2*V) hρ hdist hvel
    dsimp only [γ,B]
    linarith
  exact htail p κ s ell hp hκ hs hell L σ r ‖X 0-ξ 0‖ dL dσ γ
    hdist hL0 hσ0 rfl hL hσ hrad (hdL.trans hVB) (hdσ.trans hVB) hg

end RadialPower.Transport
