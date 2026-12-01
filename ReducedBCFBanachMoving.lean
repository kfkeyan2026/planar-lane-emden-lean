import ReducedBanachMovingTaylor
import TransportCorrectionOperatorIdentities

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace RadialPower.ReducedC1

theorem bcf_banach_literal_moving_hasDerivAt
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : IsOpen Ω)
    (V : ℝ → closure Ω →ᵇ F) (D : closure Ω →ᵇ F)
    (hV : HasDerivAt V D 0)
    (H : ℝ → E → F) (d : E → F)
    (X : ℝ → E) (v : E)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : E, ∀ hx : x ∈ Ω,
      H t x = V t ⟨x, subset_closure hx⟩)
    (hd : ∀ x : E, ∀ hx : x ∈ Ω,
      d x = D ⟨x, subset_closure hx⟩)
    (hbase : DifferentiableAt ℝ (H 0) (X 0))
    (hD : ContinuousWithinAt d Ω (X 0))
    (hX : HasDerivAt X v 0)
    (hx : X 0 ∈ Ω) :
    HasDerivAt (fun t => H t (X t))
      (d (X 0) + fderiv ℝ (H 0) (X 0) v) 0 := by
  have he0 : ∀ x : E, ∀ hx : x ∈ Ω,
      H 0 x = V 0 ⟨x, subset_closure hx⟩ :=
    he.self_of_nhds
  have hXS : ∀ᶠ t in 𝓝 (0 : ℝ), X t ∈ Ω :=
    hX.continuousAt.eventually (hΩ.mem_nhds hx)
  have hT : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ Ω,
        ‖H t x - H 0 x - t • d x‖ ≤ ε * |t| := by
    intro ε hε
    have hr := (hasDerivAt_iff_isLittleO.mp hV).bound hε
    filter_upwards [hr, he] with t ht hte
    intro x hx'
    have hv :=
      (V t - V 0 - t • D).norm_coe_le_norm
        ⟨x, subset_closure hx'⟩
    calc
      ‖H t x - H 0 x - t • d x‖ =
          ‖(V t - V 0 - t • D) ⟨x, subset_closure hx'⟩‖ := by
        simp only [BoundedContinuousFunction.sub_apply,
          BoundedContinuousFunction.smul_apply,
          hte x hx', he0 x hx', hd x hx']
      _ ≤ ‖V t - V 0 - t • D‖ := hv
      _ ≤ ε * |t| := by
        simpa only [sub_zero, Real.norm_eq_abs] using ht
  exact RadialPower.ReducedEquations.uniform_taylor_moving_evaluation_banach
    Ω H d X v hX hXS hbase hD hT

end RadialPower.ReducedC1
