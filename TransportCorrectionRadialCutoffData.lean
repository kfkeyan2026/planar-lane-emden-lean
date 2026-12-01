import TransportCorrectionWeakCommutator

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.TransportCorrection
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem radial_transport_cutoff_data {Ω : Set E} {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : E) (hinside : ball ξ (4*ρ)⊆Ω) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hone : ∀r,0 ≤ r → r ≤ 13*ρ/4 → ζ r=1)
    (hcut : ∀r,7*ρ/2 ≤ r → ζ r=0) :
    ContDiff ℝ ∞ (fun x:E => ζ ‖x-ξ‖) ∧
      HasCompactSupport (fun x:E => ζ ‖x-ξ‖) ∧ tsupport (fun x:E => ζ ‖x-ξ‖)⊆Ω := by
  let χ : E → ℝ := fun x => ζ ‖x-ξ‖
  have hχ : ContDiff ℝ ∞ χ :=
    (transport_radial_cutoff_smooth hρ hζ hone).comp (contDiff_id.sub contDiff_const)
  have hs : tsupport χ ⊆ closedBall ξ (7*ρ/2) := by
    apply closure_minimal ?_ isClosed_closedBall
    intro x hx
    by_contra hn
    have hd : 7*ρ/2 < ‖x-ξ‖ := by simpa only [mem_closedBall,dist_eq_norm,not_le] using hn
    exact hx (hcut _ hd.le)
  refine ⟨hχ,(isCompact_closedBall ξ (7*ρ/2)).of_isClosed_subset (isClosed_tsupport χ) hs,?_⟩
  intro x hx
  apply hinside
  have hd : ‖x-ξ‖ ≤ 7*ρ/2 := by simpa only [mem_closedBall,dist_eq_norm] using hs hx
  rw [mem_ball,dist_eq_norm]
  linarith

end RadialPower.TransportCorrection
