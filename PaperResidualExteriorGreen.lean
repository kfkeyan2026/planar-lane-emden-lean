import PaperConstructionGreenLift
import PaperConstructionGreenData

/-! Original R56 proof ported to actual C2 Perron construction data.
The inherited R56 authorship and source license are retained. Analytic geometry
upgrades are explicit, and no C4 boundary premise is retained. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Residual
open PlanarPDE.NormalizedBoundary
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual canonical Green function is uniformly bounded on the whole
closed domain away from a compact family of interior poles. Its regular-part
bound comes from the proved continuous map into C(cl Ω), including the boundary. -/
theorem canonical_green_closed_exterior_bound {Ω T : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (hT : IsCompact T) (hTΩ : T ⊆ Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M : ℝ, 0 < M ∧ ∀ ξ ∈ T, ∀ x ∈ closure Ω,
      ρ ≤ ‖x-ξ‖ → |canonicalGreen hΩ hΩb hgraph (x,ξ)| ≤ M := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  obtain ⟨A,hA⟩ := hT.exists_bound_of_continuousOn
    ((regularPartMap_differentiableOn hΩ hΩb hgraph).continuousOn.mono hTΩ)
  let S : Set (Plane × Plane) := (closure Ω ×ˢ T) ∩ {z | ρ ≤ ‖z.1-z.2‖}
  have hS : IsCompact S := (hΩb.isCompact_closure.prod hT).inter_right
    (isClosed_le continuous_const ((continuous_fst.sub continuous_snd).norm))
  have hlog : ContinuousOn (fun z : Plane × Plane => Real.log ‖z.1-z.2‖) S := by
    intro z hz
    exact (((continuous_fst.sub continuous_snd).norm.continuousAt).log
      (ne_of_gt (hρ.trans_le hz.2))).continuousWithinAt
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hlog
  refine ⟨1+|B|/(2*Real.pi)+|A|,by positivity,?_⟩
  intro ξ hξ x hx hd
  have hH : |regularPartJoint hΩ hΩb hgraph (x,ξ)| ≤ |A| := by
    rw [regularPartJoint_eq_map hΩ hΩb hgraph (hTΩ hξ) ⟨x,hx⟩]
    simpa only [Real.norm_eq_abs] using
      (ContinuousMap.norm_coe_le_norm (regularPartMap hΩ hΩb hgraph ξ) ⟨x,hx⟩).trans
        ((hA ξ hξ).trans (le_abs_self A))
  have hL : |Real.log ‖x-ξ‖| ≤ |B| := by
    simpa only [Real.norm_eq_abs] using (hB (x,ξ) ⟨⟨hx,hξ⟩,hd⟩).trans (le_abs_self B)
  have htri := norm_sub_le (-Real.log ‖x-ξ‖/(2*Real.pi))
    (regularPartJoint hΩ hΩb hgraph (x,ξ))
  simp only [Real.norm_eq_abs] at htri
  rw [abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*Real.pi)] at htri
  have hdiv := div_le_div_of_nonneg_right hL (by positivity : 0 ≤ 2*Real.pi)
  dsimp only [canonicalGreen]
  linarith

/-- Compact configurations with the paper's open 4ρ containment give one
common exterior Green bound for every center, even on the original boundary. -/
theorem canonical_green_configuration_exterior_bound {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {K : Set (Fin n → Plane)} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω) :
    ∃ M : ℝ, 0 < M ∧ ∀ ξ ∈ K, ∀ i x, x ∈ closure Ω →
      ρ ≤ ‖x-ξ i‖ → |canonicalGreen hΩ hΩb hgraph (x,ξ i)| ≤ M := by
  let T : Set Plane := ⋃ i : Fin n, (fun ξ : Fin n → Plane => ξ i) '' K
  have hT : IsCompact T := isCompact_iUnion fun i => hK.image (continuous_apply i)
  have hTΩ : T ⊆ Ω := by
    intro x hx
    obtain ⟨i,ξ,hξ,rfl⟩ := mem_iUnion.mp hx
    exact hinside ξ hξ i (mem_ball_self (by positivity))
  obtain ⟨M,hM,hh⟩ := canonical_green_closed_exterior_bound hΩ hΩb hgraph hT hTΩ hρ
  exact ⟨M,hM,fun ξ hξ i x hx hd => hh (ξ i) (mem_iUnion.mpr ⟨i,ξ,hξ,rfl⟩) x hx hd⟩

end PlanarArxiv.Construction
