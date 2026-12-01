import TransportGreenRegularTransport
import PaperTransportGreenCenteredMixed
import PaperConstructionMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
local notation "E" => EuclideanSpace ℝ (Fin 2)

open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge

/-- Actual regular-part transport retains the centered distance uniformly on
compact pole sets, including self interaction on the diagonal. -/
theorem regularPart_centered_transport_bound
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ K, ∀ ξ : E, ball ξ (4*ρ) ⊆ Ω →
    ∀ x ∈ ball ξ (3*ρ), ∀ a b : E, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      let F := regularPartJoint hΩ hb hgraph
      |F (x,q)-F (ξ,q)| ≤ C*‖x-ξ‖ ∧
      HasDerivAt (fun t : ℝ => F (x+t • a,q+t • b)-F (ξ+t • a,q+t • b))
        (fderiv ℝ F (x,q) (a,b)-fderiv ℝ F (ξ,q) (a,b)) 0 ∧
      |fderiv ℝ F (x,q) (a,b)-fderiv ℝ F (ξ,q) (a,b)| ≤ C*‖x-ξ‖ := by
  obtain ⟨C,hC,hbound⟩ := regularPart_compact_centered_mixed_bound hΩ hb hgraph hK hKΩ hρ
  refine ⟨2*C,by positivity,?_⟩
  intro q hq ξ hball x hx a b ha hb'
  let F := regularPartJoint hΩ hb hgraph
  have hqΩ := hKΩ hq
  have hxΩ : x ∈ Ω := hball (ball_subset_ball (by linarith) hx)
  have hξΩ : ξ ∈ Ω := hball (mem_ball_self (by positivity))
  have hd (y : E) (hy : y ∈ Ω) : DifferentiableAt ℝ F (y,q) :=
    (((regularPartJoint_contDiffOn_one hΩ hb hgraph) (y,q) ⟨hy,hqΩ⟩).contDiffAt
      ((hΩ.prod hΩ).mem_nhds ⟨hy,hqΩ⟩)).differentiableAt (by norm_num)
  obtain ⟨hv,hs,hp⟩ := hbound q hq ξ hball x hx
  refine ⟨hv.trans (by nlinarith [norm_nonneg (x-ξ)]),
    (kernel_translation_hasDerivAt (hd x hxΩ) a b).sub
      (kernel_translation_hasDerivAt (hd ξ hξΩ) a b),?_⟩
  rw [joint_derivative_split (hd x hxΩ) a b,joint_derivative_split (hd ξ hξΩ) a b]
  have hsp : |fderiv ℝ (fun y => F (y,q)) x a-fderiv ℝ (fun y => F (y,q)) ξ a| ≤ C*‖x-ξ‖ := by
    have hh := ((fderiv ℝ (fun y => F (y,q)) x-fderiv ℝ (fun y => F (y,q)) ξ).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg a))
    exact hh.trans ((mul_le_mul_of_nonneg_left ha (mul_nonneg hC.le (norm_nonneg _))).trans_eq (mul_one _))
  have hpo : |fderiv ℝ (fun r => F (x,r)) q b-fderiv ℝ (fun r => F (ξ,r)) q b| ≤ C*‖x-ξ‖ :=
    (hp b).trans (by nlinarith [mul_le_mul_of_nonneg_left hb' hC.le,norm_nonneg (x-ξ)])
  have he : fderiv ℝ (fun y => F (y,q)) x a+fderiv ℝ (fun r => F (x,r)) q b-
      (fderiv ℝ (fun y => F (y,q)) ξ a+fderiv ℝ (fun r => F (ξ,r)) q b)=
      (fderiv ℝ (fun y => F (y,q)) x a-fderiv ℝ (fun y => F (y,q)) ξ a)+
      (fderiv ℝ (fun r => F (x,r)) q b-fderiv ℝ (fun r => F (ξ,r)) q b) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith)

end PlanarArxiv.Construction
