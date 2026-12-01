import PaperTransportGreenPoleRepresentative
import TransportHarmonicCentered

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport PlanarPDE.NormalizedBoundary
open ProjectionBoundaryRegularity.ClassicalBridge Transport
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem regularPartJoint_pole_derivative_eq
    {Ω : Set E} [CompactSpace (closure Ω)]
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {q x : E} (hq : q ∈ Ω) (hx : x ∈ closure Ω) (v : E) :
    fderiv ℝ (fun r => regularPartJoint hΩ hb hgraph (x,r)) q v =
      (fderiv ℝ (regularPartMap hΩ hb hgraph) q v) ⟨x,hx⟩ := by
  have hc := ((regularPartMap_contDiffOn_one hΩ hb hgraph) q hq).contDiffAt (hΩ.mem_nhds hq)
  have he : (fun r => regularPartJoint hΩ hb hgraph (x,r)) =ᶠ[𝓝 q]
      (fun r => regularPartMap hΩ hb hgraph r ⟨x,hx⟩) := by
    filter_upwards [hΩ.mem_nhds hq] with r hr
    exact regularPartJoint_eq_map hΩ hb hgraph hr ⟨x,hx⟩
  have hd := ((ContinuousMap.evalCLM ℝ (⟨x,hx⟩ : closure Ω)).hasFDerivAt.comp q
    (hc.differentiableAt (by norm_num)).hasFDerivAt).congr_of_eventuallyEq he
  rw [hd.fderiv]
  rfl

/-- Genuine centered mixed spatial/pole bounds for the canonical regular part.
The pole derivative is identified with a true harmonic representative, then
interior harmonic estimates supply its spatial Lipschitz bound. -/
theorem regularPart_compact_centered_mixed_bound
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ K, ∀ ξ : E, ball ξ (4*ρ) ⊆ Ω →
    ∀ x ∈ ball ξ (3*ρ),
      |regularPartJoint hΩ hb hgraph (x,q)-regularPartJoint hΩ hb hgraph (ξ,q)| ≤ C*‖x-ξ‖ ∧
      ‖fderiv ℝ (fun y => regularPartJoint hΩ hb hgraph (y,q)) x-
        fderiv ℝ (fun y => regularPartJoint hΩ hb hgraph (y,q)) ξ‖ ≤ C*‖x-ξ‖ ∧
      ∀ v : E,
      |fderiv ℝ (fun r => regularPartJoint hΩ hb hgraph (x,r)) q v-
        fderiv ℝ (fun r => regularPartJoint hΩ hb hgraph (ξ,r)) q v| ≤ C*‖v‖*‖x-ξ‖ := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨M,hM,hmap⟩ := regularPartMap_compact_value_derivative_bound hΩ hb hgraph hK hKΩ
  obtain ⟨D,hD,hcenter⟩ := harmonic_centered_interior_bound hρ
  refine ⟨D*M,mul_pos hD hM,?_⟩
  intro q hq ξ hball x hx
  have hqΩ := hKΩ hq
  have hξΩ : ξ ∈ Ω := hball (mem_ball_self (by positivity))
  have hxΩ : x ∈ Ω := hball (ball_subset_ball (by linarith) hx)
  let H := fun y => regularPartJoint hΩ hb hgraph (y,q)
  have heH : H=greenRegularPart hΩ hb hgraph q hqΩ :=
    funext (regularPartJoint_eq_greenRegularPart hΩ hb hgraph hqΩ)
  have hHH : HarmonicOnNhd H Ω := by rw [heH]; exact (greenRegularPart_spec hΩ hb hgraph q hqΩ).2.1
  have hHb : ∀ y ∈ Ω, |H y| ≤ M := by
    intro y hy
    change |regularPartJoint hΩ hb hgraph (y,q)| ≤ M
    rw [regularPartJoint_eq_map hΩ hb hgraph hqΩ ⟨y,subset_closure hy⟩]
    exact (ContinuousMap.norm_coe_le_norm (regularPartMap hΩ hb hgraph q)
      ⟨y,subset_closure hy⟩).trans (hmap q hq).1
  have hH := hcenter Ω ξ H M hM.le hball hHH hHb x hx
  refine ⟨hH.2.2.1,hH.2.2.2,?_⟩
  intro v
  obtain ⟨J,_hJ2,hJH,hJeq⟩ := regularPartMap_derivative_harmonic_representative hΩ hb hgraph hqΩ v
  have hJb : ∀ y ∈ Ω, |J y| ≤ M*‖v‖ := by
    intro y hy
    rw [hJeq ⟨y,subset_closure hy⟩]
    exact (ContinuousMap.norm_coe_le_norm (fderiv ℝ (regularPartMap hΩ hb hgraph) q v)
      ⟨y,subset_closure hy⟩).trans
      (((fderiv ℝ (regularPartMap hΩ hb hgraph) q).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hmap q hq).2 (norm_nonneg v)))
  have hJ := (hcenter Ω ξ J (M*‖v‖) (mul_nonneg hM.le (norm_nonneg v)) hball hJH hJb x hx).2.2.1
  rw [regularPartJoint_pole_derivative_eq hΩ hb hgraph hqΩ (subset_closure hxΩ),
    regularPartJoint_pole_derivative_eq hΩ hb hgraph hqΩ (subset_closure hξΩ)]
  rw [←hJeq ⟨x,subset_closure hxΩ⟩,←hJeq ⟨ξ,subset_closure hξΩ⟩]
  simpa only [mul_assoc] using hJ

end PlanarArxiv.Construction
