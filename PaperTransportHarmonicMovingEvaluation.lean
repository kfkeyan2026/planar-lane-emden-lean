import PaperTransportHarmonicUniformTaylor
import TransportUniformMovingEvaluation

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open ProjectionWeak SignedGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Moving spatial evaluation of the same harmonic family follows from
the uniform Taylor estimate, without postulating joint differentiability. -/
theorem harmonic_family_moving_hasDerivAt
    {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (F:ℝ→E→ℝ) (D:E→ℝ) (H:ℝ→E→ℝ) (HD:E→ℝ)
    (hF:∀t,ContDiff ℝ 2 (F t)) (hD:ContDiff ℝ 2 D)
    (hlocal:∀ᶠ t in 𝓝 (0:ℝ),IsWeakHarmonic Ω (H t) ∧
      DeGiorgi.MemH01 (fun x=>H t x-F t x) Ω ∧ ContDiffOn ℝ 1 (H t) (closure Ω))
    (hDw:IsWeakHarmonic Ω HD) (hDt:DeGiorgi.MemH01 (fun x=>HD x-D x) Ω)
    (hDc:ContinuousOn HD (closure Ω))
    (hT:∀ε:ℝ,0 < ε → ∀ᶠ t in 𝓝 (0:ℝ),∀x∈closure Ω,∀n:ℕ,n≤2 →
      ‖iteratedFDeriv ℝ n (fun y=>F t y-F 0 y-t*D y) x‖≤ε*|t|)
    (X:ℝ→E) (v:E) (hX:HasDerivAt X v 0) (hx:X 0∈Ω) :
    HasDerivAt (fun t=>H t (X t))
      (HD (X 0)+fderivWithin ℝ (H 0) (closure Ω) (X 0) v) 0 := by
  have hzero := hlocal.self_of_nhds
  have hn : closure Ω∈𝓝 (X 0) := mem_of_superset (hΩ.mem_nhds hx) subset_closure
  have hH0 : DifferentiableAt ℝ (H 0) (X 0) :=
    (hzero.2.2.differentiableOn (by norm_num) (X 0) (subset_closure hx)).differentiableAt hn
  have hXS : ∀ᶠ t in 𝓝 (0:ℝ),X t∈closure Ω := hX.continuousAt.eventually hn
  have hlocalc : ∀ᶠ t in 𝓝 (0:ℝ),IsWeakHarmonic Ω (H t) ∧
      DeGiorgi.MemH01 (fun x=>H t x-F t x) Ω ∧ ContinuousOn (H t) (closure Ω) :=
    hlocal.mono (fun t ht=>⟨ht.1,ht.2.1,ht.2.2.continuousOn⟩)
  have hu := harmonic_family_uniform_value_taylor hΩ hb hgraph F D H HD hF hD hlocalc hDw hDt hDc hT
  rw [fderivWithin_of_mem_nhds hn]
  exact uniform_taylor_moving_evaluation (closure Ω) H HD X v hX hXS hH0
    (hDc (X 0) (subset_closure hx)) hu

end PlanarArxiv.Construction
