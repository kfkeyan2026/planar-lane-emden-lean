import ReducedC1ActualForceDifferentialErrorIntegrated
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import ReducedForcePointwiseJoint
import ReducedC1ForceOperatorError
import PaperReducedCanonicalStressPointwiseIntegrated
import ReducedC1ConfigurationNorm
import ReducedCanonicalOuterCoefficientBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedC1 RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction

theorem angle_parameter_jet_continuity {X Y:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F:X×ℝ→Y) (x:X) (hF:∀θ,ContDiffAt ℝ 1 F (x,θ)) :
    Continuous (fun θ=>F (x,θ)) ∧
      Continuous (fun θ=>movingParameterDerivative F (x,θ)) := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro θ
    exact (hF θ).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  · apply continuous_iff_continuousAt.mpr
    intro θ
    exact (((hF θ).continuousAt_fderiv (by norm_num)).clm_comp continuousAt_const).comp
      (continuousAt_const.prodMk continuousAt_id)

end PlanarArxiv.Construction

namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual nonlinear force differentiation, the canonical Green stress
identity, and its true configuration derivative are combined before the
numerical error is normalized. The inputs concern only actual circle jets;
neither a derivative of the force nor its convergence is assumed. -/
theorem actual_circle_force_differential_error {N:ℕ} {k₀ D:ℝ} (hk₀:0<k₀) (hD:0<D) :
    ∃P:ℝ,0<P ∧ ∀p≥P,∀κ,k₀≤κ → ∀Ω:Set E,
    ∀hΩ:IsOpen Ω,∀hb:Bornology.IsBounded Ω,
    ∀hg:(∀x∈frontier Ω,C2GraphBoundaryAt Ω x),
    ∀{α₀:ℝ≥0}, (∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x) → 0<α₀ → α₀<1 →
    ∀ρ:ℝ,0<ρ → ∀ξ:Fin N→E,
    (∀i,ball (ξ i) (4*ρ)⊆Ω) →
    (∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) →
    ∀i:Fin N,∀u v:(Fin N→E)→E→ℝ,
    let F := actualForceCircleJet (fun β=>β i) (3*ρ) u v
    let DF := fun β θ=>movingParameterDerivative (fun z:(Fin N→E)×ℝ=>F z.1 z.2) (β,θ)
    let cu := canonicalOuterCoefficientU κ
    let cv := canonicalOuterCoefficientV κ
    let A := canonicalCircleGradientPair hΩ hb hg ρ cu cv i
    let DA := fun β θ=>movingParameterDerivative (fun z:(Fin N→E)×ℝ=>A z.1 z.2) (β,θ)
    ∀M δ:ℝ,0≤M → 0≤δ →
    (∀θ,ContDiffAt ℝ 1 (fun z:(Fin N→E)×ℝ=>F z.1 z.2) (ξ,θ)) →
    (∀θ,‖p • (F ξ θ).2.1-(A ξ θ).1‖≤δ ∧ ‖p • (F ξ θ).2.2-(A ξ θ).2‖≤δ) →
    (∀w,‖w‖≤1 → ∀θ,‖p • (DF ξ θ w).2.1-(DA ξ θ w).1‖≤δ ∧
      ‖p • (DF ξ θ w).2.2-(DA ξ θ w).2‖≤δ) →
    (∀θ,‖p • (F ξ θ).2.2‖≤M ∧ ‖(A ξ θ).1‖≤M) →
    (∀w,‖w‖≤1 → ∀θ,‖(DA ξ θ w).1‖≤M ∧ ‖p • (DF ξ θ w).2.2‖≤M) →
    (∀θ,|(F ξ θ).1.1|≤D/p ∧ |(F ξ θ).1.2|≤D/p) →
    (∀w,‖w‖≤1 → ∀θ,|(DF ξ θ w).1.1|≤D/p ∧ |(DF ξ θ w).1.2|≤D/p) →
    let force := fun β=>nonlinearForce p (κ*p) (u β) (v β) (β i) (3*ρ)
    let phi := fun β=>canonicalInteractionGradient hΩ hb hg β i
    ContDiffAt ℝ 1 force ξ ∧ ContDiffAt ℝ 1 phi ξ ∧
      ContDiffAt ℝ 1 (fun β=>(cu*cv)⁻¹ • (p^2 • force β)) ξ ∧
      ‖p^2 • fderiv ℝ force ξ-(cu*cv) • fderiv ℝ phi ξ‖≤
        24*Real.pi*(3*ρ)*M*δ+2*Real.pi*(3*ρ)/p ∧
      ‖fderiv ℝ (fun β=>(cu*cv)⁻¹ • (p^2 • force β)) ξ-fderiv ℝ phi ξ‖≤
        (24*Real.pi*(3*ρ)*M*δ+2*Real.pi*(3*ρ)/p)/(cu*cv) := by
  obtain ⟨P,hP,herr⟩ := nonlinearForce_differential_uniform_operator_error
    (X:=Fin N→E) hk₀ hD
  refine ⟨P,hP,?_⟩
  intro p hp κ hκ Ω hΩ hb hg α₀ hholder hα₀ hα₀1 ρ hρ ξ hinside hsep i u v
    F DF cu cv A DA M δ hM hδ hf heF heDF hFM hDFM hval hdval force phi
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  have hp0 := hP.trans_le hp
  have hκ0 := hk₀.trans_le hκ
  have hq0 := mul_pos hκ0 hp0
  have hcoef := canonical_outer_coefficients_pos hκ0
  have hc : 0<cu*cv := mul_pos hcoef.1 hcoef.2
  have hforce := nonlinearForce_C1_and_hasFDerivAt_of_joint_circle hp0 hq0 (3*ρ)
    (fun β=>β i) u v ξ (fun θ _=>hf θ)
  have hcanonical := canonical_interaction_gradient_pointwise_differential
    hΩ hb hg hholder hα₀ hα₀1 hρ hc.ne' ξ hinside hsep i
  have hFcont := angle_parameter_jet_continuity (fun z:(Fin N→E)×ℝ=>F z.1 z.2) ξ hf
  have hgeomI : ∀β∈({ξ}:Set (Fin N→E)),∀j,ball (β j) (4*ρ)⊆Ω := by
    intro β hβ
    have he : β=ξ := mem_singleton_iff.mp hβ
    simpa only [he] using hinside
  have hgeomS : ∀β∈({ξ}:Set (Fin N→E)),∀j k,j≠k→
      Disjoint (ball (β j) (4*ρ)) (ball (β k) (4*ρ)) := by
    intro β hβ
    have he : β=ξ := mem_singleton_iff.mp hβ
    simpa only [he] using hsep
  have hAjet := canonicalCircleGradientPair_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ cu cv hgeomI hgeomS i
  have hmaps : ∀θ:ℝ,(ξ,θ)∈({ξ}:Set (Fin N→E))×ˢ(univ:Set ℝ) := by simp
  have hAcont := hAjet.1.continuousOn.comp_continuous
    (continuous_const.prodMk (continuous_id : Continuous (fun θ:ℝ=>θ))) hmaps
  have hDAcont := hAjet.2.1.comp_continuous
    (continuous_const.prodMk (continuous_id : Continuous (fun θ:ℝ=>θ))) hmaps
  have he := herr p hp κ hκ (3*ρ) M δ (by positivity) hM hδ
    (F ξ) (DF ξ) (A ξ) (DA ξ) hFcont.1 hFcont.2 hAcont hDAcont
    heF heDF hFM hDFM hval hdval
  change ‖p^2 • nonlinearForceDifferential p (κ*p) (3*ρ) F DF ξ-
    circleStressDifferential (3*ρ) A DA ξ‖≤_ at he
  have hforceD : fderiv ℝ force ξ=nonlinearForceDifferential p (κ*p) (3*ρ) F DF ξ :=
    hforce.2.fderiv
  have hcanonicalD : (cu*cv) • fderiv ℝ phi ξ=circleStressDifferential (3*ρ) A DA ξ :=
    hcanonical.2.2
  have hraw : ‖p^2 • fderiv ℝ force ξ-(cu*cv) • fderiv ℝ phi ξ‖≤
      24*Real.pi*(3*ρ)*M*δ+2*Real.pi*(3*ρ)/p := by
    rw [hforceD,hcanonicalD]
    exact he
  have hnorm := (((hforce.1.differentiableAt (by norm_num)).hasFDerivAt.const_smul
    (p^2)).const_smul (cu*cv)⁻¹)
  change HasFDerivAt (fun β=>(cu*cv)⁻¹ • (p^2 • force β)) _ ξ at hnorm
  refine ⟨hforce.1,hcanonical.1,(hforce.1.const_smul (p^2)).const_smul _,hraw,?_⟩
  rw [hnorm.fderiv]
  exact normalized_vector_error hc hraw

end PlanarArxiv.Construction
