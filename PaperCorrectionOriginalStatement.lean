import CorrectionOriginalStatement
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperCorrectionOriginalTransportFamily
import PaperCorrectionDifferentialActualDerivatives
import CorrectionActualFlowDerivatives

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear Residual Residual.Spatial Matching LinearInverse ProjectionCell Geometric
  NonlinearFixedPoint ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Original Proposition 4.3. The actual correction family is constructed
internally. The constants precede all p, kappa and configurations. Every
estimate concerns the literal parameter derivative along the manuscript's
moving path, with spatial C1 control on fixed open integration-circle
neighborhoods. No supplied differentiated PDE or inverse is assumed. -/
theorem actual_original_transport_correction {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ ζ : ℝ → ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχone : ∀s,0 ≤ s → s ≤ ρ → χ s=1) (hχcut : ∀s,2*ρ ≤ s → χ s=0)
    (hζ : ContDiff ℝ ∞ ζ) (hζabs : ∀s≥0,|ζ s| ≤ 1)
    (hone : ∀s,0 ≤ s → s ≤ 13*ρ/4 → ζ s=1) (hcut : ∀s,7*ρ/2 ≤ s → ζ s=0) :
    let Kplus:=cthickening (ρ/16) K
    ∃H Cg P M Ccorr Cbound:ℝ,0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ 0 < M ∧ 0 < Ccorr ∧ 0 < Cbound ∧
      ∀p≥P,
      ∃d:(Icc k₀ k₁×K)→ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K,
        (∀t,(d t).p=p) ∧ (∀t,(d t).κ=t.1) ∧ (∀t,(d t).ξ=t.2) ∧
      ∃z:(Icc k₀ k₁×K)→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      ∃c:(Icc k₀ k₁×K)→(Fin N×Fin 2→ℝ),
        Continuous z ∧ Continuous c ∧
        (∀t,‖z t‖ ≤ M*(Real.exp (-(p*concentrationRate t.1)))^η) ∧
      ∃a:∀t,ActualNonlinearCorrection (d t) χ η Ccorr,
        (∀t,(a t).φ=closedDatumExtension (z t).1 ∧ (a t).ψ=closedDatumExtension (z t).2 ∧ (a t).c=c t) ∧
        ∀κ:Icc k₀ k₁,
        ∃Za:(Fin N→E)→((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ),
          (∀ξ:K,Za ξ=(z (κ,ξ),c (κ,ξ))) ∧ ContDiffOn ℝ 1 Za (interior Kplus) ∧
          (∀ξ∈K,ContDiffAt ℝ 1 Za ξ) ∧
          ∀ξ:K,∀i:Fin N,∀k:Fin 2,
            let ε:=(Real.exp (-(p*concentrationRate κ)))^η
            ActualCoordinateEstimates Za ζ ξ i k ρ (Cbound*p*ε) (Cbound*ε) := by
  intro Kplus
  obtain ⟨H,Cg,P,M,Ccorr,Cbound,hH,hCg,hP,hM,hCc,hCb,hfamily⟩ :=
    original_correction_transport_family hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hinside hsep
      hσ hσ2 hη hη1 hηm hχb hχ hnear hχone hχcut hζ hζabs hone hcut
  refine ⟨H,Cg,P,M,Ccorr,Cbound,hH,hCg,hP,hM,hCc,hCb,?_⟩
  intro p hp
  obtain ⟨d,hdp,hdk,hdx,z,c,hz,hc,hsmall,a,ha,hambient⟩ := hfamily p hp
  refine ⟨d,hdp,hdk,hdx,z,c,hz,hc,hsmall,a,ha,?_⟩
  intro κ
  obtain ⟨Za,hZa,hZc,hZaAt,hbounds⟩ := hambient κ
  refine ⟨Za,hZa,hZc,hZaAt,?_⟩
  intro ξ i k ε
  obtain ⟨D,hw,hdw,hdc,hbound⟩ := hbounds ξ i k
  have hresult := differential_data_actual_coordinate_estimates D hρ
    (hinside (d (κ,ξ)).ξ (d (κ,ξ)).hξ) (hsep (d (κ,ξ)).ξ (d (κ,ξ)).hξ) Za
    (by simpa only [hdx] using hZaAt ξ ξ.property)
    (by simpa only [hdx] using hw) (by simpa only [hdx] using hdw)
    (by simpa only [hdx] using hdc) (Cbound*p*ε) (Cbound*ε)
    (by simpa only [hdx] using hbound)
  simpa only [hdx] using hresult

/-- The same selected family also realizes the local-flow interpretation
of the original transport operator. Every path with the prescribed first
velocity has the derivative whose norms occur in the original theorem. -/
theorem actual_correction_family_flow_derivatives {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ ζ : ℝ → ℝ} {η Ca : ℝ} (a : ActualNonlinearCorrection d χ η Ca)
    (Za : (Fin N → E) → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ))
    (hZa : ContDiffAt ℝ 1 Za d.ξ)
    (hφ : a.φ=closedDatumExtension (Za d.ξ).1.1)
    (hψ : a.ψ=closedDatumExtension (Za d.ξ).1.2)
    (i : Fin N) (k : Fin 2) {x : E} (hx : x∈Ω)
    (X : ℝ → E) (hX₀ : X 0=x)
    (hX : HasDerivAt X (configurationTransportVelocity ζ d.ξ (configurationCoordinateDirection i k) x) 0) :
    HasDerivAt (fun t : ℝ => closedDatumExtension
      (Za (d.ξ+t • configurationCoordinateDirection i k)).1.1 (X t))
      (actualCoordinateTransportU Za ζ d.ξ i k x) 0 ∧
    HasDerivAt (fun t : ℝ => closedDatumExtension
      (Za (d.ξ+t • configurationCoordinateDirection i k)).1.2 (X t))
      (actualCoordinateTransportV Za ζ d.ξ i k x) 0 := by
  apply actual_coordinate_flow_derivatives hΩ Za d.ξ hZa
    (by rw [← hφ]; exact a.hφ.mono subset_closure)
    (by rw [← hψ]; exact a.hψ.mono subset_closure) ζ i k hx X hX₀ hX

end PlanarArxiv.Construction
