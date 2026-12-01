import TubeModulationGramEquiv
import PaperTubeModulationBackgroundSupply
import PaperTubeModulationActualScaledTestingBCF

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell TransportCorrection ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The scaled L1 bound belongs to the testing function of the given
background family. A canonical auxiliary representative is identified on
a genuine parameter neighborhood before transferring its derivative. -/
theorem background_family_scaled_testing_L1 {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg Cr m l u : ℝ} {K : Set (Fin N → E)}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hK : IsCompact K) (hsub : K⊆admissibleConfigurations N Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1)
    (hχb : ∀s,|χ s| ≤ 1) (hχcut : ∀s,2*ρ ≤ s → χ s=0) :
    ∃P C : ℝ,1 < P ∧ 0 < C ∧ ∀p κ : ℝ,P ≤ p → κ∈Icc k₀ k₁ →
    ∀d : K → ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,
    (∀ξ,(d ξ).p=p) → (∀ξ,(d ξ).κ=κ) →
    ∀(ζ : ℝ → ℝ) (σ η Cd : ℝ) (F : BackgroundFamilySupply d χ ζ σ η Cd),
    ∀S : Set (Fin N → E),Convex ℝ S → S⊆interior K →
    ∀ξ₀ ξ : K,(ξ₀ : Fin N → E)∈S → (ξ : Fin N → E)∈S →
    ∀i : Fin N,∀k : Fin 2,∀μ : Fin N×Fin 2,
      (∫x in Ω,|closedDatumExtension
        ((fderiv ℝ F.Q ξ ((p*Real.exp (-(p*concentrationRate κ+((d ξ₀).z i).1))) •
          configurationCoordinateDirection i k)) μ) x|) ≤ C*p := by
  obtain ⟨P,C,hP,hC,hScaled⟩ := actual_scaled_testing_bcf_derivative
    hΩ hb hg hJ hk₀ hk hK hsub hχ hnear hχb hχcut
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ hp hκ d hdp hdk ζ σ η Cd F S hS hSK ξ₀ ξ hξ₀ hξ i k μ
  have hSK' : S⊆K := hSK.trans interior_subset
  have hmatch : ∀β∈S,∀ᶠγ in 𝓝 β,
      ‖F.Z γ-leadingConfiguration κ (canonicalRobin hΩ hb hg)
        (fun x q=>canonicalGreen hΩ hb hg (x,q)) γ‖ ≤ 1 ∧
      matchingSystem p κ (canonicalRobin hΩ hb hg)
        (fun x q=>canonicalGreen hΩ hb hg (x,q)) γ (F.Z γ)=0 := by
    intro β hβ
    simpa only [hdp,hdk] using F.hmatching ⟨β,hSK' hβ⟩
  obtain ⟨Q₁,_hQ₁,hQ₁v,hQ₁bound⟩ := hScaled p κ hp hκ F.Z S hS hSK' hmatch
  have heq : F.Q =ᶠ[𝓝 (ξ : Fin N → E)] Q₁ := by
    have hc := F.hcanonical ξ (hSK hξ)
    filter_upwards [hc] with β hβ
    funext ν
    apply BoundedContinuousFunction.ext
    intro x
    rw [hQ₁v]
    simpa only [hdp,hdk] using hβ.2.2 ν x
  have hdf : fderiv ℝ F.Q ξ=fderiv ℝ Q₁ ξ := heq.fderiv_eq
  rw [hdf]
  simpa only [physicalMatchingL,F.hZbase] using
    (hQ₁bound ξ₀ hξ₀ ξ hξ i k μ).2

end PlanarArxiv.Construction
