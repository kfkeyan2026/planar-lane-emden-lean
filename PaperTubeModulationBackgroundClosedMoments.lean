import TubeModulationGramEquiv
import PaperTubeModulationBackgroundSupply
import LinearClosedIntegralOperator

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell TransportCorrection ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
  {K : Set (Fin N → E)} {χ ζ : ℝ → ℝ} {σ η Cd : ℝ}

/-- Exact integral identity for the already chosen ambient testing and
background families. Only values on the physical domain are used. -/
theorem BackgroundFamilySupply.closed_moment_eq
    {d : K → ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K}
    (F : BackgroundFamilySupply d χ ζ σ η Cd) (ξ : K)
    (ν μ : Fin N×Fin 2) :
    closedIntegralCLM hΩ hb (F.Q ξ μ *
      ((fderiv ℝ F.B ξ (configurationCoordinateDirection ν.1 ν.2)).1+
       (fderiv ℝ F.B ξ (configurationCoordinateDirection ν.1 ν.2)).2)) =
    ∫x in Ω,(d ξ).testingWeight χ μ x*
      (closedDatumExtension (fderiv ℝ F.B ξ (configurationCoordinateDirection ν.1 ν.2)).1 x+
       closedDatumExtension (fderiv ℝ F.B ξ (configurationCoordinateDirection ν.1 ν.2)).2 x) := by
  rw [closedIntegralCLM_apply]
  apply setIntegral_congr_fun hΩ.measurableSet
  intro x hx
  rw [closedDatumExtension_apply _ x (subset_closure hx)]
  simp only [BoundedContinuousFunction.mul_apply,BoundedContinuousFunction.add_apply]
  rw [F.hQbase]
  rw [closedDatumExtension_apply _ x (subset_closure hx),
    closedDatumExtension_apply _ x (subset_closure hx)]

/-- Once the transport constant is fixed, arbitrary accuracy has a common
threshold for every already chosen family. No family is reselected. -/
theorem background_family_uniform_closed_moments
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hH : 0 ≤ H) (hρ : 0 < ρ)
    (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) (hm : 2 < m)
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1)
    (hχ01 : ∀s,χ s∈Icc (0 : ℝ) 1) (hχcut : ∀s,2*ρ ≤ s → χ s=0)
    (hζ : Continuous ζ)
    (hone : ∀s,0 ≤ s → s ≤ 13*ρ/4 → ζ s=1)
    (hcut : ∀s,7*ρ/2 ≤ s → ζ s=0) (hCd : 0 ≤ Cd)
    {ε : ℝ} (hε : 0 < ε) :
    ∃P : ℝ,0 < P ∧
    ∀d : K → ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,
    ∀F : BackgroundFamilySupply d χ ζ σ η Cd,
    ∀ξ : K,(ξ : Fin N → E)∈interior K → P ≤ (d ξ).p →
    (∀j,ball ((d ξ).ξ j) (4*ρ)⊆Ω) →
    (∀i j,i≠j → Disjoint (ball ((d ξ).ξ i) (4*ρ)) (ball ((d ξ).ξ j) (4*ρ))) →
    ∀ν μ : Fin N×Fin 2,
      |((d ξ).p*Real.exp (-((d ξ).p*concentrationRate (d ξ).κ+((d ξ).z μ.1).1)))*
        closedIntegralCLM hΩ hb (F.Q ξ μ *
          ((fderiv ℝ F.B ξ (configurationCoordinateDirection ν.1 ν.2)).1+
           (fderiv ℝ F.B ξ (configurationCoordinateDirection ν.1 ν.2)).2))+
        (if ν.1=μ.1 ∧ μ.2=ν.2 then canonicalTranslationGram (d ξ).κ else 0)| ≤ ε := by
  obtain ⟨P,hP,hMoment⟩ := background_ordinary_moment_uniform_entries
    (N:=N) (hΩ:=hΩ) (hb:=hb) (hg:=hg) (K:=K)
    hk₀ hk hH hρ hCg hCr hm hχ hnear hχ01 hχcut hζ hone hcut hCd hε
  refine ⟨P,hP,?_⟩
  intro d F ξ hξ hp hIn hSep ν μ
  rw [F.closed_moment_eq]
  have hh := hMoment (d ξ) hp hIn hSep ν.1 ν.2 (F.D ξ hξ ν) σ η
    (F.hD ξ hξ ν).2.2.2.2.2 μ.1 μ.2
  simpa only [(F.hD ξ hξ ν).2.2.2.1,(F.hD ξ hξ ν).2.2.2.2.1] using hh

end PlanarArxiv.Construction
