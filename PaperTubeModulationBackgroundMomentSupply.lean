import TubeModulationGramEquiv
import PaperTubeModulationBackgroundSupply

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

/-- The derivative of the very same ambient background has the genuine
ordinary moment asymptotics, uniformly before the background family is
chosen. All projection-transport records and estimates are supplied here. -/
theorem actual_background_family_uniform_moments {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ ρ H Cg Cr m l u σ η : ℝ} {K : Set (Fin N → E)}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2+σ < m)
    (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    (hK : IsCompact K) (hsub : K⊆admissibleConfigurations N Ω)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ ζ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1)
    (hχ01 : ∀s,χ s∈Icc (0 : ℝ) 1) (hχcut : ∀s,2*ρ ≤ s → χ s=0)
    (hζ : Continuous ζ) (hζabs : ∀s≥0,|ζ s| ≤ 1)
    (hone : ∀s,0 ≤ s → s ≤ 13*ρ/4 → ζ s=1) (hcut : ∀s,7*ρ/2 ≤ s → ζ s=0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃P Cd : ℝ,0 < P ∧ 0 < Cd ∧ ∀p≥P,
    ∀d : (Icc k₀ k₁×K) → ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,
    (∀t,(d t).p=p) → (∀t,(d t).κ=t.1) → (∀t,(d t).ξ=t.2) →
    (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hg)
      (fun x q=>canonicalGreen hΩ hb hg (x,q)) t.2‖ ≤ 1) →
    ∀κ : Icc k₀ k₁,∃F : BackgroundFamilySupply (fun ξ=>d (κ,ξ)) χ ζ σ η Cd,
    ∀ξ : K,(ξ : Fin N → E)∈interior K →∀i j : Fin N,∀k h : Fin 2,
      |((d (κ,ξ)).p*Real.exp (-((d (κ,ξ)).p*concentrationRate (d (κ,ξ)).κ+
        ((d (κ,ξ)).z j).1)))*
        (∫x in Ω,(d (κ,ξ)).testingWeight χ (j,h) x*
          (closedDatumExtension (fderiv ℝ F.B ξ (configurationCoordinateDirection i k)).1 x+
           closedDatumExtension (fderiv ℝ F.B ξ (configurationCoordinateDirection i k)).2 x))+
        (if i=j ∧ h=k then canonicalTranslationGram (d (κ,ξ)).κ else 0)| ≤ ε := by
  have hχb : ∀s,|χ s| ≤ 1 := fun s=>by
    rw [abs_of_nonneg (hχ01 s).1]
    exact (hχ01 s).2
  obtain ⟨PB,Cd,hPB,hCd,hSupply⟩ := actual_background_parameter_family
    (hΩ:=hΩ) (hb:=hb) (hg:=hg) (Cg:=Cg) (Cr:=Cr)
    hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hK hsub hinside hsep hσ hσ2 hη hη1 hηm
    hχ hnear hχb hχcut hζabs hone hcut
  obtain ⟨PM,_hPM,hMoment⟩ := background_ordinary_moment_uniform_entries
    (N:=N) (hΩ:=hΩ) (hb:=hb) (hg:=hg) (K:=K)
    hk₀ hk hH hρ hCg hCr (by linarith : 2 < m)
    hχ hnear hχ01 hχcut hζ hone hcut hCd.le hε
  refine ⟨max PB PM,Cd,hPB.trans_le (le_max_left _ _),hCd,?_⟩
  intro p hp d hdp hdk hdx htube κ
  obtain ⟨F⟩ := hSupply p ((le_max_left _ _).trans hp) d hdp hdk hdx htube κ
  refine ⟨F,?_⟩
  intro ξ hξ i j k h
  have hIn : ∀j,ball ((d (κ,ξ)).ξ j) (4*ρ)⊆Ω := by
    simpa only [hdx] using hinside ξ ξ.property
  have hSep : ∀i j,i≠j → Disjoint (ball ((d (κ,ξ)).ξ i) (4*ρ))
      (ball ((d (κ,ξ)).ξ j) (4*ρ)) := by
    simpa only [hdx] using hsep ξ ξ.property
  have hP : PM ≤ (d (κ,ξ)).p := by
    rw [hdp]
    exact (le_max_right _ _).trans hp
  have hh := hMoment (d (κ,ξ)) hP hIn hSep i k (F.D ξ hξ (i,k)) σ η
    (F.hD ξ hξ (i,k)).2.2.2.2.2 j h
  simpa only [(F.hD ξ hξ (i,k)).2.2.2.1,
    (F.hD ξ hξ (i,k)).2.2.2.2.1] using hh

end PlanarArxiv.Construction
