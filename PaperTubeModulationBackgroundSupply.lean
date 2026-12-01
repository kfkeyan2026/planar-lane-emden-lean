import TubeModulationGramEquiv
import PaperTubeModulationBackgroundBCF
import PaperCorrectionActualFamilyCoefficients
import PaperTransportOriginalCurveData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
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
  {K : Set (Fin N → E)}

/-- Ambient representatives and ordinary derivative data for the given
approximate background, with identities retained on the original set. -/
structure BackgroundFamilySupply
    (d : K → ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (χ ζ : ℝ → ℝ) (σ η Cd : ℝ) where
  B : (Fin N → E) → (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)
  Q : (Fin N → E) → (Fin N×Fin 2) → closure Ω →ᵇ ℝ
  SU : (Fin N → E) → closure Ω →ᵇ ℝ
  SV : (Fin N → E) → closure Ω →ᵇ ℝ
  Z : (Fin N → E) → Fin N → ℝ×ℝ
  RU : (Fin N → E) → Fin N → E → ℝ
  RV : (Fin N → E) → Fin N → E → ℝ
  hB : ContDiffOn ℝ 1 B (interior K)
  hQ : ContDiffOn ℝ 1 Q (interior K)
  hSU : ContDiffOn ℝ 1 SU (interior K)
  hSV : ContDiffOn ℝ 1 SV (interior K)
  hBbase : ∀ξ : K,B ξ=((d ξ).closedU,(d ξ).closedV)
  hQbase : ∀ξ : K,∀ν x,Q ξ ν x=(d ξ).testingWeight χ ν x
  hZbase : ∀ξ : K,Z ξ=(d ξ).z
  hmatching : ∀ξ : K,∀ᶠβ in 𝓝 (ξ : Fin N → E),
    ‖Z β-leadingConfiguration (d ξ).κ (canonicalRobin hΩ hb hg)
      (fun x q=>canonicalGreen hΩ hb hg (x,q)) β‖ ≤ 1 ∧
    matchingSystem (d ξ).p (d ξ).κ (canonicalRobin hΩ hb hg)
      (fun x q=>canonicalGreen hΩ hb hg (x,q)) β (Z β)=0
  hcanonical : ∀ξ : K,(ξ : Fin N → E)∈interior K →
    ∀ᶠβ in 𝓝 (ξ : Fin N → E),CanonicalBCFData hΩ hb hg (d ξ).p (d ξ).κ
      (d ξ).hp (d ξ).hq χ Z RU RV B Q SU SV β
  D : ∀ξ : K,(ξ : Fin N → E)∈interior K →
    (ν : Fin N×Fin 2) → BackgroundParameterData (d ξ) ν.1 ν.2
  hD : ∀ξ hξ ν,
    (D ξ hξ ν).Z=Z ∧ (D ξ hξ ν).RU=RU ∧ (D ξ hξ ν).RV=RV ∧
    (D ξ hξ ν).DBU=(fderiv ℝ B ξ (configurationCoordinateDirection ν.1 ν.2)).1 ∧
    (D ξ hξ ν).DBV=(fderiv ℝ B ξ (configurationCoordinateDirection ν.1 ν.2)).2 ∧
    TransportData.Estimates hΩ hb hg (d ξ).p (d ξ).κ (d ξ).hp (d ξ).hq
      (D ξ hξ ν).Z (D ξ hξ ν).RU (D ξ hξ ν).RV ζ (d ξ).ξ
      (configurationCoordinateDirection ν.1 ν.2) χ m σ η Cd

/-- The original matching/projection data supply every field of the
background parameter family. No correction, derivative record or transport
estimate is assumed. Constants precede the supplied family and kappa. -/
theorem actual_background_parameter_family
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {l u σ η : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2+σ < m)
    (hρ : 0 < ρ) (hH : 0 ≤ H) (hK : IsCompact K)
    (hsub : K⊆admissibleConfigurations N Ω)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ ζ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1)
    (hχb : ∀s,|χ s| ≤ 1) (hχcut : ∀s,2*ρ ≤ s → χ s=0)
    (hζabs : ∀s≥0,|ζ s| ≤ 1)
    (hone : ∀s,0 ≤ s → s ≤ 13*ρ/4 → ζ s=1) (hcut : ∀s,7*ρ/2 ≤ s → ζ s=0) :
    ∃P Cd : ℝ,0 < P ∧ 0 < Cd ∧ ∀p≥P,
    ∀d : (Icc k₀ k₁×K) → ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,
    (∀t,(d t).p=p) → (∀t,(d t).κ=t.1) → (∀t,(d t).ξ=t.2) →
    (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hg)
      (fun x q=>canonicalGreen hΩ hb hg (x,q)) t.2‖ ≤ 1) →
    ∀κ : Icc k₀ k₁,Nonempty (BackgroundFamilySupply (fun ξ=>d (κ,ξ)) χ ζ σ η Cd) := by
  classical
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨G,_hcompact,hG⟩ := exists_compact_dirichlet_operator_graph hΩ hb hg
  obtain ⟨PB,hPB,hCoeff⟩ := actual_family_coefficients_contDiffOn
    hΩ hb hg hJ hk₀ hk hH hK hsub hχ hnear G hG
  obtain ⟨U,PD,Cd,hU,hKU,_hUc,_hPD,hCd,hData⟩ := actual_original_coordinate_transport_data
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk (by linarith) hσ.le hσ2 hη hη1 hηm hK hρ hρ hinside hsep
    hχ hnear hχb hχcut hζabs hone hcut
  refine ⟨max PB PD,Cd,hPB.trans_le (le_max_left _ _),hCd,?_⟩
  intro p hp d hdp hdk hdx htube κ
  obtain ⟨B,Q,SU,SV,hB,hQ,hSU,hSV,_hBG,hvalues⟩ :=
    hCoeff p ((le_max_left _ _).trans hp) d hdp hdk hdx htube κ
  obtain ⟨hp1,hq1,Zm,RU,RV,_hZm,hUnique,hSpec,hEstimate⟩ :=
    hData p κ ((le_max_right _ _).trans hp) κ.property
  have hCan (ξ : K) (hξ : (ξ : Fin N → E)∈interior K) :
      ∀ᶠβ in 𝓝 (ξ : Fin N → E),CanonicalBCFData hΩ hb hg p κ hp1 hq1
        χ Zm RU RV B Q SU SV β := by
    exact actual_family_canonical_data_germ hp1 hq1 χ (fun β=>d (κ,β))
      (fun β=>hdp (κ,β)) (fun β=>hdk (κ,β)) (fun β=>hdx (κ,β))
      (fun β=>htube (κ,β)) B Q SU SV hvalues Zm RU RV hU
      (fun β hβ=>(hUnique β hβ).2.2.2) (fun β hβ=>(hSpec β hβ).1) hξ (hKU ξ.property)
  have hBuild (ξ : K) (hξ : (ξ : Fin N → E)∈interior K) (ν : Fin N×Fin 2) :
      ∃D : BackgroundParameterData (d (κ,ξ)) ν.1 ν.2,
      D.Z=Zm ∧ D.RU=RU ∧ D.RV=RV ∧
      D.DBU=(fderiv ℝ B ξ (configurationCoordinateDirection ν.1 ν.2)).1 ∧
      D.DBV=(fderiv ℝ B ξ (configurationCoordinateDirection ν.1 ν.2)).2 := by
    have hv : ∀ᶠβ in 𝓝 (d (κ,ξ)).ξ,∀x : closure Ω,
        (B β).1 x=∑j,matchedProjectionU hΩ hb hg (d (κ,ξ)).p (d (κ,ξ)).κ
          (d (κ,ξ)).hp (d (κ,ξ)).hq β (Zm β) (RU β) j x ∧
        (B β).2 x=∑j,matchedProjectionV hΩ hb hg (d (κ,ξ)).p (d (κ,ξ)).κ
          (d (κ,ξ)).hp (d (κ,ξ)).hq β (Zm β) (RV β) j x := by
      simp only [hdp,hdk,hdx]
      filter_upwards [hCan ξ hξ] with β hβ
      intro x
      exact (hβ.2.1 x).2.2
    have hBd : DifferentiableAt ℝ B (d (κ,ξ)).ξ := by
      rw [hdx]
      exact ((hB ξ hξ).contDiffAt (isOpen_interior.mem_nhds hξ)).differentiableAt (by norm_num)
    have hBase : B (d (κ,ξ)).ξ=((d (κ,ξ)).closedU,(d (κ,ξ)).closedV) := by
      rw [hdx]
      exact (hvalues ξ).1
    obtain ⟨D,hZ,hRU,hRV,_hBU,_hBV,hDBU,hDBV⟩ :=
      background_parameter_data_of_bcf_germ (d (κ,ξ)) B hBd hBase Zm RU RV hv ν.1 ν.2
    refine ⟨D,hZ,hRU,hRV,?_,?_⟩
    · simpa only [hdx] using hDBU
    · simpa only [hdx] using hDBV
  choose D hDZ hDRU hDRV hDBU hDBV using hBuild
  refine ⟨{
    B := B
    Q := Q
    SU := SU
    SV := SV
    Z := Zm
    RU := RU
    RV := RV
    hB := hB
    hQ := hQ
    hSU := hSU
    hSV := hSV
    hBbase := fun ξ=>(hvalues ξ).1
    hQbase := fun ξ=>(hvalues ξ).2.1
    hZbase := ?_
    hmatching := ?_
    hcanonical := ?_
    D := D
    hD := ?_ }⟩
  · intro ξ
    obtain ⟨hz,_hU,_hV⟩ := actual_canonical_projection_identity (d (κ,ξ))
      (Zm ξ) (RU ξ) (RV ξ)
      (by simpa only [hdk,hdx] using htube (κ,ξ))
      (by simpa only [hdp,hdk,hdx] using (hUnique ξ (hKU ξ.property)).2.2.2)
      (by simpa only [hdp,hdk,hdx] using (hSpec ξ (hKU ξ.property)).1)
    exact hz.symm
  · intro ξ
    simp only [hdp,hdk]
    filter_upwards [hU.mem_nhds (hKU ξ.property)] with β hβ
    exact ⟨(hUnique β hβ).2.2.1.le,(hUnique β hβ).2.1⟩
  · intro ξ hξ
    simpa only [hdp,hdk] using hCan ξ hξ
  · intro ξ hξ ν
    refine ⟨hDZ ξ hξ ν,hDRU ξ hξ ν,hDRV ξ hξ ν,hDBU ξ hξ ν,hDBV ξ hξ ν,?_⟩
    simpa only [hDZ ξ hξ ν,hDRU ξ hξ ν,hDRV ξ hξ ν,hdp,hdk,hdx] using
      (hEstimate ξ ξ.property ν.1 ν.2).1

end PlanarArxiv.Construction
