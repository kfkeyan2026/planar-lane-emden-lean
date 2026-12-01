import CorrectionActualFamilyCoefficients
import PaperNonlinearClosedBackground
import PaperNonlinearActualCorrection
import TransportRawSourceBCFC1
import TransportFixedTestingC1
import PaperTransportBackgroundSourceIdentity
import PaperTransportActualMatching
import ProjectionParameterShift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The given actual matching family has ambient C1 background, testing and
raw-source representatives on the interior of its configuration set. The
representatives agree at every point of the original set, including its
boundary. Canonical matching uniqueness supplies all parameter regularity. -/
theorem actual_family_coefficients_contDiffOn {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hH : 0 ≤ H)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations N Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ))
    (hG : ClosedDirichletGraph G) :
    ∃ P : ℝ, 0 < P ∧ ∀ p ≥ P,
    ∀ d : (Icc k₀ k₁ × K) → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
    (∀ t, (d t).p = p) → (∀ t, (d t).κ = t.1) → (∀ t, (d t).ξ = t.2) →
    (∀ t, ‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
      (fun x y => canonicalGreen hΩ hb hgraph (x,y)) t.2‖ ≤ 1) →
    ∀ κ : Icc k₀ k₁,
    ∃ B : (Fin N → E) → (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),
    ∃ Q : (Fin N → E) → (Fin N × Fin 2) → closure Ω →ᵇ ℝ,
    ∃ FU FV : (Fin N → E) → closure Ω →ᵇ ℝ,
      ContDiffOn ℝ 1 B (interior K) ∧ ContDiffOn ℝ 1 Q (interior K) ∧
      ContDiffOn ℝ 1 FU (interior K) ∧ ContDiffOn ℝ 1 FV (interior K) ∧
      (∀ ξ, B ξ = (G (FU ξ), G (FV ξ))) ∧
      ∀ ξ : K,
        B ξ = ((d (κ,ξ)).closedU,(d (κ,ξ)).closedV) ∧
        (∀ i (x : closure Ω), Q ξ i x = (d (κ,ξ)).testingWeight χ i x) ∧
        (∀ x : closure Ω, FU ξ x = ∑ j,
          (max (matchedCellV (d (κ,ξ)).p (d (κ,ξ)).κ (d (κ,ξ)).hp
            (d (κ,ξ)).hq (d (κ,ξ)).ξ (d (κ,ξ)).z j x) 0)^(d (κ,ξ)).p) ∧
        (∀ x : closure Ω, FV ξ x = ∑ j,
          (max (matchedCellU (d (κ,ξ)).p (d (κ,ξ)).κ (d (κ,ξ)).hp
            (d (κ,ξ)).hq (d (κ,ξ)).ξ (d (κ,ξ)).z j x) 0)^((d (κ,ξ)).κ*(d (κ,ξ)).p)) := by
  obtain ⟨U,P₀,C,hU,hKU,_hUa,hP₀,_hC,hmatch⟩ :=
    actual_differentiated_matching hΩ hb hgraph hk₀ hk hK hsub
  obtain ⟨P₁,hP₁,hsource⟩ := actual_raw_sources_bcf_contDiffOn (n:=N) hb hJ hk₀
  obtain ⟨P₂,hP₂,hshift⟩ := hJ.uniform_shift hk₀ hk hH
  refine ⟨max P₀ (max P₁ P₂),hP₀.trans_le (le_max_left _ _),?_⟩
  intro p hp d hdp hdk hdx htube κ
  have hp₀ : P₀ ≤ p := (le_max_left _ _).trans hp
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₂ : P₂ ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  obtain ⟨hp1,hq1,z,hz,hzspec,_hbound⟩ := hmatch p κ hp₀ κ.property
  have hez (ξ : K) : (d (κ,ξ)).z = z ξ := by
    apply (hzspec ξ (hKU ξ.property)).2.2.2
    · exact htube (κ,ξ)
    · simpa only [hdp,hdk,hdx] using (d (κ,ξ)).hmatch
  have hzI : ContDiffOn ℝ 1 z (interior K) :=
    hz.mono (interior_subset.trans hKU)
  have hs (ξ : Fin N → E) (hξ : ξ ∈ interior K) (j : Fin N) :
      physicalMatchingS p κ z j ξ ∈ Icc l u := by
    have hh := hshift p κ ((d (κ,⟨ξ,interior_subset hξ⟩)).z j).2 hp₂ κ.property
      ((d (κ,⟨ξ,interior_subset hξ⟩)).hz j).2
    simpa only [hez,physicalMatchingS] using hh
  obtain ⟨FU,FV,hFU,hFV,hFUeq,hFVeq⟩ := hsource p hp₁ κ κ.property hp1 hq1
    (interior K) isOpen_interior z hzI hs
  obtain ⟨Q,hQ,hQeq⟩ := actual_testing_bcf_contDiffOn hb.isCompact_closure hχ hnear p κ z hzI
  let B := fun ξ => (G (FU ξ),G (FV ξ))
  refine ⟨B,Q,FU,FV,(G.contDiff.comp_contDiffOn hFU).prodMk
    (G.contDiff.comp_contDiffOn hFV),hQ,hFU,hFV,fun _ => rfl,?_⟩
  intro ξ
  have hu (x : closure Ω) : FU ξ x = ∑ j,
      (max (matchedCellV (d (κ,ξ)).p (d (κ,ξ)).κ (d (κ,ξ)).hp
        (d (κ,ξ)).hq (d (κ,ξ)).ξ (d (κ,ξ)).z j x) 0)^(d (κ,ξ)).p := by
    simpa only [hdp,hdk,hdx,hez] using hFUeq ξ x
  have hv (x : closure Ω) : FV ξ x = ∑ j,
      (max (matchedCellU (d (κ,ξ)).p (d (κ,ξ)).κ (d (κ,ξ)).hp
        (d (κ,ξ)).hq (d (κ,ξ)).ξ (d (κ,ξ)).z j x) 0)^((d (κ,ξ)).κ*(d (κ,ξ)).p) := by
    simpa only [hdp,hdk,hdx,hez] using hFVeq ξ x
  have he := actual_background_fixed_dirichlet_sources (d (κ,ξ)) G hG (FU ξ) (FV ξ) hu hv
  refine ⟨Prod.ext he.1.symm he.2.symm,?_,hu,hv⟩
  intro i x
  rw [hQeq]
  simp only [ActualLinearBackground.testingWeight,hdp,hdk,hdx,hez,
    physicalMatchingL]

end PlanarArxiv.Construction
