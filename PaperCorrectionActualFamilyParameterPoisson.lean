import CorrectionActualFamilyParameterPoisson
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperCorrectionActualFamilyCoefficients
import PaperCorrectionActualFixedPoint
import CorrectionAmbientParameterPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- For the actual C1 correction representative on the same canonical
family, the ordinary parameter derivative satisfies the actual sharp
Poisson system. No source, background, testing or solution derivative is
postulated; all are the genuine ambient Fréchet derivatives below. -/
theorem actual_family_ordinary_parameter_poisson {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m l u η C : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hH : 0 ≤ H)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations N Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1) :
    ∃ P : ℝ, 0 < P ∧ ∀ p ≥ P,
    ∀ d : (Icc k₀ k₁ × K) → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
    (∀ t, (d t).p = p) → (∀ t, (d t).κ = t.1) → (∀ t, (d t).ξ = t.2) →
    (∀ t, ‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
      (fun x y => canonicalGreen hΩ hb hgraph (x,y)) t.2‖ ≤ 1) →
    ∀ w : ∀ t, ActualNonlinearCorrection (d t) χ η C,
    ∀ κ : Icc k₀ k₁,
    ∃ B : (Fin N → E) → (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),
    ∃ Q : (Fin N → E) → (Fin N × Fin 2) → closure Ω →ᵇ ℝ,
    ∃ SU SV : (Fin N → E) → closure Ω →ᵇ ℝ,
      ContDiffOn ℝ 1 B (interior K) ∧ ContDiffOn ℝ 1 Q (interior K) ∧
      ContDiffOn ℝ 1 SU (interior K) ∧ ContDiffOn ℝ 1 SV (interior K) ∧
      (∀ ξ : K,
        B ξ = ((d (κ,ξ)).closedU,(d (κ,ξ)).closedV) ∧
        (∀ i (x : closure Ω), Q ξ i x = (d (κ,ξ)).testingWeight χ i x) ∧
        (∀ x : closure Ω, SU ξ x = ∑ j,
          (max (matchedCellV (d (κ,ξ)).p (d (κ,ξ)).κ (d (κ,ξ)).hp
            (d (κ,ξ)).hq (d (κ,ξ)).ξ (d (κ,ξ)).z j x) 0)^(d (κ,ξ)).p) ∧
        (∀ x : closure Ω, SV ξ x = ∑ j,
          (max (matchedCellU (d (κ,ξ)).p (d (κ,ξ)).κ (d (κ,ξ)).hp
            (d (κ,ξ)).hq (d (κ,ξ)).ξ (d (κ,ξ)).z j x) 0)^((d (κ,ξ)).κ*(d (κ,ξ)).p))) ∧
      ∀ Z : (Fin N → E) → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ),
      (∀ ξ : K, Z ξ = ((closedContinuousDatum hb (w (κ,ξ)).φ (w (κ,ξ)).hφ.continuousOn,
        closedContinuousDatum hb (w (κ,ξ)).ψ (w (κ,ξ)).hψ.continuousOn),(w (κ,ξ)).c)) →
      ContDiffOn ℝ 1 Z (interior K) → ∀ ξ : K, (ξ : Fin N → E) ∈ interior K → ∀ v : Fin N → E,
      let DZ := fderiv ℝ Z ξ v
      let DB := fderiv ℝ B ξ v
      let DQ := fderiv ℝ Q ξ v
      let DSU := fderiv ℝ SU ξ v
      let DSV := fderiv ℝ SV ξ v
      HasDerivAt (fun t : ℝ => Z (ξ+t • v)) DZ 0 ∧
      HasDerivAt (fun t : ℝ => B (ξ+t • v)) DB 0 ∧
      HasDerivAt (fun t : ℝ => Q (ξ+t • v)) DQ 0 ∧
      HasDerivAt (fun t : ℝ => SU (ξ+t • v)) DSU 0 ∧
      HasDerivAt (fun t : ℝ => SV (ξ+t • v)) DSV 0 ∧
      IsH01Poisson Ω
        (fun x => (d (κ,ξ)).p*(max ((d (κ,ξ)).sumV x+(w (κ,ξ)).ψ x) 0)^((d (κ,ξ)).p-1)*
          (closedDatumExtension DZ.1.2 x+closedDatumExtension DB.2 x)+
          ∑ i,DZ.2 i*(d (κ,ξ)).testingWeight χ i x+
          ∑ i,(w (κ,ξ)).c i*closedDatumExtension (DQ i) x-closedDatumExtension DSU x)
        (closedDatumExtension DZ.1.1) ∧
      IsH01Poisson Ω
        (fun x => ((d (κ,ξ)).κ*(d (κ,ξ)).p)*
          (max ((d (κ,ξ)).sumU x+(w (κ,ξ)).φ x) 0)^((d (κ,ξ)).κ*(d (κ,ξ)).p-1)*
          (closedDatumExtension DZ.1.1 x+closedDatumExtension DB.1 x)+
          ∑ i,DZ.2 i*(d (κ,ξ)).testingWeight χ i x+
          ∑ i,(w (κ,ξ)).c i*closedDatumExtension (DQ i) x-closedDatumExtension DSV x)
        (closedDatumExtension DZ.1.2) := by
  classical
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨G,_hcompact,hG⟩ := exists_compact_dirichlet_operator_graph hΩ hb hgraph
  obtain ⟨P,hP,hcoeff⟩ := actual_family_coefficients_contDiffOn hΩ hb hgraph hJ hk₀ hk hH
    hK hsub hχ hnear G hG
  refine ⟨P,hP,?_⟩
  intro p hp d hdp hdk hdx htube w κ
  obtain ⟨B,Q,SU,SV,hB,hQ,hSU,hSV,hBG,he⟩ := hcoeff p hp d hdp hdk hdx htube κ
  refine ⟨B,Q,SU,SV,hB,hQ,hSU,hSV,he,?_⟩
  intro Z hZ hZc ξ hξ v DZ DB DQ DSU DSV
  have hpp : 1 < p := by simpa only [hdp] using (d (κ,ξ)).hp
  have hqp : 1 < (κ:ℝ)*p := by simpa only [hdp,hdk] using (d (κ,ξ)).hq
  have hz : ∀ᶠ β in 𝓝 (ξ:Fin N → E), bcfAugmentedMap p (κ*p) hpp hqp G
      (closedIntegralCLM hΩ hb) (B β) (Q β) (B β+(Z β).1,(Z β).2)=0 := by
    filter_upwards [isOpen_interior.mem_nhds hξ] with β hβ
    let βK : K := ⟨β,interior_subset hβ⟩
    have hh := actual_correction_augmented_zero (d (κ,βK)) (w (κ,βK)) G hG (Q β) ((he βK).2.1)
    rw [(he βK).1,hZ βK]
    simpa only [hdp,hdk] using hh
  obtain ⟨hDZ,hDB,hDQ,hDSU,hDSV,hU,hV⟩ := ambient_correction_parameter_poisson
    hΩ p (κ*p) hpp hqp G hG (closedIntegralCLM hΩ hb) B Q Z SU SV v
    ((hB ξ hξ).contDiffAt (isOpen_interior.mem_nhds hξ))
    ((hQ ξ hξ).contDiffAt (isOpen_interior.mem_nhds hξ))
    ((hZc ξ hξ).contDiffAt (isOpen_interior.mem_nhds hξ))
    ((hSU ξ hξ).contDiffAt (isOpen_interior.mem_nhds hξ))
    ((hSV ξ hξ).contDiffAt (isOpen_interior.mem_nhds hξ)) (Filter.Eventually.of_forall hBG) hz
  refine ⟨hDZ,hDB,hDQ,hDSU,hDSV,?_,?_⟩
  · apply isH01Poisson_source_congr hΩ hU
    intro x hx
    rw [(he ξ).1,hZ ξ]
    simp only [hdp,closedDatumExtension_apply _ x (subset_closure hx),
      BoundedContinuousFunction.add_apply,(he ξ).2.1]
    rfl
  · apply isH01Poisson_source_congr hΩ hV
    intro x hx
    rw [(he ξ).1,hZ ξ]
    simp only [hdp,hdk,closedDatumExtension_apply _ x (subset_closure hx),
      BoundedContinuousFunction.add_apply,(he ξ).2.1]
    rfl

end PlanarArxiv.Construction
