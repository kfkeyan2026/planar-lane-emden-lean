import ReducedActualCorrectionGradientFamily
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCorrectionGradientSource
import PaperCorrectionActualFamilyCoefficients
import PaperCorrectionActualFixedPoint

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedC1
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge TransportCorrection
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- For the original canonical matching family, a C1 ambient representative
of the same correction and multipliers has genuinely C1 closed spatial
gradients. The background, raw-source and testing C1 statements and the
correction Poisson equations are all supplied internally. -/
theorem actual_correction_gradients_contDiffOn {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m l u η C : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hH : 0 ≤ H)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations N Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1) :
    ∃ P : ℝ,0<P ∧ ∀ p≥P,
    ∀ d : (Icc k₀ k₁ × K) → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
    (∀ t,(d t).p=p) → (∀ t,(d t).κ=t.1) → (∀ t,(d t).ξ=t.2) →
    (∀ t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
      (fun x y => canonicalGreen hΩ hb hgraph (x,y)) t.2‖≤1) →
    ∀ w : ∀ t,ActualNonlinearCorrection (d t) χ η C,
    ∀ κ : Icc k₀ k₁,
    ∀ Z : (Fin N → E) → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ),
    (∀ ξ:K,Z ξ=((closedContinuousDatum hb (w (κ,ξ)).φ (w (κ,ξ)).hφ.continuousOn,
      closedContinuousDatum hb (w (κ,ξ)).ψ (w (κ,ξ)).hψ.continuousOn),(w (κ,ξ)).c)) →
    ContDiffOn ℝ 1 Z (interior K) →
    ∃ GU GV : (Fin N → E) → closure Ω →ᵇ (E →L[ℝ] ℝ),
      ContDiffOn ℝ 1 GU (interior K) ∧ ContDiffOn ℝ 1 GV (interior K) ∧
      ∀ ξ:K,(ξ:Fin N → E)∈interior K → ∀ x:closure Ω,
        GU ξ x=fderivWithin ℝ (w (κ,ξ)).φ (closure Ω) x ∧
        GV ξ x=fderivWithin ℝ (w (κ,ξ)).ψ (closure Ω) x := by
  classical
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨G,_hcompact,hG⟩ := exists_compact_dirichlet_operator_graph hΩ hb hgraph
  obtain ⟨P₀,hP₀,hcoeff⟩ := actual_family_coefficients_contDiffOn hΩ hb hgraph hJ hk₀ hk hH
    hK hsub hχ hnear G hG
  refine ⟨max P₀ (max 2 (2/k₀)),hP₀.trans_le (le_max_left _ _),?_⟩
  intro p hp d hdp hdk hdx htube w κ Z hZ hZc
  have hp₀ : P₀≤p := (le_max_left _ _).trans hp
  have hp2 : 2≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hkp : 2≤k₀*p := by
    have hh := (div_le_iff₀ hk₀).mp
      ((le_max_right 2 (2/k₀)).trans ((le_max_right P₀ _).trans hp))
    simpa only [mul_comm] using hh
  have hpp : 1<p := by linarith
  have hqp : 1<(κ:ℝ)*p := by
    have hh := mul_le_mul_of_nonneg_right κ.property.1 (by linarith : 0≤p)
    linarith
  obtain ⟨B,Q,SU,SV,hB,hQ,hSU,hSV,hBG,he⟩ := hcoeff p hp₀ d hdp hdk hdx htube κ
  have hzero (β : Fin N → E) (hβ : β∈interior K) :
      bcfAugmentedMap p (κ*p) hpp hqp G (closedIntegralCLM hΩ hb)
        (B β) (Q β) (B β+(Z β).1,(Z β).2)=0 := by
    let βK : K := ⟨β,interior_subset hβ⟩
    have hh := actual_correction_augmented_zero (d (κ,βK)) (w (κ,βK)) G hG (Q β)
      ((he βK).2.1)
    rw [(he βK).1,hZ βK]
    simpa only [hdp,hdk] using hh
  obtain ⟨GU,GV,hGU,hGV,heG⟩ := correction_gradient_family_contDiffOn hΩ hb hgraph
    p (κ*p) hpp hqp G hG (closedIntegralCLM hΩ hb) B Q Z SU SV
    hB hQ hZc hSU hSV (fun β _ => hBG β) hzero
  refine ⟨GU,GV,hGU,hGV,?_⟩
  intro ξ hξ x
  have heU : EqOn (closedDatumExtension (Z ξ).1.1) (w (κ,ξ)).φ (closure Ω) := by
    intro y hy
    rw [hZ ξ,closedDatumExtension_apply _ y hy]
    rfl
  have heV : EqOn (closedDatumExtension (Z ξ).1.2) (w (κ,ξ)).ψ (closure Ω) := by
    intro y hy
    rw [hZ ξ,closedDatumExtension_apply _ y hy]
    rfl
  exact ⟨((heG ξ hξ x).1).trans (fderivWithin_congr' heU x.property),
    ((heG ξ hξ x).2).trans (fderivWithin_congr' heV x.property)⟩

end PlanarArxiv.Construction
