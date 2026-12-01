import LinearLocalizedGraphHigherPoisson
import SignedGreenRoughGraphPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace ContDiff
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Localization of the original rough Poisson equation at the higher
exponent uses only genuine source and first-derivative integrability.
Neither global continuity of the datum nor higher Hessians are assumed. -/
theorem localized_small_slope_rough_poisson_even (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {Ω : Set E}, IsOpen Ω →
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ 2 χ → HasCompactSupport χ →
        (∀ t, |deriv χ t| ≤ δ) →
        ∀ {η : E → ℝ}, ContDiff ℝ ∞ η → HasCompactSupport η →
          (∀ x ∈ tsupport η, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HP) →
          ∀ {f P : E → ℝ}, MemLp f 2 (volume.restrict Ω) →
            MemLp f (2*n : ℕ) (volume.restrict Ω) → ProjectionWeak.IsH01Poisson Ω f P →
            ∀ w : DeGiorgi.MemW1pWitness 2 P Ω, WitnessAtExponent (2*n : ℕ) w →
            ∃ wv : DeGiorgi.MemW1pWitness 2
              (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x) HP,
              SecondWitnessAtExponent (2*n : ℕ) wv := by
  obtain ⟨δ,hδ,hδ1,hb⟩ := compact_small_slope_graph_secondAtExponent_even n hn
  refine ⟨δ,hδ,hδ1,?_⟩
  intro Ω hΩ χ hχ hc hχs η hη hηc hdom f P hf2 hfp hP w hw
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hS : IsOpen (euclideanGraphLift χ ⁻¹' Ω) :=
    hΩ.preimage (euclideanGraphLift_contDiff hχ1).continuous
  have hT : IsOpen HP := isOpen_lt continuous_const (by fun_prop)
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by norm_cast)
  have hlocal := SignedGreen.rough_localized_graph_poisson hΩ hT hχ hc hη hηc hdom hf2 hP
  obtain ⟨hu,hv,wu,wv,_,_,hg,heq⟩ := hlocal
  have hwu : WitnessAtExponent (2*n : ℕ) wu :=
    witnessAtExponent_of_same_function hS wu (graphW12Witness hΩ hχ hc w)
      (graphW12Witness_atExponent hΩ hχ hc w hw)
  have hfS : MemLp (f ∘ euclideanGraphLift χ) (2*n : ℕ)
      (volume.restrict (euclideanGraphLift χ ⁻¹' Ω)) :=
    hfp.comp_measurePreserving (euclideanGraphLift_restrict_measurePreserving hχ1 hΩ.measurableSet)
  have hfcomp (j : Fin 2) := graph_cutoffFlux_components_atExponent hS hχ hu wu hwu hη2 hηc j
  choose wF hwF using hfcomp
  let wFR (j : Fin 2) := (wF j).restrict hT (subset_univ HP)
  have hwFR (j : Fin 2) : WitnessAtExponent (2*n : ℕ) (wFR j) :=
    witnessAtExponent_restrict hT (subset_univ HP) (wF j) (hwF j)
  have hgp := graph_cutoffForcing_memLp hS hχ hη2 hηc hfS hwu.2
  obtain ⟨hG2,hEq⟩ := sobolev_forcing_scalar_reduction hT wv wFR (hg.restrict HP)
    (fun φ hφ wφ => (heq φ hφ wφ).2.2.2)
  have hGhigher : MemLp
      (fun x => cutoffForcing (euclideanGraphLift χ ⁻¹' Ω) (graphCoefficientField χ)
        wu.weakGrad (f ∘ euclideanGraphLift χ) η x - ∑ j, (wFR j).weakGrad x j)
      (2*n : ℕ) (volume.restrict HP) :=
    (hgp.restrict HP).sub (memLp_finsetSum _ (fun j _ => (hwFR j).2 j))
  exact ⟨wv,hb hχ hc hχs hv hηc.mul_right wv hG2 hGhigher hEq⟩

end RadialPower.ProjectedLinear
