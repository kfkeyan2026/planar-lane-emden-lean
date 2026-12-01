import PaperC2HolderLocalizedSource
import SharpSmallSupportedHalfPlaneSource

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal ContDiff
namespace PlanarArxiv.SchauderBridge
open RadialPower RadialPower.SharpSchauder
open SignedGreen DifferentialGeometry.Analysis
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- The actual localized graph equation has a supported Holder lower
source on the fixed disk. Higher weak derivatives and Morrey are obtained
from the original Poisson problem, and the same source represents every
choice of its original Sobolev witnesses, including after odd reflection. -/
theorem actual_C2Holder_graph_lower_source_flat_holder {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ {Ω : Set E},
      IsOpen Ω → Bornology.IsBounded Ω → UniqueDiffOn ℝ (closure Ω) →
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ 2 χ → HasCompactSupport χ →
        (∀ t, |deriv χ t| ≤ δ) →
      ∀ {θ : E → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        (∀ x ∈ tsupport θ, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HP) →
        EqOn θ (fun _ => 1) (ball (0:E) r ∩ HP) →
      ∀ {Kchi : ℝ≥0}, HolderOnWith Kchi α (fun x : E => deriv (deriv χ) (x 0))
        (closedBall (0:E) r ∩ {x : E | 0 ≤ x 1}) →
      ∀ {η : E → ℝ}, ContDiff ℝ 3 η → HasCompactSupport η →
        tsupport η ⊆ closedBall (0:E) (r/2) →
      ∀ {f P : E → ℝ}, Continuous f → ContDiffOn ℝ 1 P (closure Ω) →
        IsH01Poisson Ω f P →
      ∀ {Kf : ℝ≥0}, HolderOnWith Kf α f (closure Ω) →
      ∃ g : FlatHolderData α 1,
        (∀ x : E, 0 ≤ x 1 → g.1 (planeComplex x)=
          graphLowerSource χ η (f ∘ euclideanGraphLift χ) (P ∘ euclideanGraphLift χ)
            (closedBall (0:E) r ∩ {x : E | 0 ≤ x 1}) x) ∧
      ∀ wu : DeGiorgi.MemW1pWitness 2 (P ∘ euclideanGraphLift χ) (euclideanGraphLift χ ⁻¹' Ω),
      ∀ wv : DeGiorgi.MemW1pWitness 2
        (fun x => η x * (euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x) HP,
      ∀ wF : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2
        (fun x => cutoffFlux (euclideanGraphLift χ ⁻¹' Ω) (graphCoefficientField χ)
          (P ∘ euclideanGraphLift χ) η x i) univ,
      let F := fun x => cutoffForcing (euclideanGraphLift χ ⁻¹' Ω) (graphCoefficientField χ)
          wu.weakGrad (f ∘ euclideanGraphLift χ) η x -
        (∑ i : Fin 2, (wF i).weakGrad x i) - deriv (deriv χ) (x 0) * wv.weakGrad x 1
      (F =ᵐ[volume.restrict HP] fun x => g.1 (planeComplex x)) ∧
        (oddExtension F =ᵐ[volume] fun x => oddReflection (fun z => g.1 z) (planeComplex x)) := by
  obtain ⟨δ,hδ,hδ1,hH⟩ := localized_C2Holder_graph_lower_source_holder_any_exponent hα hα1
  refine ⟨δ,hδ,hδ1,?_⟩
  intro r hr hr1 Ω hΩ hb hUD χ hχ hχc hsmall θ hθ hθc hdom hθone Kchi hχH η hη hηc hηs f P hf hPC hP Kf hfH
  obtain ⟨K,hK⟩ := hH hΩ hb hUD hχ hχc hsmall hθ hθc hdom
    (show (0:ℝ) ≤ (0:E) 1 by simp) hr hθone hχH hη hf hPC hP hfH
  obtain ⟨g,hg⟩ := graph_lower_source_small_supported_extension hα hα1.le hr hr1 χ η
    (f ∘ euclideanGraphLift χ) (P ∘ euclideanGraphLift χ) hηs hK
  refine ⟨g,hg,?_⟩
  intro wu wv wF
  dsimp only
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by norm_num)
  have hgC := euclideanGraphLift_contDiff (hχ.of_le (by norm_num) : ContDiff ℝ 1 χ)
  have hmap : MapsTo (euclideanGraphLift χ) (ball (0:E) r ∩ HP) Ω := by
    intro x hx
    have hxθ : x ∈ tsupport θ := subset_closure (by
      show θ x ≠ 0
      rw [hθone hx]
      norm_num)
    exact (hdom x hxθ).mpr hx.2
  have hmcl : MapsTo (euclideanGraphLift χ)
      (closedBall (0:E) r ∩ {x : E | 0 ≤ x 1}) (closure Ω) := by
    rw [← (halfBall_geometry (c:=0) (by simp) hr).2.2.1]
    exact closure_minimal (fun x hx => subset_closure (hmap hx))
      (isClosed_closure.preimage hgC.continuous)
  have hu : ContDiffOn ℝ 1 (P ∘ euclideanGraphLift χ)
      (closedBall (0:E) r ∩ {x : E | 0 ≤ x 1}) := hPC.comp hgC.contDiffOn hmcl
  have hηb : tsupport η ⊆ ball (0:E) r :=
    hηs.trans (closedBall_subset_ball (by linarith))
  have he := graph_localized_lower_source_ae_global (f:=f ∘ euclideanGraphLift χ)
    (c:=0) (by simp) hr hχ2 hη2 hηc hηb hu hmap wu wv wF
  have he' : (fun x => cutoffForcing (euclideanGraphLift χ ⁻¹' Ω) (graphCoefficientField χ)
          wu.weakGrad (f ∘ euclideanGraphLift χ) η x -
        (∑ i : Fin 2, (wF i).weakGrad x i) - deriv (deriv χ) (x 0) * wv.weakGrad x 1)
      =ᵐ[volume.restrict HP] fun x => g.1 (planeComplex x) := by
    filter_upwards [he,ae_restrict_mem upperHalfPlane_measurable] with x hx hxHP
    exact hx.trans (hg x (show 0 < x 1 from hxHP).le).symm
  exact ⟨he',oddExtension_eq_complex_source_of_ae he'⟩

end PlanarArxiv.SchauderBridge
