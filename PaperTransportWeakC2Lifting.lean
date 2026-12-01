import TransportWeakC2Lifting
import PaperTransportHarmonicC1Lifting
import ProjectionWeakActualProjection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary

open ProjectionWeak SignedGreen ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem weak_two_jet_harmonic_C1_bound {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : E → ℝ, ContDiff ℝ 2 f →
      ∀ M : ℝ, 0 ≤ M →
      (∀ x ∈ closure Ω, ∀ n : ℕ, n ≤ 2 →
        ‖iteratedFDeriv ℝ n f x‖ ≤ M) →
      ∀ H : E → ℝ, IsWeakHarmonic Ω H →
      DeGiorgi.MemH01 (fun x => H x - f x) Ω →
      ContinuousOn H (closure Ω) →
      ContDiffOn ℝ 1 H (closure Ω) ∧
      ∀ x ∈ closure Ω,
        |H x| + ‖fderivWithin ℝ H (closure Ω) x‖ ≤ C * M := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    bounded_forcing_existing_solution_C1 hΩ hb hgraph
  refine ⟨2 + 2 * C₀, by positivity, ?_⟩
  intro f hf M hM hjet H hHweak hHtrace hHc
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  let source : E → ℝ := fun x => -Laplacian.laplacian f x
  have hsource : Continuous source := by
    exact (continuous_iff_continuousAt.mpr
      (fun x => hf.contDiffAt.continuousAt_laplacian)).neg
  have hsourceL2 : MemLp source 2 (volume.restrict Ω) :=
    continuous_memLp_two_bounded hΩ hb hsource
  have hsource_bound (x : E) (hx : x ∈ closure Ω) :
      |source x| ≤ 2 * M := by
    have hlap :
        |source x| ≤ 2 * ‖iteratedFDeriv ℝ 2 f x‖ := by
      simpa only [source, abs_neg, Real.norm_eq_abs] using
        norm_laplacian_le_two_hessian f x
    exact hlap.trans
      (mul_le_mul_of_nonneg_left (hjet x hx 2 le_rfl) (by norm_num))
  let P : E → ℝ := fun x => f x - H x
  obtain ⟨hPtrace, hPtest⟩ :=
    harmonic_replacement_difference_poisson hΩ hb hf hHweak hHtrace
  have hP : IsH01Poisson Ω source P :=
    isH01Poisson_of_compact_tests hΩ hsourceL2 hPtrace hPtest
  have hPc : ContinuousOn P (closure Ω) :=
    hf.continuous.continuousOn.sub hHc
  have hsource_ae :
      ∀ᵐ x ∂volume.restrict Ω, |source x| ≤ 2 * M := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact hsource_bound x (subset_closure hx)
  obtain ⟨hP₁, _hPboundary, hPb⟩ :=
    hbound source hsource.aestronglyMeasurable
      (2 * M) (by positivity) hsource_ae P hP hPc
  have he : H = fun x => f x - P x := by
    funext x
    dsimp [P]
    ring
  have hH₁ : ContDiffOn ℝ 1 H (closure Ω) := by
    rw [he]
    exact hf₁.contDiffOn.sub hP₁
  refine ⟨hH₁, ?_⟩
  intro x hx
  have hu := BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hgraph x hx
  have hdf : HasFDerivWithinAt f (fderiv ℝ f x) (closure Ω) x :=
    (hf₁.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
  have hdH :=
    (hH₁.differentiableOn (by norm_num) x hx).hasFDerivWithinAt
  have hdP :
      fderivWithin ℝ P (closure Ω) x =
        fderiv ℝ f x - fderivWithin ℝ H (closure Ω) x :=
    (hdf.sub hdH).fderivWithin hu
  have hvalue : |f x| ≤ M := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      hjet x hx 0 (by norm_num)
  have hderiv : ‖fderiv ℝ f x‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_one] using
      hjet x hx 1 (by norm_num)
  have hvalueH : |H x| ≤ |f x| + |P x| := by
    have hex : H x = f x - P x := congrFun he x
    rw [hex]
    exact abs_sub _ _
  have hdidentity :
      fderivWithin ℝ H (closure Ω) x =
        fderiv ℝ f x - fderivWithin ℝ P (closure Ω) x := by
    rw [hdP]
    abel
  have hderivH :
      ‖fderivWithin ℝ H (closure Ω) x‖ ≤
        ‖fderiv ℝ f x‖ + ‖fderivWithin ℝ P (closure Ω) x‖ := by
    rw [hdidentity]
    exact norm_sub_le _ _
  have hPx := hPb x hx
  nlinarith

end PlanarArxiv.Construction
