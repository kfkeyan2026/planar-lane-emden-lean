import PaperBoundedDirichletC1
import PaperSharpClosedLaplacian
import SignedGreenSmoothHarmonicActual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace PlanarArxiv.Construction
open RadialPower PlanarPDE.NormalizedBoundary

open ProjectionWeak SignedGreen ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem two_jet_harmonic_lifting_C1_bound {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → ℝ, ContDiff ℝ 4 f →
    ∀ M : ℝ, 0 ≤ M →
    (∀ x ∈ closure Ω, ∀ n : ℕ, n ≤ 2 →
      ‖iteratedFDeriv ℝ n f x‖ ≤ M) →
    ∀ H : E → ℝ, ContDiffOn ℝ 2 H (closure Ω) → HarmonicOnNhd H Ω →
    EqOn H f (frontier Ω) →
    ∀ x ∈ closure Ω,
      |H x| + ‖fderivWithin ℝ H (closure Ω) x‖ ≤ C*M := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    bounded_forcing_existing_solution_C1 hΩ hb hgraph
  refine ⟨2 + 2*C₀, by positivity, ?_⟩
  intro f hf M hM hjet H hH hHharm hHboundary
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  let source : E → ℝ := fun x => -Laplacian.laplacian f x
  have hsource : ContDiff ℝ 2 source :=
    contDiff_negative_laplacian_of_four hf
  have hsource_bound (x : E) (hx : x ∈ closure Ω) :
      |source x| ≤ 2*M := by
    have hlap := norm_iteratedFDeriv_negative_laplacian_le hf x 0 (by norm_num)
    have hlap' :
        |source x| ≤ 2 * ‖iteratedFDeriv ℝ 2 f x‖ := by
      simpa only [norm_iteratedFDeriv_zero, Nat.zero_add, Real.norm_eq_abs]
        using hlap
    exact hlap'.trans (mul_le_mul_of_nonneg_left (hjet x hx 2 le_rfl)
      (by norm_num))
  let P : E → ℝ := fun x => f x-H x
  have hPc : ContinuousOn P (closure Ω) := hf.continuous.continuousOn.sub hH.continuousOn
  have hP : IsH01Poisson Ω source P := by
    by_cases hne : Ω.Nonempty
    · let D : PlanarPDE.Domain := ⟨Ω,hΩ,hb.isCompact_closure,hne⟩
      apply BoundaryRegularity.signed_C2_isH01Poisson D hgraph hPc
        (fun x hx => sub_eq_zero.mpr (hHboundary hx).symm)
        (fun x hx => hf₂.contDiffAt.sub (hHharm x hx).1)
        hsource.continuous.continuousOn
      intro x hx
      change -Laplacian.laplacian (f-H) x = _
      rw [hf₂.contDiffAt.laplacian_sub (hHharm x hx).1,
        (hHharm x hx).2.self_of_nhds]
      simp only [source,Pi.zero_apply,sub_zero]
    · have he : Ω=∅ := Set.not_nonempty_iff_eq_empty.mp hne
      obtain ⟨v,hv,_⟩ := l2_poisson_exists_unique hΩ hb
        (show MemLp source 2 (volume.restrict Ω) by simp [he])
      exact hv.congr_ae (by simp [Filter.EventuallyEq,he])
  have hsource_ae :
      ∀ᵐ x ∂volume.restrict Ω, |source x| ≤ 2*M := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact hsource_bound x (subset_closure hx)
  obtain ⟨_hP₁, _hPboundary, hPb⟩ :=
    hbound source hsource.continuous.aestronglyMeasurable
      (2*M) (by positivity) hsource_ae P hP hPc
  intro x hx
  have hu := BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hgraph x hx
  have hdf : HasFDerivWithinAt f (fderiv ℝ f x) (closure Ω) x :=
    (hf₁.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
  have hdH :=
    (hH.differentiableOn (by norm_num) x hx).hasFDerivWithinAt
  have hdP :
      fderivWithin ℝ P (closure Ω) x =
        fderiv ℝ f x - fderivWithin ℝ H (closure Ω) x :=
    (hdf.sub hdH).fderivWithin hu
  have hvalue : |f x| ≤ M := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      using hjet x hx 0 (by norm_num)
  have hderiv : ‖fderiv ℝ f x‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_one]
      using hjet x hx 1 (by norm_num)
  have hvalue₀ : |H x| ≤ |f x| + |P x| := by
    have he : H x = f x-P x := by
      dsimp [P]
      ring
    rw [he]
    exact abs_sub _ _
  have hdidentity :
      fderivWithin ℝ H (closure Ω) x =
        fderiv ℝ f x - fderivWithin ℝ P (closure Ω) x := by
    rw [hdP]
    abel
  have hderiv₀ :
      ‖fderivWithin ℝ H (closure Ω) x‖ ≤
        ‖fderiv ℝ f x‖ + ‖fderivWithin ℝ P (closure Ω) x‖ := by
    rw [hdidentity]
    exact norm_sub_le _ _
  have hPx := hPb x hx
  nlinarith

end PlanarArxiv.Construction

