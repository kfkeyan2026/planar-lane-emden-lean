import SignedGreenSmoothHarmonicActual
import SignedGreenBoundedDirichletC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace RadialPower.Transport

open ProjectionWeak SignedGreen ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem two_jet_harmonic_lifting_C1_bound {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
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
  have hsourceL2 : MemLp source 2 (volume.restrict Ω) := by
    solve_by_elim [continuous_memLp_two_bounded, hsource.continuous, hΩ, hb]
  have hsource_bound (x : E) (hx : x ∈ closure Ω) :
      |source x| ≤ 2*M := by
    have hlap := norm_iteratedFDeriv_negative_laplacian_le hf x 0 (by norm_num)
    have hlap' :
        |source x| ≤ 2 * ‖iteratedFDeriv ℝ 2 f x‖ := by
      simpa only [norm_iteratedFDeriv_zero, Nat.zero_add, Real.norm_eq_abs]
        using hlap
    exact hlap'.trans (mul_le_mul_of_nonneg_left (hjet x hx 2 le_rfl)
      (by norm_num))
  obtain ⟨H₀, hH₀weak, hH₀trace, hH₀, hH₀harm, hH₀boundary⟩ :=
    smooth_classical_harmonic_replacement_exists hΩ hb hgraph hf
  have hforce :
      ∀ (wN : DeGiorgi.MemW1pWitness 2 f Ω) (v : E → ℝ),
        DeGiorgi.MemH01 v Ω →
        ∀ wv : DeGiorgi.MemW1pWitness 2 v Ω,
          IntegrableOn (fun x => source x*v x) Ω ∧
          (∫ x in Ω, ⟪wN.weakGrad x, wv.weakGrad x⟫_ℝ) =
            ∫ x in Ω, source x*v x := by
    intro wN v hv wv
    refine ⟨?_, ?_⟩
    · exact hsourceL2.integrable_mul wv.memLp
    · have he := l2_forcing_extends_to_h01 hΩ (identityCoeff Ω)
        hsourceL2 wN (by
          intro φ hφ
          rw [identityCoeff_bilinear]
          change
            (∫ x in Ω,
              ⟪wN.weakGrad x, DeGiorgi.smoothGradField φ x⟫_ℝ) =
              ∫ x in Ω, (-Laplacian.laplacian f x)*φ x
          exact witness_laplacian_test hΩ hb hf₂ wN hφ) v hv wv
      simpa only [identityCoeff_bilinear] using he
  let P : E → ℝ := fun x => f x-H₀ x
  have hP : IsH01Poisson Ω source P :=
    isH01Poisson_of_C1_harmonic_correction hΩ hb hf₁
      hforce hH₀weak hH₀trace
  have hPc : ContinuousOn P (closure Ω) :=
    hf.continuous.continuousOn.sub hH₀.continuousOn
  have hsource_ae :
      ∀ᵐ x ∂volume.restrict Ω, |source x| ≤ 2*M := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact hsource_bound x (subset_closure hx)
  obtain ⟨_hP₁, _hPboundary, hPb⟩ :=
    hbound source hsource.continuous.aestronglyMeasurable
      (2*M) (by positivity) hsource_ae P hP hPc
  have hsame : EqOn H H₀ (closure Ω) :=
    harmonic_unique_on_closure hΩ hb hH.continuousOn hH₀.continuousOn
      hHharm hH₀harm (fun x hx =>
        (hHboundary hx).trans (hH₀boundary hx).symm)
  intro x hx
  rw [hsame hx, fderivWithin_congr hsame (hsame hx)]
  have hu := finite_C4_uniqueDiffOn_closure hΩ hb hgraph x hx
  have hdf : HasFDerivWithinAt f (fderiv ℝ f x) (closure Ω) x :=
    (hf₁.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
  have hdH₀ :=
    (hH₀.differentiableOn (by norm_num) x hx).hasFDerivWithinAt
  have hdP :
      fderivWithin ℝ P (closure Ω) x =
        fderiv ℝ f x - fderivWithin ℝ H₀ (closure Ω) x :=
    (hdf.sub hdH₀).fderivWithin hu
  have hvalue : |f x| ≤ M := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      using hjet x hx 0 (by norm_num)
  have hderiv : ‖fderiv ℝ f x‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_one]
      using hjet x hx 1 (by norm_num)
  have hvalue₀ : |H₀ x| ≤ |f x| + |P x| := by
    have he : H₀ x = f x-P x := by
      dsimp [P]
      ring
    rw [he]
    exact abs_sub _ _
  have hdidentity :
      fderivWithin ℝ H₀ (closure Ω) x =
        fderiv ℝ f x - fderivWithin ℝ P (closure Ω) x := by
    rw [hdP]
    abel
  have hderiv₀ :
      ‖fderivWithin ℝ H₀ (closure Ω) x‖ ≤
        ‖fderiv ℝ f x‖ + ‖fderivWithin ℝ P (closure Ω) x‖ := by
    rw [hdidentity]
    exact norm_sub_le _ _
  have hPx := hPb x hx
  nlinarith

end RadialPower.Transport
