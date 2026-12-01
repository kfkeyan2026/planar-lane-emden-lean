import NormalizedBoundaryIndicatorGreen
import NormalizedBoundaryLocalPoisson

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PlanarPDE.NormalizedBoundary
open GreenQuotient RadialPower.ProjectedLinear RadialPower.ProjectionWeak
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The true indicator-source potential is classical inside the arbitrary
open source set, with the exact constant Poisson equation. -/
theorem indicator_green_local_barrier (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Set E, IsOpen A → A ⊆ D.region →
      ∃ τ : E → ℝ, Continuous τ ∧ ContDiffOn ℝ 2 τ A ∧
        (∀ x ∈ A, -Laplacian.laplacian τ x = 1) ∧
        (∀ x ∈ closure D.region, 0 ≤ τ x) ∧
        (∀ x ∈ closure D.region, τ x ≤ C*Real.sqrt (volume.real A)) := by
  obtain ⟨C,hC,hbound⟩ := indicator_green_small_set_bound D hg
  refine ⟨C,hC,?_⟩
  intro A hA hsub
  obtain ⟨τ,hτ,hP,hn,hbnd⟩ := hbound A hA.measurableSet hsub
  have hd : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ A → (∫ x in A, τ x*Laplacian.laplacian φ x) =
        -(∫ x in A, (1:ℝ)*φ x) := by
    intro φ hφ hc hs
    have hzero (x : E) (hx : x ∉ A) : φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
    have hLzero (x : E) (hx : x ∉ A) : Laplacian.laplacian φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx
        (hs (DifferentialGeometry.Analysis.tsupport_laplacian_subset φ h)))
    have hp := isH01Poisson_distribution D.isOpen
      (D.compact.isBounded.subset subset_closure) hP ⟨hφ,hc,hs.trans hsub⟩
    have hL : (∫ x in D.region, τ x*Laplacian.laplacian φ x) =
        ∫ x in A, τ x*Laplacian.laplacian φ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [hLzero x (fun h => hx (hsub h)),mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [hLzero x hx,mul_zero])]
    have hF : (∫ x in D.region, A.indicator (fun _ => (1:ℝ)) x*φ x) =
        ∫ x in A, (1:ℝ)*φ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [hzero x (fun h => hx (hsub h)),mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [hzero x hx,mul_zero])]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      dsimp only
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
      · rw [hzero x hx,mul_zero,mul_zero]
    rw [hL,hF] at hp
    exact hp
  obtain ⟨hc,hEq⟩ := local_continuous_distribution_C1_classical hA hτ contDiffOn_const hd
  exact ⟨τ,hτ,hc,hEq,hn,hbnd⟩

end PlanarPDE.NormalizedBoundary
