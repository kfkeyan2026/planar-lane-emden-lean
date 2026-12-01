import PaperC2UniformGradient
import PaperC2HarmonicLiftC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set InnerProductSpace
open DifferentialGeometry.Analysis
open RadialPower.ProjectionWeak
open scoped ContDiff

namespace PlanarArxiv.BoundaryRegularity

local notation "E" => PlanarPDE.Plane
local notation "Δ" => Laplacian.laplacian

/-- A domain-dependent constant bounds the closed-domain derivative of the
actual Perron lift linearly in a common bound for the data, its first
derivative, and its interior Laplacian. -/
theorem perron_harmonic_lift_closed_C1_uniform_bound (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region,
      PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (g : E → ℝ) (M : ℝ), ContDiff ℝ 2 g → 0 ≤ M →
        (∀ x ∈ closure D.region, |g x| ≤ M) →
        (∀ x ∈ closure D.region, ‖fderiv ℝ g x‖ ≤ M) →
        (∀ x ∈ D.region, |Δ g x| ≤ M) →
        ∃ h : E → ℝ,
          h = PDELibNextR7.MovingProjection.lift (Perron.domain D hg)
            (g ∘ RadialPower.ProjectedLinear.complexPlaneIsometry) ∘
              RadialPower.ProjectedLinear.complexPlaneIsometry.symm ∧
          EqOn h g (frontier D.region) ∧
          (∀ x ∈ D.region, ContDiffAt ℝ 2 h x ∧ Δ h x = 0) ∧
          ContDiffOn ℝ 1 h (closure D.region) ∧
          IsH01Poisson D.region (fun x => -Δ g x) (g - h) ∧
          (∀ x ∈ closure D.region, |h x| ≤ M) ∧
          (∀ x ∈ closure D.region,
            ‖fderivWithin ℝ h (closure D.region) x‖ ≤ C * M) := by
  obtain ⟨C₀, hC₀, hgradient⟩ :=
    PlanarArxiv.Concentration.original_C2_uniform_within_gradient_bound D hg
  have hUD : UniqueDiffOn ℝ (closure D.region) :=
    PlanarArxiv.BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hg
  refine ⟨1 + 2 * C₀, by linarith, ?_⟩
  intro g M hg2 hM hgval hgderiv hgΔ
  obtain ⟨h, hlift, htrace, hinside, hclosed, hprojection⟩ :=
    perron_harmonic_lift_closed_C1 D hg hg2
  have hupper : ∀ x ∈ closure D.region, h x ≤ M := by
    apply le_of_laplacian_nonneg_of_le_frontier D.compact
      hclosed.continuousOn.upperSemicontinuousOn
    · intro x hx
      rw [D.isOpen.interior_eq] at hx
      exact (hinside x hx).1
    · intro x hx
      rw [D.isOpen.interior_eq] at hx
      rw [(hinside x hx).2]
    · intro x hx
      rw [htrace hx]
      exact (abs_le.mp (hgval x (frontier_subset_closure hx))).2
  have hnegUpper : ∀ x ∈ closure D.region, (-h) x ≤ M := by
    apply le_of_laplacian_nonneg_of_le_frontier D.compact
      hclosed.continuousOn.neg.upperSemicontinuousOn
    · intro x hx
      rw [D.isOpen.interior_eq] at hx
      exact (hinside x hx).1.neg
    · intro x hx
      rw [D.isOpen.interior_eq] at hx
      simp only [laplacian_neg, Pi.neg_apply, (hinside x hx).2, neg_zero, le_refl]
    · intro x hx
      change -h x ≤ M
      rw [htrace hx]
      have hh := (abs_le.mp (hgval x (frontier_subset_closure hx))).1
      linarith
  have hval (x : E) (hx : x ∈ closure D.region) : |h x| ≤ M :=
    abs_le.mpr ⟨by have hh := hnegUpper x hx; change -h x ≤ M at hh; linarith, hupper x hx⟩
  let P : E → ℝ := g - h
  have hgclosed : ContDiffOn ℝ 1 g (closure D.region) :=
    (hg2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffOn
  have hPclosed : ContDiffOn ℝ 1 P (closure D.region) :=
    hgclosed.sub hclosed
  have hPinside (x : E) (hx : x ∈ D.region) : ContDiffAt ℝ 2 P x :=
    hg2.contDiffAt.sub (hinside x hx).1
  have hPzero (x : E) (hx : x ∈ frontier D.region) : P x = 0 := by
    change g x - h x = 0
    rw [htrace hx, sub_self]
  have hPval (x : E) (hx : x ∈ closure D.region) : |P x| ≤ 2 * M := by
    change |g x - h x| ≤ 2 * M
    calc
      |g x - h x| ≤ |g x| + |h x| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (g x) (-h x)
      _ ≤ 2 * M := by linarith [hgval x hx, hval x hx]
  have hPΔ (x : E) (hx : x ∈ D.region) : |Δ P x| ≤ 2 * M := by
    change |Δ (g - h) x| ≤ 2 * M
    have hgAt : ContDiffAt ℝ 2 g x := hg2.contDiffAt
    rw [hgAt.laplacian_sub (hinside x hx).1, (hinside x hx).2, sub_zero]
    exact (hgΔ x hx).trans (by linarith)
  have hPgrad :=
    hgradient P (2 * M) (by linarith) hPclosed hPinside hPzero hPval hPΔ
  have hrecover : g - P = h := by
    funext x
    change g x - (g x - h x) = h x
    ring
  refine ⟨h, hlift, htrace, hinside, hclosed, hprojection, hval, ?_⟩
  intro x hx
  have hdg : DifferentiableAt ℝ g x :=
    hg2.contDiffAt.differentiableAt (by norm_num)
  have hdP : DifferentiableWithinAt ℝ P (closure D.region) x :=
    (hPclosed x hx).differentiableWithinAt (by norm_num)
  have hderiv :
      fderivWithin ℝ h (closure D.region) x =
        fderiv ℝ g x - fderivWithin ℝ P (closure D.region) x := by
    rw [← hrecover]
    exact (hdg.hasFDerivAt.hasFDerivWithinAt.sub hdP.hasFDerivWithinAt).fderivWithin
      (hUD x hx)
  rw [hderiv]
  calc
    ‖fderiv ℝ g x - fderivWithin ℝ P (closure D.region) x‖ ≤
        ‖fderiv ℝ g x‖ + ‖fderivWithin ℝ P (closure D.region) x‖ :=
      norm_sub_le _ _
    _ ≤ M + C₀ * (2 * M) := add_le_add (hgderiv x hx) (hPgrad x hx)
    _ = (1 + 2 * C₀) * M := by ring

end PlanarArxiv.BoundaryRegularity
