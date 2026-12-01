import PaperPlaneCompactSchauder
import OAI.Analysis.PDE.Schauder.Calculus.Boundary.Laplacian
import DifferentialGeometry.Analysis.Integration.Integral.Laplacian

/-!
# Planar flat-boundary Schauder estimate

This file proves a flat a priori estimate on the closed upper half-plane
for compactly supported classical functions whose Dirichlet trace and
Laplacian trace both vanish.
-/

noncomputable section

open Set Metric MeasureTheory InnerProductSpace
open scoped NNReal Topology

namespace PlanarArxiv.OAIBoundary

open OAI.Analysis.PDE.Schauder

private abbrev E := EuclideanSpace ℝ (Fin 2)

-- Reused verbatim from OAI Calculus/Boundary/Compact.lean (Apache-2.0).
private theorem hasCompactSupport_oddNormalExtension (e : E) (u : E → ℝ)
    (hu : HasCompactSupport u) : HasCompactSupport (oddNormalExtension e u) := by
  have hr : HasCompactSupport (u ∘ normalReflection e) := hu.comp_homeomorph (normalReflection e).toHomeomorph
  apply HasCompactSupport.intro' (hu.union hr) ((isClosed_tsupport u).union (isClosed_tsupport (u ∘ normalReflection e)))
  intro x hx
  have hx₁ : x ∉ tsupport u := fun h => hx (Or.inl h)
  have hx₂ : x ∉ tsupport (u ∘ normalReflection e) := fun h => hx (Or.inr h)
  have hu₁ := image_eq_zero_of_notMem_tsupport hx₁
  have hu₂ := image_eq_zero_of_notMem_tsupport hx₂
  simp only [Function.comp_apply] at hu₂
  simp [oddNormalExtension, hu₁, hu₂]

private theorem weak_laplacian_of_contDiff_two
    {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (φ : E → ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ y, Laplacian.laplacian φ y • f y) =
      ∫ y, φ y • Laplacian.laplacian f y := by
  symm
  exact DifferentialGeometry.Analysis.integral_smul_laplacian_eq_integral_laplacian_smul
    hφ hc (fun x _ => hf.contDiffAt)

/-- The planar flat a priori Schauder estimate with zero Dirichlet and
Laplacian traces. The constant is chosen before the function and its bounds. -/
theorem halfspace_schauder_zero_trace_forcing
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (M H : ℝ≥0),
        ContDiff ℝ 2 u →
        HasCompactSupport u →
        (∀ x, x 1 = 0 → u x = 0) →
        (∀ x, x 1 = 0 → Laplacian.laplacian u x = 0) →
        (∀ x, 0 ≤ x 1 → |u x| ≤ (M : ℝ)) →
        (∀ x, 0 ≤ x 1 → |Laplacian.laplacian u x| ≤ (M : ℝ)) →
        (∀ x, 0 ≤ x 1 → ∀ y, 0 ≤ y 1 →
          |Laplacian.laplacian u x - Laplacian.laplacian u y| ≤
            (H : ℝ) * ‖x - y‖ ^ (α : ℝ)) →
        ∀ x, 0 ≤ x 1 → ∀ y, 0 ≤ y 1 →
          ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
            ((C * (M + H) : ℝ≥0) : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
  obtain ⟨C₀, hC₀, hwhole⟩ :=
    DifferentialGeometry.Analysis.PaperPlaneCompactSchauder.exists_planar_compact_schauder_constant
      hα hα1
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro u M H hu huc hzero hlap huM hlapM hholder
  let e : E := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let U : E → ℝ := oddNormalExtension e u
  let g : E → ℝ := Laplacian.laplacian U
  have he : ‖e‖ = 1 := by simp [e]
  have hcoord (z : E) : inner ℝ e z = z 1 := by
    simp [e, EuclideanSpace.inner_single_left]
  have hU : ContDiff ℝ 2 U :=
    contDiff_odd_of_boundary_laplacian_zero (1 : Fin 2) u hu hzero hlap
  have hUc : HasCompactSupport U := hasCompactSupport_oddNormalExtension e u huc
  have hg (z : E) : g z = oddNormalExtension e (Laplacian.laplacian u) z :=
    laplacian_oddNormalExtension (1 : Fin 2) u hu hzero hlap z
  have hreflection (z : E) (hz : ¬ 0 ≤ inner ℝ e z) :
      0 ≤ normalReflection e z 1 := by
    rw [← hcoord, inner_normalReflection e z he]
    exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge hz))
  have hoddM (f : E → ℝ) (hf : ∀ z, 0 ≤ z 1 → |f z| ≤ (M : ℝ))
      (z : E) : ‖oddNormalExtension e f z‖ ≤ (M : ℝ) := by
    by_cases hz : 0 ≤ inner ℝ e z
    · simpa only [oddNormalExtension, if_pos hz, Real.norm_eq_abs] using
        hf z (by rwa [hcoord] at hz)
    · simpa only [oddNormalExtension, if_neg hz, Real.norm_eq_abs, abs_neg] using
        hf (normalReflection e z) (hreflection z hz)
  have hgM (z : E) : ‖g z‖ ≤ (M : ℝ) := by
    rw [hg]
    exact hoddM (Laplacian.laplacian u) hlapM z
  have hgdist (a b : E) :
      dist (g a) (g b) ≤ ((2 * H : ℝ≥0) : ℝ) * dist a b ^ (α : ℝ) := by
    rw [dist_eq_norm, Real.norm_eq_abs, dist_eq_norm, hg a, hg b]
    push_cast
    apply oddNormalExtension_holder e he (Laplacian.laplacian u)
      (by positivity) (by positivity)
    · intro z hz
      exact hlap z (by rwa [hcoord] at hz)
    · intro z hz w hw
      exact hholder z (by rwa [hcoord] at hz) w (by rwa [hcoord] at hw)
  have hgHolder : HolderWith (2 * H) α g := by
    intro x y
    rw [edist_dist, edist_dist]
    refine (ENNReal.ofReal_le_ofReal (hgdist x y)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((2 * H : ℝ≥0) : ℝ)),
      ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
  obtain ⟨_, hUHolder⟩ :=
    hwhole U g M (2 * H) hU.continuous hUc (hoddM u huM) hgM hgHolder
      (weak_laplacian_of_contDiff_two hU)
  have hzeroInner (z : E) (hz : inner ℝ e z = 0) : u z = 0 :=
    hzero z (by rwa [hcoord] at hz)
  have hnormal (z : E) (hz : inner ℝ e z = 0) :
      fderiv ℝ (fderiv ℝ u) z e e = 0 := by
    have hz' : z 1 = 0 := by rwa [hcoord] at hz
    rw [← laplacian_eq_normal_boundary (1 : Fin 2) u hu hzero z hz']
    exact hlap z hz'
  have hsame (z : E) (hz : 0 ≤ z 1) :
      iteratedFDeriv ℝ 2 U z = iteratedFDeriv ℝ 2 u z := by
    have hz' : 0 ≤ inner ℝ e z := by rwa [hcoord]
    have hsecond (v w : E) :
        fderiv ℝ (fderiv ℝ U) z v w = fderiv ℝ (fderiv ℝ u) z v w := by
      change fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) z v w = _
      rw [second_fderiv_oddNormalExtension e he u hu hzeroInner hnormal,
        if_pos hz']
    ext1 v
    simp only [iteratedFDeriv_two_apply, hsecond]
  have hsum : M + 2 * H ≤ 2 * (M + H) := by
    have hM : M ≤ M + M := le_add_of_nonneg_right (by positivity)
    calc
      M + 2 * H ≤ (M + M) + 2 * H := add_le_add hM le_rfl
      _ = 2 * (M + H) := by ring
  have hconstant : C₀ * (M + 2 * H) ≤ (2 * C₀) * (M + H) := by
    calc
      C₀ * (M + 2 * H) ≤ C₀ * (2 * (M + H)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 * C₀) * (M + H) := by ring
  intro x hx y hy
  have h := (hUHolder.mono hconstant).dist_le x y
  simpa only [dist_eq_norm, hsame x hx, hsame y hy] using h

end PlanarArxiv.OAIBoundary
