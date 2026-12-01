import ProjectionRigidNorm
import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry.Rigid
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Every actual operator jet has exactly the same norm in arbitrary rigid
coordinates. This holds for all orders, with no supplied derivative formula. -/
theorem chart_iteratedFDeriv_norm_eq (e : V ≃ₗᵢ[ℝ] V) (a : V)
    (f : V → ℝ) (x : V) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f ∘ chart e a) x‖=
      ‖iteratedFDeriv ℝ n f (chart e a x)‖ := by
  change ‖iteratedFDeriv ℝ n ((fun y => f (y+a)) ∘ e) x‖= _
  rw [e.norm_iteratedFDeriv_comp_right,iteratedFDeriv_comp_add_right]
  rfl

/-- The same original forcing bound works on the actual rigid image of a
compact chart region. All true derivatives through any fixed order are covered. -/
theorem chart_forcing_jet_bounds (e : V ≃ₗᵢ[ℝ] V) (a : V)
    {f : V → ℝ} {N : ℕ} (hf : ContDiff ℝ N f) {K : Set V} {M : ℝ}
    (hbound : ∀ y ∈ (chart e a) '' K, ∀ n : ℕ, n≤N →
      ‖iteratedFDeriv ℝ n f y‖≤M) :
    ContDiff ℝ N (f ∘ chart e a) ∧
      ∀ y ∈ K, ∀ n : ℕ, n≤N → ‖iteratedFDeriv ℝ n (f ∘ chart e a) y‖≤M := by
  refine ⟨hf.comp (chart_contDiff e a),?_⟩
  intro y hy n hn
  rw [chart_iteratedFDeriv_norm_eq]
  exact hbound (chart e a y) (mem_image_of_mem _ hy) n hn

end RadialPower.ProjectionBoundaryGeometry.Rigid
