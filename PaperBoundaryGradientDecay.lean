import PaperBoundaryGradientOriginal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.BoundaryBarrier
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The genuine C2 boundary estimate converts local value/source convergence
into uniform decay of the actual interior derivatives all the way to the boundary.
It does not assume an extension of the derivatives to boundary points. -/
theorem original_C2_local_boundary_gradient_decay {Ω : Set E} (hΩ : IsOpen Ω) {a : E}
    (ha : PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt Ω a)
    {Rout : ℝ} (hRout : 0 < Rout) :
    ∃ r : ℝ, 0 < r ∧ r ≤ Rout ∧ ∀ (u : ℕ → E → ℝ),
      (∀ n, ContinuousOn (u n) (closure Ω ∩ ball a Rout)) →
      (∀ n, ∀ y ∈ Ω ∩ ball a Rout, ContDiffAt ℝ 2 (u n) y) →
      (∀ n, ∀ y ∈ frontier Ω ∩ ball a Rout, u n y=0) →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ closure Ω ∩ ball a Rout, |u n y| < ε) →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ Ω ∩ ball a Rout,
        |Laplacian.laplacian (u n) y| < ε) →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ω ∩ ball a r, ‖fderiv ℝ (u n) x‖ < ε := by
  obtain ⟨r,C,hr,hrR,hC,hest⟩ := original_C2_local_boundary_gradient hΩ ha hRout
  refine ⟨r,hr,hrR,?_⟩
  intro u hu hu2 hz hv hΔ ε hε
  have hs : 0 < ε/(2*C) := by positivity
  filter_upwards [hv _ hs,hΔ _ hs] with n hn hm x hx
  have hh := hest (u n) (ε/(2*C)) hs.le (hu n) (hu2 n)
    (fun y hy => (hm y hy).le) (fun y hy => (hn y hy).le) (hz n) x hx
  have he : C*(ε/(2*C))=ε/2 := by field_simp
  rw [he] at hh
  exact hh.trans_lt (by linarith)

end PlanarArxiv.BoundaryBarrier
