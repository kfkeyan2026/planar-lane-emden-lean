import PaperC2ClosedLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

/-- True closed C1 approximants, pointwise convergence, and actual interior
residual-gradient convergence on larger compacts construct closed C1 for the
limit and uniform residual-gradient convergence at all boundary points. -/
theorem C2_closed_C1_of_interior_gradient_approximation {Ω O : Set E}
    (hΩ : IsOpen Ω) (hO : IsOpen O)
    (hg : ∀ x ∈ frontier Ω, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt Ω x)
    (f : ℕ → E → ℝ) (g : E → ℝ)
    (hf : ∀ n, ContDiffOn ℝ 1 (f n) (closure Ω ∩ O))
    (hgd : ∀ x ∈ Ω ∩ O, DifferentiableAt ℝ g x)
    (hfg : ∀ x ∈ closure Ω ∩ O, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (ha : ∀ T : Set E, IsCompact T → T ⊆ closure Ω ∩ O →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ω ∩ T,
        ‖fderiv ℝ (fun y => f n y-g y) x‖ < ε) :
    ContDiffOn ℝ 1 g (closure Ω ∩ O) ∧
      ∀ S : Set E, IsCompact S → S ⊆ closure Ω ∩ O →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
          ‖fderivWithin ℝ (fun y => f n y-g y) (closure Ω ∩ O) x‖ < ε := by
  have hu := (BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hg).inter hO
  have hnhds (x : E) (hx : x ∈ Ω ∩ O) : closure Ω ∩ O ∈ 𝓝 x :=
    mem_of_superset ((hΩ.inter hO).mem_nhds hx)
      (fun _ hy => ⟨subset_closure hy.1,hy.2⟩)
  let F : ℕ → E → E →L[ℝ] ℝ := fun n => fderivWithin ℝ (f n) (closure Ω ∩ O)
  have hF (n : ℕ) : ContinuousOn (F n) (closure Ω ∩ O) :=
    (hf n).continuousOn_fderivWithin hu (by norm_num)
  have hfa : ∀ T : Set E, IsCompact T → T ⊆ closure Ω ∩ O →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ω ∩ T, ‖F n x-fderiv ℝ g x‖ < ε := by
    intro T hTc hT ε hε
    filter_upwards [ha T hTc hT ε hε] with n hn x hx
    have hxO : x ∈ Ω ∩ O := ⟨hx.1,(hT hx.2).2⟩
    have hfn : DifferentiableAt ℝ (f n) x :=
      (((hf n) x (hT hx.2)).contDiffAt (hnhds x hxO)).differentiableAt (by norm_num)
    have hh := hn x hx
    change ‖fderiv ℝ (f n-g) x‖ < ε at hh
    rw [fderiv_sub hfn (hgd x hxO)] at hh
    dsimp only [F]
    rw [fderivWithin_of_mem_nhds (hnhds x hxO)]
    exact hh
  obtain ⟨G,hG⟩ := exists_closed_field_limit hO F (fderiv ℝ g) hF hfa
  have hgc := (C2_closed_local_C1_uniform_limit hΩ hO hg hf hfg hG).1
  exact ⟨hgc,fun S hSc hS => compact_within_gradient_decay hΩ hO hu
    (fun n y => f n y-g y) (fun n => (hf n).sub hgc) ha hSc hS⟩

end PlanarArxiv.Concentration
