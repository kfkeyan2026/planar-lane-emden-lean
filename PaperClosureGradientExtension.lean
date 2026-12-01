import PaperClosureGradientDecay
import PaperC2UniqueDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

/-- The thickened compact contains an interior approach to each original point,
even when the original compact consists solely of boundary points. -/
theorem mem_closure_interior_thickened_target {Ω S : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hS : S ⊆ closure Ω) {x : E} (hx : x ∈ S) :
    x ∈ closure (Ω ∩ (closure Ω ∩ cthickening δ S)) := by
  have hh : x ∈ closure (thickening δ S ∩ Ω) :=
    isOpen_thickening.inter_closure ⟨self_subset_thickening hδ S hx,hS hx⟩
  apply closure_mono _ hh
  intro y hy
  exact ⟨hy.2,subset_closure hy.2,thickening_subset_cthickening δ S hy.1⟩

/-- Uniform interior decay on larger compact neighborhoods transfers to a true
continuous derivative representative at every boundary point. This does not
identify the ambient derivative of an arbitrary extension outside the domain. -/
theorem compact_continuous_gradient_extension_decay {Ω O : Set E} (hO : IsOpen O)
    (u : ℕ → E → ℝ) (G : ℕ → E → E →L[ℝ] ℝ)
    (hG : ∀ n, ContinuousOn (G n) (closure Ω ∩ O))
    (heq : ∀ n, ∀ x ∈ Ω ∩ O, G n x=fderiv ℝ (u n) x)
    (hdecay : ∀ T : Set E, IsCompact T → T ⊆ closure Ω ∩ O →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ω ∩ T, ‖fderiv ℝ (u n) x‖ < ε)
    {S : Set E} (hSc : IsCompact S) (hS : S ⊆ closure Ω ∩ O) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S, ‖G n x‖ < ε := by
  obtain ⟨δ,hδ,hthick⟩ := hSc.exists_cthickening_subset_open hO (fun x hx => (hS hx).2)
  let T : Set E := cthickening δ S ∩ closure Ω
  have hTc : IsCompact T := hSc.cthickening.inter_right isClosed_closure
  have hT : T ⊆ closure Ω ∩ O := fun x hx => ⟨hx.2,hthick hx.1⟩
  have hOT : Ω ∩ T ⊆ closure Ω ∩ O := fun _ hx => hT hx.2
  have hdense (x : E) (hx : x ∈ S) : x ∈ closure (Ω ∩ T) := by
    have hh := mem_closure_interior_thickened_target hδ (fun y hy => (hS hy).1) hx
    simpa only [T,inter_comm (closure Ω)] using hh
  intro ε hε
  filter_upwards [hdecay T hTc hT (ε/2) (half_pos hε)] with n hn x hx
  have : NeBot (𝓝[Ω ∩ T] x) := mem_closure_iff_nhdsWithin_neBot.mp (hdense x hx)
  have ht : Tendsto (fun y => ‖G n y‖) (𝓝[Ω ∩ T] x) (𝓝 ‖G n x‖) :=
    ((hG n x (hS hx)).mono hOT).norm
  have hb : ‖G n x‖ ≤ ε/2 := le_of_tendsto ht (by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [heq n y ⟨hy.1,(hT hy.2).2⟩]
    exact (hn y hy).le)
  exact hb.trans_lt (by linarith)

/-- With genuine closed-domain C1 regularity and geometric unique
differentiability, the representative is the actual within derivative. -/
theorem compact_within_gradient_decay {Ω O : Set E} (hΩ : IsOpen Ω) (hO : IsOpen O)
    (hUD : UniqueDiffOn ℝ (closure Ω ∩ O)) (u : ℕ → E → ℝ)
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) (closure Ω ∩ O))
    (hdecay : ∀ T : Set E, IsCompact T → T ⊆ closure Ω ∩ O →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ω ∩ T, ‖fderiv ℝ (u n) x‖ < ε)
    {S : Set E} (hSc : IsCompact S) (hS : S ⊆ closure Ω ∩ O) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      ‖fderivWithin ℝ (u n) (closure Ω ∩ O) x‖ < ε := by
  apply compact_continuous_gradient_extension_decay hO u
    (fun n => fderivWithin ℝ (u n) (closure Ω ∩ O))
    (fun n => (hu n).continuousOn_fderivWithin hUD (by norm_num)) ?_ hdecay hSc hS
  intro n x hx
  apply fderivWithin_of_mem_nhds
  exact mem_of_superset ((hΩ.inter hO).mem_nhds hx)
    (fun y hy => ⟨subset_closure hy.1,hy.2⟩)

/-- The original C2 boundary hypothesis discharges unique differentiability;
the genuine C1 premise remains explicit for the regularity-construction bridge. -/
theorem original_C2_compact_within_gradient_decay {Ω O : Set E}
    (hΩ : IsOpen Ω) (hO : IsOpen O)
    (hg : ∀ x ∈ frontier Ω, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt Ω x)
    (u : ℕ → E → ℝ) (hu : ∀ n, ContDiffOn ℝ 1 (u n) (closure Ω ∩ O))
    (hdecay : ∀ T : Set E, IsCompact T → T ⊆ closure Ω ∩ O →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ω ∩ T, ‖fderiv ℝ (u n) x‖ < ε)
    {S : Set E} (hSc : IsCompact S) (hS : S ⊆ closure Ω ∩ O) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      ‖fderivWithin ℝ (u n) (closure Ω ∩ O) x‖ < ε :=
  compact_within_gradient_decay hΩ hO
    ((BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hg).inter hO)
    u hu hdecay hSc hS

end PlanarArxiv.Concentration
