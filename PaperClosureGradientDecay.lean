import PaperBoundaryGradientDecay
import PaperInteriorGreenHarmonic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

/-- Each point of the closed domain has a neighborhood with gradient decay.
The radius is chosen from geometry before the function sequence is supplied. -/
theorem local_closure_gradient_decay {Ω O : Set E} (hΩ : IsOpen Ω) (hO : IsOpen O)
    (hg : ∀ a ∈ frontier Ω ∩ O, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt Ω a)
    {a : E} (ha : a ∈ closure Ω ∩ O) :
    ∃ r : ℝ, 0 < r ∧ ∀ (u : ℕ → E → ℝ),
      (∀ n, ContinuousOn (u n) (closure Ω ∩ O)) →
      (∀ n, ∀ x ∈ Ω ∩ O, ContDiffAt ℝ 2 (u n) x) →
      (∀ n, ∀ x ∈ frontier Ω ∩ O, u n x=0) →
      (∀ T : Set E, IsCompact T → T ⊆ closure Ω ∩ O →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ T, |u n x| < ε) →
      (∀ T : Set E, IsCompact T → T ⊆ closure Ω ∩ O →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ω ∩ T,
          |Laplacian.laplacian (u n) x| < ε) →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ω ∩ ball a r, ‖fderiv ℝ (u n) x‖ < ε := by
  by_cases hai : a ∈ Ω
  · obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp ((hΩ.inter hO).mem_nhds ⟨hai,ha.2⟩)
    have hclosed : closedBall a (d/2) ⊆ Ω ∩ O := by
      intro x hx
      exact hball (lt_of_le_of_lt (show dist x a ≤ d/2 from hx) (by linarith))
    refine ⟨d/2,by positivity,?_⟩
    intro u hu hu2 hz hv hΔ ε hε
    have hv' : ∀ T : Set E, IsCompact T → T ⊆ Ω ∩ O →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ T, |u n x| < ε := by
      intro T hTc hT
      exact hv T hTc (fun x hx => ⟨subset_closure (hT hx).1,(hT hx).2⟩)
    have hΔ' : ∀ T : Set E, IsCompact T → T ⊆ Ω ∩ O →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ T, |Laplacian.laplacian (u n) x| < ε := by
      intro T hTc hT δ hδ
      filter_upwards [hΔ T hTc (fun x hx => ⟨subset_closure (hT hx).1,(hT hx).2⟩) δ hδ]
        with n hn x hx
      exact hn x ⟨(hT hx).1,hx⟩
    have hh := compact_gradient_decay (hΩ.inter hO) u
      (fun n x hx => (hu2 n x hx).contDiffWithinAt) hv' hΔ'
      (isCompact_closedBall a (d/2)) hclosed ε hε
    filter_upwards [hh] with n hn x hx
    exact hn x (ball_subset_closedBall hx.2)
  · have haf : a ∈ frontier Ω := ⟨ha.1,by simpa only [hΩ.interior_eq] using hai⟩
    obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds ha.2)
    have hclosed : closedBall a (d/2) ⊆ O := by
      intro x hx
      exact hball (lt_of_le_of_lt (show dist x a ≤ d/2 from hx) (by linarith))
    obtain ⟨r,hr,_,hest⟩ := BoundaryBarrier.original_C2_local_boundary_gradient_decay hΩ
      (hg a ⟨haf,ha.2⟩) (half_pos hd)
    refine ⟨r,hr,?_⟩
    intro u hu hu2 hz hv hΔ
    let T : Set E := closedBall a (d/2) ∩ closure Ω
    have hTc : IsCompact T := (isCompact_closedBall a (d/2)).inter_right isClosed_closure
    have hT : T ⊆ closure Ω ∩ O := fun x hx => ⟨hx.2,hclosed hx.1⟩
    apply hest u
    · intro n
      exact (hu n).mono (fun x hx => ⟨hx.1,hclosed (ball_subset_closedBall hx.2)⟩)
    · exact fun n x hx => hu2 n x ⟨hx.1,hclosed (ball_subset_closedBall hx.2)⟩
    · exact fun n x hx => hz n x ⟨hx.1,hclosed (ball_subset_closedBall hx.2)⟩
    · intro ε hε
      filter_upwards [hv T hTc hT ε hε] with n hn x hx
      exact hn x ⟨ball_subset_closedBall hx.2,hx.1⟩
    · intro ε hε
      filter_upwards [hΔ T hTc hT ε hε] with n hn x hx
      exact hn x ⟨hx.1,ball_subset_closedBall hx.2,subset_closure hx.1⟩

/-- Finite covering combines interior and true C2-boundary estimates. The
target compact may meet the boundary, while derivatives are evaluated only
at its interior-domain points. -/
theorem compact_closure_gradient_decay {Ω O : Set E} (hΩ : IsOpen Ω) (hO : IsOpen O)
    (hg : ∀ a ∈ frontier Ω ∩ O, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt Ω a)
    (u : ℕ → E → ℝ)
    (hu : ∀ n, ContinuousOn (u n) (closure Ω ∩ O))
    (hu2 : ∀ n, ∀ x ∈ Ω ∩ O, ContDiffAt ℝ 2 (u n) x)
    (hz : ∀ n, ∀ x ∈ frontier Ω ∩ O, u n x=0)
    (hv : ∀ T : Set E, IsCompact T → T ⊆ closure Ω ∩ O →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ T, |u n x| < ε)
    (hΔ : ∀ T : Set E, IsCompact T → T ⊆ closure Ω ∩ O →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ω ∩ T,
        |Laplacian.laplacian (u n) x| < ε)
    {S : Set E} (hSc : IsCompact S) (hS : S ⊆ closure Ω ∩ O) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ω ∩ S, ‖fderiv ℝ (u n) x‖ < ε := by
  classical
  choose r hr hlocal using fun a : S => local_closure_gradient_decay hΩ hO hg (hS a.property)
  obtain ⟨F,hcover⟩ := hSc.elim_finite_subcover (fun a : S => ball (a : E) (r a))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩)
  intro ε hε
  have hev : ∀ᶠ n in atTop, ∀ a ∈ F, ∀ x ∈ Ω ∩ ball (a : E) (r a),
      ‖fderiv ℝ (u n) x‖ < ε :=
    (eventually_all_finite F.finite_toSet).mpr
      (fun a _ => hlocal a u hu hu2 hz hv hΔ ε hε)
  filter_upwards [hev] with n hn x hx
  obtain ⟨a,ha,hxa⟩ := (by simpa only [mem_iUnion,exists_prop] using hcover hx.2 :
    ∃ a ∈ F, x ∈ ball (a : E) (r a))
  exact hn a ha x ⟨hx.1,hxa⟩

/-- The finite-atom formulation used in the concentration argument. -/
theorem compact_closure_gradient_decay_away_finite {Ω : Set E} (hΩ : IsOpen Ω)
    (hg : ∀ a ∈ frontier Ω, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt Ω a)
    (F : Finset E) (u : ℕ → E → ℝ)
    (hu : ∀ n, ContinuousOn (u n) (closure Ω \ (F : Set E)))
    (hu2 : ∀ n, ∀ x ∈ Ω \ (F : Set E), ContDiffAt ℝ 2 (u n) x)
    (hz : ∀ n, ∀ x ∈ frontier Ω, u n x=0)
    (hv : ∀ T : Set E, IsCompact T → T ⊆ closure Ω \ (F : Set E) →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ T, |u n x| < ε)
    (hΔ : ∀ T : Set E, IsCompact T → T ⊆ closure Ω \ (F : Set E) →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ω ∩ T,
        |Laplacian.laplacian (u n) x| < ε)
    {S : Set E} (hSc : IsCompact S) (hS : S ⊆ closure Ω \ (F : Set E)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ω ∩ S, ‖fderiv ℝ (u n) x‖ < ε := by
  exact compact_closure_gradient_decay hΩ F.finite_toSet.isClosed.isOpen_compl
    (fun a ha => hg a ha.1) u hu hu2 (fun n a ha => hz n a ha.1) hv hΔ hSc hS

end PlanarArxiv.Concentration
