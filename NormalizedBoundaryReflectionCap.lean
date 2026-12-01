import NormalizedBoundaryReflection

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology

namespace PlanarPDE.NormalizedBoundary

def reflectionCap (Ω : Set Plane) (e : Plane) (s : ℝ) : Set Plane :=
  Ω ∩ {x | ⟪e, x⟫_ℝ < s}

theorem reflectionCap_isOpen {Ω : Set Plane} (hΩ : IsOpen Ω) (e : Plane) (s : ℝ) :
    IsOpen (reflectionCap Ω e s) :=
  hΩ.inter (isOpen_lt (innerSL ℝ e).continuous continuous_const)

theorem reflectionCap_closure_subset (Ω : Set Plane) (e : Plane) (s : ℝ) :
    closure (reflectionCap Ω e s) ⊆ closure Ω ∩ {x | ⟪e, x⟫_ℝ ≤ s} := by
  refine subset_inter (closure_mono inter_subset_left) ?_
  apply closure_minimal ?_ (isClosed_le (innerSL ℝ e).continuous continuous_const)
  intro x hx
  exact (show ⟪e, x⟫_ℝ < s from hx.2).le

theorem reflectionCap_frontier_cases {Ω : Set Plane} (hΩ : IsOpen Ω)
    (e : Plane) (s : ℝ) {x : Plane} (hx : x ∈ frontier (reflectionCap Ω e s)) :
    x ∈ frontier Ω ∨ ⟪e, x⟫_ℝ = s := by
  have hc := reflectionCap_closure_subset Ω e s hx.1
  by_cases hxi : x ∈ Ω
  · right
    apply le_antisymm hc.2
    by_contra hbad
    have hh : x ∈ reflectionCap Ω e s := ⟨hxi, lt_of_not_ge hbad⟩
    exact hx.2 (by simpa only [(reflectionCap_isOpen hΩ e s).interior_eq] using hh)
  · left
    exact ⟨hc.1, by simpa only [hΩ.interior_eq] using hxi⟩

theorem Solution.reflection_boundary_order {Ω : Domain} {p q : ℝ}
    (S : Solution Ω p q) {e : Plane} (he : ‖e‖ = 1) (s : ℝ)
    (hreflect : MapsTo (planeReflection e s) (reflectionCap Ω.region e s) Ω.region) :
    ∀ x ∈ frontier (reflectionCap Ω.region e s),
      S.u x ≤ S.u (planeReflection e s x) ∧ S.v x ≤ S.v (planeReflection e s x) := by
  intro x hx
  rcases reflectionCap_frontier_cases Ω.isOpen e s hx with ho | hh
  · have hr := hreflect.closure (planeReflection_contDiff e s).continuous hx.1
    rw [S.boundary_u x ho, S.boundary_v x ho]
    exact ⟨nonneg_on_closure Ω S.positive_u S.boundary_u hr,
      nonneg_on_closure Ω S.positive_v S.boundary_v hr⟩
  · rw [planeReflection_fixed he hh]
    exact ⟨le_rfl, le_rfl⟩

/-- The initial reflected comparison for an actual positive Dirichlet solution.
Reflection inclusion is geometric; all PDE, coefficient and boundary-order data
are obtained from the same solution. -/
theorem Solution.reflection_comparison_in_narrow_cap {Ω : Domain} {p q : ℝ}
    (S : Solution Ω p q) (hp : 1 < p) (hq : 1 < q)
    {e : Plane} (he : ‖e‖ = 1) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (hreflect : MapsTo (planeReflection e s) (reflectionCap Ω.region e s) Ω.region)
    (hstrip : ∀ x ∈ closure (reflectionCap Ω.region e s), |⟪e, x⟫_ℝ - s| ≤ h)
    (hsmall : (p * (max (peak Ω S.u) (peak Ω S.v)) ^ (p - 1) +
      q * (max (peak Ω S.u) (peak Ω S.v)) ^ (q - 1)) * h ^ 2 < 1) :
    ∀ x ∈ closure (reflectionCap Ω.region e s),
      S.u x ≤ S.u (planeReflection e s x) ∧ S.v x ≤ S.v (planeReflection e s x) := by
  let cap := reflectionCap Ω.region e s
  let M := max (peak Ω S.u) (peak Ω S.v)
  have hsub : closure cap ⊆ closure Ω.region :=
    fun _ hx => (reflectionCap_closure_subset Ω.region e s hx).1
  have hrsub : MapsTo (planeReflection e s) (closure cap) (closure Ω.region) :=
    hreflect.closure (planeReflection_contDiff e s).continuous
  have hMc : 0 ≤ M := (peak_pos Ω S.continuous_u S.positive_u).le.trans (le_max_left _ _)
  have hu (y : Plane) (hy : y ∈ Ω.region) : S.u y ∈ Icc 0 M :=
    ⟨(S.positive_u y hy).le, (le_peak Ω S.continuous_u (subset_closure hy)).trans
      (le_max_left _ _)⟩
  have hv (y : Plane) (hy : y ∈ Ω.region) : S.v y ∈ Icc 0 M :=
    ⟨(S.positive_v y hy).le, (le_peak Ω S.continuous_v (subset_closure hy)).trans
      (le_max_right _ _)⟩
  apply lane_emden_comparison_in_strip (reflectionCap_isOpen Ω.isOpen e s)
    (Ω.compact.isBounded.subset (fun _ hx => subset_closure hx.1)) hp hq hMc he hh
    hsmall hstrip (S.continuous_u.mono hsub)
    (S.continuous_u.comp (planeReflection_contDiff e s).continuous.continuousOn hrsub)
    (S.continuous_v.mono hsub)
    (S.continuous_v.comp (planeReflection_contDiff e s).continuous.continuousOn hrsub)
    (fun x hx => S.smooth_u x hx.1)
    (fun x hx => (S.smooth_u _ (hreflect hx)).comp x
      ((planeReflection_contDiff e s).contDiffAt.of_le (by norm_num)))
    (fun x hx => S.smooth_v x hx.1)
    (fun x hx => (S.smooth_v _ (hreflect hx)).comp x
      ((planeReflection_contDiff e s).contDiffAt.of_le (by norm_num)))
  · intro x hx
    exact ⟨hu x hx.1, hu _ (hreflect hx), hv x hx.1, hv _ (hreflect hx)⟩
  · intro x hx
    exact ⟨S.equation_u x hx.1, S.equation_v x hx.1⟩
  · intro x hx
    exact Solution.reflected_equations S e s (hreflect hx)
  · exact Solution.reflection_boundary_order S he s hreflect

end PlanarPDE.NormalizedBoundary
