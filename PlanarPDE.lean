import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Compact
import DifferentialGeometry.Analysis.Elliptic.Euclidean.MaximumPrinciple

open Set Filter InnerProductSpace DifferentialGeometry.Analysis
open scoped Topology

namespace PlanarPDE

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The comparisons below need only bounded open nonempty domains, so the
manuscript's connected C⁴ domains satisfy a stronger geometric assumption. -/
structure Domain where
  region : Set Plane
  isOpen : IsOpen region
  compact : IsCompact (closure region)
  nonempty : region.Nonempty

/-- Actual positive classical solutions of the manuscript's equations.
No maximum principle, comparison, energy identity or existence is an input. -/
structure Solution (D : Domain) (p q : ℝ) where
  u : Plane → ℝ
  v : Plane → ℝ
  continuous_u : ContinuousOn u (closure D.region)
  continuous_v : ContinuousOn v (closure D.region)
  smooth_u : ∀ x ∈ D.region, ContDiffAt ℝ 2 u x
  smooth_v : ∀ x ∈ D.region, ContDiffAt ℝ 2 v x
  positive_u : ∀ x ∈ D.region, 0 < u x
  positive_v : ∀ x ∈ D.region, 0 < v x
  boundary_u : ∀ x ∈ frontier D.region, u x = 0
  boundary_v : ∀ x ∈ frontier D.region, v x = 0
  equation_u : ∀ x ∈ D.region, -Laplacian.laplacian u x = (v x) ^ p
  equation_v : ∀ x ∈ D.region, -Laplacian.laplacian v x = (u x) ^ q

noncomputable def peak (D : Domain) (f : Plane → ℝ) : ℝ := sSup (f '' closure D.region)

lemma peak_attained (D : Domain) {f : Plane → ℝ}
    (hf : ContinuousOn f (closure D.region)) :
    ∃ x ∈ closure D.region, f x = peak D f ∧ IsMaxOn f (closure D.region) x := by
  obtain ⟨x,hx,hmax⟩ := D.compact.exists_isMaxOn D.nonempty.closure hf
  refine ⟨x,hx,?_,hmax⟩
  exact (IsGreatest.csSup_eq ⟨mem_image_of_mem f hx, by
    rintro y ⟨z,hz,rfl⟩
    exact hmax hz⟩).symm

lemma le_peak (D : Domain) {f : Plane → ℝ}
    (hf : ContinuousOn f (closure D.region)) {x : Plane} (hx : x ∈ closure D.region) :
    f x ≤ peak D f := by
  obtain ⟨y,hy,heq,hmax⟩ := peak_attained D hf
  rw [← heq]
  exact hmax hx

lemma mem_frontier_of_not_mem (D : Domain) {x : Plane}
    (hx : x ∈ closure D.region) (hnot : x ∉ D.region) : x ∈ frontier D.region := by
  exact ⟨hx, by simpa only [D.isOpen.interior_eq] using hnot⟩

lemma nonneg_on_closure (D : Domain) {f : Plane → ℝ}
    (hp : ∀ x ∈ D.region, 0 < f x)
    (hb : ∀ x ∈ frontier D.region, f x = 0)
    {x : Plane} (hx : x ∈ closure D.region) : 0 ≤ f x := by
  by_cases h : x ∈ D.region
  · exact (hp x h).le
  · rw [hb x (mem_frontier_of_not_mem D hx h)]

lemma peak_pos (D : Domain) {f : Plane → ℝ}
    (hf : ContinuousOn f (closure D.region)) (hp : ∀ x ∈ D.region, 0 < f x) :
    0 < peak D f := by
  obtain ⟨x,hx⟩ := D.nonempty
  exact (hp x hx).trans_le (le_peak D hf (subset_closure hx))

/-- A positive global maximum is attained in the interior when boundary values
are nonpositive. This is a proved extreme-value fact, not a PDE assumption. -/
lemma positive_maximum_interior (D : Domain) {f : Plane → ℝ}
    (hf : ContinuousOn f (closure D.region))
    (hb : ∀ x ∈ frontier D.region, f x ≤ 0)
    {z : Plane} (hz : z ∈ closure D.region) (hpos : 0 < f z) :
    ∃ x ∈ D.region, IsLocalMax f x ∧ f z ≤ f x ∧ 0 < f x := by
  obtain ⟨x,hx,hmax⟩ := D.compact.exists_isMaxOn ⟨z,hz⟩ hf
  have hp : 0 < f x := hpos.trans_le (hmax hz)
  have hin : x ∈ D.region := by
    by_contra h
    exact (not_lt_of_ge (hb x (mem_frontier_of_not_mem D hx h))) hp
  exact ⟨x,hin,hmax.isLocalMax (mem_of_superset (D.isOpen.mem_nhds hin) subset_closure),
    hmax hz,hp⟩

lemma nonpos_of_laplacian_positive_on_positive (D : Domain) {f : Plane → ℝ}
    (hf : ContinuousOn f (closure D.region))
    (hd : ∀ x ∈ D.region, ContDiffAt ℝ 2 f x)
    (hb : ∀ x ∈ frontier D.region, f x ≤ 0)
    (hΔ : ∀ x ∈ D.region, 0 < f x → 0 < Laplacian.laplacian f x) :
    ∀ x ∈ closure D.region, f x ≤ 0 := by
  intro z hz
  by_contra hn
  obtain ⟨x,hx,hmax,_,hp⟩ := positive_maximum_interior D hf hb hz (lt_of_not_ge hn)
  exact (not_lt_of_ge (laplacian_nonpos_of_localMax (hd x hx) hmax)) (hΔ x hx hp)

def Solution.exchange {D : Domain} {p q : ℝ} (s : Solution D p q) : Solution D q p where
  u := s.v
  v := s.u
  continuous_u := s.continuous_v
  continuous_v := s.continuous_u
  smooth_u := s.smooth_v
  smooth_v := s.smooth_u
  positive_u := s.positive_v
  positive_v := s.positive_u
  boundary_u := s.boundary_v
  boundary_v := s.boundary_u
  equation_u := s.equation_v
  equation_v := s.equation_u

end PlanarPDE

#print axioms PlanarPDE.positive_maximum_interior
#print axioms PlanarPDE.nonpos_of_laplacian_positive_on_positive
