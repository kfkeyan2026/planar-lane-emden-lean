import KnownEntireReflectionComparison
import NormalizedBoundaryReflectionCap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarPDE.KnownEntire
open NormalizedBoundary

def EntireReflectedOrder (u v : Plane → ℝ) (e : Plane) (s : ℝ) : Prop :=
  ∀x,⟪e,x⟫_ℝ ≤ s → u x≤u (planeReflection e s x) ∧ v x≤v (planeReflection e s x)

theorem actual_entire_initial_planes {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv : ∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hiu : Integrable (fun x=>Real.exp (u x)))
    (hiv : Integrable (fun x=>Real.exp (v x))) :
    ∃R : ℝ,2≤R ∧ ∀e:Plane,‖e‖=1 → ∀s:ℝ,s≤-R → EntireReflectedOrder u v e s := by
  obtain ⟨R,hR,hcomp⟩ := actual_entire_exterior_reflection_comparison hu hv hpu hpv hiu hiv
  refine ⟨R,hR,?_⟩
  intro e he s hs
  have hout : ∀x∈closure (reflectionCap univ e s),R≤‖x‖ := by
    intro x hx
    have hh := (reflectionCap_closure_subset univ e s hx).2
    change ⟪e,x⟫_ℝ ≤ s at hh
    have hi := abs_real_inner_le_norm e x
    rw [he,one_mul] at hi
    have hn := neg_le_abs ⟪e,x⟫_ℝ
    linarith
  have hfront : ∀x∈frontier (reflectionCap univ e s),
      u x≤u (planeReflection e s x) ∧ v x≤v (planeReflection e s x) := by
    intro x hx
    rcases reflectionCap_frontier_cases isOpen_univ e s hx with hbad|heq
    · simp only [frontier_univ,mem_empty_iff_false] at hbad
    · rw [planeReflection_fixed he heq]
      exact ⟨le_rfl,le_rfl⟩
  have hc := hcomp (reflectionCap univ e s) (reflectionCap_isOpen isOpen_univ e s)
    hout e s hfront
  intro x hx
  rcases lt_or_eq_of_le hx with hlt|heq
  · exact hc x (subset_closure ⟨mem_univ x,hlt⟩)
  · rw [planeReflection_fixed he heq]
    exact ⟨le_rfl,le_rfl⟩

end PlanarPDE.KnownEntire
