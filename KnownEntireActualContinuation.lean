import KnownEntireCompactContinuation
import KnownEntireReflectionHopf

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarPDE.KnownEntire
open NormalizedBoundary

/-- Strict reflection at a plane persists on a fixed interval to its right.
The compact part follows from the actual Hopf derivative; the exterior is
controlled by the finite-mass supersolution. -/
theorem actual_strict_reflection_continuation {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀ x, -Laplacian.laplacian u x = Real.exp (v x))
    (hpv : ∀ x, -Laplacian.laplacian v x = Real.exp (u x))
    (hiu : Integrable (fun x => Real.exp (u x)))
    (hiv : Integrable (fun x => Real.exp (v x)))
    {e : Plane} {s : ℝ} (he : ‖e‖ = 1)
    (hs : ∀ x, ⟪e,x⟫_ℝ < s →
      u x < u (planeReflection e s x) ∧ v x < v (planeReflection e s x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, s ≤ t → t ≤ s + δ → EntireReflectedOrder u v e t := by
  obtain ⟨R,hR,houtside⟩ :=
    actual_entire_exterior_reflection_comparison hu hv hpu hpv hiu hiv
  have hRp : 0 < R := by linarith
  have hn := strict_reflection_positive_normal hu hv hpu hpv he hs
  obtain ⟨δu,hδu,hU⟩ := compact_reflection_continuation hu he
    (fun x hx => (hs x hx).1) (fun x hx => (hn x hx).1) hRp
  obtain ⟨δv,hδv,hV⟩ := compact_reflection_continuation hv he
    (fun x hx => (hs x hx).2) (fun x hx => (hn x hx).2) hRp
  refine ⟨min δu δv,lt_min hδu hδv,?_⟩
  intro t hst ht
  have htu : t ≤ s + δu := by linarith [min_le_left δu δv]
  have htv : t ≤ s + δv := by linarith [min_le_right δu δv]
  have hball (x : Plane) (hx : ‖x‖ ≤ R) (hxt : ⟪e,x⟫_ℝ ≤ t) :
      u x ≤ u (planeReflection e t x) ∧ v x ≤ v (planeReflection e t x) :=
    ⟨hU t hst htu x hx hxt,hV t hst htv x hx hxt⟩
  let D : Set Plane := {x | ⟪e,x⟫_ℝ < t ∧ R < ‖x‖}
  have hc : Continuous (fun x : Plane => ⟪e,x⟫_ℝ) :=
    continuous_const.inner continuous_id
  have hD : IsOpen D := (isOpen_lt hc continuous_const).inter
    (isOpen_lt continuous_const continuous_norm)
  have hcl : closure D ⊆ {x | ⟪e,x⟫_ℝ ≤ t ∧ R ≤ ‖x‖} := by
    apply closure_minimal
    · exact fun x hx => ⟨hx.1.le,hx.2.le⟩
    · exact (isClosed_le hc continuous_const).inter
        (isClosed_le continuous_const continuous_norm)
  have hf (x : Plane) (hx : x ∈ frontier D) :
      u x ≤ u (planeReflection e t x) ∧ v x ≤ v (planeReflection e t x) := by
    have hh := hcl hx.1
    rcases lt_or_eq_of_le hh.1 with hxt|hxt
    · have hnD : x ∉ D := by
        simpa only [hD.interior_eq] using hx.2
      have hr : ‖x‖ ≤ R := by
        by_contra hnr
        exact hnD ⟨hxt,lt_of_not_ge hnr⟩
      exact hball x hr hh.1
    · rw [planeReflection_fixed he hxt]
      exact ⟨le_rfl,le_rfl⟩
  have hout := houtside D hD (fun x hx => (hcl hx).2) e t hf
  intro x hx
  rcases lt_or_eq_of_le hx with hxt|hxt
  · by_cases hr : ‖x‖ ≤ R
    · exact hball x hr hx
    · exact hout x (subset_closure ⟨hxt,lt_of_not_ge hr⟩)
  · rw [planeReflection_fixed he hxt]
    exact ⟨le_rfl,le_rfl⟩

end PlanarPDE.KnownEntire
