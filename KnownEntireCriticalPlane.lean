import KnownEntirePlaneOrder

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarPDE.KnownEntire
open NormalizedBoundary

/-- The supremum argument for the actual moving-plane family. Initial
comparison and genuine strict continuation are explicit interfaces. -/
theorem critical_reflection_plane_exists {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀ x, -Laplacian.laplacian u x = Real.exp (v x))
    (hpv : ∀ x, -Laplacian.laplacian v x = Real.exp (u x))
    (hinf : Tendsto u (cocompact Plane) atBot) {x₀ : Plane}
    (hmax : IsMaxOn u univ x₀) {e : Plane} (he : ‖e‖ = 1)
    (hstart : ∃ R : ℝ, ∀ t ≤ R, EntireReflectedOrder u v e t)
    (hcontinuation : ∀ s : ℝ,
      (∀ x, ⟪e,x⟫_ℝ < s →
        u x < u (planeReflection e s x) ∧ v x < v (planeReflection e s x)) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t, s ≤ t → t ≤ s+δ → EntireReflectedOrder u v e t) :
    ∃ s : ℝ,
      (∀ x, u (planeReflection e s x) = u x ∧ v (planeReflection e s x) = v x) ∧
      (∀ t < s, ∀ x, ⟪e,x⟫_ℝ < t →
        u x < u (planeReflection e t x) ∧ v x < v (planeReflection e t x)) := by
  obtain ⟨R,hR⟩ := hstart
  let J : Set ℝ := {s | ∀ t ≤ s, EntireReflectedOrder u v e t}
  have hne : J.Nonempty := ⟨R,hR⟩
  have hb : BddAbove J := ⟨⟪e,x₀⟫_ℝ,fun s hs =>
    interval_of_reflected_orders_bounded hu hv hpu hpv hinf hmax he hs⟩
  let s := sSup J
  have hleft (t : ℝ) (ht : t < s) : EntireReflectedOrder u v e t := by
    obtain ⟨a,ha,hta⟩ := exists_lt_of_lt_csSup hne ht
    exact ha t hta.le
  have horder : EntireReflectedOrder u v e s :=
    reflected_order_of_all_left_planes hu.continuous hv.continuous he hleft
  have hsym : ∀ x, u (planeReflection e s x) = u x ∧ v (planeReflection e s x) = v x := by
    rcases entire_reflection_order_alternative hu hv hpu hpv he horder with heq|hstrict
    · exact heq
    · obtain ⟨δ,hδ,hcontinue⟩ := hcontinuation s hstrict
      have hm : s+δ ∈ J := by
        intro t ht
        rcases lt_or_ge t s with hts|hst
        · exact hleft t hts
        · exact hcontinue t hst ht
      have hh : s+δ ≤ s := le_csSup hb hm
      exact False.elim (by linarith)
  refine ⟨s,hsym,?_⟩
  intro t ht
  rcases entire_reflection_order_alternative hu hv hpu hpv he (hleft t ht) with heq|hstrict
  · have hts := reflection_plane_unique_of_negative_infinity hinf he
      (fun x => (heq x).1) (fun x => (hsym x).1)
    exact False.elim (by linarith)
  · exact hstrict

end PlanarPDE.KnownEntire
