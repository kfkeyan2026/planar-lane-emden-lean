import LinearTestingWeightSmooth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem radial_cutoff_tsupport {χ : ℝ→ℝ} {R : ℝ}
    (hout : ∀r,R≤r→χ r=0) (ξ : Plane) :
    tsupport (fun x : Plane=>χ ‖x-ξ‖) ⊆ Metric.closedBall ξ R := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  change χ ‖x-ξ‖≠0 at hx
  rw [Metric.mem_closedBall,dist_eq_norm]
  by_contra hh
  exact hx (hout _ (le_of_lt (lt_of_not_ge hh)))

theorem radial_cutoff_compactSupport {χ : ℝ→ℝ} {R : ℝ}
    (hout : ∀r,R≤r→χ r=0) (ξ : Plane) :
    HasCompactSupport (fun x : Plane=>χ ‖x-ξ‖) :=
  (isCompact_closedBall ξ R).of_isClosed_subset (isClosed_tsupport _)
    (radial_cutoff_tsupport hout ξ)

/-- The bound is on the nonnegative radial input and hence every physical
centre. One-sided outer support alone does not bound an arbitrary scalar
cutoff on the unused negative half-line. -/
theorem radial_cutoff_uniform_value_bound {χ : ℝ→ℝ} (hχ : Continuous χ)
    {R : ℝ} (hout : ∀r,R≤r→χ r=0) :
    ∃ B : ℝ, 0 < B ∧ (∀r,0≤r→|χ r|≤B) ∧
      ∀ ξ x : Plane,|χ ‖x-ξ‖|≤B := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=max R 0)).exists_bound_of_continuousOn
    hχ.continuousOn
  have hb (r : ℝ) (hr : 0≤r) : |χ r|≤|A|+1 := by
    by_cases hh : R≤r
    · rw [hout r hh,abs_zero]
      positivity
    · have hi : r∈Icc 0 (max R 0) :=
        ⟨hr,(le_of_lt (lt_of_not_ge hh)).trans (le_max_left _ _)⟩
      have ha := (hA r hi).trans (le_abs_self A)
      simpa only [Real.norm_eq_abs] using (ha.trans (by linarith : |A|≤|A|+1))
  exact ⟨|A|+1,by positivity,hb,fun ξ x=>hb _ (norm_nonneg _)⟩

/-- All geometric and regularity test premises follow from the actual
scalar cutoff and the closed physical ball's containment in the domain. -/
theorem actual_radial_cutoff_geometry {χ : ℝ→ℝ} (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠr in 𝓝 (0:ℝ),χ r=1) {R : ℝ} (hout : ∀r,R≤r→χ r=0)
    (ξ : Plane) {Ω : Set Plane} (hball : Metric.closedBall ξ R⊆Ω) :
    χ 0=1 ∧ ContDiff ℝ 2 (fun x : Plane=>χ ‖x-ξ‖) ∧
      HasCompactSupport (fun x : Plane=>χ ‖x-ξ‖) ∧
      tsupport (fun x : Plane=>χ ‖x-ξ‖)⊆Ω := by
  refine ⟨hnear.self_of_nhds,?_,radial_cutoff_compactSupport hout ξ,
    (radial_cutoff_tsupport hout ξ).trans hball⟩
  simpa using radial_cutoff_contDiff (n:=2) hχ hnear ξ

end RadialPower.ProjectedLinear
#print axioms RadialPower.ProjectedLinear.radial_cutoff_tsupport
#print axioms RadialPower.ProjectedLinear.radial_cutoff_compactSupport
#print axioms RadialPower.ProjectedLinear.radial_cutoff_uniform_value_bound
#print axioms RadialPower.ProjectedLinear.actual_radial_cutoff_geometry

