import NormalizedBoundaryGraphGeometry

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace PlanarPDE.NormalizedBoundary
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Unique contact with a containing sphere localizes all sufficiently
low caps, uniformly even over all unit directions. -/
theorem compact_unique_sphere_contact_cap_localization
    {K : Set V} {x₀ : V} {R : ℝ} (hK : IsCompact K) (hR : 0 < R)
    (hKR : K ⊆ closedBall (0 : V) R)
    (hstrict : ∀ x ∈ K, x ≠ x₀ → ‖x‖ < R)
    {U : Set V} (hU : U ∈ 𝓝 x₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R/4 ∧
      (∀ e : V, ‖e‖ = 1 → ∀ x ∈ K, -R ≤ ⟪e,x⟫_ℝ) ∧
      ∀ e : V, ‖e‖ = 1 → ∀ x ∈ K, ⟪e,x⟫_ℝ < -R+δ → x ∈ U := by
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hlower (e : V) (he : ‖e‖=1) (x : V) (hx : x∈K) :
      -R ≤ ⟪e,x⟫_ℝ := by
    have hn : ‖x‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hKR hx
    have hi := (abs_le.mp (abs_real_inner_le_norm e x)).1
    rw [he,one_mul] at hi
    linarith
  let A : Set V := K \ ball x₀ r
  have hA : IsCompact A := hK.diff isOpen_ball
  by_cases hne : A.Nonempty
  · obtain ⟨z,hz,hmax⟩ := hA.exists_isMaxOn hne continuous_norm.continuousOn
    have hzne : z≠x₀ := by
      intro he
      exact hz.2 (he ▸ mem_ball_self hr)
    have hgap : 0 < R-‖z‖ := sub_pos.mpr (hstrict z hz.1 hzne)
    let δ : ℝ := min (R/4) ((R-‖z‖)/2)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨δ,hδ,min_le_left _ _,hlower,?_⟩
    intro e he x hx hcap
    by_contra hxU
    have hxA : x∈A := ⟨hx,fun hb=>hxU (hrU hb)⟩
    have hxmax : ‖x‖ ≤ ‖z‖ := hmax hxA
    have hi := (abs_le.mp (abs_real_inner_le_norm e x)).1
    rw [he,one_mul] at hi
    have hd : δ ≤ (R-‖z‖)/2 := min_le_right _ _
    linarith
  · refine ⟨R/4,by positivity,le_rfl,hlower,?_⟩
    intro _e _he x hx _hcap
    apply hrU
    by_contra hxball
    exact hne ⟨x,hx,hxball⟩

end PlanarPDE.NormalizedBoundary
