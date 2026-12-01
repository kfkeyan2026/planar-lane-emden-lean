import NormalizedBoundaryKelvinSystem
import NormalizedBoundaryWeightedMaximum
import NormalizedBoundaryReflectionCap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open Set Filter InnerProductSpace MeasureTheory
open scoped Topology
namespace PlanarPDE.NormalizedBoundary

/-- Strict Kelvin-weight improvement along a plane that has not reached the
inversion center. Both the sign and the strictness are geometric identities. -/
theorem kelvinWeight_reflection_strict {e : Plane} (he : ‖e‖ = 1)
    {s R : ℝ} (hs : s < 0) (hR : 0 < R) {x : Plane}
    (hxcap : ⟪e,x⟫_ℝ < s) (hrx : planeReflection e s x ≠ 0) :
    kelvinWeight 0 R x < kelvinWeight 0 R (planeReflection e s x) := by
  have hsq : ‖planeReflection e s x‖ ^ 2 < ‖x‖ ^ 2 := by
    rw [planeReflection_norm_sq he]
    have hm := mul_neg_of_neg_of_pos hs (sub_pos.mpr hxcap)
    nlinarith
  have hn : ‖planeReflection e s x‖ < ‖x‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  unfold kelvinWeight
  simp only [dist_zero_right]
  exact pow_lt_pow_left₀
    (div_lt_div_of_pos_left hR (norm_pos_iff.mpr hrx) hn)
    (div_nonneg hR.le (norm_nonneg _)) (by norm_num)

theorem planeReflection_joint_continuous (e : Plane) :
    Continuous (fun z : ℝ × Plane => planeReflection e z.1 z.2) := by
  unfold planeReflection
  exact ((continuous_const.mul continuous_fst).smul continuous_const).add
    (((ℝ ∙ e)ᗮ.reflection).continuous.comp continuous_snd)

/-- Actual weighted Dirichlet equations, stated for continuous representatives.
This record contains no reflected comparison or geometric travel assertion. -/
structure KelvinDirichletPair (Ω : Set Plane) (R p q : ℝ) where
  u : Plane → ℝ
  v : Plane → ℝ
  continuous_u : Continuous u
  continuous_v : Continuous v
  smooth_u : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x
  smooth_v : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x
  positive_u : ∀ x ∈ Ω, 0 < u x
  positive_v : ∀ x ∈ Ω, 0 < v x
  boundary_u : ∀ x ∈ frontier Ω, u x = 0
  boundary_v : ∀ x ∈ frontier Ω, v x = 0
  equation_u : ∀ x ∈ Ω, -Laplacian.laplacian u x = kelvinWeight 0 R x * (v x) ^ p
  equation_v : ∀ x ∈ Ω, -Laplacian.laplacian v x = kelvinWeight 0 R x * (u x) ^ q

namespace KelvinDirichletPair
variable {Ω : Set Plane} {R p q : ℝ} (S : KelvinDirichletPair Ω R p q)

def ReflectedOrder (e : Plane) (s : ℝ) : Prop :=
  ∀ x ∈ reflectionCap Ω e s,
    S.u x ≤ S.u (planeReflection e s x) ∧ S.v x ≤ S.v (planeReflection e s x)

theorem reflected_order_closure {e : Plane} {s : ℝ} (hs : S.ReflectedOrder e s) :
    ∀ x ∈ closure (reflectionCap Ω e s),
      S.u x ≤ S.u (planeReflection e s x) ∧ S.v x ≤ S.v (planeReflection e s x) := by
  have hu := isClosed_le S.continuous_u
    (S.continuous_u.comp (planeReflection_contDiff e s).continuous)
  have hv := isClosed_le S.continuous_v
    (S.continuous_v.comp (planeReflection_contDiff e s).continuous)
  exact closure_minimal hs (hu.inter hv)

theorem reflected_boundary_order (hΩ : IsOpen Ω) {e : Plane} (he : ‖e‖ = 1) (s : ℝ)
    (hreflect : MapsTo (planeReflection e s) (reflectionCap Ω e s) Ω) :
    ∀ x ∈ frontier (reflectionCap Ω e s),
      S.u x ≤ S.u (planeReflection e s x) ∧ S.v x ≤ S.v (planeReflection e s x) := by
  have hu : ∀ x ∈ closure Ω, 0 ≤ S.u x :=
    closure_minimal (fun x hx => (S.positive_u x hx).le)
      (isClosed_le continuous_const S.continuous_u)
  have hv : ∀ x ∈ closure Ω, 0 ≤ S.v x :=
    closure_minimal (fun x hx => (S.positive_v x hx).le)
      (isClosed_le continuous_const S.continuous_v)
  intro x hx
  rcases reflectionCap_frontier_cases hΩ e s hx with ho | hh
  · have hr := hreflect.closure (planeReflection_contDiff e s).continuous hx.1
    rw [S.boundary_u x ho, S.boundary_v x ho]
    exact ⟨hu _ hr, hv _ hr⟩
  · rw [planeReflection_fixed he hh]
    exact ⟨le_rfl, le_rfl⟩

theorem reflected_strict_order (hΩ : IsOpen Ω) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {e : Plane} (he : ‖e‖ = 1) {s : ℝ} (hs : s < 0) (hR : 0 < R)
    (hzero : (0 : Plane) ∉ Ω)
    (hreflect : MapsTo (planeReflection e s) (reflectionCap Ω e s) Ω)
    (horder : S.ReflectedOrder e s) :
    ∀ x ∈ reflectionCap Ω e s,
      S.u x < S.u (planeReflection e s x) ∧ S.v x < S.v (planeReflection e s x) := by
  apply weighted_lane_emden_strict_of_order (reflectionCap_isOpen hΩ e s) hp hq
    (fun x hx => S.smooth_u x hx.1)
    (fun x hx => (S.smooth_u _ (hreflect hx)).comp x
      ((planeReflection_contDiff e s).contDiffAt.of_le (by norm_num)))
    (fun x hx => S.smooth_v x hx.1)
    (fun x hx => (S.smooth_v _ (hreflect hx)).comp x
      ((planeReflection_contDiff e s).contDiffAt.of_le (by norm_num)))
    (fun x hx => ⟨S.positive_u x hx.1, S.positive_v x hx.1⟩)
    (k₁ := kelvinWeight 0 R) (k₂ := fun x => kelvinWeight 0 R (planeReflection e s x))
  · intro x hx
    exact ⟨kelvinWeight_nonneg _ _ _, kelvinWeight_reflection_strict he hs hR hx.2
      (fun hh => hzero (hh ▸ hreflect hx))⟩
  · intro x hx
    exact ⟨S.equation_u x hx.1, S.equation_v x hx.1⟩
  · intro x hx
    simp only [Function.comp_def]
    rw [planeReflection_laplacian, planeReflection_laplacian]
    exact ⟨S.equation_u _ (hreflect hx), S.equation_v _ (hreflect hx)⟩
  · exact horder

end KelvinDirichletPair
end PlanarPDE.NormalizedBoundary

