import PaperC2HolderSmallSlope

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.BoundaryGeometry
open RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open PlanarPDE.NormalizedBoundary
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => RadialPower.ProjectionBoundaryRegularity.UpperHalfPlane

/-- The scalar second-derivative germ supplies exactly the planar coefficient
bound needed by the weak Schauder estimate, on a genuine closed ball. -/
theorem HolderGerm.coordinate_closedBall {α : ℝ≥0} {f : ℝ → ℝ}
    (hf : HolderGerm α f 0) :
    ∃ r > 0, ∃ K : ℝ≥0,
      HolderOnWith K α (fun x : E => f (x 0)) (closedBall 0 r) := by
  obtain ⟨r,hr,K,hK⟩ := hf.exists_closedBall
  have hL : LipschitzWith 1 (fun x : E => x 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [NNReal.coe_one,one_mul] using PiLp.dist_apply_le x y 0
  have hm : MapsTo (fun x : E => x 0) (closedBall 0 r) (closedBall 0 r) := by
    intro x hx
    exact (PiLp.dist_apply_le x (0 : E) 0).trans hx
  have hh := hK.comp hL.lipschitzOnWith.holderOnWith hm
  exact ⟨r,hr,K,by simpa only [mul_one,NNReal.one_rpow,Function.comp_def] using hh⟩

namespace HolderGeometry

/-- Original C2,alpha geometry gives a tangent-aligned compact C2 graph of
arbitrarily small global slope. Its actual second derivative is alpha-Holder
on the same closed coordinate ball used for the original-domain identity. -/
theorem finite_C2alpha_small_slope_closed_chart {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α ≤ 1) {Ω : Set E} {x : E}
    (hx : C2alphaGraphBoundaryAt α Ω x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : E ≃ₗᵢ[ℝ] E) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ),
      HasCompactSupport χ ∧ (∀ t, |deriv χ t| ≤ ε) ∧
      χ 0 = 0 ∧ deriv χ 0 = 0 ∧
      orientedGraphChart e x (hχ.of_le (by norm_num)) 0 = x ∧
      ∃ R > 0, ∃ K : ℝ≥0,
        HolderOnWith K α (fun z : E => deriv (deriv χ) (z 0)) (closedBall 0 R) ∧
        ∀ z ∈ closedBall (0 : E) R,
          orientedGraphChart e x (hχ.of_le (by norm_num)) z ∈ Ω ↔ z ∈ HP := by
  obtain ⟨e,χ,hχ,hcomp,hbound,hχ0,hdχ0,hH,hzero,R,hR,hside⟩ :=
    finite_C2alpha_small_slope_chart hα hα1 hx hε
  obtain ⟨r,hr,K,hK⟩ := hH.coordinate_closedBall
  refine ⟨e,χ,hχ,hcomp,hbound,hχ0,hdχ0,hzero,min (R/2) r,
    lt_min (half_pos hR) hr,K,hK.mono (closedBall_subset_closedBall (min_le_right _ _)),?_⟩
  intro z hz
  exact hside z (lt_of_le_of_lt (hz.trans (min_le_left _ _)) (half_lt_self hR))

end HolderGeometry
end PlanarArxiv.BoundaryGeometry
