import SignedGreenHalfBallInterpolation
import ProjectionClassicalReturnEstimate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Metric
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A fixed genuine C3 coordinate chart transfers the one-sided boundary
interpolation estimate to its actual image. The constant precedes the
function, its small C0 bound, its full C2-Hölder bound, and the step size. -/
theorem chart_halfBall_holder_interpolation (T : E ≃ₜ E)
    (hT : ContDiff ℝ 3 T) (hTi : ContDiff ℝ 3 T.symm)
    {c : E} (hc : 0 ≤ c 1) {R β : ℝ} (hR : 0 < R)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ C > 0, ∀ (f : E → ℝ) (A H : ℝ), 0 ≤ A → 0 ≤ H →
      ActualC2HolderBound β (T '' (closedBall c R ∩ {x : E | 0 ≤ x 1})) f H →
      (∀ y ∈ T '' (closedBall c R ∩ {x : E | 0 ≤ x 1}), |f y| ≤ A) →
      ∀ t : ℝ, 0 < t → 4*t ≤ R →
      ∀ y ∈ T '' (closedBall c (R/2) ∩ {x : E | 0 ≤ x 1}),
        ‖fderivWithin ℝ f (T '' (closedBall c R ∩ {x : E | 0 ≤ x 1})) y‖ ≤
          C*(A/t+H*(2*t)^β*t) := by
  let S : Set E := closedBall c R ∩ {x : E | 0 ≤ x 1}
  have hS : UniqueDiffOn ℝ S := (halfBall_geometry hc hR).2.2.2
  have hSc : IsCompact S := (isCompact_closedBall c R).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hU := diffeomorph_uniqueDiffOn_image T
    (hT.differentiable (by norm_num)) (hTi.differentiable (by norm_num)) hS
  obtain ⟨B,hB,hBb⟩ := compact_C3_actual_holder_comp hSc hS hU hT
    (show MapsTo T S (T '' S) from fun x hx => ⟨x,hx,rfl⟩) hβ hβ1
  obtain ⟨D,hD,hDb,_,_,_⟩ := compact_C3_map_jet_bounds hTi (hSc.image T.continuous)
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  refine ⟨8*D*(1+B),by positivity,?_⟩
  intro f A H hA hH hf hval t ht htR y hy
  obtain ⟨x,hx,rfl⟩ := hy
  have hxS : x ∈ S := ⟨(closedBall_subset_closedBall (by linarith : R/2 ≤ R)) hx.1,hx.2⟩
  have hcomp := hBb f H hH hf
  have hnorm := halfBall_holder_interpolation hc hR ht htR hA (mul_nonneg hB.le hH) hβ
    hcomp.1 (fun z hz => hval (T z) ⟨z,hz,rfl⟩)
    (fun z hz w hw => (hcomp.2.2 z hz w hw).2.2) x hx
  have hback := within_composition_two_formulas hU hS (hTi.of_le (by norm_num))
    (show MapsTo T.symm (T '' S) S from by rintro z ⟨w,hw,rfl⟩; simpa using hw) hcomp.1
  have heq : fderivWithin ℝ f (T '' S) (T x) =
      (fderivWithin ℝ (f ∘ T) S x).comp (fderiv ℝ T.symm (T x)) := by
    simpa only [Function.comp_def,T.apply_symm_apply,T.symm_apply_apply] using
      hback.2.1 (T x) ⟨x,hxS,rfl⟩
  change ‖fderivWithin ℝ f (T '' S) (T x)‖ ≤ _
  rw [heq]
  have hh := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hnorm (hDb (T x) ⟨x,hxS,rfl⟩).1 (norm_nonneg _) (by positivity))
  have hterm : 0 ≤ H*(2*t)^β*t := by positivity
  have htermA : 0 ≤ A/t := div_nonneg hA ht.le
  have hi : A/t+B*(H*(2*t)^β*t) ≤ (1+B)*(A/t+H*(2*t)^β*t) := by
    nlinarith [mul_nonneg hB.le htermA]
  apply hh.trans
  calc
    (8*A/t+8*(B*H)*(2*t)^β*t)*D = 8*D*(A/t+B*(H*(2*t)^β*t)) := by ring
    _ ≤ 8*D*((1+B)*(A/t+H*(2*t)^β*t)) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

end RadialPower.SignedGreen
