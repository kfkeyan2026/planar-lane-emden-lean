import NonlinearBCFTaylor
import TransportCompactParameterTaylor
import LinearProjectedPotentialC1
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter
open scoped Topology BoundedContinuousFunction ContDiff

namespace RadialPower.NonlinearFixedPoint

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def bcfComposition (F : ℝ → ℝ) (hF : Continuous F)
    (u : X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => F (u x), hF.comp u.continuous⟩

@[simp]
theorem bcfComposition_apply (F : ℝ → ℝ) (hF : Continuous F)
    (u : X →ᵇ ℝ) (x : X) :
    bcfComposition F hF u x = F (u x) :=
  rfl

theorem continuous_bcfComposition (F : ℝ → ℝ) (hF : Continuous F) :
    Continuous (bcfComposition (X := X) F hF) := by
  have hc :
      Continuous (fun u : C(X, ℝ) =>
        (⟨F, hF⟩ : C(ℝ, ℝ)).comp u) :=
    ContinuousMap.continuous_postcomp (⟨F, hF⟩ : C(ℝ, ℝ))
  exact
    (ContinuousMap.isometryEquivBoundedOfCompact X ℝ).continuous.comp
      (hc.comp
        (ContinuousMap.isometryEquivBoundedOfCompact X ℝ).symm.continuous)

theorem bcfComposition_uniform_taylor
    (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (u : X →ᵇ ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 u, ∀ x : X,
      |bcfComposition F hF.continuous v x -
          bcfComposition F hF.continuous u x -
          (ContinuousLinearMap.mul ℝ (X →ᵇ ℝ)
            (bcfComposition (deriv F) (hF.continuous_deriv (le_refl 1)) u))
            (v - u) x| ≤ ε * ‖v - u‖ := by
  have hf : ContDiff ℝ 1 (fun q : ℝ × ℝ => F (q.2 + q.1)) :=
    hF.comp (contDiff_snd.add contDiff_fst)
  have hscalar (x b : ℝ) :
      fderiv ℝ (fun c : ℝ => F (x + c)) 0 b =
        deriv F x * b := by
    have hd : HasDerivAt (fun c : ℝ => F (x + c)) (deriv F x) 0 := by
      have houter : HasDerivAt F (deriv F x) (x + id (0 : ℝ)) := by
        simpa only [id_eq, add_zero] using
          (hF.differentiable (by norm_num) x).hasDerivAt
      convert! houter.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add x) using 1
      all_goals simp
    simpa [smul_eq_mul, mul_comm] using
      congrArg (fun L : ℝ →L[ℝ] ℝ => L b) hd.hasFDerivAt.fderiv
  intro ε hε
  have ht :=
    Transport.compact_fiber_first_order_taylor
      (isCompact_closedBall (0 : ℝ) ‖u‖)
      (fun q : ℝ × ℝ => F (q.2 + q.1)) hf (0 : ℝ) ε hε
  rcases Metric.mem_nhds_iff.mp ht with ⟨δ, hδ, hball⟩
  filter_upwards [Metric.ball_mem_nhds u hδ] with v hv
  intro x
  have hvnorm : ‖v - u‖ < δ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hv
  have hb : v x - u x ∈ Metric.ball (0 : ℝ) δ := by
    have hbound : ‖v x - u x‖ ≤ ‖v - u‖ := by
      simpa only [BoundedContinuousFunction.sub_apply] using
        BoundedContinuousFunction.norm_coe_le_norm (v - u) x
    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using
      lt_of_le_of_lt hbound hvnorm
  have hx : u x ∈ Metric.closedBall (0 : ℝ) ‖u‖ := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using
      BoundedContinuousFunction.norm_coe_le_norm u x
  have he := hball hb (u x) hx
  have hpoint :
      |F (v x) - F (u x) - deriv F (u x) * (v x - u x)| ≤
        ε * ‖v x - u x‖ := by
    simpa only [sub_zero, add_zero, hscalar, add_sub_cancel,
      Real.norm_eq_abs] using he
  have hbound : ‖v x - u x‖ ≤ ‖v - u‖ := by
    simpa only [BoundedContinuousFunction.sub_apply] using
      BoundedContinuousFunction.norm_coe_le_norm (v - u) x
  simpa only [bcfComposition_apply, ContinuousLinearMap.mul_apply',
    BoundedContinuousFunction.mul_apply,
    BoundedContinuousFunction.sub_apply] using
    hpoint.trans (mul_le_mul_of_nonneg_left hbound hε.le)

theorem hasFDerivAt_bcfComposition
    (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (u : X →ᵇ ℝ) :
    HasFDerivAt (bcfComposition F hF.continuous)
      (ContinuousLinearMap.mul ℝ (X →ᵇ ℝ)
        (bcfComposition (deriv F) (hF.continuous_deriv (le_refl 1)) u))
      u :=
  hasFDerivAt_bcf_of_uniform_taylor
    (bcfComposition F hF.continuous)
    (ContinuousLinearMap.mul ℝ (X →ᵇ ℝ)
      (bcfComposition (deriv F) (hF.continuous_deriv (le_refl 1)) u))
    u (bcfComposition_uniform_taylor F hF u)

theorem contDiff_bcfComposition
    (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (bcfComposition (X := X) F hF.continuous) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨fun u =>
    ContinuousLinearMap.mul ℝ (X →ᵇ ℝ)
      (bcfComposition (deriv F) (hF.continuous_deriv (le_refl 1)) u),
    ?_, hasFDerivAt_bcfComposition F hF⟩
  exact (ContinuousLinearMap.mul ℝ (X →ᵇ ℝ)).continuous.comp
    (continuous_bcfComposition (deriv F)
      (hF.continuous_deriv (le_refl 1)))

theorem fderiv_bcfComposition_apply
    (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F)
    (u h : X →ᵇ ℝ) (x : X) :
    fderiv ℝ (bcfComposition F hF.continuous) u h x =
      deriv F (u x) * h x := by
  rw [(hasFDerivAt_bcfComposition F hF u).fderiv]
  rfl

theorem max_rpow_bcfComposition_contDiff_one
    {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1
      (bcfComposition (X := X) (fun t : ℝ => (max t 0) ^ p)
        (ProjectedLinear.max_rpow_contDiff_one hp).continuous) :=
  contDiff_bcfComposition (fun t : ℝ => (max t 0) ^ p)
    (ProjectedLinear.max_rpow_contDiff_one hp)

end RadialPower.NonlinearFixedPoint
