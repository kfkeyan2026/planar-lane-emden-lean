import NonlinearBCFTaylor
import TransportCompactParameterTaylor
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Filter
open scoped Topology BoundedContinuousFunction ContDiff

namespace RadialPower.TransportCorrection

private def compactFlip
    {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [CompactSpace K] :
    (K →ᵇ (E →L[ℝ] ℝ)) →L[ℝ] (E →L[ℝ] (K →ᵇ ℝ)) := by
  let B (d : K →ᵇ (E →L[ℝ] ℝ)) (v : E) : K →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => d x v, d.continuous.clm_apply continuous_const⟩
  have hB (d : K →ᵇ (E →L[ℝ] ℝ)) (v : E) :
      ‖B d v‖ ≤ ‖d‖ * ‖v‖ := by
    apply (BoundedContinuousFunction.norm_le
      (mul_nonneg (norm_nonneg d) (norm_nonneg v))).mpr
    intro x
    change ‖d x v‖ ≤ ‖d‖ * ‖v‖
    exact (d x).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right
        ((BoundedContinuousFunction.norm_le (norm_nonneg d)).mp le_rfl x)
        (norm_nonneg v))
  let L (d : K →ᵇ (E →L[ℝ] ℝ)) : E →ₗ[ℝ] (K →ᵇ ℝ) :=
    { toFun := B d
      map_add' := by
        intro v w
        ext x
        change d x (v + w) = d x v + d x w
        exact (d x).map_add v w
      map_smul' := by
        intro c v
        ext x
        change d x (c • v) = c • d x v
        exact (d x).map_smul c v }
  let T (d : K →ᵇ (E →L[ℝ] ℝ)) : E →L[ℝ] (K →ᵇ ℝ) :=
    (L d).mkContinuous ‖d‖ (hB d)
  have hT (d : K →ᵇ (E →L[ℝ] ℝ)) : ‖T d‖ ≤ ‖d‖ := by
    apply (T d).opNorm_le_bound (norm_nonneg d)
    exact hB d
  let S : (K →ᵇ (E →L[ℝ] ℝ)) →ₗ[ℝ] (E →L[ℝ] (K →ᵇ ℝ)) :=
    { toFun := T
      map_add' := by
        intro d e
        ext v x
        change (d x + e x) v = d x v + e x v
        rfl
      map_smul' := by
        intro c d
        ext v x
        change (c • d x) v = c • d x v
        rfl }
  have hLip : LipschitzWith 1 (fun d => T d) := by
    apply LipschitzWith.of_dist_le_mul
    intro d e
    simp only [NNReal.coe_one, one_mul]
    have he : T (d - e) = T d - T e := by
      ext v x
      change ((d - e) x) v = (d x) v - (e x) v
      rfl
    calc
      dist (T d) (T e) = ‖T d - T e‖ := dist_eq_norm (T d) (T e)
      _ = ‖T (d - e)‖ := congrArg norm he.symm
      _ ≤ ‖d - e‖ := hT (d - e)
      _ = dist d e := (dist_eq_norm d e).symm
  exact { S with cont := hLip.continuous }

private theorem compactFlip_apply
    {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [CompactSpace K]
    (d : K →ᵇ (E →L[ℝ] ℝ)) (v : E) (x : K) :
    compactFlip d v x = d x v := rfl

variable {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem compact_fiber_bcf_contDiff
    {K : Set Y} (hK : IsCompact K) (f : E × Y → ℝ)
    (hf : ContDiff ℝ 1 f) :
    ∃ F : E → K →ᵇ ℝ, ContDiff ℝ 1 F ∧
      (∀ a x, F a x = f (a, x)) ∧
      ∀ a v x, fderiv ℝ F a v x =
        fderiv ℝ (fun b : E => f (b, x)) a v := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hq (a : E) (x : Y) :
      HasFDerivAt (fun b : E => (b, x))
        (ContinuousLinearMap.inl ℝ E Y) a := by
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk,
      add_zero, zero_add] using
      ((ContinuousLinearMap.inl ℝ E Y).hasFDerivAt
        (x := a)).add_const ((0 : E), x)
  have hpartial (a : E) (x : Y) :
      fderiv ℝ (fun b : E => f (b, x)) a =
        (fderiv ℝ f (a, x)).comp (ContinuousLinearMap.inl ℝ E Y) :=
    ((hfd (a, x)).hasFDerivAt.comp a (hq a x)).fderiv
  let F : E → K →ᵇ ℝ := fun a =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => f (a, (x : Y)),
        hf.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩
  let q : E → K → E →L[ℝ] ℝ := fun a x =>
    (fderiv ℝ f (a, (x : Y))).comp (ContinuousLinearMap.inl ℝ E Y)
  have hqJoint : Continuous (fun p : E × K => q p.1 p.2) := by
    have hp : Continuous (fun p : E × K => (p.1, (p.2 : Y))) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    exact ((hf.continuous_fderiv (by norm_num)).comp hp).clm_comp
      continuous_const
  let C : E → C(K, E →L[ℝ] ℝ) := fun a =>
    ⟨q a, hqJoint.comp (continuous_const.prodMk continuous_id)⟩
  have hC : Continuous C :=
    ContinuousMap.continuous_of_continuous_uncurry C hqJoint
  let D0 : E → K →ᵇ (E →L[ℝ] ℝ) := fun a =>
    (ContinuousMap.isometryEquivBoundedOfCompact K (E →L[ℝ] ℝ)) (C a)
  have hD0 : Continuous D0 :=
    (ContinuousMap.isometryEquivBoundedOfCompact K
      (E →L[ℝ] ℝ)).continuous.comp hC
  let D : E → E →L[ℝ] (K →ᵇ ℝ) := fun a => compactFlip (D0 a)
  have hD : Continuous D := compactFlip.continuous.comp hD0
  have hDapply (a v : E) (x : K) :
      D a v x = fderiv ℝ (fun b : E => f (b, (x : Y))) a v := by
    change compactFlip (D0 a) v x = _
    rw [compactFlip_apply, hpartial]
    rfl
  have hTaylor (a : E) :
      ∀ ε : ℝ, 0 < ε → ∀ᶠ b in 𝓝 a, ∀ x : K,
        |F b x - F a x - D a (b - a) x| ≤ ε * ‖b - a‖ := by
    intro ε hε
    filter_upwards
      [RadialPower.Transport.compact_fiber_first_order_taylor
        hK f hf a ε hε] with b hb
    intro x
    rw [hDapply]
    change |f (b, (x : Y)) - f (a, (x : Y)) -
      fderiv ℝ (fun c : E => f (c, (x : Y))) a (b - a)| ≤ _
    simpa only [Real.norm_eq_abs] using hb (x : Y) x.property
  have hDeriv (a : E) : HasFDerivAt F (D a) a :=
    RadialPower.NonlinearFixedPoint.hasFDerivAt_bcf_of_uniform_taylor
      F (D a) a (hTaylor a)
  refine ⟨F, contDiff_one_iff_hasFDerivAt.mpr ⟨D, hD, hDeriv⟩,
    ?_, ?_⟩
  · intro a x
    rfl
  · intro a v x
    rw [(hDeriv a).fderiv]
    exact hDapply a v x

end RadialPower.TransportCorrection
