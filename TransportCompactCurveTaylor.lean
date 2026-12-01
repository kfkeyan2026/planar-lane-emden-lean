import TransportCompactParameterTaylor

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.Transport

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A genuine C1 parameter curve preserves compact-uniform Taylor
control; no uniform differentiability of the composed curve is assumed. -/
theorem compact_fiber_curve_taylor {K : Set E} (hK : IsCompact K)
    (f : X×E→F) (hf : ContDiff ℝ 1 f) (γ : ℝ→X) (v:X)
    (hγ : HasDerivAt γ v 0) :
    ∀ ε:ℝ,0<ε → ∀ᶠ t in 𝓝 (0:ℝ),∀ x∈K,
      ‖f (γ t,x)-f (γ 0,x)-t • fderiv ℝ (fun b=>f (b,x)) (γ 0) v‖≤ε*|t| := by
  let A := fun x:E=>fderiv ℝ (fun b=>f (b,x)) (γ 0)
  have hAeq (x:E) : A x=(fderiv ℝ f (γ 0,x)).comp (ContinuousLinearMap.inl ℝ X E) := by
    have hi : HasFDerivAt (fun b:X=>(b,x)) (ContinuousLinearMap.inl ℝ X E) (γ 0) := by
      simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
        ((ContinuousLinearMap.inl ℝ X E).hasFDerivAt (x:=γ 0)).add_const ((0:X),x)
    exact ((hf.differentiable (by norm_num) (γ 0,x)).hasFDerivAt.comp (γ 0) hi).fderiv
  have hAc : Continuous A := by
    have heq : A=(fun x=>(fderiv ℝ f (γ 0,x)).comp (ContinuousLinearMap.inl ℝ X E)) := funext hAeq
    rw [heq]
    exact ((hf.continuous_fderiv (by norm_num)).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hAc.continuousOn
  let B' := |B|+1
  have hB' : 0<B' := by dsimp [B']; positivity
  have hbound (x:E) (hx:x∈K) : ‖A x‖≤B' := (hB x hx).trans (by dsimp [B']; linarith [le_abs_self B])
  obtain ⟨M,hM,hbig⟩ := hγ.isBigO_sub.exists_pos
  have hlo := hasDerivAt_iff_isLittleO.mp hγ
  intro ε hε
  have hT := hγ.continuousAt.eventually
    (compact_fiber_first_order_taylor hK f hf (γ 0) (ε/(2*M)) (by positivity))
  have hR := (Asymptotics.isLittleO_iff.mp hlo) (show 0<ε/(2*B') by positivity)
  filter_upwards [hT,hR,hbig.bound] with t ht hr hm
  intro x hx
  have hsmall : ‖γ t-γ 0-t • v‖≤(ε/(2*B'))*|t| := by
    simpa only [sub_zero,Real.norm_eq_abs] using hr
  have hlarge : ‖γ t-γ 0‖≤M*|t| := by
    simpa only [sub_zero,Real.norm_eq_abs] using hm
  have heq : f (γ t,x)-f (γ 0,x)-t • A x v =
      (f (γ t,x)-f (γ 0,x)-A x (γ t-γ 0))+A x (γ t-γ 0-t • v) := by
    simp only [map_sub,map_smul]
    abel
  change ‖f (γ t,x)-f (γ 0,x)-t • A x v‖≤_
  rw [heq]
  calc
    _ ≤ ‖f (γ t,x)-f (γ 0,x)-A x (γ t-γ 0)‖+‖A x (γ t-γ 0-t • v)‖ := norm_add_le _ _
    _ ≤ (ε/(2*M))*‖γ t-γ 0‖+‖A x‖*‖γ t-γ 0-t • v‖ :=
      add_le_add (ht x hx) ((A x).le_opNorm _)
    _ ≤ (ε/(2*M))*(M*|t|)+B'*((ε/(2*B'))*|t|) :=
      add_le_add (mul_le_mul_of_nonneg_left hlarge (by positivity))
        (mul_le_mul (hbound x hx) hsmall (norm_nonneg _) hB'.le)
    _ = ε*|t| := by field_simp; ring

end RadialPower.Transport



