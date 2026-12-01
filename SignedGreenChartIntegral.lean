import SignedGreenConvexIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen

/-- An actual C1 coordinate change transports the proved convex integral
derivative back to its image; inverse differentiation cancels the chart. -/
theorem chart_kernel_hasFDerivWithinAt
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Set E} (hSc : IsCompact S) (hS : Convex ℝ S)
    (T : E ≃ₜ E) (hT : ContDiff ℝ 1 T) (hTi : Differentiable ℝ T.symm)
    (μ : Measure X) {g : X → ℝ} (hg : Integrable g μ)
    (F : E → X → ℝ) (D : E → X → E →L[ℝ] ℝ)
    (hF : Continuous (fun z : (T '' S) × X => F z.1 z.2))
    (hD : Continuous (fun z : (T '' S) × X => D z.1 z.2))
    (hd : ∀ x ∈ T '' S, ∀ a, HasFDerivWithinAt (fun y => F y a) (D x a) (T '' S) x)
    {x₀ : E} (hx₀ : x₀ ∈ T '' S) :
    HasFDerivWithinAt (fun x => ∫ a, F x a*g a ∂μ)
      (∫ a, g a • D x₀ a ∂μ) (T '' S) x₀ := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  have hmap : MapsTo T S (T '' S) := fun x hx => ⟨x,hx,rfl⟩
  have himap : MapsTo T.symm (T '' S) S := by
    rintro x ⟨y,hy,rfl⟩
    simpa using hy
  have hTc : Continuous (fun z : S × X => (⟨T z.1,hmap z.1.property⟩ : T '' S)) :=
    (T.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  let Dp : E → X → E →L[ℝ] ℝ := fun x a => (D (T x) a).comp (fderiv ℝ T x)
  have hFp : Continuous (fun z : S × X => F (T z.1) z.2) :=
    hF.comp (hTc.prodMk continuous_snd)
  have hDp : Continuous (fun z : S × X => Dp z.1 z.2) :=
    (hD.comp (hTc.prodMk continuous_snd)).clm_comp
      ((hT.continuous_fderiv one_ne_zero).comp (continuous_subtype_val.comp continuous_fst))
  have hdp (x : E) (hx : x ∈ S) (a : X) :
      HasFDerivWithinAt (fun y => F (T y) a) (Dp x a) S x :=
    (hd (T x) (hmap hx) a).comp x
      ((hT.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt) hmap
  have hp := compact_convex_kernel_hasFDerivWithinAt hSc hS μ hg
    (fun x a => F (T x) a) Dp hFp hDp hdp (himap hx₀)
  have hb := hp.comp x₀ (hTi x₀).hasFDerivAt.hasFDerivWithinAt himap
  have hi (K : E → X → E →L[ℝ] ℝ)
      (hK : Continuous (fun z : S × X => K z.1 z.2)) :
      Integrable (fun a => g a • K (T.symm x₀) a) μ := by
    let ψ : C(S × X,E →L[ℝ] ℝ) := ⟨_,hK⟩
    exact hg.smul_bdd ‖ψ‖
      (hK.comp ((continuous_const : Continuous (fun _ : X => (⟨T.symm x₀,himap hx₀⟩ : S))).prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun a => ContinuousMap.norm_coe_le_norm ψ (⟨T.symm x₀,himap hx₀⟩,a))
  have hi1 := hi Dp hDp
  have hi2 : Integrable (fun a => g a • D x₀ a) μ := by
    simpa only [T.apply_symm_apply] using hi (fun x a => D (T x) a) (hD.comp (hTc.prodMk continuous_snd))
  have hinv : (fderiv ℝ T (T.symm x₀)).comp (fderiv ℝ T.symm x₀) = ContinuousLinearMap.id ℝ E := by
    have hh := (hT.differentiable one_ne_zero (T.symm x₀)).hasFDerivAt.comp x₀ (hTi x₀).hasFDerivAt
    have he : (T : E → E) ∘ T.symm = id := by ext y; simp
    rw [he] at hh
    exact hh.unique (hasFDerivAt_id x₀)
  have heq : (∫ a, g a • Dp (T.symm x₀) a ∂μ).comp (fderiv ℝ T.symm x₀) =
      ∫ a, g a • D x₀ a ∂μ := by
    ext v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.integral_apply hi1,
      ContinuousLinearMap.integral_apply hi2]
    apply integral_congr_ae
    exact Eventually.of_forall fun a => by
      simp only [Dp,_root_.smul_apply,ContinuousLinearMap.comp_apply,T.apply_symm_apply]
      have hv := congrArg (fun L : E →L[ℝ] E => L v) hinv
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hv
      rw [hv]
  rw [heq] at hb
  simpa only [Function.comp_def,T.apply_symm_apply] using hb

end RadialPower.SignedGreen
