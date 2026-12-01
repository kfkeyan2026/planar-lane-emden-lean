import SignedGreenConvexIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- True parameter differentiation of a compact angular average. Compactness
supplies domination; no integral-derivative identity is an input. -/
theorem compact_average_hasDerivAt (μ : Measure X) [IsFiniteMeasure μ]
    {F D : ℝ → X → ℝ}
    (hF : Continuous (fun z : ℝ × X => F z.1 z.2))
    (hD : Continuous (fun z : ℝ × X => D z.1 z.2))
    (hd : ∀ r a, HasDerivAt (fun t => F t a) (D r a) r) (r : ℝ) :
    HasDerivAt (fun t => ∫ a, F t a ∂μ) (∫ a, D r a ∂μ) r := by
  let S : Set ℝ := Icc (r-1) (r+1)
  let L : ℝ → X → ℝ →L[ℝ] ℝ := fun t a => ContinuousLinearMap.toSpanSingleton ℝ (D t a)
  have hLc : Continuous (fun z : ℝ × X => L z.1 z.2) := by
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜:=ℝ) (E:=ℝ)).continuous.comp hD
  have hFn : Continuous (fun z : S × X => F z.1 z.2) :=
    hF.comp (continuous_subtype_val.prodMap continuous_id)
  have hLn : Continuous (fun z : S × X => L z.1 z.2) :=
    hLc.comp (continuous_subtype_val.prodMap continuous_id)
  have hS : r ∈ S := by dsimp [S]; constructor <;> linarith
  have hh := SignedGreen.compact_convex_kernel_hasFDerivWithinAt
    (S := S) isCompact_Icc (convex_Icc _ _) μ (integrable_const (1:ℝ)) F L hFn hLn
    (fun t _ a => (hd t a).hasFDerivAt.hasFDerivWithinAt) hS
  have hn : S ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  have hactual := (hh.hasFDerivAt hn).hasDerivAt
  let Ψ : C(X,ℝ →L[ℝ] ℝ) := ⟨L r, hLc.comp (continuous_const.prodMk continuous_id)⟩
  have hi : Integrable (fun a => (1:ℝ) • L r a) μ :=
    (integrable_const (1:ℝ)).smul_bdd ‖Ψ‖ Ψ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun a => ContinuousMap.norm_coe_le_norm Ψ a)
  rw [ContinuousLinearMap.integral_apply hi] at hactual
  simpa only [L, mul_one, one_smul, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using hactual

/-- Two genuine pointwise derivatives with joint continuity yield a true C2
compact average, retaining exact first and second derivative integrals. -/
theorem compact_average_contDiff_two (μ : Measure X) [IsFiniteMeasure μ]
    {F D DD : ℝ → X → ℝ}
    (hF : Continuous (fun z : ℝ × X => F z.1 z.2))
    (hD : Continuous (fun z : ℝ × X => D z.1 z.2))
    (hDD : Continuous (fun z : ℝ × X => DD z.1 z.2))
    (hd : ∀ r a, HasDerivAt (fun t => F t a) (D r a) r)
    (hdd : ∀ r a, HasDerivAt (fun t => D t a) (DD r a) r) :
    ContDiff ℝ 2 (fun t => ∫ a, F t a ∂μ) ∧
    (∀ r, deriv (fun t => ∫ a, F t a ∂μ) r = ∫ a, D r a ∂μ) ∧
    (∀ r, deriv (deriv (fun t => ∫ a, F t a ∂μ)) r = ∫ a, DD r a ∂μ) := by
  have h1 := compact_average_hasDerivAt μ hF hD hd
  have h2 := compact_average_hasDerivAt μ hD hDD hdd
  have he1 : deriv (fun t => ∫ a, F t a ∂μ) = fun t => ∫ a, D t a ∂μ :=
    funext (fun r => (h1 r).deriv)
  have he2 : deriv (fun t => ∫ a, D t a ∂μ) = fun t => ∫ a, DD t a ∂μ :=
    funext (fun r => (h2 r).deriv)
  have hc : Continuous (fun t => ∫ a, DD t a ∂μ) := by
    simpa only [mul_one] using SignedGreen.kernel_integral_continuous μ
      (integrable_const (1:ℝ)) (fun z : ℝ × X => DD z.1 z.2) hDD
  have hd1 : ContDiff ℝ 1 (fun t => ∫ a, D t a ∂μ) := by
    apply contDiff_one_iff_deriv.mpr
    exact ⟨fun r => (h2 r).differentiableAt, by rwa [he2]⟩
  refine ⟨?_,fun r => (h1 r).deriv,?_⟩
  · change ContDiff ℝ (1+1) (fun t => ∫ a, F t a ∂μ)
    apply contDiff_succ_iff_deriv.mpr
    exact ⟨fun r => (h1 r).differentiableAt, by norm_num, by rwa [he1]⟩
  · intro r
    rw [he1]
    exact (h2 r).deriv

end RadialPower.LinearInverse
