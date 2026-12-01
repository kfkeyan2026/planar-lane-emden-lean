import ReducedC1CompactIntegral

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace RadialPower.ReducedC1

/-- Joint continuity on a compact integration interval is sufficient;
no extension regularity outside the interval or parameter set is assumed. -/
theorem compact_interval_integral_continuousOn {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set X} {a b : ℝ} (hab : a≤b) (F : X → ℝ → E)
    (hF : ContinuousOn (fun z : X×ℝ => F z.1 z.2) (U ×ˢ Icc a b)) :
    ContinuousOn (fun t => ∫ θ in a..b,F t θ) U := by
  let clamp : ℝ → ℝ := fun θ => min (max θ a) b
  have hclamp : Continuous clamp := (continuous_id.max continuous_const).min continuous_const
  have hmem (θ : ℝ) : clamp θ∈Icc a b :=
    ⟨le_min (le_max_right _ _) hab,min_le_right _ _⟩
  have hid (θ : ℝ) (hθ : θ∈Icc a b) : clamp θ=θ := by
    dsimp only [clamp]
    rw [max_eq_left hθ.1,min_eq_left hθ.2]
  let J : U → ℝ → E := fun t θ => F t (clamp θ)
  have hJ : Continuous (Function.uncurry J) := by
    apply hF.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk (hclamp.comp continuous_snd))
    intro z
    exact ⟨z.1.property,hmem z.2⟩
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hJ a b
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hc.congr
  intro t
  apply intervalIntegral.integral_congr
  intro θ hθ
  have hθ' : θ∈Icc a b := by simpa only [uIcc_of_le hab] using hθ
  exact congrArg (F t) (hid θ hθ')

/-- Continuous actual parameter derivatives under a compact integral give
true C1 regularity of that integral, in addition to the derivative formula. -/
theorem compact_interval_parameter_contDiffOn_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} (hab : a≤b)
    (F F' : ℝ → ℝ → E)
    (hF : ContinuousOn (fun z : ℝ×ℝ => F z.1 z.2) (U ×ˢ Icc a b))
    (hF' : ContinuousOn (fun z : ℝ×ℝ => F' z.1 z.2) (U ×ˢ Icc a b))
    (hd : ∀ t∈U,∀ θ∈Icc a b,HasDerivAt (fun s => F s θ) (F' t θ) t) :
    ContDiffOn ℝ 1 (fun t => ∫ θ in a..b,F t θ) U := by
  have hderiv t (ht : t∈U) := compact_interval_parameter_hasDerivAt hU ht hab F F' hF hF' hd
  apply (contDiffOn_one_iff_derivWithin hU.uniqueDiffOn).mpr
  refine ⟨fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt,?_⟩
  apply (compact_interval_integral_continuousOn hab F' hF').congr
  intro t ht
  exact (hderiv t ht).hasDerivWithinAt.derivWithin (hU.uniqueDiffWithinAt ht)

end RadialPower.ReducedC1
