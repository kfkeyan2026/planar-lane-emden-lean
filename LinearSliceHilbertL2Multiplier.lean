import LinearPlaneL1L2Compatibility
import LinearPlaneHilbertFourier
import LinearPlaneHilbertOperator
import LinearZeroSliceSmoothL2Density
import Mathlib.MeasureTheory.Function.Holder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology FourierTransform ENNReal
namespace RadialPower.ProjectedLinear
open SmoothLp
local notation "P" => ℝ × ℝ
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
local instance : Fact (1 ≤ ((2*1 : ℕ) : ENNReal)) := ⟨by norm_num⟩

def planeOfRealL2 : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ := Complex.ofRealCLM.compLpL 2 μ

theorem planeOfRealL2_coeFn (f : Lp ℝ 2 μ) :
    (planeOfRealL2 f : P → ℂ) =ᵐ[μ] fun z => (f z : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

def planeHilbertSymbol (ξ : P) : ℂ :=
  if ξ.2 = 0 then 0 else if ξ.2 ≤ 0 then -Complex.I else Complex.I

theorem planeHilbertSymbol_eq_sign (ξ : P) :
    planeHilbertSymbol ξ = Complex.I * (Real.sign ξ.2 : ℂ) := by
  rcases lt_trichotomy ξ.2 0 with h | h | h
  · simp [planeHilbertSymbol,h.ne,h.le,Real.sign_of_neg h]
  · simp [planeHilbertSymbol,h,Real.sign_zero]
  · simp [planeHilbertSymbol,h.ne',not_le_of_gt h,Real.sign_of_pos h]

theorem planeHilbertSymbol_memLp : MemLp planeHilbertSymbol ∞ μ := by
  have hm : Measurable planeHilbertSymbol :=
    measurable_const.ite (measurableSet_eq_fun measurable_snd measurable_const)
      (measurable_const.ite (measurableSet_le measurable_snd measurable_const) measurable_const)
  apply memLp_top_of_bound hm.aestronglyMeasurable 1
  filter_upwards [] with ξ
  by_cases hz : ξ.2 = 0
  · simp [planeHilbertSymbol,hz]
  · by_cases h : ξ.2 ≤ 0 <;> simp [planeHilbertSymbol,hz,h]

def planeHilbertFrequencyMultiplier : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2
    (planeHilbertSymbol_memLp.toLp planeHilbertSymbol)

theorem planeHilbertFrequencyMultiplier_coeFn (F : Lp ℂ 2 μ) :
    (planeHilbertFrequencyMultiplier F : P → ℂ) =ᵐ[μ]
      fun ξ => planeHilbertSymbol ξ * F ξ := by
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℂ ℂ)
    (planeHilbertSymbol_memLp.toLp planeHilbertSymbol) F,
    planeHilbertSymbol_memLp.coeFn_toLp] with ξ hξ hs
  exact hξ.trans (by simp only [hs,ContinuousLinearMap.mul_apply'])

theorem planeFourierL2_coeFn_of_ae {F : Lp ℂ 2 μ} {f : P → ℂ}
    (hfi : Integrable f μ) (hF : (F : P → ℂ) =ᵐ[μ] f) :
    (planeFourierL2 F : P → ℂ) =ᵐ[μ] actualPlaneFourier f := by
  have hf2 : MemLp f 2 μ := (memLp_congr_ae hF).mp (Lp.memLp F)
  have he : F = hf2.toLp f := Lp.ext (hF.trans hf2.coeFn_toLp.symm)
  rw [he]
  exact planeFourierL2_coeFn_eq_of_integrable hfi hf2

theorem actualPlaneFourier_zeroSlice_horizontal {f : P → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hz : ∀ a : ℝ, (∫ t : ℝ, f (a,t)) = 0) {ξ : P} (hξ : ξ.2 = 0) :
    actualPlaneFourier (fun z => (f z : ℂ)) ξ = 0 := by
  have hi : Integrable (fun z => (f z : ℂ)) μ :=
    (hf.integrable_of_hasCompactSupport hfc).ofReal
  rw [actualPlaneFourier_eq_iterated (f := fun z => (f z : ℂ)) hi]
  simp [hξ,Real.fourier_real_eq_integral_exp_smul,integral_complex_ofReal,hz]

theorem sliceHilbertL2_multiplier_on_zeroSlice (g : zeroSliceSmoothSubmodule) :
    planeFourierL2 (planeOfRealL2 (sliceHilbertLp 1 (by omega) (zeroSliceSmoothToL2 g))) =
      planeHilbertFrequencyMultiplier (planeFourierL2 (planeOfRealL2 (zeroSliceSmoothToL2 g))) := by
  let f : P → ℝ := g.val
  have hf : ContDiff ℝ 1 f := g.val.property.2.of_le (by simp)
  have hfc : HasCompactSupport f := g.val.property.1
  have hz : ∀ a : ℝ, (∫ t : ℝ, f (a,t)) = 0 := g.property
  have hsrc : (zeroSliceSmoothToL2 g : P → ℝ) =ᵐ[μ] f :=
    compactSmoothToLp_coeFn μ 2 g.val
  have hH : (sliceHilbertLp 1 (by omega) (zeroSliceSmoothToL2 g) : P → ℝ) =ᵐ[μ]
      sliceHilbert f := sliceHilbertLp_coeFn 1 (by omega) g.val
  have hcsrc : (planeOfRealL2 (zeroSliceSmoothToL2 g) : P → ℂ) =ᵐ[μ]
      fun z => (f z : ℂ) := by
    filter_upwards [planeOfRealL2_coeFn (zeroSliceSmoothToL2 g),hsrc] with z h₁ h₂
    rw [h₁,h₂]
  have hcH : (planeOfRealL2 (sliceHilbertLp 1 (by omega) (zeroSliceSmoothToL2 g)) : P → ℂ)
      =ᵐ[μ] fun z => (sliceHilbert f z : ℂ) := by
    filter_upwards [planeOfRealL2_coeFn (sliceHilbertLp 1 (by omega) (zeroSliceSmoothToL2 g)),hH]
      with z h₁ h₂
    rw [h₁,h₂]
  have hiH : Integrable (fun z => (sliceHilbert f z : ℂ)) μ :=
    (sliceHilbert_zero_mean_integrable hf hfc hz).ofReal
  have hisrc : Integrable (fun z => (f z : ℂ)) μ :=
    (hf.continuous.integrable_of_hasCompactSupport hfc).ofReal
  apply Lp.ext
  filter_upwards [planeFourierL2_coeFn_of_ae hiH hcH,
    planeHilbertFrequencyMultiplier_coeFn (planeFourierL2 (planeOfRealL2 (zeroSliceSmoothToL2 g))),
    planeFourierL2_coeFn_of_ae hisrc hcsrc] with ξ h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  by_cases hzero : ξ.2 = 0
  · rw [(sliceHilbert_actualPlaneFourier hf hfc hz ξ).2,
      actualPlaneFourier_zeroSlice_horizontal hf.continuous hfc hz hzero]
    simp
  · simpa only [planeHilbertSymbol,if_neg hzero] using (sliceHilbert_actualPlaneFourier hf hfc hz ξ).2

/-- The actual principal-value extension on all real plane L2 has the true
Fourier multiplier. Density is proved from the original zero-slice data. -/
theorem sliceHilbertL2_fourier_multiplier (f : Lp ℝ 2 μ) :
    planeFourierL2 (planeOfRealL2 (sliceHilbertLp 1 (by omega) f)) =
      planeHilbertFrequencyMultiplier (planeFourierL2 (planeOfRealL2 f)) := by
  apply DenseRange.induction_on (p := fun f : Lp ℝ 2 μ =>
    planeFourierL2 (planeOfRealL2 (sliceHilbertLp 1 (by omega) f)) =
      planeHilbertFrequencyMultiplier (planeFourierL2 (planeOfRealL2 f)))
    zeroSliceSmoothToL2_denseRange f
  · exact isClosed_eq
      (planeFourierL2.continuous.comp (planeOfRealL2.continuous.comp (sliceHilbertLp 1 (by omega)).continuous))
      (planeHilbertFrequencyMultiplier.continuous.comp (planeFourierL2.continuous.comp planeOfRealL2.continuous))
  · exact sliceHilbertL2_multiplier_on_zeroSlice

end RadialPower.ProjectedLinear
