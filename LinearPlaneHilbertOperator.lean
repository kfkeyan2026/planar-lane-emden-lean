import LinearPlaneHilbertLp
import LinearAELinearLpMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
namespace RadialPower.ProjectedLinear

open SmoothLp

theorem compactSmooth_sliceHilbert_memLp (n : ℕ) (hn : 1 ≤ n)
    (f : compactSmoothSubmodule (ℝ × ℝ)) :
    MemLp (sliceHilbert (f : ℝ × ℝ → ℝ)) (2*n : ℕ) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  obtain ⟨C,hC,hb⟩ := sliceHilbert_lpNorm_uniform n hn
  exact (hb f (f.property.2.of_le (by simp)) f.property.1).1

/-- The actual Hilbert slice integral as a linear map on compact smooth
data into the Lp quotient. -/
def smoothSliceHilbertLinear (n : ℕ) (hn : 1 ≤ n) :
    compactSmoothSubmodule (ℝ × ℝ) →ₗ[ℝ] Lp ℝ (2*n : ℕ) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  aeFunctionLinearMap ((volume : Measure ℝ).prod (volume : Measure ℝ)) (2*n : ℕ)
    (fun f => sliceHilbert (f : ℝ × ℝ → ℝ))
    (compactSmooth_sliceHilbert_memLp n hn)
    (fun f g => Filter.Eventually.of_forall (fun z => congrFun
      (sliceHilbert_add (f.property.2.of_le (by simp)) f.property.1
        (g.property.2.of_le (by simp)) g.property.1) z))
    (fun c f => Filter.Eventually.of_forall (congrFun (sliceHilbert_smul c f)))

theorem smoothSliceHilbertLinear_coeFn (n : ℕ) (hn : 1 ≤ n)
    (f : compactSmoothSubmodule (ℝ × ℝ)) :
    (smoothSliceHilbertLinear n hn f : ℝ × ℝ → ℝ) =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)]
      sliceHilbert (f : ℝ × ℝ → ℝ) :=
  aeFunctionLinearMap_coeFn _ _ _ _ _ _ f

theorem smoothSliceHilbertLinear_uniform_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : compactSmoothSubmodule (ℝ × ℝ),
      ‖smoothSliceHilbertLinear n hn f‖ ≤
        C*‖compactSmoothToLp ((volume : Measure ℝ).prod (volume : Measure ℝ)) (2*n : ℕ) f‖ := by
  obtain ⟨C,hC,hb⟩ := sliceHilbert_lpNorm_uniform n hn
  refine ⟨C,hC,?_⟩
  intro f
  have hh := (hb f (f.property.2.of_le (by simp)) f.property.1).2
  rw [compactSmoothToLp_norm]
  change ‖aeFunctionLinearMap _ _ _ _ _ _ f‖ ≤ _
  rw [aeFunctionLinearMap_norm,
    toReal_eLpNorm (sliceHilbert_stronglyMeasurable f.property.2.continuous).aestronglyMeasurable,
    toReal_eLpNorm f.property.2.continuous.aestronglyMeasurable]
  exact hh

variable (n : ℕ) (hn : 1 ≤ n) [Fact (1 ≤ ((2*n : ℕ) : ENNReal))]

/-- The bounded plane slice Hilbert transform on the complete Lp space,
constructed from the actual integral on the dense compact smooth data. -/
def sliceHilbertLp : Lp ℝ (2*n : ℕ) ((volume : Measure ℝ).prod (volume : Measure ℝ)) →L[ℝ]
    Lp ℝ (2*n : ℕ) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  extendCompactSmoothOperator ((volume : Measure ℝ).prod (volume : Measure ℝ)) (2*n : ℕ)
    (smoothSliceHilbertLinear n hn)

theorem sliceHilbertLp_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ‖sliceHilbertLp n hn‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := smoothSliceHilbertLinear_uniform_bound n hn
  refine ⟨C,hC,?_⟩
  exact extendCompactSmoothOperator_norm_le _ _ (ENNReal.natCast_ne_top _)
    (smoothSliceHilbertLinear n hn) hC.le hb

theorem sliceHilbertLp_apply (f : compactSmoothSubmodule (ℝ × ℝ)) :
    sliceHilbertLp n hn (compactSmoothToLp ((volume : Measure ℝ).prod (volume : Measure ℝ)) (2*n : ℕ) f) =
      smoothSliceHilbertLinear n hn f := by
  obtain ⟨C,hC,hb⟩ := smoothSliceHilbertLinear_uniform_bound n hn
  exact extendCompactSmoothOperator_apply _ _ (ENNReal.natCast_ne_top _)
    (smoothSliceHilbertLinear n hn) hb f

/-- Agreement with the actual principal value integral, on the original
smooth datum and with the original coordinates. -/
theorem sliceHilbertLp_coeFn (f : compactSmoothSubmodule (ℝ × ℝ)) :
    (sliceHilbertLp n hn (compactSmoothToLp ((volume : Measure ℝ).prod (volume : Measure ℝ)) (2*n : ℕ) f) : ℝ × ℝ → ℝ)
      =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)] sliceHilbert (f : ℝ × ℝ → ℝ) := by
  rw [sliceHilbertLp_apply]
  exact smoothSliceHilbertLinear_coeFn n hn f

end RadialPower.ProjectedLinear
