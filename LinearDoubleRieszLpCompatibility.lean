import LinearDirectionalLpCompatibility

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
local notation "P" => ℝ × ℝ
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
local instance : Fact (1 ≤ ((2*1 : ℕ):ℝ≥0∞)) := ⟨by norm_num⟩

/-- Composition preserves the genuine cross-exponent compatibility,
including the intermediate transformed datum. -/
theorem directionalHilbertAverageLp_double_compatible_two (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] (i j : Fin 2)
    {f : P → ℝ} (hf2 : MemLp f 2 μ) (hfp : MemLp f (2*n : ℕ) μ) :
    (directionalHilbertAverageLp 1 (by omega) j
      (directionalHilbertAverageLp 1 (by omega) i (hf2.toLp f)) : P → ℝ) =ᵐ[μ]
      (directionalHilbertAverageLp n hn j
        (directionalHilbertAverageLp n hn i (hfp.toLp f)) : P → ℝ) := by
  let g₂ := directionalHilbertAverageLp 1 (by omega) i (hf2.toLp f)
  let gₚ := directionalHilbertAverageLp n hn i (hfp.toLp f)
  have he : (g₂ : P → ℝ) =ᵐ[μ] (gₚ : P → ℝ) :=
    directionalHilbertAverageLp_compatible_two n hn i hf2 hfp
  have hg₂ : MemLp (g₂ : P → ℝ) 2 μ := Lp.memLp g₂
  have hgₚ : MemLp (g₂ : P → ℝ) (2*n : ℕ) μ :=
    (memLp_congr_ae he).mpr (Lp.memLp gₚ)
  have h₂ : hg₂.toLp g₂ = g₂ := Lp.toLp_coeFn g₂ hg₂
  have hₚ : hgₚ.toLp g₂ = gₚ := by
    apply Lp.ext
    exact hgₚ.coeFn_toLp.trans he
  have h := directionalHilbertAverageLp_compatible_two n hn j hg₂ hgₚ
  rw [h₂,hₚ] at h
  exact h

/-- Every even exponent has a common bound for all genuine Hessian
component operators, with the constant chosen before the data. -/
theorem directionalHilbertAverageLp_double_uniform_bound (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] :
    ∃ C : ℝ, 0 < C ∧ ∀ i j : Fin 2, ∀ f : Lp ℝ (2*n : ℕ) μ,
      ‖directionalHilbertAverageLp n hn j (directionalHilbertAverageLp n hn i f)‖ ≤
        C * ‖f‖ := by
  obtain ⟨C,hC,hb⟩ := directionalHilbertAverageLp_uniform_bound n hn
  refine ⟨C^2, sq_pos_of_pos hC, ?_⟩
  intro i j f
  calc
    _ ≤ ‖directionalHilbertAverageLp n hn j‖ * ‖directionalHilbertAverageLp n hn i f‖ :=
      (directionalHilbertAverageLp n hn j).le_opNorm _
    _ ≤ C * (C * ‖f‖) := mul_le_mul
      (hb j) (le_trans ((directionalHilbertAverageLp n hn i).le_opNorm f)
        (mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _))) (norm_nonneg _) hC.le
    _ = _ := by ring

end RadialPower.ProjectedLinear
