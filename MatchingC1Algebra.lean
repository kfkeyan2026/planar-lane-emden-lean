import Mathlib

set_option autoImplicit false

noncomputable section

namespace RadialPower.Matching.C1Algebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def BoundAt (f : X → ℝ) (x : X) (C : ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ |f x| ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C

theorem boundAt_add {f g : X → ℝ} {x : X} {A B : ℝ}
    (hf : BoundAt f x A) (hg : BoundAt g x B) :
    BoundAt (fun y => f y + g y) x (A + B) := by
  have h := hf.1.hasFDerivAt.add hg.1.hasFDerivAt
  refine ⟨h.differentiableAt, ?_, ?_⟩
  · exact (abs_add_le (f x) (g x)).trans (add_le_add hf.2.1 hg.2.1)
  · change ‖fderiv ℝ (f + g) x‖ ≤ A + B
    rw [h.fderiv]
    exact (norm_add_le _ _).trans (add_le_add hf.2.2 hg.2.2)

theorem boundAt_neg {f : X → ℝ} {x : X} {A : ℝ}
    (hf : BoundAt f x A) :
    BoundAt (fun y => -f y) x A := by
  have h := hf.1.hasFDerivAt.neg
  refine ⟨h.differentiableAt, ?_, ?_⟩
  · simpa only [abs_neg] using hf.2.1
  · change ‖fderiv ℝ (-f) x‖ ≤ A
    rw [h.fderiv]
    simpa only [norm_neg] using hf.2.2

theorem boundAt_mul {f g : X → ℝ} {x : X} {A B : ℝ}
    (hf : BoundAt f x A) (hg : BoundAt g x B) :
    BoundAt (fun y => f y * g y) x (2 * A * B) := by
  have hA : 0 ≤ A := (abs_nonneg (f x)).trans hf.2.1
  have hB : 0 ≤ B := (abs_nonneg (g x)).trans hg.2.1
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  have hfg : ‖f x • fderiv ℝ g x‖ ≤ A * B := by
    simp only [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hf.2.1 hg.2.2 (norm_nonneg _) hA
  have hgf : ‖g x • fderiv ℝ f x‖ ≤ A * B := by
    simp only [norm_smul, Real.norm_eq_abs]
    calc
      |g x| * ‖fderiv ℝ f x‖ ≤ B * A :=
        mul_le_mul hg.2.1 hf.2.2 (norm_nonneg _) hB
      _ = A * B := mul_comm B A
  have h := hf.1.hasFDerivAt.mul hg.1.hasFDerivAt
  refine ⟨h.differentiableAt, ?_, ?_⟩
  · calc
      |f x * g x| = |f x| * |g x| := abs_mul _ _
      _ ≤ A * B := mul_le_mul hf.2.1 hg.2.1 (abs_nonneg _) hA
      _ ≤ 2 * A * B := by nlinarith
  · change ‖fderiv ℝ (f * g) x‖ ≤ 2 * A * B
    rw [h.fderiv]
    calc
      _ ≤ A * B + A * B :=
        (norm_add_le _ _).trans (add_le_add hfg hgf)
      _ = 2 * A * B := by ring

theorem boundAt_const_mul (c : ℝ) {f : X → ℝ} {x : X} {A : ℝ}
    (hf : BoundAt f x A) :
    BoundAt (fun y => c * f y) x (|c| * A) := by
  have h := hf.1.hasFDerivAt.const_mul c
  refine ⟨h.differentiableAt, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hf.2.1 (abs_nonneg c)
  · rw [h.fderiv]
    simp only [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hf.2.2 (abs_nonneg c)

theorem boundAt_sum {ι : Type*} (s : Finset ι)
    (f : ι → X → ℝ) (A : ι → ℝ) (x : X) :
    (∀ i ∈ s, BoundAt (f i) x (A i)) →
      BoundAt (fun y => ∑ i ∈ s, f i y) x (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp only [Finset.sum_empty]
      refine ⟨differentiableAt_const (0 : ℝ), ?_, ?_⟩
      · simp
      · simp
  | @insert i s hi ih =>
      intro hs
      have hfi : BoundAt (f i) x (A i) :=
        hs i (Finset.mem_insert_self i s)
      have hfs : BoundAt (fun y => ∑ j ∈ s, f j y) x (∑ j ∈ s, A j) :=
        ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hi] using boundAt_add hfi hfs

theorem boundAt_comp_clm
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) {f : Y → ℝ} {x : X} {A : ℝ}
    (hf : BoundAt f (L x) A) (hL : ‖L‖ ≤ 1) :
    BoundAt (fun y => f (L y)) x A := by
  have h := hf.1.hasFDerivAt.comp x L.hasFDerivAt
  refine ⟨h.differentiableAt, hf.2.1, ?_⟩
  change ‖fderiv ℝ (f ∘ ⇑L) x‖ ≤ A
  rw [h.fderiv]
  calc
    ‖(fderiv ℝ f (L x)).comp L‖ ≤ ‖fderiv ℝ f (L x)‖ * ‖L‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ f (L x)‖ * 1 :=
      mul_le_mul_of_nonneg_left hL (norm_nonneg _)
    _ = ‖fderiv ℝ f (L x)‖ := mul_one _
    _ ≤ A := hf.2.2

end RadialPower.Matching.C1Algebra
