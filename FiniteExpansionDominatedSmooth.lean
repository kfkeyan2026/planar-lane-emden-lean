import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- A finite-order dominated differentiation theorem for Banach-valued
integrals. All derivative bounds are bounds on the actual Frechet jets.
The dominating functions are independent of the parameter on an open set. -/
theorem contDiffOn_integral_of_dominated_jets
    {H α : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace α] (μ : Measure α) (N : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {F : H → α → E} {s : Set H} {bound : ℕ → α → ℝ},
    IsOpen s →
    (∀ a, ContDiffOn ℝ N (fun x => F x a) s) →
    (∀ n ≤ N, ∀ x ∈ s, AEStronglyMeasurable
      (fun a => iteratedFDeriv ℝ n (fun y => F y a) x) μ) →
    (∀ n ≤ N, Integrable (bound n) μ) →
    (∀ n ≤ N, ∀ᵐ a ∂μ, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ n (fun y => F y a) x‖ ≤ bound n a) →
    ContDiffOn ℝ N (fun x => ∫ a, F x a ∂μ) s := by
  induction N with
  | zero =>
    intro E _ _ _ F s bound hs hF hm hi hb
    have hm0 : ∀ x ∈ s, AEStronglyMeasurable (F x) μ := by
      intro x hx
      have hh := (continuous_eval_const (fun i : Fin 0 => (0:H))).comp_aestronglyMeasurable
        (hm 0 le_rfl x hx)
      simpa only [iteratedFDeriv_zero_apply] using hh
    apply contDiffOn_zero.mpr
    refine continuousOn_of_dominated hm0 ?_ (hi 0 le_rfl)
      (Eventually.of_forall (fun a => (hF a).continuousOn))
    · intro x hx
      filter_upwards [hb 0 le_rfl] with a ha
      simpa only [norm_iteratedFDeriv_zero] using ha x hx
  | succ N IH =>
    intro E _ _ _ F s bound hs hF hm hi hb
    let F' : H → α → H →L[ℝ] E := fun x a => fderiv ℝ (fun y => F y a) x
    have hF' : ∀ a, ContDiffOn ℝ N (fun x => F' x a) s := by
      intro a
      exact ((contDiffOn_succ_iff_fderiv_of_isOpen hs).mp (hF a)).2.2
    have hm' : ∀ n ≤ N, ∀ x ∈ s, AEStronglyMeasurable
        (fun a => iteratedFDeriv ℝ n (fun y => F' y a) x) μ := by
      intro n hn x hx
      have hh := (continuousMultilinearCurryRightEquiv' ℝ n H E).continuous.comp_aestronglyMeasurable
        (hm (n+1) (Nat.add_le_add_right hn 1) x hx)
      convert! hh using 1
      funext a
      rw [iteratedFDeriv_succ_eq_comp_right]
      simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
      rfl
    have hb' : ∀ n ≤ N, ∀ᵐ a ∂μ, ∀ x ∈ s,
        ‖iteratedFDeriv ℝ n (fun y => F' y a) x‖ ≤ bound (n+1) a := by
      intro n hn
      filter_upwards [hb (n+1) (Nat.add_le_add_right hn 1)] with a ha
      intro x hx
      simpa only [F',norm_iteratedFDeriv_fderiv] using ha x hx
    have hInt' : ContDiffOn ℝ N (fun x => ∫ a, F' x a ∂μ) s :=
      IH hs hF' hm' (fun n hn => hi (n+1) (Nat.add_le_add_right hn 1)) hb'
    have hm0 : ∀ x ∈ s, AEStronglyMeasurable (F x) μ := by
      intro x hx
      have hh := (continuous_eval_const (fun i : Fin 0 => (0:H))).comp_aestronglyMeasurable
        (hm 0 (Nat.zero_le _) x hx)
      simpa only [iteratedFDeriv_zero_apply] using hh
    have hm1 : ∀ x ∈ s, AEStronglyMeasurable (F' x) μ := by
      intro x hx
      have hh := (continuous_eval_const (fun i : Fin 0 => (0:H))).comp_aestronglyMeasurable
        (hm' 0 (Nat.zero_le _) x hx)
      simpa only [iteratedFDeriv_zero_apply] using hh
    have hDer : ∀ x ∈ s, HasFDerivAt (fun y => ∫ a, F y a ∂μ)
        (∫ a, F' x a ∂μ) x := by
      intro x hx
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le (hs.mem_nhds hx)
        (Filter.eventually_of_mem (hs.mem_nhds hx) (fun y hy => hm0 y hy))
        ((hi 0 (Nat.zero_le _)).mono' (hm0 x hx) ?_)
        (hm1 x hx) ?_ (hi 1 (by omega)) ?_
      · filter_upwards [hb 0 (Nat.zero_le _)] with a ha
        simpa only [norm_iteratedFDeriv_zero] using ha x hx
      · filter_upwards [hb 1 (by omega)] with a ha
        intro y hy
        simpa only [F',norm_iteratedFDeriv_one] using ha y hy
      · apply Eventually.of_forall
        intro a y hy
        exact (((hF a y hy).contDiffAt (hs.mem_nhds hy)).differentiableAt
          (by simp)).hasFDerivAt
    change ContDiffOn ℝ ((N:ℕ∞ω)+1) (fun x => ∫ a, F x a ∂μ) s
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs.uniqueDiffOn).mpr
    refine ⟨by simp, fun x => ∫ a, F' x a ∂μ, hInt', ?_⟩
    exact fun x hx => (hDer x hx).hasFDerivWithinAt

end RadialPower

#print axioms RadialPower.contDiffOn_integral_of_dominated_jets
