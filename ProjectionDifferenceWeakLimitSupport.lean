import ProjectionWeakDifferenceEnergy
import ProjectionDifferencePairing
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace RealInnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
namespace RieszSupport
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
@[simp] theorem differenceQuotient_zero_h (i : Fin d) (v : E → ℝ) :
    differenceQuotient i 0 v = 0 := by ext x; simp [differenceQuotient]

omit [NeZero d] in
lemma aestronglyMeasurable_differenceQuotient
    (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : AEStronglyMeasurable v volume) :
    AEStronglyMeasurable (differenceQuotient i h v) volume := by
  by_cases hh : h = 0
  · subst hh
    rw [differenceQuotient_zero_h]
    exact aestronglyMeasurable_const
  · have hMP : MeasurePreserving
        (fun x : E => x + h • EuclideanSpace.single i 1) volume volume :=
      measurePreserving_add_right volume _
    have hT : AEStronglyMeasurable
        (fun x : E => v (x + h • EuclideanSpace.single i 1)) volume :=
      hv.comp_measurePreserving hMP
    have hd : AEStronglyMeasurable
        (fun x : E => (v (x + h • EuclideanSpace.single i 1) - v x) / h)
        volume := by
      have hSub : AEStronglyMeasurable
          (fun x : E => v (x + h • EuclideanSpace.single i 1) - v x) volume :=
        hT.sub hv
      have heq_div :
          (fun x : E =>
              (v (x + h • EuclideanSpace.single i 1) - v x) / h) =
            (fun x : E =>
              (v (x + h • EuclideanSpace.single i 1) - v x) * h⁻¹) := by
        funext x; rw [div_eq_mul_inv]
      rw [heq_div]
      exact hSub.mul_const h⁻¹
    have heq : differenceQuotient i h v =
        fun x => (v (x + h • EuclideanSpace.single i 1) - v x) / h := by
      rfl
    rw [heq]; exact hd

omit [NeZero d] in
lemma tendsto_differenceQuotient_of_contDiff
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) (x : E) :
    Tendsto (fun h : ℝ => differenceQuotient i h v x) (𝓝[≠] 0)
      (𝓝 ((fderiv ℝ v x) (EuclideanSpace.single i 1))) := by
  have hdiff : Differentiable ℝ v := hv.differentiable_one
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  have hLineDiff :
      HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    have h_smulRight : HasDerivAt (fun s : ℝ => s • e) e 0 := by
      simpa using (hasDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const e
    simpa using h_smulRight.const_add x
  have hv_at : HasFDerivAt v (fderiv ℝ v x) x :=
    (hdiff x).hasFDerivAt
  have hComp :
      HasDerivAt (fun t : ℝ => v (x + t • e))
        ((fderiv ℝ v x) e) 0 := by
    have : x + (0 : ℝ) • e = x := by simp
    have hv_at_at0 : HasFDerivAt v (fderiv ℝ v x) (x + (0 : ℝ) • e) := by
      rw [this]; exact hv_at
    exact hv_at_at0.comp_hasDerivAt 0 hLineDiff
  have hpre :
      Tendsto (fun t : ℝ =>
        t⁻¹ • ((fun s : ℝ => v (x + s • e)) (0 + t) -
          (fun s : ℝ => v (x + s • e)) 0))
        (𝓝[≠] 0)
        (𝓝 ((fderiv ℝ v x) e)) :=
    hComp.tendsto_slope_zero
  have hCong :
      ∀ᶠ t : ℝ in 𝓝[≠] 0,
        t⁻¹ • ((fun s : ℝ => v (x + s • e)) (0 + t) -
              (fun s : ℝ => v (x + s • e)) 0) =
          differenceQuotient i t v x := by
    refine eventually_nhdsWithin_iff.mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro t ht
    have ht0 : t ≠ 0 := ht
    change t⁻¹ • (v (x + (0 + t) • e) - v (x + (0 : ℝ) • e)) = differenceQuotient i t v x
    have h0 : x + (0 : ℝ) • e = x := by simp
    have h1 : (0 : ℝ) + t = t := by ring
    simp only [h0, h1, smul_eq_mul, differenceQuotient, e]
    rw [div_eq_inv_mul]
  exact hpre.congr' hCong

omit [NeZero d] in
lemma lipschitz_of_contDiff_compactSupport
    {η : E → ℝ} (hη_C1 : ContDiff ℝ 1 η) (hη_compact : HasCompactSupport η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, ‖η x - η y‖ ≤ L * ‖x - y‖ := by
  have hfderiv_cont : Continuous (fderiv ℝ η) := hη_C1.continuous_fderiv (by simp)
  have hfderiv_compact : HasCompactSupport (fderiv ℝ η) := hη_compact.fderiv ℝ
  rcases hfderiv_cont.bounded_above_of_compact_support hfderiv_compact with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, fun x y => ?_⟩
  have hbnd : ∀ z, ‖fderiv ℝ η z‖ ≤ max C 0 := fun z =>
    (hC z).trans (le_max_left _ _)
  have hbnd_nn : ∀ z, ‖fderiv ℝ η z‖₊ ≤
      NNReal.mk (max C 0) (le_max_right _ _) := by
    intro z
    change ‖fderiv ℝ η z‖ ≤ max C 0
    exact hbnd z
  have hLip : LipschitzWith (NNReal.mk (max C 0) (le_max_right _ _)) η :=
    lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (hη_C1.differentiable (by norm_cast)) hbnd_nn
  have hdist : dist (η x) (η y) ≤ max C 0 * dist x y := by
    have := hLip.dist_le_mul x y
    change dist (η x) (η y) ≤ max C 0 * dist x y at this
    exact this
  rw [show ‖η x - η y‖ = dist (η x) (η y) from (Real.dist_eq _ _).symm,
    show ‖x - y‖ = dist x y from (dist_eq_norm _ _).symm]
  exact hdist

omit [NeZero d] in
theorem integrable_mul_fderiv_apply_of_memLp
    {Ω : Set E} {w : E → ℝ} (hw : MemLp w 2 (volume.restrict Ω))
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (i : Fin d) :
    Integrable (fun x => w x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      (volume.restrict Ω) := by
  have hdφ : MemLp (fun x : E => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) 2
      (volume.restrict Ω) :=
    (((hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
      continuous_const).memLp_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1))).restrict _
  exact MemLp.integrable_mul hw hdφ

omit [NeZero d] in
theorem integral_differenceQuotient_mul_eq_neg_integral_mul_differenceQuotient
    (k : Fin d) {h : ℝ} (_hh : h ≠ 0) {f g : E → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, differenceQuotient k h f x * g x) =
      -(∫ x, f x * differenceQuotient k (-h) g x) := by
  have hhf : MemLp f 2 (volume.restrict (Set.univ : Set E)) := by simpa using hf
  have hhg : MemLp g 2 (volume.restrict (Set.univ : Set E)) := by simpa using hg
  have hi := (difference_quotient_pairing
    (Ω := Set.univ) (a := h • EuclideanSpace.single k 1) (fun _ => Iff.rfl) hhf hhg h).2.2
  simpa only [differenceQuotient,setIntegral_univ,neg_smul,sub_eq_add_neg] using hi

end RieszSupport
end RadialPower.ProjectionBoundaryRegularity
