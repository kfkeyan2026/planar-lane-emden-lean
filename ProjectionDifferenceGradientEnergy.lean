import ProjectionDifferenceEquation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem backward_difference_l2Size_le_gradient {Ω : Set E} (hΩ : IsOpen Ω)
    (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (hΩa : ∀ x : E, x+h • EuclideanSpace.single i 1∈Ω ↔ x∈Ω)
    {q : E → ℝ} (hq : DeGiorgi.MemH01 q Ω)
    (wq : DeGiorgi.MemW1pWitness 2 q Ω) :
    l2Size Ω (fieldDifference (-(h • EuclideanSpace.single i 1)) (-h) q) ≤
      l2Size Ω wq.weakGrad := by
  have hΩneg : ∀ x : E, x+(-h) • EuclideanSpace.single i 1∈Ω ↔ x∈Ω := by
    intro x
    convert! (hΩa (x+-(h • EuclideanSpace.single i 1))).symm using 2
    · simp only [neg_smul]
    · abel
  have hd := memH01_difference_energy hΩ i (neg_ne_zero.mpr hh) hΩneg hq wq
  have hpoint := l2Size_le_mul (wq.weakGrad_component_memLp i) wq.weakGrad_memLp
    (C := 1) (.of_forall fun x => by simpa using PiLp.norm_apply_le (wq.weakGrad x) i)
  have hdreal := ENNReal.toReal_mono (wq.weakGrad_component_memLp i).2.ne hd
  calc
    _ ≤ l2Size Ω (fun x => wq.weakGrad x i) := by
      have he : fieldDifference (-(h • EuclideanSpace.single i 1)) (-h) q =
          differenceQuotient i (-h) q := by
        funext x
        change (-h)⁻¹ * (q (x + -(h • EuclideanSpace.single i 1)) - q x) =
          (q (x + (-h) • EuclideanSpace.single i 1) - q x) / (-h)
        simp only [neg_smul, div_eq_mul_inv, mul_comm]
      simpa only [l2Size, he] using hdreal
    _ ≤ _ := by simpa only [one_mul] using hpoint

/-- A genuine differentiated weak-PDE energy estimate. The equation is tested
with the backward difference of the forward quotient, the coefficient product
rule is exact, and ellipticity and Cauchy--Schwarz supply the estimate.
No estimate for the gradient of the quotient is an assumption. -/
theorem weak_equation_difference_gradient_bound {Ω : Set E} (hΩ : IsOpen Ω)
    {A : E → (E →L[ℝ] E)} {K : ℝ≥0} (hA : LipschitzWith K A)
    {M lam : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) (hlam : 0 < lam)
    (hell : ∀ x∈Ω, ∀ v : E, lam*‖v‖^2 ≤ ⟪A x v,v⟫_ℝ)
    {u : E → ℝ} (hu : DeGiorgi.MemH01 u Ω)
    (w : DeGiorgi.MemW1pWitness 2 u Ω) {F : E → E} {g : E → ℝ}
    (hF : MemLp F 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (heq : ∀ (φ : E → ℝ), DeGiorgi.MemH01 φ Ω →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      (∫ x in Ω, ⟪A x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        (∫ x in Ω, ⟪F x,wφ.weakGrad x⟫_ℝ) + ∫ x in Ω, g x*φ x)
    (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (hΩa : ∀ x : E, x+h • EuclideanSpace.single i 1∈Ω ↔ x∈Ω) :
    l2Size Ω (fieldDifference (h • EuclideanSpace.single i 1) h w.weakGrad) ≤
      (l2Size Ω (fieldDifference (h • EuclideanSpace.single i 1) h F) +
        (K : ℝ)*l2Size Ω w.weakGrad + l2Size Ω g)/lam := by
  let a : E := h • EuclideanSpace.single i 1
  let q := fieldDifference a h u
  let Q := fieldDifference a h w.weakGrad
  let R := coefficientRemainder A a h w.weakGrad
  let wq := differenceWitness hΩa w h
  have hq : DeGiorgi.MemH01 q Ω := fieldDifference_memH01 hΩa hu h
  have hQ : MemLp Q 2 (volume.restrict Ω) := fieldDifference_memLp hΩa w.weakGrad_memLp h
  have hR : MemLp R 2 (volume.restrict Ω) := coefficientRemainder_memLp hA i hh w.weakGrad_memLp
  have hJ := coefficient_action_memLp hA.continuous hM w.weakGrad_memLp
  have hAFQ : MemLp (fun x => A (x+a) (Q x)) 2 (volume.restrict Ω) :=
    coefficient_action_memLp (hA.continuous.comp (continuous_id.add continuous_const))
      (fun x => hM (x+a)) hQ
  have hDF := fieldDifference_memLp hΩa hF h
  have hΩneg : ∀ x : E, x + -a ∈ Ω ↔ x ∈ Ω := by
    intro x
    convert! (hΩa (x + -a)).symm using 2
    dsimp [a]
    abel
  have hDq := fieldDifference_memLp hΩneg wq.memLp (-h)
  have hdq := backward_difference_l2Size_le_gradient hΩ i hh hΩa hq wq
  have hRn : l2Size Ω R ≤ (K : ℝ)*l2Size Ω w.weakGrad :=
    l2Size_le_mul hR w.weakGrad_memLp (.of_forall (coefficientRemainder_norm_le hA i hh w.weakGrad))
  have hidentity := flux_difference_identity hΩa hu w hJ hF heq h
  have hsplit : (∫ x in Ω, ⟪fieldDifference a h (fun y => A y (w.weakGrad y)) x,Q x⟫_ℝ) =
      (∫ x in Ω, ⟪A (x+a) (Q x),Q x⟫_ℝ) + ∫ x in Ω, ⟪R x,Q x⟫_ℝ := by
    simp only [coefficient_difference_product, inner_add_left]
    exact integral_add (inner_integrable hAFQ hQ) (inner_integrable hR hQ)
  have henergy : (∫ x in Ω, ⟪A (x+a) (Q x),Q x⟫_ℝ) =
      (∫ x in Ω, ⟪fieldDifference a h F x,Q x⟫_ℝ) -
        (∫ x in Ω, g x*fieldDifference (-a) (-h) q x) - ∫ x in Ω, ⟪R x,Q x⟫_ℝ := by
    linarith
  have hcoercive : lam*(l2Size Ω Q)^2 ≤ ∫ x in Ω, ⟪A (x+a) (Q x),Q x⟫_ℝ := by
    rw [← integral_norm_sq_eq_l2Size_sq hQ, ← integral_const_mul]
    apply integral_mono_ae
      ((hQ.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul lam)
      (inner_integrable hAFQ hQ)
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact hell (x+a) ((hΩa x).mpr hx) (Q x)
  have hFbound := abs_integral_inner_le_l2Size hDF hQ
  have hRbound := abs_integral_inner_le_l2Size hR hQ
  have hgBound : |∫ x in Ω, g x*fieldDifference (-a) (-h) q x| ≤
      l2Size Ω g*l2Size Ω (fieldDifference (-a) (-h) q) := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using abs_integral_inner_le_l2Size hg hDq
  have hupper : lam*(l2Size Ω Q)^2 ≤
      (l2Size Ω (fieldDifference a h F)+(K : ℝ)*l2Size Ω w.weakGrad+l2Size Ω g)*l2Size Ω Q := by
    rw [henergy] at hcoercive
    have hF0 := le_abs_self (∫ x in Ω, ⟪fieldDifference a h F x,Q x⟫_ℝ)
    have hg0 := neg_le_abs (∫ x in Ω, g x*fieldDifference (-a) (-h) q x)
    have hR0 := neg_le_abs (∫ x in Ω, ⟪R x,Q x⟫_ℝ)
    have hRm := mul_le_mul_of_nonneg_right hRn (l2Size_nonneg Ω Q)
    have hgm := mul_le_mul_of_nonneg_left hdq (l2Size_nonneg Ω g)
    change l2Size Ω g*l2Size Ω (fieldDifference (-a) (-h) q) ≤ l2Size Ω g*l2Size Ω Q at hgm
    nlinarith
  change l2Size Ω Q ≤ (l2Size Ω (fieldDifference a h F)+(K : ℝ)*l2Size Ω w.weakGrad+l2Size Ω g)/lam
  apply (le_div_iff₀ hlam).mpr
  by_cases hz : l2Size Ω Q = 0
  · rw [hz, zero_mul]
    exact add_nonneg (add_nonneg (l2Size_nonneg _ _)
      (mul_nonneg K.coe_nonneg (l2Size_nonneg _ _))) (l2Size_nonneg _ _)
  · have hn : 0 < l2Size Ω Q := lt_of_le_of_ne (l2Size_nonneg Ω Q) (Ne.symm hz)
    nlinarith

end RadialPower.ProjectionBoundaryRegularity
