import ProjectionDifferenceCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Testing the original weak equation with the actual backward difference
of the forward difference yields the exact differentiated energy identity. -/
theorem flux_difference_identity {Ω : Set E} {a : E}
    (hΩa : ∀ x : E, x+a∈Ω ↔ x∈Ω) {u : E → ℝ}
    (hu : DeGiorgi.MemH01 u Ω) (w : DeGiorgi.MemW1pWitness 2 u Ω)
    {J F : E → E} {g : E → ℝ}
    (hJ : MemLp J 2 (volume.restrict Ω)) (hF : MemLp F 2 (volume.restrict Ω))
    (heq : ∀ (φ : E → ℝ), DeGiorgi.MemH01 φ Ω →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      (∫ x in Ω, ⟪J x,wφ.weakGrad x⟫_ℝ) =
        (∫ x in Ω, ⟪F x,wφ.weakGrad x⟫_ℝ) + ∫ x in Ω, g x*φ x)
    (h : ℝ) :
    (∫ x in Ω, ⟪fieldDifference a h J x,fieldDifference a h w.weakGrad x⟫_ℝ) =
      (∫ x in Ω, ⟪fieldDifference a h F x,fieldDifference a h w.weakGrad x⟫_ℝ) -
        ∫ x in Ω, g x*fieldDifference (-a) (-h) (fieldDifference a h u) x := by
  have hΩneg : ∀ x : E, x + -a ∈ Ω ↔ x ∈ Ω := by
    intro x
    simpa only [neg_add_cancel_right] using (hΩa (x + -a)).symm
  let q := fieldDifference a h u
  let wq := differenceWitness hΩa w h
  have hq : DeGiorgi.MemH01 q Ω := fieldDifference_memH01 hΩa hu h
  have htest := heq (fieldDifference (-a) (-h) q)
    (fieldDifference_memH01 hΩneg hq (-h)) (differenceWitness hΩneg wq (-h))
  change (∫ x in Ω, ⟪J x,fieldDifference (-a) (-h) wq.weakGrad x⟫_ℝ) =
    (∫ x in Ω, ⟪F x,fieldDifference (-a) (-h) wq.weakGrad x⟫_ℝ) +
      ∫ x in Ω, g x*fieldDifference (-a) (-h) q x at htest
  have hleft := fieldDifference_inner_pairing hΩa hJ wq.weakGrad_memLp h
  have hright := fieldDifference_inner_pairing hΩa hF wq.weakGrad_memLp h
  change (∫ x in Ω, ⟪fieldDifference a h J x,wq.weakGrad x⟫_ℝ) =
      (∫ x in Ω, ⟪fieldDifference a h F x,wq.weakGrad x⟫_ℝ) -
        ∫ x in Ω, g x*fieldDifference (-a) (-h) q x
  linarith

omit [NeZero d] in
theorem coefficient_action_memLp {Ω : Set E} {A : E → (E →L[ℝ] E)}
    (hA : Continuous A) {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M)
    {G : E → E} (hG : MemLp G 2 (volume.restrict Ω)) :
    MemLp (fun x => A x (G x)) 2 (volume.restrict Ω) := by
  apply hG.of_le_mul (c := M)
  · exact (show Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) by fun_prop).comp_aestronglyMeasurable (hA.aestronglyMeasurable.prodMk hG.aestronglyMeasurable)
  · exact .of_forall fun x => (A x).le_opNorm (G x) |>.trans
      (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

def coefficientRemainder (A : E → (E →L[ℝ] E)) (a : E) (h : ℝ)
    (G : E → E) (x : E) : E := h⁻¹ • ((A (x+a)-A x) (G x))

omit [NeZero d] in
theorem coefficient_difference_product (A : E → (E →L[ℝ] E)) (a : E) (h : ℝ)
    (G : E → E) (x : E) :
    fieldDifference a h (fun y => A y (G y)) x =
      A (x+a) (fieldDifference a h G x) + coefficientRemainder A a h G x := by
  simp only [fieldDifference, coefficientRemainder, map_smul, map_sub,
    sub_apply, smul_sub]
  abel

omit [NeZero d] in
theorem coefficientRemainder_norm_le {A : E → (E →L[ℝ] E)} {K : ℝ≥0}
    (hA : LipschitzWith K A) (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (G : E → E) (x : E) :
    ‖coefficientRemainder A (h • EuclideanSpace.single i 1) h G x‖ ≤ (K : ℝ)*‖G x‖ := by
  have hdiff := hA.norm_sub_le (x + h • EuclideanSpace.single i 1) x
  have hvec : ‖h • (EuclideanSpace.single i 1 : E)‖ = |h| := by simp [norm_smul,Real.norm_eq_abs]
  simp only [add_sub_cancel_left, hvec] at hdiff
  calc
    _ = |h|⁻¹ * ‖(A (x+h • EuclideanSpace.single i 1)-A x) (G x)‖ := by
      simp only [coefficientRemainder, norm_smul, Real.norm_eq_abs, abs_inv]
    _ ≤ |h|⁻¹ * ((K : ℝ)*|h| * ‖G x‖) := by
      gcongr
      exact ((A (x+h • EuclideanSpace.single i 1)-A x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))
    _ = _ := by field_simp [abs_ne_zero.mpr hh]

omit [NeZero d] in
theorem coefficientRemainder_memLp {Ω : Set E} {A : E → (E →L[ℝ] E)} {K : ℝ≥0}
    (hA : LipschitzWith K A) (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    {G : E → E} (hG : MemLp G 2 (volume.restrict Ω)) :
    MemLp (coefficientRemainder A (h • EuclideanSpace.single i 1) h G) 2 (volume.restrict Ω) := by
  apply hG.of_le_mul (c := (K : ℝ))
  · have hAc : Continuous (fun x : E => A (x+h • EuclideanSpace.single i 1)-A x) :=
      (hA.continuous.comp (continuous_id.add continuous_const)).sub hA.continuous
    exact ((show Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) by fun_prop).comp_aestronglyMeasurable (hAc.aestronglyMeasurable.prodMk hG.aestronglyMeasurable)).const_smul h⁻¹
  · exact .of_forall (coefficientRemainder_norm_le hA i hh G)

end RadialPower.ProjectionBoundaryRegularity
