import ProjectionDifferenceGradientEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace BigOperators

namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem vector_norm_le_sum_components (v : E) : ‖v‖ ≤ ∑ j, ‖v j‖ := by
  have he : (∑ j, PiLp.single 2 j (v j)) = v := by
    ext j
    simp
  calc
    ‖v‖ = ‖∑ j, PiLp.single 2 j (v j)‖ := congrArg norm he.symm
    _ ≤ ∑ j, ‖(PiLp.single 2 j (v j) : E)‖ := norm_sum_le Finset.univ _
    _ = _ := by simp only [PiLp.norm_single]

omit [NeZero d] in
theorem l2Size_le_sum_components {Ω : Set E} {F : E → E}
    (hF : MemLp F 2 (volume.restrict Ω)) :
    l2Size Ω F ≤ ∑ j, l2Size Ω (fun x => F x j) := by
  have hc (j : Fin d) : MemLp (fun x => ‖F x j‖) 2 (volume.restrict Ω) :=
    (hF.eval_piLp j).norm
  have hs : MemLp (fun x => ∑ j, ‖F x j‖) 2 (volume.restrict Ω) :=
    memLp_finsetSum _ (fun j _ => hc j)
  have hm := lpNorm_mono_real hs (fun x => vector_norm_le_sum_components (F x))
  have ht := lpNorm_sum_le (s := Finset.univ) (fun j _ => hc j) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [← toReal_eLpNorm hF.aestronglyMeasurable] at hm
  change l2Size Ω F ≤ _ at hm
  calc
    _ ≤ lpNorm (fun x => ∑ j, ‖F x j‖) 2 (volume.restrict Ω) := hm
    _ ≤ ∑ j, lpNorm (fun x => ‖F x j‖) 2 (volume.restrict Ω) := by
      convert! ht using 1
      congr 1
      funext x
      simp only [Finset.sum_apply]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← toReal_eLpNorm (hc j).aestronglyMeasurable]
      simp only [l2Size, eLpNorm_norm]

/-- The forcing bound is derived from actual compactly supported global
Sobolev witnesses; no difference-quotient estimate is a hypothesis. -/
theorem compact_sobolev_forcing_difference_bound {Ω : Set E}
    {F : E → E} (hc : ∀ j : Fin d, HasCompactSupport (fun x => F x j))
    (wF : ∀ j : Fin d, DeGiorgi.MemW1pWitness 2 (fun x => F x j) univ)
    (i : Fin d) {h : ℝ} (hh : h ≠ 0) :
    l2Size Ω (fieldDifference (h • EuclideanSpace.single i 1) h F) ≤
      ∑ j, l2Size univ (fun x => (wF j).weakGrad x i) := by
  have hF : MemLp F 2 volume := by
    rw [memLp_piLp_iff]
    intro j
    simpa only [Measure.restrict_univ] using (wF j).memLp
  have hDF : MemLp (fieldDifference (h • EuclideanSpace.single i 1) h F) 2 volume := by
    simpa only [Measure.restrict_univ] using
      fieldDifference_memLp (Ω := univ) (fun _ => by simp) (by simpa using hF) h
  refine (l2Size_le_sum_components (hDF.restrict Ω)).trans ?_
  apply Finset.sum_le_sum
  intro j _
  have hj01 : DeGiorgi.MemH01 (fun x => F x j) univ := by
    have hw : DeGiorgi.MemW1p (ENNReal.ofReal (2 : ℝ)) (fun x => F x j) univ := by
      simpa using (wF j).memW1p
    simpa using DeGiorgi.memW01p_of_memW1p_of_tsupport_subset isOpen_univ
      (by norm_num : (1 : ℝ) < 2) hw (hc j) (subset_univ _)
  have hj := memH01_difference_energy isOpen_univ i hh (fun _ => by simp) hj01 (wF j)
  have he : (fun x => fieldDifference (h • EuclideanSpace.single i 1) h F x j) =
      differenceQuotient i h (fun x => F x j) := by
    funext x
    simp only [fieldDifference, differenceQuotient, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, div_eq_mul_inv, mul_comm]
  change (eLpNorm _ 2 (volume.restrict Ω)).toReal ≤ _
  rw [he]
  apply ENNReal.toReal_mono ((wF j).weakGrad_component_memLp i).2.ne
  exact (eLpNorm_restrict_le _ _ _ _).trans (by simpa only [Measure.restrict_univ] using hj)

end RadialPower.ProjectionBoundaryRegularity
