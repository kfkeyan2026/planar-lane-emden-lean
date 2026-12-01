import MatchingGreenJointC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped Topology ContDiff
namespace RadialPower.Geometric
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Actual joint C1 on a compact set controls the true spatial partial
derivative, without requiring a supplied derivative bound. -/
theorem compact_joint_C1_spatial_bound {F : V × V → ℝ} {S : Set (V × V)}
    (hS : IsCompact S) (hF : ∀ z ∈ S, ContDiffAt ℝ 1 F z) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ S,
      ContDiffAt ℝ 1 (fun x => F (x,z.2)) z.1 ∧
      |F z| ≤ C ∧ ‖fderiv ℝ (fun x => F (x,z.2)) z.1‖ ≤ C := by
  obtain ⟨A,hA⟩ := hS.exists_bound_of_continuousOn
    (show ContinuousOn F S from fun z hz => (hF z hz).continuousAt.continuousWithinAt)
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ F) S from
      fun z hz => ((hF z hz).continuousAt_fderiv (by norm_num)).continuousWithinAt)
  refine ⟨1+|A|+|B|,by positivity,?_⟩
  intro z hz
  have hc : ContDiffAt ℝ 1 (fun x => F (x,z.2)) z.1 :=
    (hF z hz).comp z.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hin : HasFDerivAt (fun x : V => (x,z.2)) (ContinuousLinearMap.inl ℝ V V) z.1 := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) z.2 z.1)
    have he : (ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] V) =
        ContinuousLinearMap.inl ℝ V V := by ext v <;> rfl
    rw [he] at h
    simpa only [id_eq] using h
  have hd : HasFDerivAt (fun x => F (x,z.2))
      ((fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ V V)) z.1 :=
    ((hF z hz).differentiableAt (by norm_num)).hasFDerivAt.comp z.1 hin
  have hn : ‖fderiv ℝ (fun x => F (x,z.2)) z.1‖ ≤ ‖fderiv ℝ F z‖ := by
    rw [hd.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ V V))
  refine ⟨hc,?_,?_⟩
  · have ht := hA z hz
    rw [Real.norm_eq_abs] at ht
    linarith [le_abs_self A,abs_nonneg B]
  · exact (hn.trans (hB z hz)).trans (by linarith [le_abs_self B,abs_nonneg A])

end RadialPower.Geometric
