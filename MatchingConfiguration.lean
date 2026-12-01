import MatchingSystem

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped Topology ContDiff
namespace RadialPower.Matching
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem configurationPhi_contDiffAt {n N : ℕ} {R : Plane → ℝ}
    {G : Plane → Plane → ℝ} {ξ : Fin n → Plane}
    (hR : ∀ i, ContDiffAt ℝ N R (ξ i))
    (hG : ∀ i j, i ≠ j → ContDiffAt ℝ N (fun z : Plane×Plane => G z.1 z.2) (ξ i,ξ j))
    (i : Fin n) : ContDiffAt ℝ N (fun η => configurationPhi R G η i) ξ := by
  classical
  have hr := (hR i).comp ξ (contDiffAt_apply ℝ Plane i ξ)
  have hg : ∀ j ∈ Finset.univ.erase i,
      ContDiffAt ℝ N (fun η : Fin n → Plane => G (η i) (η j)) ξ := by
    intro j hj
    exact (hG i j (Finset.ne_of_mem_erase hj).symm).comp ξ
      ((contDiffAt_apply ℝ Plane i ξ).prodMk (contDiffAt_apply ℝ Plane j ξ))
  exact hr.sub (ContDiffAt.sum hg)

theorem leadingConfiguration_contDiffAt {n N : ℕ} (κ : ℝ) {R : Plane → ℝ}
    {G : Plane → Plane → ℝ} {ξ : Fin n → Plane}
    (hR : ∀ i, ContDiffAt ℝ N R (ξ i))
    (hG : ∀ i j, i ≠ j → ContDiffAt ℝ N (fun z : Plane×Plane => G z.1 z.2) (ξ i,ξ j)) :
    ContDiffAt ℝ N (leadingConfiguration κ R G) ξ := by
  apply contDiffAt_pi.2
  intro i
  exact ((contDiffAt_const.mul (configurationPhi_contDiffAt hR hG i)).add
    contDiffAt_const).prodMk contDiffAt_const

theorem leadingConfiguration_joint_contDiffAt {n N : ℕ} {κ : ℝ} (hκ : 0<κ)
    {R : Plane → ℝ} {G : Plane → Plane → ℝ} {ξ : Fin n → Plane}
    (hR : ∀ i, ContDiffAt ℝ N R (ξ i))
    (hG : ∀ i j, i ≠ j → ContDiffAt ℝ N (fun z : Plane×Plane => G z.1 z.2) (ξ i,ξ j)) :
    ContDiffAt ℝ N (fun z : ℝ×(Fin n → Plane) => leadingConfiguration z.1 R G z.2) (κ,ξ) := by
  obtain ⟨_,_,hL,hT⟩ := actual_leading_constants_smooth hκ N
  apply contDiffAt_pi.2
  intro i
  exact ((contDiffAt_const.mul ((configurationPhi_contDiffAt hR hG i).comp
    (κ,ξ) contDiffAt_snd)).add (hL.comp (κ,ξ) contDiffAt_fst)).prodMk
      (hT.comp (κ,ξ) contDiffAt_fst)

/-- The constants bound actual values and genuine configuration derivatives.
The geometry hypotheses are explicit, and are later instantiated by canonical Green data. -/
theorem leadingConfiguration_uniform_C1 {n : ℕ} {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    {R : Plane → ℝ} {G : Plane → Plane → ℝ} {K : Set (Fin n → Plane)}
    (hK : IsCompact K)
    (hR : ∀ ξ∈K, ∀ i, ContDiffAt ℝ 1 R (ξ i))
    (hG : ∀ ξ∈K, ∀ i j, i ≠ j →
      ContDiffAt ℝ 1 (fun z : Plane×Plane => G z.1 z.2) (ξ i,ξ j)) :
    ∃ C : ℝ, 0<C ∧ ∀ κ∈Icc k₀ k₁, ∀ ξ∈K,
      ‖leadingConfiguration κ R G ξ‖≤C ∧
      ‖fderiv ℝ (leadingConfiguration κ R G) ξ‖≤C := by
  let F : ℝ×(Fin n → Plane) → (Fin n → ℝ×ℝ) :=
    fun z => leadingConfiguration z.1 R G z.2
  have hF : ∀ z∈Icc k₀ k₁ ×ˢ K, ContDiffAt ℝ 1 F z := by
    intro z hz
    exact leadingConfiguration_joint_contDiffAt (hk₀.trans_le hz.1.1)
      (hR z.2 hz.2) (hG z.2 hz.2)
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (show ContinuousOn F (Icc k₀ k₁ ×ˢ K) from fun z hz => (hF z hz).continuousAt.continuousWithinAt)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ F) (Icc k₀ k₁ ×ˢ K) from
      fun z hz => ((hF z hz).continuousAt_fderiv (by norm_num)).continuousWithinAt)
  refine ⟨1+|A|+|B|,by positivity,?_⟩
  intro κ hκ ξ hξ
  have hv := hA (κ,ξ) ⟨hκ,hξ⟩
  have hd := hB (κ,ξ) ⟨hκ,hξ⟩
  have hh : HasFDerivAt (leadingConfiguration κ R G)
      ((fderiv ℝ F (κ,ξ)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → Plane))) ξ := by
    have hp : HasFDerivAt (fun η : Fin n → Plane => (κ,η))
        (ContinuousLinearMap.inr ℝ ℝ (Fin n → Plane)) ξ := by
      have h := (hasFDerivAt_const (𝕜 := ℝ) κ ξ).prodMk (hasFDerivAt_id (𝕜 := ℝ) ξ)
      have he : (0 : (Fin n → Plane) →L[ℝ] ℝ).prod
          (ContinuousLinearMap.id ℝ (Fin n → Plane)) = ContinuousLinearMap.inr ℝ ℝ (Fin n → Plane) := by
        ext η <;> rfl
      rw [he] at h
      simpa only [id_eq] using h
    exact ((hF (κ,ξ) ⟨hκ,hξ⟩).differentiableAt (by norm_num)).hasFDerivAt.comp ξ hp
  have hn : ‖fderiv ℝ (leadingConfiguration κ R G) ξ‖≤‖fderiv ℝ F (κ,ξ)‖ := by
    rw [hh.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (Fin n → Plane)))
  exact ⟨hv.trans (by linarith [le_abs_self A,abs_nonneg B]),
    (hn.trans hd).trans (by linarith [le_abs_self B,abs_nonneg A])⟩

end RadialPower.Matching
