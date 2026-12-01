import ReducedMovingGradientC1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace RadialPower.ReducedC1

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

open ReducedEquations

theorem circle_jet_from_pointwise_joint_field
    {N : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set (Fin N → Plane)} (ρ : ℝ) (i : Fin N)
    (f : ((Fin N → Plane) × Plane) → Y)
    (hf : ∀ ξ ∈ K, ∀ θ : ℝ,
      ContDiffAt ℝ 1 f (ξ, ξ i + (3 * ρ) • circleNormal θ)) :
    let F : ((Fin N → Plane) × ℝ) → Y :=
      fun z => f (z.1, z.1 i + (3 * ρ) • circleNormal z.2)
    ContDiffOn ℝ 1 F (K ×ˢ (univ : Set ℝ)) ∧
      ContinuousOn (movingParameterDerivative F) (K ×ˢ (univ : Set ℝ)) ∧
      ∀ ξ ∈ K, ∀ θ : ℝ,
        HasFDerivAt (fun β => F (β, θ))
          (movingParameterDerivative F (ξ, θ)) ξ := by
  dsimp only
  let F : ((Fin N → Plane) × ℝ) → Y :=
    fun z => f (z.1, z.1 i + (3 * ρ) • circleNormal z.2)
  let J : ((Fin N → Plane) × ℝ) → ((Fin N → Plane) × Plane) :=
    fun z => (z.1, z.1 i + (3 * ρ) • circleNormal z.2)
  have hJ : ContDiff ℝ 1 J := by
    exact contDiff_fst.prodMk
      (((contDiff_apply ℝ Plane i).comp contDiff_fst).add
        ((circleNormal_contDiff.comp contDiff_snd).const_smul (3 * ρ)))
  have hFat : ∀ z ∈ K ×ˢ (univ : Set ℝ), ContDiffAt ℝ 1 F z := by
    intro z hz
    exact (hf z.1 hz.1 z.2).comp z hJ.contDiffAt
  refine ⟨fun z hz => (hFat z hz).contDiffWithinAt, ?_, ?_⟩
  · intro z hz
    exact (((hFat z hz).continuousAt_fderiv (by norm_num)).clm_comp
      continuousAt_const).continuousWithinAt
  · intro ξ hξ θ
    have hline :
        HasFDerivAt (fun β : Fin N → Plane => (β, θ))
          (ContinuousLinearMap.inl ℝ (Fin N → Plane) ℝ) ξ := by
      simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk,
        add_zero, zero_add] using
        ((ContinuousLinearMap.inl ℝ (Fin N → Plane) ℝ).hasFDerivAt
          (x := ξ)).add_const ((0 : Fin N → Plane), θ)
    exact ((hFat (ξ, θ) ⟨hξ, Set.mem_univ θ⟩).differentiableAt
      (by norm_num)).hasFDerivAt.comp ξ hline

end RadialPower.ReducedC1
