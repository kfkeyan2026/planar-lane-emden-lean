import ReducedC1ForceConfiguration

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

namespace RadialPower.ReducedC1

theorem compact_interval_C1_and_hasFDerivAt_of_joint
    {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (F : X × ℝ → Y) {t₀ : X} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ θ ∈ Icc a b, ContDiffAt ℝ 1 F (t₀, θ)) :
    ContDiffAt ℝ 1 (fun t => ∫ θ in a..b, F (t, θ)) t₀ ∧
      HasFDerivAt (fun t => ∫ θ in a..b, F (t, θ))
        (∫ θ in a..b,
          (fderiv ℝ F (t₀, θ)).comp (ContinuousLinearMap.inl ℝ X ℝ)) t₀ := by
  let S : Set (X × ℝ) := {z | ContDiffAt ℝ 1 F z}
  have hS : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change ContDiffAt ℝ 1 F z at hz
    change ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 F w
    exact hz.eventually (by norm_num : (1 : ℕ∞ω) ≠ ∞)
  have hsubset : ({t₀} : Set X) ×ˢ Icc a b ⊆ S := by
    rintro ⟨t, θ⟩ ⟨ht, hθ⟩
    have ht' : t = t₀ := Set.mem_singleton_iff.mp ht
    subst t
    exact hf θ hθ
  obtain ⟨U, V, hU, _hV, htU, hIV, hUV⟩ :=
    generalized_tube_lemma
      (isCompact_singleton : IsCompact ({t₀} : Set X))
      (isCompact_Icc : IsCompact (Icc a b)) hS hsubset
  have ht₀ : t₀ ∈ U := htU (by simp)
  have hjoint : ∀ z ∈ U ×ˢ Icc a b, ContDiffAt ℝ 1 F z := by
    intro z hz
    exact hUV ⟨hz.1, hIV hz.2⟩
  let D : X → ℝ → X →L[ℝ] Y :=
    fun t θ => (fderiv ℝ F (t, θ)).comp (ContinuousLinearMap.inl ℝ X ℝ)
  have hF : ContinuousOn (fun z : X × ℝ => F (z.1, z.2))
      (U ×ˢ Icc a b) := by
    intro z hz
    exact (hjoint z hz).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fun z : X × ℝ => D z.1 z.2)
      (U ×ˢ Icc a b) := by
    intro z hz
    have hc : ContinuousAt (fderiv ℝ F) z :=
      (hjoint z hz).continuousAt_fderiv (by norm_num)
    exact (hc.clm_comp continuousAt_const).continuousWithinAt
  have hd : ∀ t ∈ U, ∀ θ ∈ Icc a b,
      HasFDerivAt (fun s => F (s, θ)) (D t θ) t := by
    intro t ht θ hθ
    have hi : HasFDerivAt (fun s : X => (s, θ))
        (ContinuousLinearMap.inl ℝ X ℝ) t := by
      exact (hasFDerivAt_id t).prodMk (hasFDerivAt_const θ t)
    exact ((hjoint (t, θ) ⟨ht, hθ⟩).differentiableAt
      (by norm_num)).hasFDerivAt.comp t hi
  constructor
  · exact (compact_interval_parameter_frechet_contDiffOn hU hab
      (fun t θ => F (t, θ)) D hF hD hd).contDiffAt (hU.mem_nhds ht₀)
  · exact compact_interval_parameter_hasFDerivAt hU ht₀ hab
      (fun t θ => F (t, θ)) D hF hD hd

theorem compact_interval_contDiffAt_of_joint
    {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (F : X × ℝ → Y) {t₀ : X} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ θ ∈ Icc a b, ContDiffAt ℝ 1 F (t₀, θ)) :
    ContDiffAt ℝ 1 (fun t => ∫ θ in a..b, F (t, θ)) t₀ := by
  exact (compact_interval_C1_and_hasFDerivAt_of_joint F hab hf).1

end RadialPower.ReducedC1
