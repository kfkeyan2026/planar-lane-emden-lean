import MatchingResidualIdentity
import MatchingC1Algebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff
namespace RadialPower.Matching
namespace C1Algebra
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem BoundAt.mono {f : X → ℝ} {x : X} {A B : ℝ}
    (hf : BoundAt f x A) (hAB : A≤B) : BoundAt f x B :=
  ⟨hf.1,hf.2.1.trans hAB,hf.2.2.trans hAB⟩

theorem boundAt_sub {f g : X → ℝ} {x : X} {A B : ℝ}
    (hf : BoundAt f x A) (hg : BoundAt g x B) : BoundAt (fun y=>f y-g y) x (A+B) := by
  simpa only [sub_eq_add_neg] using boundAt_add hf (boundAt_neg hg)

theorem boundAt_clm_postcompose (L : E →L[ℝ] ℝ) (hL : ‖L‖≤1)
    {f : X → E} {x : X} {A : ℝ} (hf : DifferentiableAt ℝ f x)
    (hv : ‖f x‖≤A) (hd : ‖fderiv ℝ f x‖≤A) : BoundAt (fun y=>L (f y)) x A := by
  have hh := L.hasFDerivAt.comp x hf.hasFDerivAt
  refine ⟨hh.differentiableAt,?_,?_⟩
  · exact (L.le_opNorm (f x)).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans
      (by simpa only [one_mul] using hv))
  · change ‖fderiv ℝ (L ∘ f) x‖≤A
    rw [hh.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le L (fderiv ℝ f x)).trans
      ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans (by simpa only [one_mul] using hd))

end C1Algebra
open C1Algebra

/-- The actual radial inputs as scalar C1 jets; every coordinate projection
of norm at most one shares the same constants, independent of that projection. -/
theorem ExpansionParameterInterval.uniform_shifted_coefficient_jets
    {k₀ k₁ m l u T : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hT : 0≤T) :
    ∃ P D : ℝ,0<P ∧ 0<D ∧ ∀ p κ t : ℝ,P≤p → κ∈Icc k₀ k₁ → |t|≤T →
      1<p ∧ 1<κ*p ∧ ContDiffAt ℝ 1 (shiftedCoefficient p κ) t ∧
      ∀ L : ((ℝ×ℝ)×(ℝ×ℝ)) →L[ℝ] ℝ,‖L‖≤1 →
        BoundAt (fun t=>L (shiftedCoefficient p κ t-
          entireCoefficientMap globalSolution (massRatioParameter globalSolution κ))) t (D/p) ∧
        BoundAt (fun t=>L (shiftedCoefficient p κ t)) t D ∧
        BoundAt (fun t=>L (shiftedCoefficientError p κ t)) t (D/p^2) := by
  obtain ⟨P₁,D₁,hP₁,hD₁,hsmall⟩ :=
    ExpansionParameterInterval.uniform_shifted_coefficient_smallness hJ hk₀ hk hT
  obtain ⟨P₂,D₂,hP₂,hD₂,herr⟩ :=
    ExpansionParameterInterval.uniform_shifted_coefficient_C1 hJ hk₀ hk hT
  refine ⟨max P₁ P₂,D₁+D₂,hP₁.trans_le (le_max_left _ _),add_pos hD₁ hD₂,?_⟩
  intro p κ t hp hκ ht
  obtain ⟨hp1,hqp,hc,hδ,hv⟩ := hsmall p κ t ((le_max_left _ _).trans hp) hκ ht
  obtain ⟨_,_,_,hec,he⟩ := herr p κ t ((le_max_right _ _).trans hp) hκ ht
  have hp0 := zero_lt_one.trans hp1
  have hD1le : D₁≤D₁+D₂ := le_add_of_nonneg_right hD₂.le
  have hD2le : D₂≤D₁+D₂ := le_add_of_nonneg_left hD₁.le
  have hd : ‖fderiv ℝ (shiftedCoefficient p κ) t‖≤D₁/p := by
    rw [← norm_deriv_eq_norm_fderiv]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hδ
  refine ⟨hp1,hqp,hc,?_⟩
  intro L hL
  refine ⟨?_,?_,?_⟩
  · apply BoundAt.mono (A := D₁/p) _ (div_le_div_of_nonneg_right hD1le hp0.le)
    apply boundAt_clm_postcompose L hL ((hc.differentiableAt (by norm_num)).sub_const _)
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans hδ
    · rw [fderiv_sub_const]
      exact hd
  · apply BoundAt.mono (A := D₁) _ hD1le
    apply boundAt_clm_postcompose L hL (hc.differentiableAt (by norm_num))
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans hv
    · rw [← norm_deriv_eq_norm_fderiv]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans hv
  · apply BoundAt.mono (A := D₂/p^2) _ (div_le_div_of_nonneg_right hD2le (sq_nonneg p))
    apply boundAt_clm_postcompose L hL (hec.differentiableAt (by norm_num))
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans he
    · rw [← norm_deriv_eq_norm_fderiv]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans he

end RadialPower.Matching
