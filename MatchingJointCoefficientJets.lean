import MatchingStateCoordinates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set RadialShooting
open scoped ContDiff
namespace RadialPower.Matching
open C1Algebra
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem ExpansionParameterInterval.uniform_joint_coefficient_jets
    {k₀ k₁ m l u T : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hT : 0≤T) (n : ℕ) :
    ∃ P D : ℝ,0<P ∧ 0<D ∧ ∀ p κ : ℝ,P≤p → κ∈Icc k₀ k₁ →
      ∀ x : H×(Fin n → ℝ×ℝ),‖x.2‖≤T →
      1<p ∧ 1<κ*p ∧ ∀ i : Fin n,
      ContDiffAt ℝ 1 (fun y : H×(Fin n → ℝ×ℝ)=>shiftedCoefficient p κ (y.2 i).2) x ∧
      ∀ L : ((ℝ×ℝ)×(ℝ×ℝ)) →L[ℝ] ℝ,‖L‖≤1 →
        BoundAt (fun y : H×(Fin n → ℝ×ℝ)=>L (shiftedCoefficient p κ (y.2 i).2-
          entireCoefficientMap globalSolution (massRatioParameter globalSolution κ))) x (D/p) ∧
        BoundAt (fun y : H×(Fin n → ℝ×ℝ)=>L (shiftedCoefficient p κ (y.2 i).2)) x D ∧
        BoundAt (fun y : H×(Fin n → ℝ×ℝ)=>L (shiftedCoefficientError p κ (y.2 i).2)) x (D/p^2) := by
  obtain ⟨P,D,hP,hD,hjets⟩ := ExpansionParameterInterval.uniform_shifted_coefficient_jets hJ hk₀ hk hT
  refine ⟨P,D,hP,hD,?_⟩
  intro p κ hp hκ x hx
  have ht (i : Fin n) : |(x.2 i).2|≤T :=
    (norm_snd_le (x.2 i)).trans ((norm_le_pi_norm x.2 i).trans hx)
  have hp1 : 1<p := by
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨i⟩ := hn
      exact (hjets p κ (x.2 i).2 hp hκ (ht i)).1
    · exact (hjets p κ 0 hp hκ (by simpa using hT)).1
  have hqp : 1<κ*p := (hjets p κ 0 hp hκ (by simpa using hT)).2.1
  refine ⟨hp1,hqp,?_⟩
  intro i
  let τ := stateCoordinate (H := H) i (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hτ : ‖τ‖≤1 := stateCoordinate_norm_le i _ (ContinuousLinearMap.norm_snd_le _ _ _)
  have hi := hjets p κ (x.2 i).2 hp hκ (ht i)
  refine ⟨hi.2.2.1.comp (f := fun y=>τ y) (g := shiftedCoefficient p κ) x τ.contDiff.contDiffAt,?_⟩
  intro L hL
  obtain ⟨ha,hb,hc⟩ := hi.2.2.2 L hL
  exact ⟨boundAt_comp_clm τ ha hτ,boundAt_comp_clm τ hb hτ,boundAt_comp_clm τ hc hτ⟩

end RadialPower.Matching
