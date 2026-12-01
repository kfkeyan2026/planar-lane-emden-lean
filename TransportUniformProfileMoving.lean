import TransportFiniteProfileMoving
import FiniteTailCompactProperty

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff
namespace RadialPower

def FiniteMovingProfileProperty (p q s : ℝ) : Prop :=
  ∀ powerFamily : ∀ σ, PowerSolution p q σ,
  ∀ σ r : ℝ → ℝ, ∀ σ' r' : ℝ,
    σ 0 = s → HasDerivAt σ σ' 0 → HasDerivAt r r' 0 →
    (∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ r t) →
    HasDerivAt (fun t => ((powerFamily (σ t)).u (r t), (powerFamily (σ t)).v (r t)))
      (r' • (deriv (powerFamily (σ 0)).u (r 0), deriv (powerFamily (σ 0)).v (r 0)) +
        σ' • deriv (fun τ => ((powerFamily τ).u (r 0), (powerFamily τ).v (r 0))) (σ 0)) 0

/-- A common physical-power threshold retains every moving-radius and
moving-initial-value curve, including the regular center. -/
theorem ExpansionParameterInterval.uniform_moving_profile
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) :
    ∃ P : ℝ, 1 < P ∧ ∀ p ≥ P, ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u,
      FiniteMovingProfileProperty p (κ*p) s := by
  let Q : ℝ → (ℝ × ℝ) → ℝ → Prop := fun _ z ρ =>
    FiniteMovingProfileProperty (1/ρ) (z.1/ρ) z.2
  obtain ⟨δ,C,hδ,_hC,huniform⟩ := compact_uniform_positive_property
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc k₀ k₁ ×ˢ Icc l u)) Q
    (fun _ _ _ h => h) (by
      intro z hz
      obtain ⟨δ,b,hδ,hb,_hbκ,hlocal⟩ := finitePairFamily_moving_parameter_radius
        globalSolution (hJ.finite hz.2) (hk₀.trans_le hz.1.1)
      refine ⟨δ,1,hδ,by norm_num,?_⟩
      filter_upwards [Metric.ball_mem_nhds z hb] with y hy
      intro ρ hρ
      have hnorm : ‖(y.1-z.1,y.2-z.2)‖ ≤ b := by
        simpa only [dist_eq_norm,Prod.sub_def] using (Metric.mem_ball.mp hy).le
      have h := hlocal (y.1-z.1,y.2-z.2) hnorm ρ hρ
      rw [show z.1+(y.1-z.1)=y.1 by ring] at h
      simpa only [Q,FiniteMovingProfileProperty,add_sub_cancel] using h)
  refine ⟨max 2 (1/δ),lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro p hp κ hκ s hs
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num : (0:ℝ)<2)
    ((le_max_left _ _).trans hp)
  have hr : 1/p ≤ δ := (div_le_iff₀ hp0).mpr (by
    have h := mul_le_mul_of_nonneg_right ((le_max_right 2 (1/δ)).trans hp) hδ.le
    simpa only [one_div_mul_cancel hδ.ne',mul_comm] using h)
  have h := huniform (κ,s) ⟨hκ,hs⟩ (1/p) ⟨one_div_pos.mpr hp0,hr⟩
  simpa only [Q,one_div,div_eq_mul_inv,one_mul,inv_inv] using h

end RadialPower
