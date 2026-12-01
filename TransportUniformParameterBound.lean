import TransportParameterLogBound
import FiniteTailCompactProperty

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter PlanarRadial RadialShooting
open scoped Topology ContDiff
namespace RadialPower

def FiniteParameterLogBound (C p q s : ℝ) : Prop :=
  ∀ pf : ∀ σ, PowerSolution p q σ, ∀ r ≥ 0,
    let D := deriv (fun σ => ((pf σ).u r,(pf σ).v r)) s
    |D.1|+|D.2| ≤ C*radialLogWeight r

theorem ExpansionParameterInterval.uniform_parameter_log_bound
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) :
    ∃ P C : ℝ, 1 < P ∧ 0 < C ∧ ∀ p ≥ P, ∀ κ ∈ Icc k₀ k₁,
      ∀ s ∈ Icc l u, FiniteParameterLogBound C p (κ*p) s := by
  let Q : ℝ → (ℝ × ℝ) → ℝ → Prop := fun C z ρ =>
    FiniteParameterLogBound C (1/ρ) (z.1/ρ) z.2
  obtain ⟨δ,C,hδ,hC,huniform⟩ := compact_uniform_positive_property
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc k₀ k₁ ×ˢ Icc l u)) Q
    (by
      intro C D hCD z ρ h pf r hr
      exact (h pf r hr).trans (mul_le_mul_of_nonneg_right hCD (radialLogWeight_pos hr).le))
    (by
      intro z hz
      obtain ⟨δ,b,C,hδ,hb,hC,_hbκ,hlocal⟩ := finite_profile_parameter_log_bound_local
        globalSolution (hJ.finite hz.2) (hk₀.trans_le hz.1.1)
      refine ⟨δ,C,hδ,hC,?_⟩
      filter_upwards [Metric.ball_mem_nhds z hb] with y hy
      intro ρ hρ
      have hnorm : ‖(y.1-z.1,y.2-z.2)‖ ≤ b := by
        simpa only [dist_eq_norm,Prod.sub_def] using (Metric.mem_ball.mp hy).le
      have h := hlocal (y.1-z.1,y.2-z.2) hnorm ρ hρ
      rw [show z.1+(y.1-z.1)=y.1 by ring] at h
      simpa only [Q,FiniteParameterLogBound,add_sub_cancel] using h)
  refine ⟨max 2 (1/δ),C,lt_of_lt_of_le (by norm_num) (le_max_left _ _),hC,?_⟩
  intro p hp κ hκ s hs
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num : (0:ℝ)<2)
    ((le_max_left _ _).trans hp)
  have hr : 1/p ≤ δ := (div_le_iff₀ hp0).mpr (by
    have h := mul_le_mul_of_nonneg_right ((le_max_right 2 (1/δ)).trans hp) hδ.le
    simpa only [one_div_mul_cancel hδ.ne',mul_comm] using h)
  have h := huniform (κ,s) ⟨hκ,hs⟩ (1/p) ⟨one_div_pos.mpr hp0,hr⟩
  simpa only [Q,one_div,div_eq_mul_inv,one_mul,inv_inv] using h

end RadialPower
