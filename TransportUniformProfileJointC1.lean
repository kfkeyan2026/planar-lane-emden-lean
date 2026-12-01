import TransportActualProfileJointC1
import FiniteTailCompactProperty

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff
namespace RadialPower

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Genuine joint C1 of initial value and the planar spatial point. -/
def FiniteJointC1ProfileProperty (p q s : ℝ) : Prop :=
  ∀ powerFamily : ∀ σ, PowerSolution p q σ, ∀ y : Plane,
    ContDiffAt ℝ 1 (fun z : ℝ × Plane =>
      ((powerFamily z.1).u ‖z.2‖, (powerFamily z.1).v ‖z.2‖)) (s,y)

/-- A common physical-power threshold gives true joint C1, uniformly over
ratio and initial-value ranges, with the radial centre included. -/
theorem ExpansionParameterInterval.uniform_joint_C1_profile
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) :
    ∃ P : ℝ, 1 < P ∧ ∀ p ≥ P, ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u,
      FiniteJointC1ProfileProperty p (κ*p) s := by
  let Q : ℝ → (ℝ × ℝ) → ℝ → Prop := fun _ z ρ =>
    FiniteJointC1ProfileProperty (1/ρ) (z.1/ρ) z.2
  obtain ⟨δ,C,hδ,_hC,huniform⟩ := compact_uniform_positive_property
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc k₀ k₁ ×ˢ Icc l u)) Q
    (fun _ _ _ h => h) (by
      intro z hz
      obtain ⟨δ,b,hδ,hb,_hbκ,hlocal⟩ := finitePairFamily_parameter_point_contDiffAt
        globalSolution (hJ.finite hz.2) (hk₀.trans_le hz.1.1)
      refine ⟨δ,1,hδ,by norm_num,?_⟩
      filter_upwards [Metric.ball_mem_nhds z hb] with y hy
      intro ρ hρ
      have hnorm : ‖(y.1-z.1,y.2-z.2)‖ ≤ b := by
        simpa only [dist_eq_norm,Prod.sub_def] using (Metric.mem_ball.mp hy).le
      have h := hlocal (y.1-z.1,y.2-z.2) hnorm ρ hρ
      rw [show z.1+(y.1-z.1)=y.1 by ring] at h
      simpa only [Q,FiniteJointC1ProfileProperty,add_sub_cancel] using h)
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
