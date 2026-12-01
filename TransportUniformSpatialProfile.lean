import TransportFiniteSpatialProfile
import FiniteTailCompactProperty

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff
namespace RadialPower

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual planar profile evaluation admits every differentiable spatial
curve, including curves through the regular radial centre. -/
def FiniteMovingSpatialProfileProperty (p q s : ℝ) : Prop :=
  ∀ powerFamily : ∀ σ, PowerSolution p q σ,
  ∀ σ : ℝ → ℝ, ∀ Y : ℝ → Plane, ∀ σ' : ℝ, ∀ Y' : Plane,
    σ 0 = s → HasDerivAt σ σ' 0 → HasDerivAt Y Y' 0 →
    HasDerivAt (fun t => ((powerFamily (σ t)).u ‖Y t‖, (powerFamily (σ t)).v ‖Y t‖))
      (fderiv ℝ (fun y : Plane => ((powerFamily (σ 0)).u ‖y‖,
        (powerFamily (σ 0)).v ‖y‖)) (Y 0) Y' +
        σ' • deriv (fun τ => ((powerFamily τ).u ‖Y 0‖,
          (powerFamily τ).v ‖Y 0‖)) (σ 0)) 0

/-- A common physical-power threshold retains every moving-point and
moving-initial-value curve, including the regular center. -/
theorem ExpansionParameterInterval.uniform_moving_spatial_profile
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) :
    ∃ P : ℝ, 1 < P ∧ ∀ p ≥ P, ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u,
      FiniteMovingSpatialProfileProperty p (κ*p) s := by
  let Q : ℝ → (ℝ × ℝ) → ℝ → Prop := fun _ z ρ =>
    FiniteMovingSpatialProfileProperty (1/ρ) (z.1/ρ) z.2
  obtain ⟨δ,C,hδ,_hC,huniform⟩ := compact_uniform_positive_property
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc k₀ k₁ ×ˢ Icc l u)) Q
    (fun _ _ _ h => h) (by
      intro z hz
      obtain ⟨δ,b,hδ,hb,_hbκ,hlocal⟩ := finitePairFamily_moving_parameter_point
        globalSolution (hJ.finite hz.2) (hk₀.trans_le hz.1.1)
      refine ⟨δ,1,hδ,by norm_num,?_⟩
      filter_upwards [Metric.ball_mem_nhds z hb] with y hy
      intro ρ hρ
      have hnorm : ‖(y.1-z.1,y.2-z.2)‖ ≤ b := by
        simpa only [dist_eq_norm,Prod.sub_def] using (Metric.mem_ball.mp hy).le
      have h := hlocal (y.1-z.1,y.2-z.2) hnorm ρ hρ
      rw [show z.1+(y.1-z.1)=y.1 by ring] at h
      simpa only [Q,FiniteMovingSpatialProfileProperty,add_sub_cancel] using h)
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
