import ReducedC1UniformLogRate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set
namespace RadialPower.ReducedC1

/-- The actual three-term approximation rate also has a fixed bound, so
the field-size constant required by the nonlinear energy estimate can be
chosen before the large exponent and the ratio parameter. -/
theorem circleApproximationRate_uniform_budget {k₀ k₁ m η B A:ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (hη : 0 < η)
    (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃P C D:ℝ,0<P ∧ 0<C ∧ 0<D ∧ ∀p κ:ℝ,P≤p → κ∈Icc k₀ k₁ →
      0≤A*circleApproximationRate p κ m η ∧
      A*circleApproximationRate p κ m η≤A*C*Real.log p/p ∧
      B+A*circleApproximationRate p κ m η≤D := by
  obtain ⟨P,C,hP,hC,hh⟩ := circleApproximationRate_uniform_log hk₀ hk hm hη
  refine ⟨P,C,B+A*C+1,hP,hC,by positivity,?_⟩
  intro p κ hp hκ
  have hp0:=hP.trans_le hp
  obtain ⟨_hl,hr0,hr⟩:=hh p κ hp hκ
  have he : A*circleApproximationRate p κ m η≤A*C*Real.log p/p := by
    calc
      _ ≤ A*(C*Real.log p/p) := mul_le_mul_of_nonneg_left hr hA
      _ = _ := by ring
  have hlog : Real.log p≤p := by linarith [Real.log_le_sub_one_of_pos hp0]
  have hratio : Real.log p/p≤1 := (div_le_one hp0).mpr hlog
  have hfixed : A*C*Real.log p/p≤A*C := by
    calc
      _ = A*C*(Real.log p/p) := by ring
      _ ≤ A*C*1 := mul_le_mul_of_nonneg_left hratio (mul_nonneg hA hC.le)
      _ = _ := mul_one _
  exact ⟨mul_nonneg hA hr0,he,by linarith [he.trans hfixed]⟩

end RadialPower.ReducedC1
