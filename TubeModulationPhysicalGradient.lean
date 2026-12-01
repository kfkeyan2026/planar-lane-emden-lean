import TubeModulationProfileGradient
import ProjectionAmplitudeUniform
import ProjectionParameterShift
import LinearMatchedTestingIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff BigOperators
namespace RadialPower.TubeModulation
open NonlinearFixedPoint ProjectionTail LinearInverse ProjectionCell Matching Geometric
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform whole-plane gradient control of each literal physical cell in
its own concentration scale. -/
theorem actual_cell_scaled_gradient {k₀ k₁ m l u H : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (hH : 0 ≤ H) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → ∀ hp : 1 < p, ∀ hq : 1 < κ*p,
      ∀ {N : ℕ} (ξ : Fin N → E) (z : Fin N → ℝ × ℝ),
      (∀ j, |(z j).1| ≤ H ∧ |(z j).2| ≤ H) → ∀ j x,
      p*Real.exp (-(p*concentrationRate κ+(z j).1)) *
        (‖fderiv ℝ (matchedCellU p κ hp hq ξ z j) x‖+
          ‖fderiv ℝ (matchedCellV p κ hp hq ξ z j) x‖) ≤ C := by
  obtain ⟨P₀,M,hP₀,hM,hprofile⟩ := actual_profile_global_gradient hJ hk₀ hm
  obtain ⟨P₁,D,C,hP₁,_hD,hC,hamp⟩ :=
    actual_amplitudes_uniform_prefactors hk₀ hk (M:=1/2) (by norm_num) hH
  obtain ⟨P₂,hP₂,hshift⟩ := hJ.uniform_shift hk₀ hk hH
  refine ⟨P₀+P₁+P₂,C*M,by positivity,by positivity,?_⟩
  intro p κ hp hκ hp1 hq1 N ξ z hz j x
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < κ*p := zero_lt_one.trans hq1
  have hc := hamp p κ (concentrationRate κ) (z j).1 (by linarith) hκ
    (concentrationRate_compact_bounds hk₀ hκ).2.2 (hz j).1
  have hs := hshift p κ (z j).2 (by linarith) hκ (hz j).2
  let a := matchedProfile p κ (z j).2 hp1 hq1
  let δ := Real.exp (-(p*concentrationRate κ+(z j).1))
  have hδ : 0 < δ := Real.exp_pos _
  have hgrad := hprofile p κ _ (by linarith) hκ hs a (δ⁻¹ • (x-ξ j))
  have hcU : p*amplitudeU p (κ*p) (p*concentrationRate κ+(z j).1)/(κ*p) ≤ C := by
    have hh := (le_div_iff₀ hp0).mp hc.2.2.2.2.2.2.1
    simpa only [mul_div_assoc,mul_comm] using hh
  have hcV : p*amplitudeV p (κ*p) (p*concentrationRate κ+(z j).1)/p ≤ C := by
    have hh := (le_div_iff₀ hp0).mp hc.2.2.2.2.2.2.2
    simpa only [mul_div_assoc,mul_comm] using hh
  rw [← (matched_physical_cells_identity p κ hp1 hq1 ξ z j).1,
    ← (matched_physical_cells_identity p κ hp1 hq1 ξ z j).2,mul_add,
    physical_translation_norm_identity a.equation_u a.initial_du hp0.le hδ,
    physical_translation_norm_identity a.equation_v a.initial_dv hp0.le hδ]
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hp0.le hc.2.2.1.le) hq0.le),
    abs_of_nonneg (div_nonneg (mul_nonneg hp0.le hc.2.2.2.1.le) hp0.le)]
  calc
    _ ≤ C*‖fderiv ℝ (fun y : E => a.u ‖y‖) (δ⁻¹ • (x-ξ j))‖+
        C*‖fderiv ℝ (fun y : E => a.v ‖y‖) (δ⁻¹ • (x-ξ j))‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hcU (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hcV (norm_nonneg _))
    _ ≤ C*M := by rw [←mul_add]; exact mul_le_mul_of_nonneg_left hgrad hC.le

end RadialPower.TubeModulation
