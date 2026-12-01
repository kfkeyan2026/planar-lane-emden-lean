import LargeRatioCorrectorProfileCoefficients

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

/-- All coefficients and inhomogeneous terms in the actual logarithmic
corrector system have common bounds before the unbounded mass ratio. -/
theorem prescribed_ratio_log_corrector_source_bounds :
    ∃B H:ℝ,0<B ∧ 0<H ∧ ∀κ:ℝ,1 ≤ κ → ∀t:ℝ,0 ≤ t → ∀X Y:ℝ,
      let sol := globalSolution (massRatioParameter globalSolution κ)
      |Real.exp (sol.v (Real.exp t)+2*t)*((sol.v (Real.exp t))^2/2-Y)| ≤
        B*|Y|+H*(1+t)^2 ∧
      |Real.exp (sol.u (Real.exp t)+2*t)*((sol.u (Real.exp t))^2/(2*κ)-X)| ≤
        B*Real.exp (-2*t)*|X|+H*Real.exp (-t) := by
  obtain ⟨C,hC,hv⟩ := prescribed_ratio_log_v_coefficient
  let D := 2*Real.log 2+4
  let CU := Real.exp (2*Real.log 8)
  let HU := 16*Real.exp ((3/2)*Real.log 8)
  let B := C+CU+1
  let H := C*D^2+HU+1
  have hD : 0 < D := by dsimp [D];linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  have hCU : 0 < CU := Real.exp_pos _
  have hHU : 0 < HU := by dsimp [HU];positivity
  have hB : 0 < B := by dsimp [B];positivity
  have hH : 0 < H := by dsimp [H];positivity
  refine ⟨B,H,hB,hH,?_⟩
  intro κ hκ t ht X Y
  let sol := globalSolution (massRatioParameter globalSolution κ)
  let U := sol.u (Real.exp t)
  let V := sol.v (Real.exp t)
  have hvb : Real.exp (V+2*t) ≤ C := hv κ hκ t ht
  have huv := prescribed_ratio_log_u_coefficients hκ ht
  have hvabs : |V| ≤ D*(1+t) := by
    have hh := (prescribed_ratio_log_profile_bounds hκ ht).2
    change |V| ≤ 2*Real.log 2+4*t at hh
    dsimp [D]
    nlinarith [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) ht]
  have hv2 : V^2 ≤ D^2*(1+t)^2 := by
    have hh := sq_le_sq₀ (abs_nonneg V) (show 0≤D*(1+t) by positivity) |>.mpr hvabs
    simpa only [sq_abs,mul_pow] using hh
  have hCt : C ≤ B := by dsimp [B];linarith
  have hCUt : CU ≤ B := by dsimp [B];linarith
  have hHVt : C*D^2 ≤ H := by dsimp [H];linarith
  have hHUt : HU ≤ H := by dsimp [H];nlinarith [sq_nonneg D]
  constructor
  · change |Real.exp (V+2*t)*(V^2/2-Y)| ≤ B*|Y|+H*(1+t)^2
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (V+2*t)*(|V^2/2|+|Y|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_pos _).le
      _ = Real.exp (V+2*t)*(V^2/2+|Y|) := by rw [abs_of_nonneg (by positivity)]
      _ ≤ C*(V^2/2+|Y|) := mul_le_mul_of_nonneg_right hvb (by positivity)
      _ ≤ C*|Y|+(C*D^2)*(1+t)^2 := by
        nlinarith [mul_le_mul_of_nonneg_left hv2 hC.le,mul_nonneg hC.le (sq_nonneg V)]
      _ ≤ B*|Y|+H*(1+t)^2 := add_le_add
        (mul_le_mul_of_nonneg_right hCt (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hHVt (sq_nonneg _))
  · change |Real.exp (U+2*t)*(U^2/(2*κ)-X)| ≤ B*Real.exp (-2*t)*|X|+H*Real.exp (-t)
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    have hk : 0 < κ := by linarith
    have heU : Real.exp (U+2*t) ≤ CU*Real.exp (-2*t) := huv.1
    have hfU : Real.exp (U+2*t)*U^2/(2*κ) ≤ HU*Real.exp (-t) := huv.2
    calc
      _ ≤ Real.exp (U+2*t)*(|U^2/(2*κ)|+|X|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_pos _).le
      _ = Real.exp (U+2*t)*|X|+Real.exp (U+2*t)*U^2/(2*κ) := by
        rw [abs_of_nonneg (by positivity)];ring
      _ ≤ (CU*Real.exp (-2*t))*|X|+HU*Real.exp (-t) :=
        add_le_add (mul_le_mul_of_nonneg_right heU (abs_nonneg _)) hfU
      _ ≤ B*Real.exp (-2*t)*|X|+H*Real.exp (-t) := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCUt (Real.exp_pos _).le)
          (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hHUt (Real.exp_pos _).le)

end RadialShooting.LargeRatioCorrector
