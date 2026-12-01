import LargeRatioCorrectorRightCoefficients
import LargeRatioCorrectorSourceBounds
import LargeRatioCorrectorVariationCompact
import LargeRatioCorrectorTailBudget
import LargeRatioCorrectorVolterra
import LargeRatioCorrectorForcing
import LargeRatioCorrectorGrowth

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

/-- Uniform polynomial growth of the true shooting variation, from its
cooperative equations and the actual prescribed-profile coefficient bounds. -/
theorem prescribed_small_ratio_variation_uniform_growth :
    ∃C:ℝ,0<C ∧ ∀κ:ℝ,0 < κ → κ ≤ 1 →
      let L := actualLinearizedSolution globalSolution (massRatioParameter globalSolution κ)
      ∀r:ℝ,1 ≤ r → |L.Q r| ≤ C*(1+Real.log r)^4 ∧
        |L.P r| ≤ C*(1+Real.log r) := by
  obtain ⟨Cv,hCv,hvco⟩ := prescribed_small_ratio_log_coefficients
  let B := Cv+Real.exp (2*Real.log 8)+1
  let H := (1:ℝ)
  have hB : 0<B := by dsimp [B]; positivity
  have hH : 0<H := zero_lt_one
  obtain ⟨T,hT,hTi,hsmall⟩ := exponential_tail_absorption_budget B
  have hT0 : 0 ≤ T := by linarith
  have hS := (finite_mass_parameters_interval globalSolution).1
  obtain ⟨M,hM,hc⟩ := actual_variation_compact_first_jet_bound hS.le (Real.exp_pos T).le
  have hcompact (κ:ℝ) (hκ:0<κ) (r:ℝ) (hr:r∈Icc 0 (Real.exp T)) :
      let L := actualLinearizedSolution globalSolution (massRatioParameter globalSolution κ)
      |L.Q r|+|L.P r|+r*(|L.dQ r|+|L.dP r|) ≤ M := by
    have hs := (massRatioParameter_spec globalSolution hκ).1
    rw [(finite_mass_parameters_interval globalSolution).2] at hs
    have hh := hc _ (abs_lt.mpr hs).le _ (actualLinearizedSolution globalSolution _) r hr
    simpa only [add_comm] using hh
  let J := ∫s in Ici T,Real.exp (-2*s)*(1+s)^4
  let CX := 2*(M+H)*(1+B)
  let CY := (M+H)+2*(M+H)*B*(1+B)*J
  let C := M+CX+|CY|+1
  have hCX : 0 < CX := by dsimp [CX];positivity
  have hC : 0 < C := by dsimp [C];positivity
  have hMC : M ≤ C := by dsimp [C];linarith [abs_nonneg CY]
  have hXC : CX ≤ C := by dsimp [C];linarith [abs_nonneg CY]
  have hYC : CY ≤ C := by dsimp [C];linarith [le_abs_self CY]
  refine ⟨C,hC,?_⟩
  intro κ hκ hκ1 L r hr
  let sol := globalSolution (massRatioParameter globalSolution κ)
  let X := fun t:ℝ => L.Q (Real.exp t)
  let Y := fun t:ℝ => L.P (Real.exp t)
  let F := fun t:ℝ => Real.exp (2*t)*(Real.exp (sol.u (Real.exp t))*L.P (Real.exp t))
  let G := fun t:ℝ => Real.exp (2*t)*(Real.exp (sol.v (Real.exp t))*L.Q (Real.exp t))
  have hXc : Continuous X := L.equation_Q.continuous.comp_continuous Real.continuous_exp
    (fun t => (Real.exp_pos t).le)
  have hYc : Continuous Y := L.equation_P.continuous.comp_continuous Real.continuous_exp
    (fun t => (Real.exp_pos t).le)
  have hFc : Continuous F :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (L.equation_Q.continuous_source.comp_continuous Real.continuous_exp
        (fun t => (Real.exp_pos t).le))
  have hGc : Continuous G :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (L.equation_P.continuous_source.comp_continuous Real.continuous_exp
        (fun t => (Real.exp_pos t).le))
  have hinit := hcompact κ hκ (Real.exp T) ⟨(Real.exp_pos T).le,le_rfl⟩
  change |L.Q (Real.exp T)|+|L.P (Real.exp T)|+
    Real.exp T*(|L.dQ (Real.exp T)|+|L.dP (Real.exp T)|) ≤ M at hinit
  have hiX : |X T|+|Real.exp T*L.dQ (Real.exp T)| ≤ M := by
    dsimp only [X]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    nlinarith [abs_nonneg (L.P (Real.exp T)),abs_nonneg (L.dP (Real.exp T)),Real.exp_pos T]
  have hiY : |Y T|+|Real.exp T*L.dP (Real.exp T)| ≤ M := by
    dsimp only [Y]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    nlinarith [abs_nonneg (L.Q (Real.exp T)),abs_nonneg (L.dQ (Real.exp T)),Real.exp_pos T]
  have hFbound (t:ℝ) (ht:T ≤ t) : |F t| ≤ B*|Y t|+H*(1+t)^2 := by
    have hh := (hvco κ hκ hκ1 t (hT0.trans ht)).1
    have hb : Cv ≤ B := by dsimp [B]; linarith [Real.exp_pos (2*Real.log 8)]
    have he : F t=Real.exp (sol.u (Real.exp t)+2*t)*Y t := by
      dsimp [F,Y]
      rw [Real.exp_add]
      ring
    rw [he,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (hh.trans hb) (abs_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  have hGbound (t:ℝ) (ht:T ≤ t) : |G t| ≤ B*Real.exp (-2*t)*|X t|+H*Real.exp (-t) := by
    have hh := (hvco κ hκ hκ1 t (hT0.trans ht)).2
    have hb : Real.exp (2*Real.log 8) ≤ B := by dsimp [B]; linarith
    have he : G t=Real.exp (sol.v (Real.exp t)+2*t)*X t := by
      dsimp [G,X]
      rw [Real.exp_add]
      ring
    rw [he,abs_mul,abs_of_pos (Real.exp_pos _)]
    have hco := hh.trans (mul_le_mul_of_nonneg_right hb (Real.exp_pos (-2*t)).le)
    exact (mul_le_mul_of_nonneg_right hco (abs_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  have hv := volterra_source_bounds hT0 hM.le hB.le hH.le
    hXc.continuousOn hYc.continuousOn hFc.continuousOn hGc.continuousOn hiX hiY
    (fun t _ => regular_equation_logarithmic_volterra L.equation_Q T t)
    (fun t _ => regular_equation_logarithmic_volterra L.equation_P T t)
    hFbound hGbound
  have hg := coupled_volterra_polynomial_growth hT0 (show 0 ≤ M+H by linarith) hB.le
    hXc.continuousOn hYc.continuousOn
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    (fun s _ => (Real.exp_pos (-2*s)).le) hTi hsmall
    (fun t ht => (hv t ht).1) (fun t ht => (hv t ht).2)
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let t := Real.log r
  have ht0 : 0 ≤ t := Real.log_nonneg hr
  have het : Real.exp t=r := Real.exp_log hr0
  have hp1 : 1 ≤ 1+t := by linarith
  have hp4 : 1 ≤ (1+t)^4 := one_le_pow₀ hp1
  by_cases ht : T ≤ t
  · have hh := hg t ht
    change |X t| ≤ CX*(1+t)^4 ∧ |Y t| ≤ CY*(1+t) at hh
    dsimp only [X,Y] at hh
    rw [het] at hh
    exact ⟨hh.1.trans (mul_le_mul_of_nonneg_right hXC (by positivity)),
      hh.2.trans (mul_le_mul_of_nonneg_right hYC (by positivity))⟩
  · have hrT : r ≤ Real.exp T := by rw [←het];exact Real.exp_le_exp.mpr (le_of_not_ge ht)
    have hh := hcompact κ hκ r ⟨hr0.le,hrT⟩
    change |L.Q r|+|L.P r|+r*(|L.dQ r|+|L.dP r|) ≤ M at hh
    have hnon : 0 ≤ r*(|L.dQ r|+|L.dP r|) := by positivity
    have hx : |L.Q r| ≤ C := by linarith [abs_nonneg (L.P r)]
    have hy : |L.P r| ≤ C := by linarith [abs_nonneg (L.Q r)]
    exact ⟨hx.trans (by nlinarith [mul_le_mul_of_nonneg_left hp4 hC.le]),
      hy.trans (by nlinarith [mul_le_mul_of_nonneg_left hp1 hC.le])⟩

end RadialShooting.LargeRatioCorrector
