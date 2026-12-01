import LargeRatioCorrectorSourceBounds
import LargeRatioCorrectorCompactSlopes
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

/-- The actual first corrector has common logarithmic polynomial growth
for all mass ratios at least one. Every coefficient, initial first jet and
Volterra identity is supplied by the actual shooting and corrector equations. -/
theorem prescribed_ratio_corrector_uniform_growth :
    ∃C:ℝ,0<C ∧ ∀κ:ℝ,∀hκ:1 ≤ κ,
      let sol := globalSolution (massRatioParameter globalSolution κ)
      let hm : FiniteMass sol := (massRatioParameter_spec globalSolution
        (lt_of_lt_of_le zero_lt_one hκ)).1
      let L := firstCorrector sol hm κ
      ∀r:ℝ,1 ≤ r → |L.X r| ≤ C*(1+Real.log r)^4 ∧
        |L.Y r| ≤ C*(1+Real.log r) := by
  obtain ⟨B,H,hB,hH,hsources⟩ := prescribed_ratio_log_corrector_source_bounds
  obtain ⟨T,hT,hTi,hsmall⟩ := exponential_tail_absorption_budget B
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨M,hM,hcompact⟩ := prescribed_ratio_corrector_compact_first_jet_bound
    (Real.exp_pos T).le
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
  intro κ hκ sol hm L r hr
  let X := fun t:ℝ => L.X (Real.exp t)
  let Y := fun t:ℝ => L.Y (Real.exp t)
  let F := fun t:ℝ => Real.exp (2*t)*(correctorForcingX sol (Real.exp t)-
    Real.exp (sol.v (Real.exp t))*L.Y (Real.exp t))
  let G := fun t:ℝ => Real.exp (2*t)*(correctorForcingY sol κ (Real.exp t)-
    Real.exp (sol.u (Real.exp t))*L.X (Real.exp t))
  have hXc : Continuous X := L.equation_X.continuous.comp_continuous Real.continuous_exp
    (fun t => (Real.exp_pos t).le)
  have hYc : Continuous Y := L.equation_Y.continuous.comp_continuous Real.continuous_exp
    (fun t => (Real.exp_pos t).le)
  have hFc : Continuous F :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (L.equation_X.continuous_source.comp_continuous Real.continuous_exp
        (fun t => (Real.exp_pos t).le))
  have hGc : Continuous G :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (L.equation_Y.continuous_source.comp_continuous Real.continuous_exp
        (fun t => (Real.exp_pos t).le))
  have hinit := hcompact κ hκ (Real.exp T) ⟨(Real.exp_pos T).le,le_rfl⟩
  change |L.X (Real.exp T)|+|L.Y (Real.exp T)|+
    Real.exp T*(|L.dX (Real.exp T)|+|L.dY (Real.exp T)|) ≤ M at hinit
  have hiX : |X T|+|Real.exp T*L.dX (Real.exp T)| ≤ M := by
    dsimp only [X]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    nlinarith [abs_nonneg (L.Y (Real.exp T)),abs_nonneg (L.dY (Real.exp T)),Real.exp_pos T]
  have hiY : |Y T|+|Real.exp T*L.dY (Real.exp T)| ≤ M := by
    dsimp only [Y]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    nlinarith [abs_nonneg (L.X (Real.exp T)),abs_nonneg (L.dX (Real.exp T)),Real.exp_pos T]
  have hFbound (t:ℝ) (ht:T ≤ t) : |F t| ≤ B*|Y t|+H*(1+t)^2 := by
    have hh := (hsources κ hκ t (hT0.trans ht) (X t) (Y t)).1
    convert hh using 1
    dsimp [F,correctorForcingX,Y]
    rw [Real.exp_add]
    congr 1
    ring
  have hGbound (t:ℝ) (ht:T ≤ t) : |G t| ≤ B*Real.exp (-2*t)*|X t|+H*Real.exp (-t) := by
    have hh := (hsources κ hκ t (hT0.trans ht) (X t) (Y t)).2
    convert hh using 1
    dsimp [G,correctorForcingY,X]
    rw [Real.exp_add]
    congr 1
    ring
  have hv := volterra_source_bounds hT0 hM.le hB.le hH.le
    hXc.continuousOn hYc.continuousOn hFc.continuousOn hGc.continuousOn hiX hiY
    (fun t _ => regular_equation_logarithmic_volterra L.equation_X T t)
    (fun t _ => regular_equation_logarithmic_volterra L.equation_Y T t)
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
    change |L.X r|+|L.Y r|+r*(|L.dX r|+|L.dY r|) ≤ M at hh
    have hnon : 0 ≤ r*(|L.dX r|+|L.dY r|) := by positivity
    have hx : |L.X r| ≤ C := by linarith [abs_nonneg (L.Y r)]
    have hy : |L.Y r| ≤ C := by linarith [abs_nonneg (L.X r)]
    exact ⟨hx.trans (by nlinarith [mul_le_mul_of_nonneg_left hp4 hC.le]),
      hy.trans (by nlinarith [mul_le_mul_of_nonneg_left hp1 hC.le])⟩

end RadialShooting.LargeRatioCorrector
