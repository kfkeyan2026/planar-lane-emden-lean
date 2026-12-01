import MatchingBranch

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace RadialPower.DiskCompactRatio
open Matching ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform one-center matching at the disk center. The finite-profile
coefficients are actual source integrals; all parameters are constructed. -/
theorem centered_matching_parameters {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) :
    ∃ P C D : ℝ, 0 < P ∧ 0 < C ∧ 0 < D ∧ ∀ p κ : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ →
      ∃ (ell t : ℝ) (hp : 1 < p) (hq : 1 < κ*p),
        |ell-radialLambda κ| ≤ C/p ∧ |t-radialT κ| ≤ C/p ∧
        |ell| ≤ D ∧ |t| ≤ D ∧
        let s := massRatioParameter globalSolution κ+t/p
        let L := p*concentrationRate κ+ell
        let a := globalPowerSolution p (κ*p) s hp hq
        |s| ≤ D ∧ -(κ*p) < s ∧
        κ*p+tailC a-massA a*L=0 ∧ p+tailD a-massB a*L=0 := by
  obtain ⟨m,l,u,_hm,hJ⟩ := matching_parameter_interval_exists hk₀ hk
  obtain ⟨P₀,C,hP₀,hC,hbranch⟩ := actual_matching_branch_on_open hJ hk₀ hk
    (n:=1) (R:=fun _ : E=>0) (G:=fun _ _ : E=>0)
    (U:=Metric.ball 0 1) Metric.isOpen_ball
    ((Metric.isBounded_ball).isCompact_closure)
    (fun _ _ _=>contDiffAt_const) (fun _ _ _ _ _=>contDiffAt_const)
  obtain ⟨M,hM,hbounds⟩ := actual_leading_constants_uniform (k₁:=k₁) hk₀
  let D := |l|+|u|+2*M+4
  have hD : 0 < D := by dsimp [D]; positivity
  let P := P₀+(D+1)/k₀+2
  have hP : 0 < P := by dsimp [P]; positivity
  refine ⟨P,C,D,hP,hC,hD,?_⟩
  intro p κ hp hκ
  have hp₀ : P₀ ≤ p := by have : 0 < (D+1)/k₀ := div_pos (by linarith) hk₀; dsimp [P] at hp; linarith
  obtain ⟨hp1,hq1,z,_hzc,hz⟩ := hbranch p κ hp₀ hκ
  have hz0 := hz 0 (Metric.mem_ball_self (by norm_num))
  let ell := (z 0 0).1
  let t := (z 0 0).2
  have hzero (κ : ℝ) : leadingConfiguration κ (fun _ : E=>0) (fun _ _ : E=>0) 0 =
      fun _ : Fin 1 => (radialLambda κ,radialT κ) := by
    ext i <;> simp [leadingConfiguration,configurationPhi]
  have hnorm := (norm_le_pi_norm (z 0-leadingConfiguration κ (fun _ : E=>0) (fun _ _ : E=>0) 0) (0:Fin 1))
  rw [hzero] at hnorm
  rw [hzero] at hz0
  change ‖(ell-radialLambda κ,t-radialT κ)‖ ≤ _ at hnorm
  have hfst : |ell-radialLambda κ| ≤ ‖(ell-radialLambda κ,t-radialT κ)‖ := by
    simpa only [Real.norm_eq_abs] using norm_fst_le (ell-radialLambda κ,t-radialT κ)
  have hsnd : |t-radialT κ| ≤ ‖(ell-radialLambda κ,t-radialT κ)‖ := by
    simpa only [Real.norm_eq_abs] using norm_snd_le (ell-radialLambda κ,t-radialT κ)
  have hell : |ell-radialLambda κ| ≤ C/p :=
    hfst.trans (hnorm.trans hz0.2.1)
  have ht : |t-radialT κ| ≤ C/p :=
    hsnd.trans (hnorm.trans hz0.2.1)
  have htube := hnorm.trans_lt hz0.2.2.1
  have hell1 : |ell-radialLambda κ| < 1 :=
    hfst.trans_lt htube
  have ht1 : |t-radialT κ| < 1 :=
    hsnd.trans_lt htube
  have hb := hbounds κ hκ
  have hΛ : |radialLambda κ| ≤ M := by linarith [abs_nonneg (radialJu κ),abs_nonneg (radialJv κ),abs_nonneg (radialT κ)]
  have hT : |radialT κ| ≤ M := by linarith [abs_nonneg (radialJu κ),abs_nonneg (radialJv κ),abs_nonneg (radialLambda κ)]
  have heM : |ell| ≤ M+1 := by
    have hh := norm_le_norm_sub_add ell (radialLambda κ)
    simp only [Real.norm_eq_abs] at hh
    linarith
  have htM : |t| ≤ M+1 := by
    have hh := norm_le_norm_sub_add t (radialT κ)
    simp only [Real.norm_eq_abs] at hh
    linarith
  have hsk := hJ.contains κ hκ
  have hskabs : |massRatioParameter globalSolution κ| ≤ |l|+|u| := by
    apply abs_le.mpr
    constructor <;> linarith [neg_abs_le l,le_abs_self u,abs_nonneg l,abs_nonneg u,hsk.1,hsk.2]
  have htdiv : |t/p| ≤ M+1 := by
    rw [abs_div,abs_of_pos (zero_lt_one.trans hp1)]
    exact (div_le_self (abs_nonneg t) hp1.le).trans htM
  have hs : |massRatioParameter globalSolution κ+t/p| ≤ D :=
    (abs_add_le _ _).trans ((add_le_add hskabs htdiv).trans (by dsimp [D]; linarith))
  have hqbig : D+1 < κ*p := by
    have hpbig : (D+1)/k₀ < p := by dsimp [P] at hp; linarith
    have hpbig' := (div_lt_iff₀ hk₀).mp hpbig
    nlinarith [mul_le_mul_of_nonneg_right hκ.1 (zero_lt_one.trans hp1).le]
  refine ⟨ell,t,hp1,hq1,hell,ht,heM.trans ?_,htM.trans ?_,hs,?_,?_,?_⟩
  · dsimp [D]; linarith [abs_nonneg l,abs_nonneg u]
  · dsimp [D]; linarith [abs_nonneg l,abs_nonneg u]
  · linarith [(abs_le.mp hs).1]
  · have heq := congrArg (fun w : Fin 1→ℝ×ℝ=>(w 0).1) hz0.2.2.2.1
    simpa only [matchingSystem,shiftedCoefficient_eq_actual p κ (z 0 0).2 hp1 hq1,
      mul_zero,Finset.sum_const_zero,sub_zero,add_zero,Pi.zero_apply,Prod.fst_zero] using heq
  · have heq := congrArg (fun w : Fin 1→ℝ×ℝ=>(w 0).2) hz0.2.2.2.1
    simpa only [matchingSystem,shiftedCoefficient_eq_actual p κ (z 0 0).2 hp1 hq1,
      mul_zero,Finset.sum_const_zero,sub_zero,add_zero,Pi.zero_apply,Prod.snd_zero] using heq

end RadialPower.DiskCompactRatio
