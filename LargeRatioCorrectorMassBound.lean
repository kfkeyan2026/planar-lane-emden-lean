import LargeRatioCorrectorActualGrowth
import LargeRatioCorrectorSlopeBudget
import FiniteExpansionCorrectorStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

/-- Uniform boundedness of the literal second mass correction. The proof
integrates the actual logarithmic slope and uses its true radial flux limit,
so no change of variables or asymptotic source identity is assumed. -/
theorem prescribed_ratio_second_mass_correction_bound :
    ∃C:ℝ,0<C ∧ ∀κ:ℝ,1 ≤ κ →
      |(correctorMomentFamily globalSolution κ (massRatioParameter globalSolution κ)).1.2| ≤ C := by
  obtain ⟨B,H,hB,hH,hsources⟩ := prescribed_ratio_log_corrector_source_bounds
  obtain ⟨A,hA,hgrowth⟩ := prescribed_ratio_corrector_uniform_growth
  obtain ⟨M,hM,hcompact⟩ := prescribed_ratio_corrector_compact_first_jet_bound
    (by norm_num : (0:ℝ)≤1)
  let m := fun t:ℝ => (B*A)*(Real.exp (-2*t)*(1+t)^4)+H*Real.exp (-t)
  let I := ∫t in Ioi (0:ℝ),m t
  have hmi : IntegrableOn m (Ioi 0) := exponential_corrector_majorant_integrable (B*A) H
  have hmn (t:ℝ) : 0 ≤ m t := by dsimp [m];positivity
  refine ⟨M+|I|+1,by positivity,?_⟩
  intro κ hκ
  let sol := globalSolution (massRatioParameter globalSolution κ)
  have hm : FiniteMass sol := (massRatioParameter_spec globalSolution (by linarith : 0<κ)).1
  let L := firstCorrector sol hm κ
  let Z := fun t:ℝ => Real.exp t*L.dY (Real.exp t)
  let G := fun t:ℝ => Real.exp (2*t)*(correctorForcingY sol κ (Real.exp t)-
    Real.exp (sol.u (Real.exp t))*L.X (Real.exp t))
  have hd (t:ℝ) : HasDerivAt Z (G t) t :=
    (regular_equation_logarithmic_derivatives L.equation_Y t).2
  have hgc : Continuous G :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (L.equation_Y.continuous_source.comp_continuous Real.continuous_exp
        (fun t => (Real.exp_pos t).le))
  have hgb (t:ℝ) (ht:0<t) : |G t| ≤ m t := by
    have hh := (hsources κ hκ t ht.le (L.X (Real.exp t)) (L.Y (Real.exp t))).2
    have hxe := (hgrowth κ hκ (Real.exp t) (Real.one_le_exp_iff.mpr ht.le)).1
    simp only [Real.log_exp] at hxe
    change |L.X (Real.exp t)| ≤ A*(1+t)^4 at hxe
    have heq : G t = Real.exp (sol.u (Real.exp t)+2*t)*
        ((sol.u (Real.exp t))^2/(2*κ)-L.X (Real.exp t)) := by
      dsimp [G,correctorForcingY]
      rw [Real.exp_add]
      ring
    rw [heq]
    change |Real.exp (sol.u (Real.exp t)+2*t)*
      ((sol.u (Real.exp t))^2/(2*κ)-L.X (Real.exp t))| ≤ _ at hh
    exact hh.trans (by
      have he := mul_le_mul_of_nonneg_left hxe
        (show 0≤B*Real.exp (-2*t) by positivity)
      dsimp only [m]
      nlinarith)
  have hi0 := hcompact κ hκ 1 (by simp)
  change |L.X 1|+|L.Y 1|+1*(|L.dX 1|+|L.dY 1|) ≤ M at hi0
  have hz0 : |Z 0| ≤ M := by
    dsimp [Z]
    simp only [Real.exp_zero,one_mul]
    linarith [abs_nonneg (L.X 1),abs_nonneg (L.Y 1),abs_nonneg (L.dX 1)]
  have hz (t:ℝ) (ht:0≤t) : |Z t| ≤ M+|I|+1 := by
    have hh := derivative_bound_of_integrable_majorant (fun t _ => hd t)
      hgc.continuousOn hmi (fun t _ => hmn t) hgb ht
    change |Z t| ≤ |Z 0|+I at hh
    linarith [le_abs_self I]
  let f := fun r:ℝ => r*(Real.exp (sol.u r)*(L.X r-(sol.u r)^2/(2*κ)))
  have hfi : IntegrableOn f (Ioi 0) := (firstCorrector_mass_integrable sol hm κ).2.2.1
  have hlim : Tendsto (fun R:ℝ => ∫r in 0..R,f r) atTop (𝓝 (∫r in Ioi 0,f r)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hfi tendsto_id
  have hflux (t:ℝ) : Z t= -(∫r in 0..Real.exp t,f r) := by
    have hh := L.equation_Y.flux (Real.exp_pos t).le
    change Z t=∫r in 0..Real.exp t,r*(correctorForcingY sol κ r-Real.exp (sol.u r)*L.X r) at hh
    rw [hh,←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp [f,correctorForcingY]
    ring
  have hzl : Tendsto Z atTop (𝓝 (-(∫r in Ioi 0,f r))) :=
    ((hlim.comp Real.tendsto_exp_atTop).neg).congr' (Filter.Eventually.of_forall (fun t => (hflux t).symm))
  have hb : |-(∫r in Ioi 0,f r)| ≤ M+|I|+1 :=
    le_of_tendsto hzl.abs ((eventually_ge_atTop (0:ℝ)).mono fun t ht => hz t ht)
  have hmem : massRatioParameter globalSolution κ ∈ finiteMassParameters globalSolution := hm
  simpa only [abs_neg,correctorMomentFamily,dif_pos hmem,Solution.correctorMomentTuple] using hb

end RadialShooting.LargeRatioCorrector
