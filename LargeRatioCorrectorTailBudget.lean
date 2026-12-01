import LaplaceMoments

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

theorem exponential_fourth_moment_integrable :
    IntegrableOn (fun t:ℝ => Real.exp (-2*t)*(1+t)^4) (Ioi 0) := by
  have hi (n:ℕ) : IntegrableOn (fun t:ℝ => t^n*Real.exp (-2*t)) (Ioi 0) := by
    have hn : (-1:ℝ)<(n:ℝ) := by have hh : 0≤(n:ℝ) := Nat.cast_nonneg n;linarith
    simpa only [Real.rpow_natCast,Real.rpow_one,neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(n:ℝ)) (p:=1) (b:=2)
        hn (by norm_num) (by norm_num))
  have hh := ((((hi 4).add ((hi 3).const_mul 4)).add ((hi 2).const_mul 6)).add
    ((hi 1).const_mul 4)).add (hi 0)
  apply hh.congr_fun _ measurableSet_Ioi
  intro t _
  simp only [Pi.add_apply]
  ring

/-- The genuine exponential tail supplies the small coefficient used by
the finite-interval absorption argument, with threshold before the family. -/
theorem exponential_tail_absorption_budget (B:ℝ) :
    ∃T:ℝ,1≤T ∧
      IntegrableOn (fun t:ℝ => Real.exp (-2*t)*(1+t)^4) (Ici T) ∧
      B^2*(∫t in Ici T,Real.exp (-2*t)*(1+t)^4) ≤ 1/2 := by
  have ht : Tendsto (fun T:ℝ => ∫t in Ioi T,Real.exp (-2*t)*(1+t)^4)
      atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  have hb : Tendsto (fun T:ℝ => B^2*(∫t in Ioi T,Real.exp (-2*t)*(1+t)^4))
      atTop (𝓝 (B^2*0)) := tendsto_const_nhds.mul ht
  have hs : ∀ᶠT:ℝ in atTop,
      B^2*(∫t in Ioi T,Real.exp (-2*t)*(1+t)^4)<1/2 := by
    have hh : Tendsto (fun T:ℝ => B^2*(∫t in Ioi T,Real.exp (-2*t)*(1+t)^4))
        atTop (𝓝 0) := by simpa only [mul_zero] using hb
    exact hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  obtain ⟨T,hT,hsT⟩ := ((eventually_ge_atTop (1:ℝ)).and hs).exists
  refine ⟨T,hT,?_,?_⟩
  · exact exponential_fourth_moment_integrable.mono_set (fun t ht =>
      lt_of_lt_of_le (by linarith : (0:ℝ)<T) ht)
  · simpa only [integral_Ici_eq_integral_Ioi] using hsT.le

end RadialShooting.LargeRatioCorrector
