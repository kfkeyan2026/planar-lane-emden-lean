import LinearActualForcedRegularity
import LinearSourceStarIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace RadialPower.LinearInverse
open ProjectedLinear ProjectionCell Residual Geometric
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Vanishing original star norms and multiplier coefficients force genuine
L1 smallness of both literal additive right-hand sides, uniformly in scales. -/
theorem actual_additive_sources_L1_zero {N:ℕ} {Ω:Set E}
    (hΩ:MeasurableSet Ω) (hb:Bornology.IsBounded Ω) {σ B:ℝ}
    (hσ:0<σ) (hσ2:σ≤2) {χ:ℝ→ℝ} (hχ:ContDiff ℝ 1 χ)
    (hnear:∀ᶠr in 𝓝 (0:ℝ),χ r=1) (hχb:∀r,|χ r|≤B)
    (p κ:ℕ→ℝ) (ξ:ℕ→Fin N→E) (z:ℕ→Fin N→ℝ×ℝ)
    (c:ℕ→Fin N×Fin 2→ℝ) (f g:ℕ→E→ℝ)
    (hf:∀n,ContinuousOn (f n) (closure Ω)) (hg:∀n,ContinuousOn (g n) (closure Ω))
    (hstar:Tendsto (fun n=>
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (f n)+
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (g n))
      atTop (𝓝 0))
    (hc:Tendsto (fun n=>∑j,|c n j|) atTop (𝓝 0)) :
    let F:=fun n x=>f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x
    let G:=fun n x=>g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x
    (∀n,IntegrableOn (F n) Ω ∧ IntegrableOn (G n) Ω) ∧
      Tendsto (fun n=>∫x in Ω,|F n x|+|G n x|) atTop (𝓝 0) := by
  dsimp only
  let δ:=fun n j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))
  let w:=fun n=>residualWeight σ (δ n) (ξ n)
  let F:=fun n x=>f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x
  let G:=fun n x=>g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x
  let S:=fun n=>starGauge Ω (w n) (f n)+starGauge Ω (w n) (g n)+512*B*(∑j,|c n j|)
  have hB:0≤B := (abs_nonneg (χ 0)).trans (hχb 0)
  have hSn:∀n,0≤S n := by
    intro n
    have hfS : 0 ≤ starGauge Ω (w n) (f n) :=
      (continuous_datum_starGauge hb (hf n) (fun x _=>(residualWeight_bounds σ (δ n) (ξ n) (fun _=>Real.exp_pos _) x).1)).2.1
    have hgS : 0 ≤ starGauge Ω (w n) (g n) :=
      (continuous_datum_starGauge hb (hg n) (fun x _=>(residualWeight_bounds σ (δ n) (ξ n) (fun _=>Real.exp_pos _) x).1)).2.1
    dsimp only [S]
    positivity
  have hSl:Tendsto S atTop (𝓝 0) := by
    simpa only [S,w,δ,mul_zero,add_zero] using hstar.add (hc.const_mul (512*B))
  have hFC:∀n,ContinuousOn (F n) Ω := fun n=>(hf n).mono subset_closure |>.add
    (matchedMultiplierSource_contDiff hχ hnear (p n) (κ n) (ξ n) (z n) (c n)).continuous.continuousOn
  have hGC:∀n,ContinuousOn (G n) Ω := fun n=>(hg n).mono subset_closure |>.add
    (matchedMultiplierSource_contDiff hχ hnear (p n) (κ n) (ξ n) (z n) (c n)).continuous.continuousOn
  have hpt:∀n x,x∈Ω→|F n x|+|G n x|≤S n*w n x := by
    intro n x hx
    exact actual_linear_sources_weighted_bound hb (hf n) (hg n) hχb hσ2 (δ n)
      (fun _=>Real.exp_pos _) (ξ n) (c n) x hx
  obtain ⟨D,hD,hint⟩:=residualWeight_source_integral_uniform (n:=N) hb hσ
  have hFI:∀n,IntegrableOn (F n) Ω ∧ (∫x in Ω,|F n x|)≤D*S n := by
    intro n
    apply hint (δ n) (ξ n) (fun _=>Real.exp_pos _) (F n) (S n) (hSn n)
      ((hFC n).aestronglyMeasurable hΩ)
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hpt n x hx)
  have hGI:∀n,IntegrableOn (G n) Ω ∧ (∫x in Ω,|G n x|)≤D*S n := by
    intro n
    apply hint (δ n) (ξ n) (fun _=>Real.exp_pos _) (G n) (S n) (hSn n)
      ((hGC n).aestronglyMeasurable hΩ)
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hpt n x hx)
  refine ⟨fun n=>⟨(hFI n).1,(hGI n).1⟩,?_⟩
  apply squeeze_zero (fun n=>integral_nonneg (fun _=>add_nonneg (abs_nonneg _) (abs_nonneg _)))
    (g:=fun n=>(2*D)*S n)
  · intro n
    rw [integral_add (hFI n).1.abs (hGI n).1.abs]
    linarith [(hFI n).2,(hGI n).2]
  · simpa only [mul_zero] using hSl.const_mul (2*D)

/-- Actual total variation convergence controls signed integrals on every
measurable original subdomain, with no positivity assumed for the source. -/
theorem signed_core_integral_zero_of_L1_pair {Ω S:Set E}
    (_hS:MeasurableSet S) (hSO:S⊆Ω) {F G:ℕ→E→ℝ}
    (hi:∀n,IntegrableOn (F n) Ω ∧ IntegrableOn (G n) Ω)
    (hl:Tendsto (fun n=>∫x in Ω,|F n x|+|G n x|) atTop (𝓝 0)) :
    Tendsto (fun n=>∫x in S,F n x) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫x in S,G n x) atTop (𝓝 0) := by
  have hb:∀n,(∫x in S,|F n x|+|G n x|)≤∫x in Ω,|F n x|+|G n x| := by
    intro n
    apply setIntegral_mono_set ((hi n).1.abs.add (hi n).2.abs)
      (ae_of_all _ (fun _=>add_nonneg (abs_nonneg _) (abs_nonneg _)))
    exact ae_of_all _ hSO
  have hnormF:∀n,‖∫x in S,F n x‖≤∫x in Ω,|F n x|+|G n x| := by
    intro n
    apply (norm_integral_le_integral_norm _).trans
    rw [show (fun x=>‖F n x‖)=(fun x=>|F n x|) by funext x; exact Real.norm_eq_abs _]
    apply (integral_mono ((hi n).1.mono_set hSO).abs
      (IntegrableOn.mono_set ((hi n).1.abs.add (hi n).2.abs) hSO)
      (fun _=>le_add_of_nonneg_right (abs_nonneg _))).trans (hb n)
  have hnormG:∀n,‖∫x in S,G n x‖≤∫x in Ω,|F n x|+|G n x| := by
    intro n
    apply (norm_integral_le_integral_norm _).trans
    rw [show (fun x=>‖G n x‖)=(fun x=>|G n x|) by funext x; exact Real.norm_eq_abs _]
    apply (integral_mono ((hi n).2.mono_set hSO).abs
      (IntegrableOn.mono_set ((hi n).1.abs.add (hi n).2.abs) hSO)
      (fun _=>le_add_of_nonneg_left (abs_nonneg _))).trans (hb n)
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _=>norm_nonneg _) hnormF hl),
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _=>norm_nonneg _) hnormG hl)⟩

end RadialPower.LinearInverse
