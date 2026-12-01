import LinearTestingSourceBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology
namespace RadialPower.ProjectedLinear
open Residual
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- For a weight bounded below by one, the actual finite star supremum is
Lipschitz under uniform changes of continuous data. -/
theorem starGauge_uniform_lipschitz {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {w f g:E→ℝ} (hw:∀x∈Ω,1≤w x)
    (hf:ContinuousOn f (closure Ω)) (hg:ContinuousOn g (closure Ω))
    {ε:ℝ} (hε:0≤ε) (hfg:∀x∈Ω,|f x-g x|≤ε) :
    |starGauge Ω w f-starGauge Ω w g|≤ε := by
  have upper {a b:E→ℝ} (hbc:ContinuousOn b (closure Ω))
      (hab:∀x∈Ω,|a x-b x|≤ε) : starGauge Ω w a ≤ starGauge Ω w b+ε := by
    have hs:=continuous_datum_starGauge hb hbc hw
    apply (starGauge_bound (add_nonneg hs.2.1 hε) ?_).2
    intro x hx
    apply (div_le_iff₀ (zero_lt_one.trans_le (hw x hx))).mpr
    have ht:|a x|≤|a x-b x|+|b x| := by
      simpa only [sub_add_cancel] using abs_add_le (a x-b x) (b x)
    have hn:=mul_nonneg hε (sub_nonneg.mpr (hw x hx))
    nlinarith only [ht,hab x hx,hs.2.2 x hx,hn]
  have h₁:=upper hg hfg
  have h₂:=upper hf (fun x hx=>by simpa only [abs_sub_comm] using hfg x hx)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem starGauge_tendsto_of_uniform {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {w f:E→ℝ} {fₙ:ℕ→E→ℝ} (hw:∀x∈Ω,1≤w x)
    (hf:ContinuousOn f (closure Ω)) (hfn:∀n,ContinuousOn (fₙ n) (closure Ω))
    (hlim:TendstoUniformlyOn fₙ f atTop (closure Ω)) :
    Tendsto (fun n=>starGauge Ω w (fₙ n)) atTop (𝓝 (starGauge Ω w f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim (ε/2) (half_pos hε)] with n hn
  rw [Real.dist_eq]
  apply (starGauge_uniform_lipschitz hb hw (hfn n) hf (half_pos hε).le ?_).trans_lt
    (half_lt_self hε)
  intro x hx
  simpa only [Real.dist_eq,abs_sub_comm] using (hn x (subset_closure hx)).le

end RadialPower.ProjectedLinear
