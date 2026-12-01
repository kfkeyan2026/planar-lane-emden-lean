import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The Fredholm argument underlying 5.14. J is a bounded observation on X.
    In the application it can read the value and the gradient of a potential.
    Ordinary differentiation of an arbitrary element of X is not assumed bounded. -/
theorem compact_inverse_estimate (K : X →L[ℝ] X) (J : X →L[ℝ] Y)
    (hc : IsCompactOperator K) (hinj : ∀ f:X, K f=f → J f=0 → f=0) :
    ∃ C:ℝ, 0<C ∧ ∀ f:X, ‖f‖ ≤ C*(‖f-K f‖+‖J f‖) := by
  have lower : ∃ a:ℝ, 0<a ∧ ∀ f:X, ‖f‖=1 → a≤‖f-K f‖+‖J f‖ := by
    by_contra! hn
    have bad (n:ℕ) := hn (1/((n:ℝ)+1)) (by positivity)
    choose f h1 hsmall using bad
    have hzero : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hr : Tendsto (fun n => f n-K (f n)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun n => norm_nonneg _) _ hzero
      exact fun n => (le_add_of_nonneg_right (norm_nonneg _)).trans (hsmall n).le
    have hj : Tendsto (fun n => J (f n)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun n => norm_nonneg _) _ hzero
      exact fun n => (le_add_of_nonneg_left (norm_nonneg _)).trans (hsmall n).le
    obtain ⟨S,hS,hKS⟩ := hc.image_closedBall_subset_compact 1
    have hmem n : K (f n) ∈ S := hKS ⟨f n,by simp [mem_closedBall,dist_zero_right,h1],rfl⟩
    obtain ⟨x,_,u,hu,hKu⟩ := hS.tendsto_subseq hmem
    have hx : Tendsto (fun n => f (u n)) atTop (𝓝 x) := by
      simpa [Function.comp_def] using (hr.comp hu.tendsto_atTop).add hKu
    have hKx : K x=x := tendsto_nhds_unique (K.continuous.continuousAt.tendsto.comp hx) hKu
    have hJx : J x=0 := tendsto_nhds_unique (J.continuous.continuousAt.tendsto.comp hx)
      (hj.comp hu.tendsto_atTop)
    have hx0 := hinj x hKx hJx
    have hx1 : ‖x‖=(1:ℝ) := tendsto_nhds_unique hx.norm
      (by simpa only [h1] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)))
    simp [hx0] at hx1
  obtain ⟨a,ha,hl⟩ := lower
  refine ⟨a⁻¹,inv_pos.mpr ha,?_⟩
  intro f
  by_cases hf : f=0
  · simp [hf]
  have hn := hl (‖f‖⁻¹ • f) (norm_smul_inv_norm (𝕜:=ℝ) hf)
  rw [map_smul,map_smul,←smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),←mul_add] at hn
  have hn' : a*‖f‖ ≤ ‖f-K f‖+‖J f‖ := by
    rw [inv_mul_eq_div] at hn
    exact (le_div_iff₀ (norm_pos_iff.mpr hf)).mp hn
  rwa [inv_mul_eq_div,le_div_iff₀ ha,mul_comm]

/-- A small perturbation of K in operator norm preserves a common estimate. -/
theorem compact_inverse_perturbation (K : X →L[ℝ] X) (J : X →L[ℝ] Y)
    (hc : IsCompactOperator K) (hinj : ∀ f:X, K f=f → J f=0 → f=0)
    (T : ℕ → X →L[ℝ] X) (hT : Tendsto T atTop (𝓝 K)) :
    ∃ C:ℝ, 0<C ∧ ∀ᶠ n in atTop, ∀ f:X, ‖f‖ ≤ C*(‖f-T n f‖+‖J f‖) := by
  obtain ⟨C,hC,hest⟩ := compact_inverse_estimate K J hc hinj
  refine ⟨2*C,by positivity,?_⟩
  have hsmall := (Metric.tendsto_nhds.mp hT) (1/(2*C)) (by positivity)
  filter_upwards [hsmall] with n hn
  rw [dist_eq_norm] at hn
  intro f
  have hop := (T n-K).le_opNorm f
  change ‖T n f-K f‖ ≤ ‖T n-K‖*‖f‖ at hop
  have htri : ‖f-K f‖ ≤ ‖f-T n f‖+‖T n f-K f‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hmul := mul_le_mul_of_nonneg_right hn.le (norm_nonneg f)
  have hhalf : C*(1/(2*C))=1/2 := by field_simp
  nlinarith only [hest f,mul_le_mul_of_nonneg_left htri hC.le,
    mul_le_mul_of_nonneg_left (hop.trans hmul) hC.le,
    congrArg (fun v:ℝ => v*‖f‖) hhalf]
end PlanarArxiv
