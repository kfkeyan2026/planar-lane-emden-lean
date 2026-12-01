import RobinMinimumKernelProbability
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.RobinMinimum
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem bounded_source_kernel_integrable (μ : Measure E) [IsFiniteMeasure μ]
    (K : E × E → ℝ) (hK : Measurable K) {C F B : ℝ}
    (hC : 0≤C) (hF : 0≤F) (_hB : 0≤B) (hKb : ∀z,‖K z‖≤C)
    (f g : E→ℝ) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfb : ∀ᵐx∂μ,‖f x‖≤F) (hgb : ∀ᵐx∂μ,‖g x‖≤B) :
    Integrable (fun z:E×E=>K z*f z.2*g z.1) (μ.prod μ) := by
  apply (integrable_const (C*F*B)).mono'
    ((hK.aestronglyMeasurable.mul hf.comp_snd).mul hg.comp_fst)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hfb,Measure.quasiMeasurePreserving_fst.ae hgb]
    with z hzf hzg
  change ‖K z*f z.2*g z.1‖≤C*F*B
  rw [norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul (hKb z) hzf (norm_nonneg _) hC) hzg (norm_nonneg _)
    (mul_nonneg hC hF)

theorem cutoff_kernel_integral_tendsto (μ : Measure E) [IsFiniteMeasure μ]
    (K : E × E → ℝ) (hK : Measurable K) {C F B : ℝ}
    (hC : 0≤C) (hF : 0≤F) (hB : 0≤B) (hKb : ∀z,‖K z‖≤C)
    (f g : E→ℝ) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfb : ∀ᵐx∂μ,‖f x‖≤F) (hgb : ∀ᵐx∂μ,‖g x‖≤B)
    (χ : ℕ→E→ℝ) (hχ : ∀n,Continuous (χ n))
    (hχb : ∀n x,0≤χ n x ∧ χ n x≤1)
    (hχone : ∀ᵐx∂μ,∀ᶠn in atTop,χ n x=1) :
    (∀n,Integrable (fun z:E×E=>K z*(χ n z.2*f z.2)*(χ n z.1*g z.1)) (μ.prod μ)) ∧
    Integrable (fun z:E×E=>K z*f z.2*g z.1) (μ.prod μ) ∧
    Tendsto (fun n=>∫x,(∫y,K (x,y)*(χ n y*f y)*(χ n x*g x) ∂μ) ∂μ)
      atTop (𝓝 (∫x,(∫y,K (x,y)*f y*g x ∂μ) ∂μ)) := by
  have hχnorm (n : ℕ) (x : E) : ‖χ n x‖≤1 := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hχb n x).1] using (hχb n x).2
  have hfbχ (n : ℕ) : ∀ᵐx∂μ,‖χ n x*f x‖≤F := by
    filter_upwards [hfb] with x hx
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hχnorm n x) (norm_nonneg _)).trans (by simpa using hx)
  have hgbχ (n : ℕ) : ∀ᵐx∂μ,‖χ n x*g x‖≤B := by
    filter_upwards [hgb] with x hx
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hχnorm n x) (norm_nonneg _)).trans (by simpa using hx)
  have hfi n : AEStronglyMeasurable (fun x=>χ n x*f x) μ :=
    (hχ n).aestronglyMeasurable.mul hf
  have hgi n : AEStronglyMeasurable (fun x=>χ n x*g x) μ :=
    (hχ n).aestronglyMeasurable.mul hg
  have hi n := bounded_source_kernel_integrable μ K hK hC hF hB hKb
    (fun x=>χ n x*f x) (fun x=>χ n x*g x) (hfi n) (hgi n) (hfbχ n) (hgbχ n)
  have hi0 := bounded_source_kernel_integrable μ K hK hC hF hB hKb f g hf hg hfb hgb
  refine ⟨hi,hi0,?_⟩
  have ht : Tendsto (fun n=>∫z:E×E,K z*(χ n z.2*f z.2)*(χ n z.1*g z.1) ∂μ.prod μ)
      atTop (𝓝 (∫z:E×E,K z*f z.2*g z.1 ∂μ.prod μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>C*F*B)
      (fun n=>(hi n).aestronglyMeasurable) (integrable_const _) _ _
    · intro n
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hfbχ n),
        Measure.quasiMeasurePreserving_fst.ae (hgbχ n)] with z hzF hzB
      rw [norm_mul,norm_mul]
      exact mul_le_mul (mul_le_mul (hKb z) hzF (norm_nonneg _) hC) hzB (norm_nonneg _)
        (mul_nonneg hC hF)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hχone,
        Measure.quasiMeasurePreserving_snd.ae hχone] with z hz1 hz2
      apply tendsto_const_nhds.congr'
      filter_upwards [hz1,hz2] with n hn1 hn2
      simp only [hn1,hn2,one_mul]
  have he (n : ℕ) := integral_prod _ (hi n)
  have he0 := integral_prod _ hi0
  simpa only [he,he0] using ht

end PlanarPDE.RobinMinimum
