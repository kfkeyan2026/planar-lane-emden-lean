import PaperGroundStateIntegralVariation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateIndex

/-- Actual second variation of a scalar composition under the integral,
with an integrable weight and bounded direction. The interval/range
conditions concern the scalar integrand, not the integral being proved. -/
theorem affine_integral_second_variation
    {X:Type*} [MeasurableSpace X] (μ:Measure X)
    {c f h:X→ℝ} (hc:Integrable c μ)
    (hf:AEStronglyMeasurable f μ) (hh:AEStronglyMeasurable h μ)
    {M R C₀ C₁ C₂:ℝ} (hR:0<R)
    (hC₁:0≤C₁) (hC₂:0≤C₂)
    (hbound:∀ᵐx∂μ,‖h x‖≤M)
    (H H₁ H₂:ℝ→ℝ) (hH:Measurable H) (hH₁:Measurable H₁) (hH₂:Measurable H₂)
    (K:Set ℝ)
    (hderiv:∀y∈K,HasDerivAt H (H₁ y) y)
    (hderiv₂:∀y∈K,HasDerivAt H₁ (H₂ y) y)
    (hscalar:∀y∈K,‖H y‖≤C₀ ∧ ‖H₁ y‖≤C₁ ∧ ‖H₂ y‖≤C₂)
    (hrange:∀ᵐx∂μ,∀t∈ball (0:ℝ) R,f x+t*h x∈K) :
    (∀ᶠt in 𝓝 (0:ℝ),HasDerivAt (fun t=>∫x,c x * H (f x+t*h x)∂μ)
      (∫x,c x * H₁ (f x+t*h x)*h x∂μ) t) ∧
    HasDerivAt (fun t=>∫x,c x * H₁ (f x+t*h x)*h x∂μ)
      (∫x,c x * H₂ (f x)*h x^2∂μ) 0 := by
  let F:ℝ→X→ℝ:=fun t x=>c x * H (f x+t*h x)
  let D:ℝ→X→ℝ:=fun t x=>c x * H₁ (f x+t*h x)*h x
  let Q:ℝ→X→ℝ:=fun t x=>c x * H₂ (f x+t*h x)*h x^2
  have hm (J:ℝ→ℝ) (hJ:Measurable J) (t:ℝ):
      AEStronglyMeasurable (fun x=>J (f x+t*h x)) μ:=
    (hJ.comp_aemeasurable (hf.add (hh.const_mul t)).aemeasurable).aestronglyMeasurable
  have hFm (t:ℝ):AEStronglyMeasurable (F t) μ:=hc.aestronglyMeasurable.mul (hm H hH t)
  have hDm (t:ℝ):AEStronglyMeasurable (D t) μ:=
    (hc.aestronglyMeasurable.mul (hm H₁ hH₁ t)).mul hh
  have hQm (t:ℝ):AEStronglyMeasurable (Q t) μ:=
    (hc.aestronglyMeasurable.mul (hm H₂ hH₂ t)).mul (hh.pow 2)
  have hFi:∀t∈ball (0:ℝ) R,Integrable (F t) μ:=by
    intro t ht
    apply (hc.norm.mul_const C₀).mono' (hFm t)
    filter_upwards [hrange] with x hx
    dsimp[F]
    rw[abs_mul]
    exact mul_le_mul_of_nonneg_left (hscalar _ (hx t ht)).1 (abs_nonneg (c x))
  have hb₁:∀ᵐx∂μ,∀t∈ball (0:ℝ) R,‖D t x‖≤‖c x‖*C₁*M:=by
    filter_upwards [hrange,hbound] with x hx hk
    intro t ht
    dsimp[D]
    rw[abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hscalar _ (hx t ht)).2.1 (abs_nonneg (c x)))
      hk (abs_nonneg (h x)) (mul_nonneg (abs_nonneg (c x)) hC₁)
  have hb₂:∀ᵐx∂μ,∀t∈ball (0:ℝ) R,‖Q t x‖≤‖c x‖*C₂*M^2:=by
    filter_upwards [hrange,hbound] with x hx hk
    intro t ht
    dsimp[Q]
    rw[abs_mul,abs_mul,abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hscalar _ (hx t ht)).2.2 (abs_nonneg (c x)))
      (pow_le_pow_left₀ (abs_nonneg (h x)) hk 2) (sq_nonneg _)
      (mul_nonneg (abs_nonneg (c x)) hC₂)
  have hd₁:∀ᵐx∂μ,∀t∈ball (0:ℝ) R,HasDerivAt (fun s=>F s x) (D t x) t:=by
    filter_upwards [hrange] with x hx
    intro t ht
    have hl:HasDerivAt (fun s:ℝ=>f x+s*h x) (h x) t:=by
      convert! (hasDerivAt_const t (f x)).add ((hasDerivAt_id t).mul_const (h x)) using 1
      ring
    convert! ((hderiv _ (hx t ht)).comp t hl).const_mul (c x) using 1
    dsimp[D]
    ring
  have hd₂:∀ᵐx∂μ,∀t∈ball (0:ℝ) R,HasDerivAt (fun s=>D s x) (Q t x) t:=by
    filter_upwards [hrange] with x hx
    intro t ht
    have hl:HasDerivAt (fun s:ℝ=>f x+s*h x) (h x) t:=by
      convert! (hasDerivAt_const t (f x)).add ((hasDerivAt_id t).mul_const (h x)) using 1
      ring
    convert! (((hderiv₂ _ (hx t ht)).comp t hl).const_mul (c x)).mul_const (h x) using 1
    dsimp[Q]
    ring
  have hv:=integral_second_variation μ F D Q hR (fun t _=>hFm t)
    (fun t _=>hDm t) (hQm 0) hFi
    (fun x=>‖c x‖*C₁*M) (fun x=>‖c x‖*C₂*M^2)
    ((hc.norm.mul_const C₁).mul_const M) ((hc.norm.mul_const C₂).mul_const (M^2))
    hb₁ hb₂ hd₁ hd₂
  simpa only[F,D,Q,zero_mul,add_zero] using hv

end PlanarArxiv.GroundStateIndex
