import PaperGroundStateAffineIntegral
import PaperGroundStateScalarPower

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateIndex

private theorem compact_three_bounds {K:Set ℝ} (hK:IsCompact K)
    {f g h:ℝ→ℝ} (hf:ContinuousOn f K) (hg:ContinuousOn g K) (hh:ContinuousOn h K) :
    ∃C:ℝ,0<C ∧ ∀x∈K,‖f x‖≤C ∧ ‖g x‖≤C ∧ ‖h x‖≤C := by
  obtain ⟨A,hA⟩:=hK.exists_bound_of_continuousOn hf
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuousOn hg
  obtain ⟨D,hD⟩:=hK.exists_bound_of_continuousOn hh
  refine ⟨1+|A|+|B|+|D|,by positivity,?_⟩
  intro x hx
  have ha:=hA x hx
  have hb:=hB x hx
  have hd:=hD x hx
  have hAa:=le_abs_self A
  have hBb:=le_abs_self B
  have hDd:=le_abs_self D
  constructor
  · nlinarith [abs_nonneg B,abs_nonneg D]
  constructor <;> nlinarith [abs_nonneg A,abs_nonneg B,abs_nonneg D]

/-- The true target power integral has a second variation for bounded
directions on a finite measure space, including at zeros and sign changes. -/
theorem bounded_abs_power_second_variation
    {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
    {f h:X→ℝ} (hf:AEStronglyMeasurable f μ) (hh:AEStronglyMeasurable h μ)
    {M r:ℝ} (hr:2<r)
    (hbound:∀ᵐx∂μ,‖f x‖≤M ∧ ‖h x‖≤M) :
    (∀ᶠt in 𝓝 (0:ℝ),HasDerivAt (fun t=>∫x,|f x+t*h x|^r∂μ)
      (∫x,absPowerFirst r (f x+t*h x)*h x∂μ) t) ∧
    HasDerivAt (fun t=>∫x,absPowerFirst r (f x+t*h x)*h x∂μ)
      (∫x,absPowerSecond r (f x)*h x^2∂μ) 0 := by
  have hc:Continuous (fun y:ℝ=>|y|^r):=
    continuous_abs.rpow_const (fun _=>Or.inr (by linarith))
  obtain ⟨C,hC,hCs⟩:=compact_three_bounds (K:=Icc (-2*M) (2*M)) isCompact_Icc
    hc.continuousOn (continuous_absPowerFirst (by linarith :1<r)).continuousOn
    (continuous_absPowerSecond hr).continuousOn
  have hrange:∀ᵐx∂μ,∀t∈ball (0:ℝ) 1,f x+t*h x∈Icc (-2*M) (2*M):=by
    filter_upwards [hbound] with x hx
    intro t ht
    have ht1:‖t‖≤1:=(by simpa only[mem_ball,dist_zero_right] using ht : ‖t‖<1).le
    have hn:‖f x+t*h x‖≤2*M:=by
      calc
        ‖f x+t*h x‖≤‖f x‖+‖t‖*‖h x‖:=by simpa only[norm_mul] using norm_add_le (f x) (t*h x)
        _≤M+1*M:=add_le_add hx.1 (mul_le_mul ht1 hx.2 (norm_nonneg _) (by norm_num))
        _=2*M:=by ring
    simpa only[mem_Icc,neg_mul] using abs_le.mp hn
  have hv:=affine_integral_second_variation μ (c:=fun _=>1)
    (integrable_const 1) hf hh (by norm_num :0<(1:ℝ)) hC.le hC.le
    (hbound.mono fun _ hx=>hx.2)
    (fun y=>|y|^r) (absPowerFirst r) (absPowerSecond r) hc.measurable
    (continuous_absPowerFirst (by linarith :1<r)).measurable
    (continuous_absPowerSecond hr).measurable (Icc (-2*M) (2*M))
    (fun y _=>hasDerivAt_absPower (by linarith) y)
    (fun y _=>hasDerivAt_absPowerFirst hr y) hCs hrange
  simpa only[one_mul] using hv

/-- Multiplicative source perturbations need no positive lower bound for
the source. Only the bounded multiplier is used in the parameter radius. -/
theorem multiplicative_power_second_variation
    {X:Type*} [MeasurableSpace X] (μ:Measure X)
    {c k:X→ℝ} (hc:Integrable c μ) (hk:AEStronglyMeasurable k μ)
    {M:ℝ} (hM:0≤M) (hbound:∀ᵐx∂μ,‖k x‖≤M) (r:ℝ) :
    (∀ᶠt in 𝓝 (0:ℝ),HasDerivAt (fun t=>∫x,c x*(1+t*k x)^r∂μ)
      (∫x,c x*(r*(1+t*k x)^(r-1))*k x∂μ) t) ∧
    HasDerivAt (fun t=>∫x,c x*(r*(1+t*k x)^(r-1))*k x∂μ)
      (r*(r-1)*(∫x,c x*k x^2∂μ)) 0 := by
  have hpos:∀y∈Icc (1/2:ℝ) (3/2),0<y:=fun y hy=>lt_of_lt_of_le (by norm_num) hy.1
  have hpcont (a:ℝ):ContinuousOn (fun y:ℝ=>y^a) (Icc (1/2:ℝ) (3/2)):=
    continuousOn_id.rpow_const (fun y hy=>Or.inl (hpos y hy).ne')
  obtain ⟨C,hC,hCs⟩:=compact_three_bounds isCompact_Icc (hpcont r)
    ((hpcont (r-1)).const_mul r) ((hpcont (r-2)).const_mul (r*(r-1)))
  let R:ℝ:=(2*(M+1))⁻¹
  have hR:0<R:=by dsimp[R]; positivity
  have hrange:∀ᵐx∂μ,∀t∈ball (0:ℝ) R,1+t*k x∈Icc (1/2:ℝ) (3/2):=by
    filter_upwards [hbound] with x hx
    intro t ht
    have htR:‖t‖<R:=by simpa only[mem_ball,dist_zero_right] using ht
    have hsmall:‖t*k x‖≤1/2:=by
      rw[norm_mul]
      calc
        ‖t‖*‖k x‖≤R*M:=mul_le_mul htR.le hx (norm_nonneg _) hR.le
        _≤1/2:=by
          dsimp[R]
          rw[inv_mul_le_iff₀ (by positivity :0<2*(M+1))]
          linarith
    have ha:=abs_le.mp hsmall
    constructor <;> linarith
  have hd:∀y∈Icc (1/2:ℝ) (3/2),HasDerivAt (fun y:ℝ=>y^r) (r*y^(r-1)) y:=by
    intro y hy
    exact Real.hasDerivAt_rpow_const (Or.inl (hpos y hy).ne')
  have hd₂:∀y∈Icc (1/2:ℝ) (3/2),HasDerivAt (fun y:ℝ=>r*y^(r-1))
      (r*(r-1)*y^(r-2)) y:=by
    intro y hy
    convert! (Real.hasDerivAt_rpow_const (p:=r-1) (Or.inl (hpos y hy).ne')).const_mul r using 1
    rw[show r-1-1=r-2 by ring]
    ring
  have hv:=affine_integral_second_variation μ hc aestronglyMeasurable_const hk hR hC.le hC.le
    hbound (fun y=>y^r) (fun y=>r*y^(r-1)) (fun y=>r*(r-1)*y^(r-2))
    (measurable_id.pow_const r) ((measurable_id.pow_const (r-1)).const_mul r)
    ((measurable_id.pow_const (r-2)).const_mul (r*(r-1)))
    (Icc (1/2:ℝ) (3/2)) hd hd₂ hCs hrange
  refine ⟨hv.1,?_⟩
  convert! hv.2 using 1
  simp only[Real.one_rpow,mul_one]
  rw[←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun _=>by ring

end PlanarArxiv.GroundStateIndex
