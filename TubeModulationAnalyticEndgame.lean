import TubeModulationPositiveRadius
import TubeModulationMomentBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace RadialPower.TubeModulation
variable {S ι:Type*} [TopologicalSpace S] [Fintype ι] [DecidableEq ι]
local notation "BCF" => S →ᵇ ℝ

/-- Uniform analytic assembly. The input estimates concern the literal
background and moving test derivatives; the zero and its uniqueness are
obtained by the verified Archon contraction on a positive fixed ball. -/
theorem uniform_modulation_analytic_endgame
    {B C₀ C₁ Cw:ℝ} (hB:0≤B) (hC₀:0≤C₀) (hC₁:0≤C₁) (hCw:0≤Cw) :
    ∃M r₀ ε:ℝ,0<M ∧0<r₀ ∧0<ε ∧∀p:ℝ,0<p→
      ∀g:ℝ,∀L:(ι→ℝ)≃L[ℝ](ι→ℝ),
      L.toContinuousLinearMap=g • ContinuousLinearMap.id ℝ (ι→ℝ)→
      ‖L.symm.toContinuousLinearMap‖≤B→
      ∀I:BCF→L[ℝ]ℝ,∀Q:(ι→ℝ)→ι→BCF,∀W:(ι→ℝ)→BCF×BCF,
      (∀t,‖t‖≤M*r₀/p→DifferentiableAt ℝ Q t ∧DifferentiableAt ℝ W t)→
      (∀μ,∀b:BCF,|I (Q 0 μ*b)|≤C₀*‖b‖)→
      (∀t,‖t‖≤M*r₀/p→∀μ ν,∀b:BCF,
        |I (fderiv ℝ Q t (Pi.single ν 1) μ*b)|≤C₁*p*‖b‖)→
      (∀t,‖t‖≤M*r₀/p→∀μ ν,
        |I (Q t μ*((fderiv ℝ W t (Pi.single ν 1)).1+
          (fderiv ℝ W t (Pi.single ν 1)).2))+(if μ=ν then g else 0)|≤ε)→
      (∀t,‖t‖≤M*r₀/p→‖W t-W 0‖≤Cw*‖t‖)→
      ∀z:BCF×BCF,‖z-W 0‖≤r₀/p→
      ∃t:ι→ℝ,‖t‖≤M*‖z-W 0‖ ∧
        modulationMomentMap I z Q W t=0 ∧
        ‖z-W t‖≤(1+Cw*M)*‖z-W 0‖ ∧
        0<M*r₀/p ∧∀s:ι→ℝ,‖s‖≤M*r₀/p→
          modulationMomentMap I z Q W s=0→s=t := by
  let n:ℝ:=Fintype.card ι
  have hn:0≤n:=Nat.cast_nonneg _
  let A:=2*n*C₁*(1+Cw)
  have hA:0≤A:=by dsimp only [A]; positivity
  obtain ⟨M,r₀,e,hM,hr₀,he,hsize,hbudget⟩:=
    exists_uniform_modulation_budget hB (show 0≤2*C₀ by positivity) hA
  let ε:=e/(n+1)
  have hε:0<ε:=by dsimp only [ε]; positivity
  have hnε:n*ε≤e:=by
    dsimp only [ε]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0<n+1)).mpr
    nlinarith
  have hbudget':B*(e+A*(1+M)*r₀)≤1/2:=by
    simpa only [mul_one] using hbudget 1 r₀ (by simp)
  refine ⟨M,r₀,ε,hM,hr₀,hε,?_⟩
  intro p hp g L hLdef hL I Q W hdiff hbase hDQ hDW hW z hz
  let d:=‖z-W 0‖
  let F:=modulationMomentMap I z Q W
  have hF:∀t,‖t‖≤M*r₀/p→DifferentiableAt ℝ F t:=by
    intro t ht
    exact (modulationMomentMap_hasFDerivAt I z (hdiff t ht).1.hasFDerivAt
      (hdiff t ht).2.hasFDerivAt).differentiableAt
  have hD:∀t,‖t‖≤M*r₀/p→‖fderiv ℝ F t-L.toContinuousLinearMap‖≤e+A*p*(d+‖t‖):=by
    intro t ht
    rw [hLdef]
    have hb:=modulation_moment_derivative_bound I z (hdiff t ht).1 (hdiff t ht).2
      hε.le hC₁ hp.le (hDQ t ht) (hDW t ht)
    have hv:‖z-W t‖≤d+Cw*‖t‖:=discrepancy_bound_from_background_variation z W t (hW t ht)
    have hv':d+Cw*‖t‖≤(1+Cw)*(d+‖t‖):=by
      have hd:0≤d:=norm_nonneg _
      nlinarith [mul_nonneg hCw hd,norm_nonneg t]
    have hmult:=mul_le_mul_of_nonneg_left (hv.trans hv') (show 0≤2*n*C₁*p by positivity)
    change ‖fderiv ℝ F t-g • ContinuousLinearMap.id ℝ (ι→ℝ)‖≤_ at hb
    dsimp only [A]
    dsimp only [n] at hnε hmult
    nlinarith
  obtain ⟨hR,t,ht,hzero,_hsharp,hunique⟩:=modulation_zero_unique_positive_radius F L
    hp (norm_nonneg _) hM hr₀ hB (show 0≤2*C₀ by positivity) hA hz hL
    (modulation_moment_base_bound I z Q W 0 hC₀ hbase) hsize hbudget' hF hD
  have htr:‖t‖≤M*r₀/p:=by
    have hh:=mul_le_mul_of_nonneg_left hz hM.le
    exact ht.trans (by simpa only [mul_div_assoc] using hh)
  refine ⟨t,ht,hzero,?_,hR,hunique⟩
  have hv:=discrepancy_bound_from_background_variation z W t (hW t htr)
  have hh:=mul_le_mul_of_nonneg_left ht hCw
  nlinarith

end RadialPower.TubeModulation
