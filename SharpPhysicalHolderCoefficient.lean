import SharpSupportedHolderContraction
import SharpRescaledFlatHolderCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped NNReal Topology ContDiff
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder

/-- Only the coefficients are contracted. The underlying physical
coordinates of the PDE are unchanged. Their actual Holder norms are
O(t + t^(1-alpha)), and therefore small for every alpha less than one. -/
theorem physical_graph_holder_bound {α : ℝ≥0} (hα1 : α≤1)
    {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hs : tsupport η⊆closedBall (0:ℂ) 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχ0 : deriv χ 0=0) :
    ∃ C : ℝ,0<C ∧ ∀ t : ℝ,0<t → t≤1 →
      ∃ a b : FlatHolderData α 1,
        (∀ z : ℂ,a.1 z=η ((t⁻¹:ℝ) • z)*deriv χ z.re) ∧
        (∀ z : ℂ,b.1 z=η ((t⁻¹:ℝ) • z)*(deriv χ z.re)^2) ∧
        ‖a‖+‖b‖≤C*(t+t^(1-(α:ℝ))) := by
  obtain ⟨C,hC,hbound⟩ := rescaled_graph_flat_holder_bound hα1 hη hc hs hχ hχ0
  refine ⟨C,hC,?_⟩
  intro t ht ht1
  obtain ⟨a,b,ha,hb,hab⟩ := hbound t ht ht1
  let A := supportedHolderContraction α ht ht1 a
  let B := supportedHolderContraction α ht ht1 b
  have hcancel (z : ℂ) : t*((t⁻¹:ℝ) • z).re=z.re := by
    simp only [Complex.smul_re,smul_eq_mul]
    rw [←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
  refine ⟨A,B,?_,?_,?_⟩
  · intro z
    change a.1 ((t⁻¹:ℝ) • z)=_
    rw [ha,hcancel]
  · intro z
    change b.1 ((t⁻¹:ℝ) • z)=_
    rw [hb,hcancel]
  · have ha' := supportedHolderContraction_apply_norm_le α ht ht1 a
    have hb' := supportedHolderContraction_apply_norm_le α ht ht1 b
    calc
      ‖A‖+‖B‖≤(1+(t⁻¹)^(α:ℝ))*(‖a‖+‖b‖) := by
        exact (add_le_add ha' hb').trans_eq (mul_add _ _ _).symm
      _≤(1+(t⁻¹)^(α:ℝ))*(C*t) :=
        mul_le_mul_of_nonneg_left hab (by positivity)
      _=C*(t+t^(1-(α:ℝ))) := by
        rw [Real.rpow_sub ht,Real.rpow_one,Real.inv_rpow ht.le]
        ring

/-- Tangent alignment alone forces the physical coefficients to be
arbitrarily small in the actual supported Holder norm. The source and
unknown are never rescaled. -/
theorem physical_graph_holder_small {α : ℝ≥0} (hα1 : α<1)
    {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hs : tsupport η⊆closedBall (0:ℂ) 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχ0 : deriv χ 0=0)
    {ε : ℝ} (hε : 0<ε) :
    ∃ t₀ : ℝ,0<t₀ ∧ t₀≤1 ∧ ∀ t : ℝ,0<t → t≤t₀ →
      ∃ a b : FlatHolderData α 1,
        (∀ z : ℂ,a.1 z=η ((t⁻¹:ℝ) • z)*deriv χ z.re) ∧
        (∀ z : ℂ,b.1 z=η ((t⁻¹:ℝ) • z)*(deriv χ z.re)^2) ∧
        ‖a‖+‖b‖≤ε := by
  obtain ⟨C,hC,hbound⟩ := physical_graph_holder_bound hα1.le hη hc hs hχ hχ0
  have hαR : (α:ℝ)<1 := by exact_mod_cast hα1
  have hp : 0<1-(α:ℝ) := sub_pos.mpr hαR
  have htend : Tendsto (fun t : ℝ=>C*(t+t^(1-(α:ℝ)))) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ=>C*(t+t^(1-(α:ℝ)))) 0 :=
      continuousAt_const.mul (continuousAt_id.add
        (Real.continuousAt_rpow_const 0 (1-(α:ℝ)) (Or.inr hp.le)))
    simpa only [Real.zero_rpow hp.ne',zero_add,mul_zero] using hcont.tendsto
  have hev : ∀ᶠ t : ℝ in 𝓝 0,C*(t+t^(1-(α:ℝ)))<ε :=
    htend.eventually (gt_mem_nhds hε)
  obtain ⟨δ,hδ,hδbound⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨min 1 (δ/2),lt_min (by norm_num) (by positivity),min_le_left _ _,?_⟩
  intro t ht htt
  obtain ⟨a,b,ha,hb,hab⟩ := hbound t ht (htt.trans (min_le_left _ _))
  refine ⟨a,b,ha,hb,hab.trans ?_⟩
  have hnear : t∈ball (0:ℝ) δ := by
    simp only [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht]
    have hhalf := htt.trans (min_le_right 1 (δ/2))
    linarith
  exact (hδbound hnear).le

/-- The literal signs and factor from -Delta in graph coordinates:
-2 chi' times the mixed Hessian and (chi')^2 times the normal Hessian. -/
theorem physical_graph_principal_coefficients_small {α : ℝ≥0} (hα1 : α<1)
    {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hs : tsupport η⊆closedBall (0:ℂ) 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχ0 : deriv χ 0=0)
    {ε : ℝ} (hε : 0<ε) :
    ∃ t₀ : ℝ,0<t₀ ∧ t₀≤1 ∧ ∀ t : ℝ,0<t → t≤t₀ →
      ∃ a b : FlatHolderData α 1,
        (∀ z : ℂ,a.1 z=(-2)*η ((t⁻¹:ℝ) • z)*deriv χ z.re) ∧
        (∀ z : ℂ,b.1 z=η ((t⁻¹:ℝ) • z)*(deriv χ z.re)^2) ∧
        ‖a‖+‖b‖≤ε := by
  obtain ⟨t₀,ht₀,ht1,hsmall⟩ := physical_graph_holder_small hα1 hη hc hs hχ hχ0
    (show 0<ε/2 by positivity)
  refine ⟨t₀,ht₀,ht1,?_⟩
  intro t ht htt
  obtain ⟨a,b,ha,hb,hab⟩ := hsmall t ht htt
  refine ⟨(-2:ℝ) • a,b,?_,hb,?_⟩
  · intro z
    change (-2)*a.1 z=_
    rw [ha,mul_assoc]
  · rw [norm_smul]
    norm_num only [Real.norm_eq_abs,abs_of_neg (by norm_num : (-2:ℝ)<0),neg_neg]
    nlinarith [norm_nonneg b]

end RadialPower.SharpSchauder
