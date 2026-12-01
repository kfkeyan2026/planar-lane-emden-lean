import PaperIdentificationActualPhysical
import PaperIdentificationIntegralExtension
import PaperIdentificationSmallCenterSource
import PaperIdentificationEventualInverse

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A quantitative application of the actual logarithmic inverse to the
subtracted unknown. The physical error is never assumed small in the log
norm; multiplying it by the decaying coefficient gives the small forcing. -/
theorem subtracted_logarithmic_estimate {m γ:ℝ}
    (hγ:0≤γ) (hγ1:γ≤1) (hm:2 < m-γ) :
    ∃K>0,∀D C H T δ:ℝ,0≤D→0≤C→0≤H→0≤T→0<δ→δ≤1→
      ∀c₁ c₂ w₁ w₂ h₁ h₂ τ₁ τ₂:Plane→ℝ,
      AEStronglyMeasurable c₁ volume→AEStronglyMeasurable c₂ volume→
      (∀z,|c₁ z|≤C*(1+‖z‖)^(-m))→(∀z,|c₂ z|≤C*(1+‖z‖)^(-m))→
      InLogPairSpace w₁ w₂→w₁ 0=0→w₂ 0=0→HasFDerivAt w₂ (0:Plane→L[ℝ]ℝ) 0→
      CenteredPhysicalError δ H h₁→CenteredPhysicalError δ H h₂→
      CenteredSourceEstimate γ δ T τ₁→CenteredSourceEstimate γ δ T τ₂→
      Continuous (bridgePotential τ₁) → Continuous (bridgePotential τ₂) →
      HasFDerivAt (bridgePotential τ₁) (innerSL ℝ (bridgeGradient τ₁)) 0→
      HasFDerivAt (bridgePotential τ₂) (innerSL ℝ (bridgeGradient τ₂)) 0→
      (∀y,w₁ y=bridgePotential (fun z=>c₁ z*w₂ z) y+h₁ y+bridgePotential τ₁ y)→
      (∀y,w₂ y=bridgePotential (fun z=>c₂ z*w₁ z) y+h₂ y+bridgePotential τ₂ y)→
      (∀u v g₁ g₂:Plane→ℝ,InLogPairSpace u v→InLogPairSpace g₁ g₂→
        DifferentiableAt ℝ v 0→DifferentiableAt ℝ g₂ 0→
        (∀y,u y=bridgePotential (fun z=>c₁ z*v z) y+g₁ y)→
        (∀y,v y=bridgePotential (fun z=>c₂ z*u z) y+g₂ y)→u 0=0→v 0=0→
        logPairNorm u v≤D*(logPairNorm g₁ g₂+‖gradient g₂ 0‖+‖gradient v 0‖))→
      logPairNorm (fun y=>w₁ y-h₁ y) (fun y=>w₂ y-h₂ y)≤
        D*(3*(K*C*H+T)+H)*δ^γ := by
  obtain ⟨K,hK,hsmall⟩:=small_center_potential_bound hγ hγ1 hm
  refine ⟨K,hK,?_⟩
  intro D C H T δ hD hC hH _hT hδ hδ1 c₁ c₂ w₁ w₂ h₁ h₂ τ₁ τ₂ hc₁ hc₂ hd₁ hd₂
    hw hw₁0 hw₂0 hw₂d hh₁ hh₂ ht₁ ht₂ ht₁c ht₂c _ht₁d ht₂d he₁ he₂ hinv
  have hm2:2 < m:=by linarith
  have hδγ:0≤δ^γ:=Real.rpow_nonneg hδ.le _
  have hδle:δ≤δ^γ:=Real.self_le_rpow_of_le_one hδ.le hδ1 hγ1
  let k₁:=fun z=>c₁ z*h₂ z
  let k₂:=fun z=>c₂ z*h₁ z
  have hk₁m:AEStronglyMeasurable k₁ volume:=hc₁.mul hh₂.continuous.aestronglyMeasurable
  have hk₂m:AEStronglyMeasurable k₂ volume:=hc₂.mul hh₁.continuous.aestronglyMeasurable
  have hk₁b:=small_center_coefficient_envelope hγ hγ1 hδ.le hC hH hd₁ hh₂.bound
  have hk₂b:=small_center_coefficient_envelope hγ hγ1 hδ.le hC hH hd₂ hh₁.bound
  have hk₁r:=decaying_source_potential_regular hm (by positivity : 0≤C*H*δ^γ)
    hk₁m (Eventually.of_forall hk₁b)
  have hk₂r:=decaying_source_potential_regular hm (by positivity : 0≤C*H*δ^γ)
    hk₂m (Eventually.of_forall hk₂b)
  have hk₁:=hsmall δ C H hδ.le hC hH c₁ h₂ hc₁ hh₂.continuous.aestronglyMeasurable hd₁ hh₂.bound
  have hk₂:=hsmall δ C H hδ.le hC hH c₂ h₁ hc₂ hh₁.continuous.aestronglyMeasurable hd₂ hh₁.bound
  let f₁:=fun y=>w₁ y-h₁ y
  let f₂:=fun y=>w₂ y-h₂ y
  let g₁:=fun y=>bridgePotential k₁ y+bridgePotential τ₁ y
  let g₂:=fun y=>bridgePotential k₂ y+bridgePotential τ₂ y
  have hh₁b (y:Plane):|h₁ y|≤H*ell y:=
    (hh₁.bound y).trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (one_le_ell y)) hH)
  have hh₂b (y:Plane):|h₂ y|≤H*ell y:=
    (hh₂.bound y).trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (one_le_ell y)) hH)
  have hfb:∀y,|f₁ y|+|f₂ y|≤(logPairNorm w₁ w₂+2*H)*ell y := by
    intro y
    have ha:=abs_sub (w₁ y) (h₁ y)
    have hb:=abs_sub (w₂ y) (h₂ y)
    dsimp [f₁,f₂]
    nlinarith [hw.point_bound y,hh₁b y,hh₂b y]
  have hf:InLogPairSpace f₁ f₂:=(inLogPairSpace_of_point_bound
    (hw.continuous_left.sub hh₁.continuous) (hw.continuous_right.sub hh₂.continuous) hfb).1
  have hgb:∀y,|g₁ y|+|g₂ y|≤(2*(K*C*H+T)*δ^γ)*ell y := by
    intro y
    have ha:=abs_add_le (bridgePotential k₁ y) (bridgePotential τ₁ y)
    have hb:=abs_add_le (bridgePotential k₂ y) (bridgePotential τ₂ y)
    dsimp [g₁,g₂]
    nlinarith [hk₁.2.2.2.1 y,hk₂.2.2.2.1 y,ht₁.2.2.2.1 y,ht₂.2.2.2.1 y]
  obtain ⟨hg,hgn⟩:=inLogPairSpace_of_point_bound (hk₁r.1.add ht₁c) (hk₂r.1.add ht₂c) hgb
  change logPairNorm g₁ g₂≤2*(K*C*H+T)*δ^γ at hgn
  have hg₂d:HasFDerivAt g₂ (innerSL ℝ (bridgeGradient k₂)+innerSL ℝ (bridgeGradient τ₂)) 0:=
    hk₂r.2.1.add ht₂d
  have hgder:‖gradient g₂ 0‖≤(K*C*H+T)*δ^γ := by
    rw [gradient,LinearIsometryEquiv.norm_map,hg₂d.fderiv]
    exact (norm_add_le _ _).trans (by
      rw [innerSL_apply_norm,innerSL_apply_norm]
      nlinarith [hk₂.2.2.2.2,ht₂.2.2.2.2])
  have hf₂d:DifferentiableAt ℝ f₂ 0:=hw₂d.differentiableAt.sub hh₂.differentiable
  have hfder:‖gradient f₂ 0‖≤H*δ^γ := by
    rw [gradient,LinearIsometryEquiv.norm_map]
    change ‖fderiv ℝ (fun y=>w₂ y-h₂ y) 0‖≤_
    rw [fderiv_fun_sub hw₂d.differentiableAt hh₂.differentiable,hw₂d.fderiv,zero_sub,norm_neg]
    exact hh₂.derivative_bound.trans (mul_le_mul_of_nonneg_left hδle hH)
  have hiw₁ (y:Plane):Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*(c₁ z*w₂ z)):=
    bridgePotential_mul_integrable_of_decay m C (logPairNorm w₁ w₂) hm2 hC hw.norm_nonneg
      c₁ w₂ hc₁ hw.continuous_right.aestronglyMeasurable hd₁
      (fun z=>(le_add_of_nonneg_left (abs_nonneg _)).trans (hw.point_bound z)) y
  have hiw₂ (y:Plane):Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*(c₂ z*w₁ z)):=
    bridgePotential_mul_integrable_of_decay m C (logPairNorm w₁ w₂) hm2 hC hw.norm_nonneg
      c₂ w₁ hc₂ hw.continuous_left.aestronglyMeasurable hd₂
      (fun z=>(le_add_of_nonneg_right (abs_nonneg _)).trans (hw.point_bound z)) y
  have he:=subtract_physical_cross_error c₁ c₂ w₁ w₂ h₁ h₂ τ₁ τ₂ he₁ he₂ hiw₁ hiw₂ hk₁r.2.2 hk₂r.2.2
  have hf₁0:f₁ 0=0:=by simp only [f₁,hw₁0,hh₁.zero,sub_self]
  have hf₂0:f₂ 0=0:=by simp only [f₂,hw₂0,hh₂.zero,sub_self]
  have hest:=hinv f₁ f₂ g₁ g₂ hf hg hf₂d hg₂d.differentiableAt he.1 he.2 hf₁0 hf₂0
  apply hest.trans
  have hh:=mul_le_mul_of_nonneg_left (add_le_add (add_le_add hgn hgder) hfder) hD
  nlinarith only [hh]

end PlanarArxiv.Multicore
