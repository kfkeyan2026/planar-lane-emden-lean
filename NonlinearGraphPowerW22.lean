import NonlinearWholeHalfPlanePower
import NonlinearGraphClassicalCutoff
import NonlinearSpatialW22Algebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- True graph cutoff H2 estimates and local corrected-sum values yield
actual exponentially small source W22 on the whole half-plane. -/
theorem graph_cutoff_power_W22_uniform {Ω:Set E} (hΩ:IsOpen Ω)
    {τ:ℝ → ℝ} (hτ:ContDiff ℝ 2 τ) {η:E → ℝ}
    (hη:ContDiff ℝ 2 η) (hcη:HasCompactSupport η)
    (hdom:∀x∈tsupport η,x∈euclideanGraphLift τ ⁻¹' Ω↔x∈HP)
    {C D k₀ k₁ M:ℝ} (hC:0 ≤ C) (hD:0 ≤ D) (hk₀:0 < k₀) (hM:0 ≤ M) :
    ∃P A:ℝ,0 < P ∧ 0 < A ∧ ∀p κ:ℝ,P ≤ p → κ∈Icc k₀ k₁ → 
      ∀f g:E → ℝ,ContDiffOn ℝ 2 f Ω → ContDiffOn ℝ 2 g Ω → 
      (∀x∈tsupport η∩HP,|f (euclideanGraphLift τ x)|+|g (euclideanGraphLift τ x)| ≤ C/p) → 
      HasActualW22Bound (graphCutoffProfile Ω τ η f) HP (D/p) → 
      HasActualW22Bound (graphCutoffProfile Ω τ η g) HP (D/p) → 
      HasActualW22Bound (fun x=>(max (graphCutoffProfile Ω τ η g x) 0)^p) HP
        (A*Real.exp (-M*p)) ∧
      HasActualW22Bound (fun x=>(max (graphCutoffProfile Ω τ η f x) 0)^(κ*p)) HP
        (A*Real.exp (-M*p)) := by
  obtain ⟨B,hB⟩:=hcη.exists_bound_of_continuous hη.continuous
  let B':ℝ:=|B|+1
  have hB':0 < B' := by dsimp [B']; positivity
  have hbη:∀x,|η x| ≤ B' := fun x=>(hB x).trans (by dsimp [B']; linarith [le_abs_self B])
  obtain ⟨P,A,hP,hA,hbound⟩:=small_range_whole_halfPlane_power_W22_uniform hcη.isCompact
    (C:=B'*C) (k₁:=k₁) (mul_nonneg hB'.le hC) hk₀ hM
  refine ⟨max P 1,A*(1+2*D)^2,lt_max_of_lt_left hP,by positivity,?_⟩
  intro p κ hp hκ f g hf hg hval hfH hgH
  have hp1:1 ≤ p:=(le_max_right P 1).trans hp
  have hp0:0 < p:=by linarith
  obtain ⟨wf,wfd,hfb⟩:=hfH
  obtain ⟨wg,wgd,hgb⟩:=hgH
  have hsmall:∀x∈HP,|graphCutoffProfile Ω τ η f x|+|graphCutoffProfile Ω τ η g x| ≤ B'*C/p := by
    intro x hx
    by_cases hxs:x∈tsupport η
    · have hxΩ:x∈euclideanGraphLift τ ⁻¹' Ω:=(hdom x hxs).mpr hx
      simp only [graphCutoffProfile,indicator_of_mem hxΩ,abs_mul,←mul_add,Function.comp_apply]
      calc
        _ ≤ B'*(C/p):=mul_le_mul (hbη x) (hval x ⟨hxs,hx⟩)
          (add_nonneg (abs_nonneg _) (abs_nonneg _)) hB'.le
        _=_:=by ring
    · simp only [graphCutoffProfile,image_eq_zero_of_notMem_tsupport hxs,zero_mul,abs_zero,add_zero]
      positivity
  obtain ⟨hV,hU⟩:=hbound p κ ((le_max_left P 1).trans hp) hκ _ _
    (graphCutoffProfile_contDiffOn hΩ hτ hη hf hdom)
    (graphCutoffProfile_contDiffOn hΩ hτ hη hg hdom)
    wf wfd wg wgd graphCutoffProfile_ae_indicator graphCutoffProfile_ae_indicator hsmall
  have hdiv:D/p ≤ D:=(div_le_iff₀ hp0).mpr (by nlinarith)
  have hfD:=hfb.trans hdiv
  have hgD:=hgb.trans hdiv
  have hnorm:A*Real.exp (-M*p)*(1+w22Size wf wfd+w22Size wg wgd)^2 ≤ 
      (A*(1+2*D)^2)*Real.exp (-M*p) := by
    calc
      _ ≤ A*Real.exp (-M*p)*(1+2*D)^2:=by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA.le (Real.exp_pos _).le)
        nlinarith [w22Size_nonneg wf wfd,w22Size_nonneg wg wgd]
      _=_:=by ring
  obtain ⟨a,ad,ha⟩:=hV
  obtain ⟨b,bd,hb⟩:=hU
  exact ⟨⟨a,ad,ha.trans hnorm⟩,⟨b,bd,hb.trans hnorm⟩⟩

theorem graph_cutoff_power_eqOn {Ω D:Set E} {τ:ℝ → ℝ} {η f:E → ℝ} {p:ℝ}
    (hDS:D⊆euclideanGraphLift τ ⁻¹'Ω) (hone:EqOn η (fun _=>1) D) :
    EqOn (fun x=>(max (graphCutoffProfile Ω τ η f x) 0)^p)
      (fun x=>(max (f (euclideanGraphLift τ x)) 0)^p) D := by
  intro x hx
  change (max (graphCutoffProfile Ω τ η f x) 0)^p=(max (f (euclideanGraphLift τ x)) 0)^p
  rw [graphCutoffProfile_eqOn_of_one hDS hone hx]
  rfl

end RadialPower.Residual.Spatial
