import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedActualFamilyC1
import ReducedJointC1
import ReducedForceContinuity
import ReducedCanonicalOuterCoefficientContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal force of the actual matched corrected family is jointly
continuous in kappa and all centers. The value and gradient continuity used
under its moving-circle integral are derived from the original equations. -/
theorem actual_reduced_family_force_continuous {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg m l u η M Cc:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hρ:0 < ρ) (hH:0 ≤ H) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    {χ:ℝ→ℝ} (hχ:Continuous χ) :
    ∃P:ℝ,0 < P ∧ ∀p:ℝ,P ≤ p→
      ∀a:ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      Continuous a.force ∧ Continuous a.normalizedForce := by
  obtain ⟨P,hP,hC1⟩:=actual_reduced_family_corrected_C1
    (ρ:=ρ) (Cg:=Cg) (η:=η) (M:=M) (Cc:=Cc)
    hΩ hb hgraph hJ hk₀ hk hH hK hsub hχ
  refine ⟨P,hP,?_⟩
  intro p hp a
  let T:=Icc k₀ k₁ × K
  obtain ⟨hUV,hparam⟩:=hC1 p hp a
  have hparamU:∀t₀:T,∀ε>0,∀ᶠt in 𝓝 t₀,∀x∈closure Ω,
      |a.correctedU t x-a.correctedU t₀ x|+
      ‖fderivWithin ℝ (a.correctedU t) (closure Ω) x-fderivWithin ℝ (a.correctedU t₀) (closure Ω) x‖<ε:=by
    intro t₀ ε hε
    filter_upwards [hparam t₀ ε hε] with t ht
    intro x hx
    have hh:=ht x hx
    linarith [abs_nonneg (a.correctedV t x-a.correctedV t₀ x),
      norm_nonneg (fderivWithin ℝ (a.correctedV t) (closure Ω) x-fderivWithin ℝ (a.correctedV t₀) (closure Ω) x)]
  have hparamV:∀t₀:T,∀ε>0,∀ᶠt in 𝓝 t₀,∀x∈closure Ω,
      |a.correctedV t x-a.correctedV t₀ x|+
      ‖fderivWithin ℝ (a.correctedV t) (closure Ω) x-fderivWithin ℝ (a.correctedV t₀) (closure Ω) x‖<ε:=by
    intro t₀ ε hε
    filter_upwards [hparam t₀ ε hε] with t ht
    intro x hx
    have hh:=ht x hx
    linarith [abs_nonneg (a.correctedU t x-a.correctedU t₀ x),
      norm_nonneg (fderivWithin ℝ (a.correctedU t) (closure Ω) x-fderivWithin ℝ (a.correctedU t₀) (closure Ω) x)]
  obtain ⟨hU,_hDU,hGU⟩:=joint_value_fderiv_of_uniform_closed_C1 hΩ a.correctedU
    (fun t=>(hUV t).1) hparamU
  obtain ⟨hV,_hDV,hGV⟩:=joint_value_fderiv_of_uniform_closed_C1 hΩ a.correctedV
    (fun t=>(hUV t).2) hparamV
  have hκ:Continuous (fun t:T=>(t.1:ℝ)):=continuous_subtype_val.comp continuous_fst
  have hf:Continuous a.force:=by
    apply continuous_pi
    intro i
    let X:=fun s:T×ℝ=>((s.1.2:Fin N→E) i)+(3*ρ) •circleNormal s.2
    have hX:Continuous X:=by
      apply Continuous.add
      · exact (continuous_apply i).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
      · exact (circleNormal_continuous.comp continuous_snd).fun_const_smul (3*ρ)
    have hXin (s:T×ℝ):X s∈Ω:=by
      apply hinside s.1.2 s.1.2.property i
      simp only [X,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        circleNormal_norm,mul_one,abs_of_pos (by positivity : 0 < 3*ρ)]
      linarith
    let Y:=fun s:T×ℝ=>(s.1,(⟨X s,hXin s⟩:Ω))
    have hY:Continuous Y:=continuous_fst.prodMk (hX.subtype_mk hXin)
    have huCircle:Continuous (fun s:T×ℝ=>a.correctedU s.1 (X s)):=by
      simpa only [Function.comp_def,Y] using hU.comp hY
    have hvCircle:Continuous (fun s:T×ℝ=>a.correctedV s.1 (X s)):=by
      simpa only [Function.comp_def,Y] using hV.comp hY
    have hguCircle:Continuous (fun s:T×ℝ=>DeGiorgi.smoothGradField (a.correctedU s.1) (X s)):=by
      simpa only [Function.comp_def,Y] using hGU.comp hY
    have hgvCircle:Continuous (fun s:T×ℝ=>DeGiorgi.smoothGradField (a.correctedV s.1) (X s)):=by
      simpa only [Function.comp_def,Y] using hGV.comp hY
    change Continuous (fun t:T=>nonlinearForce p ((t.1:ℝ)*p)
      (a.correctedU t) (a.correctedV t) ((t.2:Fin N→E) i) (3*ρ))
    exact nonlinearForce_continuous_of_joint_circle (fun _ :T=>p) (fun t=>(t.1:ℝ)*p)
      a.correctedU a.correctedV (fun t=>(t.2:Fin N→E) i) (3*ρ)
      continuous_const (hκ.mul continuous_const) (fun _=>hP.trans_le hp)
      (fun t=>mul_pos (hk₀.trans_le t.1.property.1) (hP.trans_le hp))
      huCircle hvCircle hguCircle hgvCircle
  refine ⟨hf,?_⟩
  have hcu:Continuous (fun t:T=>canonicalOuterCoefficientU t.1):=
    (canonical_outer_coefficients_continuousOn_compact (k₁:=k₁) hk₀).1.domRestrict.comp continuous_fst
  have hcv:Continuous (fun t:T=>canonicalOuterCoefficientV t.1):=
    (canonical_outer_coefficients_continuousOn_compact (k₁:=k₁) hk₀).2.domRestrict.comp continuous_fst
  have hden:∀t:T,canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1≠0:=by
    intro t
    have hpos:=canonical_outer_coefficients_pos (hk₀.trans_le t.1.property.1)
    exact ne_of_gt (mul_pos hpos.1 hpos.2)
  apply continuous_pi
  intro i
  change Continuous (fun t:T=>(p^2/(canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1)) •a.force t i)
  exact (continuous_const.div (hcu.mul hcv) hden).fun_smul (continuous_apply i |>.comp hf)

end PlanarArxiv.Construction
