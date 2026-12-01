import ReducedActualTailMovingJets
import TransportActualFarTailParameterJets

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open Transport ProjectionSpatial ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The raw finite tail has all four actual moving first-jet quantities
uniformly small on a physical annulus. -/
theorem uniform_actual_tail_moving_jet_bound
    {k₀ k₁ m l u d R M:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2 < m) (hd:0<d) (hM:0≤M) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀p κ s ell:ℝ,
      P≤p → κ∈Icc k₀ k₁ → s∈Icc l u → |ell|≤M →
      ∀b:Bool,∀L σ:ℝ→ℝ,∀ξ:ℝ→Plane,∀L' σ':ℝ,∀ξ':Plane,
      L 0=p*concentrationRate κ+ell → σ 0=s →
      HasDerivAt L L' 0 → HasDerivAt σ σ' 0 → HasDerivAt ξ ξ' 0 →
      ∀X:ℝ→Plane,∀w:Plane,HasDerivAt X w 0 → d≤‖X 0-ξ 0‖ → ‖X 0-ξ 0‖≤R →
      let F:=fun t y=>selectedTailAmplitude b p κ (L t)*
        selectedOriginalTail b (p,(κ,σ t)) (Real.exp (L t)*‖y-ξ t‖)
      ContDiffAt ℝ 2 (F 0) (X 0) ∧
      HasDerivAt (fun t=>F t (X t)) (deriv (fun t=>F t (X t)) 0) 0 ∧
      HasDerivAt (fun t=>fderiv ℝ (F t) (X t))
        (deriv (fun t=>fderiv ℝ (F t) (X t)) 0) 0 ∧
      |F 0 (X 0)|+‖fderiv ℝ (F 0) (X 0)‖+
        |deriv (fun t=>F t (X t)) 0|+‖deriv (fun t=>fderiv ℝ (F t) (X t)) 0‖≤
        C*(1+|L'|+‖ξ'‖+|σ'|+‖w‖)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P₀,hP₀,hmove⟩:=uniform_actual_tail_moving_jet hJ hk₀ hk hm
  obtain ⟨P₁,A,_hP₁,hA,hfixed⟩:=uniform_actual_far_tail_parameter_jets (R:=R) hJ hk₀ hk hm hd hM
  obtain ⟨P₂,B,_hP₂,hB,hbase⟩:=uniform_physical_cutoff_tail_jets (R:=R) hJ hk₀ hk hm hd hM
  have hlo:0<k₀/(2*(1+k₁)):=by have hh:=hk₀.trans_le hk; positivity
  obtain ⟨P₃,_hP₃,hscale⟩:=uniform_physical_scale_small (E:=M) hlo (show 0<d/8 by positivity)
  refine ⟨max P₀ (max P₁ (max P₂ P₃)),A+2*B,hP₀.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ s ell hp hκ hs hell b L σ ξ L' σ' ξ' hL0 hs0 hL hσ hξ X w hX hdx hxR F
  have hp₀: P₀≤p:=(le_max_left P₀ _).trans hp
  have hp₁: P₁≤p:=(le_max_left P₁ _).trans ((le_max_right P₀ _).trans hp)
  have hrest: max P₂ P₃≤p:=(le_max_right P₁ _).trans ((le_max_right P₀ _).trans hp)
  have hp₂: P₂≤p:=(le_max_left P₂ P₃).trans hrest
  have hp₃: P₃≤p:=(le_max_right P₂ P₃).trans hrest
  have hp0:0<p:=hP₀.trans_le hp₀
  obtain ⟨_,hlam,_⟩:=concentrationRate_compact_bounds hk₀ hκ
  have hscale':Real.exp (-L 0)<d/4:=by
    have hh:=(hscale p (concentrationRate κ) ell hp₃ hlam hell).2
    rw [hL0]
    linarith
  obtain ⟨D,_hD,hmoving⟩:=hmove p κ s hp₀ hκ hs b L σ ξ L' σ' ξ' d hd hs0 hL hσ hξ hscale'
  obtain ⟨Q,_hQ,hQfixed⟩:=hfixed p κ s ell hp₁ hκ hs hell b L σ ξ L' σ' ξ' hL0 hs0 hL hσ hξ
  have hmovingX:=hmoving X w hX hdx
  have hconst:=hmoving (fun _:ℝ=>X 0) 0 (hasDerivAt_const (0:ℝ) (X 0)) hdx
  simp only [map_zero,add_zero] at hconst
  have hq:=hQfixed (X 0) hdx hxR
  have hDQ:D (X 0)=Q (X 0):=hconst.2.1.unique hq.1
  have hDDQ:fderiv ℝ D (X 0)=fderiv ℝ Q (X 0):=hconst.2.2.unique hq.2.1
  let e:ℝ:=(Real.exp (-(p*concentrationRate κ)))^(m-2)/p
  let vel:ℝ:=|L'|+‖ξ'‖+|σ'|
  have he:0≤e:=by dsimp [e]; positivity
  have hvel:0≤vel:=by dsimp [vel]; positivity
  have hdq:|D (X 0)|+‖fderiv ℝ D (X 0)‖≤A*vel*e:=by
    rw [hDQ,hDDQ]
    convert hq.2.2 using 1
    dsimp [vel,e]
    ring
  let G:=fun y=>exteriorCutoff (ξ 0) d hd y*(selectedTailAmplitude b p κ (L 0)*
    selectedOriginalTail b (p,(κ,s)) (‖y-ξ 0‖/Real.exp (-L 0)))
  have hj:=hbase p κ s ell hp₂ hκ hs hell (ξ 0)
  have hGjets (n:ℕ) (hn:n≤3):‖iteratedFDeriv ℝ n G (X 0)‖≤B*e:=by
    have hh:=hj.2.2.2.2.1 (X 0) hxR n hn
    cases b
    · change ‖iteratedFDeriv ℝ n (fun y=>exteriorCutoff (ξ 0) d hd y*
        ((amplitudeV p (κ*p) (L 0)/p)*originalValueTailV (p,(κ,s)) (‖y-ξ 0‖/Real.exp (-L 0)))) (X 0)‖≤_
      rw [hL0]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (by simpa only [e,mul_div_assoc] using hh)
    · change ‖iteratedFDeriv ℝ n (fun y=>exteriorCutoff (ξ 0) d hd y*
        ((amplitudeU p (κ*p) (L 0)/(κ*p))*originalValueTailU (p,(κ,s)) (‖y-ξ 0‖/Real.exp (-L 0)))) (X 0)‖≤_
      rw [hL0]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (by simpa only [e,mul_div_assoc] using hh)
  have hnorm:∀ᶠy in 𝓝 (X 0),d/2≤‖y-ξ 0‖:=by
    have hc:ContinuousAt (fun y:Plane=>‖y-ξ 0‖) (X 0):=(continuousAt_id.sub continuousAt_const).norm
    exact (hc.eventually (Ioi_mem_nhds (by linarith : d/2<‖X 0-ξ 0‖))).mono (fun _ hh=>hh.le)
  have heG:G=ᶠ[𝓝 (X 0)] F 0:=by
    filter_upwards [hnorm] with y hy
    dsimp [G,F]
    rw [exteriorCutoff_eq_one hd hy,one_mul,hs0]
    congr 2
    rw [div_eq_mul_inv,←Real.exp_neg,neg_neg,mul_comm]
  have hraw (n:ℕ) (hn:n≤3):‖iteratedFDeriv ℝ n (F 0) (X 0)‖≤B*e:=by
    rw [←(heG.iteratedFDeriv (𝕜:=ℝ) n).self_of_nhds]
    exact hGjets n hn
  have h0:=hraw 0 (by norm_num)
  have h1:=hraw 1 (by norm_num)
  have h2:=hraw 2 (by norm_num)
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h0
  rw [norm_iteratedFDeriv_one] at h1
  have h2':‖fderiv ℝ (fderiv ℝ (F 0)) (X 0)‖≤B*e:=by
    simpa only [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv] using h2
  have hb1:|fderiv ℝ (F 0) (X 0) w|≤B*e*‖w‖:=
    ((fderiv ℝ (F 0) (X 0)).le_opNorm w).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have hb2:‖fderiv ℝ (fderiv ℝ (F 0)) (X 0) w‖≤B*e*‖w‖:=
    ((fderiv ℝ (fderiv ℝ (F 0)) (X 0)).le_opNorm w).trans (mul_le_mul_of_nonneg_right h2' (norm_nonneg _))
  refine ⟨hmovingX.1,hmovingX.2.1.differentiableAt.hasDerivAt,
    hmovingX.2.2.differentiableAt.hasDerivAt,?_⟩
  rw [hmovingX.2.1.deriv,hmovingX.2.2.deriv]
  have hadd1:=abs_add_le (D (X 0)) (fderiv ℝ (F 0) (X 0) w)
  have hadd2:=norm_add_le (fderiv ℝ D (X 0)) (fderiv ℝ (fderiv ℝ (F 0)) (X 0) w)
  have hcoef:2*B+A*vel+2*B*‖w‖≤(A+2*B)*(1+vel+‖w‖):=by
    nlinarith [mul_nonneg hA.le (norm_nonneg w),mul_nonneg hB.le hvel]
  have hh:=mul_le_mul_of_nonneg_right hcoef he
  change _≤(A+2*B)*(1+|L'|+‖ξ'‖+|σ'|+‖w‖)*_ / p
  have heq:(A+2*B)*(1+|L'|+‖ξ'‖+|σ'|+‖w‖)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p=
      (A+2*B)*(1+vel+‖w‖)*e:=by dsimp [vel,e]; ring
  rw [heq]
  nlinarith

end RadialPower.ReducedEquations
