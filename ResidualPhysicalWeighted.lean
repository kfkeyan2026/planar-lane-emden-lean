import ResidualLocalWeighted
import ResidualPhysicalPower
import ProjectionPhysicalRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set
namespace RadialPower.Residual
open ProjectionCell

theorem scaled_pair_weight_bound {a b δ w H T u v:ℝ}
    (hδ:δ≠0) (ha:0 ≤ a) (hb:0 ≤ b) (haH:a ≤ H) (hbH:b ≤ H)
    (hH:0 ≤ H) (hw:0 ≤ w) (huv:(|u|+|v|)*w ≤ T) :
    (|(a/δ^2)*u|+|(b/δ^2)*v|)/(1/(δ^2*w)) ≤ H*T := by
  have hd:0 < δ^2:=sq_pos_of_ne_zero hδ
  rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg ha hd.le),
    abs_of_nonneg (div_nonneg hb hd.le),one_div,div_inv_eq_mul]
  have he:(a/δ^2*|u|+b/δ^2*|v|)*(δ^2*w)=(a*|u|+b*|v|)*w:=by field_simp
  rw [he]
  calc
    _ ≤ (H*|u|+H*|v|)*w:=mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right haH (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hbH (abs_nonneg _))) hw
    _=H*((|u|+|v|)*w):=by ring
    _ ≤ H*T:=mul_le_mul_of_nonneg_left huv hH

/-- Actual physical source perturbations divided by the individual bubble
weight are O(epsilon^eta/p), uniformly before every parameter and profile.
No source/residual smallness is assumed: the bounded geometric argument
error is passed through the genuine whole-segment source estimate. -/
theorem uniform_physical_source_perturbation
    {k₀ k₁ m l u σ η R K E:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2  <  m) (hσ:0 ≤ σ) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    (hR:0 ≤ R) (hK:0 ≤ K) (hE:0 ≤ E) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧ ∀p κ s ell:ℝ,
      P ≤ p → κ∈Icc k₀ k₁ → s∈Icc l u → |ell| ≤ E → 
      1 < p ∧ 1 < κ*p ∧ ∀a:PowerSolution p (κ*p) s,
      let L:=p*concentrationRate κ+ell
      let A:=amplitudeU p (κ*p) L
      let B:=amplitudeV p (κ*p) L
      let δ:=Real.exp (-L)
      let ε:=Real.exp (-(p*concentrationRate κ))
      ∀r eV eU:ℝ,0 ≤ r → r ≤ R/δ → 
        |eV| ≤ K*(δ*r+ε^(m-2)) → |eU| ≤ K*(δ*r+ε^(m-2)) → 
        (|(max ((B/p)*(p+a.v r+eV)) 0)^p-(max ((B/p)*(p+a.v r)) 0)^p|+
          |(max ((A/(κ*p))*((κ*p)+a.u r+eU)) 0)^(κ*p)-
            (max ((A/(κ*p))*((κ*p)+a.u r)) 0)^(κ*p)|)/
          (1/(δ^2*(1+r)^(2+σ))) ≤ C*ε^η/p := by
  obtain ⟨P₁,C₁,hP₁,hC₁,hs⟩:=uniform_weighted_source_perturbation
    hJ hk₀ hm hσ hη hη1 hηm hR hK (show 0 ≤ Real.exp E by positivity)
  obtain ⟨P₂,_D,C₂,hP₂,_hD,hC₂,hamp⟩:=actual_amplitudes_uniform_prefactors
    hk₀ hk (show (0:ℝ) ≤ 1/2 by norm_num) hE
  have hk₁:0 < k₁:=hk₀.trans_le hk
  have hlow:0 < k₀/(2*(1+k₁)):=by positivity
  obtain ⟨P₃,hP₃,hscale⟩:=uniform_physical_scale_small (E:=E) hlow (show (0:ℝ) < 1 by norm_num)
  refine ⟨max P₁ (max P₂ P₃),C₂*C₁,hP₁.trans_le (le_max_left _ _),mul_pos hC₂ hC₁,?_⟩
  intro p κ s ell hp hκ hsJ hell
  have hp₁:P₁ ≤ p:=(le_max_left _ _).trans hp
  have hp₂:P₂ ≤ p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₃:P₃ ≤ p:=(le_max_right _ _).trans ((le_max_right _ _).trans hp)
  obtain ⟨hp1,hq1,_hfp,_hfq,hsource⟩:=hs p κ s hp₁ hκ hsJ
  have hp0:0 < p:=zero_lt_one.trans hp1
  have hq0:0 < κ*p:=zero_lt_one.trans hq1
  obtain ⟨_,hlam,hupper⟩:=concentrationRate_compact_bounds hk₀ hκ
  have hlam0:0 < concentrationRate κ:=hlow.trans_le hlam
  obtain ⟨_,_,hA,hB,_,_,hAp,hBp⟩:=hamp p κ (concentrationRate κ) ell hp₂ hκ hupper hell
  obtain ⟨hδ,hδ1⟩:=hscale p (concentrationRate κ) ell hp₃ hlam hell
  have hε:0 < Real.exp (-(p*concentrationRate κ)):=Real.exp_pos _
  have hε1:Real.exp (-(p*concentrationRate κ)) ≤ 1:=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hp0 hlam0).le)
  refine ⟨hp1,hq1,?_⟩
  intro a
  dsimp only
  intro r eV eU hr hrR heV heU
  have hsrc:=hsource a r _ _ eV eU hr hδ hδ1 hε hε1
    (physical_scale_ratio hell).2 hrR heV heU 0 (by omega)
  simp only [iteratedDeriv_zero] at hsrc
  have hb:=scaled_pair_weight_bound hδ.ne' (div_pos hA hq0).le (div_pos hB hp0).le
    hAp hBp (div_pos hC₂ hp0).le
    (show 0 ≤ (1+r)^(2+σ) by positivity) hsrc
  have he:=actual_physical_power_factors hp1 hq1 (p*concentrationRate κ+ell)
    (a.v r+eV) (a.u r+eU)
  have he0:=actual_physical_power_factors hp1 hq1 (p*concentrationRate κ+ell) (a.v r) (a.u r)
  dsimp only at he he0
  rw [add_assoc p (a.v r) eV,add_assoc (κ*p) (a.u r) eU,he.1,he0.1,he.2.1,he0.2.1,
    ←mul_sub,←mul_sub]
  simp only [div_mul_eq_div_div] at hb ⊢
  convert! hb using 1
  ring

end RadialPower.Residual




