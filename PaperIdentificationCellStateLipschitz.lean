import PaperIdentificationCellStateCurve
import ProjectionParameterShift
import GeometricMatchedIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace PlanarArxiv.Multicore
open RadialPower RadialPower.Matching RadialPower.Geometric
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform dependence of the actual finite-power cells on the two bounded
matching coordinates, at every point in a fixed physical distance range. -/
theorem uniform_matched_cell_state_lipschitz {k₀ k₁ m l u H R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2 < m) (hH:0≤H):
    ∃P C:ℝ,1<P ∧ 0<C ∧ ∀p≥P,∀κ∈Icc k₀ k₁,∀hp:1<p,∀hq:1<κ*p,
    ∀N:ℕ,∀i:Fin N,∀ξ:Fin N→E,∀x:E,‖x-ξ i‖≤R → ∀a b:Fin N→ℝ×ℝ,
      ‖a i‖≤H → ‖b i‖≤H →
      ‖(matchedCellU p κ hp hq ξ b i x,matchedCellV p κ hp hq ξ b i x)-
        (matchedCellU p κ hp hq ξ a i x,matchedCellV p κ hp hq ξ a i x)‖≤C*‖b i-a i‖:=by
  obtain ⟨P₀,C,hP₀,hC,hcurve⟩:=uniform_cell_state_curve (R:=R) hJ hk₀ hk hm hH
  obtain ⟨P₁,_,hshift⟩:=hJ.uniform_shift hk₀ hk hH
  refine ⟨max P₀ P₁,2*C,hP₀.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p hP κ hκ hp hq N i ξ x hx a b ha hb
  have hp0:0<p:=zero_lt_one.trans hp
  let pf:=fun s=>globalPowerSolution p (κ*p) s hp hq
  let F:=physicalCellPair p κ pf (ξ i) x
  let s₀:=massRatioParameter globalSolution κ
  let a₁:=(a i).1
  let a₂:=(a i).2
  let b₁:=(b i).1
  let b₂:=(b i).2
  have ha₁:|a₁|≤H:=(norm_fst_le (a i)).trans ha
  have ha₂:|a₂|≤H:=(norm_snd_le (a i)).trans ha
  have hb₁:|b₁|≤H:=(norm_fst_le (b i)).trans hb
  have hb₂:|b₂|≤H:=(norm_snd_le (b i)).trans hb
  have HC:=hcurve p ((le_max_left _ _).trans hP) κ hκ pf (ξ i) x hx
  have HS:=fun t (ht:|t|≤H)=>hshift p κ t ((le_max_right _ _).trans hP) hκ ht
  let U:=fun t=>F t (s₀+a₂/p)
  have hu (t:ℝ) (ht:t∈uIcc a₁ b₁):∃v:ℝ×ℝ,HasDerivAt U v t ∧ ‖v‖≤C/p:=by
    have he:|t|≤H:=abs_le.mpr (uIcc_subset_Icc (abs_le.mp ha₁) (abs_le.mp hb₁) ht)
    exact HC id (fun _=>s₀+a₂/p) t 1 0 he (HS _ ha₂) (hasDerivAt_id t)
      (hasDerivAt_const _ _) (by simp)
  have hU:‖U b₁-U a₁‖≤C/p*|b₁-a₁|:=(convex_uIcc a₁ b₁).norm_image_sub_le_of_norm_deriv_le
    (fun t ht=>(hu t ht).choose_spec.1.differentiableAt)
    (fun t ht=> (hu t ht).choose_spec.1.deriv ▸ (hu t ht).choose_spec.2) left_mem_uIcc right_mem_uIcc
  let V:=fun t=>F b₁ (s₀+(t/p)/p)
  have hv (t:ℝ) (ht:t∈uIcc (p*a₂) (p*b₂)):∃v:ℝ×ℝ,HasDerivAt V v t ∧ ‖v‖≤C/p:=by
    have scaled {w:ℝ} (hw:|w|≤H):p*w∈Icc (-(H*p)) (H*p):=by
      rw [mem_Icc,←abs_le,abs_mul,abs_of_pos hp0,mul_comm H]
      exact mul_le_mul_of_nonneg_left hw hp0.le
    have ht':|t/p|≤H:=by
      rw [abs_div,abs_of_pos hp0,div_le_iff₀ hp0]
      exact abs_le.mpr (uIcc_subset_Icc (scaled ha₂) (scaled hb₂) ht)
    exact HC (fun _=>b₁) (fun y=>s₀+(y/p)/p) t 0 ((1/p)/p) hb₁ (HS _ ht')
      (hasDerivAt_const _ _) ((((hasDerivAt_id t).div_const p).div_const p).const_add s₀)
      (by rw [abs_of_nonneg (by positivity : 0≤(1/p)/p)]; simp [field])
  have hV:‖V (p*b₂)-V (p*a₂)‖≤C/p*|p*b₂-p*a₂|:=(convex_uIcc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun t ht=>(hv t ht).choose_spec.1.differentiableAt)
    (fun t ht=> (hv t ht).choose_spec.1.deriv ▸ (hv t ht).choose_spec.2) left_mem_uIcc right_mem_uIcc
  simp only [V,mul_div_cancel_left₀ _ hp0.ne',←mul_sub,abs_mul,abs_of_pos hp0] at hV
  have hC₀:C/p≤C:=(div_le_iff₀ hp0).mpr (le_mul_of_one_le_right hC.le hp.le)
  have hV':‖F b₁ (s₀+b₂/p)-U b₁‖≤C*|b₂-a₂|:=by
    convert hV using 1
    field_simp
  have heq (z:Fin N→ℝ×ℝ):
      (matchedCellU p κ hp hq ξ z i x,matchedCellV p κ hp hq ξ z i x)=F (z i).1 (s₀+(z i).2/p):=by
    simp only [F,s₀,physicalCellPair,pf,matchedCellU,matchedCellV,matchedProfile,Real.exp_neg,inv_inv]
  rw [heq,heq]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (U b₁) _).trans
  have h₁:|b₁-a₁|≤‖b i-a i‖:=norm_fst_le (b i-a i)
  have h₂:|b₂-a₂|≤‖b i-a i‖:=norm_snd_le (b i-a i)
  have hfirst:=hV'.trans (mul_le_mul_of_nonneg_left h₂ hC.le)
  have hsecond:=hU.trans (mul_le_mul hC₀ h₁ (abs_nonneg _) hC.le)
  exact (add_le_add hfirst hsecond).trans_eq (by ring)

end PlanarArxiv.Multicore
