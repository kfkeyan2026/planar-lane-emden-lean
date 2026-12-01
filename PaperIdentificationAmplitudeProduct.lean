import PaperConstructionAmplitudeLogPeak
import PaperRobinGapAmplitudeRatio
import EndpointExhaustionNormalization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore
open Construction RobinGap RadialPower.ProjectionCell RadialPower.ReducedEquations

theorem product_log_correction_bound {A B a b x y t C:ℝ}
    (ht:0≤t) (ht₁:t≤1) (hC:0≤C) (hx:x∈Icc (0:ℝ) 1) (hy:y∈Icc (0:ℝ) 1)
    (hab:0≤a) (hb:0≤b) {M:ℝ} (haM:a≤M) (hbM:b≤M)
    (heA:|A-a*(1-x)|≤C*t) (heB:|B-b*(1-y)|≤C*t) (hxy:x*y≤C*t):
    |A*B-a*b*(1-x-y)|≤(C*(C+M)+M*C+(M*M)*C)*t:=by
  have hM:=hab.trans haM
  have hB:|B|≤C+M:=by
    calc
      |B|=|(B-b*(1-y))+b*(1-y)|:=by rw [sub_add_cancel]
      _≤|(B-b*(1-y))|+|b*(1-y)|:=abs_add_le _ _
      _≤C+M:=by
        rw [abs_mul,abs_of_nonneg hb,abs_of_nonneg (sub_nonneg.mpr hy.2)]
        exact add_le_add (heB.trans (mul_le_of_le_one_right hC ht₁)) ((mul_le_of_le_one_right hb (by linarith [hy.1])).trans hbM)
  have ha:|a*(1-x)|≤M:=by
    rw [abs_mul,abs_of_nonneg hab,abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact (mul_le_of_le_one_right hab (by linarith [hx.1])).trans haM
  have he:A*B-a*b*(1-x-y)=(A-a*(1-x))*B+(a*(1-x))*(B-b*(1-y))+(a*b)*(x*y):=by ring
  rw [he]
  have tri (u v w:ℝ):|u+v+w|≤|u|+|v|+|w|:=(abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  refine (tri _ _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg hab,abs_of_nonneg hb,abs_of_nonneg hx.1,abs_of_nonneg hy.1] at ha ⊢
  calc
    _≤(C*t)*(C+M)+M*(C*t)+(M*M)*(C*t):=by
      apply add_le_add
      · apply add_le_add (mul_le_mul heA hB (abs_nonneg _) (by positivity))
        exact mul_le_mul ha heB (abs_nonneg _) hM
      · exact mul_le_mul (mul_le_mul haM hbM hb hM) hxy (mul_nonneg hx.1 hy.1) (mul_nonneg hM hM)
    _=_:=by ring

theorem matched_product_log_correction {k₀ k₁ H:ℝ}
    (hk₀:0<k₀) (hk:k₀≤k₁) (hH:0≤H):
    ∃C>0,∀ᶠp:ℝ in atTop,∀κ∈Icc k₀ k₁,∀ell:ℝ,|ell|≤H→
      |cellAmplitudeProduct p (κ*p) (p*concentrationRate κ+ell)-
        Real.exp 1*(1-Real.log p/(κ*p)-Real.log p/p)|≤C/p:=by
  obtain ⟨Q,K,_,hK,h⟩:=actual_amplitudes_leading_log_peak hk₀ hk hH
  let C:=K+k₀⁻¹
  let M:=Real.exp 1
  have hC:0<C:=add_pos hK (inv_pos.mpr hk₀)
  have ht:Tendsto (fun p:ℝ=>Real.log p/p) atTop (𝓝 0):=by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ht₂:Tendsto (fun p:ℝ=>(Real.log p)^2/p) atTop (𝓝 0):=by
    simpa only [one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  refine ⟨C*(C+M)+M*C+M*M*C,by dsimp only [M];positivity,?_⟩
  filter_upwards [eventually_ge_atTop Q,eventually_ge_atTop (1:ℝ),ht.eventually (gt_mem_nhds (lt_min zero_lt_one hk₀)),
    ht₂.eventually (gt_mem_nhds zero_lt_one)] with p hp hp₁ ht ht₂
  intro κ hκ ell hell
  have hp₀:=zero_lt_one.trans_le hp₁
  have hkκ:=hk₀.trans_le hκ.1
  have hpκ:=mul_pos hkκ hp₀
  let a:=Real.exp (1/(1+κ))
  let b:=Real.exp (κ/(1+κ))
  have hab:a*b=Real.exp 1:=by
    dsimp only [a,b];rw [←Real.exp_add];congr 1;field_simp
  have h1:0<1+κ:=by positivity
  have ha:a≤M:=Real.exp_le_exp.mpr ((div_le_iff₀ h1).mpr (by linarith))
  have hb:b≤M:=Real.exp_le_exp.mpr ((div_le_iff₀ h1).mpr (by linarith))
  have hx:Real.log p/(κ*p)∈Icc (0:ℝ) 1:=
    ⟨div_nonneg (Real.log_nonneg hp₁) hpκ.le,(div_le_iff₀ hpκ).mpr (by
      have hh:Real.log p≤κ*p:=(div_le_iff₀ hp₀).mp (ht.le.trans ((min_le_right _ _).trans hκ.1))
      linarith)⟩
  have hy:Real.log p/p∈Icc (0:ℝ) 1:=⟨div_nonneg (Real.log_nonneg hp₁) hp₀.le,ht.le.trans (min_le_left _ _)⟩
  have hKC:K/p≤C*(1/p):=by rw [←mul_one_div];exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (inv_nonneg.mpr hk₀.le)) (by positivity)
  have he:=(h p κ ell hp hκ hell).2.2
  have hxy:Real.log p/(κ*p)*(Real.log p/p)≤C*(1/p):=by
    have hh:(Real.log p)^2≤p:=by simpa only [one_mul] using (div_le_iff₀ hp₀).mp ht₂.le
    calc
      _=((Real.log p)^2/p)*(κ⁻¹*(1/p)):=by field_simp
      _≤1*(k₀⁻¹*(1/p)):=mul_le_mul ht₂.le
        (mul_le_mul_of_nonneg_right (inv_anti₀ hk₀ hκ.1) (by positivity)) (by positivity) zero_le_one
      _≤C*(1/p):=by rw [one_mul];exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (by positivity)
  have hh:=product_log_correction_bound (t:=1/p) (a:=a) (b:=b) (by positivity)
    (one_div_le_one_div_of_le zero_lt_one hp₁ |>.trans_eq (by norm_num)) hC.le hx hy (Real.exp_pos _).le (Real.exp_pos _).le
    ha hb ((le_add_of_nonneg_right (abs_nonneg _)).trans (he.trans hKC))
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (he.trans hKC)) hxy
  simpa only [cellAmplitudeProduct,hab,mul_one_div] using hh

end PlanarArxiv.Multicore
