import ReversePohozaevLocalSquaredMass
import ReversePohozaevLocalPotentialL2
import ReversePohozaevActualDecay

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.ReversePohozaev
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_poisson_exponential_bounded_of_local_square {u f:E→ℝ}
    (hu:ContDiff ℝ 2 u) (hf:Continuous f) (hn:∀x,0≤f x)
    (hP:∀x,-Laplacian.laplacian u x=f x)
    (hi:Integrable (fun x=>Real.exp (u x)))
    {L B:ℝ} (_hL:0<L) (_hB:0≤B)
    (hlocal:∀c:E,L≤‖c‖ → (∫y in ball (0:E) 2,(f (c+y))^2)≤B) :
    ∃M:ℝ,0<M ∧ ∀x:E,Real.exp (u x)≤M := by
  obtain ⟨C,hC,hcenter⟩ := positive_local_potential_center_l2_bound
  let m := ∫x,Real.exp (u x)
  have hm : 0 ≤ m := integral_nonneg fun x=>(Real.exp_pos _).le
  let T := (m/Real.pi)*Real.exp (C*(1+B))
  have hfar (c:E) (hc:L≤‖c‖) : Real.exp (u c)≤T := by
    have huc : ContDiff ℝ 2 (fun y=>u (c+y)) := hu.comp (contDiff_const.add contDiff_id)
    have hfc : Continuous (fun y=>f (c+y)) := hf.comp (continuous_const.add continuous_id)
    have hpc (y:E) : -Laplacian.laplacian (fun z=>u (c+z)) y=f (c+y) := by
      have he := ProjectedLinear.laplacian_translate_rescale u c (δ:=1) one_ne_zero y
      simp only [one_smul,one_pow,one_mul] at he
      rw [he]
      exact hP _
    obtain ⟨W,hW,he,hWn,hh⟩ := actual_positive_local_newton_decomposition huc hfc
      (fun y=>hn _) hpc (by norm_num : (1:ℝ)≤2)
    have hb := local_harmonic_center_exp_bound huc.continuous hW.continuous
      (integrable_translate hi c) hWn hh
    rw [whole_integral_translate (fun x:E=>Real.exp (u x)) c] at hb
    simp only [add_zero] at hb
    have hW0 : W 0≤C*(1+B) := by
      rw [he (by simp)]
      exact (hcenter (fun y=>f (c+y)) hfc).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hlocal c hc)) hC.le)
    have heh : Real.exp (u c-W 0) ≤ m/Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by simpa only [m,mul_comm] using hb)
    calc
      Real.exp (u c)=Real.exp (u c-W 0)*Real.exp (W 0) := by rw [←Real.exp_add]; congr 1; ring
      _≤(m/Real.pi)*Real.exp (C*(1+B)) :=
        mul_le_mul heh (Real.exp_le_exp.mpr hW0) (Real.exp_pos _).le (div_nonneg hm Real.pi_pos.le)
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:E) L).exists_bound_of_continuousOn
    (Real.continuous_exp.comp hu.continuous).continuousOn
  refine ⟨max A T+1,?_,fun x=>?_⟩
  · have hT : 0≤T := mul_nonneg (div_nonneg hm Real.pi_pos.le) (Real.exp_pos _).le
    have ht := le_max_right A T
    linarith
  · by_cases hx:L≤‖x‖
    · exact (hfar x hx).trans ((le_max_right A T).trans (by linarith))
    · have hx' : x∈closedBall (0:E) L := by
        simpa only [mem_closedBall,dist_zero_right] using (le_of_not_ge hx)
      have hb : Real.exp (u x)≤A := by
        simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le] using hA x hx'
      exact hb.trans ((le_max_left A T).trans (by linarith))

/-- Finite mass and the actual entire coupled equations suffice for global
boundedness. No global source or solution bound is assumed. -/
theorem actual_finite_mass_entire_pair_bounded {u v:E→ℝ}
    (hu:ContDiff ℝ 2 u) (hv:ContDiff ℝ 2 v)
    (hpu:∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv:∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hiu:Integrable (fun x=>Real.exp (u x)))
    (hiv:Integrable (fun x=>Real.exp (v x))) :
    ∃Mu Mv:ℝ,0<Mu ∧ 0<Mv ∧
      (∀x,Real.exp (u x)≤Mu) ∧ (∀x,Real.exp (v x)≤Mv) := by
  have hcu := Real.continuous_exp.comp hu.continuous
  have hcv := Real.continuous_exp.comp hv.continuous
  obtain ⟨Lu,Bu,hLu,hBu,hbu⟩ := actual_poisson_uniform_local_squared_mass hu hcv
    (fun x=>(Real.exp_pos _).le) hpu hiu hiv
  obtain ⟨Lv,Bv,hLv,hBv,hbv⟩ := actual_poisson_uniform_local_squared_mass hv hcu
    (fun x=>(Real.exp_pos _).le) hpv hiv hiu
  have hbsu : ∀c:E,Lu≤‖c‖ → (∫y in ball (0:E) 2,(Real.exp (u (c+y)))^2)≤Bu := by
    intro c hc
    simpa only [←Real.exp_nat_mul,Nat.cast_ofNat] using hbu c hc
  have hbsv : ∀c:E,Lv≤‖c‖ → (∫y in ball (0:E) 2,(Real.exp (v (c+y)))^2)≤Bv := by
    intro c hc
    simpa only [←Real.exp_nat_mul,Nat.cast_ofNat] using hbv c hc
  obtain ⟨Mu,hMu,hboundu⟩ := actual_poisson_exponential_bounded_of_local_square hu hcv
    (fun x=>(Real.exp_pos _).le) hpu hiu hLv hBv.le hbsv
  obtain ⟨Mv,hMv,hboundv⟩ := actual_poisson_exponential_bounded_of_local_square hv hcu
    (fun x=>(Real.exp_pos _).le) hpv hiv hLu hBu.le hbsu
  exact ⟨Mu,Mv,hMu,hMv,hboundu,hboundv⟩

theorem actual_finite_mass_entire_pair_decay {u v:E→ℝ}
    (hu:ContDiff ℝ 2 u) (hv:ContDiff ℝ 2 v)
    (hpu:∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv:∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hiu:Integrable (fun x=>Real.exp (u x)))
    (hiv:Integrable (fun x=>Real.exp (v x))) :
    ∃A b:ℝ,0<A ∧ 2<b ∧ ∀x:E,
      Real.exp (u x)≤A/(1+‖x‖)^b ∧ Real.exp (v x)≤A/(1+‖x‖)^b := by
  obtain ⟨Mu,Mv,_hMu,_hMv,hbu,hbv⟩ := actual_finite_mass_entire_pair_bounded hu hv hpu hpv hiu hiv
  exact actual_bounded_entire_pair_decay hu hv hpu hpv hiu hiv hbu hbv

end RadialPower.ReversePohozaev
