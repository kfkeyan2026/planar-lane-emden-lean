import FinitePowerLocalSources
import LinearMatchingParameterLimits
import RadialEntireMassOpen
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy
open RadialPower

/-- Pointwise values and Euler derivatives of the genuine finite shooting
profiles converge to those of the entire shooting profile. -/
theorem finite_profile_value_euler_tendsto
    {p q s:ℕ→ℝ} {s₀ r:ℝ} (a:∀n,PowerSolution (p n) (q n) (s n))
    (hp:Tendsto p atTop atTop) (hq:Tendsto q atTop atTop)
    (hs:Tendsto s atTop (𝓝 s₀)) (hr:0≤r) :
    Tendsto (fun n=>(a n).u r) atTop (𝓝 ((globalSolution s₀).u r)) ∧
    Tendsto (fun n=>(a n).v r) atTop (𝓝 ((globalSolution s₀).v r)) ∧
    Tendsto (fun n=>r*(a n).du r) atTop (𝓝 (r*(globalSolution s₀).du r)) ∧
    Tendsto (fun n=>r*(a n).dv r) atTop (𝓝 (r*(globalSolution s₀).dv r)) := by
  let S:=|s₀|+1
  have hS:0≤S:=by dsimp [S]; positivity
  obtain ⟨δ,K,hδ,_hK,hval⟩:=finite_power_local_entire_bound S r hS hr
  obtain ⟨δ',K',hδ',_hK',hflux⟩:=finite_power_local_flux_bound S r hS hr
  have hpi:Tendsto (fun n=>1/p n) atTop (𝓝 (0:ℝ)):=by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hp
  have hqi:Tendsto (fun n=>1/q n) atTop (𝓝 (0:ℝ)):=by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hq
  have hsmall:∀ᶠn in atTop,0<p n ∧ 0<q n ∧
      1/p n≤ min δ δ' ∧ 1/q n≤ min δ δ' ∧ |s n|≤S:=
    (hp.eventually (eventually_gt_atTop 0)).and
      ((hq.eventually (eventually_gt_atTop 0)).and
        ((hpi.eventually (Iic_mem_nhds (lt_min hδ hδ'))).and
          ((hqi.eventually (Iic_mem_nhds (lt_min hδ hδ'))).and
            (hs.abs.eventually (Iic_mem_nhds (by dsimp [S]; linarith))))))
  have hbound:∀ᶠn in atTop,
      |(a n).u r-(globalSolution (s n)).u r|+|(a n).v r-(globalSolution (s n)).v r|
        ≤K*(1/p n+1/q n) ∧
      |r*(a n).du r-r*(globalSolution (s n)).du r|≤K'*(1/p n+1/q n) ∧
      |r*(a n).dv r-r*(globalSolution (s n)).dv r|≤K'*(1/p n+1/q n):=by
    filter_upwards [hsmall] with n hn
    have hv:=hval (p n) (q n) (s n) hn.1 hn.2.1
      (hn.2.2.1.trans (min_le_left _ _)) (hn.2.2.2.1.trans (min_le_left _ _))
      hn.2.2.2.2 (a n) (globalSolution (s n)) r ⟨hr,le_rfl⟩
    have hf:=hflux (p n) (q n) (s n) hn.1 hn.2.1
      (hn.2.2.1.trans (min_le_right _ _)) (hn.2.2.2.1.trans (min_le_right _ _))
      hn.2.2.2.2 (a n) (globalSolution (s n)) r ⟨hr,le_rfl⟩
    refine ⟨hv,?_,?_⟩
    · simpa only [neg_mul,neg_sub_neg,abs_sub_comm] using hf.1
    · simpa only [neg_mul,neg_sub_neg,abs_sub_comm] using hf.2
  have hzero (C:ℝ):Tendsto (fun n=>C*(1/p n+1/q n)) atTop (𝓝 (0:ℝ)):=by
    simpa using (hpi.add hqi).const_mul C
  have hpert {f g:ℕ→ℝ} {C b:ℝ}
      (hh:∀ᶠn in atTop,|f n-g n|≤C*(1/p n+1/q n))
      (hg:Tendsto g atTop (𝓝 b)):Tendsto f atTop (𝓝 b):=by
    have hd:Tendsto (fun n=>f n-g n) atTop (𝓝 (0:ℝ)):=by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
        (by simpa only [Real.norm_eq_abs] using hh) (hzero C)
    simpa only [sub_add_cancel,zero_add] using hd.add hg
  have hv:=(solution_family_continuous globalSolution hr)
  have hf:=solution_family_flux_continuous globalSolution hr
  have huFlux:Continuous (fun t=>r*(globalSolution t).du r):=by
    have he:(fun t=>r*(globalSolution t).du r)=
        fun t=> -PlanarRadial.radialMass (fun x=>Real.exp ((globalSolution t).v x)) r:=by
      funext t
      have hh:=(globalSolution t).negative_equation_u.flux hr
      simpa only [neg_mul,mul_neg,PlanarRadial.radialMass,Function.comp_apply,neg_eq_iff_eq_neg] using hh
    rw [he]
    exact hf.1.neg
  have hvFlux:Continuous (fun t=>r*(globalSolution t).dv r):=by
    have he:(fun t=>r*(globalSolution t).dv r)=
        fun t=> -PlanarRadial.radialMass (fun x=>Real.exp ((globalSolution t).u x)) r:=by
      funext t
      have hh:=(globalSolution t).negative_equation_v.flux hr
      simpa only [neg_mul,mul_neg,PlanarRadial.radialMass,Function.comp_apply,neg_eq_iff_eq_neg] using hh
    rw [he]
    exact hf.2.neg
  refine ⟨hpert (C:=K) ?_ (hv.1.continuousAt.tendsto.comp hs),
    hpert (C:=K) ?_ (hv.2.continuousAt.tendsto.comp hs),
    hpert (hbound.mono (fun _ h=>h.2.1)) (huFlux.continuousAt.tendsto.comp hs),
    hpert (hbound.mono (fun _ h=>h.2.2)) (hvFlux.continuousAt.tendsto.comp hs)⟩
  · exact hbound.mono (fun _ h=>(le_add_of_nonneg_right (abs_nonneg _)).trans h.1)
  · exact hbound.mono (fun _ h=>(le_add_of_nonneg_left (abs_nonneg _)).trans h.1)

end PlanarArxiv.GroundStateEnergy
